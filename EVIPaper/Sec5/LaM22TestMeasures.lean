module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.FiniteMeasureMix
public import EVIPaper.Found.M.NormalizedBlock
public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Found.R.BlockEnergy
public import EVIPaper.Sec2.MeasureGeometry

/-! codex. Test balls, endpoint probabilities and their limits in F1 §131.2(1), Step 2. -/

@[expose] public section

open EVIPaper MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace LaM22EndpointGeometry

/-- Upper bound for the midpoint's distance from the small target ball's centre. -/
noncomputable def midpointRadius (q r : ℝ) : ℝ :=
  Real.arctan (Real.sin (r + r ^ 2) /
    (Real.cos (r + r ^ 2) + q * Real.cos (r + r ^ 2) ^ 2)) + r ^ 2

/-- The strict inequalities needed on the two test balls. The target radius is `r²`. -/
structure RadiusConditions (D q r : ℝ) : Prop where
  pos : 0 < r
  lt_one : r < 1
  separated : 3 * r < D
  diameter : D + 2 * r < Real.pi / 2
  near_angle : r + r ^ 2 < Real.pi / 2
  one_lt_q : 1 < q
  growth : 1 < q * Real.cos (r + r ^ 2) ^ 2
  cross : q * Real.cos (D - 2 * r) ^ 2 < Real.cos (r + r ^ 2) ^ 2
  midpoint_pos : 0 < midpointRadius q r
  midpoint_lt : midpointRadius q r < r / 2

/-- Every sufficiently small positive radius satisfies all the strict constraints.
The estimate for arctan follows from arctan(x) ≤ x and sin(x) ≤ x. -/
theorem eventually_radius_conditions {D : ℝ} (hD : 0 < D) (hDπ : D < Real.pi / 2) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, RadiusConditions D (Real.cos D)⁻¹ r := by
  let q := (Real.cos D)⁻¹
  let R (r : ℝ) := r + r ^ 2
  let κ (r : ℝ) := q * Real.cos (R r) ^ 2
  let den (r : ℝ) := Real.cos (R r) + κ r
  have hc : 0 < Real.cos D := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hDπ⟩
  have hc1 : Real.cos D < 1 := by
    simpa using Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      ⟨hD.le, by linarith [Real.pi_pos]⟩ hD
  have hq : 1 < q := (one_lt_inv₀ hc).mpr hc1
  have hc₂ : q * Real.cos D ^ 2 = Real.cos D := by dsimp [q]; field_simp
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hκ : Continuous κ := continuous_const.mul ((Real.continuous_cos.comp hR).pow 2)
  have hd : Continuous den := (Real.continuous_cos.comp hR).add hκ
  have hden : 0 < den 0 := by simpa [den, κ, R] using (by linarith : 0 < 1 + q)
  have hsur : ∀ᶠ r in 𝓝 (0 : ℝ), (1 + r) / den r + r < 1 / 2 := by
    refine ContinuousAt.eventually_lt ?_ continuousAt_const ?_
    · exact ((continuousAt_const.add continuousAt_id).div hd.continuousAt hden.ne').add continuousAt_id
    · simpa [den, κ, R] using
        (show 1 / (1 + q) < (1 : ℝ) / 2 from
          (div_lt_iff₀ (by linarith : 0 < 1 + q)).mpr (by linarith))
  have hj : ∀ᶠ r in 𝓝 (0 : ℝ), q * Real.cos (D - 2 * r) ^ 2 < Real.cos (R r) ^ 2 := by
    refine ContinuousAt.eventually_lt ?_ ((Real.continuous_cos.comp hR).pow 2).continuousAt ?_
    · fun_prop
    · simpa [R, hc₂] using hc1
  have hg : ∀ᶠ r in 𝓝 (0 : ℝ), 1 < κ r := continuousAt_const.eventually_lt hκ.continuousAt (by simpa [κ, R] using hq)
  have hsep : ∀ᶠ r in 𝓝 (0 : ℝ), 3 * r < D :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hD)
  have hdiam : ∀ᶠ r in 𝓝 (0 : ℝ), D + 2 * r < Real.pi / 2 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_lt continuousAt_const (by simpa using hDπ)
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), R r < Real.pi / 2 :=
    hR.continuousAt.eventually_lt continuousAt_const (by simpa [R] using half_pos Real.pi_pos)
  have hall := hsur.and (hj.and (hg.and (hsep.and (hdiam.and hnear))))
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r h hr
  obtain ⟨hs, hjr, hgr, hsr, hdr, hnr⟩ := h
  have hr₀ := hr.1
  have hR₀ : 0 ≤ R r := add_nonneg hr₀.le (sq_nonneg _)
  have hcos : 0 < Real.cos (R r) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hnr⟩
  have hd₀ : 0 < den r := add_pos hcos (by linarith)
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hR₀ (by linarith [Real.pi_pos])
  have harg := div_nonneg hsin hd₀.le
  refine ⟨hr₀, hr.2, hsr, hdr, hnr, hq, hgr, hjr, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (Real.arctan_nonneg.mpr harg) (sq_pos_of_pos hr₀)
  · change Real.arctan (Real.sin (R r) / den r) + r ^ 2 < r / 2
    calc
      _ ≤ R r / den r + r ^ 2 := add_le_add ((Real.arctan_le_self harg).trans
        (div_le_div_of_nonneg_right (Real.sin_le hR₀) hd₀.le)) le_rfl
      _ = r * ((1 + r) / den r + r) := by dsimp [R]; ring
      _ < r / 2 := by linarith only [mul_lt_mul_of_pos_left hs hr₀]

/-- The cross-block inequality remains strict after inserting the actual background
density ratio of the two endpoint measures (the first estimate of Step 4). -/
theorem RadiusConditions.eventually_cross_slack {D q r : ℝ} (h : RadiusConditions D q r)
    {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    ∀ᶠ i in l, q * Real.cos (D - 2 * r) ^ 2 <
      Real.sqrt ((1 - b i) / (1 - a i)) * Real.cos (r + r ^ 2) ^ 2 := by
  have hratio : Tendsto (fun i ↦ (1 - b i) / (1 - a i)) l (𝓝 (1 : ℝ)) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ha) (by norm_num)
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp hratio).mul_const
    (Real.cos (r + r ^ 2) ^ 2)
  apply (tendsto_const_nhds (x := q * Real.cos (D - 2 * r) ^ 2)).eventually_lt hlim
  simpa using h.cross

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

/-- Two disjoint closed balls lie in the interior. Their centres have strictly positive
distance below π/2. The construction works in any nontrivial real normed space. -/
theorem exists_test_balls {K : Set V} (hK : (interior K).Nonempty) :
    ∃ (x y : V) (r : ℝ), 0 < dist x y ∧ dist x y < Real.pi / 2 ∧
      RadiusConditions (dist x y) (Real.cos (dist x y))⁻¹ r ∧
      closedBall x r ⊆ interior K ∧ closedBall y r ⊆ interior K ∧
      Disjoint (closedBall y r) (closedBall x r) := by
  obtain ⟨x, hx⟩ := hK
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let D := min (ρ / 2) (Real.pi / 4)
  have hD : 0 < D := lt_min (half_pos hρ) (by positivity)
  have hDρ : D < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hDπ : D < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  obtain ⟨v : V, hv⟩ := exists_norm_eq V hD.le
  let y := x + v
  have hxy : dist x y = D := by simp [y, dist_eq_norm, hv]
  obtain ⟨r, hs, hr⟩ := ((eventually_radius_conditions hD hDπ).and
    (Ioo_mem_nhdsGT (show 0 < ρ - D by linarith))).exists
  have hball : closedBall x r ⊆ interior K := (closedBall_subset_ball (by linarith [hr.2] : r < ρ)).trans hsub
  refine ⟨x, y, r, hxy ▸ hD, hxy ▸ hDπ, hxy ▸ hs, hball, ?_, ?_⟩
  · apply (closedBall_subset_ball' (x := y) (y := x) (by rw [dist_comm y x, hxy]; linarith [hr.2])).trans hsub
  · apply Set.disjoint_left.mpr
    intro z hz hxz
    have hyz : dist z y ≤ r := hz
    have hzx : dist z x ≤ r := hxz
    rw [dist_comm z x] at hzx
    linarith only [dist_triangle x z y, hxy, hs.separated, hs.pos, hzx, hyz]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A closed ball of radius strictly below half the original radius occupies strictly
less than half the original volume in every positive dimension, including dimension one. -/
theorem closedBall_volume_lt_half (m : Measure V) [m.IsAddHaarMeasure]
    (x : V) {s r : ℝ} (hs : 0 ≤ s) (hr : s < r / 2) :
    m.real (closedBall x s) < m.real (closedBall x r) / 2 := by
  have hr₀ : 0 < r := by linarith
  let d := Module.finrank ℝ V
  have hd : 0 < d := Module.finrank_pos
  have hhalf : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (show 1 ≤ d from hd)
  have hpow := pow_lt_pow_left₀ hr hs hd.ne'
  have hpow₂ : (r / 2) ^ d ≤ r ^ d / 2 := by
    rw [show r / 2 = r * (1 / 2) by ring, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hhalf (pow_nonneg hr₀.le d)]
  have hvol : 0 < m.real (ball (0 : V) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos m ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  rw [m.addHaar_real_closedBall x hs, m.addHaar_real_closedBall x hr₀.le]
  linarith only [mul_lt_mul_of_pos_right (hpow.trans_le hpow₂) hvol]

omit [NormedSpace ℝ V] [Nontrivial V] [FiniteDimensional ℝ V] in
/-- Passing to the reference measure on the compact domain preserves the volume of each
of the chosen balls, including the smaller target and midpoint balls. -/
theorem reference_closedBall (m : Measure V) {K : Set V} (hK : IsCompact K)
    (x : V) (r : ℝ) (h : closedBall x r ⊆ K) :
    (m.comap ((↑) : K → V)) (((↑) : K → V) ⁻¹' closedBall x r) = m (closedBall x r) := by
  rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_preimage_eq_inter_range,
    Subtype.range_coe, inter_eq_left.mpr h]

end LaM22EndpointGeometry


namespace LaM22TestMeasures

variable {X : Type*} [MeasurableSpace X]

/-- The probability with mass proportion `t` on the second block. -/
noncomputable def mixture (b a : SHKMeasure X) (t : ℝ≥0) (ht : t ≤ 1) : SHKMeasure X :=
  let μ := finiteMeasureMix t b.toHKMeasure.toFiniteMeasure a.toHKMeasure.toFiniteMeasure
  let hm : μ.mass = 1 := finiteMeasureMix_mass_one ht
    b.toProbabilityMeasure.mass_toFiniteMeasure a.toProbabilityMeasure.mass_toFiniteMeasure
  ⟨⟨μ.toMeasure, ⟨by rw [← FiniteMeasure.ennreal_mass, hm, ENNReal.coe_one]⟩⟩⟩

variable (m : Measure X) [IsFiniteMeasure m] {B A : Set X}

/-- The first block is the common background. -/
noncomputable def endpoint (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) : SHKMeasure X :=
  mixture (SHKMeasure.normalizedBlock m B hB₀) (SHKMeasure.normalizedBlock m A hA₀) t ht

theorem endpoint_measure (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) :
    (endpoint m hB₀ hA₀ t ht).toProbabilityMeasure.toMeasure =
      (((1 - t : ℝ≥0) : ℝ≥0∞) * (m B)⁻¹) • m.restrict B +
      ((t : ℝ≥0∞) * (m A)⁻¹) • m.restrict A := by
  change ((1 - t : ℝ≥0) : ℝ≥0∞) • (m B)⁻¹ • m.restrict B +
    (t : ℝ≥0∞) • (m A)⁻¹ • m.restrict A = _
  rw [smul_smul, smul_smul]

/-- Formula (E.1) before passing to the limit. Normalization gives zero energy density
outside the union of the blocks. -/
theorem endpoint_energy {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hd : Disjoint B A)
    (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) :
    let z := (endpoint m hB₀ hA₀ t ht).toHKMeasure
    relaxedEnergy F hF m z (energyNegative_ne_top_of_finite_reference hF m z) =
      ((m.real B * F ((1 - (t : ℝ)) / m.real B) + m.real A * F ((t : ℝ) / m.real A) : ℝ) : EReal) := by
  intro z
  have e := relaxedEnergy_of_disjoint_restrictions hF m hB hA hd _ _ z (endpoint_measure m hB₀ hA₀ t ht)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
    NNReal.coe_sub ht, NNReal.coe_one, measureReal_def, div_eq_mul_inv] using e

open Classical in
/-- The three actual density values, with zero singular part, including the boundary weights. -/
theorem endpoint_density (hB : MeasurableSet B) (hA : MeasurableSet A) (hd : Disjoint B A)
    (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) :
    let z := (endpoint m hB₀ hA₀ t ht).toHKMeasure
    z.toFiniteMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity z m x = if x ∈ B then (1 - (t : ℝ)) / m.real B
        else if x ∈ A then (t : ℝ) / m.real A else 0 := by
  classical
  intro z
  let b : ℝ≥0∞ := ((1 - t : ℝ≥0) : ℝ≥0∞) * (m B)⁻¹
  let a : ℝ≥0∞ := (t : ℝ≥0∞) * (m A)⁻¹
  let f := B.indicator (fun _ : X ↦ b)
  let g := A.indicator (fun _ : X ↦ a)
  have hf : Measurable f := measurable_const.indicator hB
  have hg : Measurable g := measurable_const.indicator hA
  have hμ : z.toFiniteMeasure.toMeasure = m.withDensity (f + g) := by
    change (endpoint m hB₀ hA₀ t ht).toProbabilityMeasure.toMeasure = _
    rw [withDensity_add_left hf]
    simpa [f, g, a, b, withDensity_indicator hB, withDensity_indicator hA, withDensity_const] using
      endpoint_measure m hB₀ hA₀ t ht
  refine ⟨hμ ▸ withDensity_absolutelyContinuous m _, ?_⟩
  filter_upwards [Measure.rnDeriv_withDensity m (hf.add hg)] with x hx
  change (z.toFiniteMeasure.toMeasure.rnDeriv m x).toReal = _
  rw [hμ, hx]
  have hb : b.toReal = (1 - (t : ℝ)) / m.real B := by
    simp only [b, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal,
      NNReal.coe_sub ht, NNReal.coe_one, measureReal_def, div_eq_mul_inv]
  have ha : a.toReal = (t : ℝ) / m.real A := by simp [a, measureReal_def, div_eq_mul_inv]
  by_cases hxB : x ∈ B
  · have hxA := Set.disjoint_left.mp hd hxB
    simp [f, g, hxB, hxA, hb]
  · by_cases hxA : x ∈ A <;> simp [f, g, hxB, hxA, ha]

/-- The unshifted density energy at each test endpoint is real, even if the density
jumps at zero or the recession coefficient is infinite. -/
theorem endpoint_original_energy (E : ℝ → ℝ) (L : EReal)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hd : Disjoint B A)
    (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht : t ≤ 1) :
    let z := (endpoint m hB₀ hA₀ t ht).toHKMeasure
    (energyPositive E m z : EReal) - (energyNegative E m z : EReal) + L * (singularMass m z : EReal) =
      ((∫ x, E (measureDensity z m x) ∂m : ℝ) : EReal) := by
  classical
  intro z
  obtain ⟨hac, hρ⟩ := endpoint_density m hB hA hd hB₀ hA₀ t ht
  let eB := E ((1 - (t : ℝ)) / m.real B)
  let eA := E ((t : ℝ) / m.real A)
  have hiA : Integrable (A.piecewise (fun _ : X ↦ eA) (fun _ ↦ E 0)) m :=
    Integrable.piecewise hA.nullMeasurableSet (integrable_const eA).integrableOn (integrable_const _).integrableOn
  have hiB : Integrable (B.piecewise (fun _ : X ↦ eB) (A.piecewise (fun _ ↦ eA) (fun _ ↦ E 0))) m :=
    Integrable.piecewise hB.nullMeasurableSet (integrable_const eB).integrableOn hiA.integrableOn
  have hi : Integrable (fun x ↦ E (measureDensity z m x)) m := by
    apply hiB.congr
    filter_upwards [hρ] with x hx
    change _ = E (measureDensity (endpoint m hB₀ hA₀ t ht).toHKMeasure m x)
    rw [hx]
    by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;> simp [piecewise, hxB, hxA, eA, eB]
  have hp : energyPositive E m z ≠ ⊤ := ne_top_of_le_ne_top hi.hasFiniteIntegral.ne
    (lintegral_mono fun _ ↦ Real.ofReal_le_enorm _)
  have hn : energyNegative E m z ≠ ⊤ := ne_top_of_le_ne_top hi.neg.hasFiniteIntegral.ne
    (lintegral_mono fun _ ↦ Real.ofReal_le_enorm _)
  have hs : singularMass m z = 0 := by simp [singularMass, Measure.singularPart_eq_zero_of_ac hac, z]
  rw [hs, EReal.coe_ennreal_zero, mul_zero, add_zero, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  rfl

/-- For positive weights on both blocks the zero-density volume is exactly the volume
outside them, even as one of the weights tends to zero. -/
theorem endpoint_vacuum (hB : MeasurableSet B) (hA : MeasurableSet A) (hd : Disjoint B A)
    (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) (t : ℝ≥0) (ht₀ : 0 < t) (ht₁ : t < 1) :
    let z := (endpoint m hB₀ hA₀ t ht₁.le).toHKMeasure
    m.real {x | measureDensity z m x = 0} = m.real univ - m.real B - m.real A := by
  classical
  intro z
  have hρ := (endpoint_density m hB hA hd hB₀ hA₀ t ht₁.le).2
  have hb : (1 - (t : ℝ)) / m.real B ≠ 0 :=
    (div_pos (sub_pos.mpr (show (t : ℝ) < 1 from ht₁)) (ENNReal.toReal_pos hB₀ (measure_ne_top _ _))).ne'
  have ha : (t : ℝ) / m.real A ≠ 0 :=
    (div_pos (show 0 < (t : ℝ) from ht₀) (ENNReal.toReal_pos hA₀ (measure_ne_top _ _))).ne'
  have hzero : {x | measureDensity z m x = 0} =ᵐ[m] (B ∪ A)ᶜ := by
    filter_upwards [hρ] with x hx
    change (measureDensity (endpoint m hB₀ hA₀ t ht₁.le).toHKMeasure m x = 0) = (x ∈ (B ∪ A)ᶜ)
    rw [hx]
    by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;>
      simp only [hxB, hxA, ite_true, ite_false, mem_compl_iff, mem_union, hb, ha] <;> simp
  calc
    _ = m.real (B ∪ A)ᶜ := congrArg ENNReal.toReal (measure_congr hzero)
    _ = _ := by rw [measureReal_compl (hB.union hA), measureReal_union hd hA]; ring

variable {ι : Type*} {l : Filter ι}

/-- The regular energies at positive weights converge to the finite energy of the
background. This permits arbitrary filters and arbitrary rates for the small block. -/
theorem endpoint_energy_limit {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hd : Disjoint B A)
    (hB₀ : m B ≠ 0) (hA₀ : m A ≠ 0) {t : ι → ℝ≥0} (ht : ∀ i, t i ≤ 1)
    (hlim : Tendsto t l (𝓝 0)) :
    let energy (z : SHKMeasure X) := relaxedEnergy F hF m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF m z.toHKMeasure)
    energy (SHKMeasure.normalizedBlock m B hB₀) = ((m.real B * F (m.real B)⁻¹ : ℝ) : EReal) ∧
    Tendsto (fun i ↦ (energy (endpoint m hB₀ hA₀ (t i) (ht i))).toReal) l
      (𝓝 (m.real B * F (m.real B)⁻¹)) := by
  intro energy
  have hzero : endpoint m hB₀ hA₀ 0 zero_le_one = SHKMeasure.normalizedBlock m B hB₀ := by
    apply SHKMeasure.equiv.injective
    apply Subtype.ext
    change (endpoint m hB₀ hA₀ 0 zero_le_one).toProbabilityMeasure.toMeasure = (m B)⁻¹ • m.restrict B
    simp [endpoint_measure]
  constructor
  · rw [← hzero]
    simpa [energy, hF.map_zero] using endpoint_energy m hF hB hA hd hB₀ hA₀ 0 zero_le_one
  · have htc : Tendsto (fun i ↦ (t i : ℝ)) l (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hlim
    have hb : Tendsto (fun i ↦ (1 - (t i : ℝ)) / m.real B) l (𝓝 (m.real B)⁻¹) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htc).div_const (m.real B)
    have ha : Tendsto (fun i ↦ (t i : ℝ) / m.real A) l (𝓝 0) := by simpa using htc.div_const (m.real A)
    have hBc := hF.convexOn.continuousOn_Ici hF.continuousWithinAt_zero
    have hFB := (hBc (m.real B)⁻¹ (inv_nonneg.mpr ENNReal.toReal_nonneg)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hb, Eventually.of_forall fun i ↦
        div_nonneg (sub_nonneg.mpr (show (t i : ℝ) ≤ 1 from ht i)) ENNReal.toReal_nonneg⟩)
    have hFA := hF.continuousWithinAt_zero.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun i ↦ div_nonneg (t i).coe_nonneg ENNReal.toReal_nonneg⟩)
    simpa only [energy, endpoint_energy m hF hB hA hd hB₀ hA₀, EReal.toReal_coe,
      Function.comp_apply, hF.map_zero, mul_zero, add_zero] using
        (hFB.const_mul (m.real B)).add (hFA.const_mul (m.real A))

/-- Vanishing small-block mass gives convergence to the same background in both metrics. -/
theorem mixture_tendsto [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (b a : SHKMeasure X) {t : ι → ℝ≥0} (ht : ∀ i, t i ≤ 1) (hlim : Tendsto t l (𝓝 0)) :
    Tendsto (fun i ↦ mixture b a (t i) (ht i)) l (𝓝 b) ∧
    Tendsto (fun i ↦ (mixture b a (t i) (ht i)).toHKMeasure) l (𝓝 b.toHKMeasure) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure b.toProbabilityMeasure.toMeasure
  have h := tendsto_finiteMeasureMix a.toHKMeasure.toFiniteMeasure hlim (tendsto_const_nhds (x := b.toHKMeasure.toFiniteMeasure))
  exact ⟨SHKMeasure.narrowHomeomorph.isInducing.tendsto_nhds_iff.mpr
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mpr h),
    HKMeasure.narrowHomeomorph.isInducing.tendsto_nhds_iff.mpr h⟩

/-- The background, two endpoint blocks and contracted midpoint block in the original test. -/
structure Blocks (ref : Measure X) where
  background : Set X
  source : Set X
  target : Set X
  contracted : Set X
  background_measurable : MeasurableSet background
  source_measurable : MeasurableSet source
  target_measurable : MeasurableSet target
  contracted_measurable : MeasurableSet contracted
  background_nonzero : ref background ≠ 0
  source_nonzero : ref source ≠ 0
  target_nonzero : ref target ≠ 0
  source_disjoint : Disjoint background source
  target_disjoint : Disjoint background target
  volume_lt : ref.real contracted < ref.real source / 2

/-- Every positive-dimensional compact domain with interior admits the indicated balls
for its actual induced Haar reference measure. Convexity is unnecessary for this construction. -/
theorem exists_test_blocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hint : (interior K).Nonempty) :
    ∃ (x y : V) (r : ℝ) (s : Blocks (μ.comap ((↑) : K → V))),
      let D := dist x y
      let q := (Real.cos D)⁻¹
      0 < D ∧ D < Real.pi / 2 ∧ LaM22EndpointGeometry.RadiusConditions D q r ∧
      closedBall x r ⊆ interior K ∧ closedBall y r ⊆ interior K ∧
      s.background = ((↑) : K → V) ⁻¹' closedBall y r ∧
      s.source = ((↑) : K → V) ⁻¹' closedBall x r ∧
      s.target = ((↑) : K → V) ⁻¹' closedBall x (r ^ 2) ∧
      s.contracted = ((↑) : K → V) ⁻¹' closedBall x (LaM22EndpointGeometry.midpointRadius q r) := by
  obtain ⟨x, y, r, hD, hDπ, hr, hx, hy, hdis⟩ := LaM22EndpointGeometry.exists_test_balls hint
  let q := (Real.cos (dist x y))⁻¹
  let rad := LaM22EndpointGeometry.midpointRadius q r
  let block (p : V) (a : ℝ) := ((↑) : K → V) ⁻¹' closedBall p a
  let ν := μ.comap ((↑) : K → V)
  have hm (p : V) (a : ℝ) : MeasurableSet (block p a) := measurableSet_closedBall.preimage measurable_subtype_coe
  have hsmall : r ^ 2 ≤ r := by nlinarith only [mul_nonneg hr.pos.le (sub_nonneg.mpr hr.lt_one.le)]
  have hinside (p : V) {a : ℝ} (ha : a ≤ r) (hp : closedBall p r ⊆ interior K) : closedBall p a ⊆ K :=
    (closedBall_subset_closedBall ha).trans (hp.trans interior_subset)
  have hmass (p : V) {a : ℝ} (ha : a ≤ r) (hp : closedBall p r ⊆ interior K) :
      ν (block p a) = μ (closedBall p a) :=
    LaM22EndpointGeometry.reference_closedBall μ hK p a (hinside p ha hp)
  have hB := hmass y (le_refl r) hy
  have hA := hmass x (le_refl r) hx
  have hT := hmass x hsmall hx
  have hC := hmass x (show rad ≤ r by linarith only [hr.midpoint_lt, hr.pos]) hx
  have hd : Disjoint (block y r) (block x r) := hdis.preimage _
  have hvol : ν.real (block x rad) < ν.real (block x r) / 2 := by
    rw [Measure.real, Measure.real, hC, hA]
    exact LaM22EndpointGeometry.closedBall_volume_lt_half μ x hr.midpoint_pos.le hr.midpoint_lt
  let s : Blocks ν :=
    ⟨block y r, block x r, block x (r ^ 2), block x rad, hm _ _, hm _ _, hm _ _, hm _ _,
      hB.trans_ne (measure_closedBall_pos μ y hr.pos).ne',
      hA.trans_ne (measure_closedBall_pos μ x hr.pos).ne',
      hT.trans_ne (measure_closedBall_pos μ x (sq_pos_of_pos hr.pos)).ne', hd,
      hd.mono_right (preimage_mono (closedBall_subset_closedBall hsmall)), hvol⟩
  exact ⟨x, y, r, s, hD, hDπ, hr, hx, hy, rfl, rfl, rfl, rfl⟩

/-- The positive slack in the endpoint vacuum comparison. It is independent of both weights. -/
theorem Blocks.vacuum_excess (s : Blocks m) {a b : ℝ≥0}
    (ha₀ : 0 < a) (ha : a < 1) (hb₀ : 0 < b) (hb : b < 1) (z : HKMeasure X)
    (hz : z.toFiniteMeasure.toMeasure (s.background ∪ s.contracted)ᶜ = 0) :
    let vac (w : HKMeasure X) := m.real {x | measureDensity w m x = 0}
    let u := endpoint m s.background_nonzero s.source_nonzero a ha.le
    let v := endpoint m s.background_nonzero s.target_nonzero b hb.le
    0 < m.real s.source / 2 - m.real s.contracted ∧
      (m.real s.source / 2 - m.real s.contracted) + (vac u.toHKMeasure + vac v.toHKMeasure) / 2 ≤ vac z := by
  intro vac u v
  have hu := endpoint_vacuum m s.background_measurable s.source_measurable s.source_disjoint
    s.background_nonzero s.source_nonzero a ha₀ ha
  have hv := endpoint_vacuum m s.background_measurable s.target_measurable s.target_disjoint
    s.background_nonzero s.target_nonzero b hb₀ hb
  have hmem : ∀ᵐ x ∂z.toFiniteMeasure.toMeasure, x ∈ s.background ∪ s.contracted := hz
  have hsub : (s.background ∪ s.contracted)ᶜ ≤ᵐ[m] {x | measureDensity z m x = 0} := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae m hmem] with x hx hxc
    have he := not_ne_iff.mp (fun hne ↦ hxc (hx hne))
    exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_zero
  have hvol : m.real (s.background ∪ s.contracted)ᶜ ≤ vac z :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [measureReal_compl (s.background_measurable.union s.contracted_measurable)] at hvol
  refine ⟨sub_pos.mpr s.volume_lt, ?_⟩
  change _ + (m.real _ + m.real _) / 2 ≤ vac z
  rw [hu, hv]
  linarith only [hvol, measureReal_union_le (μ := m) s.background s.contracted,
    (show 0 ≤ m.real s.target from ENNReal.toReal_nonneg)]

/-- A concrete sequence of positive proportions tending to zero. Dividing it by `M`
gives the smaller endpoint weight, so the two small masses have exact ratio `M`. -/
theorem exists_test_weights (M : ℝ≥0) (hM : 1 < M) :
    ∃ a b : ℕ → ℝ≥0, (∀ n, 0 < a n ∧ a n < 1 / 2 ∧ 0 < b n ∧ b n < 1 / 2 ∧ b n = M * a n) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  let b (n : ℕ) : ℝ≥0 := (1 / ((n : ℝ≥0) + 1)) / 3
  have hM₀ := zero_lt_one.trans hM
  have hb (n : ℕ) : 0 < b n ∧ b n < 1 / 2 := by
    have hle : 1 / ((n : ℝ≥0) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact ⟨by dsimp [b]; positivity, (div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 3)).mpr
      (hle.trans_lt (by norm_num))⟩
  have hlim : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).div_const 3
  refine ⟨fun n ↦ b n / M, b, fun n ↦ ⟨div_pos (hb n).1 hM₀, ?_, (hb n).1, (hb n).2, ?_⟩,
    by simpa using hlim.div_const M, hlim⟩
  · exact (div_le_self (hb n).1.le hM.le).trans_lt (hb n).2
  · field_simp

/-- The same two sequences realize the prescribed mass ratio, both metric limits and
both finite regular-energy limits in (E.1). Their measures are explicit mixtures. -/
theorem Blocks.exists_test_sequences [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompleteSpace X] (s : Blocks m) (M : ℝ≥0) (hM : 1 < M) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F) :
    ∃ (a b : ℕ → ℝ≥0) (ha : ∀ n, a n < 1) (hb : ∀ n, b n < 1),
      let w := SHKMeasure.normalizedBlock m s.background s.background_nonzero
      let u n := endpoint m s.background_nonzero s.source_nonzero (a n) (ha n).le
      let v n := endpoint m s.background_nonzero s.target_nonzero (b n) (hb n).le
      let energy (z : SHKMeasure X) := relaxedEnergy F hF m z.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hF m z.toHKMeasure)
      let e := m.real s.background * F (m.real s.background)⁻¹
      (∀ n, 0 < a n ∧ a n < 1 / 2 ∧ 0 < b n ∧ b n < 1 / 2 ∧ b n = M * a n) ∧
      Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      Tendsto u atTop (𝓝 w) ∧ Tendsto v atTop (𝓝 w) ∧
      Tendsto (fun n ↦ (u n).toHKMeasure) atTop (𝓝 w.toHKMeasure) ∧
      Tendsto (fun n ↦ (v n).toHKMeasure) atTop (𝓝 w.toHKMeasure) ∧
      energy w = (e : EReal) ∧
      Tendsto (fun n ↦ (energy (u n)).toReal) atTop (𝓝 e) ∧
      Tendsto (fun n ↦ (energy (v n)).toReal) atTop (𝓝 e) := by
  obtain ⟨a, b, hab, hta, htb⟩ := exists_test_weights M hM
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have ha (n) := (hab n).2.1.trans hhalf
  have hb (n) := (hab n).2.2.2.1.trans hhalf
  let w := SHKMeasure.normalizedBlock m s.background s.background_nonzero
  have hu := mixture_tendsto w (SHKMeasure.normalizedBlock m s.source s.source_nonzero)
    (fun n ↦ (ha n).le) hta
  have hv := mixture_tendsto w (SHKMeasure.normalizedBlock m s.target s.target_nonzero)
    (fun n ↦ (hb n).le) htb
  have hEu := endpoint_energy_limit m hF s.background_measurable s.source_measurable s.source_disjoint
    s.background_nonzero s.source_nonzero (fun n ↦ (ha n).le) hta
  have hEv := endpoint_energy_limit m hF s.background_measurable s.target_measurable s.target_disjoint
    s.background_nonzero s.target_nonzero (fun n ↦ (hb n).le) htb
  exact ⟨a, b, ha, hb, hab, hta, htb, hu.1, hv.1, hu.2, hv.2, hEu.1, hEu.2, hEv.2⟩

end LaM22TestMeasures
