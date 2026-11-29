module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
public import EVIPaper.Sec4.Composites
public import EVIPaper.Found.M.NormalizedBlock
public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Found.R.BlockEnergy
public import EVIPaper.Inst.Sec3.ReactionGeodesic
public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Sec4.OneDim
public import EVIPaper.Sec4.ShiftedPowers
/-! Author: codex. The separated SHK test measures in Theorem 3.13. -/
@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

private theorem normalizedBlock_compl (m : Measure X) [IsFiniteMeasure m] {A : Set X}
    (hA : MeasurableSet A) (hA₀ : m A ≠ 0) :
    ((normalizedBlock m A hA₀).toProbabilityMeasure : Measure X) Aᶜ = 0 := by
  change ((m A)⁻¹ • m.restrict A) Aᶜ = 0
  simp [Measure.smul_apply, Measure.restrict_apply hA.compl]

/-- Equation (3.18) for the actual relaxed energy on two normalized blocks. Both
endpoint angles and negative values of the energy density E are included. -/
theorem relaxedEnergy_reactionCurve_normalizedBlock {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (hA₀ : m A ≠ 0) (hB₀ : m B ≠ 0) (t : ℝ) :
    let ν := (reactionCurve (normalizedBlock m A hA₀) (normalizedBlock m B hB₀) t).toHKMeasure
    relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) =
      (Sec3.reactionEnergyProfile E (m.real A)⁻¹ (m.real B)⁻¹ (t * (Real.pi / 2)) : EReal) := by
  let θ := t * (Real.pi / 2)
  let a : ℝ≥0 := ‖Real.cos θ‖₊ ^ 2
  let b : ℝ≥0 := ‖Real.sin θ‖₊ ^ 2
  let ν := (reactionCurve (normalizedBlock m A hA₀) (normalizedBlock m B hB₀) t).toHKMeasure
  have hm : (ν.toFiniteMeasure : Measure X) =
      ((a : ℝ≥0∞) * (m A)⁻¹) • m.restrict A + ((b : ℝ≥0∞) * (m B)⁻¹) • m.restrict B := by
    change (a : ℝ≥0∞) • ((m A)⁻¹ • m.restrict A) +
      (b : ℝ≥0∞) • ((m B)⁻¹ • m.restrict B) = _
    rw [smul_smul, smul_smul]
  convert relaxedEnergy_of_disjoint_restrictions hE m hA hB hAB _ _ ν hm using 1
  simp [Sec3.reactionEnergyProfile, Measure.real, a, b, θ, ENNReal.toReal_mul, div_eq_mul_inv,
    mul_comm, Real.norm_eq_abs, sq_abs]

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- Weak SHK convexity forces ordinary convexity of the energy profile after the angular
quadratic correction. Strict separation makes the witnessing geodesic unique on [0,1]. -/
theorem convexOn_reactionEnergyProfile_of_weak {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA₀ : m A ≠ 0) (hB₀ : m B ≠ 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) {lam : ℝ}
    (hweak : Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure X ↦
      relaxedEnergy E hE m ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m _)) lam) :
    ConvexOn ℝ (Icc (0 : ℝ) (Real.pi / 2)) (fun θ ↦
      Sec3.reactionEnergyProfile E (m.real A)⁻¹ (m.real B)⁻¹ θ - lam / 2 * θ ^ 2) := by
  let D := Real.pi / 2
  have hD : 0 < D := half_pos Real.pi_pos
  let μ := normalizedBlock m A hA₀
  let ν := normalizedBlock m B hB₀
  let φ (ρ : SHKMeasure X) := relaxedEnergy E hE m ρ.toHKMeasure
    (energyNegative_ne_top_of_finite_reference hE m _)
  let g := Sec3.reactionEnergyProfile E (m.real A)⁻¹ (m.real B)⁻¹
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun x hx hy ↦
    (not_lt_of_ge hD.le) (by simpa using hsep x hx x hy)
  have henergy (t : ℝ) : φ (reactionCurve μ ν t) = (g (t * D) : EReal) :=
    relaxedEnergy_reactionCurve_normalizedBlock hE m hA hB hAB hA₀ hB₀ t
  have hdom (t : ℝ) : reactionCurve μ ν t ∈ Sec2.dom φ := by
    rw [Sec2.mem_dom, henergy]
    exact EReal.coe_lt_top _
  obtain ⟨σ, hσ, hconv⟩ := hweak μ (by simpa using hdom 0) ν (by simpa using hdom 1)
  have hm := normalizedBlock_compl m hA hA₀
  have hn := normalizedBlock_compl m hB hB₀
  have heq := eqOn_reactionCurve_of_strictly_separated hsep hm hn hσ
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : φ (σ t) = (g (t * D) : EReal) :=
    (congrArg φ (heq ht)).trans (henergy t)
  have hd : dist (σ 0) (σ 1) = D := by
    rw [hσ.2.1, hσ.2.2]
    exact (reaction_of_separated_carriers (fun x hx y hy ↦ (hsep x hx y hy).le) μ ν hm hn).1
  have hc : Sec2.IsLamConvexAlong φ lam σ := hconv
  have hunit : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ g (t * D) - lam / 2 * (t * D) ^ 2) := by
    apply (hc.convexOn (fun t ht ↦ (heq ht) ▸ hdom t)
      (fun t ht ↦ by rw [hval t ht]; exact EReal.coe_ne_bot _)).congr
    intro t ht
    simp only [hval t ht, EReal.toReal_coe, hd]
    ring
  have hscale {x : ℝ} (hx : x ∈ Icc (0 : ℝ) D) : x / D ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hD.le, (div_le_one hD).mpr hx.2⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have H := hunit.2 (hscale hx) (hscale hy) ha hb hab
  simp only [smul_eq_mul] at H ⊢
  have hmix : (a * (x / D) + b * (y / D)) * D = a * x + b * y := by field_simp
  rwa [hmix, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne'] at H

/-- The curvature estimate of Theorem 3.13 at the height of any separated test block. -/
theorem lambda_le_of_separated_blocks {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA₀ : m A ≠ 0) (hB₀ : m B ≠ 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) (hzero : Sec2.slopeZero E ≠ ⊥)
    {lam : ℝ} (hweak : Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure X ↦
      relaxedEnergy E hE m ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m _)) lam) :
    let h := (m.real A)⁻¹
    lam ≤ 2 * ((Sec2.slopeZero E).toReal - derivWithin E (Iio h) h) :=
  Sec3.lambda_le_of_profile_second_order (half_pos Real.pi_pos)
    (convexOn_reactionEnergyProfile_of_weak hE m hA hB hA₀ hB₀ hsep hweak)
    (Sec3.reactionEnergyProfile_second_order hE hzero
      (inv_pos.mpr (ENNReal.toReal_pos hA₀ (measure_ne_top _ _)))
      (inv_pos.mpr (ENNReal.toReal_pos hB₀ (measure_ne_top _ _))))

/-- The necessary condition and its linear equality case when separated blocks can realize
arbitrarily large initial densities. All energy and geodesic objects are concrete. -/
theorem necessary_of_unbounded_block_heights {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] (hzero : Sec2.slopeZero E ≠ ⊥)
    (hblocks : ∀ r : ℝ, 0 < r → ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧
      m A ≠ 0 ∧ m B ≠ 0 ∧ (∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) ∧ r ≤ (m.real A)⁻¹)
    {lam : ℝ} (hweak : Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure X ↦
      relaxedEnergy E hE m ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m _)) lam) :
    Sec2.slopeInf E ≠ ⊤ ∧ lam ≤ 2 * ((Sec2.slopeZero E).toReal - (Sec2.slopeInf E).toReal) ∧
      2 * ((Sec2.slopeZero E).toReal - (Sec2.slopeInf E).toReal) ≤ 0 ∧
      (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = (Sec2.slopeZero E).toReal * c) := by
  have hub : Sec2.slopeInf E ≤ (((Sec2.slopeZero E).toReal - lam / 2 : ℝ) : EReal) := by
    apply iSup_le
    rintro ⟨r, hr⟩
    obtain ⟨A, B, hA, hB, hA₀, hB₀, hsep, hrh⟩ := hblocks r hr
    let h := (m.real A)⁻¹
    have hh : 0 < h := lt_of_lt_of_le hr hrh
    have hc := lambda_le_of_separated_blocks hE m hA hB hA₀ hB₀ hsep hzero hweak
    change lam ≤ 2 * ((Sec2.slopeZero E).toReal - derivWithin E (Iio h) h) at hc
    have hd := hE.convexOn.hasDerivWithinAt_leftDeriv_of_mem_interior
      (show h ∈ interior (Ici (0 : ℝ)) by simpa only [interior_Ici, mem_Ioi] using hh)
    have hsec := hE.convexOn.slope_le_of_hasDerivWithinAt_Iio (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      hh.le hh hd
    simp only [slope_def_field, hE.map_zero, sub_zero] at hsec
    apply EReal.coe_le_coe_iff.mpr
    exact (hE.quotient_mono hr hrh).trans (hsec.trans (by linarith))
  have hInf := (hub.trans_lt (EReal.coe_lt_top _)).ne
  have hreal := EReal.coe_toReal hInf (Sec2.bot_lt_slopeInf E).ne'
  have h0 := EReal.coe_toReal (Sec2.slopeZero_lt_top E).ne hzero
  have hhi := EReal.coe_le_coe_iff.mp (hreal.le.trans hub)
  have hlo := EReal.coe_le_coe_iff.mp (h0.le.trans ((Sec2.slopeZero_le_slopeInf E).trans hreal.ge))
  refine ⟨hInf, by linarith, by linarith, ?_⟩
  rintro rfl c hc
  exact le_antisymm (Sec2.le_mul_of_slopeInf_le hE.map_zero (by simpa using hub) hc)
    (Sec2.mul_le_of_le_slopeZero hE.map_zero h0.le hc)

section ConvexBody

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Theorem 3.13. On a compact convex body with nonempty interior and diameter above π/2,
weak SHK convexity forces finite recession slope, the sharp upper bound and linearity at λ=0.
The reference measure is an additive Haar volume induced on the subtype. -/
theorem necessary_on_compact_convex {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hzero : Sec2.slopeZero E ≠ ⊥) {lam : ℝ} :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦
      relaxedEnergy E hE ref ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE ref _)) lam →
      Sec2.slopeInf E ≠ ⊤ ∧ lam ≤ 2 * ((Sec2.slopeZero E).toReal - (Sec2.slopeInf E).toReal) ∧
      2 * ((Sec2.slopeZero E).toReal - (Sec2.slopeInf E).toReal) ≤ 0 ∧
      (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = (Sec2.slopeZero E).toReal * c) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap ((↑) : K → Y)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  exact necessary_of_unbounded_block_heights hE ref hzero (exists_separated_blocks_of_diam m hK hconv hopen hdiam)

/-- The upper sharpness assertion in Corollary 3.14(iii): at the LMS normalization
Λ = 2e₀, a strictly larger sphere constant fails even for weak geodesic convexity. -/
theorem not_weaklyConvex_above_sharp_rate {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hzero : Sec2.slopeZero E ≠ ⊥) {Λ lam : ℝ} (hΛ : Λ = 2 * (Sec2.slopeZero E).toReal)
    (hgt : Λ - 2 * (Sec2.slopeInf E).toReal < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦
      relaxedEnergy E hE ref ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE ref _)) lam := by
  dsimp only
  intro hweak
  have h := (necessary_on_compact_convex hK hconv hopen hdiam m hE hzero hweak).2.1
  linarith

end ConvexBody

section UnboundedDerivative

open Filter Topology

/-- One pair of strictly separated positive blocks rules out every weak SHK convexity rate
if E(c)/√c → 0 and E(c)/c → −∞ at zero. The reference measure may have atoms. -/
theorem not_weaklyConvex_of_singular_slopes {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hflat : Tendsto (fun c ↦ E c / Real.sqrt c) (𝓝[>] 0) (𝓝 0))
    (hsteep : Tendsto (fun c ↦ E c / c) (𝓝[>] 0) atBot)
    (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hA₀ : m A ≠ 0) (hB₀ : m B ≠ 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) (lam : ℝ) :
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure X ↦
      relaxedEnergy E hE m ρ.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m _)) lam := by
  intro hweak
  obtain ⟨hl, hq⟩ := Sec3.reactionEnergyProfile_singular_slopes hE hflat hsteep
    (inv_pos.mpr (ENNReal.toReal_pos hA₀ (measure_ne_top _ _)))
    (inv_pos.mpr (ENNReal.toReal_pos hB₀ (measure_ne_top _ _)))
  exact Sec3.not_convexOn_of_singular_second_order (half_pos Real.pi_pos) hl hq lam
    (convexOn_reactionEnergyProfile_of_weak hE m hA hB hA₀ hB₀ hsep hweak)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Remark 3.15(a). Every positive-power density c^p with p > 1 fails weak SHK
semiconvexity on a compact convex body of diameter greater than π/2. -/
theorem not_weaklyConvex_rpow {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p) (lam : ℝ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hE := Sec3.isEnergyDensity_rpow hp
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy _ hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam := by
  dsimp only
  intro hweak
  obtain ⟨hzero, hinf⟩ := Sec3.rpow_endpoint_slopes hp
  exact (necessary_on_compact_convex hK hconv hopen hdiam m (Sec3.isEnergyDensity_rpow hp)
    (hzero.trans_ne (by simp)) hweak).1 hinf

/-- The compact-body form of the infinite negative slope test. -/
theorem not_weaklyConvex_singular_on_compact_convex {K : Set Y} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hflat : Tendsto (fun c ↦ E c / Real.sqrt c) (𝓝[>] 0) (𝓝 0))
    (hsteep : Tendsto (fun c ↦ E c / c) (𝓝[>] 0) atBot) (lam : ℝ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy E hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap ((↑) : K → Y)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  obtain ⟨A, B, hA, hB, ha, hb, hab, _⟩ := exists_separated_blocks_of_diam m hK hconv hopen
    hdiam 1 zero_lt_one
  exact not_weaklyConvex_of_singular_slopes hE hflat hsteep ref hA hB ha hb hab lam

/-- Remark 3.15(b). Boltzmann entropy fails every weak SHK convexity rate on a large body. -/
theorem not_weaklyConvex_entropy {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] (lam : ℝ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hE := Sec3.isEnergyDensity_mul_log
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy _ hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam :=
  not_weaklyConvex_singular_on_compact_convex hK hconv hopen hdiam m Sec3.isEnergyDensity_mul_log
    Sec3.mul_log_zero_slopes.1 Sec3.mul_log_zero_slopes.2 lam

/-- Remark 3.15(c). For 1/2 < q < 1, the energy with density −c^q fails even weak SHK
semiconvexity on a large body, in every dimension. -/
theorem not_weaklyConvex_neg_rpow {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < Metric.diam K)
    (m : Measure Y) [m.IsAddHaarMeasure] {q : ℝ} (hq : 1 / 2 < q) (hq₁ : q < 1) (lam : ℝ) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap ((↑) : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hE := Sec3.isEnergyDensity_neg_rpow (by linarith : 0 < q) hq₁.le
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy _ hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam :=
  not_weaklyConvex_singular_on_compact_convex hK hconv hopen hdiam m _
    (Sec3.neg_rpow_zero_slopes hq hq₁).1 (Sec3.neg_rpow_zero_slopes hq hq₁).2 lam

end UnboundedDerivative

end EVIPaper.SHKMeasure

namespace EVIPaper.SHKMeasure

/-! codex. Upper bounds on weak SHK convexity for the Section 4 examples. -/

open MeasureTheory Set Sec4

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {K : Set Y}
  (hK : IsCompact K) (hconv : Convex ℝ K) (hopen : (interior K).Nonempty)
  (hdiam : Real.pi / 2 < Metric.diam K) (m : Measure Y) [m.IsAddHaarMeasure]

include hconv hopen hdiam

/-- Substitution of finite endpoint slopes into the separated-block bound. -/
private theorem not_weaklyConvex_of_computed_slopes {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    {a b lam : ℝ} (ha : Sec2.slopeZero F = (a : EReal)) (hb : Sec2.slopeInf F = (b : EReal))
    (hgt : 2 * (a - b) < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦ relaxedEnergy F hF ref ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF ref _)) lam := by
  apply not_weaklyConvex_above_sharp_rate hK hconv hopen hdiam m hF
    (ha.trans_ne (EReal.coe_ne_bot _)) (Λ := 2 * a) (by rw [ha, EReal.toReal_coe])
  simpa only [hb, EReal.toReal_coe, mul_sub] using hgt

/-- For the rational kernel in its ambient dimension every sphere constant above `-2` fails. -/
theorem not_weaklyConvex_kernel_above_neg_two (hd : 0 < Module.finrank ℝ Y)
    {lam : ℝ} (hgt : -2 < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hF := isEnergyDensity_kernel hd.ne'
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦ relaxedEnergy _ hF ref ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF ref _)) lam :=
  not_weaklyConvex_of_computed_slopes hK hconv hopen hdiam m (isEnergyDensity_kernel hd.ne')
    (slopeZero_kernel hd.ne') (slopeInf_kernel hd.ne') (by linarith)

/-- For the complete Bernstein class no weak sphere constant exceeds minus twice the
mixing mass. The upper bound also holds with arbitrary real drift. -/
theorem not_weaklyConvex_bernstein_above_neg_two_mass (hd : 0 < Module.finrank ℝ Y)
    (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : ∀ᵐ b ∂σ, 0 < b) (β : ℝ)
    {lam : ℝ} (hgt : -2 * σ.real univ < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hF := isEnergyDensity_bernstein hd.ne' hσ β
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦ relaxedEnergy _ hF ref ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF ref _)) lam :=
  not_weaklyConvex_of_computed_slopes hK hconv hopen hdiam m (isEnergyDensity_bernstein hd.ne' hσ β)
    (slopeZero_bernstein hd.ne' hσ β) (slopeInf_bernstein hd.ne' hσ β) (by linarith)

/-- The shifted power `1-(1+c)^q` rules out every weak SHK rate above `-2q` on a large
body. This supplies the upper half of sharpness in cases (b) and (c) of the shifted-power theorem. -/
theorem not_weaklyConvex_shifted_above_neg_two_mul {q lam : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hgt : -2 * q < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let hF := isEnergyDensity_shifted hq hq'.le
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦ relaxedEnergy _ hF ref ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF ref _)) lam :=
  not_weaklyConvex_of_computed_slopes hK hconv hopen hdiam m (isEnergyDensity_shifted hq hq'.le)
    (slopeZero_shifted hq hq'.le) (slopeInf_shifted hq hq') (by linarith)

/-- The arctangent example has no weak SHK rate above `-2`. In dimension one this
matches the strong convexity rate. -/
theorem not_weaklyConvex_arcE_above_neg_two {lam : ℝ} (hgt : -2 < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦
      relaxedEnergy arcE isEnergyDensity_arcE ref ν.toHKMeasure
        (energyNegative_ne_top_of_finite_reference isEnergyDensity_arcE ref _)) lam :=
  not_weaklyConvex_of_computed_slopes hK hconv hopen hdiam m isEnergyDensity_arcE
    slopeZero_arcE slopeInf_arcE (by linarith)

/-- The density `√(1+c²)-1` has no weak SHK rate above `-2`. In dimension one this
matches the strong convexity rate. -/
theorem not_weaklyConvex_sqE_above_neg_two {lam : ℝ} (hgt : -2 < lam) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → Y)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ν : SHKMeasure K ↦
      relaxedEnergy sqE isEnergyDensity_sqE ref ν.toHKMeasure
        (energyNegative_ne_top_of_finite_reference isEnergyDensity_sqE ref _)) lam :=
  not_weaklyConvex_of_computed_slopes hK hconv hopen hdiam m isEnergyDensity_sqE
    slopeZero_sqE slopeInf_sqE (by linarith)

end EVIPaper.SHKMeasure
