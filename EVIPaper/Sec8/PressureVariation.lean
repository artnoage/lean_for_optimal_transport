module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec2.MS.Slope
public import EVIPaper.Found.E.LETMongeProblem
import Mathlib.Tactic

/-! The metric part of the pressure test in D2–D3, Lemma 4.1, on actual probability measures.
The spatial displacement may vanish on all the mass. Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology EVIPaper.Sec2 LogEntropyTransport
open scoped NNReal ContDiff

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

omit [CompleteSpace X] in
/-- A feasible deterministic transport costs at most its mean squared displacement in HK. -/
theorem hk_sq_le_integral_displacement (μ : SHKMeasure X) {T : X → X}
    (hT : AEMeasurable T μ.toProbabilityMeasure.toMeasure)
    (h2 : Integrable (fun x ↦ dist x (T x) ^ 2) μ.toProbabilityMeasure.toMeasure) :
    hkDistance μ.toHKMeasure (SHKMeasure.mk (μ.toProbabilityMeasure.map T)).toHKMeasure ^ 2 ≤
      ∫ x, dist x (T x) ^ 2 ∂μ.toProbabilityMeasure.toMeasure := by
  let ν := SHKMeasure.mk (μ.toProbabilityMeasure.map T)
  have hpush : transportGrowthMeasure μ.toProbabilityMeasure.toMeasure T (fun _ ↦ 1) =
      ν.toProbabilityMeasure.toMeasure := by simp [ν, transportGrowthMeasure, ← Pi.one_def]
  obtain ⟨hi, hc⟩ := integrable_and_hkDistance_sq_le_mongeCost_of_push
    (μ := μ.toProbabilityMeasure.toFiniteMeasure) (ν := ν.toProbabilityMeasure.toFiniteMeasure)
    hT measurable_const.aemeasurable hpush
  apply hc.trans
  apply integral_mono hi h2
  intro x
  have hm : 0 ≤ min (dist x (T x)) (Real.pi / 2) := le_min dist_nonneg (by positivity)
  have hs := pow_le_pow_left₀ hm (min_le_left (dist x (T x)) (Real.pi / 2)) 2
  have ht := Real.one_sub_sq_div_two_le_cos (x := min (dist x (T x)) (Real.pi / 2))
  simp only [NNReal.coe_one, one_pow, mul_one, hopfLaxCos]
  linarith

private theorem chord_majorant_hasDerivAt (b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (t * b / 2)) b 0 := by
  have hi := ((hasDerivAt_id (0 : ℝ)).mul_const b).div_const 2
  have ha : HasDerivAt Real.arcsin 1 (0 * b / 2) := by
    simpa using (Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num))
  convert (ha.comp 0 hi).const_mul 2 using 1
  simp
  ring

/-- The energy drop divided by the step is bounded by the product of the metric slope and
the first-order HK displacement bound. The conversion to SHK has derivative exactly one. -/
theorem pressure_drop_le_slope_mul {φ : SHKMeasure X → EReal} (hbot : NeverBot φ)
    {μ : SHKMeasure X} (hμ : μ ∈ dom φ) {u : ℝ → SHKMeasure X} {I b : ℝ}
    (hfinite : metricSlope φ μ < ⊤)
    (hdom : ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ dom φ)
    (hchord : ∀ᶠ t in 𝓝[>] (0 : ℝ), hkDistance μ.toHKMeasure (u t).toHKMeasure ≤ t * b)
    (hdrop : Tendsto (fun t ↦ ((φ μ).toReal - (φ (u t)).toReal) / t) (𝓝[>] 0) (𝓝 I)) :
    I ≤ (metricSlope φ μ).toReal * b := by
  let g := fun t : ℝ ↦ 2 * Real.arcsin (t * b / 2)
  have hder : HasDerivAt g b 0 := chord_majorant_hasDerivAt b
  have hg0 : g 0 = 0 := by simp [g]
  have upper : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist μ (u t) ≤ g t := by
    filter_upwards [hchord] with t ht
    rw [SHKMeasure.sphere.dist_eq_two_arcsin]
    exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (by
      change hkDistance μ.toHKMeasure (u t).toHKMeasure / 2 ≤ t * b / 2
      linarith)) (by positivity)
  have hu : Tendsto u (𝓝[>] 0) (𝓝 μ) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_comm _ μ]
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hder.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hg0] at hlim
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) upper hlim
  have hg : Tendsto (fun t ↦ g t / t) (𝓝[>] 0) (𝓝 b) := by
    simpa [slope_fun_def_field, hg0] using (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2
  let R := (metricSlope φ μ).toReal
  have hR0 : 0 ≤ R := EReal.toReal_nonneg (metricSlope_nonneg φ μ)
  have hR : (R : EReal) = metricSlope φ μ :=
    EReal.coe_toReal hfinite.ne (EReal.bot_lt_zero.trans_le (metricSlope_nonneg φ μ)).ne'
  have hc (c : ℝ) (h : R < c) : I ≤ c * b := by
    have hlocal := eventually_le_of_metricSlope_lt hbot hμ (c := c)
      (hR ▸ EReal.coe_lt_coe_iff.mpr h)
    apply le_of_tendsto_of_tendsto hdrop (tendsto_const_nhds.mul hg)
    filter_upwards [hu.eventually hlocal, hdom, upper, self_mem_nhdsWithin] with t ht hd hu' ht0
    have hx := (ht hd).trans (mul_le_mul_of_nonneg_left hu' (hR0.trans h.le))
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hx (le_of_lt ht0)
  have hlim : Tendsto (fun c : ℝ ↦ c * b) (𝓝[>] R) (𝓝 (R * b)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const b
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with c h using hc c h

section Spatial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]

/-- Smooth vector fields with closed support inside the interior of the compact domain. -/
def IsInteriorPressureTest (K : Set V) (ξ : V → V) : Prop :=
  ContDiff ℝ ∞ ξ ∧ tsupport ξ ⊆ interior K

/-- Distributional pairing of the pressure with the divergence of a test field. -/
noncomputable def pressurePairing (m : Measure K) (w : K → ℝ) (ξ : V → V) : ℝ :=
  ∫ x, w x * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap ∂m

omit [FiniteDimensional ℝ V] [BorelSpace V] [CompactSpace K] in
private theorem pressurePairing_neg (m : Measure K) (w : K → ℝ) (ξ : V → V) :
    pressurePairing m w (-ξ) = -pressurePairing m w ξ := by
  simp [pressurePairing, fderiv_neg, integral_neg]

end Spatial

section CompactInteriorTests

-- Compactly supported tests on closed domains, by antigravity and codex.
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Smooth compactly supported vector fields with closed support inside `interior Ω`.
This is the natural test space for distributional pressure gradients on arbitrary
(possibly unbounded) Euclidean domains `Ω`. -/
def IsCompactInteriorPressureTest (Ω : Set V) (ξ : V → V) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ interior Ω

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- On a compact domain `K`, compactly supported interior tests coincide with
`IsInteriorPressureTest K`. -/
theorem isCompactInteriorPressureTest_iff_of_compact {K : Set V} (hK : IsCompact K) (ξ : V → V) :
    IsCompactInteriorPressureTest K ξ ↔ IsInteriorPressureTest K ξ := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2⟩
  · intro h
    exact ⟨h.1, hK.of_isClosed_subset (isClosed_tsupport ξ) (h.2.trans interior_subset), h.2⟩

/-- The pushforward and energy derivative (4.3) for a specified class of interior tests. -/
def HasPressureFirstVariationFor {Ω : Set V} (tests : (V → V) → Prop)
    (ref : Measure Ω) (φ : SHKMeasure Ω → EReal) (w : SHKMeasure Ω → Ω → ℝ) : Prop :=
  ∀ μ ∈ dom φ, ∀ ξ : V → V, tests ξ →
    ∃ T : ℝ → Ω → Ω,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), AEMeasurable (T t) μ.toProbabilityMeasure.toMeasure ∧
        (∀ᵐ x ∂μ.toProbabilityMeasure.toMeasure, (T t x : V) = (x : V) + t • ξ x) ∧
        SHKMeasure.mk (μ.toProbabilityMeasure.map (T t)) ∈ dom φ) ∧
      Tendsto (fun t ↦ ((φ μ).toReal -
        (φ ⟨μ.toProbabilityMeasure.map (T t)⟩).toReal) / t)
        (𝓝[>] 0) (𝓝 (pressurePairing ref (w μ) ξ))

/-- The analytic first-variation input (4.3) on an arbitrary (possibly unbounded) domain `Ω`,
tested against compactly supported smooth interior vector fields. -/
def HasCompactPressureFirstVariation {Ω : Set V} (ref : Measure Ω) (φ : SHKMeasure Ω → EReal)
    (w : SHKMeasure Ω → Ω → ℝ) : Prop :=
  HasPressureFirstVariationFor (IsCompactInteriorPressureTest Ω) ref φ w

/-- Lemma 4.1, inequality (4.1), on an arbitrary closed Euclidean domain `Ω` using compactly
supported smooth interior test fields. -/
theorem compactPressure_pairing_le_shk_slope {Ω : Set V} [hΩ : IsClosed Ω]
    {ref : Measure Ω} {φ : SHKMeasure Ω → EReal} {w : SHKMeasure Ω → Ω → ℝ}
    (hvar : HasCompactPressureFirstVariation ref φ w) (hbot : NeverBot φ)
    {μ : SHKMeasure Ω} (hμ : μ ∈ dom φ) (hf : metricSlope φ μ < ⊤) {ξ : V → V}
    (hξ : IsCompactInteriorPressureTest Ω ξ) :
    |pressurePairing ref (w μ) ξ| ≤ (metricSlope φ μ).toReal *
      Real.sqrt (∫ x : Ω, ‖ξ x‖ ^ 2 ∂μ.toProbabilityMeasure.toMeasure) := by
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  have oneSign (η : V → V) (hη : IsCompactInteriorPressureTest Ω η) :
      pressurePairing ref (w μ) η ≤ (metricSlope φ μ).toReal *
        Real.sqrt (∫ x : Ω, ‖η x‖ ^ 2 ∂μ.toProbabilityMeasure.toMeasure) := by
    obtain ⟨T, hT, hd⟩ := hvar μ hμ η hη
    let u (t : ℝ) := SHKMeasure.mk (μ.toProbabilityMeasure.map (T t))
    let I := ∫ x : Ω, ‖η x‖ ^ 2 ∂μ.toProbabilityMeasure.toMeasure
    have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨B, hB⟩ := hη.2.1.exists_bound_of_continuous hη.1.continuous
    have hi : Integrable (fun x : Ω ↦ ‖η x‖ ^ 2) μ.toProbabilityMeasure.toMeasure := by
      refine (integrable_const (B ^ 2)).mono'
        ((hη.1.continuous.comp continuous_subtype_val).norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
    apply pressure_drop_le_slope_mul (u := u) hbot hμ hf (hT.mono fun _ h ↦ h.2.2) _ hd
    filter_upwards [hT, self_mem_nhdsWithin] with t ht htpos
    have heq : (fun x : Ω ↦ dist x (T t x) ^ 2) =ᵐ[μ.toProbabilityMeasure.toMeasure]
        (fun x : Ω ↦ t ^ 2 * ‖η x‖ ^ 2) := by
      filter_upwards [ht.2.1] with x hx
      change dist (x : V) ((T t x : Ω) : V) ^ 2 = _
      rw [hx, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, mul_pow]
    have hcost := hk_sq_le_integral_displacement μ ht.1 ((hi.const_mul _).congr heq.symm)
    rw [integral_congr_ae heq, integral_const_mul] at hcost
    change hkDistance μ.toHKMeasure (u t).toHKMeasure ^ 2 ≤ t ^ 2 * I at hcost
    apply le_of_sq_le_sq _ (mul_nonneg (le_of_lt htpos) (Real.sqrt_nonneg I))
    rwa [mul_pow, Real.sq_sqrt hI]
  have hneg : IsCompactInteriorPressureTest Ω (-ξ) :=
    ⟨hξ.1.neg, hξ.2.1.neg, by simpa using hξ.2.2⟩
  exact abs_le.mpr ⟨by
    have h := oneSign (-ξ) hneg
    simp only [pressurePairing_neg, Pi.neg_apply, norm_neg] at h
    linarith, oneSign ξ hξ⟩

end CompactInteriorTests

section Spatial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]

/-- The analytic change-of-variables input (4.3). The perturbation is the pushforward by
`x ↦ x + t • ξ x` for small positive times. No distance or slope bound is assumed. -/
def HasPressureFirstVariation (m : Measure K) (φ : SHKMeasure K → EReal)
    (w : SHKMeasure K → K → ℝ) : Prop :=
  HasPressureFirstVariationFor (IsInteriorPressureTest K) m φ w

/-- The dual definition of the BV variation bound on the interior of the domain. -/
def PressureVariationLE (m : Measure K) (w : K → ℝ) (B : ℝ) : Prop :=
  ∀ ξ : V → V, IsInteriorPressureTest K ξ → (∀ x : K, ‖ξ x‖ ≤ 1) →
    |pressurePairing m w ξ| ≤ B

/-- Lemma 4.1, inequality (4.1), from the first variation of the energy. Both signs and
the case of a vector field with zero weighted norm are included. -/
theorem pressure_pairing_le_shk_slope {m : Measure K} {φ : SHKMeasure K → EReal}
    {w : SHKMeasure K → K → ℝ} (hvar : HasPressureFirstVariation m φ w) (hbot : NeverBot φ)
    {μ : SHKMeasure K} (hμ : μ ∈ dom φ) (hf : metricSlope φ μ < ⊤) {ξ : V → V}
    (hξ : IsInteriorPressureTest K ξ) :
    |pressurePairing m (w μ) ξ| ≤ (metricSlope φ μ).toReal *
      Real.sqrt (∫ x : K, ‖ξ x‖ ^ 2 ∂μ.toProbabilityMeasure.toMeasure) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let : IsClosed K := hK.isClosed
  exact compactPressure_pairing_le_shk_slope (Ω := K) (ref := m) (φ := φ) (w := w)
    (fun ν hν η hη ↦ hvar ν hν η ⟨hη.1, hη.2.2⟩) hbot hμ hf
    ((isCompactInteriorPressureTest_iff_of_compact hK ξ).2 hξ)

/-- Lemma 4.1, the total variation estimate. The reference is used for the divergence
pairing and the unit-mass probability is used for the speed norm. -/
theorem pressure_variation_le_shk_slope {m : Measure K} {φ : SHKMeasure K → EReal}
    {w : SHKMeasure K → K → ℝ} (hvar : HasPressureFirstVariation m φ w) (hbot : NeverBot φ)
    {μ : SHKMeasure K} (hμ : μ ∈ dom φ) (hf : metricSlope φ μ < ⊤) :
    PressureVariationLE m (w μ) (metricSlope φ μ).toReal := by
  intro ξ hξ hunit
  have hcont : Continuous (fun x : K ↦ ‖ξ x‖ ^ 2) :=
    (hξ.1.continuous.comp continuous_subtype_val).norm.pow 2
  have hle : (∫ x : K, ‖ξ x‖ ^ 2 ∂μ.toProbabilityMeasure.toMeasure) ≤ 1 := by
    calc
      _ ≤ ∫ _ : K, (1 : ℝ) ∂μ.toProbabilityMeasure.toMeasure :=
        integral_mono (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun x ↦ by nlinarith [hunit x, norm_nonneg (ξ x)]
      _ = 1 := by simp
  calc
    _ ≤ _ := pressure_pairing_le_shk_slope hvar hbot hμ hf hξ
    _ ≤ (metricSlope φ μ).toReal * 1 := mul_le_mul_of_nonneg_left
      (by simpa using Real.sqrt_le_sqrt hle) (EReal.toReal_nonneg (metricSlope_nonneg φ μ))
    _ = _ := mul_one _

end Spatial

end EVIPaper.Sec8
