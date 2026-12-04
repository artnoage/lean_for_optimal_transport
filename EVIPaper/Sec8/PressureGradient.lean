module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureJacobian
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic

/-! Weighted Riesz representation of the interior pressure gradient (D2–D3, Lemma 4.1).
The representation gives an actual integrable weak derivative even for densities which vanish.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2
open scoped RealInnerProductSpace ContDiff ENNReal

private theorem riesz_of_linear_test_bound {G H : Type*} [AddCommGroup G] [Module ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : G →ₗ[ℝ] H) (J : G →ₗ[ℝ] ℝ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ x, ‖J x‖ ≤ s * ‖T x‖) :
    ∃ v : H, ‖v‖ ≤ s ∧ ∀ x, ⟪v, T x⟫ = J x := by
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr T.surjective_rangeRestrict)
  have hTR (z : T.range) : T (R z) = (z : H) :=
    congrArg Subtype.val (DFunLike.congr_fun hR z)
  let F := J.comp R
  have hb (z : T.range) : ‖F z‖ ≤ s * ‖z‖ := by
    change ‖J (R z)‖ ≤ s * ‖(z : H)‖
    rw [← hTR z]
    exact h (R z)
  let f : StrongDual ℝ T.range := F.mkContinuous s hb
  obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq T.range f
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact f.opNorm_le_bound hs hb
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    change g ((T.rangeRestrict x : T.range) : H) = _
    rw [hg]
    change J (R (T.rangeRestrict x)) = J x
    have he := h (R (T.rangeRestrict x) - x)
    rw [map_sub, map_sub, hTR] at he
    change ‖J (R (T.rangeRestrict x)) - J x‖ ≤ s * ‖T x - T x‖ at he
    simp only [sub_self, norm_zero, mul_zero,
      norm_le_zero_iff, sub_eq_zero] at he
    exact he

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

-- The compact-support argument on closed domains is due to antigravity. Integrated by codex.
omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem IsCompactInteriorPressureTest.hasCompactSupport_divergence {Ω : Set V} {ξ : V → V}
    (hξ : IsCompactInteriorPressureTest Ω ξ) :
    HasCompactSupport (fun x : V ↦ LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap) := by
  refine HasCompactSupport.of_support_subset_isCompact hξ.2.1 ?_
  intro x hx
  by_contra hnot
  apply hx
  simp only [fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.toLinearMap_zero, map_zero]

omit [MeasurableSpace V] [BorelSpace V] in
theorem IsCompactInteriorPressureTest.continuous_divergence {Ω : Set V} {ξ : V → V}
    (hξ : IsCompactInteriorPressureTest Ω ξ) :
    Continuous (fun x : V ↦ LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap) := by
  have h1 : (fun x : V ↦ LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap) =
      fun x : V ↦ fderiv ℝ (fun M : V →L[ℝ] V ↦ M.det) 1 (fderiv ℝ ξ x) := by
    funext x
    exact (fderiv_det_endomorphism_one_apply (fderiv ℝ ξ x)).symm
  rw [h1]
  exact (fderiv ℝ (fun M : V →L[ℝ] V ↦ M.det) 1).continuous.comp
    (hξ.1.continuous_fderiv (by norm_num))

private def compactPressureTests (Ω : Set V) : Submodule ℝ (V → V) where
  carrier := {ξ | IsCompactInteriorPressureTest Ω ξ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun {ξ η} h k ↦
    ⟨h.1.add k.1, h.2.1.add k.2.1, (tsupport_add ξ η).trans (union_subset h.2.2 k.2.2)⟩
  smul_mem' := fun a ξ h ↦
    ⟨h.1.const_smul a, h.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ ↦ a) ξ).trans h.2.2⟩

/-- An interior distribution bounded on vector tests in the `L²(ν)` norm has an
`L²(ν)` representative with the same bound. Author: codex. -/
theorem weakGradient_of_test_bound {Ω : Set V} (ref ν : Measure Ω) [IsFiniteMeasure ν]
    {w : Ω → ℝ} (hw : Integrable w ref) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      |pressurePairing ref w ξ| ≤ B * Real.sqrt (∫ x : Ω, ‖ξ x‖ ^ 2 ∂ν)) :
    ∃ v : Lp V 2 ν, ‖v‖ ≤ B ∧ ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ref w ξ = ∫ x : Ω, ⟪v x, ξ x⟫ ∂ν := by
  let Q := compactPressureTests Ω
  let div (ξ : Q) (x : Ω) := LinearMap.trace ℝ V (fderiv ℝ (ξ : V → V) (x : V)).toLinearMap
  have hc (ξ : Q) : Continuous (div ξ) :=
    (ξ.property.continuous_divergence).comp continuous_subtype_val
  have hi (ξ : Q) : Integrable (fun x ↦ w x * div ξ x) ref := by
    obtain ⟨B, hB⟩ := (ξ.property.hasCompactSupport_divergence).exists_bound_of_continuous
      (ξ.property.continuous_divergence)
    exact hw.mul_bdd (hc ξ).aestronglyMeasurable (ae_of_all _ fun x ↦ hB x)
  let ξΩ (ξ : Q) (x : Ω) := (ξ : V → V) x
  have hlp (ξ : Q) : MemLp (ξΩ ξ) 2 ν := by
    obtain ⟨B, hB⟩ := ξ.property.2.1.exists_bound_of_continuous ξ.property.1.continuous
    exact MemLp.of_bound (ξ.property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable
      B (ae_of_all _ fun x ↦ hB x)
  let T : Q →ₗ[ℝ] Lp V 2 ν := {
    toFun := fun ξ ↦ (hlp ξ).toLp _
    map_add' := fun ξ η ↦ (hlp ξ).toLp_add (hlp η)
    map_smul' := fun a ξ ↦ MemLp.toLp_const_smul a (hlp ξ) }
  let J : Q →ₗ[ℝ] ℝ := {
    toFun := fun ξ ↦ -pressurePairing ref w ξ
    map_add' := by
      intro ξ η
      have he (x : Ω) : div (ξ + η) x = div ξ x + div η x := by
        change LinearMap.trace ℝ V (fderiv ℝ ((ξ : V → V) + (η : V → V)) (x : V)).toLinearMap = _
        rw [fderiv_add (ξ.property.1.differentiable (by norm_num) _)
          (η.property.1.differentiable (by norm_num) _)]
        exact map_add ..
      change -(∫ x, w x * div (ξ + η) x ∂ref) = _
      simp only [he, mul_add, integral_add (hi ξ) (hi η), neg_add]
      rfl
    map_smul' := by
      intro a ξ
      have he (x : Ω) : div (a • ξ) x = a * div ξ x := by
        change LinearMap.trace ℝ V (fderiv ℝ (a • (ξ : V → V)) (x : V)).toLinearMap = _
        rw [fderiv_const_smul (ξ.property.1.differentiable (by norm_num) _) a]
        exact map_smul ..
      change -(∫ x, w x * div (a • ξ) x ∂ref) = a * (-(∫ x, w x * div ξ x ∂ref))
      simp only [he, mul_left_comm (w _) a, integral_const_mul, mul_neg] }
  have heval (ξ : Q) : (T ξ : Ω → V) =ᵐ[ν] ξΩ ξ := (hlp ξ).coeFn_toLp
  have hnorm (ξ : Q) : ‖T ξ‖ = Real.sqrt (∫ x : Ω, ‖ξΩ ξ x‖ ^ 2 ∂ν) := by
    have hs := real_inner_self_eq_norm_sq (T ξ)
    rw [MeasureTheory.L2.inner_def] at hs
    simp only [real_inner_self_eq_norm_sq] at hs
    rw [integral_congr_ae ((heval ξ).mono (fun x hx ↦ congrArg (fun y : V ↦ ‖y‖ ^ 2) hx))] at hs
    rw [hs, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨v, hv, hvξ⟩ := riesz_of_linear_test_bound T J hB (by
    intro ξ
    change ‖-pressurePairing ref w ξ‖ ≤ B * ‖T ξ‖
    rw [norm_neg, Real.norm_eq_abs, hnorm]
    exact bound ξ ξ.property)
  refine ⟨v, hv, fun ξ hξ ↦ ?_⟩
  let a : Q := ⟨ξ, hξ⟩
  calc
    _ = ⟪v, T a⟫ := (hvξ a).symm
    _ = ∫ x, ⟪v x, ξ x⟫ ∂ν := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae ((heval a).mono fun x hx ↦ congrArg (inner ℝ (v x)) hx)

/-- Weighted Riesz representation (Lemma 4.1) on an arbitrary closed Euclidean domain `Ω`
against compactly supported smooth interior test fields. -/
theorem compactPressure_weak_gradient_le_shk_slope {Ω : Set V} [hΩ : IsClosed Ω]
    {ref : Measure Ω} {φ : SHKMeasure Ω → EReal} {w : SHKMeasure Ω → Ω → ℝ}
    (hvar : HasCompactPressureFirstVariation ref φ w) (hbot : NeverBot φ)
    {μ : SHKMeasure Ω} (hμ : μ ∈ dom φ) (hf : metricSlope φ μ < ⊤) (hw : Integrable (w μ) ref)
    {r : Ω → ℝ} (hm : Measurable r) (hr : ∀ x, 0 ≤ r x)
    (hρ : μ.toProbabilityMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (r x))) :
    ∃ v : Lp V 2 μ.toProbabilityMeasure.toMeasure,
      ‖v‖ ≤ (metricSlope φ μ).toReal ∧ Integrable (fun x ↦ r x • v x) ref ∧
      (∫ x, ‖r x • v x‖ ∂ref) ≤ (metricSlope φ μ).toReal ∧
      ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
        -pressurePairing ref (w μ) ξ = ∫ x : Ω, ⟪r x • v x, ξ x⟫ ∂ref := by
  let ν := μ.toProbabilityMeasure.toMeasure
  obtain ⟨v, hv, htest⟩ := weakGradient_of_test_bound ref ν hw
    (EReal.toReal_nonneg (metricSlope_nonneg φ μ))
    (fun ξ hξ ↦ compactPressure_pairing_le_shk_slope hvar hbot hμ hf hξ)
  have hiν : Integrable (fun x ↦ v x) ν := (Lp.memLp v).integrable (by norm_num)
  have hfinite : ∀ᵐ x ∂ref, ENNReal.ofReal (r x) < ⊤ := ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)
  have hchange (g : Ω → ℝ) : (∫ x, g x ∂ν) = ∫ x, r x * g x ∂ref := by
    rw [show ν = ref.withDensity _ from hρ,
      integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal hfinite]
    simp only [ENNReal.toReal_ofReal (hr _), smul_eq_mul]
  have hgrad : Integrable (fun x ↦ r x • v x) ref := by
    change Integrable (fun x ↦ v x) μ.toProbabilityMeasure.toMeasure at hiν
    rw [hρ, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal hfinite] at hiν
    simpa only [ENNReal.toReal_ofReal (hr _)] using hiν
  refine ⟨v, hv, hgrad, ?_, ?_⟩
  · have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := (v : Ω → V))
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [Lp.norm_def] at hv
    apply le_trans _ hv
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr _), ← hchange]
    rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable v),
      ← eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable v)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top v).ne hle
  · intro ξ hξ
    rw [htest ξ hξ, hchange]
    simp only [real_inner_smul_left]

variable {K : Set V} [CompactSpace K]

/-- The full weak-gradient conclusion of Lemma 4.1 in the integral definition on the
interior. The gradient equals the density times an L² vector field for the probability.
In particular it vanishes on vacuum and its L¹ norm is bounded by the SHK slope. -/
theorem pressure_weak_gradient_le_shk_slope {m : Measure K} {φ : SHKMeasure K → EReal}
    {w : SHKMeasure K → K → ℝ} (hvar : HasPressureFirstVariation m φ w) (hbot : NeverBot φ)
    {μ : SHKMeasure K} (hμ : μ ∈ dom φ) (hf : metricSlope φ μ < ⊤) (hw : Integrable (w μ) m)
    {r : K → ℝ} (hm : Measurable r) (hr : ∀ x, 0 ≤ r x)
    (hρ : μ.toProbabilityMeasure.toMeasure = m.withDensity (fun x ↦ ENNReal.ofReal (r x))) :
    ∃ v : Lp V 2 μ.toProbabilityMeasure.toMeasure,
      ‖v‖ ≤ (metricSlope φ μ).toReal ∧ Integrable (fun x ↦ r x • v x) m ∧
      (∫ x, ‖r x • v x‖ ∂m) ≤ (metricSlope φ μ).toReal ∧
      ∀ ξ : V → V, IsInteriorPressureTest K ξ →
        -pressurePairing m (w μ) ξ = ∫ x : K, ⟪r x • v x, ξ x⟫ ∂m := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let : IsClosed K := hK.isClosed
  obtain ⟨v, hv, hg, hnorm, htest⟩ := compactPressure_weak_gradient_le_shk_slope (Ω := K)
    (ref := m) (φ := φ) (w := w) (fun ν hν ξ hξ ↦ hvar ν hν ξ ⟨hξ.1, hξ.2.2⟩)
    hbot hμ hf hw hm hr hρ
  exact ⟨v, hv, hg, hnorm, fun ξ hξ ↦ htest ξ ((isCompactInteriorPressureTest_iff_of_compact hK ξ).2 hξ)⟩

end EVIPaper.Sec8
