module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureSobolev
public import EVIPaper.Sec8.PressureVariation
import EVIPaper.Found.M.SeparatedBlocks
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-! Equation (4.5) for closed domains, its invariance properties, and the one-dimensional endpoint.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace Convolution

/-! ## The inequality under rescaling and isometries -/

section ClosedDomainSobolevAPI

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The inhomogeneous `W^{1,1}` Sobolev inequality (4.5) on a subset `Ω ⊆ V` (intended for closed,
possibly unbounded Euclidean domains), tested against compactly supported smooth interior vector
fields `IsCompactInteriorPressureTest Ω`. Includes the `d = 1` endpoint `domainSobolevExponent 1 = ⊤`. -/
def HasClosedDomainSobolev {Ω : Set V} (ref : Measure Ω) (d : ℕ) (CS κ : ℝ) : Prop :=
  ∀ (w : Ω → ℝ), Integrable w ref → (∀ x, 0 ≤ w x) → ∀ g : Ω → V, Integrable g ref →
    (∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ref w ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref) →
    eLpNorm w (domainSobolevExponent d) ref ≤
      ENNReal.ofReal (CS * ((∫ x, ‖g x‖ ∂ref) + κ * ∫ x, w x ∂ref))

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- On a compact domain `K`, `HasClosedDomainSobolev` coincides identically with `HasDomainSobolev`. -/
theorem hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact
    {K : Set V} (hK : IsCompact K) (ref : Measure K) (d : ℕ) (CS κ : ℝ) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    HasClosedDomainSobolev ref d CS κ ↔ HasDomainSobolev ref d CS κ := by
  intro _
  constructor
  · intro h w hw hw0 g hg hweak
    exact h w hw hw0 g hg fun ξ hξ ↦
      hweak ξ ((isCompactInteriorPressureTest_iff_of_compact hK ξ).1 hξ)
  · intro h w hw hw0 g hg hweak
    exact h w hw hw0 g hg fun ξ hξ ↦
      hweak ξ ((isCompactInteriorPressureTest_iff_of_compact hK ξ).2 hξ)

theorem domainSobolevExponent_one : domainSobolevExponent 1 = ⊤ := by
  simp [domainSobolevExponent]

theorem domainSobolevExponent_eq_div {d : ℕ} (hd : 2 ≤ d) :
    domainSobolevExponent d = ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : (1 : ℝ≥0∞) - (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((d : ℝ) - 1) / (d : ℝ)) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      show (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((d : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos hd0, ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_sub _ (inv_nonneg.mpr hd0.le)]
    congr 1
    field_simp [hd0.ne']
  rw [domainSobolevExponent, h1, ← ENNReal.ofReal_inv_of_pos (div_pos hd1 hd0), inv_div]

theorem domainSobolevExponent_toReal_inv {d : ℕ} (hd : 1 ≤ d) :
    1 / (domainSobolevExponent d).toReal = ((d : ℝ) - 1) / (d : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp [domainSobolevExponent_one]
  · have hd2' : 2 ≤ d := hd2
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2'
      linarith
    rw [domainSobolevExponent_eq_div hd2', ENNReal.toReal_ofReal (div_pos hd0 hd1).le, one_div_div]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Scaling a reference measure by a positive finite constant `c` preserves `HasClosedDomainSobolev`,
multiplying `CS` by `c ^ (-(1 / d))` and keeping `κ` unchanged (valid for all `d ≥ 1`, including
the `d = 1` `L^∞` endpoint). -/
theorem hasClosedDomainSobolev_smul {Ω : Set V} {ref : Measure Ω} {d : ℕ} (hd : 1 ≤ d)
    {CS κ : ℝ} (_hCS : 0 ≤ CS) {c : ℝ≥0} (hc : 0 < c)
    (hsob : HasClosedDomainSobolev ref d CS κ) :
    HasClosedDomainSobolev ((c : ℝ≥0∞) • ref) d (CS * (c : ℝ) ^ (-(1 / (d : ℝ)))) κ := by
  intro w hw hw0 g hg hweak
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hcR : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hw_ref : Integrable w ref := (integrable_smul_measure hc_ne hc_top).mp hw
  have hg_ref : Integrable g ref := (integrable_smul_measure hc_ne hc_top).mp hg
  have hweak_ref : ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ref w ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref := by
    intro ξ hξ
    have h := hweak ξ hξ
    simp only [pressurePairing, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] at h
    have h1 : (c : ℝ) * (-∫ x, w x * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap ∂ref) =
        (c : ℝ) * ∫ x, ⟪g x, ξ x⟫ ∂ref := by linarith only [h]
    exact mul_left_cancel₀ hcR.ne' h1
  have hbase := hsob w hw_ref hw0 g hg_ref hweak_ref
  have hint_eq : (∫ x, ‖g x‖ ∂((c : ℝ≥0∞) • ref)) + κ * ∫ x, w x ∂((c : ℝ≥0∞) • ref) =
      (c : ℝ) * ((∫ x, ‖g x‖ ∂ref) + κ * ∫ x, w x ∂ref) := by
    simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
    ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcoeff_eq :
      CS * (c : ℝ) ^ (-(1 / (d : ℝ))) *
          ((∫ x, ‖g x‖ ∂((c : ℝ≥0∞) • ref)) + κ * ∫ x, w x ∂((c : ℝ≥0∞) • ref)) =
      (c : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (CS * ((∫ x, ‖g x‖ ∂ref) + κ * ∫ x, w x ∂ref)) := by
    rw [hint_eq]
    have hpow : (c : ℝ) ^ (-(1 / (d : ℝ))) * (c : ℝ) = (c : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (c : ℝ)]
      rw [← Real.rpow_add hcR]
      congr 1
      field_simp [hd_pos.ne']
      ring
    calc CS * (c : ℝ) ^ (-(1 / (d : ℝ))) * ((c : ℝ) * ((∫ x, ‖g x‖ ∂ref) + κ * ∫ x, w x ∂ref))
        = ((c : ℝ) ^ (-(1 / (d : ℝ))) * (c : ℝ)) * (CS * ((∫ x, ‖g x‖ ∂ref) + κ * ∫ x, w x ∂ref)) := by ring
      _ = _ := by rw [hpow]
  rw [hcoeff_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hcR.le _)]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [domainSobolevExponent_one, Nat.cast_one, sub_self, zero_div, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    rw [eLpNorm_smul_measure_of_ne_zero hc_ne]
    simp only [ENNReal.div_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_smul]
    rwa [domainSobolevExponent_one] at hbase
  · rw [eLpNorm_smul_measure_of_ne_zero hc_ne, ENNReal.toReal_div, ENNReal.toReal_one,
      domainSobolevExponent_toReal_inv hd, smul_eq_mul]
    have hcrpow : (c : ℝ≥0∞) ^ (((d : ℝ) - 1) / (d : ℝ)) =
        ENNReal.ofReal ((c : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))) := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos hcR]
    rw [hcrpow]
    gcongr

/-- Transferring `HasClosedDomainSobolev` backwards across a linear isometry equivalence
`e : V ≃ₗᵢ[ℝ] W` (with standard `volume` on both `V` and `W`). -/
theorem hasClosedDomainSobolev_of_linearIsometryEquiv
    (e : V ≃ₗᵢ[ℝ] W) {Ω : Set V} [hΩ : IsClosed Ω] {d : ℕ} {CS κ : ℝ}
    (hsob : HasClosedDomainSobolev
      ((volume : Measure W).comap (Subtype.val : (e '' Ω) → W)) d CS κ) :
    HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : Ω → V)) d CS κ := by
  have he_mp : MeasurePreserving e (volume : Measure V) (volume : Measure W) :=
    e.measurePreserving
  have hΩW : IsClosed (e '' Ω) := e.toHomeomorph.isClosedMap Ω hΩ
  let refV := (volume : Measure V).comap (Subtype.val : Ω → V)
  let refW := (volume : Measure W).comap (Subtype.val : (e '' Ω) → W)
  have hinv_mem : ∀ y : ↥(e '' Ω), e.symm y.1 ∈ Ω := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
  let eΩ : Ω ≃ᵐ ↥(e '' Ω) :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      measurable_toFun := ((e.continuous.comp continuous_subtype_val).subtype_mk (fun x ↦ ⟨x.1, x.2, rfl⟩)).measurable
      measurable_invFun := ((e.symm.continuous.comp continuous_subtype_val).subtype_mk hinv_mem).measurable }
  have heΩ_mp : MeasurePreserving eΩ refV refW := by
    refine ⟨eΩ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply eΩ.measurable hs,
      comap_subtype_coe_apply hΩ.measurableSet,
      comap_subtype_coe_apply hΩW.measurableSet]
    have himg : Subtype.val '' (eΩ ⁻¹' s) = e ⁻¹' (Subtype.val '' s) := by
      ext x
      constructor
      · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
        exact ⟨eΩ ⟨x, hx⟩, hmem, rfl⟩
      · rintro ⟨⟨y, hy⟩, hmem, hxy⟩
        have hxΩ : x ∈ Ω := by
          rcases hy with ⟨x', hx', hx'y⟩
          have : e x = e x' := hxy.symm.trans hx'y.symm
          rwa [e.injective this]
        refine ⟨⟨x, hxΩ⟩, ?_, rfl⟩
        change eΩ ⟨x, hxΩ⟩ ∈ s
        have : eΩ ⟨x, hxΩ⟩ = ⟨y, hy⟩ := Subtype.ext hxy.symm
        rwa [this]
    rw [himg, ← Measure.map_apply e.continuous.measurable
      ((MeasurableEmbedding.subtype_coe hΩW.measurableSet).measurableSet_image.mpr hs),
      he_mp.map_eq]
  intro w hw hw0 g hg hweak
  let wW : ↥(e '' Ω) → ℝ := fun y ↦ w (eΩ.symm y)
  let gW : ↥(e '' Ω) → W := fun y ↦ e (g (eΩ.symm y))
  have hwW_int : Integrable wW refW :=
    (heΩ_mp.symm.integrable_comp_of_integrable hw)
  have hwW_nn : ∀ y, 0 ≤ wW y := fun y ↦ hw0 (eΩ.symm y)
  have hgW_int : Integrable gW refW :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (heΩ_mp.symm.integrable_comp_of_integrable hg)
  have hweakW : ∀ η : W → W, IsCompactInteriorPressureTest (e '' Ω) η →
      -pressurePairing refW wW η = ∫ y : ↥(e '' Ω), ⟪gW y, η y⟫ ∂refW := by
    intro η hη
    let ξ : V → V := fun x ↦ e.symm (η (e x))
    have hξ_test : IsCompactInteriorPressureTest Ω ξ := by
      refine ⟨(e.symm.toContinuousLinearEquiv.contDiff.comp (hη.1.comp e.toContinuousLinearEquiv.contDiff)),
        ?_, ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hη.2.1.image e.symm.continuous) ?_
        intro x hx
        have hηex : η (e x) ≠ 0 := fun h0 ↦ hx (by simp [ξ, h0])
        exact ⟨e x, subset_tsupport η hηex, e.symm_apply_apply x⟩
      · have hsupp : tsupport ξ ⊆ e.symm '' tsupport η := by
          refine closure_minimal ?_ (e.symm.toHomeomorph.isClosedMap _ (isClosed_tsupport η))
          intro x hx
          have hηex : η (e x) ≠ 0 := fun h0 ↦ hx (by simp [ξ, h0])
          exact ⟨e x, subset_tsupport η hηex, e.symm_apply_apply x⟩
        refine hsupp.trans ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_int : y ∈ interior (⇑e.toHomeomorph '' Ω) := hη.2.2 hy
        rw [← e.toHomeomorph.image_interior Ω] at hy_int
        rcases hy_int with ⟨x, hx, rfl⟩
        simpa using hx
    have htrace : ∀ x : V,
        LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap =
          LinearMap.trace ℝ W (fderiv ℝ η (e x)).toLinearMap := by
      intro x
      have hfd1 : HasFDerivAt (fun z ↦ η (e z))
          ((fderiv ℝ η (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) x :=
        (hη.1.differentiable (by norm_num) (e x)).hasFDerivAt.comp x
          e.toContinuousLinearEquiv.hasFDerivAt
      have hfd2 : HasFDerivAt ξ
          (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((fderiv ℝ η (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) x :=
        e.symm.toContinuousLinearEquiv.hasFDerivAt.comp x hfd1
      rw [hfd2.fderiv]
      change LinearMap.trace ℝ V (e.symm.toLinearEquiv.conj (fderiv ℝ η (e x)).toLinearMap) = _
      exact LinearMap.trace_conj' (fderiv ℝ η (e x)).toLinearMap e.symm.toLinearEquiv
    have hpair : pressurePairing refW wW η = pressurePairing refV w ξ := by
      unfold pressurePairing
      rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(e '' Ω) ↦
        wW y * LinearMap.trace ℝ W (fderiv ℝ η (y : W)).toLinearMap)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [wW, eΩ, MeasurableEquiv.symm_apply_apply, htrace]
      rfl
    have hrhs : ∫ y : ↥(e '' Ω), ⟪gW y, η y⟫ ∂refW = ∫ x : Ω, ⟪g x, ξ x⟫ ∂refV := by
      rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(e '' Ω) ↦ ⟪gW y, η y⟫)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [gW, ξ, eΩ, MeasurableEquiv.symm_apply_apply]
      change ⟪e (g x), η (e x.1)⟫ = ⟪g x, e.symm (η (e x.1))⟫
      rw [← e.inner_map_map (g x) (e.symm (η (e x.1))), e.apply_symm_apply]
    rw [hpair, hrhs]
    exact hweak ξ hξ_test
  have hres := hsob wW hwW_int hwW_nn gW hgW_int hweakW
  have heLp : eLpNorm w (domainSobolevExponent d) refV =
      eLpNorm wW (domainSobolevExponent d) refW := by
    have := eLpNorm_comp_measurePreserving (p := domainSobolevExponent d) hwW_int.aestronglyMeasurable heΩ_mp
    simpa only [Function.comp_def, wW, MeasurableEquiv.symm_apply_apply] using this
  have hint_g : ∫ y, ‖gW y‖ ∂refW = ∫ x, ‖g x‖ ∂refV := by
    rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(e '' Ω) ↦ ‖gW y‖)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [gW]
  have hint_w : ∫ y, wW y ∂refW = ∫ x, w x ∂refV := by
    rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding wW]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [wW]
  rw [heLp, ← hint_g, ← hint_w]
  exact hres

/-- Translation invariance of `HasClosedDomainSobolev` for `volume` on `V`. -/
theorem hasClosedDomainSobolev_of_translation
    (x₀ : V) {Ω : Set V} [hΩ : IsClosed Ω] {d : ℕ} {CS κ : ℝ}
    (hsob : HasClosedDomainSobolev
      ((volume : Measure V).comap (Subtype.val : ((fun x : V ↦ x - x₀) '' Ω) → V)) d CS κ) :
    HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : Ω → V)) d CS κ := by
  let tr : V ≃ₜ V := Homeomorph.subRight x₀
  have htr_mp : MeasurePreserving tr (volume : Measure V) (volume : Measure V) :=
    measurePreserving_sub_right volume x₀
  have hΩ' : IsClosed (tr '' Ω) := tr.isClosedMap Ω hΩ
  let refV := (volume : Measure V).comap (Subtype.val : Ω → V)
  let ref' := (volume : Measure V).comap (Subtype.val : (tr '' Ω) → V)
  have hinv_mem : ∀ y : ↥(tr '' Ω), y.1 + x₀ ∈ Ω := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; simpa [tr, ← hxy] using hx
  let eΩ : Ω ≃ᵐ ↥(tr '' Ω) :=
    { toFun := fun x ↦ ⟨x.1 - x₀, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨y.1 + x₀, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel_right y.1 x₀)
      measurable_toFun := ((continuous_subtype_val.sub continuous_const).subtype_mk (fun x ↦ ⟨x.1, x.2, rfl⟩)).measurable
      measurable_invFun := ((continuous_subtype_val.add continuous_const).subtype_mk hinv_mem).measurable }
  have heΩ_mp : MeasurePreserving eΩ refV ref' := by
    refine ⟨eΩ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply eΩ.measurable hs,
      comap_subtype_coe_apply hΩ.measurableSet,
      comap_subtype_coe_apply hΩ'.measurableSet]
    have himg : Subtype.val '' (eΩ ⁻¹' s) = tr ⁻¹' (Subtype.val '' s) := by
      ext x
      constructor
      · rintro ⟨⟨x, hx⟩, hmem, rfl⟩
        exact ⟨eΩ ⟨x, hx⟩, hmem, rfl⟩
      · rintro ⟨⟨y, hy⟩, hmem, hxy⟩
        have hxΩ : x ∈ Ω := by
          rcases hy with ⟨x', hx', hx'y⟩
          have : tr x = tr x' := hxy.symm.trans hx'y.symm
          rwa [tr.injective this]
        refine ⟨⟨x, hxΩ⟩, ?_, rfl⟩
        change eΩ ⟨x, hxΩ⟩ ∈ s
        have : eΩ ⟨x, hxΩ⟩ = ⟨y, hy⟩ := Subtype.ext hxy.symm
        rwa [this]
    rw [himg, ← Measure.map_apply tr.continuous.measurable
      ((MeasurableEmbedding.subtype_coe hΩ'.measurableSet).measurableSet_image.mpr hs),
      htr_mp.map_eq]
  intro w hw hw0 g hg hweak
  let w' : ↥(tr '' Ω) → ℝ := fun y ↦ w (eΩ.symm y)
  let g' : ↥(tr '' Ω) → V := fun y ↦ g (eΩ.symm y)
  have hw'_int : Integrable w' ref' := heΩ_mp.symm.integrable_comp_of_integrable hw
  have hg'_int : Integrable g' ref' := heΩ_mp.symm.integrable_comp_of_integrable hg
  have hweak' : ∀ η : V → V, IsCompactInteriorPressureTest (tr '' Ω) η →
      -pressurePairing ref' w' η = ∫ y : ↥(tr '' Ω), ⟪g' y, η y⟫ ∂ref' := by
    intro η hη
    let ξ : V → V := fun x ↦ η (x - x₀)
    have hξ_test : IsCompactInteriorPressureTest Ω ξ := by
      refine ⟨hη.1.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (hη.2.1.image tr.symm.continuous) ?_
        intro x hx
        exact ⟨x - x₀, subset_tsupport η hx, sub_add_cancel x x₀⟩
      · have hsupp : tsupport ξ ⊆ tr.symm '' tsupport η := by
          refine closure_minimal ?_ (tr.symm.isClosedMap _ (isClosed_tsupport η))
          intro x hx
          exact ⟨x - x₀, subset_tsupport η hx, sub_add_cancel x x₀⟩
        refine hsupp.trans ?_
        rintro _ ⟨y, hy, rfl⟩
        have hy_int : y ∈ interior (tr '' Ω) := hη.2.2 hy
        rw [← tr.image_interior Ω] at hy_int
        rcases hy_int with ⟨x, hx, rfl⟩
        simpa [tr] using hx
    have hfd : ∀ x : V, fderiv ℝ ξ x = fderiv ℝ η (x - x₀) := fun x ↦ by
      have h1 : HasFDerivAt ξ ((fderiv ℝ η (x - x₀)).comp (ContinuousLinearMap.id ℝ V)) x :=
        (hη.1.differentiable (by norm_num) (x - x₀)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const x₀)
      simpa using h1.fderiv
    have hpair : pressurePairing ref' w' η = pressurePairing refV w ξ := by
      unfold pressurePairing
      rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(tr '' Ω) ↦
        w' y * LinearMap.trace ℝ V (fderiv ℝ η (y : V)).toLinearMap)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [w', eΩ, hfd]
    have hrhs : ∫ y : ↥(tr '' Ω), ⟪g' y, η y⟫ ∂ref' = ∫ x : Ω, ⟪g x, ξ x⟫ ∂refV := by
      rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(tr '' Ω) ↦ ⟪g' y, η y⟫)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [g', ξ, eΩ]
    rw [hpair, hrhs]
    exact hweak ξ hξ_test
  have hres := hsob w' hw'_int (fun y ↦ hw0 (eΩ.symm y)) g' hg'_int hweak'
  have heLp : eLpNorm w (domainSobolevExponent d) refV =
      eLpNorm w' (domainSobolevExponent d) ref' := by
    have := eLpNorm_comp_measurePreserving (p := domainSobolevExponent d) hw'_int.aestronglyMeasurable heΩ_mp
    simpa only [Function.comp_def, w', MeasurableEquiv.symm_apply_apply] using this
  have hint_g : ∫ y, ‖g' y‖ ∂ref' = ∫ x, ‖g x‖ ∂refV := by
    rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding (fun y : ↥(tr '' Ω) ↦ ‖g' y‖)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [g']
  have hint_w : ∫ y, w' y ∂ref' = ∫ x, w x ∂refV := by
    rw [← heΩ_mp.integral_comp eΩ.measurableEmbedding w']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [w']
  rw [heLp, ← hint_g, ← hint_w]
  exact hres

/-- Reduction of `HasClosedDomainSobolev` for an arbitrary additive Haar measure `m` on `V`
to standard `volume` on `V`, multiplying `CS` by `(addHaarScalarFactor m volume) ^ (-1 / d)`. -/
theorem hasClosedDomainSobolev_of_volume
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} [hΩ : IsClosed Ω]
    {d : ℕ} (hd : 1 ≤ d) {CS κ : ℝ} (hCS : 0 ≤ CS)
    (hsob : HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : Ω → V)) d CS κ) :
    HasClosedDomainSobolev (m.comap (Subtype.val : Ω → V)) d
      (CS * (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (d : ℝ)))) κ := by
  let c : ℝ≥0 := Measure.addHaarScalarFactor m (volume : Measure V)
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m (volume : Measure V)
  have hm_eq : m = (c : ℝ≥0∞) • (volume : Measure V) :=
    Measure.isAddLeftInvariant_eq_smul_of_regular m (volume : Measure V)
  have hcomap_eq : m.comap (Subtype.val : Ω → V) =
      (c : ℝ≥0∞) • ((volume : Measure V).comap (Subtype.val : Ω → V)) := by
    ext s hs
    rw [hm_eq, comap_subtype_coe_apply hΩ.measurableSet, Measure.smul_apply, Measure.smul_apply,
      comap_subtype_coe_apply hΩ.measurableSet]
  rw [hcomap_eq]
  exact hasClosedDomainSobolev_smul hd hCS hc hsob

end ClosedDomainSobolevAPI

/-! ## Mollification of the weak gradient -/

namespace DomainSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Zero extension of a function on a subset `Ω ⊆ E` to all of `E`. -/
noncomputable def zeroExt {F : Type*} [Zero F] {Ω : Set E} (f : Ω → F) (x : E) : F := by
  classical
  exact if hx : x ∈ Ω then f ⟨x, hx⟩ else 0

theorem integrable_zeroExt {F : Type*} [NormedAddCommGroup F] {Ω : Set E} [hΩ : IsClosed Ω]
    {f : Ω → F} (hf : Integrable f ((volume : Measure E).comap (Subtype.val : Ω → E))) :
    Integrable (zeroExt f) (volume : Measure E) := by
  classical
  have hmap : ((volume : Measure E).comap (Subtype.val : Ω → E)).map (Subtype.val : Ω → E) =
      (volume : Measure E).restrict Ω := map_comap_subtype_coe hΩ.measurableSet volume
  have hcomp : zeroExt f ∘ (Subtype.val : Ω → E) = f := by
    funext x; simp [zeroExt]
  have hintΩ : IntegrableOn (zeroExt f) Ω (volume : Measure E) := by
    rw [IntegrableOn, ← hmap, (MeasurableEmbedding.subtype_coe hΩ.measurableSet).integrable_map_iff,
      hcomp]
    exact hf
  exact hintΩ.integrable_of_forall_notMem_eq_zero fun x hx ↦ by simp [zeroExt, dite_eq_right hx]

theorem integral_zeroExt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} [hΩ : IsClosed Ω] (f : Ω → F) :
    ∫ x, zeroExt f x ∂(volume : Measure E) =
      ∫ x : Ω, f x ∂((volume : Measure E).comap (Subtype.val : Ω → E)) := by
  classical
  have hind : Ω.indicator (zeroExt f) = zeroExt f := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, zeroExt, dite_eq_right hx]
  rw [← hind, integral_indicator hΩ.measurableSet, ← integral_subtype_comap hΩ.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [zeroExt]

/-- Young's `L¹` inequality for convolution with a normalized smooth bump `φ.normed volume`. -/
private theorem lintegral_norm_convolution_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ContDiffBump (0 : E)) {f : E → F} (hf : Integrable f (volume : Measure E)) :
    ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ∂volume ≤
      ∫⁻ x, ‖f x‖ₑ ∂volume := by
  let η : E → ℝ := φ.normed (volume : Measure E)
  have hη_nn : ∀ y, 0 ≤ η y := φ.nonneg_normed
  have hη_int : ∫⁻ y, ENNReal.ofReal (η y) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (ae_of_all _ hη_nn),
      φ.integral_normed, ENNReal.ofReal_one]
  have hpt : ∀ x : E,
      ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ≤
        ∫⁻ y, ENNReal.ofReal (η y) * ‖f (x - y)‖ₑ ∂volume := by
    intro x
    change ‖∫ y, η y • f (x - y) ∂volume‖ₑ ≤ _
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun y ↦ ?_
    rw [enorm_smul, Real.enorm_eq_ofReal (hη_nn y)]
  calc ∫⁻ x, ‖(η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x‖ₑ ∂volume
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (η y) * ‖f (x - y)‖ₑ ∂volume ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (η y) * ‖f (x - y)‖ₑ ∂volume ∂volume := by
        refine lintegral_lintegral_swap ?_
        have h1 : AEMeasurable (fun p : E × E ↦ ENNReal.ofReal (η p.2))
            (volume.prod volume) :=
          ((φ.continuous_normed.measurable.ennreal_ofReal).comp measurable_snd).aemeasurable
        have h2 : AEMeasurable (fun p : E × E ↦ ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
          hf.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
            ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := volume)).comp
              (MeasureTheory.measurePreserving_sub_prod (volume : Measure E) volume).quasiMeasurePreserving)
        exact h1.mul h2
    _ = ∫⁻ y, ENNReal.ofReal (η y) * ∫⁻ x, ‖f x‖ₑ ∂volume ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun z ↦ ‖f z‖ₑ) y]
    _ = (∫⁻ y, ENNReal.ofReal (η y) ∂volume) * ∫⁻ x, ‖f x‖ₑ ∂volume :=
        lintegral_mul_const' _ _ (by
          have : ∫⁻ x, ‖f x‖ₑ ∂volume < ⊤ := hf.hasFiniteIntegral
          exact this.ne)
    _ = ∫⁻ x, ‖f x‖ₑ ∂volume := by rw [hη_int, one_mul]

/-- Convolution of a signed function with an interior weak gradient. The derivative
identity holds on every ball on which the convolution sees only the interior. codex. -/
theorem fderiv_mollified_of_weak_gradient {Ω : Set E} [hΩ : IsClosed Ω]
    {w : Ω → ℝ} (hw : Integrable w ((volume : Measure E).comap (Subtype.val : Ω → E)))
    {g : Ω → E} (hg : Integrable g ((volume : Measure E).comap (Subtype.val : Ω → E)))
    (hweak : ∀ ξ : E → E, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ((volume : Measure E).comap (Subtype.val : Ω → E)) w ξ =
        ∫ x : Ω, ⟪g x, ξ x⟫ ∂((volume : Measure E).comap (Subtype.val : Ω → E)))
    (φ : ContDiffBump (0 : E)) :
    let W : E → ℝ := zeroExt w
    let G : E → E := zeroExt g
    let η : E → ℝ := φ.normed volume
    let Wφ : E → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    let Gφ : E → E := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
    ∀ x : E, closedBall x φ.rOut ⊆ interior Ω → ∀ v : E, fderiv ℝ Wφ x v = ⟪Gφ x, v⟫ := by
  intro W G η Wφ Gφ
  have hW_int : Integrable W (volume : Measure E) := integrable_zeroExt hw
  have hG_int : Integrable G (volume : Measure E) := integrable_zeroExt hg
  intro x hball v
  have hfd := (φ.hasCompactSupport_normed (μ := (volume : Measure E))).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (μ := (volume : Measure E)) (n := 1))
    hW_int.locallyIntegrable x
  rw [hfd.fderiv]
  have heval : ((fderiv ℝ η ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL E, volume] W) x) v =
      ∫ y, fderiv ℝ η (x - y) v * W y ∂volume := by
    rw [convolution_eq_swap]
    have hconv_ex := ((φ.hasCompactSupport_normed (μ := (volume : Measure E))).fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E)
      ((φ.contDiff_normed (μ := (volume : Measure E))).continuous_fderiv one_ne_zero)
      hW_int.locallyIntegrable x
    have hconv_ex' : Integrable (fun t ↦ ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E)
        (fderiv ℝ η (x - t)) (W t)) volume := by
      have hswap := ((Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
        (Homeomorph.subLeft x).measurableEmbedding).mpr hconv_ex
      simpa only [Function.comp_def, sub_sub_cancel] using hswap
    rw [ContinuousLinearMap.integral_apply hconv_ex']
    rfl
  rw [heval]
  -- Construct interior test field `ξ y = η (x - y) • v`.
  let ξ : E → E := fun y ↦ η (x - y) • v
  have hψ_cont : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦ η (x - y)) :=
    (φ.contDiff_normed (n := (⊤ : ℕ∞))).comp (contDiff_const.sub contDiff_id)
  have hψ_supp : tsupport (fun y : E ↦ η (x - y)) ⊆ closedBall x φ.rOut := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    have hy' : x - y ∈ Function.support η := hy
    rw [φ.support_normed_eq, mem_ball_zero_iff] at hy'
    rw [mem_closedBall, dist_eq_norm_sub']
    exact hy'.le
  have hξ_test : IsCompactInteriorPressureTest Ω ξ :=
    ⟨hψ_cont.smul contDiff_const,
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x φ.rOut)
        ((subset_tsupport _).trans hψ_supp)).smul_right,
      (tsupport_smul_subset_left _ _).trans (hψ_supp.trans hball)⟩
  have hdiv : ∀ y : E, LinearMap.trace ℝ E (fderiv ℝ ξ y).toLinearMap = -(fderiv ℝ η (x - y) v) := by
    intro y
    have hsub : HasFDerivAt (fun z : E ↦ x - z) (-(ContinuousLinearMap.id ℝ E)) y := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
      rw [zero_sub] at h1
      exact h1
    have hη_d : HasFDerivAt (fun z : E ↦ η (x - z))
        (-(fderiv ℝ η (x - y))) y := by
      have h1 : HasFDerivAt (fun z : E ↦ η (x - z))
          ((fderiv ℝ η (x - y)).comp (-(ContinuousLinearMap.id ℝ E))) y :=
        ((φ.contDiff_normed (μ := (volume : Measure E)) (n := 1)).differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hsub
      rwa [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at h1
    have hξ_d : HasFDerivAt ξ ((-(fderiv ℝ η (x - y))).smulRight v) y := hη_d.smul_const v
    rw [hξ_d.fderiv]
    have hlm : ((-(fderiv ℝ η (x - y))).smulRight v).toLinearMap =
        (-(fderiv ℝ η (x - y)).toLinearMap).smulRight v := by
      ext u; simp
    rw [hlm, LinearMap.trace_smulRight]
    simp
  have hpair : ∫ y, fderiv ℝ η (x - y) v * W y ∂volume =
      -pressurePairing ((volume : Measure E).comap (Subtype.val : Ω → E)) w ξ := by
    unfold pressurePairing
    rw [← integral_neg, ← integral_zeroExt]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    classical
    dsimp [W, zeroExt]
    split_ifs with hy
    · rw [hdiv y]; ring
    · simp
  rw [hpair, hweak ξ hξ_test]
  -- Evaluate `∫_Ω ⟪g y, η (x - y) • v⟫ = ⟪Gφ x, v⟫`.
  have hG_conv_int : Integrable (fun y ↦ η (x - y) • G y) volume := by
    have h1 := (φ.hasCompactSupport_normed (μ := (volume : Measure E))).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.continuous_normed (μ := (volume : Measure E)))
      hG_int.locallyIntegrable x
    have hswap := (Measure.measurePreserving_sub_left (volume : Measure E) x).integrable_comp_emb
      (g := fun y ↦ ContinuousLinearMap.lsmul ℝ ℝ (η y) (G (x - y)))
      (Homeomorph.subLeft x).measurableEmbedding
    simpa only [Function.comp_def, sub_sub_cancel, ContinuousLinearMap.lsmul_apply] using hswap.mpr h1
  calc ∫ y : Ω, ⟪g y, ξ y⟫ ∂(volume.comap Subtype.val)
      = ∫ y, ⟪G y, η (x - y) • v⟫ ∂volume := by
          rw [← integral_zeroExt]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          classical
          dsimp [G, ξ, zeroExt]
          split_ifs <;> simp
    _ = ∫ y, ⟪η (x - y) • G y, v⟫ ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [real_inner_smul_right, real_inner_smul_left]
    _ = ⟪∫ y, η (x - y) • G y ∂volume, v⟫ := by
          calc ∫ y, ⟪η (x - y) • G y, v⟫ ∂volume
              = ∫ y, (innerSL ℝ v) (η (x - y) • G y) ∂volume :=
                integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
            _ = (innerSL ℝ v) (∫ y, η (x - y) • G y ∂volume) :=
                (innerSL ℝ v).integral_comp_comm hG_conv_int
            _ = ⟪∫ y, η (x - y) • G y ∂volume, v⟫ := real_inner_comm _ _
    _ = ⟪Gφ x, v⟫ := by
          congr 1
          dsimp [Gφ]
          rw [convolution_eq_swap]
          rfl

/-- Scalar convolution with a normalized bump preserves nonnegativity, `L¹`, and smoothness, and
wherever `closedBall x φ.rOut ⊆ interior Ω` its Fréchet derivative equals `⟪G_φ x, ·⟫`. -/
theorem mollified_weak_gradient_eq {Ω : Set E} [hΩ : IsClosed Ω]
    {w : Ω → ℝ} (hw : Integrable w ((volume : Measure E).comap (Subtype.val : Ω → E)))
    (hw0 : ∀ x, 0 ≤ w x)
    {g : Ω → E} (hg : Integrable g ((volume : Measure E).comap (Subtype.val : Ω → E)))
    (hweak : ∀ ξ : E → E, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ((volume : Measure E).comap (Subtype.val : Ω → E)) w ξ =
        ∫ x : Ω, ⟪g x, ξ x⟫ ∂((volume : Measure E).comap (Subtype.val : Ω → E)))
    (φ : ContDiffBump (0 : E)) :
    let W : E → ℝ := zeroExt w
    let G : E → E := zeroExt g
    let η : E → ℝ := φ.normed volume
    let Wφ : E → ℝ := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    let Gφ : E → E := η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G
    ContDiff ℝ (⊤ : ℕ∞) Wφ ∧
    (∀ x, 0 ≤ Wφ x) ∧
    (∫⁻ x, ENNReal.ofReal (Wφ x) ∂volume ≤ ENNReal.ofReal (∫ x : Ω, w x ∂(volume.comap Subtype.val))) ∧
    (∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume ≤ ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val))) ∧
    (∀ x : E, closedBall x φ.rOut ⊆ interior Ω → ∀ v : E, fderiv ℝ Wφ x v = ⟪Gφ x, v⟫) := by
  intro W G η Wφ Gφ
  have hW_int : Integrable W (volume : Measure E) := integrable_zeroExt hw
  have hG_int : Integrable G (volume : Measure E) := integrable_zeroExt hg
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ by
    classical
    dsimp [W, zeroExt]
    split_ifs with hx
    · exact hw0 ⟨x, hx⟩
    · exact le_rfl
  have hWφ_smooth : ContDiff ℝ (⊤ : ℕ∞) Wφ :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hW_int.locallyIntegrable
  have hWφ_nn : ∀ x, 0 ≤ Wφ x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (φ.nonneg_normed y) (hW_nn (x - y))
  have hWφ_L1 : ∫⁻ x, ENNReal.ofReal (Wφ x) ∂volume ≤
      ENNReal.ofReal (∫ x : Ω, w x ∂(volume.comap Subtype.val)) := by
    have h1 := lintegral_norm_convolution_le φ hW_int
    have hL : (∫⁻ x, ‖Wφ x‖ₑ ∂volume) = ∫⁻ x, ENNReal.ofReal (Wφ x) ∂volume :=
      lintegral_congr fun x ↦ Real.enorm_eq_ofReal (hWφ_nn x)
    have hR : (∫⁻ x, ‖W x‖ₑ ∂volume) =
        ENNReal.ofReal (∫ x : Ω, w x ∂(volume.comap Subtype.val)) := by
      calc (∫⁻ x, ‖W x‖ₑ ∂volume)
          = ∫⁻ x, ENNReal.ofReal (W x) ∂volume := lintegral_congr fun x ↦ Real.enorm_eq_ofReal (hW_nn x)
        _ = ENNReal.ofReal (∫ x, W x ∂volume) :=
              (ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ hW_nn)).symm
        _ = ENNReal.ofReal (∫ x : Ω, w x ∂(volume.comap Subtype.val)) := by rw [integral_zeroExt]
    rwa [hL, hR] at h1
  have hGφ_L1 : ∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume ≤
      ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val)) := by
    have h1 := lintegral_norm_convolution_le φ hG_int
    have hL : (∫⁻ x, ‖Gφ x‖ₑ ∂volume) = ∫⁻ x, ENNReal.ofReal ‖Gφ x‖ ∂volume :=
      lintegral_congr fun x ↦ (ofReal_norm (Gφ x)).symm
    have hR : (∫⁻ x, ‖G x‖ₑ ∂volume) =
        ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val)) := by
      calc (∫⁻ x, ‖G x‖ₑ ∂volume)
          = ENNReal.ofReal (∫ x, ‖G x‖ ∂volume) := (ofReal_integral_norm_eq_lintegral_enorm hG_int).symm
        _ = ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val)) := by
              have hne : (fun x ↦ ‖G x‖) = zeroExt (fun x : Ω ↦ ‖g x‖) := by
                classical
                funext x; dsimp [G, zeroExt]; split_ifs <;> simp
              rw [hne, integral_zeroExt]
    rwa [hL, hR] at h1
  exact ⟨hWφ_smooth, hWφ_nn, hWφ_L1, hGφ_L1, fderiv_mollified_of_weak_gradient hw hg hweak φ⟩

end DomainSobolev

open DomainSobolev

/-! ## The one-dimensional endpoint -/

section DimOneSobolev

/-- Pairwise oscillation bound in dimension 1 on any closed convex subset `Ω ⊆ ℝ`:
on a full-measure subset `S ⊆ interior Ω`, `|w x₁ - w x₂| ≤ ∫_Ω ‖g‖`. -/
private theorem dim_one_oscillation_bound {Ω : Set ℝ} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω)
    {w : Ω → ℝ} (hw : Integrable w ((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)))
    (hw0 : ∀ x, 0 ≤ w x)
    {g : Ω → ℝ} (hg : Integrable g ((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)))
    (hweak : ∀ ξ : ℝ → ℝ, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)) w ξ =
        ∫ x : Ω, ⟪g x, ξ x⟫ ∂((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ))) :
    ∃ S : Set ℝ, S ⊆ interior Ω ∧ volume (Ω \ S) = 0 ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, |zeroExt w x₁ - zeroExt w x₂| ≤
        ∫ x : Ω, ‖g x‖ ∂((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)) := by
  let W : ℝ → ℝ := zeroExt w
  let φ (n : ℕ) : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hpos]; linarith }
  have hφ_lim : Tendsto (fun n : ℕ ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ratio : ∀ᶠ n : ℕ in atTop, (φ n).rOut ≤ 2 * (φ n).rIn :=
    Eventually.of_forall fun n ↦ by dsimp [φ]; field_simp; linarith
  have hW_int : Integrable W (volume : Measure ℝ) := integrable_zeroExt hw
  have hconv_ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure ℝ)) (g := W) (K := 2) hφ_lim hφ_ratio hW_int.locallyIntegrable
  let Lset : Set ℝ := {x | Tendsto (fun n ↦ ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x)
    atTop (𝓝 (W x))}
  let S : Set ℝ := interior Ω ∩ Lset
  have hfront : volume (Ω \ interior Ω) = 0 := by
    have hsub : Ω \ interior Ω ⊆ frontier Ω := by rw [frontier, hΩ.closure_eq]
    exact measure_mono_null hsub (hc.addHaar_frontier volume)
  have hL_null : volume (Lsetᶜ) = 0 := ae_iff.mp hconv_ae
  have hS_null : volume (Ω \ S) = 0 := by
    have hsub : Ω \ S ⊆ (Ω \ interior Ω) ∪ Lsetᶜ := by
      intro x hx
      by_cases hi : x ∈ interior Ω
      · exact Or.inr fun hL ↦ hx.2 ⟨hi, hL⟩
      · exact Or.inl ⟨hx.1, hi⟩
    exact measure_mono_null hsub (measure_union_null hfront hL_null)
  refine ⟨S, inter_subset_left, hS_null, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · rw [abs_sub_comm]
    exact this x₂ hx₂ x₁ hx₁ (le_of_not_ge hle)
  have hseg : Icc x₁ x₂ ⊆ interior Ω :=
    hc.interior.ordConnected.out hx₁.1 hx₂.1
  -- Compact `Icc x₁ x₂ ⊆ interior Ω` has positive distance to `(interior Ω)ᶜ`.
  have hε_ex : ∃ ε > 0, ∀ y ∈ Icc x₁ x₂, closedBall y ε ⊆ interior Ω := by
    obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_cthickening_subset_open isOpen_interior hseg
    refine ⟨δ / 2, half_pos hδ, fun y hy z hz ↦ hthick (Metric.thickening_subset_cthickening δ _ ?_)⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨y, hy, lt_of_le_of_lt (mem_closedBall.mp hz) (half_lt_self hδ)⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ := hε_ex
  have hev : ∀ᶠ n : ℕ in atTop,
      |((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x₁ -
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x₂| ≤
      ∫ x : Ω, ‖g x‖ ∂((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)) := by
    filter_upwards [hφ_lim.eventually (gt_mem_nhds hε_pos)] with n hn
    obtain ⟨hsm, _, _, hG_L1, hfd⟩ := mollified_weak_gradient_eq hw hw0 hg hweak (φ n)
    let Wn : ℝ → ℝ := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    let Gn : ℝ → ℝ := (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] zeroExt g
    have hderiv : ∀ y ∈ Icc x₁ x₂, HasDerivAt Wn (Gn y) y := by
      intro y hy
      have hsub : closedBall y (φ n).rOut ⊆ interior Ω :=
        (closedBall_subset_closedBall hn.le).trans (hε_ball y hy)
      have hd1 : HasDerivAt Wn (fderiv ℝ Wn y 1) y :=
        ((hsm.differentiable (by norm_num) y).hasFDerivAt).hasDerivAt
      have heq : fderiv ℝ Wn y 1 = Gn y := by
        simpa using hfd y hsub 1
      rwa [heq] at hd1
    have hGn_int : IntervalIntegrable Gn volume x₁ x₂ := by
      have hG_int : Integrable (zeroExt g) (volume : Measure ℝ) := integrable_zeroExt hg
      have hGn_cont : Continuous Gn :=
        (φ n).hasCompactSupport_normed.continuous_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hG_int.locallyIntegrable
      exact hGn_cont.intervalIntegrable x₁ x₂
    have hftc : ∫ y in x₁..x₂, Gn y = Wn x₂ - Wn x₁ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hderiv y (by rwa [uIcc_of_le hle] at hy)) hGn_int
    have habs : |Wn x₁ - Wn x₂| ≤ ∫ y in Icc x₁ x₂, ‖Gn y‖ ∂volume := by
      rw [abs_sub_comm, ← hftc, intervalIntegral.integral_of_le hle, ← Real.norm_eq_abs]
      calc ‖∫ y in Ioc x₁ x₂, Gn y‖
          ≤ ∫ y in Ioc x₁ x₂, ‖Gn y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in Icc x₁ x₂, ‖Gn y‖ := by
            have hG_int : Integrable (zeroExt g) (volume : Measure ℝ) := integrable_zeroExt hg
            have hGn_cont : Continuous Gn :=
              (φ n).hasCompactSupport_normed.continuous_convolution_left
                (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hG_int.locallyIntegrable
            exact setIntegral_mono_set (hGn_cont.norm.integrableOn_Icc)
              (ae_of_all _ fun _ ↦ norm_nonneg _) Ioc_subset_Icc_self.eventuallyLE
    have hGn_int_all : Integrable (fun y ↦ ‖Gn y‖) volume := by
      have hG_int : Integrable (zeroExt g) (volume : Measure ℝ) := integrable_zeroExt hg
      have hGn_cont : Continuous Gn :=
        (φ n).hasCompactSupport_normed.continuous_convolution_left
          (ContinuousLinearMap.lsmul ℝ ℝ) (φ n).continuous_normed hG_int.locallyIntegrable
      refine ⟨hGn_cont.norm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      calc (∫⁻ y, ‖‖Gn y‖‖ₑ ∂volume)
          = ∫⁻ y, ENNReal.ofReal ‖Gn y‖ ∂volume := lintegral_congr fun y ↦ by
              rw [enorm_norm, ofReal_norm]
        _ ≤ ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val)) := hG_L1
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hle_all : ∫ y in Icc x₁ x₂, ‖Gn y‖ ∂volume ≤
        ∫ x : Ω, ‖g x‖ ∂((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)) := by
      have h1 : (∫ y in Icc x₁ x₂, ‖Gn y‖ ∂volume) ≤ ∫ y, ‖Gn y‖ ∂volume :=
        setIntegral_le_integral hGn_int_all (ae_of_all _ fun _ ↦ norm_nonneg _)
      have h2 : ENNReal.ofReal (∫ y, ‖Gn y‖ ∂volume) ≤
          ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂(volume.comap Subtype.val)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hGn_int_all (ae_of_all _ fun _ ↦ norm_nonneg _)]
        exact hG_L1
      exact h1.trans ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp h2)
    exact habs.trans hle_all
  have hlim : Tendsto (fun n ↦
      |((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x₁ -
        ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x₂|)
      atTop (𝓝 |W x₁ - W x₂|) :=
    (hx₁.2.sub hx₂.2).abs
  exact le_of_tendsto hlim hev

/-- **Dimension `d = 1` endpoint (compact convex domain):** exact inhomogeneous `W^{1,1} ↪ L^∞`
inequality with `CS = 1` and `κ = (vol K)⁻¹` (for `volume` on `ℝ`). -/
private theorem hasClosedDomainSobolev_real_compact {K : Set ℝ} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    HasClosedDomainSobolev ((volume : Measure ℝ).comap (Subtype.val : K → ℝ)) 1
      1 ((volume.real K)⁻¹) := by
  have : IsClosed K := hK.isClosed
  intro w hw hw0 g hg hweak
  let ref := (volume : Measure ℝ).comap (Subtype.val : K → ℝ)
  have hvol_pos : 0 < volume.real K :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
      hK.measure_lt_top.ne
  have href_univ : ref.real univ = volume.real K := by
    change (ref univ).toReal = (volume K).toReal
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, Subtype.coe_image_univ]
  obtain ⟨S, hS_sub, hS_null, hosc⟩ := dim_one_oscillation_bound hc hw hw0 hg hweak
  have hS_ae : ∀ᵐ x : K ∂ref, (x : ℝ) ∈ S := by
    rw [ae_iff, comap_subtype_coe_apply hK.isClosed.measurableSet]
    refine measure_mono_null ?_ hS_null
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  have hpt : ∀ x₁ ∈ S, zeroExt w x₁ ≤
      (∫ x : K, ‖g x‖ ∂ref) + (volume.real K)⁻¹ * ∫ x : K, w x ∂ref := by
    intro x₁ hx₁
    have hle_ae : ∀ᵐ x₂ : K ∂ref, zeroExt w x₁ ≤ w x₂ + ∫ x : K, ‖g x‖ ∂ref := by
      filter_upwards [hS_ae] with x₂ hx₂
      have h1 := hosc x₁ hx₁ x₂ hx₂
      have h2 : zeroExt w x₂ = w x₂ := by classical simp [zeroExt]
      rw [h2] at h1
      linarith [(abs_le.mp h1).2]
    let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
    have hint_c1 : Integrable (fun _ : K ↦ zeroExt w x₁) ref := integrable_const _
    have hint_rhs : Integrable (fun x₂ : K ↦ w x₂ + ∫ x : K, ‖g x‖ ∂ref) ref :=
      hw.add (integrable_const _)
    have hint_le := integral_mono_ae hint_c1 hint_rhs hle_ae
    rw [integral_const, smul_eq_mul, integral_add hw (integrable_const _),
      integral_const, smul_eq_mul, href_univ] at hint_le
    have hdiv := (le_div_iff₀' hvol_pos).mpr hint_le
    have hrew : (∫ x : K, w x ∂ref + volume.real K * ∫ x : K, ‖g x‖ ∂ref) / volume.real K =
        (∫ x : K, ‖g x‖ ∂ref) + (volume.real K)⁻¹ * ∫ x : K, w x ∂ref := by
      field_simp [hvol_pos.ne']; ring
    linarith [hdiv, hrew]
  have hbound : eLpNorm w ⊤ ref ≤
      ref univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal ((∫ x : K, ‖g x‖ ∂ref) + (volume.real K)⁻¹ * ∫ x : K, w x ∂ref) := by
    refine eLpNorm_le_of_ae_bound hw.aestronglyMeasurable ?_
    filter_upwards [hS_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    have hxw : w x = zeroExt w x := by classical simp [zeroExt]
    rw [hxw]
    exact hpt x hx
  simpa [domainSobolevExponent_one] using hbound

/-- **Dimension `d = 1` endpoint (unbounded closed convex domain):** exact homogeneous `W^{1,1} ↪ L^∞`
inequality with `CS = 1` and `κ = 0` (for `volume` on `ℝ`). -/
private theorem hasClosedDomainSobolev_real_unbounded {Ω : Set ℝ} [hΩ : IsClosed Ω]
    (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hunb : ¬ Bornology.IsBounded Ω) :
    HasClosedDomainSobolev ((volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)) 1 1 0 := by
  intro w hw hw0 g hg hweak
  let ref := (volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)
  have hvol_top : volume Ω = ⊤ := by
    -- Unbounded convex subset of `ℝ` contains an infinite ray, hence has infinite Lebesgue measure.
    obtain ⟨x₀, hx₀⟩ := hi
    have hray : (∃ a, Ici a ⊆ Ω) ∨ (∃ b, Iic b ⊆ Ω) := by
      by_contra hnone
      push Not at hnone
      have h1 : ∃ u ≥ x₀, u ∉ Ω := by
        have := hnone.1 x₀
        rw [not_subset] at this
        obtain ⟨u, hu1, hu2⟩ := this
        exact ⟨u, hu1, hu2⟩
      have h2 : ∃ l ≤ x₀, l ∉ Ω := by
        have := hnone.2 x₀
        rw [not_subset] at this
        obtain ⟨l, hl1, hl2⟩ := this
        exact ⟨l, hl1, hl2⟩
      obtain ⟨u, hux, hu_not⟩ := h1
      obtain ⟨l, hlx, hl_not⟩ := h2
      apply hunb
      refine (isBounded_Icc l u).subset fun z hz ↦ ?_
      constructor
      · by_contra hlt
        push Not at hlt
        exact hl_not (hc.ordConnected.out hz (interior_subset hx₀) ⟨hlt.le, hlx⟩)
      · by_contra hgt
        push Not at hgt
        exact hu_not (hc.ordConnected.out (interior_subset hx₀) hz ⟨hux, hgt.le⟩)
    rcases hray with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact top_unique (by rw [← Real.volume_Ici (a := a)]; exact measure_mono ha)
    · exact top_unique (by rw [← Real.volume_Iic (a := b)]; exact measure_mono hb)
  obtain ⟨S, hS_sub, hS_null, hosc⟩ := dim_one_oscillation_bound hc hw hw0 hg hweak
  have hS_top : volume S = ⊤ := by
    have hle : volume Ω ≤ volume S + volume (Ω \ S) := by
      calc volume Ω ≤ volume (S ∪ (Ω \ S)) := measure_mono (fun x hx ↦ by
              by_cases h : x ∈ S <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩])
        _ ≤ volume S + volume (Ω \ S) := measure_union_le _ _
    rw [hS_null, add_zero, hvol_top] at hle
    exact top_unique hle
  have hS_ae : ∀ᵐ x : Ω ∂ref, (x : ℝ) ∈ S := by
    rw [ae_iff, comap_subtype_coe_apply hΩ.measurableSet]
    refine measure_mono_null ?_ hS_null
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  have hpt : ∀ x₁ ∈ S, zeroExt w x₁ ≤ ∫ x : Ω, ‖g x‖ ∂ref := by
    intro x₁ hx₁
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex : ∃ x₂ ∈ S, zeroExt w x₂ < ε := by
      by_contra hall
      push Not at hall
      have hW_int : Integrable (zeroExt w) (volume : Measure ℝ) := integrable_zeroExt hw
      have hlt : ∫⁻ x, ENNReal.ofReal (zeroExt w x) ∂volume < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hW_int (ae_of_all _ fun x ↦ by
          classical dsimp [zeroExt]; split_ifs with hx; exact hw0 ⟨x, hx⟩; exact le_rfl)]
        exact ENNReal.ofReal_lt_top
      let N := toMeasurable (volume : Measure ℝ) (Ω \ S)
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN_null : volume N = 0 := by rw [measure_toMeasurable]; exact hS_null
      let S' : Set ℝ := Ω \ N
      have hS'_meas : MeasurableSet S' := hΩ.measurableSet.diff hN_meas
      have hS'_sub : S' ⊆ S := fun x hx ↦ by
        by_contra hnot
        exact hx.2 (subset_toMeasurable volume (Ω \ S) ⟨hx.1, hnot⟩)
      have hS'_top : volume S' = ⊤ := by
        have hle : volume Ω ≤ volume S' + volume N := by
          calc volume Ω ≤ volume (S' ∪ N) := measure_mono (fun x hx ↦ by
                  by_cases h : x ∈ N <;> [exact Or.inr h; exact Or.inl ⟨hx, h⟩])
            _ ≤ volume S' + volume N := measure_union_le _ _
        rw [hN_null, add_zero, hvol_top] at hle
        exact top_unique hle
      have hge : ENNReal.ofReal ε * volume S' ≤ ∫⁻ x, ENNReal.ofReal (zeroExt w x) ∂volume := by
        calc ENNReal.ofReal ε * volume S'
            = ∫⁻ _ in S', ENNReal.ofReal ε ∂volume := by rw [setLIntegral_const]
          _ ≤ ∫⁻ x in S', ENNReal.ofReal (zeroExt w x) ∂volume :=
                setLIntegral_mono' hS'_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (hall x (hS'_sub hx))
          _ ≤ ∫⁻ x, ENNReal.ofReal (zeroExt w x) ∂volume := setLIntegral_le_lintegral _ _
      exact absurd hge (by
        rw [hS'_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne']
        exact not_le_of_gt hlt)
    obtain ⟨x₂, hx₂, hx₂_lt⟩ := hex
    have h1 := (abs_le.mp (hosc x₁ hx₁ x₂ hx₂)).2
    linarith
  have hbound : eLpNorm w ⊤ ref ≤
      ref univ ^ (⊤ : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (∫ x : Ω, ‖g x‖ ∂ref) := by
    refine eLpNorm_le_of_ae_bound hw.aestronglyMeasurable ?_
    filter_upwards [hS_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
    have hxw : w x = zeroExt w x := by classical simp [zeroExt]
    rw [hxw]
    exact hpt x hx
  simpa [domainSobolevExponent_one] using hbound

/-- **Dimension `d = 1` endpoint on any 1D real inner product space `V` (compact convex domain):**
unconditional `HasClosedDomainSobolev` with `CS = (addHaarScalarFactor m volume)⁻¹` and
`κ = (volume.real K)⁻¹`. -/
theorem hasClosedDomainSobolev_dim_one_compact {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] (hd : Module.finrank ℝ V = 1)
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    HasClosedDomainSobolev (m.comap (Subtype.val : K → V)) 1
      ((Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹)
      ((volume.real K)⁻¹) := by
  have : IsClosed K := hK.isClosed
  let b : OrthonormalBasis (Fin 1) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun r ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq]
        change |x.ofLp 0| = √(∑ i : Fin 1, ‖x.ofLp i‖ ^ 2)
        simp [Real.sqrt_sq_eq_abs] }
  let e : V ≃ₗᵢ[ℝ] ℝ := b.repr.trans e1
  have hK' : IsCompact (e '' K) := hK.image e.continuous
  have hc' : Convex ℝ (e '' K) := hc.linear_image e.toLinearMap
  have hi' : (interior (e '' K)).Nonempty := by
    change (interior (⇑e.toHomeomorph '' K)).Nonempty
    rw [← e.toHomeomorph.image_interior K]; exact hi.image e
  have hvol_eq : volume.real (e '' K) = volume.real K := by
    have hmp := e.measurePreserving
    change (volume (e '' K)).toReal = (volume K).toReal
    rw [← hmp.measure_preimage_emb e.toHomeomorph.measurableEmbedding, Set.preimage_image_eq _ e.injective]
  have hvol_sob : HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : K → V)) 1
      1 ((volume.real K)⁻¹) := by
    rw [← hvol_eq]
    exact hasClosedDomainSobolev_of_linearIsometryEquiv e (hasClosedDomainSobolev_real_compact hK' hc' hi')
  have hres := hasClosedDomainSobolev_of_volume m (Nat.le_refl 1) zero_le_one hvol_sob
  simpa [Real.rpow_neg_one] using hres

/-- **Dimension `d = 1` endpoint on any 1D real inner product space `V` (unbounded closed convex domain):**
unconditional homogeneous `HasClosedDomainSobolev` with `κ = 0` and
`CS = (addHaarScalarFactor m volume)⁻¹`. -/
theorem hasClosedDomainSobolev_dim_one_unbounded {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (m : Measure V) [m.IsAddHaarMeasure] (hd : Module.finrank ℝ V = 1)
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hunb : ¬ Bornology.IsBounded Ω) :
    HasClosedDomainSobolev (m.comap (Subtype.val : Ω → V)) 1
      ((Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹) 0 := by
  let b : OrthonormalBasis (Fin 1) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun r ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq]
        change |x.ofLp 0| = √(∑ i : Fin 1, ‖x.ofLp i‖ ^ 2)
        simp [Real.sqrt_sq_eq_abs] }
  let e : V ≃ₗᵢ[ℝ] ℝ := b.repr.trans e1
  have hΩ' : IsClosed (e '' Ω) := e.toHomeomorph.isClosedMap Ω hΩ
  have hc' : Convex ℝ (e '' Ω) := hc.linear_image e.toLinearMap
  have hi' : (interior (e '' Ω)).Nonempty := by
    change (interior (⇑e.toHomeomorph '' Ω)).Nonempty
    rw [← e.toHomeomorph.image_interior Ω]; exact hi.image e
  have hunb' : ¬ Bornology.IsBounded (e '' Ω) := fun hb ↦
    hunb (by
      have h := e.symm.isometry.lipschitzWith.isBounded_image hb
      have heq : (e.symm '' (e '' Ω)) = Ω := by
        ext x; simp
      rwa [heq] at h)
  have hvol_sob : HasClosedDomainSobolev ((volume : Measure V).comap (Subtype.val : Ω → V)) 1 1 0 :=
    hasClosedDomainSobolev_of_linearIsometryEquiv e (hasClosedDomainSobolev_real_unbounded hc' hi' hunb')
  have hres := hasClosedDomainSobolev_of_volume m (Nat.le_refl 1) zero_le_one hvol_sob
  simpa [Real.rpow_neg_one] using hres

end DimOneSobolev

end EVIPaper.Sec8
