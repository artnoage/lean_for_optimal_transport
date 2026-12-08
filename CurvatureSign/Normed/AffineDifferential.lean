module

public import CurvatureSign.Normed.PlanarRigidity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# The local EVI forces a linear directional derivative

At one differentiability time of the trajectory the observer may be any
point. Both signs and arbitrarily small scales of the observer displacement
therefore determine the first-order term, for every real EVI modulus.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Set Filter MeasureTheory EVIPaper.Sec2
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem halfNormSq_smul (c : ℝ) (y : V) :
    halfNormSq (c • y) = c^2 * halfNormSq y := by
  simp only [halfNormSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- At a differentiability time the extended right Dini derivative equals
the ordinary real derivative. -/
theorem upperRightDini_of_deriv {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) :
    upperRightDini f a = (d : EReal) := by
  have H : Tendsto (fun s : ℝ ↦ (f (a+s)-f a)/s) (𝓝[>] 0) (𝓝 d) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using h.tendsto_slope_zero_right
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp H).limsup_eq

/-- The paper's pointwise EVI on the negative covector, tested against every
observer at the specified time. -/
def AffineEVIAt (l : V →L[ℝ] ℝ) (lam : ℝ) (u : ℝ → V) (t : ℝ) : Prop :=
  ∀ w : V, upperRightDini (fun s ↦ halfNormSq (u s-w)) t +
    ((lam*halfNormSq (u t-w) : ℝ) : EReal) ≤ ((l (u t)-l w : ℝ) : EReal)

private theorem scaled_observer_deriv {u : ℝ → V} {t : ℝ} {b y : V}
    {J : V →L[ℝ] ℝ} (hu : HasDerivAt u b t) (hJ : HasFDerivAt halfNormSq J y)
    {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (fun s ↦ halfNormSq (u s-(u t-c • y))) (c*J b) t := by
  let w := u t-c • y
  have hy : c⁻¹ • (u t-w) = y := by simp [w,smul_smul,hc]
  have H : HasFDerivAt halfNormSq J (c⁻¹ • (u t-w)) := hy.symm ▸ hJ
  have hd := ((H.comp_hasDerivAt t ((hu.sub_const w).const_smul c⁻¹)).const_mul (c^2))
  convert hd using 1
  · ext s
    change halfNormSq (u s-w) = c^2 * halfNormSq (c⁻¹ • (u s-w))
    rw [halfNormSq_smul]
    field_simp
  · simp [map_smul, smul_eq_mul]
    field_simp

/-- An EVI at one time with velocity b forces the directional derivative of
the half-squared norm along b to equal the energy covector at every point. -/
theorem affine_directional_of_eviAt (l : V →L[ℝ] ℝ) {lam t : ℝ} {u : ℝ → V} {b : V}
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    (hu : HasDerivAt u b t) (hevi : AffineEVIAt l lam u t) (y : V) :
    HasDerivAt (fun s : ℝ ↦ halfNormSq (y+s • b)) (l y) 0 := by
  by_cases hy : y = 0
  · subst y
    simpa [halfNormSq_smul] using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (halfNormSq b))
  let J := fderiv ℝ halfNormSq y
  have dq : DifferentiableAt ℝ halfNormSq y := by
    convert ((smooth y hy).pow 2).mul (differentiableAt_const ((2:ℝ)⁻¹)) using 1
    ext z
    simp [halfNormSq,div_eq_mul_inv]
  have hJ : HasFDerivAt halfNormSq J y := dq.hasFDerivAt
  have scale (c : ℝ) : c*J b+lam*(c^2*halfNormSq y) ≤ c*l y := by
    by_cases hc : c = 0
    · simp [hc]
    have H := hevi (u t-c • y)
    rw [upperRightDini_of_deriv (scaled_observer_deriv hu hJ hc), ← EReal.coe_add,
      EReal.coe_le_coe_iff, sub_sub_cancel, halfNormSq_smul, map_sub, map_smul,
      smul_eq_mul, sub_sub_cancel] at H
    exact H
  let p := fun c : ℝ ↦ c*l y-c*J b-c^2*(lam*halfNormSq y)
  have hm : IsLocalMin p 0 := by
    apply Filter.Eventually.of_forall
    intro c
    dsimp [p]
    linarith only [scale c]
  have hp : HasDerivAt p (l y-J b) 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).mul_const (l y)).sub
      ((hasDerivAt_id (0:ℝ)).mul_const (J b))).sub
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (lam*halfNormSq y))) using 1
    · ext c
      rfl
    · simp
  have heq : l y = J b := sub_eq_zero.mp (hm.hasDerivAt_eq_zero hp)
  have hline : HasDerivAt (fun s : ℝ ↦ y+s • b) b 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const b).const_add y)
  simpa [Function.comp_def,heq] using
    (hJ.comp_hasDerivAt_of_eq 0 hline (by simp))

/-- On any nontrivial interval a locally tested affine EVI on a smooth
normed plane with a nonzero energy covector forces the norm to be Euclidean.
It suffices that the trajectory be absolutely continuous on this subinterval. -/
theorem plane_innerProductSpaceable_of_local_evi [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (l : V →L[ℝ] ℝ) (hl : l ≠ 0)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    {a b lam : ℝ} (hab : a < b) (u : ℝ → V) (hu : AbsolutelyContinuousOnInterval u a b)
    (hevi : ∀ t ∈ Ioo a b, AffineEVIAt l lam u t) : InnerProductSpaceable V := by
  obtain ⟨t,ht,hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (s := Ioo a b)
    (by simp [Real.volume_Ioo, hab]) (ae_restrict_of_ae
      hu.boundedVariationOn.ae_differentiableAt_of_mem_uIcc)
  have du := hd (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht)
  exact plane_innerProductSpaceable_of_directional hdim l hl (deriv u t)
    (affine_directional_of_eviAt l smooth du.hasDerivAt (hevi t ht))

end CurvatureSign.Normed

