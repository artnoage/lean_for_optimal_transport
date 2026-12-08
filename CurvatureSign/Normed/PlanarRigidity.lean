module

public import CurvatureSign.Normed.AffineResolvent
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A single linear directional derivative forces a normed plane to be Euclidean

If the derivative of the half-squared norm in direction b is a nonzero
covector, integration on lines gives a Pythagorean identity. In dimension
two the kernel of the covector has dimension one, so the whole norm
satisfies the parallelogram law.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Set Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable def halfNormSq (x : V) : ℝ := ‖x‖^2/2

/-- Integrating the directional derivative of the half-squared norm gives
an exact quadratic formula along the entire affine line. -/
theorem affine_norm_expansion (l : V →L[ℝ] ℝ) (b : V)
    (hd : ∀ z : V, HasDerivAt (fun t : ℝ ↦ halfNormSq (z+t • b)) (l z) 0)
    (z : V) (t : ℝ) :
    halfNormSq (z+t • b) = halfNormSq z+t*l z+t^2*l b/2 := by
  let f := fun t : ℝ ↦ halfNormSq (z+t • b)
  have df (s : ℝ) : HasDerivAt f (l z+s*l b) s := by
    have H := (hd (z+s • b))
    have HS : HasDerivAt (fun t : ℝ ↦ t-s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    have C := H.comp_of_eq s HS (sub_self s).symm
    simp only [map_add,map_smul,smul_eq_mul,mul_one] at C
    convert C using 1
    ext u
    dsimp [f]
    rw [add_assoc, ← add_smul, add_sub_cancel]
  let g := fun t : ℝ ↦ f t-t*l z-t^2*l b/2
  have dg (s : ℝ) : HasDerivAt g 0 s := by
    convert ((df s).sub ((hasDerivAt_id s).mul_const (l z))).sub
      ((((hasDerivAt_id s).pow 2).mul_const (l b)).div_const 2) using 1
    · ext u
      rfl
    · simp only [id_eq]
      ring
  have eq := is_const_of_deriv_eq_zero (fun s ↦ (dg s).differentiableAt) (fun s ↦ (dg s).deriv) t 0
  simp only [g,f,zero_smul,add_zero,zero_mul,zero_pow two_ne_zero,zero_div,sub_zero] at eq
  linarith only [eq]

/-- On a real normed plane, a single nonzero covector obtained as the
directional derivative of the half-squared norm at every point makes the
given norm an inner-product norm. -/
theorem plane_innerProductSpaceable_of_directional [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) (l : V →L[ℝ] ℝ) (hl : l ≠ 0) (b : V)
    (hd : ∀ z : V, HasDerivAt (fun t : ℝ ↦ halfNormSq (z+t • b)) (l z) 0) :
    InnerProductSpaceable V := by
  have hb : b ≠ 0 := by
    rintro rfl
    apply hl
    ext y
    have h := hd y
    simp only [smul_zero,add_zero] at h
    exact h.unique (hasDerivAt_const _ _)
  have hnorm : l b = ‖b‖^2 := by
    have h := affine_norm_expansion l b hd 0 1
    simp only [halfNormSq,one_smul,zero_add,norm_zero,zero_pow two_ne_zero,zero_div,
      map_zero,mul_zero,one_pow,one_mul] at h
    linarith only [h]
  have hlb : l b ≠ 0 := hnorm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hlin : l.toLinearMap ≠ 0 := by
    intro H
    apply hl
    ext x
    exact DFunLike.congr_fun H x
  let K := l.toLinearMap.ker
  have hdK : Module.finrank ℝ K ≤ 1 := by
    have H := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
    rw [hdim] at H
    change Module.finrank ℝ l.toLinearMap.ker ≤ 1
    omega
  obtain ⟨e,he⟩ := (finrank_le_one_iff.mp hdK)
  have ez : l (e:V) = 0 := e.property
  have formula (a c : ℝ) : ‖a • (e:V)+c • b‖^2 = a^2*‖(e:V)‖^2+c^2*‖b‖^2 := by
    have H := affine_norm_expansion l b hd (a • (e:V)) c
    simp only [halfNormSq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, map_smul,
      smul_eq_mul, ez,mul_zero,add_zero,hnorm] at H
    linarith only [H]
  have repr (x : V) : ∃ a c : ℝ, x = a • (e:V)+c • b := by
    let c := l x/l b
    have z : x-c • b ∈ K := by
      change l (x-c • b) = 0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hlb,sub_self]
    obtain ⟨a,ha⟩ := he (⟨x-c • b,z⟩ : K)
    have H := congrArg Subtype.val ha
    change a • (e:V) = x-c • b at H
    exact ⟨a,c,by rw [H, sub_add_cancel]⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨a,c,rfl⟩ := repr x
  obtain ⟨d,f,rfl⟩ := repr y
  have hp : (a • (e:V)+c • b)+(d • (e:V)+f • b) = (a+d) • (e:V)+(c+f) • b := by
    rw [add_smul,add_smul]
    abel
  have hm : (a • (e:V)+c • b)-(d • (e:V)+f • b) = (a-d) • (e:V)+(c-f) • b := by
    rw [sub_smul,sub_smul]
    abel
  rw [hp, hm, ← sq, ← sq, ← sq, ← sq, formula, formula, formula, formula]
  ring

end CurvatureSign.Normed

