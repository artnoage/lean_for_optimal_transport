module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# Squared-distance convexity from the hyperbolic cosine equation

A positive 1-Lipschitz distance profile whose hyperbolic cosine has second
derivative equal to itself satisfies convexity of the squared profile minus
the square of the arclength parameter.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real

private theorem sinh_le_self_mul_cosh {r : ℝ} (hr : 0 ≤ r) : sinh r ≤ r * cosh r := by
  let h := fun x : ℝ ↦ x * cosh x - sinh x
  have H (x : ℝ) : HasDerivAt h (x * sinh x) x := by
    convert! (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)) using 1
    dsimp [h]
    ring
  have mono : Monotone h := monotone_of_deriv_nonneg (fun x ↦ (H x).differentiableAt) (fun x ↦ by
    rw [(H x).deriv]
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (sinh_nonneg_iff.mpr hx)
    · exact mul_nonneg_of_nonpos_of_nonpos hx (sinh_nonpos_iff.mpr hx))
  simpa only [h, zero_mul, sinh_zero, sub_zero, sub_nonneg] using mono hr

/-- If F is a positive 1-Lipschitz profile with (cosh F)'' = cosh F,
then F² minus the squared arclength parameter is convex on the real line. -/
theorem convex_sq_sub_sq_of_cosh_ode {F G : ℝ → ℝ} (pos : ∀ x, 0 < F x)
    (lip : LipschitzWith 1 F) (first : ∀ x, HasDerivAt (fun t ↦ cosh (F t)) (G x) x)
    (second : ∀ x, HasDerivAt G (cosh (F x)) x) :
    ConvexOn ℝ univ (fun x ↦ F x ^ 2 - x ^ 2) := by
  let D := fun x ↦ G x / sinh (F x)
  let A := fun x ↦ cosh (F x) / sinh (F x) * (1 - D x ^ 2)
  have hs (x : ℝ) : 0 < sinh (F x) := sinh_pos_iff.mpr (pos x)
  have diff (x : ℝ) : DifferentiableAt ℝ F x := by
    have H := (differentiableAt_arcosh (one_lt_cosh.mpr (pos x).ne')).comp x (first x).differentiableAt
    simpa only [Function.comp_def, arcosh_cosh (pos _).le] using H
  have fd (x : ℝ) : HasDerivAt F (D x) x := by
    apply (diff x).hasDerivAt.congr_deriv
    apply (eq_div_iff (hs x).ne').mpr
    simpa only [mul_comm] using ((diff x).hasDerivAt.cosh.unique (first x))
  have dd (x : ℝ) : HasDerivAt D (A x) x := by
    apply ((second x).div (fd x).sinh (hs x).ne').congr_deriv
    have hg : G x = D x * sinh (F x) := (div_mul_cancel₀ _ (hs x).ne').symm
    change (cosh (F x) * sinh (F x) - G x * (cosh (F x) * D x)) / sinh (F x) ^ 2 =
      cosh (F x) / sinh (F x) * (1 - D x ^ 2)
    rw [hg]
    field_simp [(hs x).ne']
  let slope := fun x ↦ 2 * F x * D x - 2 * x
  let curvature := fun x ↦ 2 * (1 - D x ^ 2) * (F x * cosh (F x) / sinh (F x) - 1)
  have d₁ (x : ℝ) : HasDerivAt (fun t ↦ F t ^ 2 - t ^ 2) (slope x) x := by
    convert! (((fd x).pow 2).sub ((hasDerivAt_id x).pow 2)) using 1
    dsimp [slope]
    ring
  have d₂ (x : ℝ) : HasDerivAt slope (curvature x) x := by
    apply ((((fd x).const_mul 2).mul (dd x)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv
    dsimp [curvature, A]
    ring
  apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (fun x _ ↦ (d₁ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (d₁ x).hasDerivWithinAt) (fun x _ ↦ (d₂ x).hasDerivWithinAt)
  intro x _
  have speed : |D x| ≤ 1 := by simpa only [Real.norm_eq_abs, NNReal.coe_one] using (fd x).le_of_lipschitz lip
  have sqspeed : D x ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) speed 2
  have radial : 1 ≤ F x * cosh (F x) / sinh (F x) :=
    (le_div_iff₀ (hs x)).mpr (by simpa only [one_mul] using sinh_le_self_mul_cosh (pos x).le)
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr sqspeed)) (sub_nonneg.mpr radial)

end CurvatureSign.Transport
