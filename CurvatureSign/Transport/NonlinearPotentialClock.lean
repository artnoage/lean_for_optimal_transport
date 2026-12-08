module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar composition and time change for the tetrahedral potential

The increasing, strictly convex scalar function used in the diffuse example has
derivative between one half and three halves and second derivative at most one half.
Its tangent gives the exact change of time for a minimizing movement step.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real
open scoped NNReal

/-- Scalar function composed with the mean tetrahedral potential. -/
noncomputable def potentialTransform (x : ℝ) : ℝ := x+(√(1+x^2)-1)/2

/-- Rate of the nonlinear change of clock. -/
noncomputable def potentialRate (x : ℝ) : ℝ := 1+x/(2*√(1+x^2))

private theorem root_deriv (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ √(1+z^2)) (x/√(1+x^2)) x := by
  have g : HasDerivAt (fun z : ℝ ↦ 1+z^2) (2*x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  convert g.sqrt (by positivity) using 1
  ring

theorem hasDerivAt_potentialTransform (x : ℝ) :
    HasDerivAt potentialTransform (potentialRate x) x := by
  convert (hasDerivAt_id x).add (((root_deriv x).sub_const 1).div_const 2) using 1
  · rfl
  · unfold potentialRate
    ring

theorem hasDerivAt_potentialRate (x : ℝ) :
    HasDerivAt potentialRate (1/(2*(√(1+x^2))^3)) x := by
  have pos : 0 < √(1+x^2) := by positivity
  have den : HasDerivAt (fun z : ℝ ↦ 2*√(1+z^2)) (2*(x/√(1+x^2))) x :=
    (root_deriv x).const_mul 2
  convert ((hasDerivAt_id x).div den (by change 2*√(1+x^2) ≠ 0; positivity)).const_add 1 using 1
  · rfl
  · have sq := Real.sq_sqrt (by positivity : 0 ≤ 1+x^2)
    dsimp only [id_eq]
    field_simp
    nlinarith only [sq]

theorem potentialRate_bounds (x : ℝ) : 1/2 < potentialRate x ∧ potentialRate x < 3/2 := by
  have hr : 0 < √(1+x^2) := by positivity
  have less : |x| < √(1+x^2) := by
    apply (sq_lt_sq₀ (abs_nonneg x) hr.le).mp
    rw [sq_abs,Real.sq_sqrt (by positivity)]
    linarith
  obtain ⟨hl,hu⟩ := abs_lt.mp less
  unfold potentialRate
  constructor
  · have H : -(1/2:ℝ) < x/(2*√(1+x^2)) := (lt_div_iff₀ (by positivity)).mpr (by linarith only [hl])
    linarith
  · have H : x/(2*√(1+x^2)) < 1/2 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hu])
    linarith

theorem potentialRate_deriv_bounds (x : ℝ) : 0 < deriv potentialRate x ∧ deriv potentialRate x ≤ 1/2 := by
  rw [(hasDerivAt_potentialRate x).deriv]
  have hr : 1 ≤ √(1+x^2) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg x])
  have cube : 1 ≤ (√(1+x^2))^3 := one_le_pow₀ hr
  constructor
  · positivity
  · apply (div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by norm_num)).mpr
    linarith only [cube]

theorem potentialTransform_strictConvex : StrictConvexOn ℝ univ potentialTransform := by
  apply strictConvexOn_of_deriv2_pos' convex_univ
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialTransform x).continuousAt).continuousOn
  intro x _
  have eq : deriv potentialTransform = potentialRate := funext fun y ↦ (hasDerivAt_potentialTransform y).deriv
  change 0 < deriv (deriv potentialTransform) x
  rw [eq]
  exact (potentialRate_deriv_bounds x).1

theorem potentialTransform_strictMono : StrictMono potentialTransform :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_potentialTransform x).deriv]
    linarith only [(potentialRate_bounds x).1]

theorem potentialTransform_lipschitz : LipschitzWith (3/2 : ℝ≥0) potentialTransform := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_potentialTransform x).differentiableAt)
  intro x
  change ‖deriv potentialTransform x‖ ≤ ((3/2 : ℝ≥0) : ℝ)
  rw [(hasDerivAt_potentialTransform x).deriv,Real.norm_eq_abs,abs_of_pos (by linarith only [(potentialRate_bounds x).1])]
  exact (potentialRate_bounds x).2.le

/-- The supporting line supplies the nonlinear energy increment at an exact step. -/
theorem potentialTransform_tangent (x y : ℝ) :
    potentialRate x*(y-x) ≤ potentialTransform y-potentialTransform x := by
  have C := potentialTransform_strictConvex.convexOn
  rcases lt_trichotomy x y with h | rfl | h
  · have H := C.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) h (hasDerivAt_potentialTransform x)
    rwa [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at H
  · simp
  · have H := C.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) h (hasDerivAt_potentialTransform x)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at H
    linarith only [H]

/-- Any physical mesh is attained when the output mean is s times a fixed number.
The corresponding particle mesh lies between one half and three halves of it. -/
theorem exists_potential_step_time {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∃ s ∈ Ioo (τ/2) (3*τ/2), τ = s / potentialRate (s*c) := by
  let F := fun s : ℝ ↦ s-τ*potentialRate (s*c)
  have contRate : Continuous potentialRate :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialRate x).continuousAt
  have cont : Continuous F := continuous_id.sub (continuous_const.mul (contRate.comp (continuous_id.mul continuous_const)))
  have left : F (τ/2) < 0 := by
    dsimp [F]
    nlinarith only [mul_lt_mul_of_pos_left (potentialRate_bounds (τ/2*c)).1 hτ]
  have right : 0 < F (3*τ/2) := by
    dsimp [F]
    nlinarith only [mul_lt_mul_of_pos_left (potentialRate_bounds (3*τ/2*c)).2 hτ]
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (show τ/2 ≤ 3*τ/2 by linarith) cont.continuousOn ⟨left.le,right.le⟩
  have interior : s ∈ Ioo (τ/2) (3*τ/2) :=
    ⟨hs.1.lt_of_ne (fun h ↦ left.ne (h ▸ eq)),hs.2.lt_of_ne (fun h ↦ right.ne' (h ▸ eq))⟩
  refine ⟨s,interior,(eq_div_iff (by linarith only [(potentialRate_bounds (s*c)).1] : potentialRate (s*c) ≠ 0)).mpr ?_⟩
  dsimp [F] at eq
  linarith

end CurvatureSign.Transport
