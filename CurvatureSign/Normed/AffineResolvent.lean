module

public import EVIPaper.Sec2.EVI
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exact Euler steps for one affine energy on a normed space

The velocity of every exact step is the unique minimizer of the squared norm
divided by two minus the covector. It is independent of the anchor and the
time step.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Set Real EVIPaper EVIPaper.Sec2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The velocity objective for the affine energy x ↦ -l(x). -/
noncomputable def velocityObjective (l : V →L[ℝ] ℝ) (v : V) : ℝ := ‖v‖^2/2-l v

/-- The negative covector as an everywhere finite energy. -/
noncomputable def affineEnergy (l : V →L[ℝ] ℝ) (x : V) : EReal := ((-l x : ℝ) : EReal)

private theorem norm_midpoint_sq_lt [StrictConvexSpace ℝ V] {x y : V} (hne : x ≠ y) :
    ‖(1/2:ℝ) • (x+y)‖^2 < (‖x‖^2+‖y‖^2)/2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  by_cases he : ‖x‖ = ‖y‖
  · have H := lt_of_le_of_ne (norm_add_le x y) (fun h ↦ hne (eq_of_norm_eq_of_norm_add_eq he h))
    rw [he] at H ⊢
    nlinarith only [pow_lt_pow_left₀ H (norm_nonneg _) (by decide : 2 ≠ 0)]
  · nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2,
      sq_pos_of_ne_zero (sub_ne_zero.mpr he)]

/-- In a finite-dimensional strictly convex norm there is a unique minimizing
velocity. Smoothness of the norm is unnecessary for this part. -/
theorem existsUnique_affine_velocity [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V] (l : V →L[ℝ] ℝ) :
    ∃! v, ∀ b, velocityObjective l v ≤ velocityObjective l b := by
  let R := 2*‖l‖+1
  let K := Metric.closedBall (0:V) R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have h₀ : (0:V) ∈ K := Metric.mem_closedBall_self hR
  have hc : Continuous (velocityObjective l) := (continuous_norm.pow 2 |>.div_const 2).sub l.continuous
  obtain ⟨v, _, hmin⟩ := (isCompact_closedBall (0:V) R).exists_isMinOn ⟨0,h₀⟩ hc.continuousOn
  have hv (b : V) : velocityObjective l v ≤ velocityObjective l b := by
    by_cases hk : b ∈ K
    · exact hmin hk
    have hr : R < ‖b‖ := by simpa only [K, Metric.mem_closedBall, dist_zero_right, not_le] using hk
    have hout : 0 ≤ velocityObjective l b := by
      have hb := (le_abs_self (l b)).trans (l.le_opNorm b)
      dsimp [R] at hr
      unfold velocityObjective
      nlinarith only [hb,mul_nonneg (norm_nonneg b) (show 0 ≤ ‖b‖-2*‖l‖ by linarith only [hr])]
    simpa [velocityObjective] using (hmin h₀).trans (show velocityObjective l 0 ≤ velocityObjective l b by
      simpa [velocityObjective] using hout)
  refine ⟨v,hv,?_⟩
  intro u hu
  by_contra hne
  have hm := norm_midpoint_sq_lt hne
  have h₁ := hu ((1/2:ℝ) • (u+v))
  have h₂ := hv ((1/2:ℝ) • (u+v))
  simp only [velocityObjective, map_smul, map_add, smul_eq_mul] at h₁ h₂
  linarith only [hm,h₁,h₂]

variable [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]

/-- The common velocity of the exact affine resolvents. -/
noncomputable def affineVelocity (l : V →L[ℝ] ℝ) : V := (existsUnique_affine_velocity l).exists.choose

theorem affineVelocity_minimal (l : V →L[ℝ] ℝ) (b : V) :
    velocityObjective l (affineVelocity l) ≤ velocityObjective l b :=
  (existsUnique_affine_velocity l).exists.choose_spec b

omit [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V] in
private theorem affine_objective (l : V →L[ℝ] ℝ) (x b : V) {τ : ℝ} (hτ : 0 < τ) :
    mmFunctional (affineEnergy l) τ x (x+τ • b) = ((-l x + τ*velocityObjective l b : ℝ) : EReal) := by
  rw [mmFunctional, affineEnergy, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le,
    map_add, map_smul, smul_eq_mul, velocityObjective]
  field_simp [hτ.ne']
  ring

/-- Every exact step of every positive size is translation by the same
velocity multiplied by that step size. -/
theorem affine_resolvent (l : V →L[ℝ] ℝ) {τ : ℝ} (hτ : 0 < τ) (x y : V) :
    IsMMStep (affineEnergy l) τ x y ↔ y = x+τ • affineVelocity l := by
  let b := τ⁻¹ • (y-x)
  have repr (z : V) : x + τ • (τ⁻¹ • (z-x)) = z := by
    rw [smul_smul,mul_inv_cancel₀ hτ.ne',one_smul,add_sub_cancel]
  have ey : y = x + τ • b := (repr y).symm
  constructor
  · intro hm
    have minv (c : V) : velocityObjective l b ≤ velocityObjective l c := by
      have H := hm (x + τ • c)
      rw [ey,affine_objective l x b hτ,affine_objective l x c hτ,EReal.coe_le_coe_iff] at H
      exact le_of_mul_le_mul_left (le_of_add_le_add_left H) hτ
    have eq := (existsUnique_affine_velocity l).unique minv (affineVelocity_minimal l)
    rw [ey,eq]
  · rintro rfl z
    rw [← repr z, affine_objective l x _ hτ, affine_objective l x _ hτ, EReal.coe_le_coe_iff]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (affineVelocity_minimal l (τ⁻¹ • (z-x))) hτ.le)

/-- Every exact grid agrees with the translation trajectory at every grid
time. This equality holds for all positive step sizes. -/
theorem affine_exact_grid (l : V →L[ℝ] ℝ) {τ : ℝ} (hτ : 0 < τ) {U : ℕ → V}
    (hU : IsMMScheme (affineEnergy l) τ U) (n : ℕ) :
    U n = U 0 + ((n:ℝ)*τ) • affineVelocity l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [(affine_resolvent l hτ _ _).mp (hU.step n), ih, Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]

/-- The translation grid is an exact scheme from every point. -/
theorem affine_translation_scheme (l : V →L[ℝ] ℝ) (x : V) {τ : ℝ} (hτ : 0 < τ) :
    IsMMScheme (affineEnergy l) τ (fun n ↦ x+((n:ℝ)*τ) • affineVelocity l) := by
  refine ⟨?_,fun n ↦ (affine_resolvent l hτ _ _).mpr ?_⟩
  · exact EReal.coe_lt_top _
  · rw [Nat.cast_succ,add_mul,one_mul,add_smul,add_assoc]

/-- The translations form a semigroup in time. -/
theorem affine_translation_add (l : V →L[ℝ] ℝ) (x : V) (s t : ℝ) :
    x+(s+t) • affineVelocity l = (x+s • affineVelocity l)+t • affineVelocity l := by
  rw [add_smul,add_assoc]

/-- Translation preserves the distance between all initial data at each time. -/
theorem affine_translation_isometry (l : V →L[ℝ] ℝ) (t : ℝ) :
    Isometry (fun x : V ↦ x+t • affineVelocity l) :=
  Isometry.of_dist_eq fun _ _ ↦ dist_add_right _ _ _

/-- The right-endpoint interpolant converges uniformly to the translation
semigroup, with distance error at most the time step times its speed. -/
theorem affine_grid_error (l : V →L[ℝ] ℝ) {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {U : ℕ → V}
    (hU : IsMMScheme (affineEnergy l) τ U) :
    dist (piecewiseConstant τ U t) (U 0+t • affineVelocity l) ≤ τ*‖affineVelocity l‖ := by
  let n := ⌈t/τ⌉₊
  have lower : t ≤ (n:ℝ)*τ := (div_le_iff₀ hτ).mp (Nat.le_ceil _)
  have upper := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)) hτ
  rw [add_mul, div_mul_cancel₀ _ hτ.ne', one_mul] at upper
  change dist (U n) (U 0+t • affineVelocity l) ≤ _
  rw [affine_exact_grid l hτ hU, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr lower)]
  exact mul_le_mul_of_nonneg_right (by change (n:ℝ)*τ-t ≤ τ; linarith only [upper]) (norm_nonneg _)

end CurvatureSign.Normed

