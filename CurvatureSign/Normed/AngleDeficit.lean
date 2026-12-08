module

public import CurvatureSign.Normed.ObserverPairing

/-!
# A quantitative angle deficit in a non-Euclidean normed plane

Two opposite displacements can have a strictly negative sum of pairings
with a single observer displacement. The deficit bounds the asymmetry
of the differential of the half-squared norm in the two directions.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Filter Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped Topology Asymptotics

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At the origin the half-squared norm has zero differential in every real
normed space, including spaces whose norm is nonsmooth elsewhere. -/
theorem hasFDerivAt_halfNormSq_zero :
    HasFDerivAt halfNormSq (0 : V →L[ℝ] ℝ) 0 := by
  apply Asymptotics.IsBigO.hasFDerivAt (n := 2) _ (by decide)
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards with z
  simp only [sub_zero,halfNormSq,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sq]
  linarith [sq_nonneg ‖z‖]

/-- Smoothness away from the origin suffices for differentiability of q
everywhere. -/
theorem differentiable_halfNormSq
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y) :
    Differentiable ℝ (halfNormSq (V := V)) := by
  intro y
  by_cases hy : y = 0
  · subst y
    exact hasFDerivAt_halfNormSq_zero.differentiableAt
  convert ((smooth y hy).pow 2).mul (differentiableAt_const ((2:ℝ)⁻¹)) using 1
  ext z
  simp [halfNormSq,div_eq_mul_inv]

private theorem halfNormSq_deriv_neg {v : V} {J : V →L[ℝ] ℝ} (h : HasFDerivAt halfNormSq J v) :
    HasFDerivAt halfNormSq (-J) (-v) := by
  have h' : HasFDerivAt halfNormSq J (-(-v)) := by simpa only [neg_neg] using h
  have hn : HasFDerivAt (fun x : V ↦ -x) (-(ContinuousLinearMap.id ℝ V)) (-v) :=
    (hasFDerivAt_id (-v) (𝕜 := ℝ)).neg
  have H := h'.comp (-v) hn
  convert H using 1
  · ext z
    simp [halfNormSq]
  · ext z
    simp

/-- Approaching along ratios tending to zero bounds the pairing by the
differential of q at the first displacement applied to the second. -/
theorem straight_upProd_le_differential (x v z : V) {J : V →L[ℝ] ℝ}
    (hJ : HasFDerivAt halfNormSq J v) : upProd (straightArm x v) (straightArm x z) ≤ J z := by
  have line : HasDerivAt (fun r : ℝ ↦ v-r • z) (-z) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const z).const_sub v)
  have dq := hJ.comp_hasDerivAt_of_eq 0 line (by simp)
  let f := fun r : ℝ ↦ halfNormSq v+r^2*halfNormSq z-halfNormSq (v-r • z)
  have df : HasDerivAt f (J z) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).pow 2).mul_const (halfNormSq z)).const_add
      (halfNormSq v)).sub dq) using 1
    · ext r
      rfl
    · simp
  have H : Tendsto (rayQuot v z) (𝓝[>] 0) (𝓝 (J z)) := by
    change Tendsto (fun r : ℝ ↦ (halfNormSq v+r^2*halfNormSq z-halfNormSq (v-r • z))/r) _ _
    simpa [f,div_eq_inv_mul,smul_eq_mul] using df.tendsto_slope_zero_right
  apply ge_of_tendsto H
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr
  exact straight_upProd_le_ratio x v z hr

/-- The sum of the pairings of two opposite arms with a common observer
is at most the negative absolute duality mismatch. -/
theorem straight_opposite_upProd_le (x v z : V) {Jv Jz : V →L[ℝ] ℝ}
    (hv : HasFDerivAt halfNormSq Jv v) (hz : HasFDerivAt halfNormSq Jz z) :
    upProd (straightArm x v) (straightArm x z) + upProd (straightArm x (-v)) (straightArm x z) ≤
      -|Jv z-Jz v| := by
  have h₁ := straight_upProd_le_differential x v z hv
  have h₂ := straight_upProd_le_differential x z v hz
  have h₃ := straight_upProd_le_differential x (-v) z (halfNormSq_deriv_neg hv)
  have h₄ := straight_upProd_le_differential x z (-v) hz
  rw [upProd_comm] at h₂ h₄
  simp only [neg_apply,map_neg] at h₃ h₄
  by_cases h : Jv z ≤ Jz v
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₁,h₄]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    linarith only [h₂,h₃]

variable [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]

/-- The affine Euler minimizing velocity has differential equal to the
covector, including when that covector vanishes. -/
theorem hasFDerivAt_halfNormSq_velocity (l : V →L[ℝ] ℝ)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y) :
    HasFDerivAt halfNormSq l (affineVelocity l) := by
  let v := affineVelocity l
  let J := fderiv ℝ halfNormSq v
  have hJ : HasFDerivAt halfNormSq J v := (differentiable_halfNormSq smooth v).hasFDerivAt
  have hm : IsLocalMin (velocityObjective l) v := Filter.Eventually.of_forall (affineVelocity_minimal l)
  have H : J-l = 0 := hm.hasFDerivAt_eq_zero (hJ.sub l.hasFDerivAt)
  rw [sub_eq_zero.mp H] at hJ
  exact hJ

/-- In a non-Euclidean smooth strictly convex plane, the velocity selected
by any nonzero affine energy has a strict opposite-arm angle deficit with
some observer displacement. -/
theorem exists_strict_angle_deficit (hdim : Module.finrank ℝ V = 2)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0) (hne : ¬ InnerProductSpaceable V)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y) (x : V) :
    ∃ z : V, upProd (straightArm x (affineVelocity l)) (straightArm x z) +
      upProd (straightArm x (-affineVelocity l)) (straightArm x z) < 0 := by
  let v := affineVelocity l
  have hv := hasFDerivAt_halfNormSq_velocity l smooth
  by_contra! H
  apply hne
  apply plane_innerProductSpaceable_of_directional hdim l hl v
  intro z
  let J := fderiv ℝ halfNormSq z
  have hz : HasFDerivAt halfNormSq J z := (differentiable_halfNormSq smooth z).hasFDerivAt
  have bound := straight_opposite_upProd_le x v z hv hz
  have ez : l z = J v := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (by linarith only [bound,H z]) (abs_nonneg _)))
  have line : HasDerivAt (fun s : ℝ ↦ z+s • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add z)
  simpa [Function.comp_def,ez] using hz.comp_hasDerivAt_of_eq 0 line (by simp)

end CurvatureSign.Normed

