module

public import CurvatureSign.Transport.HyperbolicVerticalComparison

/-!
# Perpendicular arclength coordinates in the Poincaré upper half-plane

The vertical line and unit semicircle give the two axes used in the ordinary-chord
obstruction. Their cross distances satisfy hyperbolic Pythagoras.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Real Set
open scoped UpperHalfPlane

/-- The unit semicircle, parametrized by signed hyperbolic arclength from its top. -/
noncomputable def semicirclePoint (s : ℝ) : ℍ :=
  ⟨⟨tanh s, (cosh s)⁻¹⟩, inv_pos.mpr (cosh_pos s)⟩

private theorem semicircle_eq_one (s : ℝ) :
    (semicirclePoint s).re ^ 2 + (semicirclePoint s).im ^ 2 = 1 := by
  change tanh s ^ 2 + (cosh s)⁻¹ ^ 2 = 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos s).ne']
  nlinarith only [cosh_sq_sub_sinh_sq s]

/-- Distances on the semicircle are differences of its arclength parameters. -/
theorem semicirclePoint_isometry : Isometry semicirclePoint := by
  apply Isometry.of_dist_eq
  intro s t
  apply cosh_injOn dist_nonneg dist_nonneg
  rw [UpperHalfPlane.cosh_dist', Real.dist_eq, cosh_abs, cosh_sub]
  have h : ((semicirclePoint s).re - (semicirclePoint t).re) ^ 2 +
      (semicirclePoint s).im ^ 2 + (semicirclePoint t).im ^ 2 =
      2 - 2 * (semicirclePoint s).re * (semicirclePoint t).re := by
    nlinarith only [semicircle_eq_one s, semicircle_eq_one t]
  rw [h]
  change (2 - 2 * tanh s * tanh t) / (2 * (cosh s)⁻¹ * (cosh t)⁻¹) = _
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos s).ne', (cosh_pos t).ne']

/-- Distance from the axis site at parameter B to the vertical particle at u. -/
noncomputable def transverseDist (B u : ℝ) : ℝ := dist (semicirclePoint B) (verticalPoint 0 u)

theorem transverseDist_nonneg (B u : ℝ) : 0 ≤ transverseDist B u := dist_nonneg

/-- Hyperbolic Pythagoras for these two concrete lines. -/
theorem cosh_transverseDist (B u : ℝ) : cosh (transverseDist B u) = cosh B * cosh u := by
  rw [transverseDist, cosh_dist_verticalPoint, sub_zero, semicircle_eq_one]
  change 1 / (2 * (cosh B)⁻¹) * exp (-u) + 1 / (2 * (cosh B)⁻¹) * exp u = _
  rw [cosh_eq u]
  field_simp [(cosh_pos B).ne']
  ring

theorem transverseDist_abs (B u : ℝ) : transverseDist |B| |u| = transverseDist B u := by
  apply cosh_injOn (show 0 ≤ transverseDist |B| |u| from dist_nonneg)
    (show 0 ≤ transverseDist B u from dist_nonneg)
  simp only [cosh_transverseDist, cosh_abs]

theorem transverseDist_even (B u : ℝ) : transverseDist B (-u) = transverseDist B u := by
  apply cosh_injOn (show 0 ≤ transverseDist B (-u) from dist_nonneg)
    (show 0 ≤ transverseDist B u from dist_nonneg)
  simp only [cosh_transverseDist, cosh_neg]

theorem transverseDist_mono_axis {B E : ℝ} (hB : 0 ≤ B) (hBE : B ≤ E) (u : ℝ) :
    transverseDist B u ≤ transverseDist E u := by
  have axis : cosh B ≤ cosh E := cosh_le_cosh.mpr (by
    simpa only [abs_of_nonneg hB, abs_of_nonneg (hB.trans hBE)] using hBE)
  have H := mul_le_mul_of_nonneg_right axis (cosh_pos u).le
  rwa [← cosh_transverseDist, ← cosh_transverseDist, cosh_le_cosh,
    abs_of_nonneg (transverseDist_nonneg B u),
    abs_of_nonneg (transverseDist_nonneg E u)] at H

/-- Bounding the hypotenuse by its axis leg and by the broken path through the foot. -/
theorem transverseDist_bounds (B u : ℝ) : |B| ≤ transverseDist B u ∧
    transverseDist B u ≤ |B| + |u| := by
  have origin : semicirclePoint 0 = verticalPoint 0 0 := by
    apply UpperHalfPlane.ext_re_im
    · change tanh 0 = 0
      simp
    · change (cosh 0)⁻¹ = exp 0
      simp
  constructor
  · have H := le_mul_of_one_le_right (cosh_pos B).le (one_le_cosh u)
    rwa [← cosh_transverseDist, cosh_le_cosh,
      abs_of_nonneg (transverseDist_nonneg B u)] at H
  · calc
      _ ≤ dist (semicirclePoint B) (semicirclePoint 0) +
          dist (semicirclePoint 0) (verticalPoint 0 u) := dist_triangle _ _ _
      _ = |B| + |u| := by
        rw [semicirclePoint_isometry.dist_eq, origin, (verticalPoint_isometry 0).dist_eq]
        simp [Real.dist_eq]

end CurvatureSign.Transport
