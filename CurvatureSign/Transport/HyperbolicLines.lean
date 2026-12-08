module

public import CurvatureSign.Transport.HyperbolicMotions

/-!
# Geodesics of the metric upper half-plane

An isometry takes any pair to one vertical line. Logarithmic height
parametrizes that line isometrically, giving a geodesic between the pair.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set EVIPaper.Sec2
open scoped UpperHalfPlane MatrixGroups

/-- A point on a vertical geodesic, parametrized by logarithmic height. -/
noncomputable def verticalPoint (a u : ℝ) : ℍ := ⟨⟨a, Real.exp u⟩, Real.exp_pos u⟩

theorem verticalPoint_isometry (a : ℝ) : Isometry (verticalPoint a) :=
  UpperHalfPlane.isometry_vertical_line a

private theorem verticalPoint_log (z : ℍ) : verticalPoint z.re (Real.log z.im) = z :=
  UpperHalfPlane.ext_re_im rfl (Real.exp_log z.im_pos)

/-- The determinant-one real matrix with Möbius action z ↦ -1/(z-r). -/
noncomputable def poleMatrix (r : ℝ) : SL(2, ℝ) :=
  ⟨!![0, -1; 1, -r], by simp [Matrix.det_fin_two]⟩

/-- The Möbius isometry sending z to -1/(z-r). -/
noncomputable def poleIsometry (r : ℝ) : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul (poleMatrix r)

theorem poleIsometry_re (r : ℝ) (z : ℍ) :
    (poleIsometry r z).re = -(z.re - r) / ((z.re - r) ^ 2 + z.im ^ 2) := by
  have E : ((poleIsometry r z : ℍ) : ℂ) = -(1 : ℂ) / ((z : ℂ) - r) := by
    change ((poleMatrix r • z : ℍ) : ℂ) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [poleMatrix, sub_eq_add_neg]
  rw [← UpperHalfPlane.coe_re, E, Complex.div_re, Complex.normSq_apply]
  simp [pow_two]

private theorem pole_on_circle (c R : ℝ) (z : ℍ) (hR : 0 < R)
    (hz : (z.re - c)^2 + z.im^2 = R^2) : (poleIsometry (c+R) z).re = 1 / (2*R) := by
  rw [poleIsometry_re, div_eq_div_iff (by positivity : (z.re - (c+R))^2 + z.im^2 ≠ 0)
    (by positivity : 2*R ≠ 0)]
  nlinarith only [hz]

/-- Every pair in the hyperbolic plane can be carried onto one vertical
line by a surjective isometry. -/
theorem exists_isometry_same_re (x y : ℍ) : ∃ e : ℍ ≃ᵢ ℍ, (e x).re = (e y).re := by
  by_cases same : x.re = y.re
  · exact ⟨IsometryEquiv.refl ℍ, same⟩
  let c := (x.re^2 + x.im^2 - (y.re^2 + y.im^2)) / (2*(x.re-y.re))
  have center : c * (2*(x.re-y.re)) = x.re^2 + x.im^2 - (y.re^2 + y.im^2) :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (sub_ne_zero.mpr same))
  let R := Real.sqrt ((x.re-c)^2 + x.im^2)
  have positive : 0 < (x.re-c)^2 + x.im^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos x.im_pos)
  have hR : 0 < R := Real.sqrt_pos.mpr positive
  have hx : (x.re-c)^2 + x.im^2 = R^2 := (Real.sq_sqrt positive.le).symm
  have hy : (y.re-c)^2 + y.im^2 = R^2 := by nlinarith only [center, hx]
  exact ⟨poleIsometry (c+R), (pole_on_circle c R x hR hx).trans (pole_on_circle c R y hR hy).symm⟩

/-- Isometric vertical coordinates for a prescribed pair of endpoints. -/
theorem exists_vertical_pair (x y : ℍ) :
    ∃ (e : ℍ ≃ᵢ ℍ) (a u v : ℝ), e x = verticalPoint a u ∧ e y = verticalPoint a v := by
  obtain ⟨e, h⟩ := exists_isometry_same_re x y
  refine ⟨e, (e x).re, Real.log (e x).im, Real.log (e y).im, (verticalPoint_log _).symm, ?_⟩
  rw [h]
  exact (verticalPoint_log _).symm

/-- Interpolating logarithmic heights on a fixed vertical line. -/
noncomputable def verticalChord (a u v t : ℝ) : ℍ := verticalPoint a ((1-t)*u + t*v)

theorem verticalChord_between (a u v : ℝ) :
    IsGeodesicBetween (verticalChord a u v) (verticalPoint a u) (verticalPoint a v) := by
  have h₀ : verticalChord a u v 0 = verticalPoint a u := by simp [verticalChord]
  have h₁ : verticalChord a u v 1 = verticalPoint a v := by simp [verticalChord]
  refine ⟨⟨fun s _ t _ ↦ ?_⟩, h₀, h₁⟩
  rw [h₀, h₁]
  simp only [verticalChord, (verticalPoint_isometry a).dist_eq, Real.dist_eq, ← abs_mul]
  congr 1
  ring

/-- Mathlib's concrete metric upper half-plane is a geodesic space. -/
noncomputable instance hyperbolicGeodesicSpace : GeodesicSpace ℍ where
  exists_geodesic x y := by
    obtain ⟨e, a, u, v, hx, hy⟩ := exists_vertical_pair x y
    have H := verticalChord_between a u v
    refine ⟨fun t ↦ e.symm (verticalChord a u v t), ⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
    · simpa only [e.symm.dist_eq] using H.1.dist_eq s hs t ht
    · exact (congrArg e.symm (H.2.1.trans hx.symm)).trans (e.symm_apply_apply x)
    · exact (congrArg e.symm (H.2.2.trans hy.symm)).trans (e.symm_apply_apply y)

end CurvatureSign.Transport
