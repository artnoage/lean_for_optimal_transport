module

public import CurvatureSign.Transport.HyperbolicVerticalComparison
public import CurvatureSign.Metric.Split

/-!
# Global CAT(0) comparison on the concrete hyperbolic plane

The vertical comparison transfers to an arbitrary pair by an isometry.
Testing its comparison point against any metric geodesic identifies the
point at the prescribed time. Two vertex-to-side comparisons then give the
two-side inequality used in the paper.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set EVIPaper.Sec2
open scoped UpperHalfPlane

private theorem exists_hyperbolic_comparison_point (x y : ℍ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ m : ℍ, ∀ z : ℍ, dist z m ^ 2 ≤
      (1-t) * dist z x ^ 2 + t * dist z y ^ 2 - t*(1-t)*dist x y ^ 2 := by
  obtain ⟨e, a, u, v, hx, hy⟩ := exists_vertical_pair x y
  refine ⟨e.symm (verticalChord a u v t), fun z ↦ ?_⟩
  have H := verticalChord_anchor_sq (e z) a u v ht
  rw [← hx, ← hy, e.dist_eq, e.dist_eq, e.dist_eq] at H
  rw [← e.dist_eq z (e.symm (verticalChord a u v t)), e.apply_symm_apply]
  exact H

/-- Global vertex-to-side comparison along every metric geodesic in the
upper half-plane, including constant geodesics and endpoint times. -/
theorem hyperbolic_geodesic_anchor_sq {γ : ℝ → ℍ} (hγ : IsGeodesic γ) (z : ℍ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist z (γ t)^2 ≤ (1-t)*dist z (γ 0)^2 + t*dist z (γ 1)^2 - t*(1-t)*dist (γ 0) (γ 1)^2 := by
  obtain ⟨m, M⟩ := exists_hyperbolic_comparison_point (γ 0) (γ 1) ht
  have B := M (γ t)
  rw [dist_comm (γ t) (γ 0), hγ.dist_zero_left ht, hγ.dist_one_right ht] at B
  have eq : γ t = m := dist_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith only [B, sq_nonneg (dist (γ t) m)]))
  rw [eq]
  exact M z

/-- The project CAT(0) condition holds globally for the actual Poincaré
metric on mathlib's upper half-plane. -/
theorem hyperbolic_cat0 : CAT0On (univ : Set ℍ) := by
  intro ξ η hξ hη origin _ _ _ s hs t ht
  have side := hyperbolic_geodesic_anchor_sq hη (ξ s) ht
  have vertex := hyperbolic_geodesic_anchor_sq hξ (η 1) hs
  rw [← origin, dist_comm (ξ s) (ξ 0), hξ.dist_zero_left hs] at side
  rw [dist_comm (η 1) (ξ s), dist_comm (η 1) (ξ 0), dist_comm (η 1) (ξ 1)] at vertex
  rw [← origin]
  nlinarith only [side, mul_le_mul_of_nonneg_left vertex ht.1]

end CurvatureSign.Transport
