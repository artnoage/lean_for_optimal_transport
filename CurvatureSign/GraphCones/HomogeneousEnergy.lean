module

public import CurvatureSign.GraphCones.EquilateralRealization
public import CurvatureSign.GraphCones.Lipschitz

/-!
# Lipschitz energies from a profile on a metric link

The homogeneous extension takes value zero at the apex. A bound on the angular
profile and its Lipschitz constant give a global Lipschitz bound on the cone.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.PhysicalCone

variable {Γ : Type*}

def homogeneousExtension (f : Γ → ℝ) (p : PhysicalCone Γ) : ℝ :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ q.2.val * f q.1)

theorem homogeneousExtension_ray (f : Γ → ℝ) (u : Γ) {r : ℝ} (hr : 0 ≤ r) :
    homogeneousExtension f (rayPoint u r) = r * f u := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint, homogeneousExtension, apex]
  · rw [rayPoint, unitLift, scale_positive hr]
    change (r * 1) * f u = _
    rw [mul_one]

variable [MetricSpace Γ]

private theorem homogeneous_lip_ordered {f : Γ → ℝ} {M L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ u, |f u| ≤ M) (hlip : ∀ u v, |f u - f v| ≤ L * dist u v)
    (u v : Γ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    |r * f u - s * f v| ≤ (M + L * (π/2)) * dist (rayPoint u r) (rayPoint v s) := by
  let D := dist (rayPoint u r) (rayPoint v s)
  have hD : 0 ≤ D := dist_nonneg
  have hs := hr.trans hrs
  by_cases hπ : dist u v ≤ π
  · have hdr := abs_dist_sub_le (rayPoint u r) (rayPoint v s) apex
    simp only [dist_apex_right, rayPoint, radius_scale hr, radius_scale hs, radius_unitLift, mul_one] at hdr
    change |r-s| ≤ D at hdr
    have hang := FiniteMetricLink.smallRadius_mul_angle_le (u := u) (v := v) hr hrs hπ
    have ht := abs_sub_le (r * f u) (r * f v) (s * f v)
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hr] at ht
    have h₁ := mul_le_mul_of_nonneg_left (hlip u v) hr
    have h₂ := mul_le_mul hdr (hb v) (abs_nonneg _) hD
    change _ ≤ (M + L * (π/2)) * D
    change r * dist u v ≤ (π/2) * D at hang
    linarith only [ht, h₁, h₂, mul_le_mul_of_nonneg_left hang hL]
  · have hval : D = r + s := by
      apply (sq_eq_sq₀ hD (add_nonneg hr hs)).mp
      rw [show D ^ 2 = _ from dist_sq_rayPoint u v hr hs, min_eq_left (le_of_not_ge hπ), cos_pi]
      ring
    have ht := abs_sub_le (r * f u) 0 (s * f v)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hr, abs_of_nonneg hs] at ht
    change _ ≤ (M + L * (π/2)) * D
    rw [hval]
    linarith only [ht, mul_le_mul_of_nonneg_left (hb u) hr, mul_le_mul_of_nonneg_left (hb v) hs,
      mul_nonneg (mul_nonneg hL (half_pos pi_pos).le) (add_nonneg hr hs)]

theorem homogeneousExtension_lip (o : Γ) {f : Γ → ℝ} {M L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ u, |f u| ≤ M) (hlip : ∀ u v, |f u - f v| ≤ L * dist u v)
    (p q : PhysicalCone Γ) :
    |homogeneousExtension f p - homogeneousExtension f q| ≤ (M + L * (π/2)) * dist p q := by
  have ordered (x y : PhysicalCone Γ) (h : radius x ≤ radius y) :
      |homogeneousExtension f x - homogeneousExtension f y| ≤ (M + L * (π/2)) * dist x y := by
    have hh := homogeneous_lip_ordered hL hb hlip (baseWithDefault o x) (baseWithDefault o y)
      (radius_nonneg x) h
    rwa [← homogeneousExtension_ray f _ (radius_nonneg x), ← homogeneousExtension_ray f _ (radius_nonneg y),
      rayPoint_coords, rayPoint_coords] at hh
  rcases le_total (radius p) (radius q) with h | h
  · exact ordered p q h
  · rw [abs_sub_comm, dist_comm]
    exact ordered q p h

theorem EquilateralGraph.lip_of_edge_lip (G : EquilateralGraph) (f : G.Point → ℝ) (L : ℝ)
    (h : ∀ i, ∀ s ∈ Icc 0 G.length, ∀ t ∈ Icc 0 G.length,
      |f (G.site i s) - f (G.site i t)| ≤ L * |s-t|) (p q : G.Point) :
    |f p - f q| ≤ L * dist p q := by
  have walk {x y : G.Point} {a : ℝ} (w : G.Walk x y a) : |f x - f y| ≤ L * a := by
    induction w with
    | refl => simp
    | edge i hs ht => exact h i _ hs _ ht
    | append _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add ih₁ ih₂)
  exact walk (G.exists_shortest_walk p q)

end CurvatureSign.GraphCone
