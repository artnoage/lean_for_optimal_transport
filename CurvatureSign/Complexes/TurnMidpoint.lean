module

public import CurvatureSign.GraphCones.Apex
public import EVIPaper.Found.G.PhysicalConeRadialLaw
public import EVIPaper.Found.G.Convexity

/-!
# Midpoint control of the semiconvex remainder in a cone chart

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone
open scoped NNReal

namespace GraphCone

variable {Γ : Type*} [MetricSpace Γ]

private theorem dist_sq_scale_two (p q : PhysicalCone Γ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    dist (scale s p) (scale t q)^2 = (s*radius p)^2 + (t*radius q)^2 -
        s*t*(radius p^2 + radius q^2 - dist p q^2) := by
  rw [dist_sq, dist_sq]
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩ <;>
    simp [scale, hs, ht, apex, positive, costSq, radius]
  ring

/-- At the vertex of a metric cone the two-parameter quotient is constant
on the positive unit square. This also covers zero-length rays. -/
theorem upProd_from_apex {ξ ζ : ℝ → PhysicalCone Γ} {a b : PhysicalCone Γ}
    (hξ : IsGeodesicBetween ξ apex a) (hζ : IsGeodesicBetween ζ apex b) :
    upProd ξ ζ = (radius a^2 + radius b^2 - dist a b^2)/2 := by
  unfold upProd
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_dbl_mem] with z hz
  have hs : z.1 ∈ Icc (0:ℝ) 1 := ⟨hz.1.1.le, hz.1.2⟩
  have ht : z.2 ∈ Icc (0:ℝ) 1 := ⟨hz.2.1.le, hz.2.2⟩
  rw [Theta, hξ.2.1, hζ.2.1, geodesic_from_apex hξ hs, geodesic_from_apex hζ ht,
    dist_apex_left, dist_apex_left, radius_scale hs.1, radius_scale ht.1,
    dist_sq_scale_two _ _ hz.1.1 hz.2.1, eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hz.1.1.ne') hz.2.1.ne')]
  ring

/-- Every midpoint of the two sampled rays has radius exactly εΔ/2.
No uniqueness of the joining segment is required. -/
theorem turn_midpoint_radius {ξ ζ β : ℝ → PhysicalCone Γ} {a b : PhysicalCone Γ}
    (hξ : IsGeodesicBetween ξ apex a) (hζ : IsGeodesicBetween ζ apex b)
    {ε : ℝ} (hε : ε ∈ Icc 0 1) (hβ : IsGeodesicBetween β (ξ ε) (ζ ε)) :
    radius (β (1/2)) = ε * sqrt (DeltaSq ξ ζ)/2 := by
  have hlaw := radius_sq_on_segment hβ.1 (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [hβ.2.1, hβ.2.2, geodesic_from_apex hξ hε, geodesic_from_apex hζ hε,
    radius_scale hε.1, radius_scale hε.1, dist_scale hε.1] at hlaw
  have hΔ : sqrt (DeltaSq ξ ζ)^2 = 2*radius a^2 + 2*radius b^2 - dist a b^2 := by
    rw [sq_sqrt (DeltaSq_nonneg hξ.1 hζ.1 (hξ.2.1.trans hζ.2.1.symm)), DeltaSq,
      hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2, dist_apex_left, dist_apex_left, upProd_from_apex hξ hζ]
    ring
  apply (sq_eq_sq₀ (radius_nonneg _) (div_nonneg (mul_nonneg hε.1 (sqrt_nonneg _)) (by norm_num))).mp
  linear_combination hlaw - ε^2*hΔ/4

end GraphCone

variable {X : Type*} [MetricSpace X]

private theorem real_endpoint_bound {H : X → ℝ} {K : ℝ} {γ : ℝ → X}
    (he : EndpointInequality (fun p ↦ (H p : EReal)) (-K) γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    H (γ t) ≤ (1-t)*H (γ 0) + t*H (γ 1) + K/2*t*(1-t)*dist (γ 0) (γ 1)^2 := by
  simpa only [EReal.toReal_coe, EReal.coe_le_coe_iff, neg_div, neg_mul, sub_neg_eq_add] using
    he (EReal.coe_lt_top _) (EReal.coe_lt_top _) t ht

/-- A single positive sampling time suffices. Endpoint semiconvexity on the three
chords and the local midpoint bound control the full second difference. -/
theorem semiconvex_remainder_at_node {H : X → ℝ} {s : Set X} {L : ℝ≥0} {K : ℝ}
    (hL : LipschitzOnWith L H s) (hK : 0 ≤ K) {a x b : X} {ξ ζ β : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    {ε : ℝ} (hε : ε ∈ Ioc 0 1) (hβ : IsGeodesicBetween β (ξ ε) (ζ ε))
    (hx : x ∈ s) (hm : β (1/2) ∈ s) (hmid : dist x (β (1/2)) ≤ ε*sqrt (DeltaSq ξ ζ)/2)
    (eξ : EndpointInequality (fun p ↦ (H p : EReal)) (-K) ξ)
    (eζ : EndpointInequality (fun p ↦ (H p : EReal)) (-K) ζ)
    (eβ : EndpointInequality (fun p ↦ (H p : EReal)) (-K) β) :
    -(L*sqrt (DeltaSq ξ ζ)) - K/2*(dist x a^2 + dist x b^2) ≤ H a + H b - 2*H x := by
  have hI : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le, hε.2⟩
  have h₁ := real_endpoint_bound eξ hI
  have h₂ := real_endpoint_bound eζ hI
  have h₃ := real_endpoint_bound eβ (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [hξ.2.1, hξ.2.2] at h₁
  rw [hζ.2.1, hζ.2.2] at h₂
  rw [hβ.2.1, hβ.2.2] at h₃
  have hdξ := hξ.1.dist_zero_left hI
  have hdζ := hζ.1.dist_zero_left hI
  rw [hξ.2.1, hξ.2.2, dist_comm x (ξ ε)] at hdξ
  rw [hζ.2.1, hζ.2.2] at hdζ
  have hdist := (dist_triangle (ξ ε) x (ζ ε)).trans_eq (congrArg₂ (·+·) hdξ hdζ)
  have hsq : dist (ξ ε) (ζ ε)^2 ≤ 2*ε^2*(dist x a^2 + dist x b^2) := calc
    _ ≤ (ε*dist x a + ε*dist x b)^2 := pow_le_pow_left₀ dist_nonneg hdist 2
    _ ≤ _ := by nlinarith only [sq_nonneg (ε*dist x a - ε*dist x b)]
  have h₄ := hL.dist_le_mul x hx (β (1/2)) hm
  rw [Real.dist_eq] at h₄
  have hgap := (le_abs_self _).trans (h₄.trans (mul_le_mul_of_nonneg_left hmid L.coe_nonneg))
  apply le_of_mul_le_mul_left (a := ε) _ hε.1
  nlinarith only [h₁, h₂, h₃, hgap, mul_le_mul_of_nonneg_left hsq hK]

end CurvatureSign
