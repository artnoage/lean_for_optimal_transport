/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.SphereAnglePhysical

/-! codex. Boundary checks and transitive axiom audit for the C5
proof. The lower triangle boundary includes zero comparison distance when the
two radial angles coincide. The upper triangle boundary attains cosine -1. -/

namespace EVIPaper.SphereAngle

open Sec2 Sec5 Real Set

theorem comparison_at_triangle_endpoints {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hπ : α + β < π) :
    (cos |α - β| - cos α * cos β) / (sin α * sin β) = 1 ∧
    (α ^ 2 + β ^ 2 - |α - β| ^ 2) / (2 * α * β) = 1 ∧
    (cos (α + β) - cos α * cos β) / (sin α * sin β) = -1 ∧
    (α ^ 2 + β ^ 2 - (α + β) ^ 2) / (2 * α * β) = -1 := by
  have hsα := sin_pos_of_pos_of_lt_pi hα (by linarith only [hπ, hβ])
  have hsβ := sin_pos_of_pos_of_lt_pi hβ (by linarith only [hπ, hα])
  constructor
  · rw [cos_abs, cos_sub]
    field_simp [hsα.ne', hsβ.ne']
    ring
  constructor
  · rw [sq_abs]
    field_simp
    ring
  constructor
  · rw [cos_add]
    field_simp [hsα.ne', hsβ.ne']
    ring
  · field_simp
    ring

/-- No positivity or inhabitation requirement on the number of directions is
hidden in the arbitrary-family statement. -/
example {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]
    (K : MetricCone P C) (x : P) : GramLAC 0 x := by
  apply gramLAC_base_of_cone K
  intro γ _ _ _ b _
  simp

#check @gramLAC_base_of_cone
#check @lac_base_of_gram_cone
#print axioms convexOn_cosSqrt
#print axioms sphericalCosine_le_euclideanCosine
#print axioms theta_lift_parameter_eq
#print axioms theta_lift_parameter_le
#print axioms upProd_le_affine_of_theta_pullback
#print axioms cos_upAngle_lift_le
#print axioms gramLAC_base_of_cone
#print axioms lac_base_of_gram_cone
#print axioms comparison_at_triangle_endpoints

open Sec2 Sec3 Sec5

/-- The ambient real-line metric genuinely admits the long geodesics excluded by
the abstract bounded-base MetricCone interface. Their distance is not truncated. -/
theorem real_geodesic_longer_than_pi :
    IsGeodesic (seg (0 : ℝ) (4 * Real.pi)) ∧
      Real.pi < dist (seg (0 : ℝ) (4 * Real.pi) 0) (seg (0 : ℝ) (4 * Real.pi) 1) := by
  refine ⟨isGeodesic_seg _ _, ?_⟩
  rw [seg_zero, seg_one, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
  linarith only [Real.pi_pos]

/-- The transfer specializes to the ordinary unbounded real line without any
diameter premise and still quantifies over all its nonconstant geodesics. -/
theorem real_gram_transfer {m : ℕ} {x : ℝ}
    (hGram : GramLAC m (PhysicalCone.unitLift x)) : GramLAC m x :=
  gramLAC_base_of_physicalCone hGram

/-- The zero-direction boundary imposes no hidden nonemptiness on the family. -/
example {X : Type*} [MetricSpace X] (x : X) : GramLAC 0 x := by
  apply gramLAC_base_of_physicalCone
  intro γ _ _ _ b _
  simp

#check @gramLAC_base_of_physicalCone
#check @lac_base_of_gram_physicalCone
#print axioms upAngle_congrOn_unit
#print axioms gramLAC_of_closedBall
#print axioms gramLAC_base_of_physicalCone
#print axioms lac_base_of_gram_physicalCone
#print axioms real_geodesic_longer_than_pi
#print axioms real_gram_transfer

end EVIPaper.SphereAngle
