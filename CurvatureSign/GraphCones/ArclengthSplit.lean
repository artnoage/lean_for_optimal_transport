module

public import CurvatureSign.GraphCones.Subdivision
public import CurvatureSign.GraphCones.Attainment

/-!
# Spatial decomposition on the cone of a finite arclength graph

The correction functions are chosen once on the cone of the original metric graph.
Only their Lipschitz and angle constants depend on the ball.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ArclengthGraph

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable {Γ : Type*} [MetricSpace Γ] (G : ArclengthGraph Γ)

include G in
/-- The spatial conclusion of Theorem `t:taylor` on the original cone. All three arms
in the angle estimate are arbitrary, and the same two functions work on every ball. -/
theorem spatial_decomposition :
    ∃ A B : PhysicalCone Γ → PhysicalCone Γ → ℝ, ∀ R : ℝ, 0 ≤ R →
      ∃ L ≥ 0, ∃ C ≥ 0,
        (∀ (w : PhysicalCone Γ) (γ : ℝ → PhysicalCone Γ), IsGeodesic γ →
          radius w ≤ R → radius (γ 0) ≤ R → radius (γ 1) ≤ R →
          SpatialChord w (A w) (B w) L 0 1 γ) ∧
        ∀ {p x r w : PhysicalCone Γ} {γ ζ η : ℝ → PhysicalCone Γ},
          IsGeodesicBetween γ x p → IsGeodesicBetween ζ x r → IsGeodesicBetween η x w →
          radius x ≤ R → radius w ≤ R → radius p ≤ R → radius r ≤ R →
          -(C * sqrt (DeltaSq γ ζ)) ≤ upProd γ η + upProd ζ η +
            chordRightDeriv (A w) γ + chordRightDeriv (A w) ζ := by
  obtain ⟨H, _, hshort⟩ := G.exists_short_presentation pi_pos
  refine ⟨H.incoming, H.outgoing, fun R hR ↦ ?_⟩
  obtain ⟨L, hL, hchord⟩ := H.spatialChord_ball hshort hR
  have hM := H.coefficient_nonneg
  have hK := zero_le_one.trans H.one_le_profileBound
  refine ⟨L, hL, R * (3 + H.coefficient * H.profileBound), by positivity, hchord, ?_⟩
  exact fun hγ hζ hη hx hw hp hr ↦ H.angle_ball hshort hγ hζ hη hx hw hp hr

include G in
theorem generation {φ : PhysicalCone Γ → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam) :
    ∃ S, MovementConclusions φ lam S := by
  obtain ⟨H, _, hshort⟩ := G.exists_short_presentation pi_pos
  exact H.generation hshort hbot hdom hlsc hconv

include G in
theorem exact_steps {φ : PhysicalCone Γ → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam) :
    ∃ τ₀ > (0 : ℝ), ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ a : PhysicalCone Γ,
      (∀ b : ℝ, IsCompact {z | mmFunctional φ τ a z ≤ (b : EReal)}) ∧
      ∃ z, z ∈ dom φ ∧ IsMMStep φ τ a z := by
  obtain ⟨H, _, _⟩ := G.exists_short_presentation pi_pos
  exact H.exact_steps hbot hdom hlsc hconv

end CurvatureSign.GraphCone.ArclengthGraph
