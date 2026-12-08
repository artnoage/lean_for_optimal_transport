module

public import CurvatureSign.GraphCones.TaylorDepartureTest
public import CurvatureSign.GraphCones.ArclengthSplit

/-!
# The theta, tetrahedral and general graph-cone clauses of Theorem `t:taylor`

Both counterexamples use their explicit real-valued energies. In every
apex ball the same observer and the same sufficiently small mesh work for
the two tests. The spatial decomposition holds for every finite metric
graph given by its intrinsic arclength presentation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

/-- The counterexample clauses of Theorem `t:taylor` for one finite energy. -/
structure PureTestCounterexample {X : Type*} [MetricSpace X] (o : X) (φ : X → ℝ) : Prop where
  lipschitz : ∃ L ≥ 0, ∀ x y, |φ x-φ y| ≤ L*dist x y
  convex : ∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun t ↦ φ (γ t))
  two_minimizers : ∀ R > 0, ∀ τ > 0, τ < R/2 → ∃ a ∈ Metric.ball o R, ∃ x ∈ Metric.ball o R,
    ∃ y ∈ Metric.ball o R, x ≠ y ∧ IsMMStep (fun z ↦ (φ z : EReal)) τ a x ∧
      IsMMStep (fun z ↦ (φ z : EReal)) τ a y
  angle_credit : ∀ {x a w : X} {lam : ℝ}, lam ≤ 0 → ∀ (I : Set ℝ) {ξ η : ℝ → X},
    IsGeodesicBetween ξ x a → IsGeodesicBetween η x w →
    ExactStepCredit (fun y ↦ (φ y : EReal)) lam I a x w ξ η (upProd ξ η)
  both_fail : ∀ lam : ℝ, ∀ R > 0, ∃ w ∈ Metric.ball o R, ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
    ∃ a x b a' x' b', PureTestFailure (fun y ↦ (φ y : EReal)) (Metric.ball o R) (fun _ _ _ ↦ 0)
      lam τ C a x b w ∧ PureTestFailure (fun y ↦ (φ y : EReal)) (Metric.ball o R) observedIncrement
      lam τ C a' x' b' w

/-- The zero-allowance clause rules out AGS joint comparison, even when both
endpoints of the exact step and its fixed observer are required in one ball. -/
theorem PureTestCounterexample.no_joint {X : Type*} [MetricSpace X] {o : X} {φ : X → ℝ}
    (H : PureTestCounterexample o φ) (lam : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ w ∈ Metric.ball o R, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      ∃ a ∈ Metric.ball o R, ∃ x ∈ Metric.ball o R,
        IsMMStep (fun y ↦ (φ y : EReal)) τ a x ∧ ∀ I : Set ℝ, τ ∈ I →
          ¬JointComparisonOn (fun y ↦ (φ y : EReal)) (-max 0 (-lam)) I a x w := by
  obtain ⟨w, hw, h⟩ := H.both_fail lam R hR
  obtain ⟨τ₀, h₀, hf⟩ := h 0
  refine ⟨w, hw, τ₀, h₀, fun τ hτ ht ↦ ?_⟩
  obtain ⟨a, x, _, _, _, _, f, _⟩ := hf τ hτ ht
  exact ⟨a, f.points.1, x, f.points.2.1, f.exact_step, fun _ hI ↦ f.arrival_no_joint hI⟩

theorem ThetaBook.counterexample (T : ThetaBook) : PureTestCounterexample apex T.energy where
  lipschitz := T.energy_lipschitz
  convex := fun _ hγ ↦ T.energy_convex_on_chord hγ
  two_minimizers := by
    intro R _ τ hτ hR
    obtain ⟨ha,hx,hy,hne,h₁,h₂⟩ := T.two_minimizers_in_ball hτ hR
    exact ⟨_,ha,_,hx,_,hy,hne,h₁,h₂⟩
  angle_credit := by
    intro x a w lam h I ξ η hξ hη
    exact T.angle_credit_available h I hξ hη
  both_fail := by
    intro lam R hR
    obtain ⟨σ,_,hw,h⟩ := T.common_observer_failures hR lam
    refine ⟨_,hw,fun C ↦ ?_⟩
    obtain ⟨τ₀,h₀,hf⟩ := h C
    exact ⟨τ₀,h₀,fun τ hτ ht ↦ ⟨_,_,_,_,_,_,hf τ hτ ht⟩⟩

theorem TaylorPotential.counterexample (E : TaylorPotential) : PureTestCounterexample apex E.energy where
  lipschitz := E.energy_lipschitz
  convex := fun _ hγ ↦ E.energy_convex_on_chord hγ
  two_minimizers := by
    intro R _ τ hτ hR
    obtain ⟨ha,hx,hy,hne,h₁,h₂⟩ := E.two_minimizers_in_ball hτ hR
    exact ⟨_,ha,_,hx,_,hy,hne,h₁,h₂⟩
  angle_credit := by
    intro x a w lam h I ξ η hξ hη
    exact E.angle_credit_available h I hξ hη
  both_fail := by
    intro lam R hR
    obtain ⟨σ,_,hw,h⟩ := E.common_observer_failures hR lam
    refine ⟨_,hw,fun C ↦ ?_⟩
    obtain ⟨τ₀,h₀,hf⟩ := h C
    exact ⟨τ₀,h₀,fun τ hτ ht ↦ ⟨_,_,_,_,_,_,hf τ hτ ht⟩⟩

/-- Theorem `t:taylor`, including the
intrinsic Taylor cone at arccos(-1/3) and the uniform spatial clause. -/
theorem t_taylor :
    PureTestCounterexample apex TaylorPotential.taylor.energy ∧
    (∀ T : ThetaBook, PureTestCounterexample apex T.energy) ∧
    ∀ {Γ : Type*} [MetricSpace Γ], ArclengthGraph Γ →
      ∃ A B : PhysicalCone Γ → PhysicalCone Γ → ℝ, ∀ R : ℝ, 0 ≤ R →
        ∃ L ≥ 0, ∃ C ≥ 0,
          (∀ (w : PhysicalCone Γ) (γ : ℝ → PhysicalCone Γ), IsGeodesic γ →
            radius w ≤ R → radius (γ 0) ≤ R → radius (γ 1) ≤ R →
            SpatialChord w (A w) (B w) L 0 1 γ) ∧
          ∀ {p x r w : PhysicalCone Γ} {γ ζ η : ℝ → PhysicalCone Γ},
            IsGeodesicBetween γ x p → IsGeodesicBetween ζ x r → IsGeodesicBetween η x w →
            radius x ≤ R → radius w ≤ R → radius p ≤ R → radius r ≤ R →
            -(C*sqrt (DeltaSq γ ζ)) ≤ upProd γ η + upProd ζ η +
              chordRightDeriv (A w) γ + chordRightDeriv (A w) ζ :=
  ⟨TaylorPotential.taylor.counterexample,ThetaBook.counterexample,fun G ↦ G.spatial_decomposition⟩

end CurvatureSign.GraphCone
