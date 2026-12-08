module

public import CurvatureSign.GraphCones.ConeSpace
public import CurvatureSign.GraphCones.RegularAngle
public import CurvatureSign.Metric.GenerationConclusions

/-!
# The spatial split on finite graph cones

For a finite link presented by shortest-path edges shorter than π, the prescribed
incoming and outgoing functions satisfy the spatial hypotheses on every apex ball.
The backward selector is arbitrary among ambient geodesics, and the estimates hold
for every forward and observer arm.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

theorem angle_ball (hshort : ∀ i, (G.edge i).length < π) {p x r w : PhysicalCone Γ}
    {γ ζ η : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x p)
    (hζ : IsGeodesicBetween ζ x r) (hη : IsGeodesicBetween η x w) {R : ℝ}
    (hx : radius x ≤ R) (hw : radius w ≤ R) (hp : radius p ≤ R) (hr : radius r ≤ R) :
    -(R * (3 + G.coefficient * G.profileBound) * sqrt (DeltaSq γ ζ)) ≤
      upProd γ η + upProd ζ η + chordRightDeriv (G.incoming w) γ + chordRightDeriv (G.incoming w) ζ := by
  have hR := (radius_nonneg _).trans hw
  have hM := G.coefficient_nonneg
  have hK := zero_le_one.trans G.one_le_profileBound
  rcases x with ⟨a | q⟩
  · cases a
    have h₀ := G.corrected_pairing_apex hshort hγ hη
    have h₁ := G.corrected_pairing_apex hshort hζ hη
    have hpos : 0 ≤ R * (3 + G.coefficient * G.profileBound) * sqrt (DeltaSq γ ζ) := by positivity
    linarith only [h₀, h₁, hpos]
  · rcases G.cover q.1 with hvertex | ⟨i, hi⟩
    · have h := G.angle_at_vertex hshort q hvertex hγ hζ hη hx hw
      apply le_trans _ h
      have hscale := mul_le_mul_of_nonneg_left G.one_le_profileBound hM
      rw [mul_one] at hscale
      exact neg_le_neg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hscale 3) hR) (sqrt_nonneg _))
    · exact G.angle_in_page hshort i q hi hγ hζ hη hx hw hp hr

/-- (H) and (*) on any subset of a bounded apex ball. The moving-arm cutoff may have
any positive value. Both curvature constants are independent of the ball. -/
theorem spatialSplitOn (hshort : ∀ i, (G.edge i).length < π) {s : Set (PhysicalCone Γ)}
    {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x ∈ s, radius x ≤ R)
    (φ : PhysicalCone Γ → EReal) (lam : ℝ) {a : ℝ} (ha : 0 < a)
    (back : PhysicalCone Γ → PhysicalCone Γ → ℝ → PhysicalCone Γ)
    (hb : ∀ p q, IsGeodesicBetween (back p q) p q) :
    ∃ L, SpatialSplitOn s φ lam back G.incoming G.outgoing a L 0 1
      (R * (3 + G.coefficient * G.profileBound)) := by
  obtain ⟨L, hL, hnode⟩ := G.split_lip_ball hshort hR
  obtain ⟨L', hL', hchord⟩ := G.spatialChord_ball hshort hR
  have hM := G.coefficient_nonneg
  have hK := zero_le_one.trans G.one_le_profileBound
  refine ⟨max L L', ⟨⟨ha, hL.trans (le_max_left _ _), le_rfl, zero_le_one, ?_, ?_, ?_, ?_⟩,
    by positivity, ?_⟩⟩
  · intro w _ x _
    unfold Fsq outgoing
    ring
  · intro w hw x hx y hy
    obtain ⟨h₀, h₁⟩ := hnode w y x (hs _ hw) (hs _ hy) (hs _ hx)
    rw [dist_comm y x] at h₀ h₁
    have h := mul_le_mul_of_nonneg_right (le_max_left L L') (dist_nonneg (x := x) (y := y))
    exact ⟨h₀.trans h, h₁.trans h⟩
  · exact fun x _ y _ _ ↦ hb x y
  · intro x hx y hy w hw _ γ hg _
    obtain ⟨hsplit, hlip, hA, hG⟩ := hchord w γ hg.1 (hs _ hw)
      (by rw [hg.2.1]; exact hs _ hx) (by rw [hg.2.2]; exact hs _ hy)
    refine ⟨hsplit, ?_, hA, hG⟩
    intro p hp q hq
    obtain ⟨ha', hb'⟩ := hlip p hp q hq
    have h := mul_le_mul_of_nonneg_right (le_max_right L L') (dist_nonneg (x := γ p) (y := γ q))
    exact ⟨ha'.trans h, hb'.trans h⟩
  · intro y hy x hx z hz w hw _ _ ζ η hζ _ hη _
    exact G.angle_ball hshort (hb x y) hζ hη (hs _ hx) (hs _ hw) (hs _ hy) (hs _ hz)

/-- The spatial patch hypothesis in the generation theorem, with closed apex balls
and the paper's energy-domain intersections. -/
theorem spatialPatches (hshort : ∀ i, (G.edge i).length < π)
    (φ : PhysicalCone Γ → EReal) (lam : ℝ) : SpatialPatches φ lam := by
  choose back hb using G.cone_geodesic.exists_geodesic
  intro p _
  let R := radius p + 1
  have hR : 0 ≤ R := add_nonneg (radius_nonneg _) zero_le_one
  let K := Metric.closedBall (apex : PhysicalCone Γ) R
  have inner : p ∈ interior K := Metric.ball_subset_interior_closedBall (by
    rw [Metric.mem_ball, dist_apex_right]
    dsimp [R]
    linarith)
  have hs : ∀ x ∈ dom φ ∩ K, radius x ≤ R := fun x hx ↦ by
    simpa only [K, Metric.mem_closedBall, dist_apex_right] using hx.2
  obtain ⟨L, h⟩ := G.spatialSplitOn hshort hR hs φ lam one_pos back hb
  exact ⟨K, Metric.isClosed_closedBall, Metric.isBounded_closedBall, inner,
    back, G.incoming, G.outgoing, 1, L, 0, 1, _, h⟩

/-- Flow generation and the minimizing-movement conclusions for a finite graph cone
presented by isometric short edges, under the paper's usual hypotheses on the energy. -/
theorem generation (hshort : ∀ i, (G.edge i).length < π)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty)
    (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam) : ∃ S, MovementConclusions φ lam S := by
  let : ProperSpace (PhysicalCone Γ) := G.cone_proper
  exact spatial_generation ⟨inferInstance, G.cone_geodesic, hbot, hdom, hlsc, hconv⟩
    (G.spatialPatches hshort φ lam)

end CurvatureSign.GraphCone.FiniteMetricLink
