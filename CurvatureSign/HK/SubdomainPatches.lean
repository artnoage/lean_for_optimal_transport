module

public import CurvatureSign.HK.RadialAngle
public import CurvatureSign.HK.SubdomainComparison
public import CurvatureSign.Metric.ChainGeneration
public import EVIPaper.Found.E.HKGeodesicExistence

/-!
# Spatial patches for the short-base HK split

The same constant bounds the angle and the two Lipschitz norms on each
closed ball about zero. Convexity of the mass radius bounds all points of
every endpoint chord.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

private theorem dist_le_two_radius {x w : HKMeasure X} {R : ℝ} (hx : massRadius x.toFiniteMeasure ≤ R)
    (hw : massRadius w.toFiniteMeasure ≤ R) : dist x w ≤ 2*R := by
  have H := dist_triangle x (⟨0⟩ : HKMeasure X) w
  rw [dist_comm (⟨0⟩ : HKMeasure X) w, ← massRadius_eq_dist_zero, ← massRadius_eq_dist_zero] at H
  linarith only [H,hx,hw]

/-- On an apex ball of radius R both pieces are Lipschitz in their argument
with constant 2R + R/cos²D, uniformly in the observer in the same ball. -/
theorem radial_split_lipschitz_on_ball (D : ℝ) {R : ℝ} (hR : 0 ≤ R) {x y w : HKMeasure X}
    (hx : massRadius x.toFiniteMeasure ≤ R) (hy : massRadius y.toFiniteMeasure ≤ R)
    (hw : massRadius w.toFiniteMeasure ≤ R) :
    |radialCorrection D w x-radialCorrection D w y| ≤ (2*R+R/cos D^2)*dist x y ∧
    |radialRemainder D w x-radialRemainder D w y| ≤ (2*R+R/cos D^2)*dist x y := by
  have hc : massRadius w.toFiniteMeasure/cos D^2 ≤ R/cos D^2 := div_le_div_of_nonneg_right hw (sq_nonneg _)
  have hA := (radialCorrection_lipschitz D w).dist_le_mul x y
  rw [Real.dist_eq] at hA
  have ha := hA.trans (mul_le_mul_of_nonneg_right hc (dist_nonneg (x := x) (y := y)))
  have hf : |Fsq w x-Fsq w y| ≤ (2*R)*dist x y := by
    have H : Fsq w x-Fsq w y = (dist x w-dist y w)*((dist x w+dist y w)/2) := by
      unfold Fsq
      ring
    rw [H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (dist x w+dist y w)/2), mul_comm (2*R)]
    exact mul_le_mul (abs_dist_sub_le x y w)
      (by linarith only [dist_le_two_radius hx hw, dist_le_two_radius hy hw]) (by positivity) dist_nonneg
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg), ?_⟩
  have eq : radialRemainder D w x-radialRemainder D w y =
      (Fsq w x-Fsq w y)-(radialCorrection D w x-radialCorrection D w y) := by
    unfold radialRemainder
    ring
  rw [eq]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add hf ha
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [hΩ : IsClosed Ω]

/-- The spatial hypotheses of Theorem t:split on any set of bounded mass
radius. Every supplied backward geodesic selector is allowed. -/
theorem subdomain_spatialSplitOn (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hπ : Metric.diam Ω < π/2)
    {s : Set (HKMeasure Ω)} {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x ∈ s, massRadius x.toFiniteMeasure ≤ R)
    (φ : HKMeasure Ω → EReal) (lam : ℝ) {a : ℝ} (ha : 0 < a) (back : HKMeasure Ω → HKMeasure Ω → ℝ → HKMeasure Ω)
    (hb : ∀ x y, IsGeodesicBetween (back x y) x y) :
    SpatialSplitOn s φ lam back (radialCorrection (Metric.diam Ω)) (radialRemainder (Metric.diam Ω))
      a (2*R+R/cos (Metric.diam Ω)^2) 0 1 (2*R+R/cos (Metric.diam Ω)^2) := by
  let D := Metric.diam Ω
  have hL : 0 ≤ 2*R+R/cos D^2 := add_nonneg (by positivity) (div_nonneg hR (sq_nonneg _))
  refine ⟨⟨ha,hL,le_rfl,zero_le_one,?_,?_,?_,?_⟩,hL,?_⟩
  · intro w _ x _
    unfold radialRemainder
    ring
  · intro w hw x hx y hy
    simpa only [dist_comm y x] using radial_split_lipschitz_on_ball D hR (hs y hy) (hs x hx) (hs w hw)
  · exact fun x _ y _ _ ↦ hb x y
  · intro x hx y hy w hw _ γ hg _
    have bound (t : ℝ) (ht : t ∈ Icc 0 1) : massRadius (γ t).toFiniteMeasure ≤ R := by
      have H := massRadius_geodesic_convex hg.1 ht
      rw [hg.2.1,hg.2.2] at H
      linarith only [H, mul_le_mul_of_nonneg_left (hs x hx) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (hs y hy) ht.1]
    have HH := subdomain_radial_split hne hcomp hπ w hg.1
    refine ⟨fun _ _ ↦ by unfold radialRemainder; ring,
      fun u hu v hv ↦ radial_split_lipschitz_on_ball D hR (bound u hu) (bound v hv) (hs w hw), ?_, HH.2⟩
    simpa only [chordQuadratic,zero_div,zero_mul,add_zero] using HH.1
  · intro y _ x hx z _ w hw _ _ ζ η hζ _ hη _
    have H := subdomain_radial_angle D (hb x y) hζ hη
    apply le_trans _ H
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact add_le_add (dist_le_two_radius (hs x hx) (hs w hw))
      (div_le_div_of_nonneg_right (hs w hw) (sq_nonneg _))

/-- The actual spatial patches on every short nonempty compact convex
Euclidean domain, including the patch around the zero measure. -/
theorem subdomain_spatialPatches (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω)
    (hπ : Metric.diam Ω < π/2) (φ : HKMeasure Ω → EReal) (lam : ℝ) : SpatialPatches φ lam := by
  choose back hb using (hk_geodesicSpace_closed_convex hΩ hconv).exists_geodesic
  intro p _
  let R := massRadius p.toFiniteMeasure + 1
  have hR : 0 ≤ R := add_nonneg (massRadius_nonneg _) zero_le_one
  let K := Metric.closedBall (⟨0⟩ : HKMeasure Ω) R
  have inner : p ∈ interior K := Metric.ball_subset_interior_closedBall (by
    rw [Metric.mem_ball, ← massRadius_eq_dist_zero]
    exact lt_add_one _)
  have bound : ∀ x ∈ dom φ ∩ K, massRadius x.toFiniteMeasure ≤ R := fun x hx ↦ by
    simpa only [K, Metric.mem_closedBall, massRadius_eq_dist_zero] using hx.2
  exact ⟨K, Metric.isClosed_closedBall, Metric.isBounded_closedBall, inner, back, _, _, 1, _, 0, 1, _,
    subdomain_spatialSplitOn hne hcomp hπ hR bound φ lam one_pos back hb⟩

end CurvatureSign.HK

