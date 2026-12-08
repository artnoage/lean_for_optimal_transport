module

public import CurvatureSign.Complexes.ChartLocalization
public import CurvatureSign.Complexes.GraphChart

/-!
# The local potential in coordinates at a cover center

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X Γ : Type*} [MetricSpace X] [MetricSpace Γ] {o : X} {R : ℝ}

/-- From positive chart radii 12r(o), choose finitely many r(o)-balls and one
step bound δ. A moving or shortened observer endpoint within δ of a covered
node then lies in the same 2r(o)-ball. -/
theorem finite_chart_cover [CompactSpace X] (r : X → ℝ) (hr : ∀ p, 0 < r p) :
    ∃ F : Finset X, ∃ δ : ℝ, 0 < δ ∧ (∀ o ∈ F, δ ≤ r o/4) ∧
      ∀ x : X, ∃ o ∈ F, x ∈ Metric.ball o (r o) ∧
        Metric.closedBall x δ ⊆ Metric.ball o (2*r o) := by
  classical
  obtain ⟨F,hF⟩ := finite_cover_nhds (fun o ↦ Metric.ball_mem_nhds o (hr o))
  have lower (A : Finset X) : ∃ d : ℝ, 0 < d ∧ ∀ o ∈ A, d ≤ r o/4 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert o A _ ih =>
      obtain ⟨d,hd,hA⟩ := ih
      refine ⟨min (r o/4) d, lt_min (div_pos (hr o) (by norm_num)) hd, ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hA q hq)
  obtain ⟨δ,hδ,hstep⟩ := lower F
  refine ⟨F,δ,hδ,hstep,?_⟩
  intro x
  have hx : x ∈ ⋃ o ∈ F, Metric.ball o (r o) := by rw [hF]; exact mem_univ x
  obtain ⟨o,ho,hxo⟩ := mem_iUnion₂.mp hx
  refine ⟨o,ho,hxo,?_⟩
  intro p hp
  apply Metric.mem_ball.mpr
  linarith only [dist_triangle p x o, Metric.mem_closedBall.mp hp, Metric.mem_ball.mp hxo,
    hstep o ho, hr o]

theorem coneChartMap_radius (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hR : 0 < R) (ho : (e ⟨o, Metric.mem_ball_self hR⟩).val = apex)
    {p : X} (hp : p ∈ Metric.ball o R) : radius (coneChartMap e p) = dist p o := by
  rw [← coneChartMap_dist e p hp o (Metric.mem_ball_self hR), coneChartMap_center e hR ho,
    dist_apex_right]

/-- Every ambient geodesic between points of the smaller ball stays inside it.
The intermediate 2s-ball fits inside the chart; the cone radius bound then sharpens
the containment to the original open ball. This works for arbitrary metric links. -/
theorem conical_chart_chord_in_ball
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hR : 0 < R) (ho : (e ⟨o, Metric.mem_ball_self hR⟩).val = apex)
    {s : ℝ} (hsR : 2*s ≤ R) {a b : X} {γ : ℝ → X} (hγ : IsGeodesicBetween γ a b)
    (ha : a ∈ Metric.ball o s) (hb : b ∈ Metric.ball o s) :
    MapsTo γ (Icc 0 1) (Metric.ball o s) := by
  have houter := (chord_in_double_ball hγ ha hb).mono_right (Metric.ball_subset_ball hsR)
  have hg := chart_geodesic (coneChartMap_dist e) hγ houter
  have rad (t : ℝ) (ht : t ∈ Icc 0 1) :
      radius ((coneChartMap e ∘ γ) t) = dist (γ t) o :=
    coneChartMap_radius e hR ho (houter ht)
  let m := max (dist a o) (dist b o)
  have h₀ : radius ((coneChartMap e ∘ γ) 0) ≤ m := by
    rw [rad 0 zero_mem_unit, hγ.2.1]
    exact le_max_left _ _
  have h₁ : radius ((coneChartMap e ∘ γ) 1) ≤ m := by
    rw [rad 1 one_mem_unit, hγ.2.2]
    exact le_max_right _ _
  intro t ht
  apply Metric.mem_ball.mpr
  rw [← rad t ht]
  exact (GraphCone.radius_on_chord_le hg.1 h₀ h₁ ht).trans_lt
    (max_lt (Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb))

namespace GraphCone.FiniteMetricLink

variable (G : FiniteMetricLink Γ)
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)

/-- The observer-independent function V on a chart, using the cone coordinates at o. -/
noncomputable def pullbackChartPotential (p : X) : ℝ := G.chartPotential (coneChartMap e p)

theorem pullbackChartPotential_lipschitz (hshort : ∀ i, (G.edge i).length < π) :
    ∃ L : ℝ≥0, LipschitzOnWith L (G.pullbackChartPotential e) (Metric.ball o R) := by
  obtain ⟨L,hL⟩ := G.chartPotential_lipschitz hshort
  refine ⟨L, lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
  simpa only [pullbackChartPotential, coneChartMap_dist e p hp q hq] using
    hL.dist_le_mul (coneChartMap e p) (coneChartMap e q)

theorem pullbackChartPotential_convex (hshort : ∀ i, (G.edge i).length < π)
    {s : ℝ} (hsR : 2*s ≤ R) {a b : X} {γ : ℝ → X} (hγ : IsGeodesicBetween γ a b)
    (ha : a ∈ Metric.ball o s) (hb : b ∈ Metric.ball o s) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ G.pullbackChartPotential e (γ t)) := by
  have hS := (chord_in_double_ball hγ ha hb).mono_right (Metric.ball_subset_ball hsR)
  exact G.chartPotential_convex hshort (chart_geodesic (coneChartMap_dist e) hγ hS).1

/-- Distance preservation on the chart ball takes every prescribed ambient arm
to a cone arm and preserves its pairing and turn. The image may omit cone directions. -/
theorem comparison_in_isometric_coordinates {f : X → PhysicalCone Γ}
    (hi : ∀ p ∈ Metric.ball o R, ∀ q ∈ Metric.ball o R, dist (f p) (f q) = dist p q)
    (hshort : ∀ i, (G.edge i).length < π)
    (hR : 0 < R) (ho : f o = apex)
    {s : ℝ} (hsR : 2*s ≤ R) {a x b w : X} {ξ ζ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hη : IsGeodesicBetween η x w) (ha : a ∈ Metric.ball o s) (hx : x ∈ Metric.ball o s)
    (hb : b ∈ Metric.ball o s) (hw : w ∈ Metric.ball o s) :
    Fsq w b - Fsq w x - dist w o * (G.chartPotential (f a) +
      G.chartPotential (f b) - 2*G.chartPotential (f x)) ≤
      upProd ξ η + s*(3 + G.coefficient*G.profileBound)*sqrt (DeltaSq ξ ζ) + dist x b^2/2 := by
  have s_pos : 0 < s := dist_nonneg.trans_lt (Metric.mem_ball.mp hx)
  have sub : Metric.ball o s ⊆ Metric.ball o R := Metric.ball_subset_ball (by linarith)
  have outer {p : X} {γ : ℝ → X} (hg : IsGeodesicBetween γ x p) (hp : p ∈ Metric.ball o s) :
      MapsTo γ (Icc 0 1) (Metric.ball o R) :=
    (chord_in_double_ball hg hx hp).mono_right (Metric.ball_subset_ball hsR)
  have hξR := outer hξ ha
  have hζR := outer hζ hb
  have hηR := outer hη hw
  have radial {p : X} (hp : p ∈ Metric.ball o R) : radius (f p) = dist p o := by
    rw [← hi p hp o (Metric.mem_ball_self hR),ho,dist_apex_right]
  have hr {p : X} (hp : p ∈ Metric.ball o s) : radius (f p) ≤ s :=
    (radial (sub hp)).trans_le (Metric.mem_ball.mp hp).le
  have H := G.chartPotential_comparison hshort (chart_geodesic hi hξ hξR)
    (chart_geodesic hi hζ hζR) (chart_geodesic hi hη hηR) (hr ha) (hr hx) (hr hb) (hr hw)
  simpa only [Fsq, hi b (sub hb) w (sub hw), hi x (sub hx) w (sub hw),
    radial (sub hw), (chart_pairing_turn hi hξR hηR).1,
    (chart_pairing_turn hi hξR hζR).2, hi x (sub hx) b (sub hb)] using H

/-- All three paths are supplied in the ambient space. The observer weight is its
distance to the cover center. The error constant uses only the chosen radius and link. -/
theorem pullbackChartPotential_comparison (hshort : ∀ i, (G.edge i).length < π)
    (hR : 0 < R) (ho : (e ⟨o, Metric.mem_ball_self hR⟩).val = apex)
    {s : ℝ} (hsR : 2*s ≤ R) {a x b w : X} {ξ ζ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hη : IsGeodesicBetween η x w) (ha : a ∈ Metric.ball o s) (hx : x ∈ Metric.ball o s)
    (hb : b ∈ Metric.ball o s) (hw : w ∈ Metric.ball o s) :
    Fsq w b - Fsq w x - dist w o * (G.pullbackChartPotential e a +
      G.pullbackChartPotential e b - 2*G.pullbackChartPotential e x) ≤
      upProd ξ η + s*(3 + G.coefficient*G.profileBound)*sqrt (DeltaSq ξ ζ) + dist x b^2/2 :=
  G.comparison_in_isometric_coordinates (coneChartMap_dist e) hshort hR
    (coneChartMap_center e hR ho) hsR hξ hζ hη ha hx hb hw

end GraphCone.FiniteMetricLink

end CurvatureSign
