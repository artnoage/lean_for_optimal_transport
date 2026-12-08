module

public import CurvatureSign.Complexes.ChartRemainder
public import CurvatureSign.Complexes.ChartTransfer

/-!
# Restricting centered charts and applying the remainder at a moving node

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X Y Γ : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Γ]

/-- A centered ball isometry restricts onto the entire smaller concentric ball.
Its coordinates there agree pointwise with the original chart. -/
theorem restrict_centered_ball_isometry {x : X} {y : Y} {R s : ℝ} (hR : 0 < R)
    (e : Metric.ball x R ≃ᵢ Metric.ball y R) (hxy : (e ⟨x, Metric.mem_ball_self hR⟩).val = y)
    (hs : 0 < s) (hsR : s ≤ R) :
    ∃ e' : Metric.ball x s ≃ᵢ Metric.ball y s,
      (∀ p : Metric.ball x s, (e' p).val = (e ⟨p.val, Metric.ball_subset_ball hsR p.property⟩).val) ∧
      (e' ⟨x, Metric.mem_ball_self hs⟩).val = y := by
  let incX (p : Metric.ball x s) : Metric.ball x R := ⟨p.val, Metric.ball_subset_ball hsR p.property⟩
  let incY (q : Metric.ball y s) : Metric.ball y R := ⟨q.val, Metric.ball_subset_ball hsR q.property⟩
  have radial (p : Metric.ball x R) : dist (e p).val y = dist p.val x :=
    (congrArg (dist (e p).val) hxy.symm).trans (e.dist_eq p ⟨x, Metric.mem_ball_self hR⟩)
  let f (p : Metric.ball x s) : Metric.ball y s :=
    ⟨(e (incX p)).val, (radial (incX p)).trans_lt p.property⟩
  let g (q : Metric.ball y s) : Metric.ball x s :=
    ⟨(e.symm (incY q)).val, by
      change dist (e.symm (incY q)).val x < s
      rw [← radial, e.apply_symm_apply]
      exact q.property⟩
  have inv (q : Metric.ball y s) : f (g q) = q :=
    Subtype.ext (congrArg (fun z : Metric.ball y R ↦ z.val) (e.apply_symm_apply (incY q)))
  have iso : Isometry f := Isometry.of_dist_eq fun p q ↦ e.dist_eq (incX p) (incX q)
  exact ⟨IsometryEquiv.mk' f g inv iso, fun _ ↦ rfl, hxy⟩

/-- On the active 2r-ball the uncut graph potential supplies the Lipschitz bound
and the real endpoint inequality with semiconvexity constant zero used in the finite sum. -/
theorem GraphCone.FiniteMetricLink.pullbackChartPotential_remainder_inputs
    (G : GraphCone.FiniteMetricLink Γ) (hshort : ∀ i, (G.edge i).length < π)
    {o : X} {r R : ℝ} (hr : 0 < r) (hR : 4*r ≤ R)
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R) :
    let V := G.pullbackChartPotential e
    ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball o (2*r)) ∧
      ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) (Metric.ball o (2*r)) →
        ∀ t ∈ Icc (0:ℝ) 1, V (γ t) ≤ (1-t)*V (γ 0) + t*V (γ 1) := by
  obtain ⟨L,hL⟩ := G.pullbackChartPotential_lipschitz e hshort
  refine ⟨L,hL.mono (Metric.ball_subset_ball (by linarith)), ?_⟩
  intro γ hg hS t ht
  have hc := G.pullbackChartPotential_convex e hshort (s := 2*r) (by linarith)
    (show IsGeodesicBetween γ (γ 0) (γ 1) from ⟨hg,rfl,rfl⟩)
    (hS zero_mem_unit) (hS one_mem_unit)
  have he := hc.2 zero_mem_unit one_mem_unit (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using he

/-- The node chart can have any positive radius R. Its restriction to min(R,r)
lies in the active cover ball B(o,2r). Steps of length at most r from x stay there. -/
theorem conical_chart_remainder_in_cover (g : GeodesicSpace X) {o x a b : X} {R r : ℝ}
    (hR : 0 < R) (e : Metric.ball x R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hx₀ : (e ⟨x, Metric.mem_ball_self hR⟩).val = apex)
    (hr : 0 < r) (hx : x ∈ Metric.ball o r) {H : X → ℝ} {L : ℝ≥0} {K : ℝ}
    (hlip : LipschitzOnWith L H (Metric.ball o (2*r))) (hK : 0 ≤ K)
    (hsem : ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) (Metric.ball o (2*r)) →
      EndpointInequality (fun p ↦ (H p : EReal)) (-K) γ)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (ha : dist x a ≤ r) (hb : dist x b ≤ r) :
    -(L*sqrt (DeltaSq ξ ζ)) - K/2*(dist x a^2+dist x b^2) ≤ H a + H b - 2*H x := by
  have hs : 0 < min R r := lt_min hR hr
  obtain ⟨e',_,hcenter⟩ := restrict_centered_ball_isometry hR e hx₀ hs (min_le_left R r)
  have near {p : X} (hp : dist p x ≤ r) : p ∈ Metric.ball o (2*r) :=
    (dist_triangle p x o).trans_lt (by linarith only [hp, Metric.mem_ball.mp hx])
  have sub : Metric.ball x (min R r) ⊆ Metric.ball o (2*r) :=
    fun p hp ↦ near ((Metric.mem_ball.mp hp).le.trans (min_le_right R r))
  have arm {y : X} {γ : ℝ → X} (hg : IsGeodesicBetween γ x y) (hy : dist x y ≤ r) :
      MapsTo γ (Icc 0 1) (Metric.ball o (2*r)) := by
    intro t ht
    apply near
    rw [dist_comm, ← hg.2.1, hg.1.dist_zero_left ht, hg.2.1, hg.2.2]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hy
  exact conical_chart_remainder g hs e' hcenter sub hlip hK hsem hξ hζ (arm hξ ha) (arm hζ hb)

end CurvatureSign
