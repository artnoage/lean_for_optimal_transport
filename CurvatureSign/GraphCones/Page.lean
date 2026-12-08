module

public import CurvatureSign.GraphCones.FiniteLink
public import CurvatureSign.GraphCones.Sector
public import EVIPaper.Found.G.PhysicalConeInterpolation

/-!
# Squared distance on one graph-cone page

The chart uses the actual metric cone over the link. The cosine cutoff, shortest-route
switches, an observer in the same page, and the cone apex are included.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*}

/-- The point with given nonnegative radius along a direction of the link. -/
noncomputable def rayPoint (u : Γ) (r : ℝ) : PhysicalCone Γ := scale r (unitLift u)

theorem rayPoint_coords (o : Γ) (p : PhysicalCone Γ) :
    rayPoint (baseWithDefault o p) (radius p) = p := by
  rcases p with ⟨u | q⟩
  · cases u
    exact scale_zero _
  · change scale (q.2 : ℝ) (unitLift q.1) = positive q
    rw [unitLift, scale_positive q.2.2]
    exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

variable [MetricSpace Γ]

theorem dist_sq_rayPoint (u v : Γ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (rayPoint u r) (rayPoint v s) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * cos (min π (dist u v)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint, radius_scale hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [rayPoint, radius_scale hr.le]
  rw [min_comm]
  simp only [dist_sq, rayPoint, unitLift, scale_positive hr, scale_positive hs]
  change (r * 1) ^ 2 + (s * 1) ^ 2 - 2 * (r * 1) * (s * 1) * cos (min (dist u v) π) = _
  simp

namespace LinkEdge

noncomputable def chart (E : LinkEdge Γ) (z : ℂ) : PhysicalCone Γ :=
  rayPoint (E.arc z.arg) ‖z‖

theorem chart_polar (E : LinkEdge Γ) {θ r : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    E.chart (polar θ r) = rayPoint (E.arc θ) r := by
  rw [chart, norm_polar _ hr]
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint]
  · rw [arg_polar hr hθ.1 hθ.2]

theorem dist_chart (E : LinkEdge Γ) (hπ : E.length ≤ π) {z v : ℂ}
    (hz : z ∈ closedSector E.length) (hv : v ∈ closedSector E.length) :
    dist (E.chart z) (E.chart v) = dist z v := by
  have hz' := arg_mem_of_mem_closedSector E.positive hz
  have hv' := arg_mem_of_mem_closedSector E.positive hv
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [chart, chart, dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _),
    E.arclength z.arg hz' v.arg hv', min_eq_right (abs_le.mpr
      ⟨by linarith only [hz'.1, hv'.2, hπ], by linarith only [hz'.2, hv'.1, hπ]⟩), cos_abs]
  exact (dist_polar_sq z.arg v.arg ‖z‖ ‖v‖).symm.trans
    (congrArg₂ (fun x y : ℂ ↦ dist x y ^ 2) (eq_polar_arg_norm z).symm (eq_polar_arg_norm v).symm)

end LinkEdge

private theorem clippedCost_monotone {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    -s * r * (1 + cos (min π u)) ≤ -s * r * (1 + cos (min π v)) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (le_min pi_pos.le hu) (min_le_left π v)
      (min_le_min_left π huv)
  exact mul_le_mul_of_nonpos_left (add_le_add_right hc 1) (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hs) hr)

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

/-- This is the angular part left after subtracting the radial correction and the
two half squared radii from the squared-distance potential. -/
noncomputable def angularCost (i : G.Edge) (w : Γ) (s : ℝ) (z : ℂ) : ℝ :=
  -s * ‖z‖ * (1 + cos (min π (dist ((G.edge i).arc z.arg) w)))

theorem concaveOn_angularCost (i : G.Edge) (hπ : (G.edge i).length ≤ π) (w : Γ)
    {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ (closedSector (G.edge i).length) (G.angularCost i w s) := by
  let E := G.edge i
  by_cases hw : w ∈ E.points
  · obtain ⟨α, hα, rfl⟩ := hw
    apply ((concaveOn_directRoute α hs).subset (subset_univ _) (convex_closedSector E.length)).congr
    intro z hz
    have hθ := arg_mem_of_mem_closedSector E.positive hz
    have hv : |z.arg - α| ≤ π := abs_le.mpr
      ⟨by linarith only [hθ.1, hα.2, hπ], by linarith only [hθ.2, hα.1, hπ]⟩
    calc directRoute α s z = directRoute α s (polar z.arg ‖z‖) :=
          congrArg (directRoute α s) (eq_polar_arg_norm z)
      _ = _ := by
        rw [directRoute_polar _ _ _ (norm_nonneg _)]
        change _ = -s * ‖z‖ * (1 + cos (min π (dist (E.arc z.arg) (E.arc α))))
        rw [E.arclength _ hθ _ hα, min_eq_right hv, cos_abs]
  · let d₀ := dist (E.arc 0) w
    let d₁ := dist (E.arc E.length) w
    apply (((concaveOn_endpointRoute d₀ hs).inf (concaveOn_reflectedRoute E.length d₁ hs)).subset
      (subset_univ _) (convex_closedSector E.length)).congr
    intro z hz
    have hθ := arg_mem_of_mem_closedSector E.positive hz
    have h₀ : z.arg ∈ Icc 0 π := ⟨hθ.1, hθ.2.trans hπ⟩
    have h₁ : E.length - z.arg ∈ Icc 0 π :=
      ⟨sub_nonneg.mpr hθ.2, by linarith only [hθ.1, hπ]⟩
    have hleft := endpointRoute_polar (d := d₀) s h₀ (norm_nonneg z)
    rw [← eq_polar_arg_norm z] at hleft
    have href := congrArg (reflectSector E.length) (eq_polar_arg_norm z)
    rw [reflectSector_polar] at href
    change min (endpointRoute d₀ s z) (endpointRoute d₁ s (reflectSector E.length z)) =
      -s * ‖z‖ * (1 + cos (min π (dist (E.arc z.arg) w)))
    rw [hleft, href, endpointRoute_polar s h₁ (norm_nonneg z), G.dist_edge_outside i hθ hw]
    change _ = -s * ‖z‖ * (1 + cos (min π (min (z.arg + d₀) (E.length - z.arg + d₁))))
    rw [add_comm z.arg d₀, add_comm (E.length - z.arg) d₁]
    rcases le_total (d₀ + z.arg) (d₁ + (E.length - z.arg)) with h | h
    · rw [min_eq_left h, min_eq_left (clippedCost_monotone hs (norm_nonneg _)
        (add_nonneg dist_nonneg h₀.1) h)]
    · rw [min_eq_right h, min_eq_right (clippedCost_monotone hs (norm_nonneg _)
        (add_nonneg dist_nonneg h₁.1) h)]

/-- The incoming function on a single page, with the common coefficient of the graph. -/
noncomputable def pageIncoming (l M s : ℝ) (z : ℂ) : ℝ :=
  s * (‖z‖ + M * edgeCorrection l z)

theorem convexOn_pageIncoming (l M : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ConvexOn ℝ univ (pageIncoming l M s) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ v _ a b ha hb hab
  have hn := (convexOn_univ_norm (E := ℂ)).2 (mem_univ z) (mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hn
  simp only [pageIncoming, edgeCorrection_comb, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hn hs]

/-- The outgoing potential on this whole closed page is 1-semiconcave in its isometric
Euclidean coordinates. The observer may lie anywhere in the metric cone. -/
theorem concaveOn_pageOutgoing (i : G.Edge) (hπ : (G.edge i).length ≤ π)
    (M : ℝ) (w : PhysicalCone Γ) :
    ConcaveOn ℝ (closedSector (G.edge i).length) (fun z ↦
      dist ((G.edge i).chart z) w ^ 2 / 2 -
        pageIncoming (G.edge i).length M (radius w) z - ‖z‖ ^ 2 / 2) := by
  let E := G.edge i
  let u := baseWithDefault (E.arc 0) w
  let s := radius w
  have hs : 0 ≤ s := radius_nonneg w
  have hlin : ConvexOn ℝ (closedSector E.length) (fun z ↦ s * M * edgeCorrection E.length z) := by
    refine ⟨convex_closedSector _, ?_⟩
    intro z _ v _ a b _ _ _
    simp only [edgeCorrection_comb, smul_eq_mul]
    exact le_of_eq (by ring)
  apply (((G.concaveOn_angularCost i hπ u hs).sub hlin).add_const (s ^ 2 / 2)).congr
  intro z _
  have hd := dist_sq_rayPoint (E.arc z.arg) u (norm_nonneg z) hs
  rw [show rayPoint u s = w from rayPoint_coords _ _] at hd
  change -s * ‖z‖ * (1 + cos (min π (dist (E.arc z.arg) u))) -
      s * M * edgeCorrection E.length z + s ^ 2 / 2 =
    dist (rayPoint (E.arc z.arg) ‖z‖) w ^ 2 / 2 - s * (‖z‖ + M * edgeCorrection E.length z) -
      ‖z‖ ^ 2 / 2
  rw [hd]
  ring

end FiniteMetricLink

end CurvatureSign.GraphCone
