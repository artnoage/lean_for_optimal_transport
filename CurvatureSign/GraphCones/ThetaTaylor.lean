module

public import CurvatureSign.GraphCones.EquilateralRealization
public import CurvatureSign.GraphCones.Page
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The theta and tetrahedral metric links

The theta graph has two vertices and at least three parallel edges. The tetrahedral
graph has four vertices and one edge for each unordered pair. Both use the intrinsic
route metric. Taylor's edge angle is the arccosine of minus one third.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EquilateralGraph

def thetaGraph (m : ℕ) (hm : 3 ≤ m) (β : ℝ) (hβ : 0 < β) : EquilateralGraph where
  Vertex := Bool
  Edge := Fin m
  vertices_finite := inferInstance
  edges_finite := inferInstance
  length := β
  positive := hβ
  left _ := false
  right _ := true
  distinct _ := Bool.false_ne_true
  adjacent u v h := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    cases u <;> cases v <;> simp_all

noncomputable def thetaLink (m : ℕ) (hm : 3 ≤ m) (β : ℝ) (hβ : 0 < β) :
    FiniteMetricLink (thetaGraph m hm β hβ).Point := (thetaGraph m hm β hβ).finiteMetricLink

theorem thetaLink_short {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hβ : 0 < β) (hπ : β < π)
    (i : Fin m) : ((thetaLink m hm β hβ).edge i).length < π := hπ

namespace EquilateralGraph

variable (G : EquilateralGraph)

theorem dist_to_vertex (p : G.Point) (v : G.Vertex) : dist p (.vertex v) = G.toVertex v p := by
  change G.routeLength p (.vertex v) = _
  rw [routeLength]

theorem dist_vertices (u v : G.Vertex) (h : u ≠ v) :
    dist (.vertex u : G.Point) (.vertex v) = G.length := by
  rw [G.dist_to_vertex]
  change G.vertexCost v u = G.length
  simp [vertexCost, Ne.symm h]

theorem toVertex_site_left (i : G.Edge) {s : ℝ} (hs : s ∈ Icc 0 G.length) :
    G.toVertex (G.left i) (G.site i s) = s := by
  have h := G.dist_site i hs (show (0 : ℝ) ∈ Icc 0 G.length from ⟨le_rfl, G.positive.le⟩)
  simpa only [site_zero, G.dist_to_vertex, sub_zero, abs_of_nonneg hs.1] using h

theorem toVertex_site_right (i : G.Edge) {s : ℝ} (hs : s ∈ Icc 0 G.length) :
    G.toVertex (G.right i) (G.site i s) = G.length - s := by
  have h := G.dist_site i hs (show G.length ∈ Icc 0 G.length from ⟨G.positive.le, le_rfl⟩)
  simpa only [site_end, G.dist_to_vertex, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] using h

theorem toVertex_other_edge (u : G.Vertex) (i : G.Edge) (hl : u ≠ G.left i) (hr : u ≠ G.right i)
    {s : ℝ} (hs : s ∈ Icc 0 G.length) :
    G.toVertex u (G.site i s) = G.length + min s (G.length-s) := by
  rcases hs.1.eq_or_lt with he | h₀
  · subst s
    simp [site_zero, toVertex, vertexCost, hl, G.positive.le]
  rcases hs.2.eq_or_lt with he | h₁
  · subst s
    simp [site_end, toVertex, vertexCost, hr, G.positive.le]
  simp only [site, dite_eq_right h₀.not_ge, dite_eq_right h₁.not_ge, toVertex,
    viaEnds, vertexCost, ite_eq_right hl, ite_eq_right hr, add_min]
  rw [add_comm s G.length, add_comm (G.length-s) G.length]

theorem dist_different_edges {i j : G.Edge} (hij : j ≠ i) {s t : ℝ} (hs : s ∈ Icc 0 G.length)
    (ht : t ∈ Icc 0 G.length) : dist (G.site i s) (G.site j t) =
      G.viaEnds t (G.toVertex (G.left j) (G.site i s)) (G.toVertex (G.right j) (G.site i s)) := by
  change G.routeLength _ _ = _
  rw [G.routeLength_site _ _ ht]
  rcases hs.1.eq_or_lt with he | h₀
  · subst s
    rw [G.site_zero]
    rfl
  rcases hs.2.eq_or_lt with he | h₁
  · subst s
    rw [G.site_end]
    rfl
  simp only [site, dite_eq_right h₀.not_ge, dite_eq_right h₁.not_ge, pageCost, ite_eq_right hij]

end EquilateralGraph

/-- The two endpoint routes give the distance between closed theta pages, also
when the routes tie or one point lies at either vertex. -/
theorem theta_dist {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hβ : 0 < β) (i j : Fin m)
    {s t : ℝ} (hs : s ∈ Icc 0 β) (ht : t ∈ Icc 0 β) :
    dist ((thetaGraph m hm β hβ).site i s) ((thetaGraph m hm β hβ).site j t) =
      if i = j then |s-t| else min (s+t) (2*β-s-t) := by
  let G := thetaGraph m hm β hβ
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact G.dist_site i hs ht
  rw [ite_eq_right hij, G.dist_different_edges (Ne.symm hij) hs ht]
  change G.viaEnds t (G.toVertex (G.left i) (G.site i s)) (G.toVertex (G.right i) (G.site i s)) = _
  rw [G.toVertex_site_left i hs, G.toVertex_site_right i hs]
  unfold viaEnds
  change min (t+s) (β-t+(β-s)) = _
  congr 1 <;> ring

theorem theta_dist_le {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hβ : 0 < β) (i j : Fin m)
    {s t : ℝ} (hs : s ∈ Icc 0 β) (ht : t ∈ Icc 0 β) :
    dist ((thetaGraph m hm β hβ).site i s) ((thetaGraph m hm β hβ).site j t) ≤ β := by
  rw [theta_dist hm hβ i j hs ht]
  split
  · rw [abs_le]
    constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2]
  · rcases le_total (s+t) β with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith only [h])

theorem theta_cone_dist_sq {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hβ : 0 < β) (hπ : β < π)
    (i j : Fin m) {s t r v : ℝ} (hs : s ∈ Icc 0 β) (ht : t ∈ Icc 0 β) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    dist (rayPoint ((thetaGraph m hm β hβ).site i s) r) (rayPoint ((thetaGraph m hm β hβ).site j t) v) ^ 2 =
      r^2 + v^2 - 2*r*v*cos (if i = j then |s-t| else min (s+t) (2*β-s-t)) := by
  rw [dist_sq_rayPoint _ _ hr hv, min_eq_right ((theta_dist_le hm hβ i j hs ht).trans hπ.le), theta_dist hm hβ i j hs ht]

abbrev TetrahedralEdge := {p : Fin 4 × Fin 4 // p.1 < p.2}

theorem tetrahedral_edge_count : Fintype.card TetrahedralEdge = 6 := by decide

def tetrahedralGraph (l : ℝ) (hl : 0 < l) : EquilateralGraph where
  Vertex := Fin 4
  Edge := TetrahedralEdge
  vertices_finite := inferInstance
  edges_finite := inferInstance
  length := l
  positive := hl
  left i := i.val.1
  right i := i.val.2
  distinct i := i.property.ne
  adjacent u v h := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨⟨(u,v), h⟩, Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨(v,u), h⟩, Or.inr ⟨rfl,rfl⟩⟩

noncomputable def taylorAngle : ℝ := arccos (-(1:ℝ)/3)

theorem taylorAngle_bounds : π / 2 < taylorAngle ∧ taylorAngle < 2 * π / 3 := by
  have hcos : cos (2 * π / 3) = -(1:ℝ)/2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    ring
  have h₀ : 0 ≤ 2 * π / 3 := by positivity
  have hπ : 2 * π / 3 ≤ π := by linarith only [pi_pos]
  constructor
  · rw [← arccos_zero]
    exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  · unfold taylorAngle
    rw [← arccos_cos h₀ hπ, hcos]
    exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

noncomputable def taylorGraph : EquilateralGraph :=
  tetrahedralGraph taylorAngle ((half_pos pi_pos).trans taylorAngle_bounds.1)

noncomputable def taylorLink : FiniteMetricLink taylorGraph.Point := taylorGraph.finiteMetricLink

theorem taylorLink_short (i : TetrahedralEdge) : (taylorLink.edge i).length < π := by
  change taylorAngle < π
  linarith only [taylorAngle_bounds.2, pi_pos]

theorem tetrahedral_vertex_dist {l : ℝ} (hl : 0 < l) {u v : Fin 4} (h : u ≠ v) :
    dist (Point.vertex u : (tetrahedralGraph l hl).Point) (.vertex v) = l :=
  (tetrahedralGraph l hl).dist_vertices u v h

/-- Between two opposite tetrahedral edges a shortest route goes to the nearer
endpoint of each and traverses the edge connecting those endpoints. -/
theorem tetrahedral_opposite_dist {l : ℝ} (hl : 0 < l) (i j : TetrahedralEdge)
    (h₀₀ : j.val.1 ≠ i.val.1) (h₀₁ : j.val.1 ≠ i.val.2)
    (h₁₀ : j.val.2 ≠ i.val.1) (h₁₁ : j.val.2 ≠ i.val.2)
    {s t : ℝ} (hs : s ∈ Icc 0 l) (ht : t ∈ Icc 0 l) :
    dist ((tetrahedralGraph l hl).site i s) ((tetrahedralGraph l hl).site j t) =
      l + min s (l-s) + min t (l-t) := by
  let G := tetrahedralGraph l hl
  have hji : j ≠ i := fun h ↦ h₀₀ (h ▸ rfl)
  rw [G.dist_different_edges hji hs ht, G.toVertex_other_edge (G.left j) i h₀₀ h₀₁ hs,
    G.toVertex_other_edge (G.right j) i h₁₀ h₁₁ hs]
  change min (t + (l + min s (l-s))) (l-t + (l + min s (l-s))) = _
  rw [add_min (l + min s (l-s)) t (l-t), add_comm t (l + min s (l-s)),
    add_comm (l-t) (l + min s (l-s))]

theorem taylor_opposite_midpoint_dist :
    dist (taylorGraph.site ⟨(0,1), by decide⟩ (taylorAngle/2))
      (taylorGraph.site ⟨(2,3), by decide⟩ (taylorAngle/2)) = 2*taylorAngle := by
  have hl := (half_pos pi_pos).trans taylorAngle_bounds.1
  have hm : taylorAngle/2 ∈ Icc 0 taylorAngle := ⟨(half_pos hl).le, (half_lt_self hl).le⟩
  have h := tetrahedral_opposite_dist hl ⟨(0,1), by decide⟩ ⟨(2,3), by decide⟩
    (by decide) (by decide) (by decide) (by decide) hm hm
  rw [show taylorAngle - taylorAngle/2 = taylorAngle/2 by ring, min_self] at h
  exact h.trans (by ring)

theorem taylor_opposite_rays_dist {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    dist (rayPoint (taylorGraph.site ⟨(0,1), by decide⟩ (taylorAngle/2)) r)
      (rayPoint (taylorGraph.site ⟨(2,3), by decide⟩ (taylorAngle/2)) v) = r+v := by
  apply (sq_eq_sq₀ dist_nonneg (add_nonneg hr hv)).mp
  rw [dist_sq_rayPoint _ _ hr hv, taylor_opposite_midpoint_dist,
    min_eq_left (show π ≤ 2*taylorAngle by linarith only [taylorAngle_bounds.1]), cos_pi]
  ring

end CurvatureSign.GraphCone
