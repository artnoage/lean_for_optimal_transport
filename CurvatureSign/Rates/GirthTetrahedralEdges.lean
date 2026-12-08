module

public import CurvatureSign.Rates.GirthLoopEdges
public import CurvatureSign.GraphCones.TaylorCycle

/-!
# Simple loops in the equilateral tetrahedral link

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EquilateralGraph

namespace EquilateralGraph

variable (G : EquilateralGraph)

/-- The endpoints of every visited open edge belong to the simple loop. -/
private theorem ends_of_visit {p : ℝ → G.Point} (hp : ContinuousOn p (Icc 0 2))
    (hends : p 0 = p 2) (hinj : InjOn p (Ico 0 2)) {i : G.Edge}
    {s : Ioo (0 : ℝ) G.length} (hs : Point.inside i s ∈ p '' Icc 0 2) :
    Point.vertex (G.left i) ∈ p '' Icc 0 2 ∧ Point.vertex (G.right i) ∈ p '' Icc 0 2 := by
  have H := G.finiteMetricLink.loop_edge_endpoints i hp hends hinj (b := s.val) s.property
    (by simpa only [show (G.finiteMetricLink.edge i).arc s.val = _ from G.site_inside i s] using hs)
  change G.site i 0 ∈ _ ∧ G.site i G.length ∈ _ at H
  simpa only [site_zero,site_end] using H

private theorem eq_on_near_edge (v : G.Vertex) (i : G.Edge) (s t : Ioo (0:ℝ) G.length)
    (hnear : dist (Point.inside i s) (Point.vertex v : G.Point) < G.length)
    (heq : dist (Point.inside i s) (Point.vertex v : G.Point) =
      dist (Point.inside i t) (Point.vertex v)) : s = t := by
  rw [← G.site_inside i s, G.dist_to_vertex] at hnear
  rw [← G.site_inside i s, ← G.site_inside i t, G.dist_to_vertex, G.dist_to_vertex] at heq
  have hs := Ioo_subset_Icc_self s.property
  have ht := Ioo_subset_Icc_self t.property
  apply Subtype.ext
  by_cases hl : v = G.left i
  · simpa only [hl,G.toVertex_site_left i hs,G.toVertex_site_left i ht] using heq
  by_cases hr : v = G.right i
  · rw [hr,G.toVertex_site_right i hs,G.toVertex_site_right i ht] at heq
    linarith
  rw [G.toVertex_other_edge v i hl hr hs] at hnear
  have hmin := le_min hs.1 (sub_nonneg.mpr hs.2)
  linarith

/-- At least two distinct edges of the graph have both endpoints in the
image of any continuous simple closed curve. Multiple edges are permitted. -/
theorem simple_loop_two_edges {p : ℝ → G.Point} (hp : ContinuousOn p (Icc 0 2))
    (hends : p 0 = p 2) (hinj : InjOn p (Ico 0 2)) :
    ∃ i j : G.Edge, i ≠ j ∧
      (Point.vertex (G.left i) ∈ p '' Icc 0 2 ∧ Point.vertex (G.right i) ∈ p '' Icc 0 2) ∧
      (Point.vertex (G.left j) ∈ p '' Icc 0 2 ∧ Point.vertex (G.right j) ∈ p '' Icc 0 2) := by
  let K := p '' Icc (0:ℝ) 2
  have hp0 : p 0 ∈ K := ⟨0,by norm_num,rfl⟩
  have hv : ∃ v : G.Vertex, Point.vertex v ∈ K := by
    cases he : p 0 with
    | vertex v => exact ⟨v,he ▸ hp0⟩
    | inside i s =>
      exact ⟨_,(G.ends_of_visit hp hends hinj (he ▸ hp0)).1⟩
  obtain ⟨v,hv⟩ := hv
  obtain ⟨a,ha,b,hb,hab,heq,hnear⟩ := simple_loop_two_near_points hp hends hinj hv G.positive
  have hpos : 0 < dist a (Point.vertex v) := by
    by_contra! hz
    have hz' := le_antisymm hz dist_nonneg
    exact hab ((dist_eq_zero.mp hz').trans (dist_eq_zero.mp (heq.symm.trans hz')).symm)
  have notVertex {z : G.Point} (h₁ : 0 < dist z (Point.vertex v)) (h₂ : dist z (Point.vertex v) < G.length) :
      ∃ i s, z = Point.inside i s := by
    cases z with
    | vertex w =>
      by_cases hw : w = v
      · simp [hw] at h₁
      · rw [G.dist_vertices w v hw] at h₂
        exact h₂.false.elim
    | inside i s => exact ⟨i,s,rfl⟩
  obtain ⟨i,s,rfl⟩ := notVertex hpos hnear
  obtain ⟨j,t,rfl⟩ := notVertex (heq ▸ hpos) (heq ▸ hnear)
  have hij : i ≠ j := by
    rintro rfl
    exact hab (congrArg (Point.inside i) (G.eq_on_near_edge v i s t hnear heq))
  exact ⟨i,j,hij,G.ends_of_visit hp hends hinj ha,G.ends_of_visit hp hends hinj hb⟩

end EquilateralGraph

/-- Distinct edges of the tetrahedron have at least three distinct endpoints. -/
private theorem tetrahedral_third_endpoint {i j : TetrahedralEdge} (hne : i ≠ j) :
    (j.val.1 ≠ i.val.1 ∧ j.val.1 ≠ i.val.2) ∨ (j.val.2 ≠ i.val.1 ∧ j.val.2 ≠ i.val.2) := by
  by_contra! h
  have h₁ := i.property
  have h₂ := j.property
  apply hne
  apply Subtype.ext
  apply Prod.ext <;> omega

/-- A simple loop in the equilateral tetrahedral graph visits three distinct vertices. -/
theorem tetrahedral_loop_three_vertices {l : ℝ} (hl : 0 < l)
    {p : ℝ → (tetrahedralGraph l hl).Point} (hp : ContinuousOn p (Icc 0 2))
    (hends : p 0 = p 2) (hinj : InjOn p (Ico 0 2)) :
    ∃ u v w : Fin 4, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ Point.vertex u ∈ p '' Icc 0 2 ∧
      Point.vertex v ∈ p '' Icc 0 2 ∧ Point.vertex w ∈ p '' Icc 0 2 := by
  obtain ⟨i,j,hd,hi,hj⟩ := (tetrahedralGraph l hl).simple_loop_two_edges hp hends hinj
  rcases tetrahedral_third_endpoint hd with H | H
  · exact ⟨_,_,_,i.property.ne,H.2.symm,H.1,hi.1,hi.2,hj.1⟩
  · exact ⟨_,_,_,i.property.ne,H.2.symm,H.1,hi.1,hi.2,hj.2⟩

end CurvatureSign.GraphCone
