module

public import EVIPaper.Found.G.Geodesic
public import Mathlib.Topology.Connected.Basic

/-!
# A finite metric graph and the possible routes from one edge

Use an arclength presentation with isometric closed edges. Vertices of degree two may
be inserted, and several distinct edges may have the same endpoints. The graph distance
is the intrinsic metric, expressed by the assumption that it is geodesic.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set EVIPaper.Sec2

variable {Γ : Type*} [MetricSpace Γ]

/-- A closed interval in the link with its arclength parameter. -/
structure LinkEdge (Γ : Type*) [MetricSpace Γ] where
  length : ℝ
  positive : 0 < length
  arc : ℝ → Γ
  arclength : ∀ s ∈ Icc 0 length, ∀ t ∈ Icc 0 length, dist (arc s) (arc t) = |s - t|

namespace LinkEdge

def points (E : LinkEdge Γ) := E.arc '' Icc 0 E.length

def interiorPoints (E : LinkEdge Γ) := E.arc '' Ioo 0 E.length

theorem compact (E : LinkEdge Γ) : IsCompact E.points := by
  apply isCompact_Icc.image_of_continuousOn
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [E.arclength s hs t ht, Real.dist_eq, NNReal.coe_one, one_mul, le_refl]

theorem cases_mem (E : LinkEdge Γ) {z : Γ} (hz : z ∈ E.points) :
    z = E.arc 0 ∨ z = E.arc E.length ∨ z ∈ E.interiorPoints := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with h | hp
  · exact Or.inl (congrArg E.arc h.symm)
  rcases ht.2.eq_or_lt with h | hq
  · exact Or.inr (Or.inl (congrArg E.arc h))
  exact Or.inr (Or.inr ⟨t, ⟨hp, hq⟩, rfl⟩)

theorem interior_subset (E : LinkEdge Γ) : E.interiorPoints ⊆ E.points :=
  image_mono Ioo_subset_Icc_self

end LinkEdge

/-- Intrinsic presentation of a finite metric graph by closed isometric intervals and their
vertices. Endpoint identifications are unrestricted. A one-vertex graph can have no edges. -/
structure FiniteMetricLink (Γ : Type*) [MetricSpace Γ] where
  Edge : Type
  finite : Finite Edge
  edge : Edge → LinkEdge Γ
  vertices : Set Γ
  vertices_finite : vertices.Finite
  ends : ∀ i, (edge i).arc 0 ∈ vertices ∧ (edge i).arc (edge i).length ∈ vertices
  cover : ∀ z, z ∈ vertices ∨ ∃ i, z ∈ (edge i).interiorPoints
  no_vertex : ∀ i, Disjoint vertices (edge i).interiorPoints
  disjoint : ∀ i j, i ≠ j → Disjoint (edge i).interiorPoints (edge j).interiorPoints
  geodesic : GeodesicSpace Γ

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

include G in
theorem isCompact_univ : IsCompact (univ : Set Γ) := by
  let : Finite G.Edge := G.finite
  have cov : (univ : Set Γ) = G.vertices ∪ ⋃ i, (G.edge i).points := by
    symm
    apply univ_subset_iff.mp
    intro z _
    rcases G.cover z with hz | ⟨i, hi⟩
    · exact Or.inl hz
    · exact Or.inr (mem_iUnion.mpr ⟨i, (G.edge i).interior_subset hi⟩)
  rw [cov]
  exact G.vertices_finite.isCompact.union (isCompact_iUnion fun i ↦ (G.edge i).compact)

/-- The interior of an edge is open in the entire graph, even at a cut point of the graph. -/
theorem edge_open (i : G.Edge) : IsOpen (G.edge i).interiorPoints := by
  let : Finite G.Edge := G.finite
  let C := G.vertices ∪ ⋃ j : {j // j ≠ i}, (G.edge j.1).points
  have hc : IsClosed C :=
    G.vertices_finite.isClosed.union (isClosed_iUnion_of_finite fun j ↦ (G.edge j.1).compact.isClosed)
  have h : (G.edge i).interiorPoints = Cᶜ := by
    ext z
    constructor
    · intro hi hz
      rcases hz with hv | ho
      · exact Set.disjoint_left.mp (G.no_vertex i) hv hi
      · obtain ⟨j, hj⟩ := mem_iUnion.mp ho
        rcases (G.edge j.1).cases_mem hj with rfl | rfl | hv
        · exact Set.disjoint_left.mp (G.no_vertex i) (G.ends j.1).1 hi
        · exact Set.disjoint_left.mp (G.no_vertex i) (G.ends j.1).2 hi
        · exact Set.disjoint_left.mp (G.disjoint _ _ j.2) hv hi
    · intro hz
      rcases G.cover z with hv | ⟨j, hj⟩
      · exact (hz (Or.inl hv)).elim
      · by_cases he : j = i
        · exact he ▸ hj
        · exact (hz (Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, (G.edge j).interior_subset hj⟩))).elim
  rw [h]
  exact hc.isOpen_compl

/-- A continuous chord leaving an open edge must visit one of its endpoints. -/
theorem edge_exit (i : G.Edge) {γ : ℝ → Γ} (hc : ContinuousOn γ (Icc 0 1))
    (hstart : γ 0 ∈ (G.edge i).interiorPoints) (hend : γ 1 ∉ (G.edge i).points) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t = (G.edge i).arc 0 ∨ γ t = (G.edge i).arc (G.edge i).length := by
  by_contra! havoid
  let E := G.edge i
  let Y := γ '' Icc (0 : ℝ) 1
  have hY : IsPreconnected Y := isPreconnected_Icc.image γ hc
  have hcov : Y ⊆ E.interiorPoints ∪ E.pointsᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hm : γ t ∈ E.points
    · rcases E.cases_mem hm with h | h | h
      · exact ((havoid t ht).1 h).elim
      · exact ((havoid t ht).2 h).elim
      · exact Or.inl h
    · exact Or.inr hm
  have dis : Disjoint E.interiorPoints E.pointsᶜ := Set.disjoint_left.mpr
    fun _ hi ho ↦ ho (E.interior_subset hi)
  have hsub := IsPreconnected.subset_left_of_subset_union (G.edge_open i) E.compact.isClosed.isOpen_compl
    dis hcov (show (Y ∩ E.interiorPoints).Nonempty from ⟨γ 0, ⟨0, by norm_num, rfl⟩, hstart⟩) hY
  exact hend (E.interior_subset (hsub (show γ 1 ∈ Y from ⟨1, by norm_num, rfl⟩)))

/-- For an observer outside the edge the shorter of the routes through the two endpoints
is exact. Each endpoint distance uses the full graph and can account for parallel routes. -/
theorem dist_edge_outside (i : G.Edge) {θ : ℝ} (hθ : θ ∈ Icc 0 (G.edge i).length)
    {w : Γ} (hw : w ∉ (G.edge i).points) :
    dist ((G.edge i).arc θ) w =
      min (θ + dist ((G.edge i).arc 0) w)
        ((G.edge i).length - θ + dist ((G.edge i).arc (G.edge i).length) w) := by
  let E := G.edge i
  have dlo : dist (E.arc θ) (E.arc 0) = θ := by
    rw [E.arclength _ hθ _ ⟨le_rfl, E.positive.le⟩, sub_zero, abs_of_nonneg hθ.1]
  have dhi : dist (E.arc θ) (E.arc E.length) = E.length - θ := by
    rw [E.arclength _ hθ _ ⟨E.positive.le, le_rfl⟩, abs_of_nonpos (sub_nonpos.2 hθ.2), neg_sub]
  have upper := le_min (dist_triangle (E.arc θ) (E.arc 0) w) (dist_triangle (E.arc θ) (E.arc E.length) w)
  rw [dlo, dhi] at upper
  refine le_antisymm upper ?_
  rcases hθ.1.eq_or_lt with h | hpos
  · subst θ
    simp
  rcases hθ.2.eq_or_lt with h | hinter
  · rw [h]
    simp
  obtain ⟨γ, hg⟩ := G.geodesic.exists_geodesic (E.arc θ) w
  obtain ⟨t, ht, he⟩ := G.edge_exit i hg.1.continuousOn
    (hg.2.1 ▸ (show E.arc θ ∈ E.interiorPoints from ⟨θ, ⟨hpos, hinter⟩, rfl⟩)) (hg.2.2 ▸ hw)
  have hd : dist (γ 0) (γ t) + dist (γ t) (γ 1) = dist (γ 0) (γ 1) := by
    rw [hg.1.dist_zero_left ht, hg.1.dist_one_right ht]
    ring
  rw [hg.2.1, hg.2.2] at hd
  rcases he with he | he
  · rw [he, dlo] at hd
    exact (min_le_left _ _).trans_eq hd
  · rw [he, dhi] at hd
    exact (min_le_right _ _).trans_eq hd

end FiniteMetricLink

end CurvatureSign.GraphCone
