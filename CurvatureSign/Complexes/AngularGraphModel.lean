module

public import CurvatureSign.Complexes.LinkStem
public import CurvatureSign.Complexes.SimplicialComponentGraph
public import CurvatureSign.Rates.GirthLoopEdges

/-!
# A connected finite graph preserving the truncated angular metric

A stem of length π separates each original component from a new common vertex.
This preserves all cone angles, including those between different components.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, MetricSpace (Y i)]

/-- Join the free ends of the stems attached to a family of pointed graphs. -/
abbrev JoinedLinks (a : ∀ i, Y i) := GraphBouquet (fun i ↦ GraphWithStem.endPoint (a i))

namespace JoinedLinks

variable (a : ∀ i, Y i)

noncomputable def embed (i : ι) (x : Y i) : JoinedLinks a :=
  GraphBouquet.branch _ i (GraphWithStem.embed (a i) x)

theorem isometry_embed (i : ι) : Isometry (embed a i) :=
  (GraphBouquet.isometry_branch _ i).comp (GraphWithStem.isometry_embed (a i))

/-- Different original components have angular separation of at least π. -/
theorem pi_le_dist_embed {i j : ι} (h : i ≠ j) (x : Y i) (y : Y j) :
    π ≤ dist (embed a i x) (embed a j y) := by
  rw [embed,embed,GraphBouquet.dist_branch_other _ h,GraphWithStem.dist_endPoint,
    dist_comm (GraphWithStem.endPoint (a j)),GraphWithStem.dist_endPoint]
  linarith only [pi_pos,dist_nonneg (x := x) (y := a i),dist_nonneg (x := y) (y := a j)]

noncomputable def finiteMetricLink [Nonempty ι] (G : ∀ i, FiniteMetricLink (Y i))
    (ha : ∀ i, a i ∈ (G i).vertices) : FiniteMetricLink (JoinedLinks a) :=
  GraphBouquet.finiteMetricLink _
    (fun i ↦ GraphWithStem.finiteMetricLink (a i) (G i) (ha i))
    (fun i ↦ GraphWithStem.endPoint_vertex (a i) (G i) (ha i))

end JoinedLinks

/-- A nonempty finite metric graph contains a vertex, including the case of an isolated point. -/
theorem FiniteMetricLink.exists_vertex {A : Type*} [MetricSpace A] (G : FiniteMetricLink A) (a : A) :
    ∃ v, v ∈ G.vertices := by
  rcases G.cover a with h | ⟨i,_⟩
  · exact ⟨a,h⟩
  · exact ⟨_,((G.ends i).1)⟩

end CurvatureSign.GraphCone

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real GraphCone

universe u

variable {V : Type u} [Fintype V] (K : FiniteEuclideanComplex V)

/-- A finite short-edge graph containing all original directions with their
angular distances preserved after truncation at π. -/
structure AngularGraphModel (o : K.Point) where
  Link : Type u
  [metric : MetricSpace Link]
  graph : FiniteMetricLink Link
  short : ∀ i, (graph.edge i).length < π
  includeDirection : K.AngularLink o → Link
  angle : ∀ v w, min (dist (includeDirection v) (includeDirection w)) π = dist v w

attribute [instance] AngularGraphModel.metric

/-- Every angular link of the realized complex has a connected graph model
that preserves all cone angles, including empty and disconnected links. -/
theorem exists_angularGraphModel (o : K.Point) : Nonempty (K.AngularGraphModel o) := by
  classical
  by_cases ne : Nonempty (K.UnitDirection o)
  · let cls := K.AngularClass o
    let : Fintype cls := Fintype.ofFinite _
    let I := Fin (Fintype.card cls)
    let e : I ≃ cls := (Fintype.equivFin cls).symm
    let : Nonempty I := ⟨e.symm (K.directionClass ne.some)⟩
    let Y (i : I) := K.AngularComponent (e i).out
    choose G _hv _short using (fun i : I ↦ K.exists_short_component_link (e i).out pi_pos)
    have vertex (i : I) := (G i).exists_vertex ⟨(e i).out,.refl _⟩
    choose a ha using vertex
    let J := JoinedLinks a
    let F (z : Σ i, Y i) : K.AngularLink o := ⟨z.2.direction⟩
    let inc (z : Σ i, Y i) := JoinedLinks.embed a z.1 z.2
    have onto : Function.Surjective F := by
      intro v
      let i := e.symm (K.directionClass v.direction)
      have hi : e i = K.directionClass v.direction := e.apply_symm_apply _
      exact ⟨⟨i,⟨v.direction,Quotient.eq_mk_iff_out.mp hi⟩⟩,rfl⟩
    have preserves (z w : Σ i, Y i) : min (dist (inc z) (inc w)) π = dist (F z) (F w) := by
      rcases z with ⟨i,x⟩
      rcases w with ⟨j,y⟩
      rcases eq_or_ne i j with rfl | hij
      · change min (dist (JoinedLinks.embed a i x) (JoinedLinks.embed a i y)) π = _
        rw [(JoinedLinks.isometry_embed a i).dist_eq]
        exact K.min_componentDist_pi x y
      · rw [min_eq_right (JoinedLinks.pi_le_dist_embed a hij x y)]
        apply Eq.symm
        apply le_antisymm (K.linkAngle_mem x.direction y.direction).2
        by_contra! h
        have hc := K.inSameAngularComponent_of_linkAngle_lt_pi h
        apply hij
        apply e.injective
        exact (Quotient.eq_mk_iff_out.mpr x.connected).trans
          (((K.directionClass_eq_iff _ _).2 hc).trans (Quotient.eq_mk_iff_out.mpr y.connected).symm)
    choose repr hrepr using onto
    obtain ⟨H,_,short⟩ := (JoinedLinks.finiteMetricLink a G ha).toArclengthGraph.exists_short_presentation pi_pos
    refine ⟨⟨J,H,short,fun v ↦ inc (repr v),fun v w ↦ ?_⟩⟩
    simpa only [hrepr] using preserves (repr v) (repr w)
  · obtain ⟨H,_,short⟩ := LinkInterval.finiteMetricLink.{u}.toArclengthGraph.exists_short_presentation pi_pos
    exact ⟨⟨LinkInterval.{u},H,short,fun v ↦ (ne ⟨v.direction⟩).elim,fun v _ ↦ (ne ⟨v.direction⟩).elim⟩⟩

namespace AngularGraphModel

open EVIPaper EVIPaper.PhysicalCone

variable {K} {o : K.Point} (M : K.AngularGraphModel o)

/-- Extend the inclusion of directions along rays, fixing the apex. -/
def coneEmbedding : PhysicalCone (K.AngularLink o) → PhysicalCone M.Link
  | ⟨.inl _⟩ => apex
  | ⟨.inr (v,t)⟩ => positive (M.includeDirection v,t)

@[simp] theorem coneEmbedding_apex : M.coneEmbedding apex = apex := rfl

/-- All intrinsic cone distances are realized in the one connected graph cone. -/
theorem isometry_coneEmbedding : Isometry M.coneEmbedding := by
  apply Isometry.of_dist_eq
  rintro ⟨_ | ⟨v,a⟩⟩ ⟨_ | ⟨w,b⟩⟩
  · rfl
  · change dist apex (positive (M.includeDirection w,b)) = dist apex (positive (w,b))
    simp
  · change dist (positive (M.includeDirection v,a)) apex = dist (positive (v,a)) apex
    simp
  · change dist (positive (M.includeDirection v,a)) (positive (M.includeDirection w,b)) =
      dist (positive (v,a)) (positive (w,b))
    rw [dist_eq_coneDist, coneDist_eq_angularDist (M.includeDirection v),dist_eq_coneDist,
      coneDist_eq_angularDist v]
    exact congrArg (angularDist a b) ((M.angle v w).trans (min_eq_left (K.linkAngle_mem v.direction w.direction).2).symm)

end AngularGraphModel

end CurvatureSign.FiniteEuclideanComplex
