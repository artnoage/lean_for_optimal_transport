module

public import CurvatureSign.Complexes.SimplicialLocalArclength
public import CurvatureSign.Complexes.GraphChartConstruction
public import CurvatureSign.GraphCones.Subdivision

/-!
# Finite metric graph presentations of the components of a simplicial link

The actual full angular metric is used throughout. Subdivision makes each edge
isometric below any prescribed length bound. A centered chart with connected
nonempty link then gives the graph hypothesis for spatial generation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {V : Type*} [Fintype V] {K : FiniteEuclideanComplex V}
variable {o : K.Point} {u₀ : K.UnitDirection o}

namespace TriangleSector

/-- The clamped arclength parametrization in the actual angular component. -/
noncomputable def fullArc (D : K.TriangleSector o) (hc : K.InSameAngularComponent u₀ D.startDirection)
    (t : ℝ) : K.AngularComponent u₀ :=
  D.componentArc hc (projIcc 0 D.length D.length_mem.1.le t)

/-- On its interval the component arc has the original sector vector. -/
theorem fullArc_val (D : K.TriangleSector o) (hc : K.InSameAngularComponent u₀ D.startDirection)
    {t : ℝ} (ht : t ∈ Icc 0 D.length) : (D.fullArc hc t).direction.val = D.vector t := by
  rw [fullArc, projIcc_of_mem D.length_mem.1.le ht]
  rfl

/-- A face sector supplies an edge with a local arclength isometry on its closed interval. -/
noncomputable def arclengthEdge (D : K.TriangleSector o)
    (hc : K.InSameAngularComponent u₀ D.startDirection) : GraphCone.ArclengthEdge (K.AngularComponent u₀) where
  length := D.length
  positive := D.length_mem.1
  arc := D.fullArc hc
  embedded := by
    intro t ht z hz eq
    exact D.vector_injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hz)
      (((D.fullArc_val hc (Ioo_subset_Icc_self ht)).symm.trans
        (congrArg (fun w : K.AngularComponent u₀ ↦ w.direction.val) eq)).trans
        (D.fullArc_val hc (Ioo_subset_Icc_self hz)))
  local_arclength := by
    intro c hC
    obtain ⟨ε,pos,localDist⟩ := D.componentArc_local_arclength hc ⟨c,hC⟩
    refine ⟨Metric.ball c ε, Metric.isOpen_ball, Metric.mem_ball_self pos, ?_⟩
    intro s hs t ht
    rw [fullArc, fullArc, projIcc_of_mem D.length_mem.1.le hs.1, projIcc_of_mem D.length_mem.1.le ht.1]
    exact localDist ⟨s,hs.1⟩ ⟨t,ht.1⟩ (Metric.mem_ball.mp hs.2) (Metric.mem_ball.mp ht.2)

end TriangleSector

variable (K)

/-- Every angular component, including an isolated direction, is a finite arclength graph. -/
noncomputable def angularComponentGraph (u₀ : K.UnitDirection o) :
    GraphCone.ArclengthGraph (K.AngularComponent u₀) := by
  classical
  let S := {D : K.TriangleSector o // K.InSameAngularComponent u₀ D.startDirection}
  letI : Fintype S := Fintype.ofFinite S
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine {
    Edge := Fin (Fintype.card S)
    finite := inferInstance
    edge := fun i ↦ (e i).val.arclengthEdge (e i).property
    vertices := {w | K.IsLinkVertex w.direction}
    vertices_finite := (K.finite_linkVertexDirections o).preimage
      (f := AngularComponent.direction) (fun _ _ _ _ eq ↦ AngularComponent.ext eq)
    ends := ?_
    cover := ?_
    no_vertex := ?_
    disjoint := ?_
    geodesic := K.angularComponentGeodesicSpace u₀ }
  · intro i
    let D := (e i).val
    have d := D.length_mem.1.le
    exact ⟨D.ends_are_vertices (Or.inl (D.fullArc_val (e i).property ⟨le_rfl,d⟩)),
      D.ends_are_vertices (Or.inr (D.fullArc_val (e i).property ⟨d,le_rfl⟩))⟩
  · intro w
    rcases K.linkVertex_or_open_sector w.direction with vert | ⟨D,t,ht,eq⟩
    · exact Or.inl vert
    right
    have dir : D.direction ⟨t,Ioo_subset_Icc_self ht⟩ = w.direction := Subtype.ext eq
    have hc : K.InSameAngularComponent u₀ D.startDirection := by
      exact .trans _ _ _ w.connected (dir ▸ D.connected ⟨t,Ioo_subset_Icc_self ht⟩ ⟨0,le_rfl,D.length_mem.1.le⟩)
    let d : S := ⟨D,hc⟩
    refine ⟨e.symm d, t, ?_, ?_⟩
    · change t ∈ Ioo 0 (e (e.symm d)).val.length
      simpa only [e.apply_symm_apply] using ht
    · change ((e (e.symm d)).val.fullArc (e (e.symm d)).property t) = w
      simp only [e.apply_symm_apply]
      exact AngularComponent.ext (Subtype.ext ((D.fullArc_val hc (Ioo_subset_Icc_self ht)).trans eq))
  · intro i
    apply Set.disjoint_left.mpr
    rintro w vert ⟨t,ht,rfl⟩
    exact (e i).val.not_vertex_of_interior ht ((e i).val.fullArc_val (e i).property (Ioo_subset_Icc_self ht)) vert
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro w ⟨t,ht,rfl⟩ ⟨z,hz,eq⟩
    apply ne
    apply e.injective
    apply Subtype.ext
    apply (e i).val.eq_of_interior (e j).val ht hz
    exact (((e i).val.fullArc_val (e i).property (Ioo_subset_Icc_self ht)).symm.trans
      (congrArg (fun p : K.AngularComponent u₀ ↦ p.direction.val) eq.symm)).trans
      ((e j).val.fullArc_val (e j).property (Ioo_subset_Icc_self hz))

/-- Subdivision preserves every original vertex and gives genuine isometric edges
of length less than any specified positive bound in the full component distance. -/
theorem exists_short_component_link (u₀ : K.UnitDirection o) {bound : ℝ} (hb : 0 < bound) :
    ∃ G : GraphCone.FiniteMetricLink (K.AngularComponent u₀),
      (∀ w : K.AngularComponent u₀, K.IsLinkVertex w.direction → w ∈ G.vertices) ∧
      ∀ i, (G.edge i).length < bound := by
  obtain ⟨G,sub,short⟩ := (K.angularComponentGraph u₀).exists_short_presentation hb
  exact ⟨G,fun w hw ↦ sub (show w ∈ (K.angularComponentGraph u₀).vertices from hw),short⟩

/-- On a connected finite Euclidean complex of dimension at most two with
nonempty connected link at every point, every proper lower semicontinuous weakly
geodesically convex energy has the spatial generation and exact-step conclusions. -/
theorem connected_link_generation
    (links : ∀ o : K.Point, ∃ u₀ : K.UnitDirection o, ∀ u, K.InSameAngularComponent u₀ u)
    {φ : K.Point → EReal} {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty)
    (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → K.Point, U 0 = x ∧ IsMMScheme φ h U := by
  choose u₀ conn using links
  choose r hr e ho using (fun o ↦ K.exists_cone_chart_of_single_component (u₀ o) (conn o))
  choose G _hv short using (fun o ↦ K.exists_short_component_link (u₀ o) Real.pi_pos)
  exact compact_centered_graph_chart_generation (Λ := fun o ↦ K.AngularComponent (u₀ o))
    (fun o ↦ ⟨r o,(hr o).le⟩) hr G short e ho K.geodesicRealization hbot hdom hlsc hφ

end CurvatureSign.FiniteEuclideanComplex
