module

public import CurvatureSign.Complexes.SimplicialComponentChart
public import CurvatureSign.GraphCones.RadialFrame

/-!
# Compactness of the angular links and their uncapped components

A small positive intrinsic sphere maps continuously onto the link by taking directions.
The components are open and closed, and their full distances agree locally with the
capped angular distances.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EVIPaper EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- The capped link is compact, including when its set of directions is empty. -/
instance angularLinkCompactSpace (o : K.Point) : CompactSpace (K.AngularLink o) := by
  classical
  rcases isEmpty_or_nonempty (K.AngularLink o) with empty | inhabited
  · infer_instance
  let defaultDir : K.AngularLink o := Classical.choice inhabited
  obtain ⟨r, hr, e, he⟩ := K.exists_intrinsic_cone_chart o
  have large : 0 < 12*r := by linarith
  have smaller : r < 12*r := by linarith
  let center : Metric.ball o (12*r) := ⟨o, Metric.mem_ball_self large⟩
  have rad (x : Metric.ball o (12*r)) : radius (e x).val = dist x.val o := by
    calc radius (e x).val = dist (e x).val (e center).val := by
           rw [show (e center).val = apex from he, dist_apex_right]
         _ = _ := e.dist_eq x center
  let inc (x : Metric.sphere o r) : Metric.ball o (12*r) :=
    ⟨x.val, (Metric.mem_sphere.mp x.property).trans_lt smaller⟩
  let F (x : Metric.sphere o r) := (e (inc x)).val
  have hF : Continuous F :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  let dir (x : Metric.sphere o r) := baseWithDefault defaultDir (F x)
  have hc : Continuous dir := by
    apply continuous_iff_continuousAt.2
    intro x
    have rr : radius (F x) = r := (rad (inc x)).trans (Metric.mem_sphere.mp x.property)
    have hbase : ContinuousAt (baseWithDefault defaultDir) (F x) := by
      generalize hy : F x = p at rr ⊢
      rcases p with ⟨_ | q⟩
      · exact (hr.ne (show 0 = r from rr)).elim
      · exact GraphCone.continuousAt_base_positive defaultDir q
    exact hbase.comp hF.continuousAt
  have onto : Function.Surjective dir := by
    intro u
    let y : Metric.ball (apex : PhysicalCone (K.AngularLink o)) (12*r) :=
      ⟨positive (u, ⟨r, hr⟩), by simpa only [Metric.mem_ball, dist_apex_right, radius_positive] using smaller⟩
    let x := e.symm y
    have hx : e x = y := e.apply_symm_apply _
    have hs : x.val ∈ Metric.sphere o r := by
      rw [Metric.mem_sphere, ← rad x, hx]
      rfl
    refine ⟨⟨x.val, hs⟩, ?_⟩
    change baseWithDefault defaultDir (e x).val = u
    rw [hx]
    rfl
  exact ⟨onto.range_eq ▸ isCompact_range hc⟩

/-- Class membership is constant throughout each open angular ball of radius π. -/
theorem isLocallyConstant_directionClass (o : K.Point) :
    IsLocallyConstant (fun x : K.AngularLink o ↦ K.directionClass x.direction) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  exact ⟨Metric.ball x Real.pi, Metric.isOpen_ball, Metric.mem_ball_self Real.pi_pos,
    fun y hy ↦ (K.directionClass_eq_iff _ _).2 (K.inSameAngularComponent_of_linkAngle_lt_pi hy)⟩

/-- Only finitely many angular components occur at any fixed center. -/
instance angularClassFinite (o : K.Point) : Finite (K.AngularClass o) := by
  have onto : Function.Surjective (fun x : K.AngularLink o ↦ K.directionClass x.direction) :=
    fun c ↦ ⟨⟨c.out⟩, Quotient.out_eq c⟩
  exact Set.finite_univ_iff.mp (onto.range_eq ▸ (K.isLocallyConstant_directionClass o).range_finite)

/-- An uncapped component is homeomorphic to its closed fiber in the compact capped link. -/
def componentFiberHomeomorph (u : K.UnitDirection o) :
    K.AngularComponent u ≃ₜ {x : K.AngularLink o | K.directionClass x.direction = K.directionClass u} where
  toFun x := ⟨⟨x.direction⟩, ((K.directionClass_eq_iff _ _).2 x.connected).symm⟩
  invFun x := ⟨x.val.direction, (K.directionClass_eq_iff _ _).1 x.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Metric.continuous_iff.2
    intro x ε hε
    refine ⟨ε, hε, fun {y} hy ↦ ?_⟩
    change K.linkAngle y.direction x.direction < ε
    rw [← K.min_componentDist_pi y x]
    exact (min_le_left _ _).trans_lt hy
  continuous_invFun := by
    apply Metric.continuous_iff.2
    intro x ε hε
    refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, fun {y} hy ↦ ?_⟩
    let f (z : {a : K.AngularLink o | K.directionClass a.direction = K.directionClass u}) :
        K.AngularComponent u := ⟨z.val.direction, (K.directionClass_eq_iff _ _).1 z.property.symm⟩
    change dist (f y) (f x) < ε
    change K.linkAngle y.val.direction x.val.direction < min ε Real.pi at hy
    rw [AngularComponent.dist_eq_of_angle_lt_pi K (f y) (f x) (lt_of_lt_of_le hy (min_le_right _ _))]
    exact lt_of_lt_of_le hy (min_le_left _ _)

/-- Compactness uses the full component metric, including distances larger than π. -/
instance angularComponentCompactSpace (u : K.UnitDirection o) : CompactSpace (K.AngularComponent u) := by
  let C := {x : K.AngularLink o | K.directionClass x.direction = K.directionClass u}
  have closed : IsClosed C := (K.isLocallyConstant_directionClass o).isClosed_fiber _
  let : CompactSpace C := isCompact_iff_compactSpace.mp closed.isCompact
  let f := (K.componentFiberHomeomorph u).symm
  exact ⟨f.surjective.range_eq ▸ isCompact_range f.continuous⟩

end CurvatureSign.FiniteEuclideanComplex
