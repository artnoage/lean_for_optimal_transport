module

public import CurvatureSign.Complexes.SimplicialSectorIncidence

/-!
# Local arclength in the full component metric

Near a given direction, all changes between different supporting faces must pass
through that direction itself. Extending an angular distance on one face by its
value there bounds its variation along any sufficiently short angular string.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EuclideanFace InnerProductGeometry

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- A sufficiently small angular ball contains no link vertex other than its center. -/
theorem exists_isolating_link_radius (c : K.UnitDirection o) :
    ∃ R > 0, ∀ w : K.UnitDirection o, K.linkAngle c w < R → K.IsLinkVertex w → w = c := by
  let C : K.AngularLink o := ⟨c⟩
  let verts := {p : K.AngularLink o | K.IsLinkVertex p.direction}
  have fin : verts.Finite := (K.finite_linkVertexDirections o).preimage
    (f := AngularLink.direction) (fun _ _ _ _ eq ↦ AngularLink.ext eq)
  have hc : C ∈ (verts \ {C})ᶜ := by simp
  obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp (show (verts \ {C}).Finite from fin.sdiff).isClosed.isOpen_compl C hc
  refine ⟨R,hR,fun w hw hv ↦ ?_⟩
  let W : K.AngularLink o := ⟨w⟩
  have inside : W ∈ Metric.ball C R := by
    rw [Metric.mem_ball, dist_comm]
    exact hw
  by_contra ne
  exact sub inside ⟨hv, fun eq ↦ ne (congrArg AngularLink.direction (mem_singleton_iff.mp eq))⟩

private noncomputable def faceReadout (F : K.Face) (x c w : K.UnitDirection o) : ℝ := by
  classical
  exact if K.IsFaceUnitDirection o F w.val then K.faceAngle F x.val w.val else K.faceAngle F x.val c.val

private theorem faceReadout_step {R : ℝ} {c : K.UnitDirection o}
    (iso : ∀ w : K.UnitDirection o, K.linkAngle c w < R → K.IsLinkVertex w → w = c)
    (F : K.Face) (x : K.UnitDirection o) {T : K.Face} {u v : K.UnitDirection o}
    (hu : K.IsFaceUnitDirection o T u.val) (hv : K.IsFaceUnitDirection o T v.val)
    (hcu : K.linkAngle c u < R) (hcv : K.linkAngle c v < R) :
    faceReadout K F x c v ≤ faceReadout K F x c u + K.faceAngle T u.val v.val := by
  classical
  by_cases eq : F = T
  · subst T
    simp only [faceReadout, ite_eq_left hu, ite_eq_left hv]
    exact angle_le_angle_add_angle _ _ _
  have outside {w : K.UnitDirection o} (hT : K.IsFaceUnitDirection o T w.val)
      (near : K.linkAngle c w < R) : faceReadout K F x c w = K.faceAngle F x.val c.val := by
    by_cases hF : K.IsFaceUnitDirection o F w.val
    · have h := iso w near (K.isLinkVertex_of_shared_direction eq hF hT)
      rw [faceReadout, ite_eq_left hF, h]
    · simp only [faceReadout, ite_eq_right hF]
  rw [outside hu hcu, outside hv hcv]
  exact le_add_of_nonneg_right (angle_nonneg _ _)

private theorem faceReadout_string {R : ℝ} {c : K.UnitDirection o}
    (iso : ∀ w : K.UnitDirection o, K.linkAngle c w < R → K.IsLinkVertex w → w = c)
    (F : K.Face) (x : K.UnitDirection o) {u v : K.UnitDirection o} {l : ℝ}
    (path : K.AngularString o u v l) (inside : K.linkAngle c u + l < R) :
    faceReadout K F x c v ≤ faceReadout K F x c u + l := by
  induction path with
  | nil p => exact le_add_of_nonneg_right le_rfl
  | @cons p q w l T hp hq tail ih =>
    let d := K.faceAngle T p.val q.val
    have dnon : 0 ≤ d := angle_nonneg _ _
    have lnon := tail.length_nonneg K
    have near : K.linkAngle c q ≤ K.linkAngle c p + d :=
      (K.linkAngle_triangle c p q).trans (add_le_add_right (K.linkAngle_le_string (AngularString.single K T hp hq)) _)
    change K.linkAngle c p + (d+l) < R at inside
    have htail := ih (by linarith only [near,inside])
    have hstep := faceReadout_step K iso F x hp hq (by linarith only [dnon,lnon,inside])
      (by linarith only [near,lnon,inside])
    change faceReadout K F x c q ≤ faceReadout K F x c p + d at hstep
    change faceReadout K F x c w ≤ faceReadout K F x c p + (d+l)
    linarith only [hstep,htail]

/-- Around any link direction, sufficiently short cofacial distances equal their
Euclidean face angles in the full component metric. -/
theorem exists_local_face_distance (c : K.UnitDirection o) :
    ∃ R > 0, ∀ (F : K.Face) {u₀ : K.UnitDirection o} (x y : K.AngularComponent u₀),
      K.IsFaceUnitDirection o F x.direction.val → K.IsFaceUnitDirection o F y.direction.val →
      K.faceAngle F x.direction.val y.direction.val < π →
      K.linkAngle c x.direction + K.faceAngle F x.direction.val y.direction.val < R →
      dist x y = K.faceAngle F x.direction.val y.direction.val := by
  obtain ⟨R,hR,iso⟩ := K.exists_isolating_link_radius c
  refine ⟨R,hR,fun F {u₀} x y hx hy short near ↦ ?_⟩
  have edge := AngularArcString.single K F hx hy short
  refine le_antisymm (K.componentDist_le_arcString edge) ?_
  apply le_csInf (s := {l | K.AngularArcString o x.direction y.direction l}) ⟨_,edge⟩
  intro l path
  by_contra! h
  have H := faceReadout_string K iso F x.direction (path.toAngularString K)
    ((add_lt_add_right h _).trans near)
  have nz : evaluate (K.position F) x.direction.val ≠ 0 :=
    norm_ne_zero_iff.mp (hx.unit_norm.trans_ne one_ne_zero)
  simp only [faceReadout, ite_eq_left hx, ite_eq_left hy] at H
  rw [show K.faceAngle F x.direction.val x.direction.val = 0 from angle_self nz, zero_add] at H
  exact h.not_ge H

namespace TriangleSector

variable {K}

/-- The direction in a sector at a parameter of its closed interval. -/
noncomputable def direction (D : K.TriangleSector o) (t : Icc 0 D.length) : K.UnitDirection o :=
  ⟨D.vector t, D.face, D.vector_unit t.property⟩

/-- All samples of a closed sector belong to the same angular component. -/
theorem connected (D : K.TriangleSector o) (t z : Icc 0 D.length) :
    K.InSameAngularComponent (D.direction t) (D.direction z) := by
  apply Relation.EqvGen.rel
  refine ⟨D.face, D.vector_unit t.property, D.vector_unit z.property, ?_⟩
  rw [show K.faceAngle D.face (D.direction t).val (D.direction z).val = |(t:ℝ)-z| from
    D.faceAngle_vector t.property z.property]
  exact abs_lt.mpr ⟨by linarith [t.property.1,z.property.2,D.length_mem.2],
    by linarith [t.property.2,z.property.1,D.length_mem.2]⟩

/-- A sector's initial direction. -/
noncomputable def startDirection (D : K.TriangleSector o) : K.UnitDirection o :=
  D.direction ⟨0,le_rfl,D.length_mem.1.le⟩

/-- The oriented sector as a path in any component containing its initial direction. -/
noncomputable def componentArc (D : K.TriangleSector o) {u₀ : K.UnitDirection o}
    (hc : K.InSameAngularComponent u₀ D.startDirection) (t : Icc 0 D.length) : K.AngularComponent u₀ :=
  ⟨D.direction t, .trans _ _ _ hc (D.connected _ _)⟩

/-- The parameter difference bounds the capped distance on every sector. -/
theorem linkAngle_direction_le (D : K.TriangleSector o) (t z : Icc 0 D.length) :
    K.linkAngle (D.direction t) (D.direction z) ≤ |(t:ℝ)-z| :=
  (K.linkAngle_le_string (AngularString.single K D.face (D.vector_unit t.property)
    (D.vector_unit z.property))).trans_eq (D.faceAngle_vector t.property z.property)

/-- One-sided at either endpoint and two-sided on the interior, the sector is
an isometric arclength interval in the full component metric. -/
theorem componentArc_local_arclength (D : K.TriangleSector o) {u₀ : K.UnitDirection o}
    (hc : K.InSameAngularComponent u₀ D.startDirection) (c : Icc 0 D.length) :
    ∃ ε > 0, ∀ t z : Icc 0 D.length, |(t:ℝ)-c| < ε → |(z:ℝ)-c| < ε →
      dist (D.componentArc hc t) (D.componentArc hc z) = |(t:ℝ)-z| := by
  obtain ⟨R,hR,exact_dist⟩ := K.exists_local_face_distance (D.direction c)
  refine ⟨R/4,by positivity,fun t z ht hz ↦ ?_⟩
  have H := D.faceAngle_vector t.property z.property
  have short : |(t:ℝ)-z| < π := abs_lt.mpr
    ⟨by linarith [t.property.1,z.property.2,D.length_mem.2],
      by linarith [t.property.2,z.property.1,D.length_mem.2]⟩
  have ct := D.linkAngle_direction_le c t
  rw [abs_sub_comm (c:ℝ) t] at ct
  have tri := dist_triangle (t:ℝ) (c:ℝ) (z:ℝ)
  simp only [Real.dist_eq, abs_sub_comm (c:ℝ) z] at tri
  have near : K.linkAngle (D.direction c) (D.direction t) + |(t:ℝ)-z| < R := by
    linarith only [ct, ht, hz, tri, hR]
  exact (exact_dist D.face (D.componentArc hc t) (D.componentArc hc z)
    (D.vector_unit t.property) (D.vector_unit z.property) (H.trans_lt short) (H ▸ near)).trans H

end TriangleSector

end CurvatureSign.FiniteEuclideanComplex

