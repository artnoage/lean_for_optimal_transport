module

public import CurvatureSign.Complexes.SimplicialConeChart

/-!
# Uncapped angular string distances within a link component

Only the individual cofacial angles of these strings must be less than π.
Their total lengths may exceed π.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set InnerProductGeometry EVIPaper EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- An angular string whose individual steps lie strictly below the antipodal cutoff. -/
inductive AngularArcString (o : K.Point) : K.UnitDirection o → K.UnitDirection o → ℝ → Prop where
  | nil (u) : AngularArcString o u u 0
  | cons {u v w : K.UnitDirection o} {l : ℝ} (s : K.Face)
      (hu : K.IsFaceUnitDirection o s u.val) (hv : K.IsFaceUnitDirection o s v.val)
      (hθ : K.faceAngle s u.val v.val < Real.pi) (tail : AngularArcString o v w l) :
      AngularArcString o u w (K.faceAngle s u.val v.val + l)

variable {o : K.Point} {u v w : K.UnitDirection o} {l m : ℝ}

theorem AngularArcString.toAngularString (h : K.AngularArcString o u v l) : K.AngularString o u v l := by
  induction h with
  | nil u => exact .nil u
  | cons s hu hv hθ tail ih => exact .cons s hu hv ih

theorem AngularString.toArcString (h : K.AngularString o u v l) (hl : l < Real.pi) :
    K.AngularArcString o u v l := by
  induction h with
  | nil u => exact .nil u
  | @cons u v w l s hu hv tail ih =>
    exact .cons s hu hv ((le_add_of_nonneg_right (tail.length_nonneg K)).trans_lt hl)
      (ih ((le_add_of_nonneg_left (show 0 ≤ K.faceAngle s u.val v.val from angle_nonneg _ _)).trans_lt hl))

theorem AngularArcString.single (s : K.Face) (hu : K.IsFaceUnitDirection o s u.val)
    (hv : K.IsFaceUnitDirection o s v.val) (hθ : K.faceAngle s u.val v.val < Real.pi) :
    K.AngularArcString o u v (K.faceAngle s u.val v.val) := by
  simpa only [add_zero] using AngularArcString.cons s hu hv hθ (.nil v)

theorem AngularArcString.append (h : K.AngularArcString o u v l) (g : K.AngularArcString o v w m) :
    K.AngularArcString o u w (l+m) := by
  induction h with
  | nil => simpa only [zero_add] using g
  | cons s hu hv hθ tail ih => simpa only [add_assoc] using AngularArcString.cons s hu hv hθ (ih g)

theorem AngularArcString.reverse (h : K.AngularArcString o u v l) : K.AngularArcString o v u l := by
  induction h with
  | nil u => exact .nil u
  | @cons u v w l s hu hv hθ tail ih =>
    have flip : K.faceAngle s u.val v.val = K.faceAngle s v.val u.val := angle_comm _ _
    rw [flip,add_comm]
    exact ih.append K (AngularArcString.single K s hv hu (flip ▸ hθ))

/-- A pair of directions belongs to one component exactly when such a finite string exists. -/
theorem inSameAngularComponent_iff_exists_arcString :
    K.InSameAngularComponent u v ↔ ∃ l, K.AngularArcString o u v l := by
  constructor
  · intro h
    induction h with
    | rel x y h =>
      obtain ⟨s,hx,hy,hθ⟩ := h
      exact ⟨_,AngularArcString.single K s hx hy hθ⟩
    | refl x => exact ⟨0,.nil x⟩
    | symm x y _ ih =>
      obtain ⟨l,h⟩ := ih
      exact ⟨l,h.reverse K⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨l,h⟩ := ih1
      obtain ⟨m,g⟩ := ih2
      exact ⟨l+m,h.append K g⟩
  · rintro ⟨l,h⟩
    induction h with
    | nil u => exact .refl u
    | @cons u v w l s hu hv hθ tail ih => exact .trans u v w (.rel u v ⟨s,hu,hv,hθ⟩) ih

/-- The angular component of one direction, with its own uncapped distance. -/
@[ext] structure AngularComponent (u : K.UnitDirection o) where
  direction : K.UnitDirection o
  connected : K.InSameAngularComponent u direction

variable {u₀ : K.UnitDirection o}

/-- The infimum of all finite angular arc-string lengths within the component. -/
noncomputable def componentDist (x y : K.AngularComponent u₀) : ℝ :=
  sInf {l | K.AngularArcString o x.direction y.direction l}

private theorem component_lengths_nonempty (x y : K.AngularComponent u₀) :
    {l | K.AngularArcString o x.direction y.direction l}.Nonempty :=
  (K.inSameAngularComponent_iff_exists_arcString).1
    (.trans _ _ _ (.symm _ _ x.connected) y.connected)

theorem componentDist_nonneg (x y : K.AngularComponent u₀) : 0 ≤ K.componentDist x y :=
  le_csInf (component_lengths_nonempty K x y) fun _ h ↦ (h.toAngularString K).length_nonneg K

theorem componentDist_le_arcString {x y : K.AngularComponent u₀}
    (h : K.AngularArcString o x.direction y.direction l) : K.componentDist x y ≤ l :=
  csInf_le ⟨0,fun _ g ↦ (g.toAngularString K).length_nonneg K⟩ h

theorem componentDist_self (x : K.AngularComponent u₀) : K.componentDist x x = 0 :=
  le_antisymm (K.componentDist_le_arcString (.nil x.direction)) (K.componentDist_nonneg x x)

theorem componentDist_comm (x y : K.AngularComponent u₀) : K.componentDist x y = K.componentDist y x := by
  unfold componentDist
  congr 1
  exact Set.ext fun _ ↦ ⟨fun h ↦ h.reverse K, fun h ↦ h.reverse K⟩

theorem componentDist_triangle (x y z : K.AngularComponent u₀) :
    K.componentDist x z ≤ K.componentDist x y + K.componentDist y z := by
  have first {l} (h : K.AngularArcString o x.direction y.direction l) :
      K.componentDist x z - l ≤ K.componentDist y z := by
    apply le_csInf (component_lengths_nonempty K y z)
    intro m g
    linarith only [K.componentDist_le_arcString (h.append K g) (x := x) (y := z)]
  have second : K.componentDist x z - K.componentDist y z ≤ K.componentDist x y := by
    apply le_csInf (component_lengths_nonempty K x y)
    intro l h
    linarith only [first h]
  linarith only [second]

/-- The uncapped component metric agrees with the angle in the simplicial cone formula
after truncation. Strings of total length less than π use only the permitted steps. -/
theorem min_componentDist_pi (x y : K.AngularComponent u₀) :
    min (K.componentDist x y) Real.pi = K.linkAngle x.direction y.direction := by
  apply le_antisymm
  · apply le_csInf (insert_nonempty _ _)
    rintro l (rfl | h)
    · exact min_le_right _ _
    by_cases hl : l < Real.pi
    · exact (min_le_left _ _).trans (K.componentDist_le_arcString (h.toArcString K hl))
    · exact (min_le_right _ _).trans (le_of_not_gt hl)
  · exact le_min (le_csInf (component_lengths_nonempty K x y)
      fun _ h ↦ K.linkAngle_le_string (h.toAngularString K)) (K.linkAngle_mem _ _).2

noncomputable instance angularComponentMetricSpace (u₀ : K.UnitDirection o) :
    MetricSpace (K.AngularComponent u₀) where
  dist := K.componentDist
  dist_self := K.componentDist_self
  dist_comm := K.componentDist_comm
  dist_triangle := K.componentDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    apply AngularComponent.ext
    apply K.eq_of_linkAngle_eq_zero
    rw [← K.min_componentDist_pi x y,h,min_eq_left Real.pi_pos.le]

theorem AngularComponent.dist_eq (x y : K.AngularComponent u₀) :
    dist x y = K.componentDist x y := rfl

/-- Every direction at angular distance less than π belongs to the same component. -/
theorem inSameAngularComponent_of_linkAngle_lt_pi (h : K.linkAngle u v < Real.pi) :
    K.InSameAngularComponent u v := by
  obtain ⟨l,hl,str⟩ := K.exists_angularString_lt h le_rfl
  exact str.inSameAngularComponent K hl

/-- Below π the component metric recovers the angle itself. -/
theorem AngularComponent.dist_eq_of_angle_lt_pi (x y : K.AngularComponent u₀)
    (h : K.linkAngle x.direction y.direction < Real.pi) :
    dist x y = K.linkAngle x.direction y.direction := by
  have eq := K.min_componentDist_pi x y
  by_cases hle : K.componentDist x y ≤ Real.pi
  · rwa [min_eq_left hle] at eq
  · rw [min_eq_right (le_of_not_ge hle)] at eq
    exact (h.ne eq.symm).elim

/-- If the link has one component, the cone chart is available over the full component metric. -/
theorem exists_cone_chart_of_single_component (u₀ : K.UnitDirection o)
    (hc : ∀ u, K.InSameAngularComponent u₀ u) : ∃ (r : ℝ) (hr : 0 < r),
    ∃ e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone (K.AngularComponent u₀)) (12*r),
      (e ⟨o,Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex :=
  K.exists_cone_chart_of_link (⟨fun u ↦ ⟨u,hc u⟩,AngularComponent.direction,fun _ ↦ rfl,fun _ ↦ rfl⟩ :
    K.UnitDirection o ≃ K.AngularComponent u₀) (fun u v ↦ K.min_componentDist_pi ⟨u,hc u⟩ ⟨v,hc v⟩)

/-- On the canonical radial coordinates of the original complex the path via the
center attains the distance between points in different angular components. -/
theorem exists_polar_dist_of_different_components (o : K.Point) : ∃ r > 0, ∃ P : K.PolarCoordinates o (12*r),
    ∀ (a b : Ioo (0:ℝ) (12*r)) (u v : K.UnitDirection o), ¬ K.InSameAngularComponent u v →
      dist (P.toBall (some (a,u))).val (P.toBall (some (b,v))).val = (a:ℝ) + b := by
  obtain ⟨r,hr,P,formula⟩ := K.exists_polar_cone_distance o
  refine ⟨r,hr,P,fun a b u v h ↦ ?_⟩
  have hπ := K.linkAngle_eq_pi_of_no_short_string (fun _ hl str ↦ h (str.inSameAngularComponent K hl))
  rw [formula,hπ]
  apply EVIPaper.Sec2.eq_of_sq_eq_sq (angularDist_nonneg _ _ _) (add_nonneg a.property.1.le b.property.1.le)
  rw [angularDist_sq,Real.cos_pi]
  ring

end CurvatureSign.FiniteEuclideanComplex
