module

public import CurvatureSign.Complexes.SimplicialAngularComponent

/-!
# The angular component cones in one centered chart

Each positive-radius point has a unique angular component. Its cone embeds
isometrically with the full component metric, and all components share the apex.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EVIPaper EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- The equivalence relation of connectivity by finite strings of short cofacial arcs. -/
def angularComponentSetoid (o : K.Point) : Setoid (K.UnitDirection o) where
  r := K.InSameAngularComponent
  iseqv := ⟨.refl, fun h ↦ .symm _ _ h, fun h g ↦ .trans _ _ _ h g⟩

/-- Components index the cones sharing the origin. The index type can be empty. -/
abbrev AngularClass (o : K.Point) := Quotient (K.angularComponentSetoid o)

/-- The angular component of a direction. -/
def directionClass (u : K.UnitDirection o) : K.AngularClass o := Quotient.mk _ u

theorem directionClass_eq_iff (u v : K.UnitDirection o) :
    K.directionClass u = K.directionClass v ↔ K.InSameAngularComponent u v := Quotient.eq

/-- The apex has no direction. Every other point carries its component index. -/
def coneClass : PhysicalCone (K.AngularLink o) → Option (K.AngularClass o)
  | ⟨.inl _⟩ => none
  | ⟨.inr (u, _)⟩ => some (K.directionClass u.direction)

/-- Keep the direction and radius of a point in the cone on an uncapped component. -/
def componentConeMap (c : K.AngularClass o) :
    PhysicalCone (K.AngularComponent c.out) → PhysicalCone (K.AngularLink o)
  | ⟨.inl _⟩ => apex
  | ⟨.inr (u, a)⟩ => positive (⟨u.direction⟩, a)

theorem radius_componentConeMap (c : K.AngularClass o) (p : PhysicalCone (K.AngularComponent c.out)) :
    radius (K.componentConeMap c p) = radius p := by
  rcases p with ⟨_ | ⟨u, a⟩⟩ <;> rfl

theorem coneClass_component_positive (c : K.AngularClass o) (u : K.AngularComponent c.out)
    (a : Ioi (0 : ℝ)) : K.coneClass (K.componentConeMap c (positive (u, a))) = some c := by
  apply congrArg some
  exact (Quotient.eq_mk_iff_out.mpr u.connected).symm

/-- The component cone carries its intrinsic cone metric even inside the entire cone. -/
theorem isometry_componentConeMap (c : K.AngularClass o) : Isometry (K.componentConeMap c) := by
  apply Isometry.of_dist_eq
  rintro ⟨_ | ⟨u, a⟩⟩ ⟨_ | ⟨v, b⟩⟩
  · rfl
  · exact (dist_apex_left _).trans (dist_apex_left _).symm
  · exact (dist_apex_right _).trans (dist_apex_right _).symm
  · apply Sec2.eq_of_sq_eq_sq dist_nonneg dist_nonneg
    rw [dist_sq, dist_sq]
    change (a : ℝ)^2 + (b : ℝ)^2 - 2*a*b*Real.cos (min (K.linkAngle u.direction v.direction)
        Real.pi) = (a : ℝ)^2 + (b : ℝ)^2 - 2*a*b*Real.cos (min (K.componentDist u v) Real.pi)
    rw [min_eq_left (K.linkAngle_mem _ _).2, K.min_componentDist_pi]

/-- Images of two different component cones meet only at the apex. A positive point belongs
to the image indexed by its own angular component. -/
theorem mem_range_componentConeMap_iff (c : K.AngularClass o) (p : PhysicalCone (K.AngularLink o)) :
    p ∈ range (K.componentConeMap c) ↔ p = apex ∨ K.coneClass p = some c := by
  constructor
  · rintro ⟨⟨_ | ⟨u, a⟩⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (K.coneClass_component_positive c u a)
  · rintro (rfl | h)
    · exact ⟨apex, rfl⟩
    · rcases p with ⟨_ | ⟨u, a⟩⟩
      · exact ⟨apex, rfl⟩
      · have hc : K.directionClass u.direction = c := Option.some.inj h
        exact ⟨positive (⟨u.direction, Quotient.eq_mk_iff_out.mp hc.symm⟩, a), rfl⟩

/-- Distances between different components add the radii, also if either argument is the apex. -/
theorem componentConeMap_dist_of_ne {c d : K.AngularClass o} (h : c ≠ d)
    (p : PhysicalCone (K.AngularComponent c.out)) (q : PhysicalCone (K.AngularComponent d.out)) :
    dist (K.componentConeMap c p) (K.componentConeMap d q) = radius p + radius q := by
  rcases p with ⟨_ | ⟨u, a⟩⟩ <;> rcases q with ⟨_ | ⟨v, b⟩⟩
  · simp [componentConeMap, apex, radius]
  · change dist apex (positive (_, b)) = 0 + (b : ℝ)
    simp
  · change dist (positive (_, a)) apex = (a : ℝ) + 0
    simp
  · apply AngularLink.dist_of_different_components K _ a b
    intro huv
    apply h
    exact (Quotient.eq_mk_iff_out.mpr u.connected).trans
      (((K.directionClass_eq_iff _ _).2 huv).trans (Quotient.eq_mk_iff_out.mpr v.connected).symm)

/-- Restrict the full component-cone inclusion to the apex ball of any radius. -/
def componentBallMap (c : K.AngularClass o) (R : ℝ)
    (p : Metric.ball (apex : PhysicalCone (K.AngularComponent c.out)) R) :
    Metric.ball (apex : PhysicalCone (K.AngularLink o)) R :=
  ⟨K.componentConeMap c p.val, by
    simpa only [Metric.mem_ball, dist_apex_right, K.radius_componentConeMap] using p.property⟩

theorem isometry_componentBallMap (c : K.AngularClass o) (R : ℝ) :
    Isometry (K.componentBallMap c R) :=
  Isometry.of_dist_eq fun p q ↦ (K.isometry_componentConeMap c).dist_eq p.val q.val

theorem mem_range_componentBallMap_iff (c : K.AngularClass o) {R : ℝ}
    (p : Metric.ball (apex : PhysicalCone (K.AngularLink o)) R) :
    p ∈ range (K.componentBallMap c R) ↔ p.val = apex ∨ K.coneClass p.val = some c := by
  rw [← K.mem_range_componentConeMap_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, rfl⟩
  · rintro ⟨q, hq⟩
    have hr := p.property
    rw [Metric.mem_ball, ← hq, dist_apex_right, K.radius_componentConeMap] at hr
    exact ⟨⟨q, by simpa only [Metric.mem_ball, dist_apex_right] using hr⟩, Subtype.ext hq⟩

/-- A single centered ball is covered by the isometrically embedded uncapped component
cones and their common apex. Every point except the center belongs to exactly one image. -/
theorem exists_component_cone_chart (o : K.Point) : ∃ (r : ℝ) (hr : 0 < r),
    ∃ e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone (K.AngularLink o)) (12*r),
      (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex ∧
      (∀ c : K.AngularClass o, Isometry (e.symm ∘ K.componentBallMap c (12*r))) ∧
      (∀ c : K.AngularClass o, ∀ h : 0 < 12*r,
        (e.symm (K.componentBallMap c (12*r) ⟨apex, Metric.mem_ball_self h⟩)).val = o) ∧
      (∀ p : Metric.ball o (12*r), p.val ≠ o →
        ∃! c : K.AngularClass o, p ∈ range (e.symm ∘ K.componentBallMap c (12*r))) := by
  obtain ⟨r, hr, e, he⟩ := K.exists_intrinsic_cone_chart o
  have hR : 0 < 12*r := mul_pos (by norm_num) hr
  let center : Metric.ball o (12*r) := ⟨o, Metric.mem_ball_self hR⟩
  have hcenter : e center = ⟨apex, Metric.mem_ball_self hR⟩ := Subtype.ext he
  refine ⟨r, hr, e, he, fun c ↦ e.symm.isometry.comp (K.isometry_componentBallMap c _), ?_, ?_⟩
  · intro c h
    change (e.symm ⟨apex, _⟩).val = o
    rw [← hcenter, e.symm_apply_apply]
  · intro p hp
    have hne : (e p).val ≠ apex := fun h ↦
      hp (congrArg Subtype.val (e.injective (Subtype.ext (h.trans he.symm)) : p = center))
    have cover (c : K.AngularClass o) :
        p ∈ range (e.symm ∘ K.componentBallMap c (12*r)) ↔ K.coneClass (e p).val = some c := by
      have move : p ∈ range (e.symm ∘ K.componentBallMap c (12*r)) ↔
          e p ∈ range (K.componentBallMap c (12*r)) := by
        constructor
        · rintro ⟨q, rfl⟩
          exact ⟨q, (e.apply_symm_apply _).symm⟩
        · rintro ⟨q, h⟩
          exact ⟨q, (congrArg e.symm h).trans (e.symm_apply_apply p)⟩
      rw [move, K.mem_range_componentBallMap_iff, or_iff_right hne]
    generalize hy : (e p).val = y at hne cover
    rcases y with ⟨_ | ⟨u, a⟩⟩
    · exact (hne rfl).elim
    · exact ⟨K.directionClass u.direction, (cover _).2 rfl,
        fun c hc ↦ (Option.some.inj ((cover c).1 hc)).symm⟩

/-- The two closed balls about positive points of different components, with radii their
distances to the apex, have the apex as their only common point. -/
theorem eq_apex_of_dist_le_component_radii {u v : K.AngularLink o}
    (hne : ¬ K.InSameAngularComponent u.direction v.direction) (a b : Ioi (0 : ℝ))
    {z : PhysicalCone (K.AngularLink o)} (ha : dist (positive (u, a)) z ≤ a)
    (hb : dist z (positive (v, b)) ≤ b) : z = apex := by
  rcases z with ⟨_ | ⟨w, s⟩⟩
  · rfl
  · change dist (positive (u, a)) (positive (w, s)) ≤ a.val at ha
    change dist (positive (w, s)) (positive (v, b)) ≤ b.val at hb
    by_cases huw : K.InSameAngularComponent u.direction w.direction
    · have hwv : ¬ K.InSameAngularComponent w.direction v.direction :=
        fun h ↦ hne (.trans _ _ _ huw h)
      rw [AngularLink.dist_of_different_components K hwv s b] at hb
      exact ((lt_add_of_pos_left b.val s.property).not_ge hb).elim
    · rw [AngularLink.dist_of_different_components K huw a s] at ha
      exact ((lt_add_of_pos_right a.val s.property).not_ge ha).elim

/-- Every prescribed intrinsic geodesic between different component cones meets the
center at the ratio of the first radius to the sum. One endpoint in the half-radius
ball ensures the candidate meeting point is in the chart, even for an ambient geodesic. -/
theorem geodesic_hits_center_of_different_components {R : ℝ} (hR : 0 < R)
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone (K.AngularLink o)) R)
    (he : (e ⟨o, Metric.mem_ball_self hR⟩).val = apex) {p q : Metric.ball o R}
    {u v : K.AngularLink o} {a b : Ioi (0 : ℝ)}
    (hp : (e p).val = positive (u, a)) (hq : (e q).val = positive (v, b))
    (hne : ¬ K.InSameAngularComponent u.direction v.direction) (hsmall : a.val < R/2 ∨ b.val < R/2)
    {γ : ℝ → K.Point} (hg : Sec2.IsGeodesicBetween γ p.val q.val) :
    γ (a.val / (a.val + b.val)) = o := by
  let center : Metric.ball o R := ⟨o, Metric.mem_ball_self hR⟩
  have radial (z : Metric.ball o R) : dist z.val o = radius (e z).val := by
    calc dist z.val o = dist (e z).val (e center).val := (e.dist_eq z center).symm
         _ = _ := by rw [show (e center).val = apex from he, dist_apex_right]
  have dp : dist p.val o = a.val := (radial p).trans (hp ▸ rfl)
  have dq : dist q.val o = b.val := (radial q).trans (hq ▸ rfl)
  have d : dist (γ 0) (γ 1) = a.val + b.val := by
    rw [hg.2.1, hg.2.2]
    calc dist p.val q.val = dist (e p).val (e q).val := (e.dist_eq p q).symm
         _ = _ := by rw [hp, hq, AngularLink.dist_of_different_components K hne a b]
  let t := a.val / (a.val + b.val)
  have pos := add_pos a.property b.property
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos a.property pos).le, (div_le_one pos).2 (le_add_of_nonneg_right b.property.le)⟩
  have htlen : t * (a.val + b.val) = a.val := div_mul_cancel₀ _ pos.ne'
  have first := hg.1.dist_zero_left ht
  rw [d, hg.2.1, htlen] at first
  have last := hg.1.dist_one_right ht
  rw [d, hg.2.2, sub_mul, one_mul, htlen] at last
  have hball : γ t ∈ Metric.ball o R := by
    change dist (γ t) o < R
    rcases hsmall with h | h
    · have tri := dist_triangle (γ t) p.val o
      rw [dist_comm (γ t) p.val, first, dp] at tri
      linarith only [tri, h]
    · have tri := dist_triangle (γ t) q.val o
      rw [last, dq] at tri
      linarith only [tri, h]
  let z : Metric.ball o R := ⟨γ t, hball⟩
  have hz : (e z).val = apex := by
    apply K.eq_apex_of_dist_le_component_radii hne a b
    · rw [← hp]
      exact ((e.dist_eq p z).trans first).le
    · rw [← hq]
      exact ((e.dist_eq z q).trans (last.trans (add_sub_cancel_left _ _))).le
  exact congrArg Subtype.val (e.injective (Subtype.ext (hz.trans he.symm)) : z = center)

end CurvatureSign.FiniteEuclideanComplex
