module

public import CurvatureSign.Complexes.SimplicialComponentChart

/-!
# The angular link inside a bare edge

A point in the relative interior of an edge lying in no triangle has two directions.
No chain of cofacial arcs of angle strictly less than π can change their sign.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace InnerProductGeometry

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- In a two-vertex face the zero-sum condition leaves one free barycentric coordinate. -/
theorem edge_tangent_eq_smul [DecidableEq V] {i j : V} (hij : i ≠ j) {v : V → ℝ}
    (hv : v ∈ directions {i, j}) : v = v i • (vertexWeights i - vertexWeights j) := by
  have sum : v i + v j = 0 := by
    have h := Finset.sum_subset (Finset.subset_univ ({i, j} : Finset V))
      (f := v) (fun k _ hk ↦ hv.2 k hk)
    simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hij), Finset.sum_singleton, hv.1]
      using h
  funext k
  rcases eq_or_ne k i with rfl | hi
  · simp [vertexWeights, hij]
  rcases eq_or_ne k j with rfl | hj
  · simp [vertexWeights, hi]
    linarith
  · simp [vertexWeights, hi, hj, hv.2 k (by simp [hi, hj])]

/-- At a relative-interior point of a maximal face every incident face is that face. -/
theorem eq_face_of_mem_relative_interior (s : K.Face)
    (hmax : ∀ t : K.Face, s.val ⊆ t.val → t = s) (hpos : ∀ i ∈ s.val, 0 < o.coord i)
    (t : K.Face) (ht : o.coord ∈ weights t.val) : t = s := by
  apply hmax t
  intro i hi
  by_contra hout
  exact (hpos i hi).ne' (ht.2.2 i hout)

/-- The two opposite unit directions on the interior of a Euclidean edge in a fixed face. -/
theorem edge_unit_directions [DecidableEq V] (s : K.Face) {i j : V} (hij : i ≠ j)
    (hs : s.val = {i, j}) (ho : o.coord ∈ weights s.val) (hpos : ∀ k ∈ s.val, 0 < o.coord k) :
    ∃ d : V → ℝ, K.IsFaceUnitDirection o s d ∧ K.IsFaceUnitDirection o s (-d) ∧
      ∀ v, K.IsFaceUnitDirection o s v → v = d ∨ v = -d := by
  let axis := vertexWeights i - vertexWeights j
  let L := ‖evaluate (K.position s) axis‖
  have hi : i ∈ s.val := by simp [hs]
  have hj : j ∈ s.val := by simp [hs]
  have ht : axis ∈ directions s.val :=
    sub_mem_directions (vertexWeights_mem hi) (vertexWeights_mem hj)
  have length_pos : 0 < L := by
    change 0 < ‖evaluate (K.position s) (vertexWeights i - vertexWeights j)‖
    rw [map_sub, evaluate_vertexWeights, evaluate_vertexWeights, norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hij (congrArg Subtype.val
      ((K.independent s).injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h))
  have inward {v : V → ℝ} (hv : v ∈ directions s.val) (k : V) (hk : o.coord k = 0) : 0 ≤ v k :=
    (hv.2 k (fun h ↦ (hpos k h).ne' hk)).ge
  let d := L⁻¹ • axis
  have hdt : d ∈ directions s.val := (directions s.val).smul_mem _ ht
  have unit : ‖evaluate (K.position s) d‖ = 1 := by
    change ‖evaluate (K.position s) (L⁻¹ • axis)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr length_pos)]
    exact inv_mul_cancel₀ length_pos.ne'
  refine ⟨d, ⟨ho, hdt, inward hdt, unit⟩,
    ⟨ho, (directions s.val).neg_mem hdt, inward ((directions s.val).neg_mem hdt),
      by rw [map_neg, norm_neg, unit]⟩, ?_⟩
  intro v hv
  have heq : v = v i • axis := edge_tangent_eq_smul hij (hs ▸ hv.tangent)
  have hu : |v i| * L = 1 := by
    have h := hv.unit_norm
    conv at h => lhs; rw [heq, map_smul, norm_smul, Real.norm_eq_abs]
    exact h
  have habs : |v i| = L⁻¹ := by
    calc |v i| = (|v i| * L) * L⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ length_pos.ne', mul_one]
         _ = _ := by rw [hu, one_mul]
  rcases le_or_gt 0 (v i) with h | h
  · rw [abs_of_nonneg h] at habs
    exact Or.inl (heq.trans (congrArg (fun c : ℝ ↦ c • axis) habs))
  · rw [abs_of_neg h] at habs
    right
    calc v = v i • axis := heq
         _ = -d := by rw [show v i = -L⁻¹ by linarith only [habs], neg_smul]

/-- The actual link at an interior point of a maximal edge consists of two distinct
opposite directions. Its angular components are exactly the singletons. -/
theorem bare_edge_link (s : K.Face) (hcard : s.val.card = 2)
    (hmax : ∀ t : K.Face, s.val ⊆ t.val → t = s)
    (ho : o.coord ∈ weights s.val) (hpos : ∀ i ∈ s.val, 0 < o.coord i) :
    ∃ u v : K.UnitDirection o, u ≠ v ∧ v.val = -u.val ∧
      (∀ w : K.UnitDirection o, w = u ∨ w = v) ∧
      (∀ x y : K.UnitDirection o, K.InSameAngularComponent x y ↔ x = y) ∧
      K.linkAngle u v = Real.pi := by
  classical
  obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨d, hd, hn, only⟩ := K.edge_unit_directions s hij hs ho hpos
  let u : K.UnitDirection o := ⟨d, s, hd⟩
  let v : K.UnitDirection o := ⟨-d, s, hn⟩
  have nonzero : evaluate (K.position s) d ≠ 0 :=
    norm_ne_zero_iff.mp (hd.unit_norm.trans_ne one_ne_zero)
  have different : u ≠ v := by
    intro h
    have he := congrArg (fun x : K.UnitDirection o ↦ evaluate (K.position s) x.val) h
    change evaluate (K.position s) d = evaluate (K.position s) (-d) at he
    rw [map_neg] at he
    have impossible := angle_self_neg_of_nonzero nonzero
    rw [← he, angle_self nonzero] at impossible
    exact Real.pi_ne_zero impossible.symm
  have allDirections (w : K.UnitDirection o) : w = u ∨ w = v := by
    obtain ⟨t, ht⟩ := w.property
    obtain rfl := K.eq_face_of_mem_relative_interior s hmax hpos t ht.center_mem
    exact (only w.val ht).imp Subtype.ext Subtype.ext
  have angle : K.faceAngle s u.val v.val = Real.pi := by
    change InnerProductGeometry.angle (evaluate _ d) (evaluate _ (-d)) = _
    rw [map_neg, angle_self_neg_of_nonzero nonzero]
  have short {x y : K.UnitDirection o} (t : K.Face) (hx : K.IsFaceUnitDirection o t x.val)
      (hθ : K.faceAngle t x.val y.val < Real.pi) : x = y := by
    have ht := K.eq_face_of_mem_relative_interior s hmax hpos t hx.center_mem
    subst t
    rcases allDirections x with rfl | rfl <;> rcases allDirections y with rfl | rfl
    · rfl
    · exact (angle.not_lt hθ).elim
    · have hflip : K.faceAngle s v.val u.val = K.faceAngle s u.val v.val := angle_comm _ _
      exact ((hflip.trans angle).not_lt hθ).elim
    · rfl
  have components (x y : K.UnitDirection o) : K.InSameAngularComponent x y ↔ x = y := by
    constructor
    · intro h
      induction h with
      | rel x y h => exact short h.choose h.choose_spec.1 h.choose_spec.2.2
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    · rintro rfl
      exact .refl _
  refine ⟨u, v, different, rfl, allDirections, components, ?_⟩
  exact K.linkAngle_eq_pi_of_no_short_string fun _ hl str ↦
    different ((components _ _).1 (str.inSameAngularComponent K hl))

open EVIPaper EVIPaper.PhysicalCone

/-- On a cone with two antipodal directions the signed radius is a global Euclidean coordinate. -/
theorem exists_two_ray_line_isometry {Γ : Type*} [MetricSpace Γ] (u v : Γ) (hne : u ≠ v)
    (huv : Real.pi ≤ dist u v) (hall : ∀ w, w = u ∨ w = v) :
    ∃ e : PhysicalCone Γ ≃ᵢ ℝ, e apex = 0 ∧ ∀ a : Ioi (0 : ℝ),
      e (positive (u, a)) = a.val ∧ e (positive (v, a)) = -a.val := by
  classical
  let f : PhysicalCone Γ → ℝ
    | ⟨.inl _⟩ => 0
    | ⟨.inr (w, a)⟩ => if w = u then a.val else -a.val
  have pos (a : Ioi (0 : ℝ)) : f (positive (u, a)) = a.val := ite_eq_left rfl
  have neg (a : Ioi (0 : ℝ)) : f (positive (v, a)) = -a.val := ite_eq_right hne.symm
  have abs_f (p : PhysicalCone Γ) : |f p| = radius p := by
    rcases p with ⟨_ | ⟨w, a⟩⟩
    · exact abs_zero
    · change |f (positive (w, a))| = a.val
      rcases hall w with rfl | rfl
      · rw [pos, abs_of_pos a.property]
      · rw [neg, abs_neg, abs_of_pos a.property]
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    rcases p with ⟨_ | ⟨w, a⟩⟩
    · change dist (0 : ℝ) (f q) = dist apex q
      simpa only [Real.dist_eq, zero_sub, abs_neg, dist_apex_left] using abs_f q
    rcases q with ⟨_ | ⟨z, b⟩⟩
    · change dist (f (positive (w, a))) (0 : ℝ) = dist (positive (w, a)) apex
      simpa only [Real.dist_eq, sub_zero, dist_apex_right] using abs_f (positive (w, a))
    change dist (f (positive (w, a))) (f (positive (z, b))) =
      dist (positive (w, a)) (positive (z, b))
    rcases hall w with rfl | rfl <;> rcases hall z with rfl | rfl
    · rw [Real.dist_eq, pos, pos, dist_positive_same_base]
    · rw [Real.dist_eq, pos, neg, dist_positive_of_pi_le _ _ huv, sub_neg_eq_add,
        abs_of_pos (add_pos a.property b.property)]
    · rw [dist_comm, dist_comm (positive (_, a)) (positive (_, b)), Real.dist_eq, neg, pos,
        dist_positive_of_pi_le _ _ huv, sub_neg_eq_add, abs_of_pos (add_pos b.property a.property)]
    · rw [Real.dist_eq, neg, neg, dist_positive_same_base, neg_sub_neg, abs_sub_comm]
  have onto : Function.Surjective f := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact ⟨positive (v, ⟨-t, neg_pos.mpr ht⟩), (neg _).trans (neg_neg t)⟩
    · exact ⟨apex, rfl⟩
    · exact ⟨positive (u, ⟨t, ht⟩), pos _⟩
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective, onto⟩, iso⟩, rfl, fun a ↦ ⟨pos a, neg a⟩⟩

/-- At each relative-interior point of a bare edge, a whole centered intrinsic ball
is isometric to the open interval of the same radius about zero in the real line. -/
theorem exists_bare_edge_interval_chart (s : K.Face) (hcard : s.val.card = 2)
    (hmax : ∀ t : K.Face, s.val ⊆ t.val → t = s)
    (ho : o.coord ∈ weights s.val) (hpos : ∀ i ∈ s.val, 0 < o.coord i) :
    ∃ (r : ℝ) (hr : 0 < r), ∃ e : Metric.ball o (12*r) ≃ᵢ Metric.ball (0 : ℝ) (12*r),
      (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = 0 := by
  obtain ⟨u, v, hne, _, hall, _, angle⟩ := K.bare_edge_link s hcard hmax ho hpos
  obtain ⟨f, hzero, _⟩ := exists_two_ray_line_isometry
    (⟨u⟩ : K.AngularLink o) ⟨v⟩ (fun h ↦ hne (congrArg AngularLink.direction h)) angle.ge
    (fun w ↦ (hall w.direction).imp AngularLink.ext AngularLink.ext)
  obtain ⟨r, hr, e, he⟩ := K.exists_intrinsic_cone_chart o
  let g (p : Metric.ball o (12*r)) : Metric.ball (0 : ℝ) (12*r) :=
    ⟨f (e p).val, by simpa only [← hzero, Metric.mem_ball, f.dist_eq] using (e p).property⟩
  have iso : Isometry g := Isometry.of_dist_eq fun p q ↦
    (f.dist_eq (e p).val (e q).val).trans (e.dist_eq p q)
  have onto : Function.Surjective g := by
    intro z
    let y : Metric.ball (apex : PhysicalCone (K.AngularLink o)) (12*r) :=
      ⟨f.symm z.val, by
        change dist (f.symm z.val) apex < 12*r
        rw [← f.dist_eq, f.apply_symm_apply, hzero]
        exact z.property⟩
    refine ⟨e.symm y, Subtype.ext ?_⟩
    change f (e (e.symm y)).val = z.val
    rw [e.apply_symm_apply]
    exact f.apply_symm_apply _
  exact ⟨r, hr, ⟨Equiv.ofBijective g ⟨iso.injective, onto⟩, iso⟩, (congrArg f he).trans hzero⟩

end CurvatureSign.FiniteEuclideanComplex
