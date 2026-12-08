module

public import CurvatureSign.Complexes.SimplicialBareEdge

/-!
# Resolving antipodal angular steps inside a triangle

Project a vector pointing to a vertex off the line of an antipodal pair onto the
perpendicular line. Subtracting the tangential component preserves inwardness
because both signs of the original direction are feasible.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace InnerProductGeometry
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- A placed nondegenerate face detects equality of every pair of barycentric tangent vectors. -/
theorem eq_of_tangent_evaluate_eq (s : K.Face) {u v : V → ℝ}
    (hu : u ∈ directions s.val) (hv : v ∈ directions s.val)
    (h : evaluate (K.position s) u = evaluate (K.position s) v) : u = v := by
  obtain ⟨C, bound⟩ := direction_norm_bound s.val (K.position s) (K.independent s)
  have hn := bound (u-v) ((directions s.val).sub_mem hu hv)
  rw [map_sub, h, sub_self, norm_zero, mul_zero] at hn
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)

/-- For unit directions of a common face an angle of π means opposite global vectors. -/
theorem neg_of_antipodal_face_directions (s : K.Face) {u v : V → ℝ}
    (hu : K.IsFaceUnitDirection o s u) (hv : K.IsFaceUnitDirection o s v)
    (hπ : K.faceAngle s u v = Real.pi) : v = -u := by
  obtain ⟨_, c, hc, heq⟩ := angle_eq_pi_iff.mp hπ
  have hn := congrArg norm heq
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc, hu.unit_norm, hv.unit_norm, mul_one] at hn
  apply K.eq_of_tangent_evaluate_eq s hv.tangent ((directions s.val).neg_mem hu.tangent)
  rw [map_neg, heq, show c = -1 by linarith only [hn], neg_one_smul]

/-- At least one vertex of a nondegenerate triangle is off any prescribed line through a point. -/
theorem triangle_vertex_off_line (s : K.Face) (hs : s.val.card = 3)
    (x u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    ∃ i ∈ s.val, K.position s i - x ∉ Submodule.span ℝ {u} := by
  classical
  by_contra! h
  let L := Submodule.span ℝ {u}
  let p (i : s.val) := K.position s i
  have sub : vectorSpan ℝ (range p) ≤ L := by
    apply Submodule.span_le.2
    rintro z ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change p i - p j ∈ L
    rw [show p i - p j = (p i - x) - (p j - x) by abel]
    exact L.sub_mem (h _ i.property) (h _ j.property)
  have dim := (K.independent s).finrank_vectorSpan (n := 2)
    (show Fintype.card s.val = 2+1 by simpa only [Fintype.card_coe] using hs)
  have hle := Submodule.finrank_mono sub
  change Module.finrank ℝ (vectorSpan ℝ (range p)) ≤ Module.finrank ℝ (Submodule.span ℝ {u}) at hle
  rw [show Module.finrank ℝ (vectorSpan ℝ (range p)) = 2 from dim, finrank_span_singleton hu] at hle
  omega

/-- An angle-π step inside a triangle splits into two exact right angles of inward unit
directions of that same triangle, including at a relative-interior point of one of its edges. -/
theorem triangle_antipodal_right_angles (s : K.Face) (hs : s.val.card = 3)
    {u v : V → ℝ} (hu : K.IsFaceUnitDirection o s u) (hv : K.IsFaceUnitDirection o s v)
    (hπ : K.faceAngle s u v = Real.pi) :
    ∃ w : V → ℝ, K.IsFaceUnitDirection o s w ∧
      K.faceAngle s u w = Real.pi/2 ∧ K.faceAngle s w v = Real.pi/2 := by
  let A := evaluate (K.position s)
  have hU : A u ≠ 0 := norm_ne_zero_iff.mp (hu.unit_norm.trans_ne one_ne_zero)
  have hvneg := K.neg_of_antipodal_face_directions s hu hv hπ
  obtain ⟨i, hi, hoff⟩ := K.triangle_vertex_off_line s hs (A o.coord) (A u) hU
  let z := vertexWeights i - o.coord
  have hz : z ∈ directions s.val := sub_mem_directions (vertexWeights_mem hi) hu.center_mem
  have Az : A z = K.position s i - A o.coord := by
    change evaluate _ (vertexWeights i - o.coord) = _
    rw [map_sub, evaluate_vertexWeights]
  let c := inner ℝ (A u) (A z)
  let w := z - c • u
  have hw : w ∈ directions s.val := (directions s.val).sub_mem hz ((directions s.val).smul_mem _ hu.tangent)
  have Aw : A w = A z - c • A u := by simp only [w, map_sub, map_smul]
  have hwpos : 0 < ‖A w‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [Aw, sub_eq_zero] at h
    exact hoff (Az ▸ h ▸ (Submodule.smul_mem (Submodule.span ℝ {A u}) c
      (Submodule.mem_span_singleton_self (A u))))
  have orth : inner ℝ (A u) (A w) = 0 := by
    rw [Aw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖A u‖ = 1 from hu.unit_norm, one_pow, mul_one]
    exact sub_self _
  let n := ‖A w‖⁻¹ • w
  have An : A n = ‖A w‖⁻¹ • A w := map_smul _ _ _
  have hn : K.IsFaceUnitDirection o s n := by
    refine ⟨hu.center_mem, (directions s.val).smul_mem _ hw, ?_, ?_⟩
    · intro k hk
      have hk₁ := hu.inward k hk
      have hk₂ := hv.inward k hk
      rw [hvneg, Pi.neg_apply] at hk₂
      have zero : u k = 0 := le_antisymm (neg_nonneg.mp hk₂) hk₁
      change 0 ≤ ‖A w‖⁻¹ * (vertexWeights i k - o.coord k - c * u k)
      rw [hk, zero, mul_zero, sub_zero, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((vertexWeights_mem hi).1 k)
    · change ‖A n‖ = 1
      rw [An, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwpos), inv_mul_cancel₀ hwpos.ne']
  have half : K.faceAngle s u n = Real.pi/2 := by
    apply (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
    change inner ℝ (A u) (A n) = 0
    rw [An, real_inner_smul_right, orth, mul_zero]
  refine ⟨n, hn, half, ?_⟩
  have sum := angle_add_angle_eq_pi_of_angle_eq_pi (A n) hπ
  change angle (A u) (A n) + angle (A v) (A n) = Real.pi at sum
  change angle (A n) (A v) = Real.pi/2
  rw [angle_comm]
  linarith only [sum, show angle (A u) (A n) = Real.pi/2 from half]

/-- A relative-interior point of an edge contained in no larger simplex. -/
def IsBareEdgeInterior (o : K.Point) : Prop :=
  ∃ s : K.Face, s.val.card = 2 ∧ (∀ t : K.Face, s.val ⊆ t.val → t = s) ∧
    o.coord ∈ weights s.val ∧ ∀ i ∈ s.val, 0 < o.coord i

/-- Antipodal feasible directions require at least two strictly positive center weights.
In particular, a corner of a single triangle has no antipodal cofacial step. -/
theorem antipodal_support_pair (s : K.Face) {u v : V → ℝ}
    (hu : K.IsFaceUnitDirection o s u) (hv : K.IsFaceUnitDirection o s v)
    (hπ : K.faceAngle s u v = Real.pi) :
    ∃ i ∈ s.val, ∃ j ∈ s.val, i ≠ j ∧ 0 < o.coord i ∧ 0 < o.coord j := by
  classical
  have hn := K.neg_of_antipodal_face_directions s hu hv hπ
  have has : ∃ i, u i ≠ 0 := by
    by_contra! h
    have hz : u = 0 := funext h
    simpa [hz] using hu.unit_norm
  obtain ⟨i, hi⟩ := has
  have another : ∃ j, j ≠ i ∧ u j ≠ 0 := by
    by_contra! h
    have eq : ∑ j, u j = u i := Finset.sum_eq_single i (fun j _ hj ↦ h j hj) (by simp)
    exact hi (eq.symm.trans hu.tangent.1)
  obtain ⟨j, hji, hj⟩ := another
  have member {k} (hk : u k ≠ 0) : k ∈ s.val :=
    by_contra fun hout ↦ hk (hu.tangent.2 k hout)
  have weight_pos {k} (hk : u k ≠ 0) : 0 < o.coord k := by
    apply (hu.center_mem.1 k).lt_of_ne'
    intro hz
    have hpos := hu.inward k hz
    have hneg := hv.inward k hz
    rw [hn, Pi.neg_apply] at hneg
    exact hk (le_antisymm (neg_nonneg.mp hneg) hpos)
  exact ⟨i, member hi, j, member hj, hji.symm, weight_pos hi, weight_pos hj⟩

/-- At every center other than a bare-edge interior, an antipodal cofacial step
is supported in a triangle, possibly after passing to a coface of the given edge. -/
theorem triangle_coface_of_antipodal (hbare : ¬ K.IsBareEdgeInterior o) (s : K.Face)
    {u v : V → ℝ} (hu : K.IsFaceUnitDirection o s u) (hv : K.IsFaceUnitDirection o s v)
    (hπ : K.faceAngle s u v = Real.pi) : ∃ t : K.Face, t.val.card = 3 ∧ s.val ⊆ t.val := by
  classical
  by_cases hcard : s.val.card = 3
  · exact ⟨s, hcard, fun _ h ↦ h⟩
  have bound := K.card_le s.val s.property
  obtain ⟨i, hi, j, hj, hij, hip, hjp⟩ := K.antipodal_support_pair s hu hv hπ
  have sub : ({i, j} : Finset V) ⊆ s.val := Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  have pairCard : ({i, j} : Finset V).card = 2 := by simp [hij]
  have pair := Finset.eq_of_subset_of_card_le sub (by omega)
  have edge : s.val.card = 2 := by rw [← pair, pairCard]
  have extension : ∃ t : K.Face, s.val ⊆ t.val ∧ t ≠ s := by
    by_contra! h
    apply hbare
    refine ⟨s, edge, h, hu.center_mem, ?_⟩
    intro k hk
    rw [← pair, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hip
    · exact hjp
  obtain ⟨t, hst, hts⟩ := extension
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hst, fun h ↦ hts (Subtype.ext h.symm)⟩)
  have upper := K.card_le t.val t.property
  exact ⟨t, by omega, hst⟩

/-- Away from bare-edge interiors, every single cofacial step is representable by
short-arc steps with exactly its original length, including at the π cutoff. -/
theorem cofacial_arcString (hbare : ¬ K.IsBareEdgeInterior o) (s : K.Face)
    {u v : K.UnitDirection o} (hu : K.IsFaceUnitDirection o s u.val)
    (hv : K.IsFaceUnitDirection o s v.val) :
    K.AngularArcString o u v (K.faceAngle s u.val v.val) := by
  rcases (angle_le_pi (evaluate (K.position s) u.val) (evaluate (K.position s) v.val)).lt_or_eq
      with short | angle
  · exact AngularArcString.single K s hu hv short
  change K.faceAngle s u.val v.val = Real.pi at angle
  obtain ⟨t, ht, hst⟩ := K.triangle_coface_of_antipodal hbare s hu hv angle
  have oIn : o.coord ∈ weights t.val :=
    ⟨hu.center_mem.1, hu.center_mem.2.1, fun i hn ↦ hu.center_mem.2.2 i (fun hi ↦ hn (hst hi))⟩
  have inc : directions s.val ≤ directions t.val := fun x hx ↦
    ⟨hx.1, fun i hn ↦ hx.2 i (fun hi ↦ hn (hst hi))⟩
  have ut := hu.on_shared_face K oIn (inc hu.tangent)
  have vt := hv.on_shared_face K oIn (inc hv.tangent)
  have transferred := K.face_angle_eq_on_inter hu hv oIn (inc hu.tangent) (inc hv.tangent)
  change K.faceAngle s u.val v.val = K.faceAngle t u.val v.val at transferred
  obtain ⟨w, hw, hleft, hright⟩ :=
    K.triangle_antipodal_right_angles t ht ut vt (transferred.symm.trans angle)
  let m : K.UnitDirection o := ⟨w, t, hw⟩
  have half : Real.pi/2 < Real.pi := half_lt_self Real.pi_pos
  have left := AngularArcString.single K (u := u) (v := m) t ut hw (hleft.trans_lt half)
  have right := AngularArcString.single K (u := m) (v := v) t hw vt (hright.trans_lt half)
  have joined := left.append K right
  change K.AngularArcString o u v (K.faceAngle t u.val w + K.faceAngle t w v.val) at joined
  rwa [hleft, hright, add_halves, ← angle] at joined

/-- In a non-bare link center all angular strings have short-arc representatives of
the same length, without an upper bound on the total. -/
theorem angularString_iff_arcString_of_not_bare (hbare : ¬ K.IsBareEdgeInterior o)
    {u v : K.UnitDirection o} {l : ℝ} :
    K.AngularString o u v l ↔ K.AngularArcString o u v l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.toAngularString K⟩
  induction h with
  | nil u => exact .nil u
  | cons s hu hv tail ih => exact (K.cofacial_arcString hbare s hu hv).append K ih

/-- Consequently the full component distance is the infimum of unrestricted cofacial
string lengths when the center is not in the relative interior of a bare edge. -/
theorem componentDist_eq_sInf_angularString (hbare : ¬ K.IsBareEdgeInterior o)
    {u₀ : K.UnitDirection o} (x y : K.AngularComponent u₀) :
    K.componentDist x y = sInf {l | K.AngularString o x.direction y.direction l} := by
  unfold componentDist
  congr 1
  exact Set.ext fun _ ↦ (K.angularString_iff_arcString_of_not_bare hbare).symm

end CurvatureSign.FiniteEuclideanComplex
