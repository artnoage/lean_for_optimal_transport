module

public import CurvatureSign.Complexes.SimplicialFaceArc

/-!
# The angular sectors of a triangle at an arbitrary center

Take rays from the center to the triangle vertices. The two rays opposite a vertex
of positive center weight bound a short sector. Minimizing the ratio of a directional
coordinate to the corresponding positive center weight selects a sector containing
the given feasible direction.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EuclideanFace InnerProductGeometry

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point} {s : K.Face}

/-- Length in the face of the straight vector from the center to its vertex. -/
noncomputable def vertexRayLength (s : K.Face) (o : K.Point) (i : V) : ℝ :=
  ‖evaluate (K.position s) (vertexWeights i - o.coord)‖

/-- Barycentric unit direction toward a vertex different from the center. -/
noncomputable def vertexRay (s : K.Face) (o : K.Point) (i : V) : V → ℝ :=
  (K.vertexRayLength s o i)⁻¹ • (vertexWeights i - o.coord)

theorem vertexRayLength_pos {i : V} (hi : i ∈ s.val) (ho : o.coord ∈ weights s.val)
    (hne : o.coord ≠ vertexWeights i) : 0 < K.vertexRayLength s o i := by
  apply norm_pos_iff.mpr
  intro h
  have eq := K.eq_of_tangent_evaluate_eq s (sub_mem_directions (vertexWeights_mem hi) ho)
    (directions s.val).zero_mem (h.trans (map_zero _).symm)
  exact hne (sub_eq_zero.mp eq).symm

theorem vertexRay_isFaceUnitDirection {i : V} (hi : i ∈ s.val) (ho : o.coord ∈ weights s.val)
    (hne : o.coord ≠ vertexWeights i) : K.IsFaceUnitDirection o s (K.vertexRay s o i) := by
  let L := K.vertexRayLength s o i
  have hL : 0 < L := K.vertexRayLength_pos hi ho hne
  refine ⟨ho, (directions s.val).smul_mem _ (sub_mem_directions (vertexWeights_mem hi) ho),
    fun k hk ↦ ?_, ?_⟩
  · change 0 ≤ L⁻¹ * (vertexWeights i k - o.coord k)
    rw [hk, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hL.le) ((vertexWeights_mem hi).1 k)
  · change ‖evaluate (K.position s) (L⁻¹ • (vertexWeights i-o.coord))‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    exact inv_mul_cancel₀ hL.ne'

/-- The vertex ray has a single normalization whenever two incident faces contain the vertex. -/
theorem vertexRay_eq_on_inter (s t : K.Face) {i : V} (his : i ∈ s.val) (hit : i ∈ t.val)
    (hos : o.coord ∈ weights s.val) (hot : o.coord ∈ weights t.val) :
    K.vertexRay s o i = K.vertexRay t o i := by
  let p := K.facePoint s ⟨vertexWeights i, vertexWeights_mem his⟩
  have H := K.faceLength_eq_on_inter s t (x := p) (y := o) (vertexWeights_mem his) (vertexWeights_mem hit) hos hot
  change dist (evaluate (K.position s) (vertexWeights i)) (evaluate (K.position s) o.coord) =
    dist (evaluate (K.position t) (vertexWeights i)) (evaluate (K.position t) o.coord) at H
  have eq : K.vertexRayLength s o i = K.vertexRayLength t o i := by
    simpa only [vertexRayLength, map_sub, ← dist_eq_norm] using H
  rw [vertexRay, vertexRay, eq]

private theorem center_ne_vertex_of_other_pos {i k : V} (hi : k ≠ i) (hk : 0 < o.coord k) :
    o.coord ≠ vertexWeights i := by
  intro eq
  have z : o.coord k = 0 := by rw [eq]; simp [vertexWeights, hi]
  exact hk.ne' z

/-- If a third vertex has positive center weight, the rays to the first two
vertices span a genuine sector, with angle strictly between zero and π. -/
theorem vertexRay_sector_angle {k i j : V} (hi : i ∈ s.val) (hj : j ∈ s.val)
    (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) (ho : o.coord ∈ weights s.val) (hk : 0 < o.coord k) :
    K.faceAngle s (K.vertexRay s o i) (K.vertexRay s o j) ∈ Ioo 0 π := by
  classical
  have ni := center_ne_vertex_of_other_pos K hki hk
  have nj := center_ne_vertex_of_other_pos K hkj hk
  have ui := K.vertexRay_isFaceUnitDirection hi ho ni
  have uj := K.vertexRay_isFaceUnitDirection hj ho nj
  let A := evaluate (K.position s)
  let a := (K.vertexRayLength s o i)⁻¹
  let b := (K.vertexRayLength s o j)⁻¹
  have ha : 0 < a := inv_pos.mpr (K.vertexRayLength_pos hi ho ni)
  have hb : 0 < b := inv_pos.mpr (K.vertexRayLength_pos hj ho nj)
  have ik : K.vertexRay s o i k = a * (-o.coord k) := by simp [vertexRay, a, vertexWeights, hki]
  have jk : K.vertexRay s o j k = b * (-o.coord k) := by simp [vertexRay, b, vertexWeights, hkj]
  constructor
  · apply (angle_nonneg _ _).lt_of_ne
    intro hz
    have e := K.eq_of_tangent_evaluate_eq s ui.tangent uj.tangent
      (eq_of_angle_eq_zero_of_norm_eq hz.symm (ui.unit_norm.trans uj.unit_norm.symm))
    have ek := congrFun e k
    rw [ik, jk] at ek
    have ab : a = b := mul_right_cancel₀ (neg_ne_zero.mpr hk.ne') ek
    have ei := congrFun e i
    change a * (vertexWeights i i-o.coord i) = b * (vertexWeights j i-o.coord i) at ei
    simp only [vertexWeights, Pi.single_eq_same, Pi.single_eq_of_ne hij, zero_sub, ← ab] at ei
    have bad := mul_left_cancel₀ ha.ne' ei
    linarith
  · apply (angle_le_pi _ _).lt_of_ne
    intro hπ
    have e := K.neg_of_antipodal_face_directions s ui uj hπ
    have ek := congrFun e k
    rw [Pi.neg_apply, ik, jk] at ek
    have ai := mul_neg_of_pos_of_neg ha (neg_neg_of_pos hk)
    have bj := mul_neg_of_pos_of_neg hb (neg_neg_of_pos hk)
    linarith only [ek,ai,bj]

/-- Subtracting the smallest ratio to a positive center weight makes every
coordinate nonnegative and eliminates one vertex of the simplex. -/
theorem exists_min_ratio_coordinates {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w) :
    ∃ k ∈ s.val, 0 < o.coord k ∧ ∃ m : ℝ, w k = m * o.coord k ∧
      ∀ i, 0 ≤ w i - m * o.coord i := by
  classical
  let P := s.val.filter (fun i ↦ 0 < o.coord i)
  have nonempty : P.Nonempty := by
    have pos : 0 < ∑ j, o.coord j := hw.center_mem.2.1 ▸ zero_lt_one
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ ↦ hw.center_mem.1 j)).mp pos
    have mem : i ∈ s.val := by_contra fun h ↦ hi.ne' (hw.center_mem.2.2 i h)
    exact ⟨i, Finset.mem_filter.mpr ⟨mem,hi⟩⟩
  obtain ⟨k, hk, low⟩ := P.exists_min_image (fun i ↦ w i / o.coord i) nonempty
  have hk' := Finset.mem_filter.mp hk
  let m := w k / o.coord k
  refine ⟨k, hk'.1, hk'.2, m, (div_mul_cancel₀ _ hk'.2.ne').symm, fun i ↦ ?_⟩
  rcases (hw.center_mem.1 i).eq_or_lt with hz | hi
  · rw [← hz, mul_zero, sub_zero]
    exact hw.inward i hz.symm
  · have mem : i ∈ s.val := by_contra fun h ↦ hi.ne' (hw.center_mem.2.2 i h)
    exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (low i (Finset.mem_filter.mpr ⟨mem,hi⟩)))

/-- Every inward direction is a nonnegative combination of the displacements to
the vertices left after dropping one vertex of positive center weight. -/
theorem exists_nonneg_vertex_expansion [DecidableEq V] {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w) :
    ∃ k ∈ s.val, 0 < o.coord k ∧ ∃ c : V → ℝ, (∀ i, 0 ≤ c i) ∧
      w = ∑ i ∈ s.val.erase k, c i • (vertexWeights i-o.coord) := by
  obtain ⟨k,hks,hk,m,hk0,nonneg⟩ := K.exists_min_ratio_coordinates hw
  let c (i : V) := w i - m * o.coord i
  let E := s.val.erase k
  have vanish (i : V) (hi : i ∉ E) : c i = 0 := by
    rcases eq_or_ne i k with rfl | hik
    · exact sub_eq_zero.mpr hk0
    · have h : i ∉ s.val := fun hm ↦ hi (Finset.mem_erase.mpr ⟨hik,hm⟩)
      simp [c,hw.tangent.2 i h,hw.center_mem.2.2 i h]
  have sum : ∑ i ∈ E, c i = -m := calc
    _ = ∑ i, c i := Finset.sum_subset (Finset.subset_univ E) (fun i _ hi ↦ vanish i hi)
    _ = _ := by simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum,
                  hw.tangent.1, hw.center_mem.2.1, mul_one, zero_sub]
  have dirs : (∑ i ∈ E, c i • vertexWeights i) = c := by
    funext l
    rw [Finset.sum_apply, Finset.sum_eq_single l]
    · simp [vertexWeights]
    · intro i _ hil
      simp [vertexWeights, hil.symm]
    · intro hl
      simp [vanish l hl]
  refine ⟨k,hks,hk,c,nonneg,?_⟩
  calc w = c + m • o.coord := funext (fun l ↦ (sub_add_cancel (w l) (m*o.coord l)).symm)
       _ = (∑ i ∈ E, c i • vertexWeights i) - (∑ i ∈ E, c i) • o.coord := by
         rw [sum, dirs, neg_smul, sub_neg_eq_add]
       _ = _ := by simp only [E, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

/-- Every inward unit direction of a triangle belongs to one of the sectors spanned
by the two rays opposite a vertex with positive center weight. -/
theorem triangle_sector_cover [DecidableEq V] (s : K.Face) (hcard : s.val.card = 3)
    {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w) :
    ∃ k i j : V, k ≠ i ∧ k ≠ j ∧ i ≠ j ∧ s.val = {k,i,j} ∧ 0 < o.coord k ∧
      ∃ t ∈ Icc 0 (K.faceAngle s (K.vertexRay s o i) (K.vertexRay s o j)),
        K.faceArcVector s (K.vertexRay s o i) (K.vertexRay s o j) t = w := by
  obtain ⟨k,hks,hk,c,nonneg,expansion⟩ := K.exists_nonneg_vertex_expansion hw
  have card : (s.val.erase k).card = 2 := by rw [Finset.card_erase_of_mem hks, hcard]
  obtain ⟨i,j,hij,pair⟩ := Finset.card_eq_two.mp card
  have memi : i ∈ s.val.erase k := by rw [pair]; simp
  have memj : j ∈ s.val.erase k := by rw [pair]; simp
  obtain ⟨hik,hi⟩ := Finset.mem_erase.mp memi
  obtain ⟨hjk,hj⟩ := Finset.mem_erase.mp memj
  have face : s.val = {k,i,j} := by rw [← pair, Finset.insert_erase hks]
  have raw : w = c i • (vertexWeights i-o.coord) + c j • (vertexWeights j-o.coord) := by
    simpa only [pair, Finset.sum_insert (Finset.notMem_singleton.mpr hij), Finset.sum_singleton] using expansion
  have ni := center_ne_vertex_of_other_pos K hik.symm hk
  have nj := center_ne_vertex_of_other_pos K hjk.symm hk
  have Li := K.vertexRayLength_pos hi hw.center_mem ni
  have Lj := K.vertexRayLength_pos hj hw.center_mem nj
  have normrep : w = (c i * K.vertexRayLength s o i) • K.vertexRay s o i +
      (c j * K.vertexRayLength s o j) • K.vertexRay s o j := by
    simpa only [vertexRay, smul_smul, mul_assoc, mul_inv_cancel₀ Li.ne', mul_inv_cancel₀ Lj.ne', mul_one] using raw
  have hθ := K.vertexRay_sector_angle hi hj hik.symm hjk.symm hij hw.center_mem hk
  obtain ⟨ht,repr⟩ := K.faceArcVector_eq_of_nonneg_combination
    (K.vertexRay_isFaceUnitDirection hi hw.center_mem ni) (K.vertexRay_isFaceUnitDirection hj hw.center_mem nj)
    hw hθ (mul_nonneg (nonneg i) Li.le) (mul_nonneg (nonneg j) Lj.le) normrep
  exact ⟨k,i,j,hik.symm,hjk.symm,hij,face,hk,_,ht,repr⟩

/-- A face admitting a unit direction has at least two vertices. -/
theorem card_ge_two_of_faceUnitDirection (s : K.Face) {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w) :
    2 ≤ s.val.card := by
  classical
  by_contra! h
  obtain ⟨k,hks,_,c,_,expansion⟩ := K.exists_nonneg_vertex_expansion hw
  have hc := Finset.card_erase_of_mem hks
  have empty : s.val.erase k = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [empty, Finset.sum_empty] at expansion
  simpa only [expansion, map_zero, norm_zero, zero_ne_one] using hw.unit_norm

/-- In a two-vertex simplex every inward unit direction is the normalized ray to
one of its vertices. This includes a center at an endpoint. -/
theorem edge_direction_to_vertex (s : K.Face) (hcard : s.val.card = 2)
    {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w) :
    ∃ i ∈ s.val, o.coord ≠ vertexWeights i ∧ w = K.vertexRay s o i := by
  classical
  obtain ⟨k,hks,hk,c,nonneg,expansion⟩ := K.exists_nonneg_vertex_expansion hw
  have card : (s.val.erase k).card = 1 := by rw [Finset.card_erase_of_mem hks, hcard]
  obtain ⟨i,pair⟩ := Finset.card_eq_one.mp card
  obtain ⟨hik,hi⟩ := Finset.mem_erase.mp (show i ∈ s.val.erase k by rw [pair]; simp)
  have ni := center_ne_vertex_of_other_pos K hik.symm hk
  have L := K.vertexRayLength_pos hi hw.center_mem ni
  have unit := (K.vertexRay_isFaceUnitDirection hi hw.center_mem ni).unit_norm
  have repr : w = (c i * K.vertexRayLength s o i) • K.vertexRay s o i := by
    simpa only [pair, Finset.sum_singleton, vertexRay, smul_smul, mul_assoc,
      mul_inv_cancel₀ L.ne', mul_one] using expansion
  have norm := hw.unit_norm
  rw [repr, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nonneg i) L.le), unit, mul_one] at norm
  exact ⟨i,hi,ni,by rwa [norm, one_smul] at repr⟩

end CurvatureSign.FiniteEuclideanComplex

