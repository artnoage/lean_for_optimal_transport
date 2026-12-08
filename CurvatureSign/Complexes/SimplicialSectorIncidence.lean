module

public import CurvatureSign.Complexes.SimplicialTriangleSectors

/-!
# Incidence of triangle sectors in a simplicial link

The open sector opposite a positive barycentric weight determines its supporting
triangle and its omitted vertex. Vertex directions are the common endpoints.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- A triangle and a positive-weight vertex label determine a sector, independently of
the order in which the other two vertices are named. -/
@[ext] structure TriangleSector (o : K.Point) where
  face : K.Face
  omitted : V
  triangle : face.val.card = 3
  center_mem : o.coord ∈ weights face.val
  positive : 0 < o.coord omitted

instance triangleSectorFinite (o : K.Point) : Finite (K.TriangleSector o) :=
  Finite.of_injective (fun d : K.TriangleSector o ↦ (d.face,d.omitted))
    (fun _ _ h ↦ TriangleSector.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- The nonzero vertex directions of all incident faces. -/
def IsLinkVertex (w : K.UnitDirection o) : Prop :=
  ∃ (s : K.Face) (i : V), i ∈ s.val ∧ o.coord ∈ weights s.val ∧
    o.coord ≠ vertexWeights i ∧ w.val = K.vertexRay s o i

/-- Only finitely many link vertices occur at each center. -/
theorem finite_linkVertexDirections (o : K.Point) : {w : K.UnitDirection o | K.IsLinkVertex w}.Finite := by
  let f (p : K.Face × V) := K.vertexRay p.1 o p.2
  have fin : (range f).Finite := finite_range f
  apply (fin.preimage (f := fun w : K.UnitDirection o ↦ w.val) Subtype.val_injective.injOn).subset
  rintro w ⟨s,i,_,_,_,hw⟩
  exact ⟨(s,i),hw.symm⟩

namespace TriangleSector

variable {K}

/-- The two remaining vertices exist as an unordered pair of distinct labels. -/
theorem exists_pair (D : K.TriangleSector o) [DecidableEq V] :
    ∃ p : V × V, p.1 ≠ p.2 ∧ D.face.val.erase D.omitted = {p.1,p.2} := by
  have hk : D.omitted ∈ D.face.val := by_contra fun h ↦ D.positive.ne' (D.center_mem.2.2 _ h)
  have hc : (D.face.val.erase D.omitted).card = 2 := by rw [Finset.card_erase_of_mem hk, D.triangle]
  obtain ⟨i,j,h,eq⟩ := Finset.card_eq_two.mp hc
  exact ⟨(i,j),h,eq⟩

/-- An orientation of the sector, chosen once from the unordered pair. -/
noncomputable def ends (D : K.TriangleSector o) : V × V := by
  classical
  exact Classical.choose D.exists_pair

theorem ends_spec (D : K.TriangleSector o) [DecidableEq V] :
    D.ends.1 ≠ D.ends.2 ∧ D.face.val.erase D.omitted = {D.ends.1,D.ends.2} := by
  let eq : (inferInstance : DecidableEq V) = Classical.decEq V := Subsingleton.elim _ _
  cases eq
  classical
  exact Classical.choose_spec D.exists_pair

theorem ends_mem (D : K.TriangleSector o) :
    (D.ends.1 ≠ D.omitted ∧ D.ends.1 ∈ D.face.val) ∧ (D.ends.2 ≠ D.omitted ∧ D.ends.2 ∈ D.face.val) := by
  classical
  constructor
  · exact Finset.mem_erase.mp (D.ends_spec.2 ▸ Finset.mem_insert_self _ _)
  · exact Finset.mem_erase.mp (D.ends_spec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem face_eq (D : K.TriangleSector o) [DecidableEq V] :
    D.face.val = {D.omitted,D.ends.1,D.ends.2} := by
  have hk : D.omitted ∈ D.face.val := by_contra fun h ↦ D.positive.ne' (D.center_mem.2.2 _ h)
  rw [← D.ends_spec.2, Finset.insert_erase hk]

private theorem center_ne_end (D : K.TriangleSector o) {i : V} (hi : i ≠ D.omitted) :
    o.coord ≠ vertexWeights i := by
  intro eq
  have z : o.coord D.omitted = 0 := by rw [eq]; simp [vertexWeights,hi.symm]
  exact D.positive.ne' z

/-- The supporting face angle of the sector. -/
noncomputable def length (D : K.TriangleSector o) : ℝ :=
  K.faceAngle D.face (K.vertexRay D.face o D.ends.1) (K.vertexRay D.face o D.ends.2)

theorem length_mem (D : K.TriangleSector o) : D.length ∈ Ioo 0 π := by
  classical
  exact K.vertexRay_sector_angle D.ends_mem.1.2 D.ends_mem.2.2 D.ends_mem.1.1.symm
    D.ends_mem.2.1.symm D.ends_spec.1 D.center_mem D.positive

/-- Coordinates of the sector arc in their chosen orientation. -/
noncomputable def vector (D : K.TriangleSector o) (t : ℝ) : V → ℝ :=
  K.faceArcVector D.face (K.vertexRay D.face o D.ends.1) (K.vertexRay D.face o D.ends.2) t

theorem vector_unit (D : K.TriangleSector o) {t : ℝ} (ht : t ∈ Icc 0 D.length) :
    K.IsFaceUnitDirection o D.face (D.vector t) :=
  K.faceArcVector_isFaceUnitDirection
    (K.vertexRay_isFaceUnitDirection D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1))
    (K.vertexRay_isFaceUnitDirection D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1)) D.length_mem ht

theorem vector_ends (D : K.TriangleSector o) :
    D.vector 0 = K.vertexRay D.face o D.ends.1 ∧ D.vector D.length = K.vertexRay D.face o D.ends.2 :=
  K.faceArcVector_ends D.length_mem

/-- A point in the open sector is a strictly positive combination of both displacements. -/
theorem positive_expansion (D : K.TriangleSector o) {t : ℝ} (ht : t ∈ Ioo 0 D.length) :
    ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, 0 < b ∧ D.vector t =
      a • (vertexWeights D.ends.1-o.coord) + b • (vertexWeights D.ends.2-o.coord) := by
  have hθ := D.length_mem
  have den := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have a := div_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2)
    (show D.length-t < π by linarith [ht.1,hθ.2])) den
  have b := div_pos (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hθ.2)) den
  have di := K.vertexRayLength_pos D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1)
  have dj := K.vertexRayLength_pos D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1)
  refine ⟨(sin (D.length-t)/sin D.length) * (K.vertexRayLength D.face o D.ends.1)⁻¹,
    mul_pos a (inv_pos.mpr di), (sin t/sin D.length) * (K.vertexRayLength D.face o D.ends.2)⁻¹,
    mul_pos b (inv_pos.mpr dj), ?_⟩
  simp only [vector, faceArcVector, length, vertexRay, smul_smul]

/-- An interior sector direction, together with the center, belongs to exactly one face. -/
theorem face_eq_of_interior (D : K.TriangleSector o) {t : ℝ} (ht : t ∈ Ioo 0 D.length)
    {F : K.Face} (hw : K.IsFaceUnitDirection o F (D.vector t)) : D.face = F := by
  classical
  obtain ⟨a,ha,b,hb,e⟩ := D.positive_expansion ht
  have endsNe := D.ends_spec.1
  have first : D.ends.1 ∈ F.val := by
    by_contra outside
    have H := congrFun e D.ends.1
    simp [vertexWeights, endsNe, hw.center_mem.2.2 _ outside, hw.tangent.2 _ outside] at H
    exact ha.ne' H.symm
  have second : D.ends.2 ∈ F.val := by
    by_contra outside
    have H := congrFun e D.ends.2
    simp [vertexWeights, endsNe.symm, hw.center_mem.2.2 _ outside, hw.tangent.2 _ outside] at H
    exact hb.ne' H.symm
  have k : D.omitted ∈ F.val := by_contra fun h ↦ D.positive.ne' (hw.center_mem.2.2 _ h)
  have incl : D.face.val ⊆ F.val := by
    rw [D.face_eq]
    exact Finset.insert_subset_iff.mpr ⟨k,Finset.insert_subset_iff.mpr ⟨first,Finset.singleton_subset_iff.mpr second⟩⟩
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le incl (D.triangle ▸ K.card_le F.val F.property)

/-- The omitted vertex is recovered from an interior direction as the unique minimizer
of the directional-coordinate to positive-center-weight ratio. -/
theorem ratio_strict (D : K.TriangleSector o) {t : ℝ} (ht : t ∈ Ioo 0 D.length)
    {l : V} (hne : l ≠ D.omitted) (hl : 0 < o.coord l) :
    D.vector t D.omitted / o.coord D.omitted < D.vector t l / o.coord l := by
  classical
  obtain ⟨a,ha,b,hb,e⟩ := D.positive_expansion ht
  have endsNe := D.ends_spec.1
  have coord (p : V) : D.vector t p =
      a * (vertexWeights D.ends.1 p - o.coord p) + b * (vertexWeights D.ends.2 p - o.coord p) := congrFun e p
  have k : D.vector t D.omitted / o.coord D.omitted = -(a+b) := by
    apply (div_eq_iff D.positive.ne').mpr
    rw [coord]
    simp only [vertexWeights, Pi.single_eq_of_ne D.ends_mem.1.1.symm,
      Pi.single_eq_of_ne D.ends_mem.2.1.symm, zero_sub]
    ring
  rw [k]
  apply (lt_div_iff₀ hl).mpr
  have mem : l ∈ D.face.val := by_contra fun h ↦ hl.ne' (D.center_mem.2.2 _ h)
  rw [D.face_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at mem
  rw [coord]
  rcases mem with eq | rfl | rfl
  · exact (hne eq).elim
  · simp only [vertexWeights, Pi.single_eq_same, Pi.single_eq_of_ne endsNe, zero_sub]
    linarith only [ha]
  · simp only [vertexWeights, Pi.single_eq_same, Pi.single_eq_of_ne endsNe.symm, zero_sub]
    linarith only [hb]

/-- Two sectors with a common interior direction have the same triangle and the
same omitted vertex, hence are the same edge of the link. -/
theorem eq_of_interior (D E : K.TriangleSector o) {t z : ℝ} (ht : t ∈ Ioo 0 D.length)
    (hz : z ∈ Ioo 0 E.length) (h : D.vector t = E.vector z) : D = E := by
  apply TriangleSector.ext
  · exact D.face_eq_of_interior ht (h ▸ E.vector_unit ⟨hz.1.le,hz.2.le⟩)
  · by_contra ne
    have H := D.ratio_strict ht (Ne.symm ne) E.positive
    rw [h] at H
    exact (E.ratio_strict hz ne D.positive).not_gt H

theorem vector_injOn (D : K.TriangleSector o) : InjOn D.vector (Icc 0 D.length) :=
  K.faceArcVector_injOn
    (K.vertexRay_isFaceUnitDirection D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1))
    (K.vertexRay_isFaceUnitDirection D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1)) D.length_mem

/-- No open sector direction is a link vertex, even if the vertex ray was originally
represented in another face. -/
theorem not_vertex_of_interior (D : K.TriangleSector o) {t : ℝ} (ht : t ∈ Ioo 0 D.length)
    {w : K.UnitDirection o} (heq : w.val = D.vector t) : ¬ K.IsLinkVertex w := by
  classical
  rintro ⟨F,i,hi,ho,ni,repr⟩
  have eq := heq.symm.trans repr
  have hf := D.face_eq_of_interior ht (eq ▸ K.vertexRay_isFaceUnitDirection hi ho ni)
  subst F
  rw [D.face_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · obtain ⟨a,ha,b,hb,e⟩ := D.positive_expansion ht
    have H := congrFun (e.symm.trans eq) D.omitted
    have L := K.vertexRayLength_pos (s := D.face)
      (by rw [D.face_eq]; simp) D.center_mem ni
    have upper : o.coord D.omitted ≤ 1 := by
      exact (Finset.single_le_sum (fun j _ ↦ D.center_mem.1 j) (Finset.mem_univ _)).trans_eq D.center_mem.2.1
    change a*(vertexWeights D.ends.1 D.omitted-o.coord D.omitted) +
      b*(vertexWeights D.ends.2 D.omitted-o.coord D.omitted) =
      (K.vertexRayLength D.face o D.omitted)⁻¹*(vertexWeights D.omitted D.omitted-o.coord D.omitted) at H
    simp only [vertexWeights, Pi.single_eq_of_ne D.ends_mem.1.1.symm, Pi.single_eq_of_ne D.ends_mem.2.1.symm,
      Pi.single_eq_same, zero_sub] at H
    exact (add_neg (mul_neg_of_pos_of_neg ha (neg_neg_of_pos D.positive))
      (mul_neg_of_pos_of_neg hb (neg_neg_of_pos D.positive))).not_ge
      (H ▸ mul_nonneg (inv_nonneg.mpr L.le) (sub_nonneg.mpr upper))
  · have zero := D.vector_injOn (show t ∈ Icc 0 D.length from ⟨ht.1.le,ht.2.le⟩)
      (show 0 ∈ Icc 0 D.length from ⟨le_rfl,D.length_mem.1.le⟩) (eq.trans D.vector_ends.1.symm)
    exact ht.1.ne' zero
  · have stop := D.vector_injOn (show t ∈ Icc 0 D.length from ⟨ht.1.le,ht.2.le⟩)
      (show D.length ∈ Icc 0 D.length from ⟨D.length_mem.1.le,le_rfl⟩) (eq.trans D.vector_ends.2.symm)
    exact ht.2.ne stop

/-- Both endpoint directions are link vertices. -/
theorem ends_are_vertices (D : K.TriangleSector o) {w : K.UnitDirection o}
    (h : w.val = D.vector 0 ∨ w.val = D.vector D.length) : K.IsLinkVertex w := by
  rcases h with left | right
  · exact ⟨D.face,D.ends.1,D.ends_mem.1.2,D.center_mem,D.center_ne_end D.ends_mem.1.1,
      left.trans D.vector_ends.1⟩
  · exact ⟨D.face,D.ends.2,D.ends_mem.2.2,D.center_mem,D.center_ne_end D.ends_mem.2.1,
      right.trans D.vector_ends.2⟩

/-- Two samples of the oriented sector have the exact Euclidean face angle. -/
theorem faceAngle_vector (D : K.TriangleSector o) {t z : ℝ} (ht : t ∈ Icc 0 D.length)
    (hz : z ∈ Icc 0 D.length) : K.faceAngle D.face (D.vector t) (D.vector z) = |t-z| :=
  K.faceAngle_faceArcVector
    (K.vertexRay_isFaceUnitDirection D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1))
    (K.vertexRay_isFaceUnitDirection D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1)) D.length_mem ht hz

/-- A nonnegative expansion opposite this sector's omitted vertex lies on its chosen arc. -/
theorem exists_parameter_of_expansion (D : K.TriangleSector o) [DecidableEq V] {w : V → ℝ}
    (hw : K.IsFaceUnitDirection o D.face w) {c : V → ℝ} (hc : ∀ i, 0 ≤ c i)
    (expansion : w = ∑ i ∈ D.face.val.erase D.omitted, c i • (vertexWeights i-o.coord)) :
    ∃ t ∈ Icc 0 D.length, D.vector t = w := by
  let i := D.ends.1
  let j := D.ends.2
  have Li := K.vertexRayLength_pos D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1)
  have Lj := K.vertexRayLength_pos D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1)
  have raw : w = c i • (vertexWeights i-o.coord) + c j • (vertexWeights j-o.coord) := by
    simpa only [D.ends_spec.2, Finset.sum_insert (Finset.notMem_singleton.mpr D.ends_spec.1),
      Finset.sum_singleton] using expansion
  have rep : w = (c i*K.vertexRayLength D.face o i) • K.vertexRay D.face o i +
    (c j*K.vertexRayLength D.face o j) • K.vertexRay D.face o j := by
    change 0 < K.vertexRayLength D.face o i at Li
    change 0 < K.vertexRayLength D.face o j at Lj
    simpa only [vertexRay, smul_smul, mul_assoc, mul_inv_cancel₀ Li.ne', mul_inv_cancel₀ Lj.ne', mul_one] using raw
  obtain ⟨ht,eq⟩ := K.faceArcVector_eq_of_nonneg_combination
    (K.vertexRay_isFaceUnitDirection D.ends_mem.1.2 D.center_mem (D.center_ne_end D.ends_mem.1.1))
    (K.vertexRay_isFaceUnitDirection D.ends_mem.2.2 D.center_mem (D.center_ne_end D.ends_mem.2.1))
    hw D.length_mem (mul_nonneg (hc i) Li.le) (mul_nonneg (hc j) Lj.le) rep
  exact ⟨_,ht,eq⟩

end TriangleSector

/-- The angular link is covered by its finite set of vertices and by disjoint
open sectors. The orientation of each sector is chosen only once. -/
theorem linkVertex_or_open_sector (w : K.UnitDirection o) :
    K.IsLinkVertex w ∨ ∃ D : K.TriangleSector o, ∃ t ∈ Ioo 0 D.length, D.vector t = w.val := by
  classical
  obtain ⟨s,hw⟩ := w.property
  by_cases two : s.val.card = 2
  · obtain ⟨i,hi,ne,repr⟩ := K.edge_direction_to_vertex s two hw
    exact Or.inl ⟨s,i,hi,hw.center_mem,ne,repr⟩
  have three : s.val.card = 3 := by
    have low := K.card_ge_two_of_faceUnitDirection s hw
    have high := K.card_le s.val s.property
    omega
  obtain ⟨k,_,positive,c,hc,expansion⟩ := K.exists_nonneg_vertex_expansion hw
  let D : K.TriangleSector o := ⟨s,k,three,hw.center_mem,positive⟩
  obtain ⟨t,ht,eq⟩ := D.exists_parameter_of_expansion hw hc expansion
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact Or.inl (D.ends_are_vertices (Or.inl eq.symm))
  rcases ht.2.eq_or_lt with he | ht₁
  · exact Or.inl (D.ends_are_vertices (Or.inr (he ▸ eq.symm)))
  exact Or.inr ⟨D,t,⟨ht₀,ht₁⟩,eq⟩

/-- A direction admitting two different supporting faces must be a graph vertex. -/
theorem isLinkVertex_of_shared_direction {w : K.UnitDirection o} {F G : K.Face}
    (hne : F ≠ G) (hF : K.IsFaceUnitDirection o F w.val) (hG : K.IsFaceUnitDirection o G w.val) :
    K.IsLinkVertex w := by
  rcases K.linkVertex_or_open_sector w with hv | ⟨D,t,ht,eq⟩
  · exact hv
  · have f := D.face_eq_of_interior ht (eq ▸ hF)
    have g := D.face_eq_of_interior ht (eq ▸ hG)
    exact (hne (f.symm.trans g)).elim

end CurvatureSign.FiniteEuclideanComplex

