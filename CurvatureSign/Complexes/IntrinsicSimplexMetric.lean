module

public import CurvatureSign.Complexes.EuclideanFaces

/-!
# The intrinsic metric on a finite Euclidean simplicial complex

Following Bridson–Haefliger I.7.4 and I.7.38, a string travels a straight
Euclidean segment in one simplex at each step. Its length is the sum of those
segment lengths. The infimum separates barycentric points because there are
only finitely many nondegenerate faces.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace
open scoped NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

abbrev Face := {s : Finset V // s ∈ K.complex.faces}

/-- The common barycentric realization already identifies every shared face.
Its metric below is constructed from the face strings. -/
@[ext] structure Point where
  coord : V → ℝ
  supported : ∃ s : K.Face, coord ∈ weights s.val

def facePoint (s : K.Face) (x : weights s.val) : K.Point := ⟨x.val,s,x.property⟩

noncomputable def vertex (i : V) : K.Point :=
  ⟨vertexWeights i, ⟨{i},K.complex.singleton_mem i⟩,vertexWeights_mem (Finset.mem_singleton_self i)⟩

/-- Euclidean length of the straight segment when both endpoints belong to this face. -/
noncomputable def faceLength (s : K.Face) (x y : K.Point) : ℝ :=
  dist (evaluate (K.position s) x.coord) (evaluate (K.position s) y.coord)

theorem faceLength_eq_on_inter (s t : K.Face) {x y : K.Point}
    (hxs : x.coord ∈ weights s.val) (hxt : x.coord ∈ weights t.val)
    (hys : y.coord ∈ weights s.val) (hyt : y.coord ∈ weights t.val) :
    K.faceLength s x y = K.faceLength t x y := by
  classical
  apply distance_compatible (s := s.val ∩ t.val) (K.position s) (K.position t)
  · intro i hi j hj
    exact K.shared_lengths s t i (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
      j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2
  · rw [weights_inter]; exact ⟨hxs,hxt⟩
  · rw [weights_inter]; exact ⟨hys,hyt⟩

/-- A finite sequence of straight segments with the given total Euclidean length. -/
inductive FaceString : K.Point → K.Point → ℝ → Prop where
  | nil (x : K.Point) : FaceString x x 0
  | cons {x y z : K.Point} {l : ℝ} (s : K.Face) (hx : x.coord ∈ weights s.val)
      (hy : y.coord ∈ weights s.val) (tail : FaceString y z l) :
      FaceString x z (K.faceLength s x y+l)

namespace FaceString

variable {K} {x y z : K.Point} {a b : ℝ}

theorem single (s : K.Face) (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) :
    K.FaceString x y (K.faceLength s x y) := by
  simpa only [add_zero] using FaceString.cons s hx hy (FaceString.nil y)

theorem append (h : K.FaceString x y a) (k : K.FaceString y z b) : K.FaceString x z (a+b) := by
  induction h with
  | nil => simpa only [zero_add] using k
  | cons s hx hy _ ih => simpa only [add_assoc] using FaceString.cons s hx hy (ih k)

theorem reverse (h : K.FaceString x y a) : K.FaceString y x a := by
  induction h with
  | nil => exact FaceString.nil _
  | cons s hx hy _ ih =>
    simpa only [faceLength, dist_comm, add_comm] using ih.append (FaceString.single s hy hx)

theorem length_nonneg (h : K.FaceString x y a) : 0 ≤ a := by
  induction h with
  | nil => exact le_rfl
  | cons s _ _ _ ih => exact add_nonneg dist_nonneg ih

end FaceString

/-- Combinatorial connectivity joins any pair of barycentric points by a finite string. -/
theorem exists_faceString (x y : K.Point) : ∃ l, K.FaceString x y l := by
  have vertices (i j : V) : ∃ l, K.FaceString (K.vertex i) (K.vertex j) l := by
    induction K.connected i j with
    | refl => exact ⟨_,FaceString.nil _⟩
    | tail _ h ij =>
      obtain ⟨s,hs,hi,hj⟩ := h
      obtain ⟨_,a⟩ := ij
      exact ⟨_,a.append (FaceString.single ⟨s,hs⟩ (vertexWeights_mem hi) (vertexWeights_mem hj))⟩
  obtain ⟨s,hx⟩ := x.supported
  obtain ⟨t,hy⟩ := y.supported
  obtain ⟨i,hi⟩ := (K.complex.isRelLowerSet_faces s.property).1
  obtain ⟨j,hj⟩ := (K.complex.isRelLowerSet_faces t.property).1
  obtain ⟨_,middle⟩ := vertices i j
  have first : K.FaceString x (K.vertex i) _ := FaceString.single s hx (vertexWeights_mem hi)
  have last : K.FaceString (K.vertex j) y _ := FaceString.single t (vertexWeights_mem hj) hy
  exact ⟨_,(first.append middle).append last⟩

/-- A single positive constant controls the barycentric displacement of every
string, even when it travels between faces with different Euclidean placements. -/
theorem faceString_coordinate_bound :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {x y : K.Point} {l : ℝ},
      K.FaceString x y l → dist x.coord y.coord ≤ (C:ℝ)*l := by
  classical
  choose c hc using fun s : K.Face ↦ coordinate_bound s.val (K.position s) (K.independent s)
  let C := max 1 (Finset.univ.sup c)
  have hC : (1:ℝ≥0) ≤ C := le_max_left _ _
  refine ⟨C,zero_lt_one.trans_le hC,fun {x y l} h ↦ ?_⟩
  induction h with
  | nil p => simp
  | @cons p q z l s hp hq _ ih =>
    have hsmall : c s ≤ C := (Finset.le_sup (f := c) (Finset.mem_univ s)).trans (le_max_right _ _)
    have hstep := (hc s p.coord hp q.coord hq).trans
      (mul_le_mul_of_nonneg_right (show (c s:ℝ) ≤ C from hsmall) dist_nonneg)
    change dist p.coord q.coord ≤ (C:ℝ)*K.faceLength s p q at hstep
    calc _ ≤ dist p.coord q.coord + dist q.coord z.coord := dist_triangle _ _ _
         _ ≤ _ := by linarith only [hstep,ih]

/-- The infimum of all finite Euclidean string lengths, before installing its metric instance. -/
noncomputable def intrinsicDist (x y : K.Point) : ℝ := sInf {l | K.FaceString x y l}

theorem intrinsicDist_le_string {x y : K.Point} {l : ℝ} (h : K.FaceString x y l) :
    K.intrinsicDist x y ≤ l :=
  csInf_le ⟨0,fun _ hl ↦ FaceString.length_nonneg hl⟩ h

theorem exists_faceString_lt {x y : K.Point} {a : ℝ} (ha : K.intrinsicDist x y < a) :
    ∃ l, K.FaceString x y l ∧ l < a :=
  exists_lt_of_csInf_lt (s := {l | K.FaceString x y l}) (K.exists_faceString x y) ha

theorem intrinsicDist_nonneg (x y : K.Point) : 0 ≤ K.intrinsicDist x y :=
  le_csInf (K.exists_faceString x y) (fun _ hl ↦ hl.length_nonneg)

theorem intrinsicDist_self (x : K.Point) : K.intrinsicDist x x = 0 :=
  le_antisymm (K.intrinsicDist_le_string (FaceString.nil x)) (K.intrinsicDist_nonneg x x)

theorem intrinsicDist_comm (x y : K.Point) : K.intrinsicDist x y = K.intrinsicDist y x := by
  have h (u v : K.Point) : K.intrinsicDist u v ≤ K.intrinsicDist v u :=
    le_csInf (K.exists_faceString v u) (fun _ h ↦ K.intrinsicDist_le_string h.reverse)
  exact le_antisymm (h x y) (h y x)

theorem intrinsicDist_triangle (x y z : K.Point) :
    K.intrinsicDist x z ≤ K.intrinsicDist x y + K.intrinsicDist y z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := K.exists_faceString_lt (lt_add_of_pos_right (K.intrinsicDist x y) (half_pos hε))
  obtain ⟨b,hb,hb'⟩ := K.exists_faceString_lt (lt_add_of_pos_right (K.intrinsicDist y z) (half_pos hε))
  linarith only [K.intrinsicDist_le_string (ha.append hb),ha',hb']

theorem intrinsicDist_coordinate_bound :
    ∃ C : ℝ≥0, ∀ x y : K.Point, dist x.coord y.coord ≤ (C:ℝ)*K.intrinsicDist x y := by
  obtain ⟨C,hC,H⟩ := K.faceString_coordinate_bound
  have hpos : 0 < (C:ℝ) := hC
  refine ⟨C,fun x y ↦ ?_⟩
  have lower : dist x.coord y.coord / C ≤ K.intrinsicDist x y := by
    refine le_csInf (K.exists_faceString x y) fun l hl ↦ (div_le_iff₀ hpos).mpr ?_
    simpa only [mul_comm l] using H hl
  simpa only [mul_comm _ (C:ℝ)] using (div_le_iff₀ hpos).mp lower

noncomputable instance intrinsicMetricSpace : MetricSpace K.Point where
  dist := K.intrinsicDist
  dist_self := K.intrinsicDist_self
  dist_comm := K.intrinsicDist_comm
  dist_triangle := K.intrinsicDist_triangle
  eq_of_dist_eq_zero := by
    intro x y heq
    obtain ⟨C,H⟩ := K.intrinsicDist_coordinate_bound
    apply Point.ext
    apply dist_le_zero.mp
    simpa only [heq,mul_zero] using H x y

theorem dist_le_faceLength (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) :
    dist x y ≤ K.faceLength s x y :=
  K.intrinsicDist_le_string (FaceString.single s hx hy)

theorem lipschitz_facePoint (s : K.Face) : ∃ L : ℝ≥0, LipschitzWith L (K.facePoint s) := by
  let A := (evaluate (K.position s)).toContinuousLinearMap
  refine ⟨‖A‖₊, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  exact (K.dist_le_faceLength s x.property y.property).trans (A.lipschitzWith.dist_le_mul x.val y.val)

instance compactRealization : CompactSpace K.Point := by
  classical
  have cover : ⋃ s : K.Face, Set.range (K.facePoint s) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨s,hx⟩ := x.supported
    exact mem_iUnion.mpr ⟨s,⟨⟨x.coord,hx⟩,rfl⟩⟩
  apply isCompact_univ_iff.mp
  rw [← cover]
  apply isCompact_iUnion
  intro s
  let : CompactSpace (weights s.val) := isCompact_iff_compactSpace.mp (isCompact_weights s.val)
  obtain ⟨_,hL⟩ := K.lipschitz_facePoint s
  exact isCompact_range hL.continuous

/-- The intrinsic metric induces the usual topology on the barycentric realization. -/
theorem isClosedEmbedding_coord : Topology.IsClosedEmbedding (Point.coord (K := K)) := by
  obtain ⟨C,H⟩ := K.intrinsicDist_coordinate_bound
  have h : LipschitzWith C (Point.coord (K := K)) := lipschitzWith_iff_dist_le_mul.mpr H
  exact h.continuous.isClosedEmbedding (fun _ _ heq ↦ Point.ext heq)

end CurvatureSign.FiniteEuclideanComplex
