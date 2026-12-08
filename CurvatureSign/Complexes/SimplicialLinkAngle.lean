module

public import CurvatureSign.Complexes.SimplicialDirections

/-!
# Angular strings in the geometric link of a point

Following Bridson–Haefliger I.7.15, add up the ordinary angles of consecutive
directions in incident simplices. The Euclidean cone uses the infimum clipped at π.
Including π as a candidate also gives the correct value when no string exists.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace InnerProductGeometry

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- The angle between the images of two directions in a single Euclidean face placement. -/
noncomputable def faceAngle (s : K.Face) (u v : V → ℝ) : ℝ :=
  angle (evaluate (K.position s) u) (evaluate (K.position s) v)

/-- A finite string of directions, with the sum of the angles in its chosen faces. -/
inductive AngularString (o : K.Point) : K.UnitDirection o → K.UnitDirection o → ℝ → Prop where
  | nil (u) : AngularString o u u 0
  | cons {u v w : K.UnitDirection o} {l : ℝ} (s : K.Face)
      (hu : K.IsFaceUnitDirection o s u.val) (hv : K.IsFaceUnitDirection o s v.val)
      (tail : AngularString o v w l) : AngularString o u w (K.faceAngle s u.val v.val + l)

variable {o : K.Point} {u v w : K.UnitDirection o}

theorem AngularString.length_nonneg {l : ℝ} (h : K.AngularString o u v l) : 0 ≤ l := by
  induction h with
  | nil => exact le_rfl
  | cons s hu hv tail ih => exact add_nonneg (angle_nonneg _ _) ih

/-- Connectivity by finite chains of cofacial arcs of angle strictly less than π.
A pair of antipodal directions in a bare edge does not itself give such an arc. -/
def InSameAngularComponent (u v : K.UnitDirection o) : Prop :=
  Relation.EqvGen (fun x y : K.UnitDirection o ↦ ∃ s : K.Face,
    K.IsFaceUnitDirection o s x.val ∧ K.IsFaceUnitDirection o s y.val ∧
      K.faceAngle s x.val y.val < Real.pi) u v

theorem AngularString.inSameAngularComponent {l : ℝ} (h : K.AngularString o u v l)
    (hl : l < Real.pi) : K.InSameAngularComponent u v := by
  induction h with
  | nil u => exact .refl u
  | @cons u v w l s hu hv tail ih =>
    have hθ : K.faceAngle s u.val v.val < Real.pi :=
      (le_add_of_nonneg_right (tail.length_nonneg K)).trans_lt hl
    have htail : l < Real.pi :=
      (le_add_of_nonneg_left (show 0 ≤ K.faceAngle s u.val v.val from angle_nonneg _ _)).trans_lt hl
    exact .trans u v w (.rel u v ⟨s,hu,hv,hθ⟩) (ih htail)

theorem AngularString.single (s : K.Face) (hu : K.IsFaceUnitDirection o s u.val)
    (hv : K.IsFaceUnitDirection o s v.val) : K.AngularString o u v (K.faceAngle s u.val v.val) := by
  simpa only [add_zero] using AngularString.cons s hu hv (.nil v)

theorem AngularString.append {l m : ℝ} (h : K.AngularString o u v l)
    (g : K.AngularString o v w m) : K.AngularString o u w (l+m) := by
  induction h with
  | nil => simpa only [zero_add] using g
  | cons s hu hv tail ih => simpa only [add_assoc] using AngularString.cons s hu hv (ih g)

theorem AngularString.reverse {l : ℝ} (h : K.AngularString o u v l) : K.AngularString o v u l := by
  induction h with
  | nil u => exact .nil u
  | @cons u v w l s hu hv tail ih =>
    have flip : K.faceAngle s u.val v.val = K.faceAngle s v.val u.val := angle_comm _ _
    rw [flip,add_comm]
    exact ih.append K (AngularString.single K s hv hu)

/-- The link string distance clipped at π, including π for directions with no connecting string. -/
noncomputable def linkAngle (u v : K.UnitDirection o) : ℝ :=
  sInf (insert Real.pi {l | K.AngularString o u v l})

private theorem candidate_nonneg {l : ℝ} (h : l ∈ insert Real.pi {l | K.AngularString o u v l}) :
    0 ≤ l := by
  rcases h with rfl | h
  · exact Real.pi_pos.le
  · exact h.length_nonneg K

theorem linkAngle_mem (u v : K.UnitDirection o) : K.linkAngle u v ∈ Icc 0 Real.pi :=
  ⟨le_csInf (insert_nonempty _ _) (fun _ hl ↦ candidate_nonneg K hl),
    csInf_le ⟨0,fun _ hl ↦ candidate_nonneg K hl⟩ (mem_insert _ _)⟩

theorem linkAngle_le_string {l : ℝ} (h : K.AngularString o u v l) : K.linkAngle u v ≤ l :=
  csInf_le ⟨0,fun _ hl ↦ candidate_nonneg K hl⟩ (mem_insert_of_mem _ h)

theorem linkAngle_self (u : K.UnitDirection o) : K.linkAngle u u = 0 :=
  le_antisymm (K.linkAngle_le_string (.nil u)) (K.linkAngle_mem u u).1

theorem linkAngle_comm (u v : K.UnitDirection o) : K.linkAngle u v = K.linkAngle v u := by
  unfold linkAngle
  congr 2
  exact Set.ext fun _ ↦ ⟨fun h ↦ h.reverse K, fun h ↦ h.reverse K⟩

theorem linkAngle_triangle (u v w : K.UnitDirection o) :
    K.linkAngle u w ≤ K.linkAngle u v + K.linkAngle v w := by
  let candidates (a b : K.UnitDirection o) := insert Real.pi {l | K.AngularString o a b l}
  have pair (l) (hl : l ∈ candidates u v) (m) (hm : m ∈ candidates v w) :
      K.linkAngle u w ≤ l + m := by
    rcases hl with rfl | hl
    · exact (K.linkAngle_mem u w).2.trans (le_add_of_nonneg_right (candidate_nonneg K hm))
    rcases hm with rfl | hm
    · exact (K.linkAngle_mem u w).2.trans (le_add_of_nonneg_left (hl.length_nonneg K))
    exact K.linkAngle_le_string (hl.append K hm)
  have first (l) (hl : l ∈ candidates u v) : K.linkAngle u w - l ≤ K.linkAngle v w :=
    le_csInf (insert_nonempty _ _) fun m hm ↦ by linarith only [pair l hl m hm]
  have second : K.linkAngle u w - K.linkAngle v w ≤ K.linkAngle u v :=
    le_csInf (insert_nonempty _ _) fun l hl ↦ by linarith only [first l hl]
  linarith only [second]

/-- Below the cutoff, actual angular strings approximate the infimum arbitrarily closely. -/
theorem exists_angularString_lt {L : ℝ} (hlt : K.linkAngle u v < L) (hL : L ≤ Real.pi) :
    ∃ l < L, K.AngularString o u v l := by
  obtain ⟨l,hl,hlt'⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
  rcases hl with rfl | hl
  · exact (not_lt_of_ge hL hlt').elim
  · exact ⟨l,hlt',hl⟩

end CurvatureSign.FiniteEuclideanComplex
