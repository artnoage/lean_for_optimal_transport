module

public import CurvatureSign.Complexes.IntrinsicSimplexMetric
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Localizing the intrinsic string metric to the star of a point

On a sufficiently small ball the distance can be computed using only strings in
simplices containing the center. In a neighborhood meeting only one simplex,
this gives its Euclidean distance between every pair of points in the ball.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- Every closed face containing a point of this ball also contains the center. -/
theorem exists_ball_faces_contain (o : K.Point) :
    ∃ R > 0, ∀ p ∈ Metric.ball o R, ∀ s : K.Face,
      p.coord ∈ weights s.val → o.coord ∈ weights s.val := by
  classical
  let F := {s : K.Face // o.coord ∉ weights s.val}
  let U : Set K.Point := ⋂ s : F, (Point.coord (K := K) ⁻¹' weights s.val.val)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun s ↦
    ((isCompact_weights s.val.val).isClosed.preimage
      K.isClosedEmbedding_coord.continuous).isOpen_compl
  have ho : o ∈ U := mem_iInter.mpr fun s ↦ s.property
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp hU o ho
  refine ⟨R,hR,fun p hp s hs ↦ ?_⟩
  by_contra h
  exact (mem_iInter.mp (hsub hp) (⟨s,h⟩ : F)) hs

/-- A string whose every segment travels in a closed simplex containing the center. -/
inductive StarString (o : K.Point) : K.Point → K.Point → ℝ → Prop where
  | nil (x : K.Point) : StarString o x x 0
  | cons {x y z : K.Point} {l : ℝ} (s : K.Face) (ho : o.coord ∈ weights s.val)
      (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val)
      (tail : StarString o y z l) : StarString o x z (K.faceLength s x y + l)

theorem StarString.toFaceString {o x y : K.Point} {l : ℝ} (h : K.StarString o x y l) :
    K.FaceString x y l := by
  induction h with
  | nil p => exact .nil p
  | cons s _ hx hy _ ih => exact .cons s hx hy ih

private theorem FaceString.in_star_of_short {o x y : K.Point} {R l : ℝ} (h : K.FaceString x y l)
    (hfaces : ∀ p ∈ Metric.ball o R, ∀ s : K.Face,
      p.coord ∈ weights s.val → o.coord ∈ weights s.val)
    (hl : dist o x + l < R) : K.StarString o x y l := by
  induction h with
  | nil p => exact .nil p
  | @cons p q z l s hp hq tail ih =>
    have hlen : 0 ≤ K.faceLength s p q := dist_nonneg
    have hball : p ∈ Metric.ball o R := by
      rw [Metric.mem_ball, dist_comm]
      linarith only [hl, hlen, tail.length_nonneg]
    apply StarString.cons s (hfaces p hball s hp) hp hq
    apply ih
    linarith only [hl, dist_triangle o p q, K.dist_le_faceLength s hp hq]

/-- Near the center, star strings realize every strict upper approximation to the
ambient distance. The same ball meets only faces containing the center. -/
theorem exists_star_approximation_ball (o : K.Point) :
    ∃ r > 0,
      (∀ p ∈ Metric.ball o r, ∀ s : K.Face, p.coord ∈ weights s.val → o.coord ∈ weights s.val) ∧
      ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r, ∀ L > dist x y,
        ∃ l, K.StarString o x y l ∧ l < L := by
  obtain ⟨R,hR,hfaces⟩ := K.exists_ball_faces_contain o
  let r := R / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have scale : 4*r = R := by dsimp [r]; ring
  refine ⟨r,hr,fun p hp ↦ hfaces p (Metric.ball_subset_ball (by linarith) hp),?_⟩
  intro x hx y hy L hL
  have hx' := Metric.mem_ball.mp hx
  have hy' := (dist_comm o y).trans_lt (Metric.mem_ball.mp hy)
  have hxy : dist x y < 3*r := by linarith only [dist_triangle x o y, hx', hy', hr]
  obtain ⟨l,h,hl⟩ := K.exists_faceString_lt (x := x) (y := y) (lt_min hL hxy)
  refine ⟨l,h.in_star_of_short K hfaces ?_,(lt_min_iff.mp hl).1⟩
  rw [dist_comm o x]
  linarith only [hx', (lt_min_iff.mp hl).2, scale]

/-- On this ball the infimum over strings in incident simplices equals the ambient metric. -/
theorem exists_ball_dist_eq_star (o : K.Point) :
    ∃ r > 0, ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r,
      dist x y = sInf {l | K.StarString o x y l} := by
  obtain ⟨r,hr,_,approx⟩ := K.exists_star_approximation_ball o
  refine ⟨r,hr,fun x hx y hy ↦ ?_⟩
  have lower {l} (h : K.StarString o x y l) : dist x y ≤ l :=
    K.intrinsicDist_le_string (h.toFaceString K)
  obtain ⟨l,h,_⟩ := approx x hx y hy (dist x y + 1) (lt_add_one _)
  refine le_antisymm (le_csInf ⟨l,h⟩ (fun _ hl ↦ lower hl)) ?_
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  obtain ⟨a,ha,haL⟩ := approx x hx y hy L hL
  exact (csInf_le ⟨dist x y,fun _ hl ↦ lower hl⟩ ha).trans haL.le

private theorem StarString.faceLength_le_of_unique {o x y : K.Point} {s : K.Face} {l : ℝ}
    (h : K.StarString o x y l) (hu : ∀ t : K.Face, o.coord ∈ weights t.val → t = s) :
    K.faceLength s x y ≤ l := by
  induction h with
  | nil p => simp [faceLength]
  | @cons p q z l t ho _ _ _ ih =>
    have ht := hu t ho
    subst t
    exact (dist_triangle (evaluate (K.position s) p.coord) (evaluate (K.position s) q.coord)
      (evaluate (K.position s) z.coord)).trans (add_le_add (le_refl (K.faceLength s p q)) ih)

/-- At a center belonging to a unique simplex, the ambient distance of every pair
in a small ball is exactly the Euclidean face distance. -/
theorem exists_ball_dist_eq_faceLength {o : K.Point} {s : K.Face}
    (uniqueFace : ∀ t : K.Face, o.coord ∈ weights t.val → t = s) :
    ∃ r > 0, (∀ p ∈ Metric.ball o r, p.coord ∈ weights s.val) ∧
      ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r, dist x y = K.faceLength s x y := by
  obtain ⟨r,hr,faces,approx⟩ := K.exists_star_approximation_ball o
  have inFace (p : K.Point) (hp : p ∈ Metric.ball o r) : p.coord ∈ weights s.val := by
    obtain ⟨t,ht⟩ := p.supported
    exact uniqueFace t (faces p hp t ht) ▸ ht
  refine ⟨r,hr,inFace,fun x hx y hy ↦ le_antisymm (K.dist_le_faceLength s (inFace x hx)
    (inFace y hy)) ?_⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  obtain ⟨l,h,hl⟩ := approx x hx y hy L hL
  exact (h.faceLength_le_of_unique K uniqueFace).trans hl.le

/-- In the relative interior of a maximal simplex, its Euclidean placement gives
an isometry from an ambient metric ball onto the corresponding ball in the simplex. -/
theorem exists_maximal_face_chart {o : K.Point} (s : K.Face)
    (maximal : ∀ t : K.Face, s.val ⊆ t.val → t = s)
    (positive : ∀ i ∈ s.val, 0 < o.coord i) :
    ∃ r > 0, ∃ e : Metric.ball o r ≃ᵢ
        ↥(Metric.ball (evaluate (K.position s) o.coord) r ∩
          convexHull ℝ (K.position s '' (s.val : Set V))),
      ∀ p, (e p).val = evaluate (K.position s) p.val.coord := by
  have uniqueFace (t : K.Face) (ht : o.coord ∈ weights t.val) : t = s := by
    apply maximal t
    intro i hi
    by_contra hout
    exact (positive i hi).ne' (ht.2.2 i hout)
  obtain ⟨r,hr,inFace,hdist⟩ := K.exists_ball_dist_eq_faceLength uniqueFace
  let F := evaluate (K.position s)
  let C := convexHull ℝ (K.position s '' (s.val : Set V))
  have ho : o ∈ Metric.ball o r := Metric.mem_ball_self hr
  let f (p : Metric.ball o r) : ↥(Metric.ball (F o.coord) r ∩ C) := ⟨F p.val.coord, by
    constructor
    · change K.faceLength s p.val o < r
      rw [← hdist p.val p.property o ho]
      exact Metric.mem_ball.mp p.property
    · change evaluate (K.position s) p.val.coord ∈ convexHull ℝ _
      rw [← evaluate_image_weights]
      exact ⟨_,inFace p.val p.property,rfl⟩⟩
  have isom : Isometry f := Isometry.of_dist_eq fun p q ↦
    (hdist p.val p.property q.val q.property).symm
  have surj : Function.Surjective f := by
    intro w
    have hw : w.val ∈ evaluate (K.position s) '' weights s.val := by
      rw [evaluate_image_weights]
      exact w.property.2
    obtain ⟨u,hu,heq⟩ := hw
    let p := K.facePoint s ⟨u,hu⟩
    have hp : p ∈ Metric.ball o r := by
      apply lt_of_le_of_lt (K.dist_le_faceLength s hu (inFace o ho))
      change dist (evaluate (K.position s) u) (F o.coord) < r
      rw [heq]
      exact w.property.1
    exact ⟨⟨p,hp⟩,Subtype.ext heq⟩
  exact ⟨r,hr,⟨Equiv.ofBijective f ⟨isom.injective,surj⟩,isom⟩,fun _ ↦ rfl⟩

end CurvatureSign.FiniteEuclideanComplex
