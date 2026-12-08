module

public import CurvatureSign.Complexes.IntrinsicStar
public import CurvatureSign.Complexes.IntrinsicSimplexGeodesic

/-!
# Radial distances and straight rays in an intrinsic simplicial ball

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- Along a string in the closed star of the center, the increase in Euclidean
radius is bounded by the string length, including at a change of simplex. -/
theorem StarString.radial_triangle {o x y : K.Point} {l : ℝ} (h : K.StarString o x y l)
    (s t : K.Face) (hos : o.coord ∈ weights s.val) (hxs : x.coord ∈ weights s.val)
    (hot : o.coord ∈ weights t.val) (hyt : y.coord ∈ weights t.val) :
    K.faceLength t o y ≤ K.faceLength s o x + l := by
  induction h generalizing s with
  | nil p =>
    exact le_of_eq (by rw [add_zero, K.faceLength_eq_on_inter t s hot hos hyt hxs])
  | @cons p q z l u hou hpu hqu tail ih =>
    have hq := ih u hou hqu hyt
    have htri : K.faceLength u o q ≤ K.faceLength u o p + K.faceLength u p q :=
      dist_triangle _ _ _
    rw [K.faceLength_eq_on_inter u s hou hos hpu hxs] at htri
    linarith only [hq,htri]

/-- On one ball about every center, all supporting simplices contain that center
and their Euclidean radial distances agree with the ambient string metric. -/
theorem exists_radial_ball (o : K.Point) :
    ∃ R > 0, ∀ p ∈ Metric.ball o R, ∀ s : K.Face, p.coord ∈ weights s.val →
      o.coord ∈ weights s.val ∧ dist o p = K.faceLength s o p := by
  obtain ⟨R,hR,faces,approx⟩ := K.exists_star_approximation_ball o
  refine ⟨R,hR,fun p hp s hs ↦ ?_⟩
  have ho := faces p hp s hs
  refine ⟨ho,le_antisymm (K.dist_le_faceLength s ho hs) ?_⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  obtain ⟨l,h,hl⟩ := approx o (Metric.mem_ball_self hR) p hp L hL
  have bound := h.radial_triangle K s s ho ho ho hs
  have hb : K.faceLength s o p ≤ l := by simpa only [faceLength,dist_self,zero_add] using bound
  exact hb.trans hl.le

/-- A straight barycentric segment from the center to an endpoint at its Euclidean
radial distance is distance-realizing on every subinterval. -/
theorem dist_radial_faceSegment (s : K.Face) {o p : K.Point}
    (ho : o.coord ∈ weights s.val) (hp : p.coord ∈ weights s.val)
    (hrad : dist o p = K.faceLength s o p) (u v : unitInterval) :
    dist (K.faceSegment s ho hp u) (K.faceSegment s ho hp v) = dist u v * dist o p := by
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, dist_comm u v]
    exact this v u (le_of_not_ge huv)
  let f := K.faceSegment s ho hp
  have H (a b : unitInterval) : dist (f a) (f b) ≤ dist a b * dist o p := by
    rw [hrad]
    exact K.dist_faceSegment_le s ho hp a b
  refine le_antisymm (H u v) ?_
  have tri := dist_triangle4 (f 0) (f u) (f v) (f 1)
  have left := H 0 u
  have right := H v 1
  have start : f 0 = o := K.faceSegment_zero s ho hp
  have finish : f 1 = p := K.faceSegment_one s ho hp
  rw [start,finish] at tri
  rw [start] at left
  rw [finish] at right
  change dist o (f u) ≤ |0 - (u:ℝ)| * dist o p at left
  change dist (f v) p ≤ |(v:ℝ) - 1| * dist o p at right
  change |(u:ℝ) - (v:ℝ)| * dist o p ≤ dist (f u) (f v)
  rw [zero_sub, abs_neg, abs_of_nonneg u.property.1] at left
  rw [abs_of_nonpos (sub_nonpos.mpr v.property.2)] at right
  rw [abs_of_nonpos (sub_nonpos.mpr (show (u:ℝ) ≤ v from huv))]
  linarith only [tri,left,right]

end CurvatureSign.FiniteEuclideanComplex
