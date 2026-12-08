module

public import CurvatureSign.Complexes.SimplicialStringDevelopment

/-!
# The cone distance formula on an intrinsic simplicial ball

A short angular string can be lifted by intersecting the planar chord with each
successive ray. All intermediate radii fit in the original polar ball.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace InnerProductGeometry EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

private theorem chord_zero (a b : ℝ) : angularDist a b 0 = |a-b| := by
  apply eq_of_sq_eq_sq (angularDist_nonneg _ _ _) (abs_nonneg _)
  rw [angularDist_sq,Real.cos_zero,sq_abs]
  ring

private theorem chord_pi {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    angularDist a b Real.pi = a+b := by
  apply eq_of_sq_eq_sq (angularDist_nonneg _ _ _) (add_nonneg ha hb)
  rw [angularDist_sq,Real.cos_pi]
  ring

private theorem planar_chord (a b θ φ : ℝ) :
    dist (polar θ a) (polar φ b) = angularDist a b (θ-φ) := by
  exact eq_of_sq_eq_sq dist_nonneg (angularDist_nonneg _ _ _) (by rw [dist_polar_sq,angularDist_sq])

private theorem chord_neg (a b θ : ℝ) : angularDist a b (-θ) = angularDist a b θ := by
  apply eq_of_sq_eq_sq (angularDist_nonneg _ _ _) (angularDist_nonneg _ _ _)
  rw [angularDist_sq,angularDist_sq,Real.cos_neg]

/-- Split a chord at an intermediate angle and keep the new radius inside the same open ball. -/
private theorem split_chord {R θ φ : ℝ} (a b : Ioo (0:ℝ) R) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ)
    (hshort : θ+φ < Real.pi) : ∃ c : Ioo (0:ℝ) R,
    angularDist a c θ + angularDist c b φ = angularDist a b (θ+φ) := by
  rcases (add_nonneg hθ hφ).eq_or_lt with hz | hpos
  · have eqθ : θ = 0 := by linarith
    have eqφ : φ = 0 := by linarith
    exact ⟨a,by simp [eqθ,eqφ,chord_zero]⟩
  let x := polar 0 a
  let y := polar (θ+φ) b
  obtain ⟨t,ht,c,hc,hmeet⟩ := segment_point hpos hshort a.property.1 b.property.1
    (show θ ∈ Icc 0 (θ+φ) from ⟨hθ,le_add_of_nonneg_right hφ⟩)
  have hx : x ∈ Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right,x,norm_polar _ a.property.1.le] using a.property.2
  have hy : y ∈ Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right,y,norm_polar _ b.property.1.le] using b.property.2
  have hmid : seg x y t ∈ Metric.ball (0:ℂ) R :=
    (convex_ball (0:ℂ) R) hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  change seg x y t = polar θ c at hmeet
  rw [hmeet,Metric.mem_ball,dist_zero_right,norm_polar _ hc.le] at hmid
  have add_dist : dist x (seg x y t) + dist (seg x y t) y = dist x y := by
    have left := (isGeodesic_seg x y).dist_eq 0 zero_mem_unit t ht
    have right := (isGeodesic_seg x y).dist_eq t ht 1 one_mem_unit
    simp only [seg_zero,seg_one,sub_zero,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] at left right
    rw [left,right]
    ring
  refine ⟨⟨c,hc,hmid⟩,?_⟩
  rw [hmeet] at add_dist
  simpa only [x,y,planar_chord,zero_sub,show θ-(θ+φ) = -φ by ring,chord_neg] using add_dist

variable {o : K.Point} {R : ℝ}

/-- Lift any angular string of length less than π to bound the actual intrinsic distance
of its endpoints, at arbitrary positive radii in the polar chart. -/
theorem AngularString.chord_upper {u v : K.UnitDirection o} {l : ℝ} (h : K.AngularString o u v l)
    (P : K.PolarCoordinates o R) (hshort : l < Real.pi) (a b : Ioo (0:ℝ) R) :
    dist (P.toBall (some (a,u))).val (P.toBall (some (b,v))).val ≤ angularDist a b l := by
  induction h generalizing a with
  | nil u => exact le_of_eq ((P.sameRay_dist a b u).trans (chord_zero a b).symm)
  | @cons u w v l s hu hw tail ih =>
    have hθ : 0 ≤ K.faceAngle s u.val w.val := angle_nonneg _ _
    have hl := tail.length_nonneg K
    obtain ⟨c,hc⟩ := split_chord a b hθ hl hshort
    have first := K.dist_le_faceLength s (hu.ray_mem K (P.displacement a u))
      (hw.ray_mem K (P.displacement c w))
    rw [K.faceLength_eq_angularDist hu hw a.property.1.le c.property.1.le
      (P.displacement a u) (P.displacement c w)] at first
    have rest := ih (lt_of_le_of_lt (le_add_of_nonneg_left hθ) hshort) c
    exact (dist_triangle _ (P.toBall (some (c,w))).val _).trans ((add_le_add first rest).trans_eq hc)

/-- The distance upper bound holds at the infimum of angular string lengths, also at the cutoff. -/
theorem PolarCoordinates.dist_le_chord (P : K.PolarCoordinates o R) (u v : K.UnitDirection o)
    (a b : Ioo (0:ℝ) R) :
    dist (P.toBall (some (a,u))).val (P.toBall (some (b,v))).val ≤ angularDist a b (K.linkAngle u v) := by
  let d := dist (P.toBall (some (a,u))).val (P.toBall (some (b,v))).val
  change d ≤ _
  rcases (K.linkAngle_mem u v).2.eq_or_lt with hπ | hπ
  · rw [hπ,chord_pi a.property.1.le b.property.1.le]
    have tri := dist_triangle (P.toBall (some (a,u))).val o (P.toBall (some (b,v))).val
    rwa [dist_comm _ o,P.radius,P.radius] at tri
  by_contra! h
  have cont : Continuous (angularDist a b) := (continuous_polar_angle a).dist continuous_const
  have hopen : IsOpen {t | angularDist a b t < d} := isOpen_lt cont continuous_const
  obtain ⟨ε,hε,small⟩ := Metric.isOpen_iff.mp hopen (K.linkAngle u v) h
  let L := min (K.linkAngle u v + ε) Real.pi
  have hL : K.linkAngle u v < L := lt_min (lt_add_of_pos_right _ hε) hπ
  obtain ⟨l,hl,string⟩ := K.exists_angularString_lt hL (min_le_right _ _)
  have hball : l ∈ Metric.ball (K.linkAngle u v) ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (K.linkAngle_le_string string))]
    linarith only [hl.trans_le (min_le_left _ _)]
  exact (not_lt_of_ge (string.chord_upper K P (hl.trans_le (min_le_right _ _)) a b)) (small hball)

/-- At every center the closed-star lower bound and the lifted-string upper bound give
the full two-point Euclidean cone distance on the entire indicated intrinsic ball. -/
theorem exists_polar_cone_distance (o : K.Point) : ∃ r > 0, ∃ P : K.PolarCoordinates o (12*r),
    ∀ (a b : Ioo (0:ℝ) (12*r)) (u v : K.UnitDirection o),
      dist (P.toBall (some (a,u))).val (P.toBall (some (b,v))).val = angularDist a b (K.linkAngle u v) := by
  obtain ⟨t,ht,⟨P⟩⟩ := K.exists_polar_coordinates o
  obtain ⟨S,hS,_,approx⟩ := K.exists_star_approximation_ball o
  let r := min (12*t) S / 12
  have hr : 0 < r := div_pos (lt_min (mul_pos (by norm_num) ht) hS) (by norm_num)
  have size : 12*r = min (12*t) S := by dsimp [r]; ring
  let Q := P.restrict (mul_pos (by norm_num) hr) (size.trans_le (min_le_left _ _))
  refine ⟨r,hr,Q,fun a b u v ↦ le_antisymm (Q.dist_le_chord K u v a b) ?_⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro L hL
  have sub := Metric.ball_subset_ball (x := o) (size.trans_le (min_le_right _ _))
  obtain ⟨l,string,hl⟩ := approx _ (sub (Q.toBall (some (a,u))).property) _
    (sub (Q.toBall (some (b,v))).property) L hL
  exact (string.development_le K a.property.1.le b.property.1.le (Q.displacement a u)
    (Q.displacement b v)).trans hl.le

end CurvatureSign.FiniteEuclideanComplex
