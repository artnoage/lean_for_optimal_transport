module

public import CurvatureSign.Complexes.SimplicialLinkAngle
public import CurvatureSign.Complexes.SimplicialPolarRestriction
public import EVIPaper.Found.G.PhysicalMetric

/-!
# Lower bound for developing strings across incident simplices

An angular shortcut in the full link may shorten even the chord of one face.
The planar cone triangle inequality bounds the chord for the link angle by
the sum of the Euclidean lengths along any closed-star string.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace InnerProductGeometry EVIPaper.Sec2 EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o p q : K.Point} {s : K.Face}

/-- A point on a represented ray belongs to every simplex representing this direction. -/
theorem IsFaceUnitDirection.ray_mem {u : V → ℝ} (hu : K.IsFaceUnitDirection o s u)
    {a : ℝ} (hp : p.coord = o.coord + a • u) : p.coord ∈ weights s.val := by
  obtain ⟨_,hs⟩ := p.supported
  exact ⟨hs.1, hs.2.1, fun i hi ↦ by rw [hp]; simp [hu.center_mem.2.2 i hi,hu.tangent.2 i hi]⟩

private theorem direction_in_face {a : ℝ} (ha : 0 < a) {u : K.UnitDirection o}
    (ho : o.coord ∈ weights s.val) (hp : p.coord ∈ weights s.val)
    (repr : p.coord = o.coord + a • u.val) : K.IsFaceUnitDirection o s u.val := by
  obtain ⟨_,hu⟩ := u.property
  apply hu.on_shared_face K ho
  have h := (directions s.val).smul_mem a⁻¹ (sub_mem_directions hp ho)
  rwa [repr,add_sub_cancel_left,inv_smul_smul₀ ha.ne'] at h

private theorem exists_ray_repr (ho : o.coord ∈ weights s.val) (hp : p.coord ∈ weights s.val)
    (defaultDir : K.UnitDirection o) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ u : K.UnitDirection o, p.coord = o.coord + a • u.val := by
  by_cases he : o = p
  · subst p
    exact ⟨0,le_rfl,defaultDir,by simp⟩
  let a := K.faceLength s o p
  have ha : 0 < a := (dist_pos.mpr he).trans_le (K.dist_le_faceLength s ho hp)
  let u := a⁻¹ • (p.coord - o.coord)
  have hn : ‖evaluate (K.position s) (p.coord-o.coord)‖ = a := by
    rw [map_sub,← dist_eq_norm,dist_comm]
    rfl
  have hu : K.IsFaceUnitDirection o s u := by
    refine ⟨ho,(directions s.val).smul_mem _ (sub_mem_directions hp ho),fun i hz ↦ ?_,?_⟩
    · simpa only [u,Pi.smul_apply,Pi.sub_apply,hz,sub_zero,smul_eq_mul] using
        mul_nonneg (inv_nonneg.mpr ha.le) (hp.1 i)
    · simp only [u,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),hn,
        inv_mul_cancel₀ ha.ne']
  exact ⟨a,ha.le,⟨u,s,hu⟩,by simp only [u,smul_inv_smul₀ ha.ne',add_sub_cancel]⟩

private theorem radial_length (ho : o.coord ∈ weights s.val) (hp : p.coord ∈ weights s.val)
    (u : K.UnitDirection o) {a : ℝ} (ha : 0 ≤ a) (repr : p.coord = o.coord + a • u.val) :
    K.faceLength s o p = a := by
  rw [K.faceLength_on_ray s (show o.coord = o.coord + (0:ℝ) • u.val by simp) repr,
    zero_sub,abs_neg,abs_of_nonneg ha]
  obtain rfl | hpos := ha.eq_or_lt
  · exact zero_mul _
  · rw [(direction_in_face K hpos ho hp repr).unit_norm,mul_one]

/-- Law of cosines for the Euclidean length contributed by one face of a string. -/
theorem faceLength_eq_angularDist {u v : V → ℝ} (hu : K.IsFaceUnitDirection o s u)
    (hv : K.IsFaceUnitDirection o s v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p.coord = o.coord + a • u) (hq : q.coord = o.coord + b • v) :
    K.faceLength s p q = angularDist a b (K.faceAngle s u v) := by
  apply eq_of_sq_eq_sq dist_nonneg (angularDist_nonneg _ _ _)
  simp only [hp,hq,map_add,map_smul,dist_eq_norm,add_sub_add_left_eq_sub,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    real_inner_smul_left,real_inner_smul_right,angularDist_sq,faceAngle,cos_angle,
    hu.unit_norm,hv.unit_norm,mul_one,div_one]
  ring

private theorem angularDist_le_faceLength (ho : o.coord ∈ weights s.val)
    (hp : p.coord ∈ weights s.val) (hq : q.coord ∈ weights s.val) {u v : K.UnitDirection o}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (px : p.coord = o.coord + a • u.val)
    (qy : q.coord = o.coord + b • v.val) :
    angularDist a b (K.linkAngle u v) ≤ K.faceLength s p q := by
  obtain rfl | hapos := ha.eq_or_lt
  · have he : p = o := Point.ext (by simpa only [zero_smul,add_zero] using px)
    subst p
    rw [radial_length K ho hq v hb qy]
    exact le_of_eq (eq_of_sq_eq_sq (angularDist_nonneg _ _ _) hb (by simp [angularDist_sq]))
  obtain rfl | hbpos := hb.eq_or_lt
  · have he : q = o := Point.ext (by simpa only [zero_smul,add_zero] using qy)
    subst q
    rw [show K.faceLength s p o = K.faceLength s o p from dist_comm _ _,
      radial_length K ho hp u hapos.le px]
    exact le_of_eq (eq_of_sq_eq_sq (angularDist_nonneg _ _ _) hapos.le (by simp [angularDist_sq]))
  have hu := direction_in_face K hapos ho hp px
  have hv := direction_in_face K hbpos ho hq qy
  rw [K.faceLength_eq_angularDist hu hv hapos.le hbpos.le px qy]
  exact angularDist_mono hapos.le hbpos.le (K.linkAngle_mem u v).1 (angle_le_pi _ _)
    (K.linkAngle_le_string (AngularString.single K s hu hv))

/-- Developing a string gives a lower bound for its length using the intrinsic capped angle.
The join points may lie anywhere in the closed star and may coincide with the center. -/
theorem StarString.development_le {o x y : K.Point} {l : ℝ} (h : K.StarString o x y l)
    {u v : K.UnitDirection o} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x.coord = o.coord + a • u.val) (hy : y.coord = o.coord + b • v.val) :
    angularDist a b (K.linkAngle u v) ≤ l := by
  induction h generalizing a u with
  | nil p =>
    obtain ⟨s,hs⟩ := u.property
    have hp := hs.ray_mem K hx
    simpa only [faceLength,dist_self] using angularDist_le_faceLength K hs.center_mem hp hp ha hb hx hy
  | @cons p q z l s ho hp hq tail ih =>
    obtain ⟨c,hc,w,repr⟩ := exists_ray_repr K ho hq u
    have first := angularDist_le_faceLength K ho hp hq ha hc hx repr
    have rest := ih hc repr hy
    exact (angularDist_triangle ha hc hb (K.linkAngle_mem u w) (K.linkAngle_mem w v)
      (K.linkAngle_mem u v) (K.linkAngle_triangle u w v)).trans (add_le_add first rest)

end CurvatureSign.FiniteEuclideanComplex
