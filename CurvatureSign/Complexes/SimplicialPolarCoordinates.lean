module

public import CurvatureSign.Complexes.SimplicialDirections

/-!
# Polar coordinates on a ball in the intrinsic simplicial realization

The center and the pairs consisting of a positive radius and an inward unit
direction parametrize the whole ball. Each radial line is isometric.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- Normalize a nonzero radial displacement by its intrinsic length when the
Euclidean radius of the supporting face equals that length. -/
theorem normalized_face_direction (s : K.Face) {o p : K.Point}
    (ho : o.coord ∈ weights s.val) (hp : p.coord ∈ weights s.val)
    (hd : dist o p = K.faceLength s o p) (hpos : 0 < dist o p) :
    K.IsFaceUnitDirection o s ((dist o p)⁻¹ • (p.coord - o.coord)) := by
  have hnorm : ‖evaluate (K.position s) (p.coord - o.coord)‖ = dist o p := by
    rw [map_sub, ← dist_eq_norm, dist_comm]
    exact hd.symm
  refine ⟨ho,(directions s.val).smul_mem _ (sub_mem_directions hp ho),fun i hz ↦ ?_,?_⟩
  · simpa only [Pi.smul_apply,Pi.sub_apply,hz,sub_zero,smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hpos.le) (hp.1 i)
  · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),hnorm,
      inv_mul_cancel₀ hpos.ne']

/-- Polar coordinates as a bijection, with exact distances along a fixed ray. -/
structure PolarCoordinates (o : K.Point) (R : ℝ) where
  toBall : Option (↥(Ioo (0:ℝ) R) × K.UnitDirection o) ≃ Metric.ball o R
  apex : (toBall none).val = o
  displacement : ∀ a u, (toBall (some (a,u))).val.coord = o.coord + (a:ℝ) • u.val
  radius : ∀ a u, dist o (toBall (some (a,u))).val = (a:ℝ)
  sameRay_dist : ∀ a b u, dist (toBall (some (a,u))).val (toBall (some (b,u))).val =
    |(a:ℝ) - (b:ℝ)|

/-- The direction component of the inverse radial map is recovered from the
barycentric displacement and the intrinsic radius. -/
theorem PolarCoordinates.direction_eq {o : K.Point} {R : ℝ} (P : K.PolarCoordinates o R)
    (a : Ioo (0:ℝ) R) (u : K.UnitDirection o) :
    let p := (P.toBall (some (a,u))).val
    u.val = (dist o p)⁻¹ • (p.coord - o.coord) := by
  dsimp only
  rw [P.radius,P.displacement,add_sub_cancel_left,inv_smul_smul₀ a.property.1.ne']

private theorem polarCoordinates_of_bounds (o : K.Point) {R : ℝ} (hR : 0 < R)
    (radial : ∀ p ∈ Metric.ball o R, ∀ s : K.Face, p.coord ∈ weights s.val →
      o.coord ∈ weights s.val ∧ dist o p = K.faceLength s o p)
    (extend : ∀ {s : K.Face} {u : V → ℝ}, K.IsFaceUnitDirection o s u →
      ∀ a ∈ Ico (0:ℝ) R, o.coord + a • u ∈ weights s.val) :
    Nonempty (K.PolarCoordinates o R) := by
  classical
  let A := ↥(Ioo (0:ℝ) R)
  let D := K.UnitDirection o
  have make (a : A) (u : D) : ∃ p : Metric.ball o R,
      p.val.coord = o.coord + (a:ℝ) • u.val ∧ dist o p.val = (a:ℝ) := by
    obtain ⟨s,hs⟩ := u.property
    have hw := extend hs a ⟨a.property.1.le,a.property.2⟩
    let p := K.facePoint s ⟨_,hw⟩
    have h₀ : o.coord = o.coord + (0:ℝ) • u.val := by simp
    have hlen : K.faceLength s o p = (a:ℝ) := by
      rw [K.faceLength_on_ray s h₀ (show p.coord = o.coord + (a:ℝ) • u.val from rfl),
        zero_sub,abs_neg,abs_of_pos a.property.1,hs.unit_norm,mul_one]
    have hp : p ∈ Metric.ball o R := by
      rw [Metric.mem_ball,dist_comm]
      exact (K.dist_le_faceLength s hs.center_mem hw).trans_lt (hlen.trans_lt a.property.2)
    exact ⟨⟨p,hp⟩,rfl,((radial p hp s hw).2).trans hlen⟩
  choose point coord radius using make
  have point_ne (a : A) (u : D) : (point a u).val ≠ o := by
    intro he
    have h := radius a u
    rw [he,dist_self] at h
    exact a.property.1.ne h
  let f : Option (A × D) → Metric.ball o R
    | none => ⟨o,Metric.mem_ball_self hR⟩
    | some (a,u) => point a u
  have hinj : Function.Injective f := by
    rintro (_|⟨a,u⟩) (_|⟨b,v⟩) h
    · rfl
    · exact (point_ne b v (congrArg Subtype.val h.symm)).elim
    · exact (point_ne a u (congrArg Subtype.val h)).elim
    · change point a u = point b v at h
      have hh := congrArg (fun p : Metric.ball o R ↦ dist o p.val) h
      rw [radius,radius] at hh
      have hab : a = b := Subtype.ext hh
      subst b
      have hc := congrArg (fun p : Metric.ball o R ↦ p.val.coord) h
      rw [coord,coord] at hc
      have huv : u = v := Subtype.ext
        (smul_right_injective (V → ℝ) a.property.1.ne' (add_left_cancel hc))
      rw [huv]
  have hsurj : Function.Surjective f := by
    intro p
    by_cases h : p.val = o
    · exact ⟨none,Subtype.ext h.symm⟩
    have hpos : 0 < dist o p.val := dist_pos.mpr (Ne.symm h)
    let a : A := ⟨dist o p.val,hpos,(dist_comm o p.val).trans_lt p.property⟩
    obtain ⟨s,hp⟩ := p.val.supported
    obtain ⟨ho,hd⟩ := radial p.val p.property s hp
    let u : D := ⟨(dist o p.val)⁻¹ • (p.val.coord - o.coord),s,
      K.normalized_face_direction s ho hp hd hpos⟩
    refine ⟨some (a,u),Subtype.ext (Point.ext ?_)⟩
    change (point a u).val.coord = p.val.coord
    rw [coord]
    change o.coord + dist o p.val • (dist o p.val)⁻¹ • (p.val.coord - o.coord) = p.val.coord
    rw [smul_inv_smul₀ hpos.ne',add_sub_cancel]
  refine ⟨⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,rfl,coord,radius,?_⟩⟩
  intro a b u
  change dist (point a u).val (point b u).val = |(a:ℝ) - (b:ℝ)|
  obtain ⟨s,hs⟩ := u.property
  have inFace (t : A) : (point t u).val.coord ∈ weights s.val :=
    coord t u ▸ extend hs t ⟨t.property.1.le,t.property.2⟩
  refine le_antisymm ((K.dist_le_faceLength s (inFace a) (inFace b)).trans_eq ?_) ?_
  · rw [K.faceLength_on_ray s (coord a u) (coord b u),hs.unit_norm,mul_one]
  · have H := abs_dist_sub_le (point a u).val (point b u).val o
    rwa [dist_comm _ o,dist_comm (point b u).val o,radius,radius] at H

/-- Every center has polar coordinates on the full ball of radius 12r, with one
uniform r for all its incident faces and directions. -/
theorem exists_polar_coordinates (o : K.Point) :
    ∃ r > 0, Nonempty (K.PolarCoordinates o (12*r)) := by
  obtain ⟨A,hA,radial⟩ := K.exists_radial_ball o
  obtain ⟨B,hB,extend⟩ := K.exists_direction_extension o
  let R := min A B
  have hR : 0 < R := lt_min hA hB
  refine ⟨R/12,div_pos hR (by norm_num),?_⟩
  rw [show 12*(R/12) = R by ring]
  exact polarCoordinates_of_bounds K o hR
    (fun p hp ↦ radial p (Metric.ball_subset_ball (min_le_left A B) hp))
    (fun hu a ha ↦ extend hu a ⟨ha.1,ha.2.trans_le (min_le_right A B)⟩)

end CurvatureSign.FiniteEuclideanComplex
