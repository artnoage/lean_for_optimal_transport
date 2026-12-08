module

public import CurvatureSign.Complexes.IntrinsicRadius
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Unit directions in the incident Euclidean simplices

A direction is a barycentric displacement of sum zero. At each zero coordinate
of the center it points into the simplex. Its length is measured in the Euclidean
placement of the simplex.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EuclideanFace
open scoped NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- Inward unit vectors of a placed simplex at the center, in global coordinates. -/
structure IsFaceUnitDirection (o : K.Point) (s : K.Face) (u : V → ℝ) : Prop where
  center_mem : o.coord ∈ weights s.val
  tangent : u ∈ directions s.val
  inward : ∀ i, o.coord i = 0 → 0 ≤ u i
  unit_norm : ‖evaluate (K.position s) u‖ = 1

/-- Directions shared by two faces have a single barycentric coordinate vector. -/
def UnitDirection (o : K.Point) :=
  {u : V → ℝ // ∃ s : K.Face, K.IsFaceUnitDirection o s u}

/-- All inward unit vectors, in all the incident simplices, extend to the same
positive radius. This also applies at a vertex and along a bare edge. -/
theorem exists_direction_extension (o : K.Point) :
    ∃ R > 0, ∀ {s : K.Face} {u : V → ℝ}, K.IsFaceUnitDirection o s u →
      ∀ a ∈ Ico (0:ℝ) R, o.coord + a • u ∈ weights s.val := by
  classical
  choose C hC using fun s : K.Face ↦ direction_norm_bound s.val (K.position s) (K.independent s)
  let M := (Finset.univ.sup C : ℝ≥0)
  let P := {i : V // 0 < o.coord i}
  let U : Set ℝ := ⋂ i : P, {a : ℝ | a * (M:ℝ) < o.coord i.val}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun _ ↦
    isOpen_lt (continuous_id.mul continuous_const) continuous_const
  have hzero : (0:ℝ) ∈ U := mem_iInter.mpr fun i ↦ by
    change 0*(M:ℝ) < o.coord i.val
    simpa only [zero_mul] using i.property
  obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨R,hR,fun {s u} hu a ha ↦ ?_⟩
  have hb : a ∈ U := by
    apply sub
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ha.1] using ha.2
  have hnorm : ‖u‖ ≤ (M:ℝ) := by
    have h := hC s u hu.tangent
    rw [hu.unit_norm, mul_one] at h
    exact h.trans (show (C s:ℝ) ≤ M from Finset.le_sup (f := C) (Finset.mem_univ s))
  refine ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · change 0 ≤ o.coord i + a*u i
    rcases (hu.center_mem.1 i).eq_or_lt with hz | hpos
    · rw [← hz, zero_add]
      exact mul_nonneg ha.1 (hu.inward i hz.symm)
    · have hsmall : a*(M:ℝ) < o.coord i := mem_iInter.mp hb (⟨i,hpos⟩ : P)
      have hcoord : |u i| ≤ (M:ℝ) := (norm_le_pi_norm u i).trans hnorm
      linarith only [hsmall, mul_le_mul_of_nonneg_left (abs_le.mp hcoord).1 ha.1]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hu.tangent.1, hu.center_mem.2.1, mul_zero, add_zero]
  · simp [hu.center_mem.2.2 i hi, hu.tangent.2 i hi]

/-- Euclidean distance along one barycentric ray in the chosen placement. -/
theorem faceLength_on_ray (s : K.Face) {o p q : K.Point} {u : V → ℝ} {a b : ℝ}
    (hp : p.coord = o.coord + a • u) (hq : q.coord = o.coord + b • u) :
    K.faceLength s p q = |a-b| * ‖evaluate (K.position s) u‖ := by
  simp only [faceLength,hp,hq,map_add,map_smul,dist_eq_norm,add_sub_add_left_eq_sub,
    ← sub_smul,norm_smul,Real.norm_eq_abs]

private theorem ray_mem_shared {o : K.Point} {s t : K.Face} {u : V → ℝ} {a : ℝ}
    (hp : o.coord + a • u ∈ weights s.val) (ho : o.coord ∈ weights t.val)
    (hu : u ∈ directions t.val) : o.coord + a • u ∈ weights t.val :=
  ⟨hp.1,hp.2.1,fun i hi ↦ by simp [ho.2.2 i hi,hu.2 i hi]⟩

/-- Every direction in the common tangent face has the same unit normalization
in both Euclidean placements. -/
theorem IsFaceUnitDirection.on_shared_face {o : K.Point} {s t : K.Face} {u : V → ℝ}
    (hs : K.IsFaceUnitDirection o s u) (ho : o.coord ∈ weights t.val)
    (hu : u ∈ directions t.val) : K.IsFaceUnitDirection o t u := by
  obtain ⟨R,hR,extend⟩ := K.exists_direction_extension o
  let a := R/2
  have ha : a ∈ Ioo (0:ℝ) R := ⟨half_pos hR,half_lt_self hR⟩
  have hps := extend hs a ⟨ha.1.le,ha.2⟩
  have hpt := ray_mem_shared K hps ho hu
  let p := K.facePoint s ⟨_,hps⟩
  have H := K.faceLength_eq_on_inter s t (x := o) (y := p) hs.center_mem ho hps hpt
  have h₀ : o.coord = o.coord + (0:ℝ) • u := by simp
  have hp : p.coord = o.coord + a • u := rfl
  rw [K.faceLength_on_ray s h₀ hp, K.faceLength_on_ray t h₀ hp, hs.unit_norm] at H
  refine ⟨ho,hu,hs.inward,mul_left_cancel₀ ?_ H.symm⟩
  simpa only [zero_sub,abs_neg,abs_of_pos ha.1] using ha.1.ne'

/-- The Euclidean spherical angle between two directions in a shared face
agrees in the two placements, even before a metric is put on the full link. -/
theorem face_angle_eq_on_inter {o : K.Point} {s t : K.Face} {u v : V → ℝ}
    (us : K.IsFaceUnitDirection o s u) (vs : K.IsFaceUnitDirection o s v)
    (ho : o.coord ∈ weights t.val) (ut : u ∈ directions t.val) (vt : v ∈ directions t.val) :
    InnerProductGeometry.angle (evaluate (K.position s) u) (evaluate (K.position s) v) =
      InnerProductGeometry.angle (evaluate (K.position t) u) (evaluate (K.position t) v) := by
  obtain ⟨R,hR,extend⟩ := K.exists_direction_extension o
  let a := R/2
  have ha : a ∈ Ioo (0:ℝ) R := ⟨half_pos hR,half_lt_self hR⟩
  have pu := extend us a ⟨ha.1.le,ha.2⟩
  have pv := extend vs a ⟨ha.1.le,ha.2⟩
  have chord := K.faceLength_eq_on_inter s t (x := K.facePoint s ⟨_,pu⟩)
    (y := K.facePoint s ⟨_,pv⟩) pu (ray_mem_shared K pu ho ut) pv (ray_mem_shared K pv ho vt)
  simp only [faceLength,facePoint,map_add,map_smul,dist_eq_norm,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul] at chord
  have hsep := mul_left_cancel₀ (norm_ne_zero_iff.mpr ha.1.ne') chord
  simp only [InnerProductGeometry.angle,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    us.unit_norm, vs.unit_norm, (us.on_shared_face K ho ut).unit_norm,
    (vs.on_shared_face K ho vt).unit_norm, hsep]

end CurvatureSign.FiniteEuclideanComplex
