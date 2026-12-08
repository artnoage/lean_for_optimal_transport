module

public import CurvatureSign.Complexes.SimplicialPolarCoordinates

/-!
# Restricting intrinsic polar coordinates

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex.PolarCoordinates

open Set

variable {V : Type*} [Fintype V] {K : FiniteEuclideanComplex V}
variable {o : K.Point} {R S : ℝ} (P : K.PolarCoordinates o R)

/-- Restrict a polar chart to any smaller positive radius, keeping each ray and its coordinates. -/
noncomputable def restrict (hS : 0 < S) (hle : S ≤ R) : K.PolarCoordinates o S := by
  let up (a : Ioo (0:ℝ) S) : Ioo (0:ℝ) R := ⟨a.val,a.property.1,a.property.2.trans_le hle⟩
  let f : Option (↥(Ioo (0:ℝ) S) × K.UnitDirection o) → Metric.ball o S
    | none => ⟨o,Metric.mem_ball_self hS⟩
    | some (a,u) => ⟨(P.toBall (some (up a,u))).val, by
        rw [Metric.mem_ball,dist_comm,P.radius]
        exact a.property.2⟩
  have recover (z) :
      P.toBall (z.map (fun au ↦ (up au.1,au.2))) =
        ⟨(f z).val,Metric.ball_subset_ball hle (f z).property⟩ := by
    cases z with
    | none => exact Subtype.ext P.apex
    | some au => rfl
  have hinj : Function.Injective f := by
    intro x y heq
    have hmap : x.map (fun au ↦ (up au.1, au.2)) = y.map (fun au ↦ (up au.1, au.2)) := by
      apply P.toBall.injective
      rw [recover,recover,heq]
    apply Option.map_injective _ hmap
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    exact Prod.ext (Subtype.ext (congrArg (fun p : Ioo (0:ℝ) R × K.UnitDirection o ↦ p.1.val) h))
      (congrArg (fun p : Ioo (0:ℝ) R × K.UnitDirection o ↦ p.2) h)
  have hsurj : Function.Surjective f := by
    intro p
    let q : Metric.ball o R := ⟨p.val,Metric.ball_subset_ball hle p.property⟩
    obtain ⟨z,hz⟩ := P.toBall.surjective q
    cases z with
    | none =>
      exact ⟨none,Subtype.ext (P.apex.symm.trans (congrArg Subtype.val hz))⟩
    | some au =>
      rcases au with ⟨a,u⟩
      have ha : a.val = dist o p.val :=
        (P.radius a u).symm.trans (congrArg (fun z : Metric.ball o R ↦ dist o z.val) hz)
      let a' : Ioo (0:ℝ) S := ⟨a.val,a.property.1,ha.trans_lt ((dist_comm o p.val).trans_lt p.property)⟩
      exact ⟨some (a',u),Subtype.ext (congrArg (fun z : Metric.ball o R ↦ z.val) hz)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,rfl,
    fun a u ↦ P.displacement (up a) u, fun a u ↦ P.radius (up a) u,
    fun a b u ↦ P.sameRay_dist (up a) (up b) u⟩

/-- Evaluation at a positive radius in the restricted chart gives the original point. -/
theorem restrict_apply (hS : 0 < S) (hle : S ≤ R) (a : Ioo (0:ℝ) S) (u : K.UnitDirection o) :
    ((P.restrict hS hle).toBall (some (a,u))).val =
      (P.toBall (some (⟨a.val,a.property.1,a.property.2.trans_le hle⟩,u))).val :=
  Point.ext (((P.restrict hS hle).displacement a u).trans
    (P.displacement ⟨a.val,a.property.1,a.property.2.trans_le hle⟩ u).symm)

end CurvatureSign.FiniteEuclideanComplex.PolarCoordinates
