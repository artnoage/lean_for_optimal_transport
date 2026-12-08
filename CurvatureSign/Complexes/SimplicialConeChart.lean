module

public import CurvatureSign.Complexes.SimplicialConeDistance

/-!
# Centered cone charts in a finite Euclidean simplicial complex

The base metric on the directions is the angular string distance capped at π.
This construction also covers disconnected and empty links.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set EVIPaper EVIPaper.PhysicalCone

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point}

/-- Two directions at angular distance zero give the same point at a common positive radius. -/
theorem eq_of_linkAngle_eq_zero {u v : K.UnitDirection o} (h : K.linkAngle u v = 0) : u = v := by
  obtain ⟨r,hr,P,formula⟩ := K.exists_polar_cone_distance o
  let a : Ioo (0:ℝ) (12*r) := ⟨r,hr,by linarith⟩
  have zero := formula a a u v
  rw [h] at zero
  have same := dist_eq_zero.mp (zero.trans (dist_self _))
  have pairs := Option.some.inj (P.toBall.injective (Subtype.ext same))
  exact congrArg Prod.snd pairs

/-- If no angular string of length strictly less than π joins two directions, their
capped angular distance is π. In particular this applies if there is no string at all. -/
theorem linkAngle_eq_pi_of_no_short_string {u v : K.UnitDirection o}
    (h : ∀ l < Real.pi, ¬ K.AngularString o u v l) : K.linkAngle u v = Real.pi := by
  apply (K.linkAngle_mem u v).2.eq_or_lt.resolve_right
  intro hlt
  obtain ⟨l,hl,str⟩ := K.exists_angularString_lt hlt le_rfl
  exact h l hl str

/-- Directions endowed with the capped angular metric. -/
@[ext] structure AngularLink (o : K.Point) where
  direction : K.UnitDirection o

noncomputable instance angularLinkMetricSpace (o : K.Point) : MetricSpace (K.AngularLink o) where
  dist u v := K.linkAngle u.direction v.direction
  dist_self u := K.linkAngle_self u.direction
  dist_comm u v := K.linkAngle_comm u.direction v.direction
  dist_triangle u v w := K.linkAngle_triangle u.direction v.direction w.direction
  eq_of_dist_eq_zero h := AngularLink.ext (K.eq_of_linkAngle_eq_zero h)

theorem AngularLink.dist_eq (u v : K.AngularLink o) : dist u v = K.linkAngle u.direction v.direction :=
  rfl

/-- On rays with no short angular string, going through the apex gives the exact distance. -/
theorem AngularLink.dist_via_apex {u v : K.AngularLink o}
    (h : ∀ l < Real.pi, ¬ K.AngularString o u.direction v.direction l) (a b : Ioi (0:ℝ)) :
    dist (positive (u,a)) (positive (v,b)) = (a:ℝ) + b :=
  dist_positive_of_pi_le _ _ (ge_of_eq (K.linkAngle_eq_pi_of_no_short_string h))

/-- Points above different angular components have distance exactly the sum of their radii. -/
theorem AngularLink.dist_of_different_components {u v : K.AngularLink o}
    (h : ¬ K.InSameAngularComponent u.direction v.direction) (a b : Ioi (0:ℝ)) :
    dist (positive (u,a)) (positive (v,b)) = (a:ℝ) + b :=
  AngularLink.dist_via_apex K (fun _ hl str ↦ h (str.inSameAngularComponent K hl)) a b

variable {R : ℝ} {Γ : Type*} [MetricSpace Γ]

/-- Radius and direction parametrize the whole cone ball, with the center represented by none. -/
def coneBallParameters (f : K.UnitDirection o ≃ Γ) (hR : 0 < R) :
    Option (↥(Ioo (0:ℝ) R) × K.UnitDirection o) ≃ Metric.ball (apex : PhysicalCone Γ) R where
  toFun
    | none => ⟨apex, Metric.mem_ball_self hR⟩
    | some (a,u) => ⟨positive (f u,⟨a.val,a.property.1⟩), by
        simpa only [Metric.mem_ball,dist_apex_right,radius_positive] using a.property.2⟩
  invFun
    | ⟨⟨.inl _⟩,_⟩ => none
    | ⟨⟨.inr (u,a)⟩,h⟩ => some (⟨a.val,a.property,by
        change dist (positive (u,a)) apex < R at h
        simpa only [dist_apex_right,radius_positive] using h⟩,f.symm u)
  left_inv z := by
    rcases z with _ | ⟨a,u⟩
    · rfl
    · change some (a,f.symm (f u)) = some (a,u)
      rw [f.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨⟨_ | ⟨u,a⟩⟩,_⟩
    · rfl
    · apply Subtype.ext
      change positive (f (f.symm u),a) = positive (u,a)
      rw [f.apply_symm_apply]

private theorem cone_dist_positive (f : K.UnitDirection o ≃ Γ)
    (hf : ∀ u v, min (dist (f u) (f v)) Real.pi = K.linkAngle u v)
    (u v : K.UnitDirection o) (a b : Ioi (0:ℝ)) :
    dist (positive (f u,a)) (positive (f v,b)) =
      angularDist a b (K.linkAngle u v) := by
  rw [dist_eq_coneDist,coneDist_eq_angularDist (f u)]
  exact congrArg (angularDist a b) (hf u v)

/-- A link presentation whose metric agrees after truncation at π gives a centered
isometry of the entire intrinsic ball to the apex ball over that presentation. -/
theorem exists_cone_chart_of_link (f : K.UnitDirection o ≃ Γ)
    (hf : ∀ u v, min (dist (f u) (f v)) Real.pi = K.linkAngle u v) : ∃ (r : ℝ) (hr : 0 < r),
    ∃ e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*r),
      (e ⟨o,Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex := by
  obtain ⟨r,hr,P,formula⟩ := K.exists_polar_cone_distance o
  have hR : 0 < 12*r := mul_pos (by norm_num) hr
  let F := K.coneBallParameters f hR
  let E := P.toBall.symm.trans F
  have ev (z) : E (P.toBall z) = F z := congrArg F (P.toBall.symm_apply_apply z)
  have iso : Isometry E := by
    apply Isometry.of_dist_eq
    intro p q
    obtain ⟨x,rfl⟩ := P.toBall.surjective p
    obtain ⟨y,rfl⟩ := P.toBall.surjective q
    rw [ev,ev]
    rcases x with _ | ⟨a,u⟩ <;> rcases y with _ | ⟨b,v⟩
    · simp
    · change dist apex (positive (f v,_)) =
        dist (P.toBall none).val (P.toBall (some (b,v))).val
      rw [P.apex,P.radius,dist_apex_left,radius_positive]
    · change dist (positive (f u,_)) apex =
        dist (P.toBall (some (a,u))).val (P.toBall none).val
      rw [P.apex,dist_comm _ o,P.radius,dist_apex_right,radius_positive]
    · exact (K.cone_dist_positive f hf u v _ _).trans (formula a b u v).symm
  refine ⟨r,hr,⟨E,iso⟩,?_⟩
  change (E ⟨o,_⟩).val = apex
  rw [← show P.toBall none = ⟨o,Metric.mem_ball_self hR⟩ from Subtype.ext P.apex,ev]
  rfl

/-- Every center has a centered isometry from a whole intrinsic ball to a ball in
the Euclidean cone on its capped angular link, including empty and disconnected links. -/
theorem exists_intrinsic_cone_chart (o : K.Point) : ∃ (r : ℝ) (hr : 0 < r),
    ∃ e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone (K.AngularLink o)) (12*r),
      (e ⟨o,Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex :=
  K.exists_cone_chart_of_link (⟨AngularLink.mk,AngularLink.direction,fun _ ↦ rfl,fun _ ↦ rfl⟩ :
    K.UnitDirection o ≃ K.AngularLink o) (fun u v ↦ min_eq_left (K.linkAngle_mem u v).2)

end CurvatureSign.FiniteEuclideanComplex
