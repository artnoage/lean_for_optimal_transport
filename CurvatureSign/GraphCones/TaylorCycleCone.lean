module

public import CurvatureSign.GraphCones.TaylorCycle

/-!
# The triangular subcone of Taylor's cone

An isometry of links lifts to an isometry of their Euclidean cones. The
circle retraction of the tetrahedral link lifts to a radius-preserving
nonexpansive retraction on the cone.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.PhysicalCone

variable {Γ Λ : Type*}

def coneLift (f : Γ → Λ) (p : PhysicalCone Γ) : PhysicalCone Λ :=
  p.raw.elim (fun _ ↦ apex) (fun q ↦ positive (f q.1,q.2))

theorem coneLift_radius (f : Γ → Λ) (p : PhysicalCone Γ) : radius (coneLift f p) = radius p := by
  rcases p with ⟨_ | _⟩ <;> rfl

theorem coneLift_ray (f : Γ → Λ) (u : Γ) {r : ℝ} (hr : 0 ≤ r) :
    coneLift f (rayPoint u r) = rayPoint (f u) r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint,coneLift,apex]
  · simp only [rayPoint,unitLift,scale_positive hr]
    rfl

variable [MetricSpace Γ] [MetricSpace Λ]

theorem coneLift_nonexpansive (o : Γ) {f : Γ → Λ} (hf : ∀ u v, dist (f u) (f v) ≤ dist u v)
    (p q : PhysicalCone Γ) : dist (coneLift f p) (coneLift f q) ≤ dist p q := by
  let u := baseWithDefault o p
  let v := baseWithDefault o q
  have hr := radius_nonneg p
  have hs := radius_nonneg q
  have hcos := cos_le_cos_of_nonneg_of_le_pi (le_min dist_nonneg pi_pos.le)
    (min_le_right (dist u v) π) (min_le_min_right π (hf u v))
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [← rayPoint_coords o p, ← rayPoint_coords o q, coneLift_ray _ _ hr,coneLift_ray _ _ hs,
    dist_sq_rayPoint _ _ hr hs,dist_sq_rayPoint _ _ hr hs,min_comm π (dist _ _),min_comm π (dist _ _)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hcos (by positivity)) _

theorem coneLift_isometry (o : Γ) {f : Γ → Λ} (hf : Isometry f) : Isometry (coneLift f) := by
  apply Isometry.of_dist_eq
  intro p q
  have hr := radius_nonneg p
  have hs := radius_nonneg q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← rayPoint_coords o p, ← rayPoint_coords o q,coneLift_ray _ _ hr,coneLift_ray _ _ hs,
    dist_sq_rayPoint _ _ hr hs,dist_sq_rayPoint _ _ hr hs,hf.dist_eq]

namespace TetrahedralCycle

variable {l : ℝ} (hl : 0 < l)

theorem cone_embedding_isometry : Isometry (coneLift (embedding hl)) :=
  coneLift_isometry (0 : AddCircle (3*l)) (embedding_isometry hl)

theorem cone_retraction_nonexpansive (p q : PhysicalCone (G hl).Point) :
    dist (coneLift (retraction hl) p) (coneLift (retraction hl) q) ≤ dist p q :=
  coneLift_nonexpansive (vertex hl 0) (retraction_nonexpansive hl) p q

theorem cone_retraction_fixes (p : PhysicalCone (AddCircle (3*l))) :
    coneLift (retraction hl) (coneLift (embedding hl) p) = coneLift (embedding hl) p := by
  rcases p with ⟨_ | ⟨v,r⟩⟩
  · rfl
  · change positive (retraction hl (embedding hl v),r) = positive (embedding hl v,r)
    rw [retraction_fixes hl ⟨v,rfl⟩]

end TetrahedralCycle
end CurvatureSign.GraphCone
