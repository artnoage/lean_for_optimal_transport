module

public import CurvatureSign.Transport.DiffuseTaylorEnergy
public import CurvatureSign.GraphCones.TaylorArrival
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# An interval of paired minimizers on the tetrahedral cone

The anchors form a radial segment. Each has an exact minimizer on either
cycle face. The two images are disjoint segments, and the energy of an output
recovers its radial parameter independently of the face chosen.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone GraphCone
open GraphCone.TetrahedralCycle
open scoped unitInterval

variable (E : TaylorPotential)

/-- Uniform interval coordinate for the radial parameter of the anchors. -/
noncomputable def diffuseParameter (u : I) : ℝ := E.book.epsilon*(1+u)/2

theorem diffuseParameter_bounds (u : I) :
    0 < diffuseParameter E u ∧ diffuseParameter E u ≤ 1/2 ∧
    diffuseParameter E u*(E.book.C+cos E.book.β) < 1 := by
  have P := E.book.epsilon_spec
  have L : 0 < 1+(u:ℝ) := by linarith only [u.2.1]
  have U : diffuseParameter E u ≤ E.book.epsilon := by
    unfold diffuseParameter
    nlinarith only [mul_le_mul_of_nonneg_left u.2.2 P.1.le]
  exact ⟨div_pos (mul_pos P.1 L) (by norm_num),U.trans P.2.1,
    (mul_le_mul_of_nonneg_right U E.book.boundary_gap.le).trans_lt P.2.2⟩

theorem diffuseParameter_injective : Function.Injective (diffuseParameter E) := by
  intro u v h
  apply Subtype.ext
  unfold diffuseParameter at h
  have H : E.book.epsilon*(1+(u:ℝ)) = E.book.epsilon*(1+(v:ℝ)) := by linarith only [h]
  exact add_left_cancel (mul_left_cancel₀ E.book.epsilon_spec.1.ne' H)

noncomputable def diffuseParticleAnchor (s : ℝ) (u : I) : E.Cone :=
  rayPoint (midpoint E.pos) (s*diffuseParameter E u)

noncomputable def diffuseParticlePoint (side : Bool) (s : ℝ) (u : I) : E.Cone :=
  E.cycleChart side (E.book.vector (s*diffuseParameter E u) s)

noncomputable def diffuseParticleCoefficient (u : I) : ℝ := -(1+diffuseParameter E u*cos E.book.β)

private noncomputable abbrev page (side : Bool) := if side then E.book.firstPage else E.book.observerPage

private theorem low_page (side : Bool) : (page E side).val < 2 := by
  cases side
  · change (1:ℕ) < 2
    decide
  · change (0:ℕ) < 2
    decide

private theorem radial {s : ℝ} (hs : 0 ≤ s) (u : I) : 0 ≤ s*diffuseParameter E u :=
  mul_nonneg hs (diffuseParameter_bounds E u).1.le

private theorem anchor_mem {s : ℝ} (hs : 0 ≤ s) (u : I) : E.onCycle (diffuseParticleAnchor E s u) :=
  E.ray_onCycle ⟨_,(triangle_coordinates E.pos).1⟩ (radial E hs u)

private theorem point_mem (side : Bool) (s : ℝ) (u : I) : E.onCycle (diffuseParticlePoint E side s u) :=
  E.cycleChart_mem _ _

private theorem theta_anchor {s : ℝ} (hs : 0 ≤ s) (u : I) :
    E.intoTheta (diffuseParticleAnchor E s u) = E.book.anchor (s*diffuseParameter E u) := by
  unfold TaylorPotential.intoTheta diffuseParticleAnchor
  rw [coneLift_ray _ _ (radial E hs u),coneLift_ray _ _ (radial E hs u),
    ← (triangle_coordinates E.pos).1,phase_embedding,E.book.lowEmbedding_initial]
  rfl

private theorem theta_point (side : Bool) {s : ℝ} (hs : 0 ≤ s) (u : I) :
    E.intoTheta (diffuseParticlePoint E side s u) = E.book.chartPoint (page E side) (s*diffuseParameter E u) s :=
  E.intoTheta_chart side (E.book.vector_mem (radial E hs u) hs)

theorem diffuseParticle_exact (side : Bool) {s : ℝ} (hs : 0 < s) (u : I) :
    IsMMStep (fun y ↦ (E.energy y : EReal)) s (diffuseParticleAnchor E s u) (diffuseParticlePoint E side s u) := by
  apply E.exact_of_onCycle (anchor_mem E hs.le _) (point_mem E side s u) hs
  rw [theta_anchor E hs.le,theta_point E _ hs.le]
  exact E.book.exact_at_page (low_page E side) hs (diffuseParameter_bounds E u).1.le (diffuseParameter_bounds E u).2.2

theorem diffuseParticle_energy (side : Bool) {s : ℝ} (hs : 0 < s) (u : I) :
    E.energy (diffuseParticlePoint E side s u) = s*diffuseParticleCoefficient E u := by
  have reduce : E.energy (diffuseParticlePoint E side s u) = E.book.energy (E.intoTheta (diffuseParticlePoint E side s u)) :=
    E.energy_of_onCycle (point_mem E side s u)
  rw [reduce,theta_point E _ hs.le,
    E.book.active_at_minimizer (low_page E side) hs (diffuseParameter_bounds E u).1.le
      (diffuseParameter_bounds E u).2.2,E.book.component_vector]
  unfold diffuseParticleCoefficient
  ring

theorem diffuseParticle_separate {s : ℝ} (hs : 0 < s) (u v : I) :
    diffuseParticlePoint E true s u ≠ diffuseParticlePoint E false s v := by
  intro eq
  have h := congrArg E.energy eq
  rw [diffuseParticle_energy E _ hs,diffuseParticle_energy E _ hs] at h
  have hc := mul_left_cancel₀ hs.ne' h
  have hparam : diffuseParameter E u = diffuseParameter E v := by
    apply mul_right_cancel₀ E.book.cos_neg.ne
    simpa only [diffuseParticleCoefficient,neg_inj,add_right_inj] using hc
  obtain rfl := diffuseParameter_injective E hparam
  have H := congrArg E.intoTheta eq
  rw [theta_point E _ hs.le,theta_point E _ hs.le] at H
  exact E.book.chartPoint_ne_of_pages (fun he ↦ Nat.zero_ne_one (congrArg Fin.val he))
    (mul_pos hs (diffuseParameter_bounds E u).1) hs H

private theorem horizontal_distance (s : ℝ) (u v : I) :
    dist (E.book.vector (s*diffuseParameter E u) s) (E.book.vector (s*diffuseParameter E v) s) =
      dist (s*diffuseParameter E u) (s*diffuseParameter E v) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    ThetaBook.vector,Real.norm_eq_abs,sq_abs]
  ring

theorem diffuseParticle_dist (side : Bool) {s : ℝ} (hs : 0 ≤ s) (u v : I) :
    dist (diffuseParticlePoint E side s u) (diffuseParticlePoint E side s v) =
      dist (s*diffuseParameter E u) (s*diffuseParameter E v) := by
  rw [E.dist_onCycle (point_mem E side s u) (point_mem E side s v),theta_point E _ hs,theta_point E _ hs,
    ThetaBook.chartPoint,ThetaBook.chartPoint,(E.book.edge _).dist_chart E.book.short.le
      (E.book.vector_mem (radial E hs u) hs) (E.book.vector_mem (radial E hs v) hs)]
  exact horizontal_distance E s u v

theorem diffuseAnchor_dist {s : ℝ} (hs : 0 ≤ s) (u v : I) :
    dist (diffuseParticleAnchor E s u) (diffuseParticleAnchor E s v) =
      dist (s*diffuseParameter E u) (s*diffuseParameter E v) := by
  simpa only [diffuseParticleAnchor,rayPoint,Real.dist_eq,radius_unitLift,mul_one] using
    dist_scale_same_point (radial E hs u) (radial E hs v) (unitLift (midpoint E.pos))

theorem diffuseParticle_radius {s : ℝ} (hs : 0 < s) (side : Bool) (u : I) :
    dist (diffuseParticleAnchor E s u) apex ≤ s/2 ∧ dist (diffuseParticlePoint E side s u) apex ≤ 3*s/2 := by
  have a : dist (diffuseParticleAnchor E s u) apex ≤ s/2 := by
    rw [diffuseParticleAnchor,dist_apex_right,rayPoint,radius_scale (radial E hs.le u),radius_unitLift,mul_one]
    linarith only [mul_le_mul_of_nonneg_left (diffuseParameter_bounds E u).2.1 hs.le]
  have d : dist (diffuseParticlePoint E side s u) (diffuseParticleAnchor E s u) = s := by
    rw [E.dist_onCycle (point_mem E side s u) (anchor_mem E hs.le _),theta_point E _ hs.le,theta_anchor E hs.le]
    exact (E.book.arrival_arms (page E side) (diffuseParameter_bounds E u).1.le hs).1
  refine ⟨a,(dist_triangle _ (diffuseParticleAnchor E s u) apex).trans ?_⟩
  linarith only [a,d]

end CurvatureSign.Transport
