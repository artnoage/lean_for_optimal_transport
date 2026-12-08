module

public import CurvatureSign.Transport.CommonBasePlan
public import CurvatureSign.Transport.CAT0Chords

/-!
# Common-base interpolation in quadratic Wasserstein space

Interpolating the two endpoint particles of a glued law defines a P₂
curve with the prescribed endpoints. Its speed is bounded by the square
root of the expected squared endpoint displacement.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y]

/-- Position at time t of an endpoint pair, keeping the anchor coordinate
in the underlying particle space for the common-base comparison. -/
noncomputable def particlePoint (t : unitInterval) (p : Y × Y × Y) : Y := baseChord p.2.1 p.2.2 t

variable [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]

theorem measurable_particlePoint (C : CAT0On (univ : Set Y)) (t : unitInterval) :
    Measurable (particlePoint (Y := Y) t) :=
  (cat0_endpoint_lipschitz C t.2).continuous.measurable.comp measurable_snd

namespace CommonBasePlan

variable {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) (C : CAT0On (univ : Set Y))

include C in
/-- Each marginal of the particle interpolation has finite second moment. -/
theorem moment_particlePoint (t : unitInterval) :
    HasFiniteMoment 2 ((P.law.map (particlePoint t) : ProbabilityMeasure Y) : Measure Y) := by
  obtain ⟨o⟩ := a.toProbabilityMeasure.nonempty
  have I₀ := integrable_mapped_radius P.law (measurable_fst.comp measurable_snd)
    (P.map_left.symm ▸ μ₀.hasFiniteMoment) o
  have I₁ := integrable_mapped_radius P.law (measurable_snd.comp measurable_snd)
    (P.map_right.symm ▸ μ₁.hasFiniteMoment) o
  have ht := measurable_particlePoint C t
  apply hasFiniteMoment_of_mapped_radius P.law ht o
  apply ((I₀.const_mul (1-(t:ℝ))).add (I₁.const_mul (t:ℝ))).mono'
    ((ht.dist measurable_const).pow_const (2:ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  have B := cat0_anchor_sq C o (baseChord_between p.2.1 p.2.2) t.2
  rw [dist_comm o (baseChord p.2.1 p.2.2 t),dist_comm o p.2.1,dist_comm o p.2.2] at B
  have N := mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)) (sq_nonneg (dist p.2.1 p.2.2))
  simp only [particlePoint,Pi.add_apply,Real.norm_eq_abs,abs_sq,Function.comp_apply]
  linarith only [B,N]

/-- Law of the interpolated particles in Wasserstein space. -/
noncomputable def atTime (t : unitInterval) : Wasserstein Y 2 :=
  ⟨P.law.map (particlePoint t), P.moment_particlePoint C t⟩

theorem atTime_zero : P.atTime C 0 = μ₀ := by
  apply Wasserstein.ext'
  change P.law.map (particlePoint 0) = _
  rw [show particlePoint (Y := Y) 0 = (fun p ↦ p.2.1) from funext fun p ↦
    (baseChord_between p.2.1 p.2.2).2.1]
  exact P.map_left

theorem atTime_one : P.atTime C 1 = μ₁ := by
  apply Wasserstein.ext'
  change P.law.map (particlePoint 1) = _
  rw [show particlePoint (Y := Y) 1 = (fun p ↦ p.2.2) from funext fun p ↦
    (baseChord_between p.2.1 p.2.2).2.2]
  exact P.map_right

variable [CompleteSpace Y]

/-- Time-Lipschitz bound in W₂ with the actual cost of the endpoint coupling. -/
theorem dist_atTime_le (s t : unitInterval) :
    dist (P.atTime C s) (P.atTime C t) ≤ |(t:ℝ)-(s:ℝ)| * Real.sqrt P.modelCost := by
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt P.modelCost_nonneg]
  apply (wasserstein_sq_le_particle_cost P.law (measurable_particlePoint C s)
    (measurable_particlePoint C t) (μ := P.atTime C s) (ν := P.atTime C t) rfl rfl).trans_eq
  rw [modelCost,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  have h := baseChord_between p.2.1 p.2.2
  simp only [particlePoint,h.1.dist_eq s s.2 t t.2,h.2.1,h.2.2,mul_pow]

end CommonBasePlan

end CurvatureSign.Transport

