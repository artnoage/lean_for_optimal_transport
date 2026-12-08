module

public import CurvatureSign.Complexes.ParticleTurn

/-!
# Observer and potential terms under the joint particle law

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2 MetricFlows
open scoped BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- At every time the lifted potential is exactly the mean of the potential
at the sampled particle position. -/
theorem IsParticleLift.potential_mean {α : ProbabilityMeasure (particleGeodesics X)}
    {ξ : ℝ → Wasserstein X 2} (lift : IsParticleLift α ξ) (ν : ProbabilityMeasure Ω)
    {p : Ω → particleGeodesics X} (hp : Measurable p) (law : ν.map p = α)
    {B : X → ℝ} (hB : Continuous B) (t : unitInterval) :
    wassersteinPotential B (ξ t) = ∫ ω, B (particlePath (p ω) t) ∂ν.toMeasure := by
  rw [wassersteinPotential,← (lift.marginals_and_speed ν hp law).1 t,ProbabilityMeasure.toMeasure_map]
  simpa only [particlePath_at,Function.comp_def] using
    integral_map ((continuous_particleEval t).measurable.comp hp).aemeasurable hB.measurable.aestronglyMeasurable

/-- A continuous potential on a compact base is integrable at every evaluation
of a random particle path. -/
theorem integrable_particle_potential (ν : ProbabilityMeasure Ω) {p : Ω → particleGeodesics X}
    (hp : Measurable p) {B : X → ℝ} (hB : Continuous B) (t : ℝ) :
    Integrable (fun ω ↦ B (particlePath (p ω) t)) ν.toMeasure := by
  let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨B,hB⟩
  apply Integrable.of_bound ((hB.measurable.comp (continuous_particlePath t).measurable).comp hp).aestronglyMeasurable ‖f‖
  exact ae_of_all _ fun ω ↦ f.norm_coe_le_norm (particlePath (p ω) t)

/-- The expected observer cost equals the initial cost along the observer's own
arm, and bounds the outgoing cost at the end of any other prescribed arm. -/
theorem particle_observer_costs {α β : ProbabilityMeasure (particleGeodesics X)}
    {ζ η : ℝ → Wasserstein X 2} (hα : IsParticleLift α ζ) (hβ : IsParticleLift β η)
    (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q) (lp : ν.map p = α) (lq : ν.map q = β) :
    Fsq (η 1) (ζ 1) ≤ ∫ ω, Fsq (particlePath (q ω) 1) (particlePath (p ω) 1) ∂ν.toMeasure ∧
    Fsq (η 1) (η 0) = ∫ ω, Fsq (particlePath (q ω) 1) (particlePath (q ω) 0) ∂ν.toMeasure := by
  have E := (hβ.marginals_and_speed ν hq lq).2
  have L := particle_cross_cost_bound hα hβ ν hp hq lp lq 1 1
  simp only [← particlePath_at,show ((0:unitInterval):ℝ) = 0 by rfl,
    show ((1:unitInterval):ℝ) = 1 by rfl] at E
  simp only [show ((1:unitInterval):ℝ) = 1 by rfl] at L
  simp only [Fsq,integral_const_mul]
  exact ⟨mul_le_mul_of_nonneg_left L (by norm_num),congrArg (fun x : ℝ ↦ 1/2*x) E⟩

end CurvatureSign
