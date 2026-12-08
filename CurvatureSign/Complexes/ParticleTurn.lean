module

public import CurvatureSign.Complexes.ParticleFatou
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Comparing expected particle turns with the Wasserstein turn

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The squared turn and the turn itself are both integrable under a joint
probability law on two paths with almost surely equal origins. -/
theorem integrable_particle_turn (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q)
    (origin : ∀ᵐ ω ∂ν.toMeasure, particlePath (p ω) 0 = particlePath (q ω) 0) :
    Integrable (fun ω ↦ DeltaSq (particlePath (p ω)) (particlePath (q ω))) ν.toMeasure ∧
    Integrable (fun ω ↦ sqrt (DeltaSq (particlePath (p ω)) (particlePath (q ω)))) ν.toMeasure := by
  let d (ω : Ω) := DeltaSq (particlePath (p ω)) (particlePath (q ω))
  have energy {r : Ω → particleGeodesics X} (hr : Measurable r) :=
    integrable_particle_sq_dist ν ((continuous_particlePath 0).measurable.comp hr)
      ((continuous_particlePath 1).measurable.comp hr)
  have hd : Integrable d ν.toMeasure :=
    ((energy hp).add (energy hq)).add ((integrable_particle_upProd ν hp hq origin).const_mul 2)
  refine ⟨hd,?_⟩
  apply ((integrable_const (1:ℝ)).add hd).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable hd.1)
  filter_upwards [origin] with ω eq
  have hn : 0 ≤ d ω := DeltaSq_nonneg (particlePath_geodesic _) (particlePath_geodesic _) eq
  change ‖sqrt (d ω)‖ ≤ 1 + d ω
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  nlinarith only [Real.sq_sqrt hn,sq_nonneg (sqrt (d ω)-1),hn]

/-- The expectation of the squared particle turn is at most the squared turn
of the Wasserstein arms. Jensen's inequality gives the corresponding estimate
for the expectation of the particle turn. -/
theorem integral_particle_turn_le {α β : ProbabilityMeasure (particleGeodesics X)}
    {ξ η : ℝ → Wasserstein X 2} (hα : IsParticleLift α ξ) (hβ : IsParticleLift β η)
    (gξ : IsGeodesic ξ) (gη : IsGeodesic η) (eq : ξ 0 = η 0)
    (ν : ProbabilityMeasure Ω) {p q : Ω → particleGeodesics X}
    (hp : Measurable p) (hq : Measurable q) (lp : ν.map p = α) (lq : ν.map q = β)
    (origin : ∀ᵐ ω ∂ν.toMeasure, particlePath (p ω) 0 = particlePath (q ω) 0) :
    (∫ ω, DeltaSq (particlePath (p ω)) (particlePath (q ω)) ∂ν.toMeasure) ≤ DeltaSq ξ η ∧
    (∫ ω, sqrt (DeltaSq (particlePath (p ω)) (particlePath (q ω))) ∂ν.toMeasure) ≤ sqrt (DeltaSq ξ η) := by
  let d (ω : Ω) := DeltaSq (particlePath (p ω)) (particlePath (q ω))
  have hP := integrable_particle_upProd ν hp hq origin
  have P := integral_particle_upProd_le hα hβ gξ gη eq ν hp hq lp lq origin
  have speed {γ : ℝ → Wasserstein X 2} {ρ : ProbabilityMeasure (particleGeodesics X)}
      (h : IsParticleLift ρ γ) {r : Ω → particleGeodesics X} (hr : Measurable r) (law : ν.map r = ρ) :
      dist (γ 0) (γ 1)^2 = ∫ ω, dist (particlePath (r ω) 0) (particlePath (r ω) 1)^2 ∂ν.toMeasure := by
    simpa only [← particlePath_at,show ((0:unitInterval):ℝ) = 0 by rfl,
      show ((1:unitInterval):ℝ) = 1 by rfl] using (h.marginals_and_speed ν hr law).2
  have A := speed hα hp lp
  have B := speed hβ hq lq
  have energy {r : Ω → particleGeodesics X} (hr : Measurable r) :=
    integrable_particle_sq_dist ν ((continuous_particlePath 0).measurable.comp hr)
      ((continuous_particlePath 1).measurable.comp hr)
  have hleft := energy hp
  have hright := energy hq
  simp only [Function.comp_def] at hleft hright
  have hsum := integral_add (hleft.add hright) (hP.const_mul 2)
  simp only [Pi.add_apply] at hsum
  have sqbound : (∫ ω, d ω ∂ν.toMeasure) ≤ DeltaSq ξ η := by
    unfold d DeltaSq
    rw [hsum,integral_add hleft hright,integral_const_mul,← A,← B]
    linarith only [P]
  have hi := integrable_particle_turn ν hp hq origin
  have nonneg : ∀ᵐ ω ∂ν.toMeasure, d ω ∈ Ici (0:ℝ) :=
    origin.mono fun ω h ↦ DeltaSq_nonneg (particlePath_geodesic _) (particlePath_geodesic _) h
  have jensen := Real.strictConcaveOn_sqrt.concaveOn.le_map_integral Real.continuous_sqrt.continuousOn
    isClosed_Ici nonneg hi.1 hi.2
  exact ⟨sqbound,jensen.trans (Real.sqrt_le_sqrt sqbound)⟩

end CurvatureSign
