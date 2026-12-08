module

public import CurvatureSign.Complexes.ParticleConcatenation

/-!
# Joining optimal laws on the two subintervals of a Wasserstein geodesic

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter MeasureTheory GradientFlows EVIPaper.Sec2

@[simp] theorem particleTime_zero (a b : unitInterval) : particleTime a b 0 = a := by
  apply Subtype.ext
  simp [particleTime]

@[simp] theorem particleTime_one (a b : unitInterval) : particleTime a b 1 = b := by
  apply Subtype.ext
  simp [particleTime]

/-- Pushing a projected probability law forward once more computes the
corresponding observation under the original joint law. -/
theorem particle_map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {ν : ProbabilityMeasure A} {μ : ProbabilityMeasure B} {f : A → B} (hf : Measurable f)
    (law : ν.map f = μ) {g : B → C} (hg : Measurable g) : ν.map (g ∘ f) = μ.map g := by
  rw [← law]
  exact Subtype.ext (Measure.map_map hg hf).symm

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]

/-- The two endpoint evaluations of a particle law form an optimal coupling. -/
def OptimalParticleEndpoints (ρ : ProbabilityMeasure (particleGeodesics X)) (μ ν : Wasserstein X 2) : Prop :=
  (ρ.map fun p ↦ (particleEval 0 p,particleEval 1 p)) ∈
    optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure

omit [CompactSpace X] in
theorem OptimalParticleEndpoints.marginals {ρ : ProbabilityMeasure (particleGeodesics X)} {μ ν : Wasserstein X 2}
    (h : OptimalParticleEndpoints ρ μ ν) :
    ρ.map (particleEval 0) = μ.toProbabilityMeasure ∧ ρ.map (particleEval 1) = ν.toProbabilityMeasure := by
  have hm (t : unitInterval) := (continuous_particleEval (X := X) t).measurable
  constructor
  · apply Subtype.ext
    have H := h.1.1
    rwa [ProbabilityMeasure.toMeasure_map,Measure.fst_map_prodMk (hm 0) (hm 1)] at H
  · apply Subtype.ext
    have H := h.1.2
    rwa [ProbabilityMeasure.toMeasure_map,Measure.snd_map_prodMk (hm 0) (hm 1)] at H

theorem exists_optimal_particle_endpoints (g : GeodesicSpace X) (μ ν : Wasserstein X 2) :
    ∃ ρ : ProbabilityMeasure (particleGeodesics X), OptimalParticleEndpoints ρ μ ν := by
  obtain ⟨plan,ho⟩ := exists_mem_optimalPlans (inferInstance : Fact (RadonSpace X)).out
    (inferInstance : Fact (RadonSpace X)).out (continuous_distPowCost (X := X) 2).lowerSemicontinuous
    μ.toProbabilityMeasure ν.toProbabilityMeasure
  obtain ⟨ρ,hρ⟩ := exists_particle_law g plan
  exact ⟨ρ,by rwa [OptimalParticleEndpoints,hρ]⟩

/-- At an interior Wasserstein interpolation point, any optimal particle laws
on the two subintervals are the full subpath marginals of one optimal particle law. -/
theorem exists_joined_optimal_particle_law {μ η ν : Wasserstein X 2}
    (u : unitInterval) (hu : 0 < (u:ℝ)) (hu' : (u:ℝ) < 1)
    (left : dist μ η = (u:ℝ)*dist μ ν) (right : dist η ν = (1-(u:ℝ))*dist μ ν)
    {α β : ProbabilityMeasure (particleGeodesics X)}
    (hα : OptimalParticleEndpoints α μ η) (hβ : OptimalParticleEndpoints β η ν) :
    ∃ ρ : ProbabilityMeasure (particleGeodesics X), OptimalParticleEndpoints ρ μ ν ∧
      ρ.map (particleSubpath 0 u) = α ∧ ρ.map (particleSubpath u 1) = β := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  have he (t : unitInterval) := (continuous_particleEval (X := X) t).measurable
  obtain ⟨m,hL,hR,meet⟩ := exists_coupling_equal_readout α β (he 1) (he 0)
    (hα.marginals.2.trans hβ.marginals.1.symm)
  let x (q : particleGeodesics X × particleGeodesics X) := particleEval 0 q.1
  let y (q : particleGeodesics X × particleGeodesics X) := particleEval 1 q.1
  let z (q : particleGeodesics X × particleGeodesics X) := particleEval 1 q.2
  have hx : Measurable x := (he 0).comp measurable_fst
  have hy : Measurable y := (he 1).comp measurable_fst
  have hz : Measurable z := (he 1).comp measurable_snd
  have ly : m.map (fun q ↦ (x q,y q)) = α.map (fun p ↦ (particleEval 0 p,particleEval 1 p)) :=
    particle_map_comp measurable_fst hL ((he 0).prodMk (he 1))
  have rz : m.map (fun q ↦ (y q,z q)) = β.map (fun p ↦ (particleEval 0 p,particleEval 1 p)) := by
    refine (Subtype.ext (Measure.map_congr ?_)).trans (particle_map_comp measurable_snd hR ((he 0).prodMk (he 1)))
    filter_upwards [meet] with q h using Prod.ext h rfl
  have first := particle_cost_eq m hx hy (μ := μ) (ν := η) (by rw [ly]; exact hα)
  have second := particle_cost_eq m hy hz (μ := η) (ν := ν) (by rw [rz]; exact hβ)
  rw [left] at first
  rw [right] at second
  obtain ⟨outer,align⟩ := particle_alignment_of_costs m hx hy hz
    ((particle_map_comp measurable_fst hL (he 0)).trans hα.marginals.1)
    ((particle_map_comp measurable_snd hR (he 1)).trans hβ.marginals.2) hu hu' first second
  obtain ⟨ρ,law⟩ := exists_particle_law_of_aligned_pair u hu hu' m (by
    filter_upwards [meet,align] with q hmeet h
    exact ⟨hmeet,h.1,hmeet ▸ h.2⟩)
  have hs := (particleSubpath_lipschitz (X := X) 0 u).continuous.measurable.prodMk
    (particleSubpath_lipschitz u 1).continuous.measurable
  refine ⟨ρ,?_,(particle_map_comp hs law measurable_fst).trans hL,
    (particle_map_comp hs law measurable_snd).trans hR⟩
  have endLaw := particle_map_comp hs law (hx.prodMk hz)
  simp only [Function.comp_def,x,z,particleSubpath_eval,particleTime_zero,particleTime_one] at endLaw
  rwa [OptimalParticleEndpoints,endLaw]

end CurvatureSign
