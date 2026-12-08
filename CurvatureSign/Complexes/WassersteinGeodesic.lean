module

public import CurvatureSign.Complexes.ParticlePaths
public import EVIPaper.Found.G.GeodesicCriterion

/-!
# Wasserstein geodesic existence over compact geodesic metric spaces

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [BorelSpace X] in
/-- Every probability law on a compact metric space has finite second moment. -/
theorem compactLaw_hasFiniteMoment_two (μ : ProbabilityMeasure X) : HasFiniteMoment 2 (μ : Measure X) := by
  obtain ⟨o⟩ := μ.nonempty
  refine ⟨o, ?_⟩
  let D := Metric.diam (univ : Set X)
  have h : ∀ x : X, ENNReal.ofReal (dist x o ^ (2:ℝ)) ≤ ENNReal.ofReal (D^2) := by
    intro x
    rw [Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ o)) 2)
  exact (lintegral_mono h).trans_lt (by simp)

/-- The Wasserstein point associated to a compact-base probability law. -/
noncomputable def compactWassersteinLaw (μ : ProbabilityMeasure X) : Wasserstein X 2 :=
  ⟨μ, compactLaw_hasFiniteMoment_two μ⟩

private theorem ofReal_wasserstein_dist_sq (μ ν : Wasserstein X 2) :
    ENNReal.ofReal (dist μ ν^2) = wassersteinPow 2 μ.toProbabilityMeasure ν.toProbabilityMeasure := by
  rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, Wasserstein.edist_eq, wasserstein,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The squared separation of two measurable compact-base particles is integrable. -/
theorem integrable_particle_sq_dist (m : ProbabilityMeasure Ω) {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun p ↦ dist (f p) (g p)^2) (m : Measure Ω) := by
  apply Integrable.of_bound ((hf.dist hg).pow_const (2:ℕ)).aestronglyMeasurable
    (Metric.diam (univ : Set X)^2)
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ _) (mem_univ _)) 2

private theorem particle_plan_cost (m : ProbabilityMeasure Ω) {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) :
    planCost (distPowCost 2) (m.map fun p ↦ (f p, g p)) =
      ENNReal.ofReal (∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω)) := by
  have hi := integrable_particle_sq_dist m hf hg
  rw [planCost, ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_distPowCost 2)
    (hf.prodMk hg), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
  apply lintegral_congr
  intro p
  simp only [distPowCost, edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]

/-- A joint law on any measurable particle space bounds the squared Wasserstein
distance of its two marginals by their expected squared separation. -/
theorem particle_cost_bound (m : ProbabilityMeasure Ω) {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) :
    dist (compactWassersteinLaw (m.map f)) (compactWassersteinLaw (m.map g))^2 ≤
      ∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω) := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp
  rw [ofReal_wasserstein_dist_sq, ← particle_plan_cost m hf hg]
  exact kantorovichCost_le_planCost (show (m.map fun p ↦ (f p, g p)) ∈ transportPlans (m.map f) (m.map g)
    from ⟨Measure.fst_map_prodMk hf hg, Measure.snd_map_prodMk hf hg⟩)

/-- An optimal two-time marginal gives equality in the particle cost bound. -/
theorem particle_cost_eq (m : ProbabilityMeasure Ω) {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    {μ ν : Wasserstein X 2} (ho : (m.map fun p ↦ (f p, g p)) ∈
      optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    dist μ ν^2 = ∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω) := by
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp
  rw [ofReal_wasserstein_dist_sq, ← particle_plan_cost m hf hg]
  exact ho.2.symm

/-- A coupling with the correct marginals is optimal whenever its mean squared
particle cost equals the squared Wasserstein distance. -/
theorem particle_optimal_of_cost_eq (m : ProbabilityMeasure Ω) {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) {μ ν : Wasserstein X 2}
    (hμ : m.map f = μ.toProbabilityMeasure) (hν : m.map g = ν.toProbabilityMeasure)
    (cost : dist μ ν^2 = ∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω)) :
    (m.map fun p ↦ (f p,g p)) ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure := by
  constructor
  · rw [← hμ, ← hν]
    exact ⟨Measure.fst_map_prodMk hf hg, Measure.snd_map_prodMk hf hg⟩
  · change planCost _ _ = wassersteinPow 2 _ _
    rw [particle_plan_cost m hf hg, ← ofReal_wasserstein_dist_sq μ ν, cost]

section Paths

variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]

/-- The probability marginal obtained by evaluation at a specified time. -/
noncomputable def particleMarginal (ρ : ProbabilityMeasure (particleGeodesics X)) (t : unitInterval) :
    Wasserstein X 2 := compactWassersteinLaw (ρ.map (particleEval t))

/-- If the endpoints of a particle law form an optimal coupling, its marginals
trace a constant-speed Wasserstein geodesic joining the two prescribed laws. -/
theorem particle_interpolation (ρ : ProbabilityMeasure (particleGeodesics X))
    {μ ν : Wasserstein X 2} (ho : (ρ.map fun γ ↦ (particleEval 0 γ, particleEval 1 γ)) ∈
      optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    IsGeodesicBetween (fun t ↦ particleMarginal ρ (projIcc 0 1 zero_le_one t)) μ ν := by
  have hm (t : unitInterval) := (continuous_particleEval (X := X) t).measurable
  have hμ : particleMarginal ρ 0 = μ := by
    apply Wasserstein.ext'
    apply Subtype.ext
    have H := ho.1.1
    rwa [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk (hm 0) (hm 1)] at H
  have hν : particleMarginal ρ 1 = ν := by
    apply Wasserstein.ext'
    apply Subtype.ext
    have H := ho.1.2
    rwa [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk (hm 0) (hm 1)] at H
  have h₀ : projIcc 0 1 zero_le_one (0:ℝ) = 0 := projIcc_of_mem zero_le_one zero_mem_unit
  have h₁ : projIcc 0 1 zero_le_one (1:ℝ) = 1 := projIcc_of_mem zero_le_one one_mem_unit
  refine ⟨IsGeodesic.of_dist_le ?_, (congrArg (particleMarginal ρ) h₀).trans hμ,
    (congrArg (particleMarginal ρ) h₁).trans hν⟩
  intro s hs t ht
  simp only [h₀, h₁, hμ, hν, projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
  let u : unitInterval := ⟨s,hs⟩
  let v : unitInterval := ⟨t,ht⟩
  have hdist : dist u v = |t-s| := by rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  change dist (particleMarginal ρ u) (particleMarginal ρ v) ≤ _
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow, particle_cost_eq ρ (hm 0) (hm 1) ho]
  apply (particle_cost_bound ρ (hm u) (hm v)).trans_eq
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro γ
  change dist (γ.val u) (γ.val v)^2 = _ * dist (γ.val 0) (γ.val 1)^2
  rw [γ.property u v, hdist, mul_pow]

end Paths

/-- Wasserstein space of order two over any compact geodesic metric space is
geodesic, allowing branching in the base and nonunique optimal couplings. -/
theorem compact_wasserstein_geodesic (g : GeodesicSpace X) : GeodesicSpace (Wasserstein X 2) := by
  let := borel (particleGeodesics X)
  let : BorelSpace (particleGeodesics X) := ⟨rfl⟩
  constructor
  intro μ ν
  obtain ⟨plan, ho⟩ := exists_mem_optimalPlans (inferInstance : Fact (RadonSpace X)).out
    (inferInstance : Fact (RadonSpace X)).out (continuous_distPowCost (X := X) 2).lowerSemicontinuous
    μ.toProbabilityMeasure ν.toProbabilityMeasure
  obtain ⟨ρ, hρ⟩ := exists_particle_law g plan
  exact ⟨_, particle_interpolation ρ (hρ ▸ ho)⟩

end CurvatureSign
