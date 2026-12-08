module

public import GradientFlows.Ch7.WassersteinCompleteness

/-!
# Quadratic costs of joint particle laws on an unbounded metric base

Second moments of the two marginals suffice for integrability of their
squared separation. The expected cost bounds squared Wasserstein distance
and gives equality for an optimal coupling.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows TopologicalSpace
open scoped ENNReal NNReal

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pulling a marginal with finite second moment back to a particle space
gives an integrable squared distance to every reference point. -/
theorem integrable_mapped_radius (m : ProbabilityMeasure Ω) {f : Ω → Y} (hf : Measurable f)
    (hμ : HasFiniteMoment 2 ((m.map f : ProbabilityMeasure Y) : Measure Y)) (o : Y) :
    Integrable (fun p ↦ dist (f p) o^2) (m : Measure Ω) := by
  let g := fun y : Y ↦ dist y o^2
  have hm : Measurable g := by dsimp [g]; fun_prop
  have I : Integrable g ((m.map f : ProbabilityMeasure Y) : Measure Y) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ sq_nonneg (dist y o))]
    simpa only [Real.rpow_two,g] using hμ.lintegral_lt_top (by norm_num) o
  exact (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mp I

/-- A finite particle second moment at one reference point gives a
Wasserstein law for its measurable image. -/
theorem hasFiniteMoment_of_mapped_radius (m : ProbabilityMeasure Ω) {f : Ω → Y} (hf : Measurable f)
    (o : Y) (I : Integrable (fun p ↦ dist (f p) o^2) (m : Measure Ω)) :
    HasFiniteMoment 2 ((m.map f : ProbabilityMeasure Y) : Measure Y) := by
  refine ⟨o,?_⟩
  simp only [Real.rpow_two,ProbabilityMeasure.toMeasure_map]
  rw [lintegral_map (by fun_prop) hf]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg (dist (f p) o))).mp I.2

/-- The expected squared displacement of any coupling of two P₂ laws is
finite even when the base is unbounded. -/
theorem integrable_mapped_distance (m : ProbabilityMeasure Ω) {f g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g)
    (hμ : HasFiniteMoment 2 ((m.map f : ProbabilityMeasure Y) : Measure Y))
    (hν : HasFiniteMoment 2 ((m.map g : ProbabilityMeasure Y) : Measure Y)) :
    Integrable (fun p ↦ dist (f p) (g p)^2) (m : Measure Ω) := by
  obtain ⟨o⟩ := (m.map f).nonempty
  have I := ((integrable_mapped_radius m hf hμ o).const_mul 2).add
    ((integrable_mapped_radius m hg hν o).const_mul 2)
  apply I.mono' ((hf.dist hg).pow_const (2:ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  have T := dist_triangle (f p) o (g p)
  rw [dist_comm o (g p)] at T
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_sq]
  nlinarith only [sq_nonneg (dist (f p) o-dist (g p) o),pow_le_pow_left₀ dist_nonneg T 2]

variable [CompleteSpace Y]

private theorem ofReal_dist_sq (μ ν : Wasserstein Y 2) :
    ENNReal.ofReal (dist μ ν^2) = wassersteinPow 2 μ.toProbabilityMeasure ν.toProbabilityMeasure := by
  rw [ENNReal.ofReal_pow dist_nonneg, ← edist_dist, Wasserstein.edist_eq, wasserstein,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

omit [CompleteSpace Y] in
private theorem plan_cost (m : ProbabilityMeasure Ω) {f g : Ω → Y} (hf : Measurable f) (hg : Measurable g)
    (I : Integrable (fun p ↦ dist (f p) (g p)^2) (m : Measure Ω)) :
    planCost (distPowCost 2) (m.map fun p ↦ (f p,g p)) =
      ENNReal.ofReal (∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω)) := by
  rw [planCost,ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_distPowCost 2) (hf.prodMk hg),
    ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun _ ↦ sq_nonneg _)]
  apply lintegral_congr
  intro p
  simp only [distPowCost,edist_dist,ENNReal.rpow_two,ENNReal.ofReal_pow dist_nonneg]

/-- Any joint law of particles bounds the distance of its P₂ marginals. -/
theorem wasserstein_sq_le_particle_cost (m : ProbabilityMeasure Ω) {f g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g) {μ ν : Wasserstein Y 2}
    (hμ : m.map f = μ.toProbabilityMeasure) (hν : m.map g = ν.toProbabilityMeasure) :
    dist μ ν^2 ≤ ∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω) := by
  have I := integrable_mapped_distance m hf hg (hμ.symm ▸ μ.hasFiniteMoment) (hν.symm ▸ ν.hasFiniteMoment)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp
  rw [ofReal_dist_sq, ← plan_cost m hf hg I, ← hμ, ← hν]
  exact kantorovichCost_le_planCost (show (m.map fun p ↦ (f p,g p)) ∈ transportPlans (m.map f) (m.map g)
    from ⟨Measure.fst_map_prodMk hf hg,Measure.snd_map_prodMk hf hg⟩)

/-- An optimal pair realizes equality with the expected squared displacement. -/
theorem wasserstein_sq_eq_particle_cost (m : ProbabilityMeasure Ω) {f g : Ω → Y}
    (hf : Measurable f) (hg : Measurable g) {μ ν : Wasserstein Y 2}
    (ho : (m.map fun p ↦ (f p,g p)) ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    dist μ ν^2 = ∫ p, dist (f p) (g p)^2 ∂(m : Measure Ω) := by
  have hμ : m.map f = μ.toProbabilityMeasure := by
    apply Subtype.ext
    have H := ho.1.1
    rwa [ProbabilityMeasure.toMeasure_map,Measure.fst_map_prodMk hf hg] at H
  have hν : m.map g = ν.toProbabilityMeasure := by
    apply Subtype.ext
    have H := ho.1.2
    rwa [ProbabilityMeasure.toMeasure_map,Measure.snd_map_prodMk hf hg] at H
  have I := integrable_mapped_distance m hf hg (hμ.symm ▸ μ.hasFiniteMoment) (hν.symm ▸ ν.hasFiniteMoment)
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).mp
  rw [ofReal_dist_sq, ← plan_cost m hf hg I]
  exact ho.2.symm

end CurvatureSign.Transport

