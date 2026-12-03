module

public import GradientFlows.Ch7.WassersteinStability
public import GradientFlows.Ch5.NarrowTests

/-!
# Wasserstein convergence, pushforwards, and moments

The moment distance and the narrow implications used in AGS, *Gradient Flows*, second edition
(2008), Proposition 7.1.5, pp. 154–155. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GradientFlows

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

/-- The common source in (7.1.6) can be any probability space, and the two maps need only
be measurable for the completion of its law. -/
theorem wasserstein_map_le_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω] (hp : 0 < p)
    (ρ : ProbabilityMeasure Ω) {f g : Ω → X} (hf : AEMeasurable f (ρ : Measure Ω))
    (hg : AEMeasurable g (ρ : Measure Ω)) :
    wasserstein p (ρ.map f) (ρ.map g) ≤
      (∫⁻ x, edist (f x) (g x) ^ p ∂(ρ : Measure Ω)) ^ (1 / p) := by
  let γ := ρ.map (fun x ↦ (f x, g x))
  have hγ : γ ∈ transportPlans (ρ.map f) (ρ.map g) :=
    ⟨Measure.fst_map_prodMk₀ hf hg, Measure.snd_map_prodMk₀ hf hg⟩
  apply (wasserstein_le_planCost hp hγ).trans_eq
  rw [planCost, ProbabilityMeasure.toMeasure_map,
    lintegral_map' (measurable_distPowCost p).aemeasurable (hf.prodMk hg)]
  rfl

/-- Distance to a point mass is exactly the marginal p-moment around that point. -/
theorem wassersteinPow_dirac_right (p : ℝ) (μ : ProbabilityMeasure X) (o : X) :
    wassersteinPow p μ (diracProba o) = ∫⁻ x, edist x o ^ p ∂(μ : Measure X) := by
  have H (γ : ProbabilityMeasure (X × X)) (hγ : γ ∈ transportPlans μ (diracProba o)) :
      planCost (distPowCost p) γ = ∫⁻ x, edist x o ^ p ∂(μ : Measure X) := by
    rw [planCost, eq_prod_of_snd_eq_dirac (show (γ : Measure (X × X)).snd = Measure.dirac o from hγ.2),
      hγ.1, Measure.prod_dirac, lintegral_map (measurable_distPowCost p)
        (show Measurable (fun x : X ↦ (x, o)) from measurable_id.prodMk measurable_const)]
    rfl
  obtain ⟨γ, hγ⟩ := transportPlans_nonempty μ (diracProba o)
  exact le_antisymm ((kantorovichCost_le_planCost hγ).trans_eq (H γ hγ))
    (le_iInf₂ fun π hπ ↦ (H π hπ).symm.le)

/-- Dirac masses embed isometrically at every positive exponent, including without a
completeness or Radon assumption. -/
theorem wasserstein_dirac_dirac (hp : 0 < p) (x y : X) :
    wasserstein p (diracProba x) (diracProba y) = edist x y := by
  rw [wasserstein, wassersteinPow_dirac_right]
  change (∫⁻ a, edist a y ^ p ∂Measure.dirac x) ^ (1 / p) = _
  rw [lintegral_dirac, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Every Wasserstein moment norm controls its first moment on a probability space. -/
theorem lintegral_edist_le_cost_rpow (hp : 1 ≤ p) (γ : ProbabilityMeasure (X × X)) :
    (∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X))) ≤ (planCost (distPowCost p) γ) ^ (1 / p) := by
  let f := fun z : X × X ↦ dist z.1 z.2
  have hf : AEStronglyMeasurable f (γ : Measure (X × X)) := continuous_dist.aestronglyMeasurable
  let q : ℝ≥0 := ⟨p, by linarith⟩
  have hq : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast hp
  have H := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := (γ : Measure (X × X))) hq
  rw [eLpNorm_one_eq_lintegral_enorm hf, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (zero_lt_one.trans_le hq).ne' ENNReal.coe_ne_top hf] at H
  have hqp : (q : ℝ≥0∞).toReal = p := by exact ENNReal.coe_toReal _
  simpa only [f, Real.enorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg, ← edist_dist,
    hqp, planCost, distPowCost] using H

/-- A bounded Lipschitz test has oscillation between two laws controlled by W_p. -/
theorem edist_integral_le_wasserstein (hX : RadonSpace X) (hp : 1 ≤ p)
    (μ ν : ProbabilityMeasure X) (f : X →ᵇ ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) :
    edist (∫ x, f x ∂(μ : Measure X)) (∫ y, f y ∂(ν : Measure X)) ≤ K * wasserstein p μ ν := by
  obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hX
    (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p).lowerSemicontinuous μ ν
  have hf₁ : ∫ x, f x ∂(μ : Measure X) = ∫ z, f z.1 ∂(γ : Measure (X × X)) := by
    rw [← hγ.1.1, Measure.fst, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  have hf₂ : ∫ y, f y ∂(ν : Measure X) = ∫ z, f z.2 ∂(γ : Measure (X × X)) := by
    rw [← hγ.1.2, Measure.snd, integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  have hi₁ : Integrable (fun z : X × X ↦ f z.1) (γ : Measure (X × X)) :=
    (f.integrable (μ := (γ : Measure (X × X)).fst)).comp_measurable measurable_fst
  have hi₂ : Integrable (fun z : X × X ↦ f z.2) (γ : Measure (X × X)) :=
    (f.integrable (μ := (γ : Measure (X × X)).snd)).comp_measurable measurable_snd
  rw [hf₁, hf₂, edist_eq_enorm_sub, ← integral_sub hi₁ hi₂]
  calc
    _ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂(γ : Measure (X × X)) := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, K * edist z.1 z.2 ∂(γ : Measure (X × X)) := lintegral_mono fun z ↦ by
      simpa only [← edist_eq_enorm_sub] using hf z.1 z.2
    _ ≤ K * wasserstein p μ ν := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, wasserstein, wassersteinPow, ← hγ.2]
      exact mul_le_mul_right (lintegral_edist_le_cost_rpow hp γ) _

/-- Convergence in W_p implies narrow convergence, for arbitrary probability laws with
possibly infinite individual p-moments. -/
theorem tendsto_narrow_of_wasserstein (hX : RadonSpace X) (hp : 1 ≤ p) {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (h : Tendsto (fun n ↦ wasserstein p (μs n) μ) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  apply tendsto_of_forall_lipschitz
  rintro f ⟨K, hK⟩
  rw [tendsto_iff_edist_tendsto_0]
  have H := (ENNReal.continuous_const_mul (a := (K : ℝ≥0∞)) ENNReal.coe_ne_top).continuousAt.tendsto.comp h
  simp only [mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ ↦ bot_le)
    (fun n ↦ edist_integral_le_wasserstein hX hp (μs n) μ f hK)

namespace Wasserstein

/-- The probability concentrated at a point has finite moments at every real exponent. -/
noncomputable def dirac (p : ℝ) (x : X) : Wasserstein X p where
  toProbabilityMeasure := diracProba x
  hasFiniteMoment := ⟨x, by
    change ∫⁻ y, ENNReal.ofReal (dist y x ^ p) ∂Measure.dirac x < ⊤
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top⟩

variable [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]

/-- An isometric embedding of the base space in its Wasserstein space. -/
theorem isometry_dirac : Isometry (dirac (X := X) p) := by
  intro x y
  exact wasserstein_dirac_dirac (by linarith [hp.out]) x y

/-- The p-moment about a fixed base point is continuous in the Wasserstein topology. -/
theorem continuous_lintegral_edist_rpow (o : X) :
    Continuous (fun μ : Wasserstein X p ↦ ∫⁻ x, edist x o ^ p ∂(μ.toProbabilityMeasure : Measure X)) := by
  have hp0 : 0 < p := by linarith [hp.out]
  have H : Continuous (fun μ : Wasserstein X p ↦ edist μ (dirac p o) ^ p) :=
    ENNReal.continuous_rpow_const.comp (continuous_id.edist continuous_const)
  simpa only [edist_eq, dirac, wasserstein_rpow hp0, wassersteinPow_dirac_right] using H

/-- The projection of a Wasserstein law to the narrow space of probability measures is continuous. -/
theorem continuous_toProbabilityMeasure : Continuous (toProbabilityMeasure : Wasserstein X p → _) := by
  apply SeqContinuous.continuous
  intro μs μ H
  exact tendsto_narrow_of_wasserstein hX.out hp.out (tendsto_iff_edist_tendsto_0.1 H)

end Wasserstein

end GradientFlows
