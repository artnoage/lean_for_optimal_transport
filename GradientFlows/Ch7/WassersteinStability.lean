module

public import GradientFlows.Ch7.PlanStability
public import GradientFlows.Ch7.Wasserstein

/-!
# Stability of optimal Wasserstein plans

AGS, *Gradient Flows*, second edition (2008), Proposition 7.1.3, p. 153.
In (7.1.10) the integral is the p-th power of the distance. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace GradientFlows

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

/-- The minimum transportation cost is jointly narrowly lower semicontinuous. -/
theorem lowerSemicontinuous_wassersteinPow (hX : RadonSpace X) (p : ℝ) :
    LowerSemicontinuous (fun z : ProbabilityMeasure X × ProbabilityMeasure X ↦
      wassersteinPow p z.1 z.2) :=
  lowerSemicontinuous_kantorovichCost hX hX
    (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p).lowerSemicontinuous

/-- Joint narrow lower semicontinuity of the extended Wasserstein distance. -/
theorem lowerSemicontinuous_wasserstein (hX : RadonSpace X) (hp : 0 ≤ p) :
    LowerSemicontinuous (fun z : ProbabilityMeasure X × ProbabilityMeasure X ↦
      wasserstein p z.1 z.2) :=
  ENNReal.continuous_rpow_const.comp_lowerSemicontinuous (lowerSemicontinuous_wassersteinPow hX p)
    (fun _ _ h ↦ ENNReal.rpow_le_rpow h (one_div_nonneg.2 hp))

/-- Lower semicontinuity along a convergent family, for an extended nonnegative cost. -/
theorem ennreal_le_liminf_of_lowerSemicontinuous {A I : Type*} [TopologicalSpace A]
    {f : A → ℝ≥0∞} (hf : LowerSemicontinuous f) {l : Filter I} {u : I → A} {a : A}
    (hu : Tendsto u l (𝓝 a)) : f a ≤ liminf (f ∘ u) l := by
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  exact le_liminf_of_le (by isBoundedDefault) ((hu.eventually (hf a b hb)).mono fun _ h ↦ h.le)

/-- AGS 7.1.3, corrected (7.1.10). The plans are relatively compact, every subsequential
limit is optimal, and its cost is bounded by the liminf along the entire original sequence.
Individual costs may grow without a uniform bound. -/
theorem wasserstein_optimalPlans_stability (hX : RadonSpace X) (hp : 0 < p)
    {μ ν : ProbabilityMeasure X} {μs νs : ℕ → ProbabilityMeasure X}
    {γs : ℕ → ProbabilityMeasure (X × X)} (hμ : Tendsto μs atTop (𝓝 μ))
    (hν : Tendsto νs atTop (𝓝 ν)) (hγ : ∀ n, γs n ∈ optimalPlans (distPowCost p) (μs n) (νs n))
    (hcost : ∀ n, planCost (distPowCost p) (γs n) ≠ ⊤) :
    IsCompact (closure (range γs)) ∧ ∀ {s : ℕ → ℕ}, StrictMono s →
      ∀ {γ : ProbabilityMeasure (X × X)}, Tendsto (γs ∘ s) atTop (𝓝 γ) →
        γ ∈ optimalPlans (distPowCost p) μ ν ∧
        wasserstein p μ ν ^ p = planCost (distPowCost p) γ ∧
        planCost (distPowCost p) γ ≤ liminf (fun n ↦ wasserstein p (μs n) (νs n) ^ p) atTop := by
  refine ⟨isCompact_closure_range_transportPlans_of_tendsto hX hX hμ hν (fun n ↦ (hγ n).1), ?_⟩
  intro s hs γ hlim
  have H := mem_optimalPlans_of_tendsto_continuous
    (show Continuous (distPowCost p : X × X → ℝ≥0∞) from continuous_distPowCost p)
    (distPowCost_ne_top hp.le) (hμ.comp hs.tendsto_atTop) (hν.comp hs.tendsto_atTop)
    hlim (fun n ↦ hγ (s n)) (fun n ↦ hcost (s n))
  simp only [wasserstein_rpow hp]
  exact ⟨H, H.2.symm, H.2.le.trans (ennreal_le_liminf_of_lowerSemicontinuous
    (lowerSemicontinuous_wassersteinPow hX p) (hμ.prodMk_nhds hν))⟩

end GradientFlows
