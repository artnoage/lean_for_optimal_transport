module

public import GradientFlows.Ch7.ClippedPotentials
public import GradientFlows.Ch5.Supports
import Mathlib.Tactic

/-!
# Stability for continuous transport costs

The marginal compactness and stability arguments of AGS, *Gradient Flows*, second edition (2008),
Proposition 7.1.3, p. 153. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace GradientFlows

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

/-- Joint narrow lower semicontinuity of the extended Kantorovich cost in the marginals. -/
theorem lowerSemicontinuous_kantorovichCost (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      kantorovichCost c p.1 p.2) := by
  have H : LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure Y ↦
      (kantorovichCost c p.1 p.2 : EReal)) := by
    simp_rw [kantorovichCost_eq_iSup hX hY hc]
    refine lowerSemicontinuous_iSup fun f ↦ lowerSemicontinuous_iSup fun g ↦
      lowerSemicontinuous_iSup fun _ ↦ Continuous.lowerSemicontinuous ?_
    exact continuous_coe_real_ereal.comp
      (((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp continuous_fst).add
        ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp continuous_snd))
  simpa only [Function.comp_def, EReal.toENNReal_coe] using
    EReal.continuous_toENNReal.comp_lowerSemicontinuous H (fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)

omit [SecondCountableTopology X] in
/-- Narrowly convergent marginals give a relatively compact sequence of joint plans. -/
theorem isCompact_closure_range_transportPlans_of_tendsto
    (hX : RadonSpace X) (hY : RadonSpace Y)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    {γs : ℕ → ProbabilityMeasure (X × Y)}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hγ : ∀ n, γs n ∈ transportPlans (μs n) (νs n)) :
    IsCompact (closure (range γs)) := by
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply (hX.isTightMeasureSet_range_of_tendsto hμ).subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, (hγ n).1.symm⟩
  · apply (hY.isTightMeasureSet_range_of_tendsto hν).subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, (hγ n).2.symm⟩

omit [SecondCountableTopology X] in
/-- Narrow limits of joint plans have the limiting marginals. -/
theorem mem_transportPlans_of_tendsto {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} {μs : ℕ → ProbabilityMeasure X}
    {νs : ℕ → ProbabilityMeasure Y} {γs : ℕ → ProbabilityMeasure (X × Y)}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hγ : Tendsto γs atTop (𝓝 γ)) (hp : ∀ n, γs n ∈ transportPlans (μs n) (νs n)) :
    γ ∈ transportPlans μ ν := by
  have hf : (fun n ↦ (γs n).map Prod.fst) = μs := funext fun n ↦ Subtype.ext (hp n).1
  have hs : (fun n ↦ (γs n).map Prod.snd) = νs := funext fun n ↦ Subtype.ext (hp n).2
  have h₁ : γ.map Prod.fst = μ := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map (continuous_fst (X := X) (Y := Y))).continuousAt.tendsto.comp hγ)
    (by simpa only [Function.comp_def, hf] using hμ)
  have h₂ : γ.map Prod.snd = ν := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map (continuous_snd (X := X) (Y := Y))).continuousAt.tendsto.comp hγ)
    (by simpa only [Function.comp_def, hs] using hν)
  exact ⟨congrArg ProbabilityMeasure.toMeasure h₁, congrArg ProbabilityMeasure.toMeasure h₂⟩

/-- Cyclical inequalities on supports pass to a narrow limit for a continuous cost. -/
theorem cMonotone_support_of_tendsto {c : X × Y → ℝ≥0∞} (hc : Continuous c)
    {γ : ProbabilityMeasure (X × Y)} {γs : ℕ → ProbabilityMeasure (X × Y)}
    (hlim : Tendsto γs atTop (𝓝 γ)) (h : ∀ n, CMonotone c (γs n : Measure (X × Y)).support) :
    CMonotone c (γ : Measure (X × Y)).support := by
  intro k z hz σ
  choose q hq hqz using fun i ↦ exists_tendsto_mem_support hlim (hz i)
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun i _ ↦ hc.continuousAt.tendsto.comp (hqz i))
    (tendsto_finsetSum _ fun i _ ↦ hc.continuousAt.tendsto.comp
      ((continuous_fst.continuousAt.tendsto.comp (hqz i)).prodMk_nhds
        (continuous_snd.continuousAt.tendsto.comp (hqz (σ i)))))
  exact Eventually.of_forall fun n ↦ h n k (fun i ↦ q i n) (fun i ↦ hq i n) σ

/-- Every narrow limit of optimal plans with finite continuous costs is optimal, even if the
limiting marginals have infinite moments. No uniform bound on the costs is needed. -/
theorem mem_optimalPlans_of_tendsto_continuous {c : X × Y → ℝ≥0∞}
    (hc : Continuous c) (hfin : ∀ z, c z ≠ ⊤)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)}
    {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    {γs : ℕ → ProbabilityMeasure (X × Y)}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hγ : Tendsto γs atTop (𝓝 γ)) (hp : ∀ n, γs n ∈ optimalPlans c (μs n) (νs n))
    (hcost : ∀ n, planCost c (γs n) ≠ ⊤) : γ ∈ optimalPlans c μ ν :=
  mem_optimalPlans_of_cMonotone_continuous hc hfin
    (mem_transportPlans_of_tendsto hμ hν hγ (fun n ↦ (hp n).1))
    (ae_iff.2 (Measure.measure_compl_support (μ := (γ : Measure (X × Y)))))
    (cMonotone_support_of_tendsto hc hγ fun n ↦ cMonotone_support_of_mem_optimalPlans
      hc hfin (hp n) (hcost n))

end GradientFlows
