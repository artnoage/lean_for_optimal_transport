module

public import GradientFlows.Ch7.Wasserstein

/-!
# Convergence of optimal plans to the diagonal

AGS, *Gradient Flows*, second edition (2008), Remark 7.1.6, p. 155. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace GradientFlows

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

omit [SeparableSpace X] in
/-- The product's maximum metric gives a finite p-moment for any plan with finite-moment
marginals. -/
theorem hasFiniteMoment_transportPlan (hp : 1 ≤ p) {μ ν : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) (hν : HasFiniteMoment p (ν : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ ν) :
    HasFiniteMoment p (γ : Measure (X × X)) := by
  obtain ⟨o, -⟩ := id hμ
  have hp0 : 0 ≤ p := by linarith
  let f := fun x ↦ edist x o ^ p
  have hf : Measurable f :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  refine ⟨(o, o), ?_⟩
  simp only [ofReal_dist_rpow hp0, Prod.edist_eq]
  calc
    _ ≤ ∫⁻ z, (f z.1 + f z.2) ∂(γ : Measure (X × X)) := by
      apply lintegral_mono
      intro z
      change max (edist z.1 o) (edist z.2 o) ^ p ≤ f z.1 + f z.2
      rcases le_total (edist z.1 o) (edist z.2 o) with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add
    _ = (∫⁻ x, f x ∂(μ : Measure X)) + ∫⁻ x, f x ∂(ν : Measure X) := by
      rw [lintegral_add_left (f := fun z : X × X ↦ f z.1) (hf.comp measurable_fst), ← hγ.1, ← hγ.2, Measure.fst, Measure.snd,
        lintegral_map hf measurable_fst, lintegral_map hf measurable_snd]
    _ < ⊤ := ENNReal.add_lt_top.2
      ⟨lintegral_edist_rpow_lt_top hp hμ o, lintegral_edist_rpow_lt_top hp hν o⟩

/-- Coupling each pair with its first coordinate repeated bounds its distance to the
diagonal law by its transportation cost. -/
theorem wasserstein_diagonal_le_planCost (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ ν) :
    wasserstein p γ (graphPlan μ id) ≤ (planCost (distPowCost p) γ) ^ (1 / p) := by
  let D := fun z : X × X ↦ (z.1, z.1)
  have hD : γ.map D = graphPlan μ id := by
    apply Subtype.ext
    change (γ : Measure (X × X)).map D = (μ : Measure X).map (fun x ↦ (x, x))
    rw [← hγ.1, Measure.fst, Measure.map_map (show Measurable (fun x : X ↦ (x, x)) from measurable_id.prodMk measurable_id) measurable_fst]
    rfl
  have hid : γ.map id = γ := Subtype.ext (by simp)
  have H := wasserstein_map_le hp γ measurable_id (measurable_fst.prodMk measurable_fst :
    Measurable D)
  rw [hD, hid] at H
  exact H.trans_eq (by simp [planCost, distPowCost, Prod.edist_eq, edist_comm])

/-- Formula (7.1.13), quantitatively: the distance from an optimal plan to the diagonal
is at most the distance between its marginals. -/
theorem wasserstein_diagonal_le_of_optimal (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ optimalPlans (distPowCost p) μ ν) :
    wasserstein p γ (graphPlan μ id) ≤ wasserstein p μ ν := by
  simpa only [hγ.2, wasserstein, wassersteinPow] using wasserstein_diagonal_le_planCost hp hγ.1

/-- AGS 7.1.6. For every choice of optimal plans the whole sequence tends to the diagonal
in the product Wasserstein distance. -/
theorem tendsto_optimalPlans_diagonal (hp : 0 < p) {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} {γs : ℕ → ProbabilityMeasure (X × X)}
    (hμ : Tendsto (fun n ↦ wasserstein p μ (μs n)) atTop (𝓝 0))
    (hγ : ∀ n, γs n ∈ optimalPlans (distPowCost p) μ (μs n)) :
    Tendsto (fun n ↦ wasserstein p (γs n) (graphPlan μ id)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμ (fun _ ↦ bot_le)
    (fun n ↦ wasserstein_diagonal_le_of_optimal hp (hγ n))

end GradientFlows
