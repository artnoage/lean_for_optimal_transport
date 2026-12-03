module

public import GradientFlows.Ch7.WassersteinMoments
public import GradientFlows.Ch5.CountableGluing
public import GradientFlows.Ch5.MetricLp

/-!
# Completeness of the Wasserstein space

AGS, *Gradient Flows*, second edition (2008), Proposition 7.1.5, p. 154.
Gluing optimal adjacent plans realizes a controlled Cauchy sequence in a single complete
metric-valued Lᵖ space. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace Function
open scoped ENNReal NNReal

namespace GradientFlows

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

/-- The Wasserstein distance between laws of two metric Lᵖ maps is bounded by the distance
of the representatives on their common probability space. -/
theorem wasserstein_map_le_edist_metricLp {Ω : Type*} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {q : ℝ≥0} [h1 : Fact ((1 : ℝ≥0∞) ≤ q)] {f g : Ω → X}
    (hf : MemMetricLp f q (ρ : Measure Ω)) (hg : MemMetricLp g q (ρ : Measure Ω)) :
    wasserstein (q : ℝ) (ρ.map f) (ρ.map g) ≤ edist hf.toMetricLp hg.toMetricLp := by
  have hp0 : 0 < (q : ℝ) := by exact_mod_cast zero_lt_one.trans_le h1.out
  refine (wasserstein_map_le_of_aemeasurable hp0 ρ hf.aestronglyMeasurable.aemeasurable
    hg.aestronglyMeasurable.aemeasurable).trans_eq ?_
  have h := hf.edist_rpow_toMetricLp hg
  simp only [ofReal_dist_rpow hp0.le] at h
  rw [← h, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

namespace Wasserstein

/-- AGS 7.1.5: if the target metric is complete, the Wasserstein metric on P_p is complete. -/
instance instCompleteSpace [CompleteSpace X] [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)] :
    CompleteSpace (Wasserstein X p) := by
  apply Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ n) (by intro n; positivity)
  intro u hu
  let m := fun n ↦ (u n).toProbabilityMeasure
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  let q : ℝ≥0 := ⟨p, hp0.le⟩
  have hq : 0 < q := hp0
  let : Fact ((1 : ℝ≥0∞) ≤ q) := ⟨by exact_mod_cast hp.out⟩
  have hc : Continuous (distPowCost p : X × X → ℝ≥0∞) := continuous_distPowCost p
  choose α hα using fun n ↦ exists_mem_optimalPlans hX.out hX.out hc.lowerSemicontinuous (m n) (m (n + 1))
  obtain ⟨ρ, hm, he⟩ := exists_gluing_of_tight (X := fun _ ↦ X) id (fun _ ↦ le_rfl) m α
    (fun n ↦ (hα n).1) (fun n ↦ hX.out.isTight _)
  let π := fun (n : ℕ) (x : ℕ → X) ↦ x n
  have hm' (n : ℕ) : (ρ : Measure (ℕ → X)).map (π n) = (m n : Measure X) :=
    congrArg ProbabilityMeasure.toMeasure (hm n)
  obtain ⟨o, -⟩ := (u 0).hasFiniteMoment
  have hπ (n : ℕ) : MemMetricLp (π n) q (ρ : Measure (ℕ → X)) := by
    refine (memMetricLp_iff_lintegral_dist_rpow hq o).2 ⟨(measurable_pi_apply n).aestronglyMeasurable, ?_⟩
    have H := lintegral_edist_rpow_lt_top hp.out (u n).hasFiniteMoment o
    change ∫⁻ x, edist x o ^ p ∂(m n : Measure X) < ⊤ at H
    rw [← hm' n, lintegral_map (show Measurable (fun x : X ↦ edist x o ^ p) from
      (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p)
      (show Measurable (π n) from measurable_pi_apply n)] at H
    change ∫⁻ x, ENNReal.ofReal (dist (π n x) o ^ p) ∂(ρ : Measure (ℕ → X)) < ⊤
    simpa only [ofReal_dist_rpow hp0.le] using H
  have hdist (n : ℕ) : edist (hπ n).toMetricLp (hπ (n + 1)).toMetricLp =
      edist (u n) (u (n + 1)) := by
    have H := (hπ n).edist_rpow_toMetricLp (hπ (n+1))
    have hed : (ρ : Measure (ℕ → X)).map (fun x ↦ (x n, x (n+1))) = (α n : Measure (X × X)) := he n
    have hn := (hα n).2
    rw [planCost, ← hed, lintegral_map (measurable_distPowCost p)
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1)))] at hn
    rw [edist_eq, wasserstein]
    change edist (hπ n).toMetricLp (hπ (n+1)).toMetricLp = (wassersteinPow p (m n) (m (n+1))) ^ (1 / p)
    have hpow : edist (hπ n).toMetricLp (hπ (n+1)).toMetricLp ^ p = wassersteinPow p (m n) (m (n+1)) := by
      change edist (hπ n).toMetricLp (hπ (n+1)).toMetricLp ^ p =
        ∫⁻ x, ENNReal.ofReal (dist (x n) (x (n+1)) ^ p) ∂(ρ : Measure (ℕ → X)) at H
      simp only [ofReal_dist_rpow hp0.le] at H
      exact H.trans hn
    rw [← hpow, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hC := cauchySeq_of_dist_le_of_summable (f := fun n ↦ (hπ n).toMetricLp)
    (fun n ↦ (1 / 2 : ℝ) ^ n) (fun n ↦ by
      rw [dist_edist, hdist n, ← dist_edist]
      exact (hu n n (n+1) le_rfl (Nat.le_succ n)).le) summable_geometric_two
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hC
  let : Nonempty X := ⟨o⟩
  obtain ⟨f, hf, rfl⟩ := F.exists_representative
  have hfμ := (memMetricLp_iff_lintegral_dist_rpow hq o).1 hf
  let ν : Wasserstein X p := ⟨ρ.map f, o, by
    change ∫⁻ y, ENNReal.ofReal (dist y o ^ p) ∂((ρ : Measure (ℕ → X)).map f) < ⊤
    rw [lintegral_map' (show AEMeasurable (fun x : X ↦ ENNReal.ofReal (dist x o ^ p)) _ from
      (ENNReal.measurable_ofReal.comp
        ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp0.le)).measurable).aemeasurable)
      hf.aestronglyMeasurable.aemeasurable]
    exact hfμ.2⟩
  refine ⟨ν, tendsto_iff_edist_tendsto_0.2 ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_edist_tendsto_0.1 hF) (fun _ ↦ bot_le)
  intro n
  have H := wasserstein_map_le_edist_metricLp ρ (hπ n) hf
  change wasserstein p (ρ.map (π n)) (ρ.map f) ≤ _ at H
  rw [show ρ.map (π n) = m n from hm n] at H
  exact H

end Wasserstein

end GradientFlows
