module

public import GradientFlows.Ch7.WassersteinMoments
public import GradientFlows.Ch5.PlanIntegrability

/-!
# Narrow and Wasserstein convergence

AGS, *Gradient Flows*, second edition (2008), Proposition 7.1.5, (7.1.12), pp. 154–155.
Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace GradientFlows

/-- Uniform integrability of a function of one marginal pulls back to arbitrary joint laws
whose corresponding marginal belongs to the given family. -/
theorem UnifIntegrableWRT.comp_of_map_mem {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {g : B → ℝ≥0∞} (hg : Measurable g) {K : Set (Measure B)} (hK : UnifIntegrableWRT g K)
    {f : A → B} (hf : Measurable f) {S : Set (Measure A)} (hS : ∀ μ ∈ S, μ.map f ∈ K) :
    UnifIntegrableWRT (g ∘ f) S := by
  intro ε hε
  obtain ⟨k, hk⟩ := hK ε hε
  refine ⟨k, fun μ hμ ↦ ?_⟩
  have H := hk (μ.map f) (hS μ hμ)
  rwa [setLIntegral_map (measurableSet_le measurable_const hg) hg hf] at H

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

omit [SeparableSpace X] in
/-- The p-th transportation costs are uniformly integrable along any family of plans whose
marginals have uniformly integrable p-moments. -/
theorem unifIntegrableWRT_distPowCost_transportPlans (hp : 1 ≤ p) (o : X)
    {A B : Set (Measure X)} (hA : HasUnifIntegrableMoments p o A) (hB : HasUnifIntegrableMoments p o B)
    {S : Set (Measure (X × X))} (h₁ : ∀ γ ∈ S, γ.fst ∈ A) (h₂ : ∀ γ ∈ S, γ.snd ∈ B) :
    UnifIntegrableWRT (distPowCost p) S := by
  have hp0 : 0 ≤ p := by linarith
  let f := fun x ↦ edist x o ^ p
  have hf : Measurable f :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  have A' : UnifIntegrableWRT f A := by simpa only [HasUnifIntegrableMoments, ofReal_dist_rpow hp0] using hA
  have B' : UnifIntegrableWRT f B := by simpa only [HasUnifIntegrableMoments, ofReal_dist_rpow hp0] using hB
  have H := (A'.comp_of_map_mem hf measurable_fst h₁).add
    (B'.comp_of_map_mem hf measurable_snd h₂) (hf.comp measurable_fst) (hf.comp measurable_snd)
  apply (H.const_add_mul ((hf.comp measurable_fst).add (hf.comp measurable_snd)) 0 (2 ^ (p - 1))).mono_fun
  intro z
  change edist z.1 z.2 ^ p ≤ ↑(0 : ℝ≥0) + ↑((2 : ℝ≥0) ^ (p - 1)) * (edist z.1 o ^ p + edist z.2 o ^ p)
  rw [ENNReal.coe_zero, zero_add, ENNReal.coe_rpow_of_ne_zero (by norm_num), ENNReal.coe_ofNat]
  exact (ENNReal.rpow_le_rpow ((edist_triangle z.1 o z.2).trans_eq (by rw [edist_comm o z.2])) hp0).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

/-- Narrow convergence with uniformly integrable p-moments implies Wasserstein convergence.
The limiting law automatically has finite p-moment (Lemma 5.1.7). -/
theorem tendsto_wasserstein_of_narrow_unifIntegrable (hX : RadonSpace X) (hp : 1 ≤ p)
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) (o : X)
    (hUI : HasUnifIntegrableMoments p o (range fun n ↦ (μs n : Measure X))) :
    Tendsto (fun n ↦ wasserstein p (μs n) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  let f := fun x ↦ edist x o ^ p
  have hf : Measurable f :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  have hui : UnifIntegrableWRT f (range fun n ↦ (μs n : Measure X)) := by
    simpa only [HasUnifIntegrableMoments, ofReal_dist_rpow hp0.le] using hUI
  obtain ⟨C, hC⟩ := hui.exists_lintegral_le hf (by rintro _ ⟨n, rfl⟩; infer_instance)
  have hc : Continuous (distPowCost p : X × X → ℝ≥0∞) := continuous_distPowCost p
  have hCf : Continuous f := ENNReal.continuous_rpow_const.comp (continuous_id.edist continuous_const)
  have hlimfin : ∫⁻ x, f x ∂(μ : Measure X) < ⊤ := by
    have hbound : liminf (fun n ↦ ∫⁻ x, f x ∂(μs n : Measure X)) atTop ≤ C := by
      simpa only [liminf_const] using liminf_le_liminf (f := atTop) (Eventually.of_forall fun n ↦ hC _ ⟨n, rfl⟩)
    exact (lintegral_le_liminf_of_lowerSemicontinuous hμ hCf.lowerSemicontinuous).trans_lt
      (hbound.trans_lt ENNReal.coe_lt_top)
  have hM : HasFiniteMoment p (μ : Measure X) := ⟨o, by simpa only [ofReal_dist_rpow hp0.le] using hlimfin⟩
  have hMs (n : ℕ) : HasFiniteMoment p (μs n : Measure X) := ⟨o, by
    simpa only [ofReal_dist_rpow hp0.le] using (hC _ ⟨n, rfl⟩).trans_lt ENNReal.coe_lt_top⟩
  have hsing : HasUnifIntegrableMoments p o {(μ : Measure X)} := by
    simp only [HasUnifIntegrableMoments, ofReal_dist_rpow hp0.le]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_setLIntegral_le_of_lintegral_lt_top hf hlimfin hε
    exact ⟨k, by rintro ν (rfl : ν = μ); exact hk⟩
  choose γ hγ using fun n ↦ exists_mem_optimalPlans hX hX hc.lowerSemicontinuous (μs n) μ
  have hcost (n : ℕ) : planCost (distPowCost p) (γ n) ≠ ⊤ := by
    rw [(hγ n).2]; exact wassersteinPow_ne_top hp (hMs n) hM
  have ht := isCompact_closure_range_transportPlans_of_tendsto hX hX hμ
    (tendsto_const_nhds (x := μ)) (fun n ↦ (hγ n).1)
  have I := unifIntegrableWRT_distPowCost_transportPlans hp o hUI hsing
    (S := range fun n ↦ (γ n : Measure (X × X)))
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, (hγ n).1.1.symm⟩)
    (by rintro _ ⟨n, rfl⟩; exact (hγ n).1.2)
  have hpow : Tendsto (fun n ↦ planCost (distPowCost p) (γ n)) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨π, _, s, hs, hπ⟩ := ht.tendsto_subseq (fun n ↦ subset_closure (mem_range_self (ns n)))
    refine ⟨s, ?_⟩
    have H := mem_optimalPlans_of_tendsto_continuous hc (distPowCost_ne_top hp0.le)
      ((hμ.comp hns).comp hs.tendsto_atTop) (tendsto_const_nhds (x := μ)) hπ
      (fun n ↦ hγ (ns (s n))) (fun n ↦ hcost (ns (s n)))
    have Hz : planCost (distPowCost p) π = 0 := H.2.trans (wassersteinPow_self hp0 μ)
    apply tendsto_of_le_liminf_of_limsup_le bot_le
    exact (limsup_lintegral_le_of_unifIntegrableWRT hπ hc.upperSemicontinuous
      (I.mono_set (by rintro _ ⟨n, rfl⟩; exact ⟨ns (s n), rfl⟩))).trans Hz.le
  have H := (ENNReal.continuous_rpow_const (y := 1/p)).continuousAt.tendsto.comp hpow
  simpa only [Function.comp_def, (hγ _).2, wasserstein, wassersteinPow,
    ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] using H

namespace Wasserstein

variable [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]

/-- AGS (7.1.12). The base point for uniform integrability can be chosen arbitrarily. -/
theorem tendsto_iff_narrow_unifIntegrable {μs : ℕ → Wasserstein X p} {μ : Wasserstein X p} (o : X) :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (toProbabilityMeasure ∘ μs) atTop (𝓝 μ.toProbabilityMeasure) ∧
      HasUnifIntegrableMoments p o (range fun n ↦ ((μs n).toProbabilityMeasure : Measure X)) := by
  have hp0 : 0 < p := by linarith [hp.out]
  constructor
  · intro H
    have h := continuous_toProbabilityMeasure.continuousAt.tendsto.comp H
    refine ⟨h, unifIntegrableWRT_of_limsup_le h
      ((continuous_id.dist continuous_const).rpow_const (fun _ ↦ Or.inr hp0.le)) ?_ ?_ ?_⟩
    · intro n
      simp only [ofReal_dist_rpow hp0.le]
      exact lintegral_edist_rpow_lt_top hp.out (μs n).hasFiniteMoment o
    · simp only [ofReal_dist_rpow hp0.le]
      exact (((continuous_lintegral_edist_rpow o).continuousAt.tendsto.comp H).limsup_eq).le
    · simp only [ofReal_dist_rpow hp0.le]
      exact lintegral_edist_rpow_lt_top hp.out μ.hasFiniteMoment o
  · rintro ⟨h, hi⟩
    exact tendsto_iff_edist_tendsto_0.2 (tendsto_wasserstein_of_narrow_unifIntegrable hX.out hp.out h o hi)

end Wasserstein

end GradientFlows
