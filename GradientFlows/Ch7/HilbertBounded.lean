module

public import GradientFlows.Ch7.WeakTransportCost
public import GradientFlows.Ch7.WassersteinMoments
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded sets in Wasserstein spaces over Hilbert spaces

AGS, *Gradient Flows*, second edition (2008), Remark 7.1.8, p. 156.
Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace Bornology
open scoped ENNReal

namespace GradientFlows

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] {p : ℝ} [hp : Fact (1 ≤ p)]

omit [InnerProductSpace ℝ E] in
/-- A Wasserstein-bounded family has uniformly bounded p-moments about the origin. -/
theorem exists_lintegral_norm_rpow_le_of_wasserstein_isBounded {K : Set (Wasserstein E p)}
    (hK : IsBounded K) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ μ ∈ K,
      ∫⁻ x, (ENNReal.ofReal ‖x‖) ^ p ∂(μ.toProbabilityMeasure : Measure E) ≤ C := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall (Wasserstein.dirac p 0)
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  refine ⟨(ENNReal.ofReal r) ^ p, ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top, ?_⟩
  intro μ hμ
  have H := ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.1 (hr hμ))
  rw [← edist_dist, Wasserstein.edist_eq] at H
  have H' := ENNReal.rpow_le_rpow H hp0.le
  rw [wasserstein_rpow hp0] at H'
  change wassersteinPow p μ.toProbabilityMeasure (diracProba 0) ≤ _ at H'
  simpa only [wassersteinPow_dirac_right, edist_dist, dist_zero_right] using H'

/-- AGS 7.1.8: every bounded Wasserstein family is relatively compact for narrow convergence
on the weighted weak Hilbert model. -/
theorem WeakNormData.isCompact_closure_of_wasserstein_isBounded (d : WeakNormData ι E)
    [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]
    {K : Set (Wasserstein E p)} (hK : IsBounded K) :
    IsCompact (closure ((d.toWeakNormProb ∘ Wasserstein.toProbabilityMeasure) '' K)) := by
  rw [Set.image_comp]
  apply d.isCompact_closure_of_isWeaklyTight
  obtain ⟨C, hC, hK'⟩ := exists_lintegral_norm_rpow_le_of_wasserstein_isBounded hK
  apply isWeaklyTight_iff_exists_lintegral_le.2
  refine ⟨fun x ↦ (ENNReal.ofReal ‖x‖) ^ p, (ENNReal.measurable_ofReal.comp continuous_norm.measurable).pow_const _, ?_,
    C, hC, ?_⟩
  · have H := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
      (ENNReal.tendsto_ofReal_atTop.comp (tendsto_comap : Tendsto (norm : E → ℝ) _ atTop))
    simpa only [Function.comp_def, ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hp.out)] using H
  · rintro _ ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    exact hK' μ hμ

/-- In infinite dimension the Dirac laws of the closed unit ball form a bounded family whose
narrow closure in the original Hilbert topology is noncompact. -/
theorem exists_wasserstein_isBounded_not_isCompact_closure (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ K : Set (Wasserstein E p), IsBounded K ∧
      ¬ IsCompact (closure (Wasserstein.toProbabilityMeasure '' K)) := by
  let B := Metric.closedBall (0 : E) 1
  refine ⟨Wasserstein.dirac p '' B,
    (Wasserstein.isometry_dirac (X := E) (p := p)).lipschitzWith.isBounded_image Metric.isBounded_closedBall, ?_⟩
  intro hK
  apply hinf
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ (by norm_num : (0 : ℝ) < 1)
  apply IsSeqCompact.isCompact
  intro u hu
  obtain ⟨μ, _, s, hs, hlim⟩ := hK.tendsto_subseq
    (x := fun n ↦ diracProba (u n)) (fun n ↦ subset_closure ⟨_, ⟨u n, hu n, rfl⟩, rfl⟩)
  obtain ⟨x, _, hx⟩ := exists_eq_diracProba_of_tendsto (xs := u ∘ s) hlim
  exact ⟨x, Metric.isClosed_closedBall.mem_of_tendsto hx (Eventually.of_forall fun n ↦ hu (s n)), s, hs, hx⟩

end GradientFlows
