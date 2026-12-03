module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Distributional convergence of probability measures

AGS, *Gradient Flows*, second edition, Remark 5.1.6, p. 109, (5.1.14).

Author: codex
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace Function Metric BoundedContinuousFunction
open scoped ENNReal NNReal Manifold ContDiff Distributions

namespace GradientFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_testFunction_cutoff {K G : Set E} (hK : IsCompact K) (hG : IsOpen G)
    (hKG : K ⊆ G) :
    ∃ f : 𝓓((⊤ : Opens E), ℝ), EqOn (⇑f) 1 K ∧ EqOn (⇑f) 0 Gᶜ ∧ ∀ x, f x ∈ Icc 0 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let U := G ∩ ball 0 R
  have hU : IsOpen U := hG.inter isOpen_ball
  have hKU : K ⊆ U := subset_inter hKG hR
  obtain ⟨ψ, hzero, hone, hran⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E)
    (n := ⊤) hU.isClosed_compl hK.isClosed (Set.disjoint_compl_left_iff_subset.2 hKU)
  have hs : support ψ ⊆ closedBall 0 R := fun x hx =>
    ball_subset_closedBall (show x ∈ U from by by_contra hn; exact hx (hzero hn)).2
  refine ⟨⟨ψ, ψ.contMDiff.contDiff, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall _ _) hs, subset_univ _⟩, hone, ?_, hran⟩
  exact fun x hx => hzero (fun hxU => hx hxU.1)

/-- **AGS (5.1.14).** On a finite-dimensional real normed space, convergence on smooth
compactly supported test functions is equivalent to narrow convergence of probabilities. -/
theorem tendsto_probabilityMeasure_iff_forall_testFunction {ν : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} : Tendsto ν atTop (𝓝 μ) ↔
    ∀ f : 𝓓((⊤ : Opens E), ℝ), Tendsto (fun n => ∫ x, f x ∂(ν n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E))) := by
  constructor
  · intro hn f
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hn (f : E →ᵇ ℝ)
  · intro htests
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    obtain ⟨K, hKG, hK, haK⟩ := hG.measurableSet.exists_lt_isCompact_of_ne_top
      (measure_ne_top (μ : Measure E) G) ha
    obtain ⟨f, hfK, hfG, hf⟩ := exists_testFunction_cutoff hK hG hKG
    have hInt (σ : ProbabilityMeasure E) : Integrable f (σ : Measure E) :=
      f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hlo : (μ : Measure E) K ≤ ENNReal.ofReal (∫ x, f x ∂(μ : Measure E)) := by
      have hb : (μ : Measure E).real K ≤ ∫ x, f x ∂(μ : Measure E) := by
        rw [← integral_indicator_one hK.isClosed.measurableSet]
        refine integral_mono ((integrable_const _).indicator hK.isClosed.measurableSet) (hInt μ) (fun x => ?_)
        by_cases hx : x ∈ K
        · simp [hx, hfK hx]
        · simpa [hx] using (hf x).1
      simpa using ENNReal.ofReal_le_ofReal hb
    have hhi (n : ℕ) : ENNReal.ofReal (∫ x, f x ∂(ν n : Measure E)) ≤ (ν n : Measure E) G := by
      have hb : (∫ x, f x ∂(ν n : Measure E)) ≤ (ν n : Measure E).real G := by
        rw [← integral_indicator_one hG.measurableSet]
        refine integral_mono (hInt _) ((integrable_const _).indicator hG.measurableSet) (fun x => ?_)
        by_cases hx : x ∈ G
        · simpa [hx] using (hf x).2
        · simp [hx, hfG hx]
      simpa using ENNReal.ofReal_le_ofReal hb
    exact haK.le.trans (hlo.trans (((ENNReal.continuous_ofReal.tendsto _).comp (htests f)).liminf_eq.ge.trans
      (liminf_le_liminf (Eventually.of_forall hhi))))

/-- **AGS Remark 5.1.6.** A sequence of probabilities converging distributionally to a
probability is tight and converges narrowly. This includes dimension zero. -/
theorem tight_and_tendsto_of_forall_testFunction {ν : ℕ → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E}
    (h : ∀ f : 𝓓((⊤ : Opens E), ℝ), Tendsto (fun n => ∫ x, f x ∂(ν n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    IsTightMeasureSet (range (fun n => (ν n : Measure E))) ∧ Tendsto ν atTop (𝓝 μ) := by
  have hn := tendsto_probabilityMeasure_iff_forall_testFunction.2 h
  have hcompact : IsCompact (closure (range ν)) := hn.isCompact_insert_range.of_isClosed_subset
    isClosed_closure (closure_minimal (subset_insert _ _) hn.isCompact_insert_range.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hcompact
  exact ⟨ht.subset (by rintro _ ⟨n, rfl⟩; exact ⟨ν n, mem_range_self n, rfl⟩), hn⟩

end GradientFlows
