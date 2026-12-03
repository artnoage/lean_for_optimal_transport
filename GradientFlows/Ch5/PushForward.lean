module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic

/-!
# Transport of measures

Push-forwards and their supports in Ambrosio, Gigli and Savaré, *Gradient Flows*,
second edition (2008), §5.2, p. 118. Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Change of variables (5.2.1)–(5.2.2), including maps defined up to null sets. -/
theorem integral_pushForward (μ : ProbabilityMeasure X) {r : X → Y}
    (hr : AEMeasurable r μ) {f : Y → ℝ} (hf : AEStronglyMeasurable f (μ.map r)) :
    ∫ y, f y ∂(μ.map r) = ∫ x, f (r x) ∂μ :=
  integral_map hr hf

/-- Absolute continuity is preserved by push-forward (5.2.3). -/
theorem absolutelyContinuous_pushForward {μ ν : ProbabilityMeasure X}
    (h : (ν : Measure X) ≪ μ) {r : X → Y} (hr : AEMeasurable r μ) :
    (ν.map r : Measure Y) ≪ (μ.map r : Measure Y) :=
  h.map_of_aemeasurable hr

/-- Composition of push-forwards (5.2.4). -/
theorem pushForward_comp (μ : ProbabilityMeasure X) {r : X → Y} {s : Y → Z}
    (hr : AEMeasurable r μ) (hs : AEMeasurable s (μ.map r)) :
    (μ.map r).map s = μ.map (s ∘ r) :=
  ProbabilityMeasure.toMeasure_injective (hs.map_map_of_aemeasurable hr)

/-- Under a continuous map, the support of the image measure is the closure of the
image of the support (5.2.6). -/
theorem support_pushForward_eq_closure_image [TopologicalSpace X] [HereditarilyLindelofSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [BorelSpace Y]
    (μ : Measure X) {r : X → Y} (hr : Continuous r) :
    (μ.map r).support = closure (r '' μ.support) := by
  refine le_antisymm (Measure.support_subset_of_isClosed isClosed_closure ?_)
    (closure_minimal ?_ Measure.isClosed_support)
  · apply (ae_map_iff hr.aemeasurable isClosed_closure.measurableSet).2
    filter_upwards [show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae] with x hx
    exact subset_closure ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hU
    rw [Measure.map_apply hr.measurable hU.measurableSet]
    exact ((Measure.mem_support_iff_forall x).1 hx) _ ((hU.preimage hr).mem_nhds hxU)

/-- Lemma 5.2.1. Narrow convergence is stable under maps converging uniformly on each
compact set when the source measures are uniformly tight. -/
theorem tendsto_pushForward_of_tendstoUniformlyOn_compact
    [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] [PseudoMetricSpace Y] [BorelSpace Y]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (ht : IsTightMeasureSet (range fun i ↦ (μs i : Measure X)))
    {rs : ι → X → Y} {r : X → Y} (hrs : ∀ i, AEMeasurable (rs i) (μs i)) (hr : Continuous r)
    (hu : ∀ K : Set X, IsCompact K → TendstoUniformlyOn rs r l K) :
    Tendsto (fun i ↦ (μs i).map (rs i)) l (𝓝 (μ.map r)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  rintro f ⟨B, hB⟩ ⟨L, hL⟩
  let F : BoundedContinuousFunction Y ℝ := { toFun := f, continuous_toFun := hL.continuous, map_bounded' := ⟨B, hB⟩ }
  have hbase := tendsto_iff_forall_lipschitz_integral_tendsto.1
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hr) f ⟨B, hB⟩ ⟨L, hL⟩
  have hdiff : Tendsto (fun i ↦ (∫ y, f y ∂((μs i).map (rs i))) -
      ∫ y, f y ∂((μs i).map r)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let M := |B| + 1
    have hM : 0 < M := by dsimp [M]; positivity
    let δ := (ε / 3) / M
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
    have hcomp := hL.uniformContinuous.comp_tendstoUniformlyOn (hu K hK)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hcomp (ε / 3) (by positivity)] with i hi
    let ν : Measure X := μs i
    let d := fun x ↦ f (rs i x) - f (r x)
    have h₁ : Integrable (f ∘ rs i) ν := (F.integrable _).comp_aemeasurable (hrs i)
    have h₂ : Integrable (f ∘ r) ν := (F.integrable _).comp_aemeasurable hr.aemeasurable
    have hd : Integrable d ν := h₁.sub h₂
    have hsmall : ν.real Kᶜ ≤ δ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail _ ⟨i, rfl⟩)
      simpa [Measure.real, ENNReal.toReal_ofReal hδ.le, ν] using h
    have hinside : ‖∫ x in K, d x ∂ν‖ ≤ (ε / 3) * ν.real K := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro x hx
      simpa [d, Real.dist_eq, abs_sub_comm, Function.comp_def] using (hi x hx).le
    have houtside : ‖∫ x in Kᶜ, d x ∂ν‖ ≤ M * ν.real Kᶜ := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro x _
      exact (hB (rs i x) (r x)).trans (by dsimp [M]; linarith [le_abs_self B])
    rw [dist_zero_right, integral_pushForward _ (hrs i) hL.continuous.measurable.aestronglyMeasurable,
      integral_pushForward _ hr.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    change ‖(∫ x, (f ∘ rs i) x ∂ν) - ∫ x, (f ∘ r) x ∂ν‖ < ε
    rw [← integral_sub h₁ h₂]
    change ‖∫ x, d x ∂ν‖ < ε
    rw [← integral_add_compl hK.measurableSet hd]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 3 * ν.real K + M * ν.real Kᶜ := add_le_add hinside houtside
      _ ≤ ε / 3 * 1 + M * δ :=
        add_le_add (mul_le_mul_of_nonneg_left measureReal_le_one (by positivity))
          (mul_le_mul_of_nonneg_left hsmall hM.le)
      _ < ε := by rw [show M * δ = ε / 3 by dsimp [δ]; field_simp]; linarith
  simpa using hdiff.add hbase

end GradientFlows
