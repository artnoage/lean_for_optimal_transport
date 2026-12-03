module

public import GradientFlows.Ch7.WassersteinCompactness
public import GradientFlows.Ch7.WassersteinCompleteness

/-!
# Polishness of the narrow space of probability measures

AGS, *Gradient Flows*, second edition (2008), Remark 7.1.7, p. 156. A bounded compatible
complete metric allows all probability laws to be treated as Wasserstein laws. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace GradientFlows

/-- Truncating a metric at one preserves its uniformity, including the underlying topology. -/
private abbrev boundedMetric (X : Type*) [m : MetricSpace X] : MetricSpace X := by
  let m' : MetricSpace X := {
    dist := fun x y ↦ min (dist x y) 1
    dist_self := by simp
    dist_comm := by intro x y; rw [dist_comm]
    dist_triangle := by
      intro x y z
      have h := dist_triangle x y z
      have hx := dist_nonneg (x := x) (y := y)
      have hy := dist_nonneg (x := y) (y := z)
      grind
    eq_of_dist_eq_zero := by
      intro x y h
      exact dist_eq_zero.1 (by grind) }
  refine @MetricSpace.replaceUniformity X m.toUniformSpace m' ?_
  ext s
  refine (@Metric.mem_uniformity_dist X m.toPseudoMetricSpace s).trans
    (Iff.trans ?_ (@Metric.mem_uniformity_dist X m'.toPseudoMetricSpace s).symm)
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨min r 1, lt_min hr one_pos, fun a b hab ↦ h ?_⟩
    change min (@dist X m.toDist a b) 1 < min r 1 at hab
    grind
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, fun a b hab ↦ h ((min_le_left (@dist X m.toDist a b) 1).trans_lt hab)⟩

private theorem hasUnifIntegrableMoments_of_dist_le_one {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (hd : ∀ x y : X, dist x y ≤ 1) {p : ℝ} (hp : 0 ≤ p) (o : X) (K : Set (Measure X)) :
    HasUnifIntegrableMoments p o K := by
  intro ε _
  refine ⟨2, fun μ _ ↦ ?_⟩
  have H (x : X) : ENNReal.ofReal (dist x o ^ p) ≤ 1 := by
    simpa only [Real.one_rpow, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg (hd x o) hp)
  have he : {x : X | ((2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o ^ p)} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x h ↦ (by norm_num : ¬ ((2 : ℝ≥0) : ℝ≥0∞) ≤ 1) (h.trans (H x))
  rw [he, Measure.restrict_empty, lintegral_zero_measure]
  exact bot_le

/-- For a metric of diameter at most one, the p-Wasserstein metric metrizes all probability
laws with their narrow topology, for every p ≥ 1. -/
noncomputable def wassersteinHomeomorphProbabilityMeasure {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] [hX : Fact (RadonSpace X)]
    (p : ℝ) [hp : Fact (1 ≤ p)] (hd : ∀ x y : X, dist x y ≤ 1) :
    Wasserstein X p ≃ₜ ProbabilityMeasure X where
  toFun := Wasserstein.toProbabilityMeasure
  invFun μ := ⟨μ, (nonempty_of_isProbabilityMeasure (μ : Measure X)).some, by
    apply lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) (fun x ↦ ?_)) (by simp)
    simpa only [Real.one_rpow, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow dist_nonneg (hd x _) (zero_le_one.trans hp.out))⟩
  left_inv _ := Wasserstein.ext' rfl
  right_inv _ := rfl
  continuous_toFun := Wasserstein.continuous_toProbabilityMeasure
  continuous_invFun := by
    apply SeqContinuous.continuous
    intro u μ hu
    let o := (nonempty_of_isProbabilityMeasure (μ : Measure X)).some
    exact (Wasserstein.tendsto_iff_narrow_unifIntegrable o).2
      ⟨hu, hasUnifIntegrableMoments_of_dist_le_one hd (zero_le_one.trans hp.out) o _⟩

/-- AGS 7.1.7: the narrow probability space over a Polish space is Polish. -/
instance polishSpace_probabilityMeasure {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] : PolishSpace (ProbabilityMeasure X) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let m := boundedMetric X
  let : MetricSpace X := m
  have h : ∀ x y : X, dist x y ≤ 1 := fun x y ↦ min_le_right _ _
  exact (wassersteinHomeomorphProbabilityMeasure 1 h).symm.isClosedEmbedding.polishSpace

end GradientFlows
