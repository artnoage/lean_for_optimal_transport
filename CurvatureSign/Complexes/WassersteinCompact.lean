module

public import CurvatureSign.Complexes.CommonPotential
public import GradientFlows.Ch7.WassersteinCompactness
public import GradientFlows.Ch7.WassersteinMoments

/-!
# Compact Wasserstein spaces and the integral of a common potential

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real MeasureTheory GradientFlows
open scoped ENNReal NNReal BoundedContinuousFunction

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact base every Wasserstein family has uniformly integrable second moments. -/
theorem compact_wasserstein_two (o : X) : CompactSpace (Wasserstein X 2) := by
  constructor
  rw [← closure_univ (X := Wasserstein X 2)]
  apply (Wasserstein.isCompact_closure_iff_narrow_unifIntegrable o).2
  refine ⟨isClosed_closure.isCompact,?_⟩
  let D := Metric.diam (univ : Set X)
  let A : ℝ≥0 := (D^2).toNNReal + 1
  intro ε _
  refine ⟨A, fun μ _ ↦ ?_⟩
  have empty : {x : X | (A : ℝ≥0∞) ≤ ENNReal.ofReal (dist x o ^ (2 : ℝ))} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    have hd : dist x o ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ x) (mem_univ o)
    have hreal : dist x o ^ (2:ℝ) < (A : ℝ) := by
      rw [Real.rpow_two]
      change _ < ((D^2).toNNReal : ℝ) + 1
      rw [Real.coe_toNNReal _ (sq_nonneg D)]
      linarith only [pow_le_pow_left₀ dist_nonneg hd 2]
    have hlt : ENNReal.ofReal (dist x o ^ (2:ℝ)) < ENNReal.ofReal (A : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg dist_nonneg _)).mpr hreal
    rw [ENNReal.ofReal_coe_nnreal] at hlt
    exact hlt.not_ge h
  rw [empty,Measure.restrict_empty,lintegral_zero_measure]
  exact bot_le

/-- Wasserstein diameter is bounded by the diameter of the base. -/
theorem wasserstein_two_dist_le_diam (μ ν : Wasserstein X 2) :
    dist μ ν ≤ Metric.diam (univ : Set X) := by
  let D := Metric.diam (univ : Set X)
  have hD : 0 ≤ D := Metric.diam_nonneg
  obtain ⟨γ,hγ⟩ := transportPlans_nonempty μ.toProbabilityMeasure ν.toProbabilityMeasure
  have hcost : planCost (distPowCost 2) γ ≤ (ENNReal.ofReal D)^(2:ℝ) := by
    apply (lintegral_mono (g := fun _ ↦ (ENNReal.ofReal D)^(2:ℝ)) ?_).trans_eq
    · simp
    · intro z
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (mem_univ z.1) (mem_univ z.2))
  apply (edist_le_ofReal hD).mp
  rw [Wasserstein.edist_eq]
  exact (wasserstein_le_planCost (by norm_num : (0:ℝ)<2) hγ).trans ((ENNReal.rpow_le_rpow hcost
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by rw [← ENNReal.rpow_mul]; norm_num))

/-- The observer-independent correction on measures is the mean of the same base potential. -/
noncomputable def wassersteinPotential (B : X → ℝ) (μ : Wasserstein X 2) : ℝ :=
  ∫ x, B x ∂(μ.toProbabilityMeasure : Measure X)

theorem wassersteinPotential_lipschitz {B : X → ℝ} {L : ℝ≥0} (hB : LipschitzWith L B) :
    LipschitzWith L (wassersteinPotential B) := by
  let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨B,hB.continuous⟩
  intro μ ν
  exact edist_integral_le_wasserstein (inferInstance : Fact (RadonSpace X)).out (by norm_num : (1:ℝ) ≤ 2)
    μ.toProbabilityMeasure ν.toProbabilityMeasure f hB

end CurvatureSign
