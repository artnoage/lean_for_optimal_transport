module

public import CurvatureSign.Transport.QuadraticLaws
public import GradientFlows.Ch5.Gluing

/-!
# Optimal plans glued at a common Wasserstein anchor

The two plans retain their own optimal costs. The induced coupling of the
other two coordinates supplies the shared cost of their interpolation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]

/-- Joint law of an anchor and two endpoint particles, with both couplings
from the anchor optimal for the squared-distance cost. -/
structure CommonBasePlan (a μ₀ μ₁ : Wasserstein Y 2) where
  law : ProbabilityMeasure (Y × Y × Y)
  left_optimal : (law.map fun p ↦ (p.1,p.2.1)) ∈
    optimalPlans (distPowCost 2) a.toProbabilityMeasure μ₀.toProbabilityMeasure
  right_optimal : (law.map fun p ↦ (p.1,p.2.2)) ∈
    optimalPlans (distPowCost 2) a.toProbabilityMeasure μ₁.toProbabilityMeasure

variable [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

/-- Two optimal couplings from the same anchor have a joint realization. -/
theorem exists_commonBasePlan (a μ₀ μ₁ : Wasserstein Y 2) : Nonempty (CommonBasePlan a μ₀ μ₁) := by
  have R := (inferInstance : Fact (RadonSpace Y)).out
  obtain ⟨α,hα⟩ := exists_mem_optimalPlans R R (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    a.toProbabilityMeasure μ₀.toProbabilityMeasure
  obtain ⟨β,hβ⟩ := exists_mem_optimalPlans R R (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    a.toProbabilityMeasure μ₁.toProbabilityMeasure
  obtain ⟨m,hm⟩ := exists_commonSourceGluing_of_tight α β (hα.1.1.trans hβ.1.1.symm)
    (by rw [hβ.1.2]; exact R.isTight _)
  have L : (m.map fun p ↦ (p.1,p.2.1)) = α := Subtype.ext hm.1
  have M : (m.map fun p ↦ (p.1,p.2.2)) = β := Subtype.ext hm.2
  exact ⟨⟨m,L.symm ▸ hα,M.symm ▸ hβ⟩⟩

namespace CommonBasePlan

variable {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁)

omit [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
theorem map_anchor : P.law.map Prod.fst = a.toProbabilityMeasure := by
  apply Subtype.ext
  have H := P.left_optimal.1.1
  rw [ProbabilityMeasure.toMeasure_map,Measure.fst,Measure.map_map measurable_fst (by fun_prop)] at H
  exact H

omit [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
theorem map_left : (P.law.map fun p ↦ p.2.1) = μ₀.toProbabilityMeasure := by
  apply Subtype.ext
  have H := P.left_optimal.1.2
  rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd (by fun_prop)] at H
  exact H

omit [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
theorem map_right : (P.law.map fun p ↦ p.2.2) = μ₁.toProbabilityMeasure := by
  apply Subtype.ext
  have H := P.right_optimal.1.2
  rw [ProbabilityMeasure.toMeasure_map,Measure.snd,Measure.map_map measurable_snd (by fun_prop)] at H
  exact H

/-- Expected squared separation of the two endpoint particles. -/
noncomputable def modelCost : ℝ := ∫ p, dist p.2.1 p.2.2^2 ∂(P.law : Measure (Y × Y × Y))

omit [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
theorem modelCost_nonneg : 0 ≤ P.modelCost := integral_nonneg fun _ ↦ sq_nonneg _

theorem endpoint_sq_le : dist μ₀ μ₁^2 ≤ P.modelCost :=
  wasserstein_sq_le_particle_cost P.law (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd) P.map_left P.map_right

end CommonBasePlan

end CurvatureSign.Transport

