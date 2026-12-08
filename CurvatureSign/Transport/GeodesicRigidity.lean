module

public import CurvatureSign.Transport.CouplingInterpolation
public import CurvatureSign.Transport.CommonBaseComparison

/-!
# Uniqueness of a Wasserstein geodesic from uniqueness of its optimal plan

Glue the two optimal couplings through an interior law of a geodesic.
The integrated CAT(0) inequality forces the endpoint coupling to be
optimal and recovers the interior law by interpolation of that coupling.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {a μ ν : Wasserstein Y 2}

namespace CommonBasePlan

variable (P : CommonBasePlan a μ ν)

/-- Joint law of the two outer coordinates of the glued couplings. -/
noncomputable def endpointPlan : ProbabilityMeasure (Y × Y) := P.law.map Prod.snd

theorem endpointPlan_mem : P.endpointPlan ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure := by
  constructor
  · change ((P.law : Measure (Y × Y × Y)).map Prod.snd).map Prod.fst = _
    rw [Measure.map_map measurable_fst measurable_snd]
    exact congrArg Subtype.val P.map_left
  · change ((P.law : Measure (Y × Y × Y)).map Prod.snd).map Prod.snd = _
    rw [Measure.map_map measurable_snd measurable_snd]
    exact congrArg Subtype.val P.map_right

variable [BorelSpace Y] [SeparableSpace Y]

theorem endpointPlan_cost :
    (∫ p, dist p.1 p.2^2 ∂(P.endpointPlan : Measure (Y × Y))) = P.modelCost := by
  change (∫ p, dist p.1 p.2^2 ∂((P.law : Measure (Y × Y × Y)).map Prod.snd)) = _
  rw [integral_map measurable_snd.aemeasurable
    (show AEStronglyMeasurable (fun p : Y × Y ↦ dist p.1 p.2^2) _ from (by fun_prop : Measurable _).aestronglyMeasurable)]
  rfl

variable [GeodesicSpace Y] (C : CAT0On (univ : Set Y))

/-- The common-base curve depends on the outer pair through its joint law. -/
theorem atTime_eq_couplingChord (t : unitInterval) : P.atTime C t = couplingChord C P.endpointPlan_mem t := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change (P.law : Measure (Y × Y × Y)).map (particlePoint t) =
    ((P.law : Measure (Y × Y × Y)).map Prod.snd).map (couplingPoint t)
  rw [Measure.map_map (measurable_couplingPoint C t) measurable_snd]
  rfl

end CommonBasePlan

variable [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] [GeodesicSpace Y]
variable (C : CAT0On (univ : Set Y)) {γ : ℝ → Wasserstein Y 2}

/-- Gluing optimal transports through an interior point of any Wasserstein
geodesic yields an optimal endpoint law and reconstructs the given point. -/
theorem geodesic_interior_gluing (hγ : IsGeodesicBetween γ μ ν) (t : unitInterval)
    (ht₀ : 0 < (t:ℝ)) (ht₁ : (t:ℝ) < 1) (P : CommonBasePlan (γ t) μ ν) :
    P.endpointPlan ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure ∧
      γ t = couplingChord C P.endpointPlan_mem t := by
  have L : dist (γ t) μ = (t:ℝ) * dist μ ν := by
    rw [dist_comm]
    simpa only [hγ.2.1,hγ.2.2] using hγ.1.dist_zero_left t.2
  have R : dist (γ t) ν = (1-(t:ℝ)) * dist μ ν := by
    simpa only [hγ.2.1,hγ.2.2] using hγ.1.dist_one_right t.2
  have B := P.anchor_sq_atTime C t
  rw [L,R] at B
  have upper : dist (γ t) (P.atTime C t)^2 ≤ (t:ℝ)*(1-(t:ℝ))*(dist μ ν^2-P.modelCost) :=
    B.trans_eq (by ring)
  have hc : 0 < (t:ℝ)*(1-(t:ℝ)) := mul_pos ht₀ (sub_pos.mpr ht₁)
  have cost : P.modelCost = dist μ ν^2 := by
    apply le_antisymm _ P.endpoint_sq_le
    by_contra! h
    exact (not_lt_of_ge ((sq_nonneg _).trans upper)) (mul_neg_of_pos_of_neg hc (sub_neg.mpr h))
  have hz : dist (γ t) (P.atTime C t)^2 ≤ 0 := by simpa only [cost,sub_self,mul_zero] using upper
  have same : γ t = P.atTime C t := dist_le_zero.mp (by nlinarith only [hz,sq_nonneg (dist (γ t) (P.atTime C t))])
  exact ⟨(optimal_iff_coupling_cost_eq P.endpointPlan_mem).mpr (P.endpointPlan_cost.trans cost),
    same.trans (P.atTime_eq_couplingChord C t)⟩

/-- If the optimal endpoint coupling is unique, every ordinary Wasserstein
geodesic between those laws is the interpolation of that same coupling. -/
theorem geodesic_eq_couplingChord_of_unique {π : ProbabilityMeasure (Y × Y)}
    (ho : π ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (hu : ∀ ρ ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure, ρ = π)
    (hγ : IsGeodesicBetween γ μ ν) (t : unitInterval) : γ t = couplingChord C ho.1 t := by
  rcases eq_or_lt_of_le t.2.1 with h₀ | h₀
  · have e : t = 0 := Subtype.ext h₀.symm
    rw [e,couplingChord_zero]
    exact hγ.2.1
  rcases eq_or_lt_of_le t.2.2 with h₁ | h₁
  · have e : t = 1 := Subtype.ext h₁
    rw [e,couplingChord_one]
    exact hγ.2.2
  obtain ⟨P⟩ := exists_commonBasePlan (γ t) μ ν
  obtain ⟨hP,he⟩ := geodesic_interior_gluing C hγ t h₀ h₁ P
  cases hu P.endpointPlan hP
  exact he

/-- Weak displacement convexity gives the endpoint inequality on the
particular particle interpolation whenever its optimal coupling is unique. -/
theorem energy_on_unique_coupling {φ : Wasserstein Y 2 → EReal} {lam : ℝ}
    (hφ : EVIPaper.Sec5.MSConvex φ lam) (hμ : μ ∈ dom φ) (hν : ν ∈ dom φ)
    {π : ProbabilityMeasure (Y × Y)}
    (ho : π ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (hu : ∀ ρ ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure, ρ = π)
    (t : unitInterval) : φ (couplingChord C ho.1 t) ≤
      (((1-(t:ℝ))*(φ μ).toReal+(t:ℝ)*(φ ν).toReal-
        lam/2*(t:ℝ)*(1-(t:ℝ))*(∫ p, dist p.1 p.2^2 ∂(π : Measure (Y × Y))) : ℝ) : EReal) := by
  obtain ⟨η,hη,hE⟩ := hφ μ hμ ν hν
  have B := hE (hη.2.1.symm ▸ hμ) (hη.2.2.symm ▸ hν) t t.2
  rwa [hη.2.1,hη.2.2,geodesic_eq_couplingChord_of_unique C ho hu hη t,
    ← (optimal_iff_coupling_cost_eq ho.1).mp ho] at B

end CurvatureSign.Transport

