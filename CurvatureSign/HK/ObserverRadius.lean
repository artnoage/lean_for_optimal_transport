module

public import CurvatureSign.HK.ObserverDensity
public import EVIPaper.Found.E.ConeAttainment

/-!
# Radius bounds on every optimal HK observer plan

The estimates use the physical plan's two homogeneous marginals. They apply
to arbitrary particle normalizations, including plans carrying double-apex mass.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone

variable {X : Type*} [MeasurableSpace X] {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

private theorem ae_floor_times_radius (o : X) (m μ : Measure X) {a b : ℝ} (i : Fin 2)
    (hμ : homogeneousMarginalAt i α = μ)
    (hf : ∀ᵐ x ∂μ, a ≤ b * (m.rnDeriv μ x).toReal) :
    ∀ᵐ z ∂α.toMeasure, a * radius (ConePair.coord i z) ≤
      b * ((m.rnDeriv μ (baseWithDefault o (ConePair.coord i z))).toReal *
        radius (ConePair.coord i z)) := by
  let S := {x : X | a ≤ b * (m.rnDeriv μ x).toReal}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (measurable_const.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal)
  filter_upwards [ae_positive_mem_of_homogeneousMarginalAt hS i α (hμ ▸ hf)] with z hz
  generalize he : ConePair.coord i z = p
  rcases p with ⟨_ | q⟩
  · simp [radius]
  · have hq : a ≤ b * (m.rnDeriv μ q.1).toReal := hz q he
    change a * (q.2 : ℝ) ≤ b * ((m.rnDeriv μ q.1).toReal * (q.2 : ℝ))
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hq q.2.property.le

private theorem density_times_radius_le {u s b : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (h : (u * √b)^2 ≤ s*u) : b*u ≤ s := by
  rcases hu.eq_or_lt with hz | hu
  · subst u
    simpa using hs
  rw [mul_pow, sq_sqrt hb] at h
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith only [h]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  {μ ν : FiniteMeasure X}

/-- Both mass-scaled radius estimates hold almost everywhere on every
optimal physical plan. A cross-support diameter bound suffices. -/
theorem optimal_radius_bounds (o : X) {D : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ D)
    (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    ∀ᵐ z ∂α.toMeasure,
      cos D^2 * massRadius μ * radius z.2 ≤ massRadius ν * radius z.1 ∧
      cos D^2 * massRadius ν * radius z.1 ≤ massRadius μ * radius z.2 := by
  obtain ⟨η, _, hopt⟩ := exists_ordinaryPlan_minimizes μ ν
  have hm := (minimizes_on_ordinaryPlans_iff η).mpr hopt
  obtain ⟨hf, hg⟩ := optimal_density_floors η hm hD hπ diam
  filter_upwards [ae_floor_times_radius o _ _ 0 hα.1 hf, ae_floor_times_radius o _ _ 1 hα.2 hg,
    ae_weightedSqrtDensity_balance_of_optimal o hα hcost η hm] with z h₀ h₁ hbal
  have hint : physicalInteraction z / 2 ≤ radius z.1 * radius z.2 := by
    rw [show physicalInteraction z = _ from physicalInteraction_eq_cos o z.1 z.2]
    have h := mul_le_mul_of_nonneg_left (cos_le_one (min
      (dist (baseWithDefault o z.1) (baseWithDefault o z.2)) π))
      (mul_nonneg (radius_nonneg z.1) (radius_nonneg z.2))
    linarith only [h]
  have hw := hbal.2.le.trans hint
  have h₀' := hw
  rw [← hbal.1, ← sq, mul_comm (radius z.1)] at h₀'
  rw [hbal.1, ← sq] at hw
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (density_times_radius_le
    (radius_nonneg z.2) (radius_nonneg z.1) ENNReal.toReal_nonneg hw) (massRadius_nonneg ν)),
    h₀.trans (mul_le_mul_of_nonneg_left (density_times_radius_le
    (radius_nonneg z.1) (radius_nonneg z.2) ENNReal.toReal_nonneg h₀') (massRadius_nonneg μ))⟩

/-- Equation (e:ratio) at positive source radius. -/
theorem observer_radius_ratio (o : X) {D : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ D)
    (hμ : 0 < massRadius μ) (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    ∀ᵐ z ∂α.toMeasure, 0 < radius z.1 →
      radius z.2 / radius z.1 ≤ massRadius ν / (cos D^2 * massRadius μ) := by
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hπ⟩
  filter_upwards [optimal_radius_bounds o hD hπ diam hα hcost] with z h hz
  exact (div_le_div_iff₀ hz (mul_pos (sq_pos_of_pos hc) hμ)).mpr (by linarith only [h.1])

end CurvatureSign.HK

