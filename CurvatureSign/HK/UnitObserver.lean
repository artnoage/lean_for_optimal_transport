module

public import CurvatureSign.HK.ObserverRadius
public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.LETBallDensityContact
public import EVIPaper.Found.E.LETUnitObserverPlan

/-!
# An optimal unit-source observer for each positive contact measure

The label law has first marginal equal to the contact measure. Its second
homogeneous marginal is the observer, with the mass-dependent radius bound.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] {μ ν : FiniteMeasure X}

/-- Every optimal unit-source observer inherits the physical-plan bound. -/
theorem unit_observer_radius_bound (o : X) {C D₀ D : ℝ} (P : UnitObserverPlan μ ν C D₀)
    (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ D) :
    ∀ᵐ z ∂P.labels.toMeasure, cos D^2 * massRadius μ * (P.radius z : ℝ) ≤ massRadius ν := by
  let A := fun z : X × X ↦ unitLift z.1
  have hA : Measurable A := measurable_unitLift.comp measurable_fst
  have hfirst : homogeneousMarginal (P.labels.toMeasure.map A) = μ.toMeasure := by
    change homogeneousMarginal (P.labels.toMeasure.map (unitLift ∘ Prod.fst)) = _
    rw [← Measure.map_map measurable_unitLift measurable_fst, homogeneousMarginal_unitLift]
    exact P.first
  have hα := admissiblePlan_map_pair_of_homogeneousMarginals (μ := ⟨μ⟩) (ν := ⟨ν⟩) P.labels
    hA P.measurable_observer hfirst P.homogeneous_observer
  have hc := integral_sq_dist_eq_conePlanCost_toReal P.labels hA P.measurable_observer hα
  have he := (congrArg ENNReal.ofReal (hc.symm.trans P.cost)).trans (hkDistance_sq _ _)
  rw [ENNReal.ofReal_toReal hα.cost_ne_top_of_dist] at he
  have h := ae_of_ae_map (hA.prodMk P.measurable_observer).aemeasurable
    (optimal_radius_bounds o hD hπ diam hα he)
  filter_upwards [h] with z hz
  simpa only [A, UnitObserverPlan.observer, radius_scale (P.radius z).coe_nonneg,
    radius_unitLift, mul_one] using hz.1

/-- Existence of a unit-source plan for positive endpoints on short supports.
The radius estimate retains the individual source and observer masses. -/
theorem exists_mass_bounded_unit_observer (o : X) {D : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ μ.toMeasure.support, ∀ y ∈ ν.toMeasure.support, dist x y ≤ D)
    (hr : 0 < massRadius μ) (hR : 0 < massRadius ν) :
    ∃ C > 0, ∃ P : UnitObserverPlan μ ν C D, ∀ᵐ z ∂P.labels.toMeasure,
      cos D^2 * massRadius μ * (P.radius z : ℝ) ≤ massRadius ν := by
  obtain ⟨η, _, hopt⟩ := exists_ordinaryPlan_minimizes μ ν
  have hm := (minimizes_on_ordinaryPlans_iff η).mpr hopt
  obtain ⟨hf, hg⟩ := optimal_density_floors η hm hD hπ diam
  let C := min (cos D^2 * massRadius ν / massRadius μ) (cos D^2 * massRadius μ / massRadius ν)
  have hc := sq_pos_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hπ⟩)
  have hC : 0 < C := lt_min (div_pos (mul_pos hc hR) hr) (div_pos (mul_pos hc hr) hR)
  have ha : ∀ᵐ x ∂μ.toMeasure, C ≤ (η.1.toMeasure.fst.rnDeriv μ x).toReal :=
    hf.mono fun x hx ↦ (min_le_left _ _).trans ((div_le_iff₀ hr).mpr
    (show cos D^2 * massRadius ν ≤ (η.1.toMeasure.fst.rnDeriv μ x).toReal * massRadius μ by
      rwa [mul_comm _ (massRadius μ)]))
  have hb : ∀ᵐ y ∂ν.toMeasure, C ≤ (η.1.toMeasure.snd.rnDeriv ν y).toReal :=
    hg.mono fun y hy ↦ (min_le_right _ _).trans ((div_le_iff₀ hR).mpr
    (show cos D^2 * massRadius μ ≤ (η.1.toMeasure.snd.rnDeriv ν y).toReal * massRadius ν by
      rwa [mul_comm _ (massRadius ν)]))
  obtain ⟨_, _, h₀, h₁, _⟩ := density_upper_displacement_of_lower η hm hC ha hb
  have hd : ∀ᵐ z ∂η.1.toMeasure, dist z.1 z.2 ≤ D := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (η.2.1.ae_le μ.toMeasure.support_mem_ae),
      ae_of_ae_map measurable_snd.aemeasurable (η.2.2.ae_le ν.toMeasure.support_mem_ae)]
      with z h₀ h₁ using diam z.1 h₀ z.2 h₁
  obtain ⟨P, _, _⟩ := exists_unitObserverPlan_of_minimizes η hm hC (ha.and h₀) (hb.and h₁) hd
  exact ⟨C, hC, P, unit_observer_radius_bound o P hD hπ diam⟩

end CurvatureSign.HK

