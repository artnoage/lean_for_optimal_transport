module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ApexPlans

/-! Author: codex. Adding, swapping and diagonal finite cone plans.
These operations preserve the concrete homogeneous endpoint constraints. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Sums of admissible finite plans have the summed homogeneous endpoints. -/
theorem AdmissiblePlan.add {μ₀ μ₁ ν₀ ν₁ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan ν₀ ν₁ β) :
    AdmissiblePlan ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩
      ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ (α + β) := by
  constructor
  · rw [homogeneousMarginalAt_add, hα.1, hβ.1]
    rfl
  · rw [homogeneousMarginalAt_add, hα.2, hβ.2]
    rfl

/-- Swapping the two coordinates swaps the homogeneous endpoints. -/
theorem AdmissiblePlan.swap {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α) :
    AdmissiblePlan ν μ (α.map Prod.swap) := by
  constructor
  · rw [homogeneousMarginalAt_first, FinitePlan.first_swap,
      ← homogeneousMarginalAt_second]
    exact hα.2
  · rw [homogeneousMarginalAt_second, FinitePlan.second_swap,
      ← homogeneousMarginalAt_first]
    exact hα.1

/-- The measurable swap preserves cost without requiring a Borel base or measurable cost. -/
theorem conePlanCost_swap [PseudoMetricSpace X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (α.map Prod.swap) = conePlanCost α := by
  change (∫⁻ p : PhysicalCone X × PhysicalCone X, cost p.1 p.2
    ∂(α : Measure (PhysicalCone X × PhysicalCone X)).map MeasurableEquiv.prodComm) = _
  rw [lintegral_map_equiv]
  apply lintegral_congr
  intro p
  exact congrArg ENNReal.ofReal (costSq_comm p.2 p.1)

/-- The unit-radius diagonal is an admissible plan from a measure to itself. -/
theorem diagonalPlan_admissible (μ : HKMeasure X) :
    AdmissiblePlan μ μ (μ.toFiniteMeasure.map (fun x ↦ (unitLift x, unitLift x))) := by
  have hd : Measurable (fun x : X ↦ (unitLift x, unitLift x)) :=
    measurable_unitLift.prodMk measurable_unitLift
  constructor <;>
    simp only [homogeneousMarginalAt, FiniteMeasure.toMeasure_map, ite_true,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      Measure.map_map measurable_fst hd, Measure.map_map measurable_snd hd,
      Function.comp_def, homogeneousMarginal_unitLift]

/-- The unit-radius diagonal has zero cost, with no measurability assumption on distance. -/
theorem diagonalPlan_cost [PseudoMetricSpace X] (μ : HKMeasure X) :
    conePlanCost (μ.toFiniteMeasure.map (fun x ↦ (unitLift x, unitLift x))) = 0 := by
  apply le_antisymm ?_ bot_le
  change (∫⁻ p, cost p.1 p.2 ∂(μ.toFiniteMeasure : Measure X).map
    (fun x ↦ (unitLift x, unitLift x))) ≤ 0
  calc
    _ ≤ ∫⁻ x, cost (unitLift x) (unitLift x) ∂(μ.toFiniteMeasure : Measure X) :=
      lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2)
        (measurable_unitLift.prodMk measurable_unitLift).aemeasurable
    _ = 0 := by norm_num [cost, costSq, unitLift, positive, Real.pi_pos.le]

end EVIPaper
