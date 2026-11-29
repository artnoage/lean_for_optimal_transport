module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FiniteCost
public import EVIPaper.Found.M.PlanOperations

/-! Author: codex. Self-distance, symmetry and subadditivity for the concrete
cone-infimum distance. No optimizer or HK metric interface is used. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Every admissible plan bounds the extended cone infimum, with no finiteness assumption. -/
theorem hkCostInf_le_cost [Dist X] {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α) :
    hkCostInf μ ν ≤ conePlanCost α :=
  iInf_le (fun a : {a : FiniteMeasure (PhysicalCone X × PhysicalCone X) //
    AdmissiblePlan μ ν a} ↦ conePlanCost a.1) ⟨α, hα⟩

/-- The zero-cost diagonal proves zero self-cost without assuming attainment. -/
theorem hkCostInf_self [PseudoMetricSpace X] (μ : HKMeasure X) : hkCostInf μ μ = 0 := by
  have h : hkCostInf μ μ ≤ 0 := by
    simpa only [diagonalPlan_cost] using hkCostInf_le_cost (diagonalPlan_admissible μ)
  exact le_antisymm h bot_le

theorem hkDistance_self [PseudoMetricSpace X] (μ : HKMeasure X) : hkDistance μ μ = 0 := by
  simp only [hkDistance, hkCostInf_self, ENNReal.toReal_zero, Real.sqrt_zero]

/-- Swapped plans prove symmetry without joint measurability of distance. -/
theorem hkCostInf_comm [PseudoMetricSpace X] (μ ν : HKMeasure X) :
    hkCostInf μ ν = hkCostInf ν μ := by
  have h (μ ν : HKMeasure X) : hkCostInf μ ν ≤ hkCostInf ν μ := by
    apply le_iInf
    intro α
    simpa only [conePlanCost_swap] using hkCostInf_le_cost α.2.swap
  exact le_antisymm (h μ ν) (h ν μ)

theorem hkDistance_comm [PseudoMetricSpace X] (μ ν : HKMeasure X) :
    hkDistance μ ν = hkDistance ν μ := by rw [hkDistance, hkDistance, hkCostInf_comm]

/-- Adding finite plans proves squared-cost subadditivity directly at the infimum. -/
theorem hkCostInf_add_le [Dist X] (μ₀ μ₁ ν₀ ν₁ : HKMeasure X) :
    hkCostInf ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩
      ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ≤ hkCostInf μ₀ μ₁ + hkCostInf ν₀ ν₁ := by
  conv_rhs => unfold hkCostInf
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro α
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro β
  simpa only [conePlanCost_add] using hkCostInf_le_cost (α.2.add β.2)

/-- Real squared-distance subadditivity; both infima are finite before conversion. -/
theorem hkDistance_sq_add_le [Dist X] (μ₀ μ₁ ν₀ ν₁ : HKMeasure X) :
    hkDistance ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩
      ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ^ 2 ≤
        hkDistance μ₀ μ₁ ^ 2 + hkDistance ν₀ ν₁ ^ 2 := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hkCostInf_ne_top μ₀ μ₁, hkCostInf_ne_top ν₀ ν₁⟩)
    (hkCostInf_add_le μ₀ μ₁ ν₀ ν₁)
  simpa only [ENNReal.toReal_add (hkCostInf_ne_top μ₀ μ₁) (hkCostInf_ne_top ν₀ ν₁),
    hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg] using h

end EVIPaper
