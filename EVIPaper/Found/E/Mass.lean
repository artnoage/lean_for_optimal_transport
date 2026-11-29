module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.E.Triangle
public import EVIPaper.Found.M.PlanMass

/-! Author: codex. Exact distance to zero and two-sided mass bounds for the actual
cone infimum. Only a base distance function and measurable structure are required. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [Dist X]

/-- The cone infimum from a measure to zero equals its total mass. -/
theorem hkCostInf_zero_right (μ : HKMeasure X) :
    hkCostInf μ ⟨0⟩ = (μ.toFiniteMeasure : Measure X) Set.univ := by
  apply le_antisymm
  · exact (hkCostInf_le_cost (apexSplitPlan_admissible μ ⟨0⟩)).trans_eq
      (apexSplitPlan_admissible μ ⟨0⟩).cost_zero_right
  · apply le_iInf
    intro α
    exact α.2.cost_zero_right.ge

/-- The zero-first identity holds even when the base distance is not symmetric. -/
theorem hkCostInf_zero_left (μ : HKMeasure X) :
    hkCostInf ⟨0⟩ μ = (μ.toFiniteMeasure : Measure X) Set.univ := by
  apply le_antisymm
  · exact (hkCostInf_le_cost (apexSplitPlan_admissible ⟨0⟩ μ)).trans_eq
      (apexSplitPlan_admissible ⟨0⟩ μ).cost_zero_left
  · apply le_iInf
    intro α
    exact α.2.cost_zero_left.ge

theorem hkDistance_zero_right (μ : HKMeasure X) :
    hkDistance μ ⟨0⟩ = Real.sqrt ((μ.toFiniteMeasure : Measure X) Set.univ).toReal := by
  rw [hkDistance, hkCostInf_zero_right]

theorem hkDistance_zero_left (μ : HKMeasure X) :
    hkDistance ⟨0⟩ μ = Real.sqrt ((μ.toFiniteMeasure : Measure X) Set.univ).toReal := by
  rw [hkDistance, hkCostInf_zero_left]

theorem hkDistance_zero_right_sq (μ : HKMeasure X) :
    hkDistance μ ⟨0⟩ ^ 2 = ((μ.toFiniteMeasure : Measure X) Set.univ).toReal := by
  rw [hkDistance_zero_right, Real.sq_sqrt ENNReal.toReal_nonneg]

theorem hkDistance_zero_left_sq (μ : HKMeasure X) :
    hkDistance ⟨0⟩ μ ^ 2 = ((μ.toFiniteMeasure : Measure X) Set.univ).toReal := by
  rw [hkDistance_zero_left, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- The mass-root difference is controlled by the cone infimum, without metric axioms. -/
theorem abs_sqrt_mass_sub_le_hkDistance (μ ν : HKMeasure X) :
    |Real.sqrt ((μ.toFiniteMeasure : Measure X) Set.univ).toReal -
      Real.sqrt ((ν.toFiniteMeasure : Measure X) Set.univ).toReal| ≤ hkDistance μ ν := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨α, hα, hcα⟩ := exists_admissiblePlan_sqrt_cost_lt μ ν hε
  exact (hα.abs_sqrt_mass_sub_le_sqrt_cost.trans_lt hcα).le

/-- Squared lower mass bound, including zero endpoint masses. -/
theorem sqrt_mass_sub_sq_le_hkDistance_sq (μ ν : HKMeasure X) :
    (Real.sqrt ((μ.toFiniteMeasure : Measure X) Set.univ).toReal -
      Real.sqrt ((ν.toFiniteMeasure : Measure X) Set.univ).toReal) ^ 2 ≤
        hkDistance μ ν ^ 2 := by
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_sqrt_mass_sub_le_hkDistance μ ν) 2

/-- Real squared upper mass bound, converted only after checking the finite mass sum. -/
theorem hkDistance_sq_le_mass_add (μ ν : HKMeasure X) :
    hkDistance μ ν ^ 2 ≤ ((μ.toFiniteMeasure : Measure X) Set.univ).toReal +
      ((ν.toFiniteMeasure : Measure X) Set.univ).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (hkCostInf_le_mass_add μ ν)
  simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using h

end EVIPaper
