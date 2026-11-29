module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Mass

/-! Author: codex. Restriction distance bounds for actual finite measures.
No optimizer, LET representation or compatibility of topology and measurability is used. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Removing mass outside a measurable set costs at most that mass. -/
theorem hkCostInf_restrict_le (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    hkCostInf μ ⟨μ.toFiniteMeasure.restrict s⟩ ≤ (μ.toFiniteMeasure : Measure X) sᶜ := by
  have h := hkCostInf_add_le (⟨μ.toFiniteMeasure.restrict s⟩ : HKMeasure X)
    ⟨μ.toFiniteMeasure.restrict s⟩ ⟨μ.toFiniteMeasure.restrict sᶜ⟩ ⟨0⟩
  simpa only [FiniteMeasureOps.restrict_add_compl μ.toFiniteMeasure hs, add_zero,
    hkCostInf_self, hkCostInf_zero_right, zero_add, FiniteMeasure.restrict_measure_eq,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] using h

/-- Squared HK truncation estimate with no Borel, completeness or optimizer assumption. -/
theorem hkDistance_restrict_sq_le (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict s⟩ ^ 2 ≤
      ((μ.toFiniteMeasure : Measure X) sᶜ).toReal := by
  have h := ENNReal.toReal_mono (measure_ne_top _ _) (hkCostInf_restrict_le μ hs)
  simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg] using h

/-- The orientation used by the HK exhaustion interface has the same bound. -/
theorem hkDistance_restrict_rev_sq_le (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    hkDistance ⟨μ.toFiniteMeasure.restrict s⟩ μ ^ 2 ≤
      ((μ.toFiniteMeasure : Measure X) sᶜ).toReal := by
  rw [hkDistance_comm]
  exact hkDistance_restrict_sq_le μ hs

/-- Unsquared restriction estimate, including a zero discarded mass. -/
theorem hkDistance_restrict_le (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict s⟩ ≤
      Real.sqrt ((μ.toFiniteMeasure : Measure X) sᶜ).toReal := by
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hkDistance_nonneg _ _)] using
    Real.sqrt_le_sqrt (hkDistance_restrict_sq_le μ hs)

theorem hkDistance_restrict_rev_le (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    hkDistance ⟨μ.toFiniteMeasure.restrict s⟩ μ ≤
      Real.sqrt ((μ.toFiniteMeasure : Measure X) sᶜ).toReal := by
  rw [hkDistance_comm]
  exact hkDistance_restrict_le μ hs

/-- Restricting away a null complement gives zero HK distance without using separation. -/
theorem hkDistance_restrict_eq_zero_of_compl_null (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) (hnull : (μ.toFiniteMeasure : Measure X) sᶜ = 0) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict s⟩ = 0 := by
  apply le_antisymm _ (hkDistance_nonneg _ _)
  simpa only [hnull, ENNReal.toReal_zero, Real.sqrt_zero] using hkDistance_restrict_le μ hs

end EVIPaper
