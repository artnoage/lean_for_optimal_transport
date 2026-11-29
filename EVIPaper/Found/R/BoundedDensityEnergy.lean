module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DensityBandVariation

/-! Author: codex. Finite relaxed energy for bounded absolutely continuous measures. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set

/-- On a finite reference, an absolutely continuous finite measure with bounded density
has finite relaxed energy even when the recession slope is infinite. -/
theorem relaxedEnergy_lt_top_of_bounded_density {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (μ : HKMeasure X) (hac : μ.toFiniteMeasure.toMeasure ≪ m) {u : ℝ}
    (hu : ∀ᵐ x ∂m, measureDensity μ m x ≤ u) :
    relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) < ⊤ := by
  have hc : ContinuousOn E (Icc 0 u) :=
    (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).mono fun _ hx ↦ hx.1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hi : Integrable (fun x ↦ E (measureDensity μ m x)) m :=
    Integrable.of_bound (energyDensity_measurable hE μ m).aestronglyMeasurable B
      (hu.mono fun x hx ↦ hB ⟨_, ⟨measureDensity_nonneg μ m x, hx⟩, rfl⟩)
  rw [relaxedEnergy_ac_eq_integral hE m μ hac hi]
  exact EReal.coe_lt_top _

end EVIPaper
