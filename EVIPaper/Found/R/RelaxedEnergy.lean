module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.RelaxedEnergy
public import EVIPaper.Found.R.Energy

/-! Author: codex. Finiteness guards for the extended internal energy.
These are measure-theoretic facts and algebra; convexity/lsc of the functional is not asserted. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem measureDensity_measurable (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] :
    Measurable (measureDensity μ reference) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem measureDensity_nonneg (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] (x : X) :
    0 ≤ measureDensity μ reference x := ENNReal.toReal_nonneg

/-- An admissible density is only constrained on nonnegative arguments. Factoring
through that domain proves measurability without assuming global measurability of E.
Author: codex, verifying antigravity's checkpoint-2 review note. -/
theorem energyDensity_measurable {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (μ : HKMeasure X) (reference : Measure X) [SigmaFinite reference] :
    Measurable (fun x ↦ E (measureDensity μ reference x)) := by
  have hcont : ContinuousOn E (Set.Ici 0) :=
    hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero
  have hrestrict : Continuous (fun r : Set.Ici (0 : ℝ) ↦ E r) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  have hm : Measurable (fun x ↦ (⟨measureDensity μ reference x,
      measureDensity_nonneg μ reference x⟩ : Set.Ici (0 : ℝ))) :=
    (measureDensity_measurable μ reference).subtype_mk
  exact hrestrict.measurable.comp hm

/-- Real coercion loses no density on a set of positive reference measure. -/
theorem measureDensity_ae (μ : HKMeasure X) (reference : Measure X) [SigmaFinite reference] :
    ∀ᵐ x ∂reference, ENNReal.ofReal (measureDensity μ reference x) =
      (μ.toFiniteMeasure : Measure X).rnDeriv reference x := by
  filter_upwards [Measure.rnDeriv_lt_top (μ.toFiniteMeasure : Measure X) reference] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- The real density and singular part actually reconstruct the finite measure.
Sigma-finiteness of the reference rules out a default, undecomposed RN derivative. -/
theorem measureDensity_decomposition (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] :
    (μ.toFiniteMeasure : Measure X) =
      (μ.toFiniteMeasure : Measure X).singularPart reference +
        reference.withDensity (fun x ↦ ENNReal.ofReal (measureDensity μ reference x)) := by
  rw [withDensity_congr_ae (measureDensity_ae μ reference)]
  exact Measure.haveLebesgueDecomposition_add _ _

theorem singularMass_ne_top (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) :
    singularMass reference μ ≠ ⊤ := measure_ne_top _ _

theorem relaxedEnergy_ne_bot (E : ℝ → ℝ) (hE : Sec2.IsEnergyDensity E) (reference : Measure X)
    [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) : relaxedEnergy E hE reference μ hneg ≠ ⊥ := by
  have hsing : (Sec2.slopeInf E * (singularMass reference μ : EReal)) ≠ ⊥ := by
    rw [EReal.mul_ne_bot]
    exact ⟨Or.inl (Sec2.bot_lt_slopeInf E).ne', Or.inr (by simp),
      Or.inr (by positivity), Or.inr (by simpa using singularMass_ne_top reference μ)⟩
  simp only [relaxedEnergy, sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨⟨by simp, by simpa using hneg⟩, hsing⟩

/-- Vanishing singular mass contributes zero even at infinite recession slope. -/
theorem relaxedEnergy_of_singularMass_zero (E : ℝ → ℝ) (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) (hneg : energyNegative E reference μ ≠ ⊤)
    (hs : singularMass reference μ = 0) :
    relaxedEnergy E hE reference μ hneg =
      (energyPositive E reference μ : EReal) - (energyNegative E reference μ : EReal) := by
  simp [relaxedEnergy, hs]

end EVIPaper
