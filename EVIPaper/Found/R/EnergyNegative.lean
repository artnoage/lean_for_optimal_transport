module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.RelaxedEnergy
public import EVIPaper.Found.R.EnergyMinorant

/-! Author: codex. Actual negative-part guards for the extended internal energy.
Either a finite zero slope or a finite reference measure makes the guard automatic. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The absolutely continuous mass is at most the total mass of a finite measure. -/
theorem measureDensity_lintegral_le (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] :
    (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) ≤
      (μ.toFiniteMeasure : Measure X) univ := by
  have hm : (μ.toFiniteMeasure : Measure X) univ = singularMass reference μ +
      ∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference := by
    simpa only [singularMass, Measure.add_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using
      congrArg (fun m : Measure X ↦ m univ) (measureDensity_decomposition μ reference)
  rw [hm]
  exact le_add_left le_rfl

/-- A nonnegative affine bound for the negative density gives an extended integral bound.
No measurability or convexity hypothesis on E itself is needed for this inequality. -/
theorem energyNegative_le_of_linear_bound (E : ℝ → ℝ) (reference : Measure X)
    [SigmaFinite reference] (μ : HKMeasure X) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ c : ℝ, 0 ≤ c → -E c ≤ A * c + B) :
    energyNegative E reference μ ≤ ENNReal.ofReal A * (μ.toFiniteMeasure : Measure X) univ +
      ENNReal.ofReal B * reference univ := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal A *
      ENNReal.ofReal (measureDensity μ reference x)) :=
    measurable_const.mul (measureDensity_measurable μ reference).ennreal_ofReal
  calc
    energyNegative E reference μ ≤ ∫⁻ x, ENNReal.ofReal A *
        ENNReal.ofReal (measureDensity μ reference x) + ENNReal.ofReal B ∂reference := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_add (mul_nonneg hA (measureDensity_nonneg μ reference x)) hB,
        ENNReal.ofReal_mul hA] using
        ENNReal.ofReal_le_ofReal (hbound _ (measureDensity_nonneg μ reference x))
    _ = ENNReal.ofReal A * (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) +
        ENNReal.ofReal B * reference univ := by
      rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const]
    _ ≤ _ := by
      gcongr
      exact measureDensity_lintegral_le μ reference

/-- Any finite real lower bound on the zero slope controls the negative integral by mass. -/
theorem energyNegative_le_of_le_slopeZero (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    energyNegative E reference μ ≤
      ENNReal.ofReal (max (-e) 0) * (μ.toFiniteMeasure : Measure X) univ := by
  have h := energyNegative_le_of_linear_bound E reference μ (le_max_right (-e) 0)
    (le_refl (0 : ℝ)) (fun c hc ↦ by
      have hlow := Sec2.mul_le_of_le_slopeZero hE0 he hc
      have hmul := mul_le_mul_of_nonneg_right (le_max_left (-e) 0) hc
      nlinarith)
  simpa only [ENNReal.ofReal_zero, zero_mul, add_zero] using h

theorem energyNegative_ne_top_of_le_slopeZero (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) : energyNegative E reference μ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (energyNegative_le_of_le_slopeZero E hE0 reference μ he)

/-- The finite-zero-slope hypothesis supplies the negative-part guard on any sigma-finite base. -/
theorem energyNegative_ne_top_of_slopeZero_ne_bot (E : ℝ → ℝ) (hE0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hzero : Sec2.slopeZero E ≠ ⊥) : energyNegative E reference μ ≠ ⊤ :=
  energyNegative_ne_top_of_le_slopeZero E hE0 reference μ (EReal.coe_toReal_le hzero)

/-- Finite reference measure supplies the guard even when the zero slope is minus infinity. -/
theorem energyNegative_ne_top_of_finite_reference {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [IsFiniteMeasure reference] (μ : HKMeasure X) :
    energyNegative E reference μ ≠ ⊤ := by
  obtain ⟨a, b, ha, hb, hlow⟩ := hE.exists_nonpos_affine_minorant
  have h := energyNegative_le_of_linear_bound E reference μ (neg_nonneg.mpr ha)
    (neg_nonneg.mpr hb) (fun c hc ↦ by nlinarith [hlow c hc])
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩) h

end EVIPaper
