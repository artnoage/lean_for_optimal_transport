module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.Defs.Energy

/-! Author: codex. Guarded extended internal energy with its singular part.
The reference measure is explicit. This does not assert any bounded-domain or
finite-zero-slope estimate that would supply the negative-integral guard. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The real Radon–Nikodym density. Its ENNReal version is finite almost everywhere
for a finite measure; the corresponding theorem is recorded in R. -/
noncomputable def measureDensity (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] : X → ℝ :=
  fun x ↦ ((μ.toFiniteMeasure : Measure X).rnDeriv reference x).toReal

/-- Positive part of the absolutely continuous energy. -/
noncomputable def energyPositive (E : ℝ → ℝ) (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (E (measureDensity μ reference x)) ∂reference

/-- Negative part, which must be proved finite before defining the signed energy. -/
noncomputable def energyNegative (E : ℝ → ℝ) (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-E (measureDensity μ reference x)) ∂reference

/-- The singular mass is finite because it is bounded by the original finite measure. -/
noncomputable def singularMass (reference : Measure X)
    [SigmaFinite reference] (μ : HKMeasure X) : ℝ≥0∞ :=
  (μ.toFiniteMeasure : Measure X).singularPart reference Set.univ

/-- Relaxed internal energy for a normalized admissible density and a finite negative part.
`IsEnergyDensity` gives the correct recession meaning to `slopeInf`; for an arbitrary
unnormalized function its supremum formula need not be the recession slope.
The negative-part guard prevents `∞ - ∞`. EReal multiplication uses `∞ * 0 = 0`. -/
noncomputable def relaxedEnergy (E : ℝ → ℝ) (_hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) (_hneg : energyNegative E reference μ ≠ ⊤) : EReal :=
  (energyPositive E reference μ : EReal) - (energyNegative E reference μ : EReal) +
    Sec2.slopeInf E * (singularMass reference μ : EReal)

end EVIPaper
