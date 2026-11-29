module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ProbabilityRestriction
public import EVIPaper.Found.R.EnergyUpper

/-! Author: codex. Section 2 mass bounds and the energy cost of normalizing a restriction. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- Removing a probability tail and adding the same mass back costs at most the
difference between an upper recession bound and a lower zero-slope bound times the tail. -/
theorem relaxedEnergy_normalizedRestrict_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (ν : SHKMeasure X) {s : Set X}
    (hs : MeasurableSet s) (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) {e L : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hL : Sec2.slopeInf E ≤ (L : EReal)) :
    relaxedEnergy E hE reference (ν.normalizedRestrict hs htail).toHKMeasure
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) ≤
      relaxedEnergy E hE reference ν.toHKMeasure
          (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) +
        (((L - e) * ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal : ℝ) : EReal) := by
  let raw : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict s⟩
  let norm := (ν.normalizedRestrict hs htail).toHKMeasure
  let tail := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
  let energy (μ : HKMeasure X) := relaxedEnergy E hE reference μ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  have hup := relaxedEnergy_le_of_dominated hE reference (μ := raw) (ν := norm)
    (ν.restrict_le_normalizedRestrict hs htail) hL
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  have hmass : (((norm.toFiniteMeasure : Measure X) - raw.toFiniteMeasure) univ).toReal = tail :=
    congrArg ENNReal.toReal (ν.normalizedRestrict_sub_restrict_mass hs htail)
  rw [hmass] at hup
  have hcut : energy raw ≤ energy ν.toHKMeasure - ((e * tail : ℝ) : EReal) :=
    (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
      (relaxedEnergy_restrict_add_le hE reference ν.toHKMeasure hs he)
  calc
    energy norm ≤ energy raw + (L * tail : ℝ) := hup
    _ ≤ (energy ν.toHKMeasure - (e * tail : ℝ)) + (L * tail : ℝ) := by gcongr
    _ = energy ν.toHKMeasure + ((L - e) * tail : ℝ) := by
      rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
      congr 2
      ring

namespace Sec2

/-- Both concrete inequalities of `prelim:eq-energybounds` with their exact finite slopes. -/
theorem prelim_eq_energybounds {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hzero : slopeZero E ≠ ⊥) (hinf : slopeInf E ≠ ⊤) :
    (((slopeZero E).toReal * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) ≤
        relaxedEnergy E hE reference μ
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ∧
      relaxedEnergy E hE reference μ
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ≤
        (((slopeInf E).toReal * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) :=
  ⟨relaxedEnergy_mass_lower hE reference μ _ (EReal.coe_toReal_le hzero),
    relaxedEnergy_mass_upper hE reference μ (EReal.le_coe_toReal hinf) _⟩

/-- Equation `prelim:eq-truncEs` for every measurable set with less than unit tail. -/
theorem prelim_eq_truncEs {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (ν : SHKMeasure X) {s : Set X}
    (hs : MeasurableSet s) (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1)
    (hzero : slopeZero E ≠ ⊥) (hinf : slopeInf E ≠ ⊤) :
    relaxedEnergy E hE reference (ν.normalizedRestrict hs htail).toHKMeasure
        (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ≤
      relaxedEnergy E hE reference ν.toHKMeasure
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) +
        ((((slopeInf E).toReal - (slopeZero E).toReal) *
          ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal : ℝ) : EReal) :=
  relaxedEnergy_normalizedRestrict_le hE reference ν hs htail
    (EReal.coe_toReal_le hzero) (EReal.le_coe_toReal hinf)

end Sec2
end EVIPaper
