/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Boundary checks for extended-energy shifts and signed mass bounds. -/

open EVIPaper MeasureTheory Set
open scoped ENNReal

-- Cancellation allows both positive terms to be infinite and nonzero finite correction terms.
example : (⊤ : EReal) - ((3 : ℝ≥0∞) : EReal) =
    ((⊤ : ℝ≥0∞) : EReal) + (((-5 : ℝ) * (2 : ℝ≥0∞).toReal : ℝ) : EReal) := by
  apply ereal_sub_eq_of_shift_balance (p := ⊤) (n := 3) (g := ⊤) (d := 2) (e := -5)
    (by norm_num) (by norm_num)
  simp

-- Vanishing singular mass contributes zero even if the recession slope is infinite.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hs : singularMass reference μ = 0) :
    relaxedEnergy E hE reference μ hneg =
      (energyPositive (fun c ↦ E c - e * c) reference μ : EReal) +
        ((e * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) := by
  rw [relaxedEnergy_shift hE reference μ hneg he]
  simp [hs]

-- Infinite positive density energy remains infinite after subtracting the lower slope.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hp : energyPositive E reference μ = ⊤) :
    energyPositive (fun c ↦ E c - e * c) reference μ = ⊤ :=
  (energyPositive_shift_eq_top_iff hE reference μ he).mpr hp

-- Positive singular mass at infinite recession slope forces infinite total energy.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hL : Sec2.slopeInf E = ⊤)
    (hs : singularMass reference μ ≠ 0) : relaxedEnergy E hE reference μ hneg = ⊤ := by
  rw [relaxedEnergy_shift hE reference μ hneg he, hL, EReal.top_sub_coe,
    EReal.top_mul_coe_ennreal hs, EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
  exact EReal.top_add_coe _

-- Empty base, zero reference and zero endpoint include the infinity-times-zero convention.
example {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE (0 : Measure Empty) (⟨0⟩ : HKMeasure Empty)
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) = 0 := by
  rw [relaxedEnergy_shift hE _ _ _ he]
  simp [energyPositive, singularMass]

-- A positive lower slope gives a strictly positive energy at positive total mass.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) (he : (2 : EReal) ≤ Sec2.slopeZero E)
    (hm : 0 < ((μ.toFiniteMeasure : Measure X) univ).toReal) :
    0 < relaxedEnergy E hE reference μ hneg := by
  have hpos : (0 : EReal) < ((2 * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) :
      EReal) := by exact_mod_cast mul_pos (by norm_num : (0 : ℝ) < 2) hm
  exact hpos.trans_le (relaxedEnergy_mass_lower hE reference μ hneg he)
