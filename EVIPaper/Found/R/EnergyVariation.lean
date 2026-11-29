module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.MeasureVariation
public import EVIPaper.Found.R.EnergyUpper

/-! Author: codex. Energy increments in terms of the Jordan parts of the measure change. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- Adding the positive variation costs at most L per unit of mass, and removing
the negative variation saves at least e per unit. The two masses can differ. -/
theorem relaxedEnergy_sub_le_jordan {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (ν μ : HKMeasure X) {e L : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) (hL : Sec2.slopeInf E ≤ (L : EReal)) :
    let j := ((ν.toFiniteMeasure : Measure X).toSignedMeasure -
      (μ.toFiniteMeasure : Measure X).toSignedMeasure).toJordanDecomposition
    relaxedEnergy E hE reference ν (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) -
      relaxedEnergy E hE reference μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) ≤
        ((L * (j.posPart univ).toReal - e * (j.negPart univ).toReal : ℝ) : EReal) := by
  let n : Measure X := ν.toFiniteMeasure
  let m : Measure X := μ.toFiniteMeasure
  let upper : HKMeasure X := ⟨⟨(n - m) + m, inferInstance⟩⟩
  let energy (θ : HKMeasure X) := relaxedEnergy E hE reference θ
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  have hbalance := measure_variation_balance n m
  have hm : m ≤ (upper.toFiniteMeasure : Measure X) := Measure.le_add_left le_rfl
  have hn : n ≤ (upper.toFiniteMeasure : Measure X) := by
    change n ≤ (n - m) + m
    rw [hbalance]
    exact Measure.le_add_left le_rfl
  have hadd := relaxedEnergy_le_of_dominated hE reference (μ := μ) (ν := upper) hm hL
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he)
  have hremove := relaxedEnergy_dominated hE reference (ν := ν) (μ := upper) hn he
  change energy upper ≤ energy μ + ((L * ((((n - m) + m) - m) univ).toReal : ℝ) : EReal) at hadd
  change energy ν + ((e * ((((n - m) + m) - n) univ).toReal : ℝ) : EReal) ≤ energy upper at hremove
  rw [Measure.add_sub_cancel] at hadd
  rw [hbalance, Measure.add_sub_cancel] at hremove
  have h := (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    (hremove.trans hadd)
  rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, ← sub_eq_add_neg] at h
  dsimp only
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact EReal.sub_le_of_le_add' h

end EVIPaper
