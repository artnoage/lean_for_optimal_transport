module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyVariation

/-! Author: codex. Section 7 energy comparison for actual finite measures. -/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Set

/-- Equation `shk:eq-energy`, including the equality of the two Jordan masses.
The reference is σ-finite, the endpoint slopes are finite and the measures have equal mass. -/
theorem shk_eq_energy_measures {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
    (ν μ : HKMeasure X) (hmass : (ν.toFiniteMeasure : Measure X) univ = (μ.toFiniteMeasure : Measure X) univ)
    (hzero : Sec2.slopeZero E ≠ ⊥) (hinf : Sec2.slopeInf E ≠ ⊤) :
    let j := ((ν.toFiniteMeasure : Measure X).toSignedMeasure -
      (μ.toFiniteMeasure : Measure X).toSignedMeasure).toJordanDecomposition
    j.posPart univ = j.negPart univ ∧
      relaxedEnergy E hE reference ν (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) -
        relaxedEnergy E hE reference μ (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ≤
          ((((Sec2.slopeInf E).toReal - (Sec2.slopeZero E).toReal) * (j.posPart univ).toReal : ℝ) : EReal) := by
  have hm := jordan_mass_eq_of_mass_eq _ _ hmass
  refine ⟨hm, ?_⟩
  have h := relaxedEnergy_sub_le_jordan hE reference ν μ
    (EReal.coe_toReal_le hzero) (EReal.le_coe_toReal hinf)
  dsimp only at h ⊢
  rwa [← hm, ← sub_mul] at h

end EVIPaper.Sec7
