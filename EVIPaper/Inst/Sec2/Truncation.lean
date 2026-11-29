module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Truncation
public import EVIPaper.Found.R.EnergyDomination

/-! Author: codex. Section 2 truncation estimates for the concrete HK distance and energy. -/

@[expose] public section

namespace EVIPaper.Sec2

open MeasureTheory Set

/-- Both inequalities of `prelim:eq-truncHK` hold for restriction to every measurable set. -/
theorem prelim_eq_truncHK {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) (hzero : slopeZero E ≠ ⊥) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict s⟩ ^ 2 ≤ ((μ.toFiniteMeasure : Measure X) sᶜ).toReal ∧
      relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict s⟩
          (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) ≤
        relaxedEnergy E hE reference μ
            (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) +
          ((max (-(slopeZero E).toReal) 0 * ((μ.toFiniteMeasure : Measure X) sᶜ).toReal : ℝ) :
            EReal) :=
  ⟨hkDistance_restrict_sq_le μ hs,
    relaxedEnergy_restrict_le hE reference μ hs (EReal.coe_toReal_le hzero)⟩

end EVIPaper.Sec2
