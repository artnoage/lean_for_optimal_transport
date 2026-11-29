module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.HKSpecificEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! codex. Finite energy and Bochner integration of the specific energy.
An integrable upper bound suffices once the negative integral is finite. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

theorem relaxedEnergy_ne_top_iff_hkSpecificEnergy_positive_ne_top {E : ℝ → ℝ}
    (hE : Sec2.IsEnergyDensity E) (m : Measure X) [SigmaFinite m] (μ : HKMeasure X)
    (hn : energyNegative E m μ ≠ ⊤) :
    relaxedEnergy E hE m μ hn ≠ ⊤ ↔
      (∫⁻ x, (hkSpecificEnergy E m μ x).toENNReal ∂μ.toFiniteMeasure.toMeasure) ≠ ⊤ := by
  have hneg := hkSpecificEnergy_negative_ne_top hE m μ hn
  rw [relaxedEnergy_eq_integral_hkSpecificEnergy hE m μ hn, ← EReal.coe_ennreal_toReal hneg]
  constructor
  · intro h hp
    apply h
    rw [hp, EReal.coe_ennreal_top, EReal.top_sub_coe]
  · intro hp
    rw [← EReal.coe_ennreal_toReal hp, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

private theorem specific_real_parts (r : ℝ) :
    (ENNReal.ofReal r).toReal - (ENNReal.ofReal (-r)).toReal = r := by
  simp only [ENNReal.toReal_ofReal']
  grind

/-- For finite energy, the specific energy is real almost everywhere. Its real
representative is integrable and its Bochner integral equals the energy. -/
theorem hkSpecificEnergy_integral_of_finite {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) (hn : energyNegative E m μ ≠ ⊤)
    (hfinite : relaxedEnergy E hE m μ hn ≠ ⊤) :
    (∀ᵐ x ∂μ.toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy E m μ x).toReal : EReal) = hkSpecificEnergy E m μ x) ∧
    Integrable (fun x ↦ (hkSpecificEnergy E m μ x).toReal) μ.toFiniteMeasure.toMeasure ∧
    (∫ x, (hkSpecificEnergy E m μ x).toReal ∂μ.toFiniteMeasure.toMeasure) =
      (relaxedEnergy E hE m μ hn).toReal := by
  let F := hkSpecificEnergy E m μ
  have hm : Measurable F := measurable_hkSpecificEnergy hE m μ
  have hp := (relaxedEnergy_ne_top_iff_hkSpecificEnergy_positive_ne_top hE m μ hn).mp hfinite
  have hn' := hkSpecificEnergy_negative_ne_top hE m μ hn
  have hreal : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, ((F x).toReal : EReal) = F x :=
    (ae_lt_top hm.ereal_toENNReal hp).mono fun x hx ↦
      EReal.coe_toReal (EReal.toENNReal_ne_top_iff.mp hx.ne) (hkSpecificEnergy_ne_bot E m μ x)
  have hparts : (fun x ↦ (F x).toENNReal.toReal - (-(F x)).toENNReal.toReal) =ᵐ[μ.toFiniteMeasure.toMeasure]
      (fun x ↦ (F x).toReal) := by
    filter_upwards [hreal] with x hx
    calc
      _ = (ENNReal.ofReal (F x).toReal).toReal - (ENNReal.ofReal (-(F x).toReal)).toReal := by
        conv_lhs => rw [← hx, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
      _ = _ := specific_real_parts _
  have hint := ((integrable_toReal_of_lintegral_ne_top hm.ereal_toENNReal.aemeasurable hp).sub
    (integrable_toReal_of_lintegral_ne_top hm.neg.ereal_toENNReal.aemeasurable hn')).congr hparts
  refine ⟨hreal, hint, ?_⟩
  have hp' : (∫⁻ x, ENNReal.ofReal (F x).toReal ∂μ.toFiniteMeasure.toMeasure) =
      ∫⁻ x, (F x).toENNReal ∂μ.toFiniteMeasure.toMeasure :=
    lintegral_congr_ae (hreal.mono fun _ hx ↦ congrArg EReal.toENNReal hx)
  have hn'' : (∫⁻ x, ENNReal.ofReal (-(F x).toReal) ∂μ.toFiniteMeasure.toMeasure) =
      ∫⁻ x, (-(F x)).toENNReal ∂μ.toFiniteMeasure.toMeasure := by
    apply lintegral_congr_ae
    filter_upwards [hreal] with x hx
    simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal] using
      congrArg (fun a : EReal ↦ (-a).toENNReal) hx
  change (∫ x, (F x).toReal ∂_) = _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hp', hn'',
    relaxedEnergy_eq_integral_hkSpecificEnergy hE m μ hn,
    ← EReal.coe_ennreal_toReal hp, ← EReal.coe_ennreal_toReal hn', ← EReal.coe_sub, EReal.toReal_coe]

/-- An integrable real majorant controls the guarded extended energy and proves its finiteness. -/
theorem relaxedEnergy_le_integral_of_hkSpecificEnergy_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) (hn : energyNegative E m μ ≠ ⊤)
    {g : X → ℝ} (hg : Integrable g μ.toFiniteMeasure.toMeasure)
    (hle : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, hkSpecificEnergy E m μ x ≤ (g x : EReal)) :
    relaxedEnergy E hE m μ hn ≠ ⊤ ∧
      relaxedEnergy E hE m μ hn ≤ ((∫ x, g x ∂μ.toFiniteMeasure.toMeasure : ℝ) : EReal) := by
  have hp : (∫⁻ x, (hkSpecificEnergy E m μ x).toENNReal ∂μ.toFiniteMeasure.toMeasure) < ⊤ := calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ.toFiniteMeasure.toMeasure :=
      lintegral_mono_ae (hle.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)
    _ ≤ ∫⁻ x, ‖g x‖ₑ ∂μ.toFiniteMeasure.toMeasure := lintegral_mono fun x ↦ Real.ofReal_le_enorm (g x)
    _ < ⊤ := hg.hasFiniteIntegral
  have hf := (relaxedEnergy_ne_top_iff_hkSpecificEnergy_positive_ne_top hE m μ hn).mpr hp.ne
  obtain ⟨hreal, hint, hident⟩ := hkSpecificEnergy_integral_of_finite hE m μ hn hf
  refine ⟨hf, ?_⟩
  rw [← EReal.coe_toReal hf (relaxedEnergy_ne_bot E hE m μ hn), ← hident, EReal.coe_le_coe_iff]
  apply integral_mono_ae hint hg
  filter_upwards [hle, hreal] with x hx hr
  exact EReal.coe_le_coe_iff.mp (hr.le.trans hx)

end EVIPaper
