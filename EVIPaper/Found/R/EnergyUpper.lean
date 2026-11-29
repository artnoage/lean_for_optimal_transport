module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyDomination
public import EVIPaper.Found.R.EnergyIncrement

/-! Author: codex. Upper estimates for the energy of an actual finite measure.
The recession slope bounds every added unit of mass, including singular mass. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- A finite upper recession bound makes the positive density integral finite. -/
theorem energyPositive_ne_top_of_slopeInf_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) : energyPositive E reference μ ≠ ⊤ := by
  have hb := energyNegative_le_of_linear_bound (fun c ↦ -E c) reference μ (le_max_right L 0)
    (le_refl (0 : ℝ)) (fun c hc ↦ by
      simpa using (Sec2.le_mul_of_slopeInf_le hE.map_zero hL hc).trans
        (mul_le_mul_of_nonneg_right (le_max_left L 0) hc))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (by simpa [energyPositive, energyNegative] using hb)

/-- At finite recession slope the negative-part guard gives ordinary integrability. -/
theorem energyDensity_integrable_of_slopeInf_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) (hn : energyNegative E reference μ ≠ ⊤) :
    Integrable (fun x ↦ E (measureDensity μ reference x)) reference := by
  have hm := energyDensity_measurable hE μ reference
  have hp := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
    (energyPositive_ne_top_of_slopeInf_le hE reference μ hL)
  have hneg := integrable_toReal_of_lintegral_ne_top hm.neg.ennreal_ofReal.aemeasurable hn
  apply (hp.sub hneg).congr
  filter_upwards with x
  let y := E (measureDensity μ reference x)
  change (ENNReal.ofReal y).toReal - (ENNReal.ofReal (-y)).toReal = y
  rcases le_total 0 y with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
  · simp [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_of_nonpos h]

/-- Subtracting the energy from its upper linear mass bound gives a real density
integral and a nonnegative correction for the singular mass. -/
theorem relaxedEnergy_upper_shift {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) (hn : energyNegative E reference μ ≠ ⊤) :
    relaxedEnergy E hE reference μ hn =
      ((L * ((μ.toFiniteMeasure : Measure X) univ).toReal -
        (∫ x, L * measureDensity μ reference x - E (measureDensity μ reference x) ∂reference) -
        (L - (Sec2.slopeInf E).toReal) * (singularMass reference μ).toReal : ℝ) : EReal) := by
  have hd : Integrable (measureDensity μ reference) reference := Measure.integrable_toReal_rnDeriv
  have hi := energyDensity_integrable_of_slopeInf_le hE reference μ hL hn
  have hp := energyPositive_ne_top_of_slopeInf_le hE reference μ hL
  have hs := singularMass_ne_top reference μ
  have hl := EReal.coe_toReal (hL.trans_lt (EReal.coe_lt_top _)).ne (Sec2.bot_lt_slopeInf E).ne'
  have hmass := congrArg ENNReal.toReal (measureDensity_mass_decomposition μ reference)
  rw [ENNReal.toReal_add
    (ne_top_of_le_ne_top (measure_ne_top _ _) (measureDensity_lintegral_le μ reference)) hs,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all reference (measureDensity_nonneg μ reference)) hd.aestronglyMeasurable] at hmass
  have he : ∫ x, E (measureDensity μ reference x) ∂reference =
      (energyPositive E reference μ).toReal - (energyNegative E reference μ).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [relaxedEnergy, ← hl, ← EReal.coe_ennreal_toReal hs, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add,
    integral_sub (hd.const_mul L) hi, integral_const_mul, ← hmass, he]
  simp only [EReal.toReal_coe]
  congr 1
  ring

/-- The upper mass estimate in Section 2, including negative recession slopes. -/
theorem relaxedEnergy_mass_upper {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) (hn : energyNegative E reference μ ≠ ⊤) :
    relaxedEnergy E hE reference μ hn ≤ ((L * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) :
      EReal) := by
  rw [relaxedEnergy_upper_shift hE reference μ hL hn, EReal.coe_le_coe_iff]
  have hI := integral_nonneg (μ := reference) (fun x ↦ sub_nonneg.mpr
    (Sec2.le_mul_of_slopeInf_le hE.map_zero hL (measureDensity_nonneg μ reference x)))
  have hl : (Sec2.slopeInf E).toReal ≤ L := by
    simpa using EReal.toReal_le_toReal hL (Sec2.bot_lt_slopeInf E).ne' (EReal.coe_ne_top L)
  have hsing := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ (singularMass reference μ).toReal from ENNReal.toReal_nonneg)
  linarith

/-- Increasing a measure costs at most the upper recession bound times the added mass. -/
theorem relaxedEnergy_le_of_dominated {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] {μ ν : HKMeasure X}
    (hle : (μ.toFiniteMeasure : Measure X) ≤ ν.toFiniteMeasure) {L : ℝ}
    (hL : Sec2.slopeInf E ≤ (L : EReal)) (hm : energyNegative E reference μ ≠ ⊤)
    (hn : energyNegative E reference ν ≠ ⊤) :
    relaxedEnergy E hE reference ν hn ≤ relaxedEnergy E hE reference μ hm +
      ((L * (((ν.toFiniteMeasure : Measure X) - μ.toFiniteMeasure) univ).toReal : ℝ) : EReal) := by
  have hi (θ : HKMeasure X) (hθ : energyNegative E reference θ ≠ ⊤) :
      Integrable (fun x ↦ L * measureDensity θ reference x - E (measureDensity θ reference x))
        reference := by
    have hd : Integrable (measureDensity θ reference) reference := Measure.integrable_toReal_rnDeriv
    exact (hd.const_mul L).sub (energyDensity_integrable_of_slopeInf_le hE reference θ hL hθ)
  have hI := integral_mono_ae (hi μ hm) (hi ν hn) (by
    filter_upwards [measureDensity_mono_ae reference hle] with x hx
    have h := Sec3.increment_le_slopeInf hE hL (measureDensity_nonneg μ reference x)
      (sub_nonneg.mpr hx)
    rw [add_sub_cancel] at h
    linarith)
  have hl : (Sec2.slopeInf E).toReal ≤ L := by
    simpa using EReal.toReal_le_toReal hL (Sec2.bot_lt_slopeInf E).ne' (EReal.coe_ne_top L)
  have hs := mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (singularMass_ne_top reference ν) (singularMass_mono reference hle))
    (sub_nonneg.mpr hl)
  rw [relaxedEnergy_upper_shift hE reference ν hL hn,
    relaxedEnergy_upper_shift hE reference μ hL hm, ← EReal.coe_add, EReal.coe_le_coe_iff,
    Measure.sub_apply MeasurableSet.univ hle,
    ENNReal.toReal_sub_of_le (hle univ) (measure_ne_top _ _)]
  linarith

/-- Along a ray of finite measures the energy increase is bounded by the added mass
times the upper recession slope. Zero scale and nonunit initial mass are allowed. -/
theorem relaxedEnergy_smul_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {a b : ℝ≥0} (hab : a ≤ b)
    {L : ℝ} (hL : Sec2.slopeInf E ≤ (L : EReal))
    (ha : energyNegative E reference ⟨a • μ.toFiniteMeasure⟩ ≠ ⊤)
    (hb : energyNegative E reference ⟨b • μ.toFiniteMeasure⟩ ≠ ⊤) :
    relaxedEnergy E hE reference ⟨b • μ.toFiniteMeasure⟩ hb ≤
      relaxedEnergy E hE reference ⟨a • μ.toFiniteMeasure⟩ ha +
        ((L * ((b : ℝ) - a) * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) := by
  let m : Measure X := μ.toFiniteMeasure
  have hle : a • m ≤ b • m := by
    intro s
    change (a : ℝ≥0∞) * m s ≤ (b : ℝ≥0∞) * m s
    gcongr
  have h := relaxedEnergy_le_of_dominated hE reference (μ := ⟨a • μ.toFiniteMeasure⟩)
    (ν := ⟨b • μ.toFiniteMeasure⟩) hle hL ha hb
  have hmass : (((b • m - a • m) univ).toReal) = ((b : ℝ) - a) * (m univ).toReal := by
    rw [Measure.sub_apply MeasurableSet.univ hle,
      ENNReal.toReal_sub_of_le (hle univ) (measure_ne_top _ _)]
    change ((b : ℝ≥0∞) * m univ).toReal - ((a : ℝ≥0∞) * m univ).toReal = _
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
    ring
  simpa only [FiniteMeasure.toMeasure_smul, hmass, mul_assoc, m] using h

end EVIPaper
