module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyShift

/-! Author: codex. Energy comparison for dominated finite measures and measurable restrictions. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

/-- Subtracting a real lower bound on the zero slope makes the density nondecreasing. -/
theorem Sec2.IsEnergyDensity.monotoneOn_sub_linear {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    MonotoneOn (fun c ↦ E c - e * c) (Ici 0) := by
  intro u hu v hv huv
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  change E u - e * u ≤ E v - e * v
  rcases hu.eq_or_lt with rfl | hu
  · simpa [hE.map_zero] using sub_nonneg.mpr (Sec2.mul_le_of_le_slopeZero hE.map_zero he hv)
  · have hv' := hu.trans_le huv
    have hnonneg : 0 ≤ E u / u - e :=
      sub_nonneg.mpr ((le_div_iff₀ hu).mpr (Sec2.coe_le_slopeZero_iff.mp he u hu))
    calc
      E u - e * u = u * (E u / u - e) := by field_simp
      _ ≤ v * (E v / v - e) :=
        mul_le_mul huv (sub_le_sub_right (hE.quotient_mono hu huv) e) hnonneg hv
      _ = E v - e * v := by field_simp

variable {X : Type*} [MeasurableSpace X]

/-- Ordering finite measures orders their real densities almost everywhere for the reference. -/
theorem measureDensity_mono_ae (reference : Measure X) [SigmaFinite reference]
    {ν μ : HKMeasure X} (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) :
    measureDensity ν reference ≤ᵐ[reference] measureDensity μ reference := by
  let small : Measure X := ν.toFiniteMeasure
  let large : Measure X := μ.toFiniteMeasure
  have hsum : large - small + small = large := Measure.sub_add_cancel_of_le hle
  have hadd := Measure.rnDeriv_add (large - small) small reference
  rw [hsum] at hadd
  filter_upwards [hadd, Measure.rnDeriv_lt_top large reference] with x hx hfin
  apply ENNReal.toReal_mono hfin.ne
  change small.rnDeriv reference x ≤ large.rnDeriv reference x
  rw [hx, Pi.add_apply]
  exact le_add_left le_rfl

/-- Ordering finite measures also orders their total singular masses. -/
theorem singularMass_mono (reference : Measure X) [SigmaFinite reference]
    {ν μ : HKMeasure X} (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) :
    singularMass reference ν ≤ singularMass reference μ := by
  let small : Measure X := ν.toFiniteMeasure
  let large : Measure X := μ.toFiniteMeasure
  have hsum : large - small + small = large := Measure.sub_add_cancel_of_le hle
  change small.singularPart reference univ ≤ large.singularPart reference univ
  rw [← hsum, Measure.singularPart_add, Measure.add_apply]
  exact le_add_left le_rfl

/-- The nonnegative integral of the shifted density is monotone under domination. -/
theorem energyPositive_shift_mono {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] {ν μ : HKMeasure X}
    (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    energyPositive (fun c ↦ E c - e * c) reference ν ≤
      energyPositive (fun c ↦ E c - e * c) reference μ := by
  apply lintegral_mono_ae
  filter_upwards [measureDensity_mono_ae reference hle] with x hx
  exact ENNReal.ofReal_le_ofReal (hE.monotoneOn_sub_linear he
    (measureDensity_nonneg ν reference x) (measureDensity_nonneg μ reference x) hx)

/-- Energy of a dominated measure plus the signed cost of all removed mass. -/
theorem relaxedEnergy_dominated {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] {ν μ : HKMeasure X}
    (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE reference ν (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) +
      ((e * (((μ.toFiniteMeasure : Measure X) - ν.toFiniteMeasure) univ).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE reference μ
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) := by
  let small : Measure X := ν.toFiniteMeasure
  let large : Measure X := μ.toFiniteMeasure
  have hmass : (small univ).toReal + ((large - small) univ).toReal = (large univ).toReal := by
    rw [Measure.sub_apply MeasurableSet.univ hle, ENNReal.toReal_sub_of_le (hle univ)
      (measure_ne_top _ _)]
    ring
  have hL : 0 ≤ Sec2.slopeInf E - (e : EReal) :=
    (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top e)) (Or.inr (EReal.coe_ne_bot e))).mpr
      (he.trans (Sec2.slopeZero_le_slopeInf E))
  rw [relaxedEnergy_shift hE reference ν _ he, relaxedEnergy_shift hE reference μ _ he,
    add_assoc _ ((e * (small univ).toReal : ℝ) : EReal), ← EReal.coe_add, ← mul_add, hmass]
  exact add_le_add_left (add_le_add
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (energyPositive_shift_mono hE reference hle he))
    (mul_le_mul_of_nonneg_left
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (singularMass_mono reference hle)) hL)) _

/-- Each finite measure dominated by a finite-energy measure has finite energy. -/
theorem relaxedEnergy_lt_top_of_dominated {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] {ν μ : HKMeasure X}
    (hle : (ν.toFiniteMeasure : Measure X) ≤ μ.toFiniteMeasure) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E)
    (hfinite : relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) < ⊤) :
    relaxedEnergy E hE reference ν (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) <
      ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro htop
  have h := relaxedEnergy_dominated hE reference hle he
  rw [htop, EReal.top_add_coe] at h
  exact (not_le_of_gt hfinite) h

/-- Restriction to a measurable set retains the signed lower slope on the tail mass. -/
theorem relaxedEnergy_restrict_add_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict s⟩
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) +
      ((e * ((μ.toFiniteMeasure : Measure X) sᶜ).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE reference μ
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) := by
  let m : Measure X := μ.toFiniteMeasure
  have htail : ((m - m.restrict s) univ) = m sᶜ := by
    rw [Measure.sub_apply MeasurableSet.univ Measure.restrict_le_self, Measure.restrict_apply_univ,
      measure_compl hs (measure_ne_top m s)]
  dsimp only [m] at htail
  simpa only [FiniteMeasure.restrict_measure_eq, htail] using
    (relaxedEnergy_dominated hE reference (ν := ⟨μ.toFiniteMeasure.restrict s⟩) (μ := μ)
      Measure.restrict_le_self he)

/-- Energy part of `prelim:eq-truncHK`, for an arbitrary measurable set. -/
theorem relaxedEnergy_restrict_le {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict s⟩
        (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) ≤
      relaxedEnergy E hE reference μ (energyNegative_ne_top_of_le_slopeZero E hE.map_zero _ _ he) +
        ((max (-e) 0 * ((μ.toFiniteMeasure : Measure X) sᶜ).toReal : ℝ) : EReal) := by
  have h := (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
    (relaxedEnergy_restrict_add_le hE reference μ hs he)
  rw [sub_eq_add_neg, ← EReal.coe_neg, ← neg_mul] at h
  exact h.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_right (le_max_left (-e) 0) ENNReal.toReal_nonneg)) _)

end EVIPaper
