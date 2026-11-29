module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyNegative
public import EVIPaper.Found.M.AffineMinorants
import Mathlib.Tactic

/-! codex. The specific internal energy against the finite measure itself.
Its density is the normalized quotient on the reference carrier and the recession
slope on the singular carrier. The original finite-negative-part guard suffices. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The quotient at zero has value zero. The singular carrier has its full extended slope. -/
noncomputable def hkSpecificEnergy (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m]
    (μ : HKMeasure X) : X → EReal := by
  classical
  exact (LSC.carrier μ.toFiniteMeasure.toMeasure m).piecewise
    (fun x ↦ ((E (measureDensity μ m x) / measureDensity μ m x : ℝ) : EReal))
    (fun _ ↦ Sec2.slopeInf E)

theorem measurable_hkSpecificEnergy {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) : Measurable (hkSpecificEnergy E m μ) := by
  apply Measurable.piecewise (LSC.measurableSet_carrier _ _)
  · exact measurable_coe_real_ereal.comp ((energyDensity_measurable hE μ m).div (measureDensity_measurable μ m))
  · exact measurable_const

theorem hkSpecificEnergy_of_mem_carrier {E : ℝ → ℝ} {m : Measure X} [SigmaFinite m] {μ : HKMeasure X}
    {x : X} (hx : x ∈ LSC.carrier μ.toFiniteMeasure.toMeasure m) :
    hkSpecificEnergy E m μ x = ((E (measureDensity μ m x) / measureDensity μ m x : ℝ) : EReal) := by
  classical
  exact Set.piecewise_eq_of_mem _ _ _ hx

theorem hkSpecificEnergy_of_notMem_carrier {E : ℝ → ℝ} {m : Measure X} [SigmaFinite m] {μ : HKMeasure X}
    {x : X} (hx : x ∉ LSC.carrier μ.toFiniteMeasure.toMeasure m) :
    hkSpecificEnergy E m μ x = Sec2.slopeInf E := by
  classical
  exact Set.piecewise_eq_of_notMem _ _ _ hx

theorem hkSpecificEnergy_ne_bot (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) (x : X) :
    hkSpecificEnergy E m μ x ≠ ⊥ := by
  by_cases hx : x ∈ LSC.carrier μ.toFiniteMeasure.toMeasure m
  · rw [hkSpecificEnergy_of_mem_carrier hx]
    exact EReal.coe_ne_bot _
  · rw [hkSpecificEnergy_of_notMem_carrier hx]
    exact (Sec2.bot_lt_slopeInf E).ne'

theorem hkSpecificEnergy_ae_reference (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) :
    ∀ᵐ x ∂m, hkSpecificEnergy E m μ x = ((E (measureDensity μ m x) / measureDensity μ m x : ℝ) : EReal) :=
  (LSC.ae_mem_carrier μ.toFiniteMeasure.toMeasure m).mono fun _ hx ↦ hkSpecificEnergy_of_mem_carrier hx

theorem hkSpecificEnergy_ae_singularPart (E : ℝ → ℝ) (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, hkSpecificEnergy E m μ x = Sec2.slopeInf E :=
  (LSC.ae_notMem_carrier μ.toFiniteMeasure.toMeasure m).mono fun _ hx ↦ hkSpecificEnergy_of_notMem_carrier hx

/-- An extended nonnegative observable of the specific energy splits along the actual
Lebesgue decomposition. -/
theorem lintegral_comp_hkSpecificEnergy {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) {k : EReal → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ x, k (hkSpecificEnergy E m μ x) ∂μ.toFiniteMeasure.toMeasure =
      (∫⁻ x, ENNReal.ofReal (measureDensity μ m x) *
        k ((E (measureDensity μ m x) / measureDensity μ m x : ℝ) : EReal) ∂m) +
        k (Sec2.slopeInf E) * singularMass m μ := by
  let f := fun x ↦ k (hkSpecificEnergy E m μ x)
  have hf : Measurable f := hk.comp (measurable_hkSpecificEnergy hE m μ)
  have hd := congrArg (fun ν ↦ ∫⁻ x, f x ∂ν) (measureDensity_decomposition μ m)
  rw [lintegral_add_measure, lintegral_withDensity_eq_lintegral_mul m
    (measureDensity_measurable μ m).ennreal_ofReal hf] at hd
  refine hd.trans ?_
  rw [add_comm]
  congr 1
  · exact lintegral_congr_ae ((hkSpecificEnergy_ae_reference E m μ).mono fun _ hx ↦ by simp [f, hx])
  · change (∫⁻ x, f x ∂μ.toFiniteMeasure.toMeasure.singularPart m) =
      k (Sec2.slopeInf E) * μ.toFiniteMeasure.toMeasure.singularPart m univ
    rw [← lintegral_const]
    exact lintegral_congr_ae ((hkSpecificEnergy_ae_singularPart E m μ).mono fun _ hx ↦ congrArg k hx)

private theorem weighted_quotient_ofReal {E : ℝ → ℝ} (h0 : E 0 = 0) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal r * ENNReal.ofReal (E r / r) = ENNReal.ofReal (E r) := by
  rcases hr.eq_or_lt with he | hp
  · simp [← he, h0]
  · rw [← ENNReal.ofReal_mul hr, mul_div_cancel₀ _ hp.ne']

theorem lintegral_hkSpecificEnergy_pos {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) :
    (∫⁻ x, (hkSpecificEnergy E m μ x).toENNReal ∂μ.toFiniteMeasure.toMeasure) =
      energyPositive E m μ + (Sec2.slopeInf E).toENNReal * singularMass m μ := by
  rw [lintegral_comp_hkSpecificEnergy hE m μ EReal.continuous_toENNReal.measurable]
  congr 1
  exact lintegral_congr fun x ↦ weighted_quotient_ofReal hE.map_zero (measureDensity_nonneg μ m x)

theorem lintegral_hkSpecificEnergy_neg {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) :
    (∫⁻ x, (-(hkSpecificEnergy E m μ x)).toENNReal ∂μ.toFiniteMeasure.toMeasure) =
      energyNegative E m μ + (-(Sec2.slopeInf E)).toENNReal * singularMass m μ := by
  have hk : Measurable (fun a : EReal ↦ (-a).toENNReal) := measurable_id.neg.ereal_toENNReal
  rw [lintegral_comp_hkSpecificEnergy hE m μ hk]
  congr 1
  apply lintegral_congr
  intro x
  simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal, neg_div] using
    weighted_quotient_ofReal (E := fun r ↦ -E r) (by simp [hE.map_zero]) (measureDensity_nonneg μ m x)

/-- The negative part adds only a finite constant times a finite singular mass. -/
theorem hkSpecificEnergy_negative_ne_top {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) (hn : energyNegative E m μ ≠ ⊤) :
    (∫⁻ x, (-(hkSpecificEnergy E m μ x)).toENNReal ∂μ.toFiniteMeasure.toMeasure) ≠ ⊤ := by
  rw [lintegral_hkSpecificEnergy_neg hE m μ]
  exact ENNReal.add_ne_top.mpr ⟨hn, ENNReal.mul_ne_top
    (EReal.toENNReal_ne_top_iff.mpr (by simpa using (Sec2.bot_lt_slopeInf E).ne'))
    (singularMass_ne_top m μ)⟩

private theorem signed_parts_mul (a : EReal) (b : ℝ≥0∞) :
    ((a.toENNReal * b : ℝ≥0∞) : EReal) - (((-a).toENNReal * b : ℝ≥0∞) : EReal) = a * (b : EReal) := by
  rcases le_total 0 a with ha | ha
  · rw [EReal.toENNReal_of_nonpos (show -a ≤ 0 by simpa using EReal.neg_le_neg_iff.mpr ha), zero_mul, EReal.coe_ennreal_zero,
      sub_zero, EReal.coe_ennreal_mul, EReal.coe_toENNReal ha]
  · rw [EReal.toENNReal_of_nonpos ha, zero_mul, EReal.coe_ennreal_zero, zero_sub,
      EReal.coe_ennreal_mul, EReal.coe_toENNReal (EReal.neg_nonneg.mpr ha), EReal.neg_mul, neg_neg]

/-- The guarded relaxed energy is the extended signed integral of its specific energy
against the finite measure itself, including an infinite recession slope. -/
theorem relaxedEnergy_eq_integral_hkSpecificEnergy {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] (μ : HKMeasure X) (hn : energyNegative E m μ ≠ ⊤) :
    relaxedEnergy E hE m μ hn =
      ((∫⁻ x, (hkSpecificEnergy E m μ x).toENNReal ∂μ.toFiniteMeasure.toMeasure) : EReal) -
      ((∫⁻ x, (-(hkSpecificEnergy E m μ x)).toENNReal ∂μ.toFiniteMeasure.toMeasure) : EReal) := by
  rw [lintegral_hkSpecificEnergy_pos hE m μ, lintegral_hkSpecificEnergy_neg hE m μ, relaxedEnergy,
    ← signed_parts_mul (Sec2.slopeInf E) (singularMass m μ)]
  simp only [EReal.coe_ennreal_add, sub_eq_add_neg,
    EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _))]
  ac_rfl

end EVIPaper
