module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyNegative

/-! Author: codex. Exact shifts of the concrete extended internal energy.
Nonnegative integral identities avoid assuming integrability of the signed density. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The density mass and singular mass add to the total mass. -/
theorem measureDensity_mass_decomposition (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] :
    (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) +
      singularMass reference μ = (μ.toFiniteMeasure : Measure X) univ := by
  simpa only [Measure.add_apply, singularMass, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, add_comm] using
    (congrArg (fun m : Measure X ↦ m univ) (measureDensity_decomposition μ reference)).symm

/-- Shifting by a lower slope gives a balance of nonnegative integrals, even at infinity. -/
theorem energyPositive_shift_balance {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    energyPositive (fun c ↦ E c - e * c) reference μ + energyNegative E reference μ +
        ENNReal.ofReal (max e 0) *
          (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) =
      energyPositive E reference μ + ENNReal.ofReal (max (-e) 0) *
        (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) := by
  have hm := energyDensity_measurable hE μ reference
  have hd := measureDensity_measurable μ reference
  have hg : Measurable (fun x ↦ ENNReal.ofReal
      (E (measureDensity μ reference x) - e * measureDensity μ reference x)) :=
    (hm.sub (measurable_const.mul hd)).ennreal_ofReal
  have hn : Measurable (fun x ↦ ENNReal.ofReal (-E (measureDensity μ reference x))) :=
    hm.neg.ennreal_ofReal
  have hgn : Measurable (fun x ↦
      ENNReal.ofReal (E (measureDensity μ reference x) - e * measureDensity μ reference x) +
        ENNReal.ofReal (-E (measureDensity μ reference x))) := hg.add hn
  have hp := hm.ennreal_ofReal
  unfold energyPositive energyNegative
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hg, ← lintegral_add_left hgn, ← lintegral_add_left hp]
  apply lintegral_congr
  intro x
  have hr := measureDensity_nonneg μ reference x
  have hlow := Sec2.mul_le_of_le_slopeZero hE.map_zero he hr
  rw [← ENNReal.ofReal_mul (le_max_right e 0),
    ← ENNReal.ofReal_mul (le_max_right (-e) 0)]
  have hmax (y : ℝ) : ENNReal.ofReal (max y 0) = ENNReal.ofReal y := by
    simp [ENNReal.ofReal_max]
  rw [← hmax (-E (measureDensity μ reference x)), ← hmax (E (measureDensity μ reference x))]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlow) (le_max_right _ _),
    ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hlow) (le_max_right _ _))
      (mul_nonneg (le_max_right _ _) hr),
    ← ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg (le_max_right _ _) hr)]
  congr 1
  simp only [max_def]
  split_ifs <;> nlinarith

/-- Finite negative and linear terms can be cancelled without finiteness of either positive term. -/
theorem ereal_sub_eq_of_shift_balance {p n g d : ℝ≥0∞} {e : ℝ} (hn : n ≠ ⊤)
    (hd : d ≠ ⊤)
    (hbalance : g + n + ENNReal.ofReal (max e 0) * d =
      p + ENNReal.ofReal (max (-e) 0) * d) :
    (p : EReal) - (n : EReal) = (g : EReal) + ((e * d.toReal : ℝ) : EReal) := by
  have hpos : (ENNReal.ofReal (max e 0) : EReal) = ((max e 0 : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_max_right _ _)]
  have hneg : (ENNReal.ofReal (max (-e) 0) : EReal) = ((max (-e) 0 : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (le_max_right _ _)]
  have hb := congrArg (fun a : ℝ≥0∞ ↦ (a : EReal)) hbalance
  simp only [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, hpos, hneg,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_ennreal_toReal hd, ← EReal.coe_mul] at hb
  rw [add_assoc, ← EReal.coe_add] at hb
  have hs : max e 0 - max (-e) 0 = e := by
    rcases le_total 0 e with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have hp : (p : EReal) = (g : EReal) + ((n.toReal + e * d.toReal : ℝ) : EReal) := by
    calc
      (p : EReal) = (p : EReal) + (max (-e) 0 * d.toReal : ℝ) -
          (max (-e) 0 * d.toReal : ℝ) := EReal.add_sub_cancel_right.symm
      _ = (g : EReal) + (n.toReal + max e 0 * d.toReal : ℝ) -
          (max (-e) 0 * d.toReal : ℝ) := by rw [← hb]
      _ = (g : EReal) + ((n.toReal + max e 0 * d.toReal -
          max (-e) 0 * d.toReal : ℝ) : EReal) := by rw [add_sub_assoc, ← EReal.coe_sub]
      _ = _ := by
        congr 2
        calc
          n.toReal + max e 0 * d.toReal - max (-e) 0 * d.toReal =
              n.toReal + (max e 0 - max (-e) 0) * d.toReal := by ring
          _ = _ := by rw [hs]
  rw [hp, ← EReal.coe_ennreal_toReal hn, add_sub_assoc, ← EReal.coe_sub]
  congr 2
  ring

/-- The signed density energy is a nonnegative shifted integral plus a finite mass term. -/
theorem energyDensity_shift {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    (energyPositive E reference μ : EReal) - (energyNegative E reference μ : EReal) =
      (energyPositive (fun c ↦ E c - e * c) reference μ : EReal) +
        ((e * (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference).toReal : ℝ) :
          EReal) :=
  ereal_sub_eq_of_shift_balance (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference μ he)
    (ne_top_of_le_ne_top (measure_ne_top _ _) (measureDensity_lintegral_le μ reference))
    (energyPositive_shift_balance hE reference μ he)

/-- Exact shifted energy decomposition, including infinite positive energy and recession slope. -/
theorem relaxedEnergy_shift {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    relaxedEnergy E hE reference μ hneg =
      (energyPositive (fun c ↦ E c - e * c) reference μ : EReal) +
        (Sec2.slopeInf E - (e : EReal)) * (singularMass reference μ : EReal) +
        ((e * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) := by
  have hd : (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (measureDensity_lintegral_le μ reference)
  have hs := singularMass_ne_top reference μ
  have hm : ((μ.toFiniteMeasure : Measure X) univ).toReal =
      (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference).toReal +
        (singularMass reference μ).toReal := by
    rw [← measureDensity_mass_decomposition μ reference, ENNReal.toReal_add hd hs]
  rw [relaxedEnergy, energyDensity_shift hE reference μ he, hm,
    ← EReal.coe_ennreal_toReal hs]
  rw [EReal.sub_mul_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _), ← EReal.coe_mul]
  let g : EReal := energyPositive (fun c ↦ E c - e * c) reference μ
  let d : ℝ := (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference).toReal
  let s : ℝ := (singularMass reference μ).toReal
  change g + (e * d : ℝ) + Sec2.slopeInf E * (s : EReal) =
    g + (Sec2.slopeInf E * (s : EReal) - (e * s : ℝ)) + (e * (d + s) : ℝ)
  calc
    _ = g + (Sec2.slopeInf E * (s : EReal) + (e * d : ℝ)) := by ac_rfl
    _ = g + ((Sec2.slopeInf E * (s : EReal) - (e * s : ℝ)) + (e * (d + s) : ℝ)) := by
      congr 1
      rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
      congr 2
      ring
    _ = _ := (add_assoc _ _ _).symm

/-- Any real lower bound on the zero slope gives the corresponding total-energy mass bound. -/
theorem relaxedEnergy_mass_lower {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    ((e * ((μ.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE reference μ hneg := by
  rw [relaxedEnergy_shift hE reference μ hneg he]
  have hl : 0 ≤ Sec2.slopeInf E - (e : EReal) :=
    (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top e)) (Or.inr (EReal.coe_ne_bot e))).mpr
      (he.trans (Sec2.slopeZero_le_slopeInf E))
  have hs : 0 ≤ (Sec2.slopeInf E - (e : EReal)) * (singularMass reference μ : EReal) := by
    positivity
  exact le_add_of_nonneg_left (add_nonneg (EReal.coe_ennreal_nonneg _) hs)

/-- Subtracting a finite lower slope preserves whether the positive energy is infinite. -/
theorem energyPositive_shift_eq_top_iff {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {e : ℝ}
    (he : (e : EReal) ≤ Sec2.slopeZero E) :
    energyPositive (fun c ↦ E c - e * c) reference μ = ⊤ ↔
      energyPositive E reference μ = ⊤ := by
  have hd : (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (measureDensity_lintegral_le μ reference)
  have hp := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := max e 0)) hd
  have hn := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := max (-e) 0)) hd
  have hneg := energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference μ he
  have h := energyPositive_shift_balance hE reference μ he
  have ht : (energyPositive (fun c ↦ E c - e * c) reference μ + energyNegative E reference μ +
      ENNReal.ofReal (max e 0) *
        (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) = ⊤) ↔
      (energyPositive E reference μ + ENNReal.ofReal (max (-e) 0) *
        (∫⁻ x, ENNReal.ofReal (measureDensity μ reference x) ∂reference) = ⊤) := by rw [h]
  simpa only [ENNReal.add_eq_top, hneg, hp, hn, or_false] using ht

end EVIPaper
