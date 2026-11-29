module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CellPartition
public import EVIPaper.Found.R.DensityBandVariation
public import EVIPaper.Found.R.EnergyUpper

/-! Author: codex. Jensen's inequality for finite cell averages of the relaxed internal energy. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m]
variable {E : ℝ → ℝ}

/-- The ac part obeys Jensen on a cell. The mass missing from its integral can be
spread on the same cell at a cost bounded by the recession slope. -/
private theorem cell_energy_le (hE : Sec2.IsEnergyDensity E) (μ : HKMeasure X)
    (hi : Integrable (fun x ↦ E (measureDensity μ m x)) m) (L : ℝ)
    (hL : μ.toFiniteMeasure.toMeasure ≪ m ∨ Sec2.slopeInf E ≤ (L : EReal))
    {s : Set X} (hs : 0 < m s) :
    m.real s * E (μ.toFiniteMeasure.toMeasure.real s / m.real s) ≤
      L * μ.toFiniteMeasure.toMeasure.real s -
        ∫ x in s, L * measureDensity μ m x - E (measureDensity μ m x) ∂m := by
  let a := m.real s
  let u := ∫ x in s, measureDensity μ m x ∂m
  let v := μ.toFiniteMeasure.toMeasure.real s
  let w := ∫ x in s, E (measureDensity μ m x) ∂m
  have ha : 0 < a := ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)
  have hu : 0 ≤ u := integral_nonneg (measureDensity_nonneg μ m)
  have huv : u ≤ v := Measure.setIntegral_toReal_rnDeriv_le (measure_ne_top _ _)
  have hd : Integrable (measureDensity μ m) m := Measure.integrable_toReal_rnDeriv
  have hj : a * E (u / a) ≤ w := by
    have h := hE.convexOn.map_set_average_le
      (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero) isClosed_Ici hs.ne'
      (measure_ne_top _ _) (ae_of_all _ (measureDensity_nonneg μ m)) hd.integrableOn hi.integrableOn
    simp only [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at h
    simpa only [mul_comm] using (le_div_iff₀ ha).mp h
  have hcell : a * E (v / a) ≤ w + L * (v - u) := by
    rcases hL with hac | hrec
    · have hv : u = v := Measure.setIntegral_toReal_rnDeriv hac s
      simpa only [← hv, sub_self, mul_zero, add_zero] using hj
    · have h := Sec3.increment_le_slopeInf hE hrec (div_nonneg hu ha.le)
          (div_nonneg (sub_nonneg.mpr huv) ha.le)
      have heq : u / a + (v - u) / a = v / a := by ring
      rw [heq] at h
      have hh := mul_le_mul_of_nonneg_left h ha.le
      have halg : a * (L * ((v - u) / a)) = L * (v - u) := by field_simp
      rw [mul_sub, halg] at hh
      linarith
  rw [integral_sub (hd.const_mul L).integrableOn hi.integrableOn, integral_const_mul]
  change a * E (v / a) ≤ L * v - (L * u - w)
  linarith

private theorem sum_cell_energy_le (hE : Sec2.IsEnergyDensity E) (p : PositiveCellPartition m)
    (μ : HKMeasure X) (hi : Integrable (fun x ↦ E (measureDensity μ m x)) m) (L : ℝ)
    (hL : μ.toFiniteMeasure.toMeasure ≪ m ∨ Sec2.slopeInf E ≤ (L : EReal)) :
    ∑ i, m.real (p.cell i) * E (p.weight μ.toFiniteMeasure.toMeasure i).toReal ≤
      L * μ.toFiniteMeasure.toMeasure.real univ -
        ∫ x, L * measureDensity μ m x - E (measureDensity μ m x) ∂m := by
  have hd : Integrable (measureDensity μ m) m := Measure.integrable_toReal_rnDeriv
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
    cell_energy_le hE μ hi L hL (p.positive i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← measureReal_iUnion_fintype p.disjoint p.measurable,
    ← integral_iUnion_fintype (f := fun x ↦ L * measureDensity μ m x - E (measureDensity μ m x))
      p.measurable p.disjoint
      (fun _ ↦ ((hd.const_mul L).sub hi).integrableOn),
    p.cover, setIntegral_univ] at hsum
  simpa only [PositiveCellPartition.weight, ENNReal.toReal_div, measureReal_def] using hsum

/-- Energy on a finite partition for an ac measure of constant density on each cell. -/
theorem relaxedEnergy_of_cell_densities (hE : Sec2.IsEnergyDensity E) (p : PositiveCellPartition m)
    (ν : HKMeasure X) (w : Fin p.size → ℝ) (hac : ν.toFiniteMeasure.toMeasure ≪ m)
    (hcell : ∀ i, ∀ᵐ x ∂m.restrict (p.cell i), measureDensity ν m x = w i) :
    relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) =
      ((∑ i, m.real (p.cell i) * E (w i) : ℝ) : EReal) := by
  have hv (i) : (fun x ↦ E (measureDensity ν m x)) =ᵐ[m.restrict (p.cell i)] fun _ ↦ E (w i) :=
    (hcell i).mono fun _ hx ↦ congrArg E hx
  have hi (i) : IntegrableOn (fun x ↦ E (measureDensity ν m x)) (p.cell i) m :=
    (integrable_const _).congr (hv i).symm
  have hfull := integrableOn_finite_iUnion.mpr hi
  rw [p.cover, integrableOn_univ] at hfull
  rw [relaxedEnergy_ac_eq_integral hE m ν hac hfull]
  congr 1
  calc
    _ = ∑ i, ∫ x in p.cell i, E (measureDensity ν m x) ∂m := by
      rw [← integral_iUnion_fintype p.measurable p.disjoint hi, p.cover, setIntegral_univ]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [integral_congr_ae (hv i)]; simp

/-- The sum of convex energies of the cell averages bounds the relaxed energy from below.
The finite recession case allows a singular input. At infinite recession each finite-energy
input is absolutely continuous. -/
theorem cellAverage_sum_le_relaxedEnergy (hE : Sec2.IsEnergyDensity E) (p : PositiveCellPartition m)
    (μ : HKMeasure X) :
    ((∑ i, m.real (p.cell i) * E (p.weight μ.toFiniteMeasure.toMeasure i).toReal : ℝ) : EReal) ≤
      relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) := by
  have hn := energyNegative_ne_top_of_finite_reference hE m μ
  by_cases ht : relaxedEnergy E hE m μ hn = ⊤
  · rw [ht]; exact le_top
  by_cases hr : Sec2.slopeInf E = ⊤
  · have hac : μ.toFiniteMeasure.toMeasure ≪ m := by
      by_contra hbad
      have hs : singularMass m μ ≠ 0 := fun hz ↦ hbad ((Measure.singularPart_eq_zero _ _).mp
        (Measure.measure_univ_eq_zero.mp hz))
      have hk : (energyPositive E m μ : EReal) - (energyNegative E m μ : EReal) ≠ ⊥ := by
        simp [sub_eq_add_neg, hn]
      apply ht
      rw [relaxedEnergy, hr, EReal.top_mul_coe_ennreal hs, EReal.add_top_of_ne_bot hk]
    have hs : singularMass m μ = 0 := by
      simp [singularMass, Measure.singularPart_eq_zero_of_ac hac]
    have hp : energyPositive E m μ ≠ ⊤ := by
      intro htop
      apply ht
      rw [relaxedEnergy_of_singularMass_zero _ _ _ _ hn hs, htop, EReal.coe_ennreal_top,
        ← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe]
    have hm := energyDensity_measurable hE μ m
    have hi : Integrable (fun x ↦ E (measureDensity μ m x)) m := by
      have hpos := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hp
      have hneg := integrable_toReal_of_lintegral_ne_top hm.neg.ennreal_ofReal.aemeasurable hn
      apply (hpos.sub hneg).congr
      exact ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]
    rw [relaxedEnergy_ac_eq_integral hE m μ hac hi, EReal.coe_le_coe_iff]
    simpa [integral_neg] using sum_cell_energy_le hE p μ hi 0 (Or.inl hac)
  · let L := (Sec2.slopeInf E).toReal
    have hrec : Sec2.slopeInf E ≤ (L : EReal) :=
      (EReal.coe_toReal hr (Sec2.bot_lt_slopeInf E).ne').ge
    have hi := energyDensity_integrable_of_slopeInf_le hE m μ hrec hn
    rw [relaxedEnergy_upper_shift hE m μ hrec hn, EReal.coe_le_coe_iff]
    simpa [L, measureReal_def] using sum_cell_energy_le hE p μ hi L (Or.inr hrec)

/-- Spreading each cell's mass uniformly gives the finite weighted sum of the cell energies. -/
theorem relaxedEnergy_cellAverage_eq (hE : Sec2.IsEnergyDensity E) (p : PositiveCellPartition m)
    (μ ν : HKMeasure X) (hν : ν.toFiniteMeasure.toMeasure = p.average μ.toFiniteMeasure.toMeasure) :
    relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) =
      ((∑ i, m.real (p.cell i) * E (p.weight μ.toFiniteMeasure.toMeasure i).toReal : ℝ) : EReal) := by
  apply relaxedEnergy_of_cell_densities hE p ν _ (hν ▸ p.average_ac _)
  intro i
  simpa only [measureDensity, hν] using
    (p.average_rnDeriv_on_cell μ.toFiniteMeasure.toMeasure i).mono
      (fun _ hx ↦ congrArg ENNReal.toReal hx)

/-- Averaging a finite measure over a positive measurable partition can only decrease
its relaxed internal energy, for every recession slope and every singular part. -/
theorem relaxedEnergy_cellAverage_le (hE : Sec2.IsEnergyDensity E) (p : PositiveCellPartition m)
    (μ ν : HKMeasure X) (hν : ν.toFiniteMeasure.toMeasure = p.average μ.toFiniteMeasure.toMeasure) :
    relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) ≤
      relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) := by
  rw [relaxedEnergy_cellAverage_eq hE p μ ν hν]
  exact cellAverage_sum_le_relaxedEnergy hE p μ

end EVIPaper
