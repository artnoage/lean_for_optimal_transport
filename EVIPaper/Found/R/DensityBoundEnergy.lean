module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.DensityBandVariation

/-! codex. One-sided energy changes in the HK density bounds of Proposition 5.5. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A supporting slope at a density, on the nonnegative domain of the energy. -/
def Sec2.IsEnergySubgradient (E : ℝ → ℝ) (c e : ℝ) : Prop :=
  ∀ r ≥ 0, E c + e * (r - c) ≤ E r

/-- Moving a density towards the contact point decreases the energy after subtracting the
supporting linear term. This is the pair of secant bounds in (5.2). -/
theorem Sec2.IsEnergySubgradient.sub_linear_le_of_between {E : ℝ → ℝ} {c e r y : ℝ}
    (he : Sec2.IsEnergySubgradient E c e) (hE : Sec2.IsEnergyDensity E)
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hy : y ∈ uIcc r c) : E y - e * y ≤ E r - e * r := by
  let G := fun z ↦ E z - e * z
  have hG : ConvexOn ℝ (Ici 0) G := by
    refine ⟨convex_Ici _, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have h := hE.convexOn.2 hx hz ha hb hab
    simp only [G, smul_eq_mul] at *
    linarith
  have hmin : G c ≤ G r := by dsimp [G]; linarith only [he r hr]
  exact ((hG.quasiconvexOn (G r)).ordConnected.uIcc_subset ⟨hr, le_rfl⟩ ⟨hc, hmin⟩ hy).2

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

private theorem energyDensity_integrable_of_finite_ac (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν : HKMeasure X} (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤) :
    Integrable (fun x ↦ E (measureDensity ν m x)) m := by
  have hn := energyNegative_ne_top_of_finite_reference hE m ν
  have hp : energyPositive E m ν ≠ ⊤ := by
    intro htop
    have hs : singularMass m ν = 0 := by simp [singularMass, Measure.singularPart_eq_zero_of_ac hν]
    rw [relaxedEnergy_of_singularMass_zero _ _ _ _ hn hs, htop, EReal.coe_ennreal_top,
      ← EReal.coe_ennreal_toReal hn, EReal.top_sub_coe] at hfinite
    exact hfinite.false
  have hm := energyDensity_measurable hE ν m
  have hpos := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable hp
  have hneg := integrable_toReal_of_lintegral_ne_top hm.neg.ennreal_ofReal.aemeasurable hn
  apply (hpos.sub hneg).congr
  exact ae_of_all _ fun x ↦ by simp [ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-- With a specified subgradient, moving each density towards the contact level costs at most
the subgradient times the signed change of total mass. The perturbed energy is finite. -/
theorem relaxedEnergy_toReal_sub_le_of_density_between (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν η : HKMeasure X}
    (hν : ν.toFiniteMeasure.toMeasure ≪ m) (hη : η.toFiniteMeasure.toMeasure ≪ m)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    {c e : ℝ} (he : Sec2.IsEnergySubgradient E c e) (hc : 0 ≤ c)
    (hband : ∀ᵐ x ∂m, measureDensity η m x ∈ uIcc (measureDensity ν m x) c) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    φ η < ⊤ ∧ (φ η).toReal - (φ ν).toReal ≤
      e * ((η.toFiniteMeasure.mass : ℝ) - ν.toFiniteMeasure.mass) := by
  dsimp only
  have hiν := energyDensity_integrable_of_finite_ac hE m hν hfinite
  have hlin (z : HKMeasure X) : Integrable (fun x ↦ e * measureDensity z m x) m :=
    (Measure.integrable_toReal_rnDeriv (μ := z.toFiniteMeasure.toMeasure) (ν := m)).const_mul e
  have hpoint := hband.mono fun x hx ↦
    he.sub_linear_le_of_between hE hc (measureDensity_nonneg ν m x) hx
  have hlo : ∀ᵐ x ∂m, (E c - e * c) + e * measureDensity η m x ≤ E (measureDensity η m x) :=
    ae_of_all _ fun x ↦ by linarith only [he _ (measureDensity_nonneg η m x)]
  have hup : ∀ᵐ x ∂m, E (measureDensity η m x) ≤
      E (measureDensity ν m x) - e * measureDensity ν m x + e * measureDensity η m x :=
    hpoint.mono fun _ hx ↦ by linarith only [hx]
  have hiη := integrable_of_le_of_le (energyDensity_measurable hE η m).aestronglyMeasurable hlo hup
    ((integrable_const _).add (hlin η)) ((hiν.sub (hlin ν)).add (hlin η))
  have h := integral_mono_ae (hiη.sub (hlin η)) (hiν.sub (hlin ν)) hpoint
  change (∫ x, E (measureDensity η m x) - e * measureDensity η m x ∂m) ≤
    ∫ x, E (measureDensity ν m x) - e * measureDensity ν m x ∂m at h
  have hmass (z : HKMeasure X) (hz : z.toFiniteMeasure.toMeasure ≪ m) :
      (∫ x, measureDensity z m x ∂m) = (z.toFiniteMeasure.mass : ℝ) := by
    simp only [measureDensity, Measure.integral_toReal_rnDeriv hz, measureReal_def,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [integral_sub hiη (hlin η), integral_sub hiν (hlin ν), integral_const_mul, integral_const_mul,
    hmass η hη, hmass ν hν] at h
  rw [relaxedEnergy_ac_eq_integral hE m η hη hiη, relaxedEnergy_ac_eq_integral hE m ν hν hiν,
    EReal.toReal_coe, EReal.toReal_coe]
  exact ⟨EReal.coe_lt_top _, by linarith only [h]⟩

private theorem real_mass_add_smul (ν α : FiniteMeasure X) (s : ℝ≥0) :
    ((ν + s • α).mass : ℝ) = (ν.mass : ℝ) + s * α.mass := by
  simp [FiniteMeasure.mass, FiniteMeasure.coeFn_add, smul_eq_mul]

/-- On a low-density band, the signed cost of adding a bounded density is at most the
supporting slope times the mass added, as long as the new density stays below the contact level. -/
theorem relaxedEnergy_add_low_density_le (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν η : HKMeasure X} (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    (α : FiniteMeasure X) (K s : ℝ≥0) {ξ b e : ℝ} (he : Sec2.IsEnergySubgradient E b e)
    (hb : 0 ≤ b) (hα : α.toMeasure ≤ K • m.restrict {x | measureDensity ν m x ≤ ξ})
    (hsmall : ξ + (s : ℝ) * K ≤ b) (hη : η.toFiniteMeasure = ν.toFiniteMeasure + s • α) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    φ η < ⊤ ∧ (φ η).toReal - (φ ν).toReal ≤ e * s * α.mass := by
  have hadd : η.toFiniteMeasure.toMeasure = ν.toFiniteMeasure.toMeasure + s • α.toMeasure :=
    congrArg FiniteMeasure.toMeasure hη
  have hαac : α.toMeasure ≪ m :=
    hα.absolutelyContinuous.trans (Measure.restrict_le_self.absolutelyContinuous.smul_left K)
  have hac : η.toFiniteMeasure.toMeasure ≪ m := hadd ▸ hν.add_left (hαac.smul_left s)
  let A := {x | measureDensity ν m x ≤ ξ}
  have hA : MeasurableSet A := measurableSet_le (measureDensity_measurable ν m) measurable_const
  have hbound := toReal_rnDeriv_le_smul_restrict m α.toMeasure m K hA hα
  have hsum := toReal_rnDeriv_add_smul m ν.toFiniteMeasure.toMeasure α.toMeasure s
  rw [← hadd] at hsum
  have hband : ∀ᵐ x ∂m, measureDensity η m x ∈ uIcc (measureDensity ν m x) b := by
    filter_upwards [hbound, hsum, Measure.rnDeriv_self m] with x hdx hsumx hself
    change measureDensity η m x = measureDensity ν m x + (s : ℝ) * _ at hsumx
    by_cases hx : x ∈ A
    · have hd : (α.toMeasure.rnDeriv m x).toReal ≤ K := by simpa [hx, hself] using hdx
      have hξ : measureDensity ν m x ≤ ξ := hx
      have hξb : ξ ≤ b := (le_add_of_nonneg_right (mul_nonneg s.coe_nonneg K.coe_nonneg)).trans hsmall
      rw [uIcc_of_le (hξ.trans hξb), mem_Icc, hsumx]
      exact ⟨le_add_of_nonneg_right (mul_nonneg s.coe_nonneg ENNReal.toReal_nonneg),
        (add_le_add hξ (mul_le_mul_of_nonneg_left hd s.coe_nonneg)).trans hsmall⟩
    · have hz : (α.toMeasure.rnDeriv m x).toReal = 0 :=
        le_antisymm (by simpa [hx] using hdx) ENNReal.toReal_nonneg
      rw [hsumx, hz, mul_zero, add_zero]
      exact left_mem_uIcc
  obtain ⟨hfin, h⟩ := relaxedEnergy_toReal_sub_le_of_density_between hE m hν hac hfinite he hb hband
  refine ⟨hfin, h.trans_eq ?_⟩
  rw [hη, real_mass_add_smul]
  ring

/-- On a high-density band, reducing a submeasure saves at least the supporting slope times
the removed mass, as long as the remaining density stays above the contact level. -/
theorem relaxedEnergy_remove_high_density_le (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {ν η : HKMeasure X} (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    (β : FiniteMeasure X) (s : ℝ≥0) {ξ a e : ℝ} (he : Sec2.IsEnergySubgradient E a e)
    (ha : 0 ≤ a) (hβ : β.toMeasure ≤ ν.toFiniteMeasure.toMeasure.restrict {x | ξ ≤ measureDensity ν m x})
    (hs : s ≤ 1) (hsmall : a ≤ (1 - (s : ℝ)) * ξ)
    (hη : η.toFiniteMeasure + s • β = ν.toFiniteMeasure) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    φ η < ⊤ ∧ e * s * β.mass ≤ (φ ν).toReal - (φ η).toReal := by
  have hadd : η.toFiniteMeasure.toMeasure + s • β.toMeasure = ν.toFiniteMeasure.toMeasure :=
    congrArg FiniteMeasure.toMeasure hη
  have hac : η.toFiniteMeasure.toMeasure ≪ m :=
    (Measure.AbsolutelyContinuous.add_left_iff.mp (hadd.symm ▸ hν)).1
  let B := {x | ξ ≤ measureDensity ν m x}
  have hB : MeasurableSet B := measurableSet_le measurable_const (measureDensity_measurable ν m)
  have hbound := toReal_rnDeriv_le_smul_restrict m β.toMeasure ν.toFiniteMeasure.toMeasure 1 hB
    (by simpa using hβ)
  have hsum := toReal_rnDeriv_add_smul m η.toFiniteMeasure.toMeasure β.toMeasure s
  rw [hadd] at hsum
  have hband : ∀ᵐ x ∂m, measureDensity η m x ∈ uIcc (measureDensity ν m x) a := by
    filter_upwards [hbound, hsum] with x hdx hsumx
    change measureDensity ν m x = measureDensity η m x + (s : ℝ) * _ at hsumx
    have hle : measureDensity η m x ≤ measureDensity ν m x :=
      hsumx ▸ le_add_of_nonneg_right (mul_nonneg s.coe_nonneg ENNReal.toReal_nonneg)
    by_cases hx : x ∈ B
    · have hd : (β.toMeasure.rnDeriv m x).toReal ≤ measureDensity ν m x := by
        simpa [hx, measureDensity] using hdx
      have hξ : ξ ≤ measureDensity ν m x := hx
      have hsc := mul_le_mul_of_nonneg_left hξ (sub_nonneg.mpr (show (s : ℝ) ≤ 1 from hs))
      have hdelta := mul_le_mul_of_nonneg_left hd s.coe_nonneg
      have haη : a ≤ measureDensity η m x := by nlinarith only [hsmall, hsc, hdelta, hsumx]
      rw [uIcc_of_ge (haη.trans hle)]
      exact ⟨haη, hle⟩
    · have hz : (β.toMeasure.rnDeriv m x).toReal = 0 :=
        le_antisymm (by simpa [hx] using hdx) ENNReal.toReal_nonneg
      rw [hz, mul_zero, add_zero] at hsumx
      rw [hsumx]
      exact left_mem_uIcc
  obtain ⟨hfin, h⟩ := relaxedEnergy_toReal_sub_le_of_density_between hE m hν hac hfinite he ha hband
  refine ⟨hfin, ?_⟩
  have hmass := congrArg (fun z : FiniteMeasure X ↦ (z.mass : ℝ)) hη
  change ((η.toFiniteMeasure + s • β).mass : ℝ) = (ν.toFiniteMeasure.mass : ℝ) at hmass
  rw [real_mass_add_smul] at hmass
  rw [← hmass] at h
  linarith only [h]

end EVIPaper
