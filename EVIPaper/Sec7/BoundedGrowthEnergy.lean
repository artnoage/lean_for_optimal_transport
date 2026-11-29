module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Sec7.Growth

/-! codex. Two finite endpoint slope bounds give (G1) and (G2) for actual
probabilities, including singular measures on a sigma-finite reference space. -/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

/-- The spherical relaxed energy with its negative-part guard supplied by a real
lower bound on the initial slope. -/
noncomputable abbrev boundedSlopeSHKEnergy (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [SigmaFinite m] {e₀ : ℝ} (he : (e₀ : EReal) ≤ Sec2.slopeZero E)
    (ν : SHKMeasure X) : EReal :=
  relaxedEnergy E hE m ν.toHKMeasure
    (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν.toHKMeasure he)

variable (hE : Sec2.IsEnergyDensity E) (m : Measure X) [SigmaFinite m] {e₀ L : ℝ}
  (he : (e₀ : EReal) ≤ Sec2.slopeZero E) (hL : Sec2.slopeInf E ≤ (L : EReal))

private theorem prob_mass (ν : SHKMeasure X) : ν.toHKMeasure.toFiniteMeasure.toMeasure univ = 1 := by
  change (ν.toProbabilityMeasure : Measure X) univ = 1
  exact measure_univ

include hL

/-- The two slope bounds enclose the complete relaxed energy of every probability,
including its singular part. -/
theorem shk_energy_bounds_of_bounded_slopes (ν : SHKMeasure X) :
    (e₀ : EReal) ≤ boundedSlopeSHKEnergy hE m he ν ∧
      boundedSlopeSHKEnergy hE m he ν ≤ (L : EReal) := by
  have hn := energyNegative_ne_top_of_le_slopeZero E hE.map_zero m ν.toHKMeasure he
  constructor
  · simpa only [prob_mass, ENNReal.toReal_one, mul_one] using
      relaxedEnergy_mass_lower hE m ν.toHKMeasure hn he
  · simpa only [prob_mass, ENNReal.toReal_one, mul_one] using
      relaxedEnergy_mass_upper hE m ν.toHKMeasure hL hn

private theorem energy_coe_toReal (ν : SHKMeasure X) :
    ((boundedSlopeSHKEnergy hE m he ν).toReal : EReal) = boundedSlopeSHKEnergy hE m he ν := by
  have hb := shk_energy_bounds_of_bounded_slopes hE m he hL ν
  exact EReal.coe_toReal (hb.2.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hb.1).ne'

/-- Any two probabilities satisfy the full-domain and energy gap assertions in (G1). -/
theorem shk_G1_of_bounded_slopes (μ ν : SHKMeasure X) :
    let Φ := boundedSlopeSHKEnergy hE m he
    μ ∈ Sec2.dom Φ ∧ ν ∈ Sec2.dom Φ ∧ (Φ μ).toReal - (Φ ν).toReal ≤ L - e₀ := by
  intro Φ
  have hμ := shk_energy_bounds_of_bounded_slopes hE m he hL μ
  have hν := shk_energy_bounds_of_bounded_slopes hE m he hL ν
  refine ⟨hμ.2.trans_lt (EReal.coe_lt_top _), hν.2.trans_lt (EReal.coe_lt_top _), ?_⟩
  have hu := hμ.2
  have hv := hν.1
  rw [← energy_coe_toReal hE m he hL μ, EReal.coe_le_coe_iff] at hu
  rw [← energy_coe_toReal hE m he hL ν, EReal.coe_le_coe_iff] at hv
  exact sub_le_sub hu hv

/-- If one probability is dominated by K times another, their common upper measure
has excess mass K−1 over each. The costs of adding and removing that mass differ
by at most the spread of the two endpoint slopes. -/
theorem shk_energy_sub_le_of_probability_domination (ν w : SHKMeasure X) {K : ℝ}
    (hK : 1 ≤ K)
    (hdom : w.toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal K • ν.toHKMeasure.toFiniteMeasure.toMeasure) :
    (boundedSlopeSHKEnergy hE m he w).toReal - (boundedSlopeSHKEnergy hE m he ν).toReal ≤
      (L - e₀) * (K - 1) := by
  let upper := ENNReal.ofReal K • ν.toHKMeasure.toFiniteMeasure.toMeasure
  have hmass : upper univ = ENNReal.ofReal K := by
    simp only [upper, Measure.smul_apply, smul_eq_mul, prob_mass, mul_one]
  let σ : HKMeasure X := ⟨⟨upper, ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩⟩⟩
  have hν : ν.toHKMeasure.toFiniteMeasure.toMeasure ≤ upper := by
    intro A
    change ν.toHKMeasure.toFiniteMeasure.toMeasure A ≤
      ENNReal.ofReal K * ν.toHKMeasure.toFiniteMeasure.toMeasure A
    calc
      _ = 1 * ν.toHKMeasure.toFiniteMeasure.toMeasure A := (one_mul _).symm
      _ ≤ _ := by
        gcongr
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK
  have excess (θ : SHKMeasure X) (hθ : θ.toHKMeasure.toFiniteMeasure.toMeasure ≤ upper) :
      ((upper - θ.toHKMeasure.toFiniteMeasure.toMeasure) univ).toReal = K - 1 := by
    rw [Measure.sub_apply MeasurableSet.univ hθ,
      ENNReal.toReal_sub_of_le (hθ _) (hmass.trans_ne ENNReal.ofReal_ne_top),
      hmass, prob_mass, ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans hK)]
  have hguard (θ : HKMeasure X) := energyNegative_ne_top_of_le_slopeZero E hE.map_zero m θ he
  have hremove := relaxedEnergy_dominated hE m (ν := w.toHKMeasure) (μ := σ) hdom he
  have hadd := relaxedEnergy_le_of_dominated hE m (μ := ν.toHKMeasure) (ν := σ) hν hL
    (hguard _) (hguard _)
  have h := hremove.trans hadd
  change boundedSlopeSHKEnergy hE m he w + ((e₀ * ((upper -
    w.toHKMeasure.toFiniteMeasure.toMeasure) univ).toReal : ℝ) : EReal) ≤
    boundedSlopeSHKEnergy hE m he ν + ((L * ((upper -
    ν.toHKMeasure.toFiniteMeasure.toMeasure) univ).toReal : ℝ) : EReal) at h
  rw [excess w hdom, excess ν hν, ← energy_coe_toReal hE m he hL w,
    ← energy_coe_toReal hE m he hL ν, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith only [h]

/-- Under the domination satisfied by the spherical normalized competitor, the real
energy increment has the sharp one-sided coefficient (G2) on arbitrary probabilities. -/
theorem shk_G2_of_bounded_slopes (ν : SHKMeasure X) (w : ℝ → SHKMeasure X) {n : ℝ}
    (hn : 0 < n) (hn₁ : n ≤ 1)
    (hdom : ∀ᶠ t in 𝓝[<] (1 : ℝ), (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal ((1 - (1 - t ^ 2) * n)⁻¹) • ν.toHKMeasure.toFiniteMeasure.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    let Φ := boundedSlopeSHKEnergy hE m he
    ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ Sec2.dom Φ ∧
      (Φ (w t)).toReal - (Φ ν).toReal ≤ (2 * (L - e₀) * n + ε) * (1 - t) := by
  intro Φ
  have hraw : ∀ᶠ t in 𝓝[<] (1 : ℝ), (Φ (w t)).toReal - (Φ ν).toReal ≤
      (L - e₀) * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n) := by
    filter_upwards [hdom, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht hI
    have htsq : t ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hI.2.le) (add_nonneg zero_le_one hI.1.le)]
    have hprod := mul_le_of_le_one_right (sub_nonneg.mpr htsq) hn₁
    have hd : 0 < 1 - (1 - t ^ 2) * n := by linarith only [hprod, sq_pos_of_pos hI.1]
    have hd₁ : 1 - (1 - t ^ 2) * n ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr htsq) hn.le)
    have hK : 1 ≤ (1 - (1 - t ^ 2) * n)⁻¹ := (one_le_inv₀ hd).mpr hd₁
    refine (shk_energy_sub_le_of_probability_domination hE m he hL ν (w t) hK ht).trans_eq ?_
    field_simp [hd.ne']
    ring
  filter_upwards [shk_G2_scalar hraw hε] with t ht
  exact ⟨(shk_energy_bounds_of_bounded_slopes hE m he hL (w t)).2.trans_lt (EReal.coe_lt_top _), ht⟩

end EVIPaper.Sec7
