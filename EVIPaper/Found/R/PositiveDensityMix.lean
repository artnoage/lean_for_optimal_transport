module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.FiniteMeasureMix
public import EVIPaper.Found.R.BoundedDensityEnergy

/-! Author: codex. Density and energy of mixing with a constant reference density. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- The constant probability density is below any upper bound on the density
of an absolutely continuous probability measure on the same reference. -/
theorem referenceProbabilityDensity_le_of_density_bound (m : Measure X) [IsFiniteMeasure m]
    (μ : SHKMeasure X) {u : ℝ} (hac : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hu : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ u) :
    (referenceProbabilityDensity m : ℝ) ≤ u := by
  have hmass : 1 ≤ u * m.real univ := calc
    1 = μ.toHKMeasure.toFiniteMeasure.toMeasure.real univ := by
      change 1 = (μ.toProbabilityMeasure : Measure X).real univ
      simp
    _ = ∫ x, measureDensity μ.toHKMeasure m x ∂m := (Measure.integral_toReal_rnDeriv hac).symm
    _ ≤ ∫ _ : X, u ∂m := integral_mono_ae Measure.integrable_toReal_rnDeriv (integrable_const _) hu
    _ = u * m.real univ := by simp [mul_comm]
  have hpos : 0 < m.real univ := (measureReal_nonneg).lt_of_ne fun hz ↦ by
    rw [← hz, mul_zero] at hmass
    norm_num at hmass
  rwa [coe_referenceProbabilityDensity, ← one_div, div_le_iff₀ hpos]

/-- A bounded density on a finite reference has integrable density energy. -/
theorem energyDensity_integrable_of_bounded_density {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] (v : HKMeasure X) {u : ℝ}
    (hu : ∀ᵐ x ∂m, measureDensity v m x ≤ u) :
    Integrable (fun x ↦ E (measureDensity v m x)) m := by
  have hc : ContinuousOn E (Icc 0 u) :=
    (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).mono fun _ hx ↦ hx.1
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  exact Integrable.of_bound (energyDensity_measurable hE v m).aestronglyMeasurable B
    (hu.mono fun x hx ↦ hB ⟨_, ⟨measureDensity_nonneg v m x, hx⟩, rfl⟩)

/-- Mixing a bounded absolutely continuous measure with the reference at density `c`
retains the larger upper bound and gives the lower bound `δ * c`. Its energy is bounded
by the same convex combination of the input energy and the constant-density energy. -/
theorem positiveDensityMix_estimates (m : Measure X) [IsFiniteMeasure m]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {v η : HKMeasure X} {δ c : ℝ≥0}
    (hδ : δ ≤ 1) {u : ℝ} (hv : v.toFiniteMeasure.toMeasure ≪ m)
    (hu : ∀ᵐ x ∂m, measureDensity v m x ≤ u)
    (hmix : η.toFiniteMeasure.toMeasure = (1 - δ) • v.toFiniteMeasure.toMeasure + (δ * c) • m) :
    η.toFiniteMeasure.toMeasure ≪ m ∧
      (∀ᵐ x ∂m, (δ : ℝ) * c ≤ measureDensity η m x ∧ measureDensity η m x ≤ max u (c : ℝ)) ∧
      relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
        (((1 - (δ : ℝ)) * (relaxedEnergy E hE m v
          (energyNegative_ne_top_of_finite_reference hE m v)).toReal +
          (δ : ℝ) * m.real univ * E c : ℝ) : EReal) := by
  have hη : η.toFiniteMeasure.toMeasure ≪ m :=
    hmix ▸ (hv.smul_left (1 - δ)).add_left (Measure.AbsolutelyContinuous.rfl.smul_left (δ * c))
  have hd : ∀ᵐ x ∂m, measureDensity η m x = (1 - (δ : ℝ)) * measureDensity v m x + δ * c := by
    filter_upwards [toReal_rnDeriv_add_smul m ((1 - δ) • v.toFiniteMeasure.toMeasure) m (δ * c),
      Measure.rnDeriv_smul_left v.toFiniteMeasure.toMeasure m (1 - δ), Measure.rnDeriv_self m]
      with x hx hs hself
    change (η.toFiniteMeasure.toMeasure.rnDeriv m x).toReal = _
    rw [hmix, hx, hs, hself, Pi.smul_apply]
    simp only [measureDensity, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_sub hδ, NNReal.coe_one, NNReal.coe_mul, ENNReal.toReal_one,
      mul_one]
  have hweight : 0 ≤ 1 - (δ : ℝ) := sub_nonneg.mpr (show (δ : ℝ) ≤ 1 from hδ)
  have hband : ∀ᵐ x ∂m, (δ : ℝ) * c ≤ measureDensity η m x ∧
      measureDensity η m x ≤ max u (c : ℝ) := by
    filter_upwards [hd, hu] with x hx hvx
    rw [hx]
    refine ⟨le_add_of_nonneg_left (mul_nonneg hweight (measureDensity_nonneg v m x)), ?_⟩
    calc
      _ ≤ (1 - (δ : ℝ)) * max u (c : ℝ) + δ * max u (c : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hvx.trans (le_max_left _ _)) hweight)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) δ.coe_nonneg)
      _ = _ := by ring
  refine ⟨hη, hband, ?_⟩
  have hiv := energyDensity_integrable_of_bounded_density hE m v hu
  have hiη := energyDensity_integrable_of_bounded_density hE m η (hband.mono fun _ hx ↦ hx.2)
  rw [relaxedEnergy_ac_eq_integral hE m η hη hiη, relaxedEnergy_ac_eq_integral hE m v hv hiv,
    EReal.toReal_coe, EReal.coe_le_coe_iff]
  calc
    _ ≤ ∫ x, (1 - (δ : ℝ)) * E (measureDensity v m x) + δ * E c ∂m := by
      refine integral_mono_ae hiη ((hiv.const_mul _).add (integrable_const _)) ?_
      filter_upwards [hd] with x hx
      rw [hx]
      exact hE.convexOn.2 (measureDensity_nonneg v m x) c.coe_nonneg hweight δ.coe_nonneg (by ring)
    _ = _ := by
      rw [integral_add (hiv.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        smul_eq_mul]
      ring

end EVIPaper
