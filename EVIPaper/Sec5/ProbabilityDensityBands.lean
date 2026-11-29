module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.HKDensityStep

/-! Author: codex. A violation of the source density interval for an equal-mass
target gives separated low and high bands with strict mass discrepancies. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]

private theorem mass_lt_of_density_gap {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure.toMeasure ≪ m) (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    {D : Set X} (hD : m D ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : ∀ᵐ x ∂m.restrict D, measureDensity μ m x ≤ a)
    (hb : ∀ᵐ x ∂m.restrict D, b ≤ measureDensity ν m x) :
    μ.toFiniteMeasure.toMeasure.real D < ν.toFiniteMeasure.toMeasure.real D := by
  calc
    _ = ∫ x in D, measureDensity μ m x ∂m := (Measure.setIntegral_toReal_rnDeriv hμ D).symm
    _ ≤ ∫ _ in D, a ∂m := integral_mono_ae Measure.integrable_toReal_rnDeriv.integrableOn
      (integrable_const _) ha
    _ = a * m.real D := by simp [mul_comm]
    _ < b * m.real D := mul_lt_mul_of_pos_right hab (ENNReal.toReal_pos hD (measure_ne_top _ _))
    _ = ∫ _ in D, b ∂m := by simp [mul_comm]
    _ ≤ ∫ x in D, measureDensity ν m x ∂m := integral_mono_ae (integrable_const _)
      Measure.integrable_toReal_rnDeriv.integrableOn hb
    _ = _ := Measure.setIntegral_toReal_rnDeriv hν D

private theorem reversed_gap_on_compl {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : μ.real univ = ν.real univ) {D : Set X} (hD : MeasurableSet D) (h : μ.real D < ν.real D) :
    ν.real Dᶜ < μ.real Dᶜ := by
  rw [measureReal_compl hD, measureReal_compl hD, hm]
  linarith

/-- For equal total masses it suffices to exclude a net deficit on one closed lower
level set together with a net excess on a separated closed upper level set. -/
theorem density_bounds_of_no_separated_gaps {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure.toMeasure ≪ m) (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hm : μ.toFiniteMeasure.toMeasure.real univ = ν.toFiniteMeasure.toMeasure.real univ)
    {ℓ u : ℝ} (hu : 0 ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ u)
    (hnogap : ∀ a b : ℝ, 0 ≤ a → a < b →
      ν.toFiniteMeasure.toMeasure.real {x | measureDensity ν m x ≤ a} <
        μ.toFiniteMeasure.toMeasure.real {x | measureDensity ν m x ≤ a} →
      μ.toFiniteMeasure.toMeasure.real {x | b ≤ measureDensity ν m x} <
        ν.toFiniteMeasure.toMeasure.real {x | b ≤ measureDensity ν m x} → False) :
    ∀ᵐ x ∂m, ℓ ≤ measureDensity ν m x ∧ measureDensity ν m x ≤ u := by
  let f := measureDensity ν m
  have hf : Measurable f := measureDensity_measurable ν m
  apply Filter.Eventually.and
  · apply ae_lower_of_level_null m (measureDensity_nonneg ν m)
    intro ξ hξ
    by_contra hpos
    obtain ⟨b, hξb, hb⟩ := exists_between hξ
    have hlow := mass_lt_of_density_gap m hν hμ hpos hξ
      ((ae_restrict_mem (measurableSet_le hf measurable_const)).mono fun _ hx ↦ hx)
      (ae_restrict_of_ae (hρ.mono fun _ hx ↦ hx.1))
    have hD : MeasurableSet {x | f x < b} := measurableSet_lt hf measurable_const
    have hposD : m {x | f x < b} ≠ 0 := fun hz ↦ hpos
      (measure_mono_null (fun _ hx ↦ (show f _ ≤ (ξ : ℝ) from hx).trans_lt hξb) hz)
    have hDgap := mass_lt_of_density_gap m hν hμ hposD hb
      ((ae_restrict_mem hD).mono fun _ hx ↦ (show f _ < b from hx).le)
      (ae_restrict_of_ae (hρ.mono fun _ hx ↦ hx.1))
    have hcomp : {x | f x < b}ᶜ = {x | b ≤ f x} := by ext; simp
    apply hnogap ξ b ξ.coe_nonneg hξb hlow
    simpa only [hcomp] using reversed_gap_on_compl hm.symm hD hDgap
  · apply ae_upper_of_level_null m hu
    intro ξ hξ
    by_contra hpos
    obtain ⟨a, ha, haξ⟩ := exists_between hξ
    have hhigh := mass_lt_of_density_gap m hμ hν hpos hξ
      (ae_restrict_of_ae (hρ.mono fun _ hx ↦ hx.2))
      ((ae_restrict_mem (measurableSet_le measurable_const hf)).mono fun _ hx ↦ hx)
    have hD : MeasurableSet {x | a < f x} := measurableSet_lt measurable_const hf
    have hposD : m {x | a < f x} ≠ 0 := fun hz ↦ hpos
      (measure_mono_null (fun _ hx ↦ haξ.trans_le (show (ξ : ℝ) ≤ f _ from hx)) hz)
    have hDgap := mass_lt_of_density_gap m hμ hν hposD ha
      (ae_restrict_of_ae (hρ.mono fun _ hx ↦ hx.2))
      ((ae_restrict_mem hD).mono fun _ hx ↦ (show a < f _ from hx).le)
    have hcomp : {x | a < f x}ᶜ = {x | f x ≤ a} := by ext; simp
    apply hnogap a ξ (hu.trans ha.le) haξ _ hhigh
    simpa only [hcomp] using reversed_gap_on_compl hm hD hDgap

end EVIPaper.Sec5
