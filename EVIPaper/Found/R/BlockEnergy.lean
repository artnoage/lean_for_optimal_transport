module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyNegative

/-! Author: codex. Relaxed energy of constant densities on disjoint measurable sets. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The real energy of two disjoint constant densities. This includes zero coefficients,
signed energies and infinite recession slope. -/
theorem relaxedEnergy_of_disjoint_restrictions {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (m : Measure X) [IsFiniteMeasure m] {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) (a b : ℝ≥0∞) (μ : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) = a • m.restrict A + b • m.restrict B) :
    relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) =
      ((m.real A * E a.toReal + m.real B * E b.toReal : ℝ) : EReal) := by
  classical
  let f := A.indicator (fun _ : X ↦ a)
  let g := B.indicator (fun _ : X ↦ b)
  have hf : Measurable f := measurable_const.indicator hA
  have hg : Measurable g := measurable_const.indicator hB
  have hd : (μ.toFiniteMeasure : Measure X) = m.withDensity (f + g) := by
    rw [hμ, withDensity_add_left hf]
    simp [f, g, withDensity_indicator hA, withDensity_indicator hB, withDensity_const]
  let u := A.indicator (fun _ : X ↦ E a.toReal)
  let v := B.indicator (fun _ : X ↦ E b.toReal)
  have hu : Integrable u m := (integrable_const _).indicator hA
  have hv : Integrable v m := (integrable_const _).indicator hB
  have hval : (fun x ↦ E (measureDensity μ m x)) =ᵐ[m] u + v := by
    filter_upwards [Measure.rnDeriv_withDensity m (hf.add hg)] with x hx
    change E (((μ.toFiniteMeasure : Measure X).rnDeriv m x).toReal) = _
    rw [hd, hx]
    by_cases hxA : x ∈ A
    · have hxB := Set.disjoint_left.mp hAB hxA
      simp [f, g, u, v, hxA, hxB]
    · by_cases hxB : x ∈ B <;> simp [f, g, u, v, hxA, hxB, hE.map_zero]
  have hi : Integrable (fun x ↦ E (measureDensity μ m x)) m := (hu.add hv).congr hval.symm
  have hp : energyPositive E m μ ≠ ⊤ := by
    apply ne_top_of_le_ne_top ((hasFiniteIntegral_iff_norm _).mp hi.hasFiniteIntegral).ne
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hn := energyNegative_ne_top_of_finite_reference hE m μ
  have hs : singularMass m μ = 0 := by simp [singularMass, hd, Measure.singularPart_withDensity]
  have he : (energyPositive E m μ).toReal - (energyNegative E m μ).toReal =
      ∫ x, E (measureDensity μ m x) ∂m := (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi).symm
  rw [relaxedEnergy_of_singularMass_zero _ _ _ _ hn hs, ← EReal.coe_ennreal_toReal hp,
    ← EReal.coe_ennreal_toReal hn, ← EReal.coe_sub, he, integral_congr_ae hval]
  simp only [Pi.add_apply, integral_add hu hv, u, v, integral_indicator_const _ hA,
    integral_indicator_const _ hB, smul_eq_mul]

end EVIPaper
