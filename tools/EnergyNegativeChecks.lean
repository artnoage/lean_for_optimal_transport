/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Hypothesis and boundary checks for the actual negative-energy guards. -/

open EVIPaper MeasureTheory Set
open scoped ENNReal

-- Finite reference: the energy is defined and not minus infinity without a zero-slope bound.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [IsFiniteMeasure reference] (μ : HKMeasure X) :
    relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ) ≠ ⊥ :=
  relaxedEnergy_ne_bot E hE reference μ _

-- Finite zero slope: the reference is only sigma-finite, with no finite-volume assumption.
example {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hzero : Sec2.slopeZero E ≠ ⊥) :
    relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference μ hzero) ≠ ⊥ :=
  relaxedEnergy_ne_bot E hE reference μ _

-- A concrete infinite reference and negative density; no finite-reference instance can apply.
example (μ : HKMeasure ℕ) :
    (Measure.count : Measure ℕ) univ = ⊤ ∧
      energyNegative (fun c ↦ -c) Measure.count μ ≠ ⊤ := by
  refine ⟨Measure.count_apply_infinite Set.infinite_univ, ?_⟩
  apply energyNegative_ne_top_of_le_slopeZero _ (by simp) _ _ (e := -1)
  apply Sec2.coe_le_slopeZero_iff.mpr
  intro c _
  simp

-- Positive zero slope must yield a zero negative integral, rather than a signed negative bound.
example {X : Type*} [MeasurableSpace X] (reference : Measure X)
    [SigmaFinite reference] (μ : HKMeasure X) :
    energyNegative (fun c ↦ 2 * c) reference μ = 0 := by
  have he : (2 : EReal) ≤ Sec2.slopeZero (fun c ↦ 2 * c) :=
    Sec2.coe_le_slopeZero_iff.mpr (fun _ _ ↦ le_rfl)
  have h := energyNegative_le_of_le_slopeZero (fun c ↦ 2 * c) (by simp) reference μ he
  norm_num at h
  exact h

-- Zero reference covers purely singular measures, without any hypothesis on the density E.
example {X : Type*} [MeasurableSpace X] (E : ℝ → ℝ) (μ : HKMeasure X) :
    energyNegative E (0 : Measure X) μ = 0 := by
  simp [energyNegative]

-- The empty base needs neither a base point nor a probability measure.
example (E : ℝ → ℝ) : energyNegative E (0 : Measure Empty) (⟨0⟩ : HKMeasure Empty) = 0 := by
  simp [energyNegative]
