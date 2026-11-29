/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.TransportGrowth

/-! codex. The empty split and the weights of the manuscript's signed real amplitudes. -/

open EVIPaper MeasureTheory
open scoped ENNReal NNReal

example (X : Type*) [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    hkDistance ⟨(0 : FiniteMeasure X)⟩ ⟨(0 : FiniteMeasure X)⟩ ^ 2 ≤ 0 := by
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
    hkDistance_sq_le_transportGrowth_split (X := X) (ι := Fin 0)
      Fin.elim0 Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : FiniteMeasure Y)
    (T : Y → X) (q : Y → ℝ) (hs : Integrable (fun y ↦ q y ^ 2) ν.toMeasure) :
    (transportGrowth ν T (fun y ↦ ‖q y‖₊)
      (by simpa only [coe_nnnorm, Real.norm_eq_abs, sq_abs] using hs) : Measure X) =
      (ν.toMeasure.withDensity (fun y ↦ ENNReal.ofReal (q y ^ 2))).map T := by
  have h (y : Y) : (‖q y‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (q y ^ 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2]
    simp [Real.norm_eq_abs]
  simp only [toMeasure_transportGrowth, transportGrowthMeasure, h]

/-- Zero amplitude annihilates all of a finite source, for any choice of the map. -/
example {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : FiniteMeasure Y) (T : Y → X) :
    transportGrowth ν T (fun _ ↦ 0) (by simp) = 0 := by
  apply FiniteMeasure.toMeasure_injective
  simp [transportGrowthMeasure, ← Pi.zero_def]

/-- At zero intermediate mass the second maps may be arbitrary. -/
example {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (ν : Measure X) (S : X → Z) (p : X → ℝ≥0) :
    transportGrowthMeasure (transportGrowthMeasure ν id (fun _ ↦ 0)) S p =
      transportGrowthMeasure ν (S ∘ id) (fun x ↦ p x * 0) := by
  have hzero : transportGrowthMeasure ν id (fun _ ↦ 0) = 0 := by
    simp [transportGrowthMeasure, ← Pi.zero_def]
  exact transportGrowthMeasure_comp_of_aemeasurable ν measurable_id.aemeasurable
    measurable_const.aemeasurable (by rw [hzero]; exact aemeasurable_zero_measure)
      (by rw [hzero]; exact aemeasurable_zero_measure)

/-- Opposite unit amplitudes at the same point give the signed cost four per source point. -/
example {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X] [PseudoMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : FiniteMeasure Y) (x : X) :
    let μ := transportGrowth ν (fun _ ↦ x) (fun _ ↦ 1) (integrable_const _)
    hkDistance ⟨μ⟩ ⟨μ⟩ ^ 2 ≤ ∫ _ : Y, (4 : ℝ) ∂ν.toMeasure := by
  have h := hkDistance_sq_le_transportGrowth_signed ν
    (T₀ := fun _ ↦ x) (T₁ := fun _ ↦ x)
    (q₀ := fun _ ↦ (-1 : ℝ)) (q₁ := fun _ ↦ (1 : ℝ))
    measurable_const measurable_const measurable_const measurable_const
    (integrable_const _) (integrable_const _)
  norm_num [min_eq_left (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] at h ⊢
  exact h
