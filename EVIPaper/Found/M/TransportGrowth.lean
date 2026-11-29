module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Transport–growth pushforwards

codex, 2026-11-21. A transport–growth pair pushes a measure forward after
weighting it by the square of its amplitude. This file proves the test-function
identity of LMS23 Definition 2.7 and the composition rule (2.16).
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal NNReal

variable {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]

/-- Push forward the source measure after weighting it by the squared growth factor. -/
noncomputable def transportGrowthMeasure (ν : Measure Y) (T : Y → X) (q : Y → ℝ≥0) :
    Measure X := (ν.withDensity (fun y ↦ (q y : ℝ≥0∞) ^ 2)).map T

/-- Changing either coordinate on a source-null set preserves the weighted image measure. -/
theorem transportGrowthMeasure_congr_ae {ν : Measure Y} {T S : Y → X} {q p : Y → ℝ≥0}
    (hT : T =ᵐ[ν] S) (hq : q =ᵐ[ν] p) :
    transportGrowthMeasure ν T q = transportGrowthMeasure ν S p := by
  have hw : (fun y ↦ (q y : ℝ≥0∞) ^ 2) =ᵐ[ν] (fun y ↦ (p y : ℝ≥0∞) ^ 2) := by
    filter_upwards [hq] with y hy using congrArg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) ^ 2) hy
  rw [transportGrowthMeasure, transportGrowthMeasure, withDensity_congr_ae hw]
  exact Measure.map_congr (hT.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _)))

/-- The action on nonnegative measurable test functions. -/
theorem lintegral_transportGrowthMeasure (ν : Measure Y) {T : Y → X} {q : Y → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂transportGrowthMeasure ν T q = ∫⁻ y, (q y : ℝ≥0∞) ^ 2 * f (T y) ∂ν := by
  rw [transportGrowthMeasure, lintegral_map hf hT]
  exact lintegral_withDensity_eq_lintegral_mul ν (hq.coe_nnreal_ennreal.pow_const 2) (hf.comp hT)

/-- A square-integrable growth factor gives a finite weighted image measure. -/
noncomputable def transportGrowth (ν : FiniteMeasure Y) (T : Y → X) (q : Y → ℝ≥0)
    (hs : Integrable (fun y ↦ (q y : ℝ) ^ 2) (ν : Measure Y)) : FiniteMeasure X := by
  refine ⟨transportGrowthMeasure ν T q, ?_⟩
  have : IsFiniteMeasure ((ν : Measure Y).withDensity (fun y ↦ (q y : ℝ≥0∞) ^ 2)) := by
    simpa only [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal] using
      isFiniteMeasure_withDensity_ofReal hs.hasFiniteIntegral
  unfold transportGrowthMeasure
  infer_instance

@[simp] theorem toMeasure_transportGrowth (ν : FiniteMeasure Y) (T : Y → X) (q : Y → ℝ≥0)
    (hs : Integrable (fun y ↦ (q y : ℝ) ^ 2) (ν : Measure Y)) :
    (transportGrowth ν T q hs : Measure X) = transportGrowthMeasure ν T q := rfl

private theorem withDensity_map_transport {μ : Measure Y} {T : Y → X} {w : X → ℝ≥0∞}
    (hT : AEMeasurable T μ) (hw : AEMeasurable w (μ.map T)) :
    (μ.map T).withDensity w = (μ.withDensity (w ∘ T)).map T := by
  apply Measure.ext_of_lintegral
  intro f hf
  calc
    _ = ∫⁻ x, w x * f x ∂μ.map T :=
      lintegral_withDensity_eq_lintegral_mul₀ hw hf.aemeasurable
    _ = ∫⁻ y, w (T y) * f (T y) ∂μ :=
      lintegral_map' (hw.fun_mul hf.aemeasurable) hT
    _ = _ := by
      rw [lintegral_map' hf.aemeasurable (hT.mono_ac (withDensity_absolutelyContinuous _ _))]
      exact (lintegral_withDensity_eq_lintegral_mul₀ (hw.comp_aemeasurable hT)
        (hf.comp_aemeasurable hT)).symm

/-- LMS23 (2.16) for source-measurable maps. The second map is measured
under the first weighted pushforward. The raw composite transport is used
only under its composite weight, including when the first growth is zero. -/
theorem transportGrowthMeasure_comp_of_aemeasurable (ν : Measure Y) {T : Y → X} {S : X → Z}
    {q : Y → ℝ≥0} {p : X → ℝ≥0} (hT : AEMeasurable T ν) (hq : AEMeasurable q ν)
    (hS : AEMeasurable S (transportGrowthMeasure ν T q))
    (hp : AEMeasurable p (transportGrowthMeasure ν T q)) :
    transportGrowthMeasure (transportGrowthMeasure ν T q) S p =
      transportGrowthMeasure ν (S ∘ T) (fun y ↦ p (T y) * q y) := by
  let w : Y → ℝ≥0∞ := fun y ↦ (q y : ℝ≥0∞) ^ 2
  let v : X → ℝ≥0∞ := fun x ↦ (p x : ℝ≥0∞) ^ 2
  let θ := ν.withDensity w
  have hTθ : AEMeasurable T θ := hT.mono_ac (withDensity_absolutelyContinuous _ _)
  have hw : AEMeasurable w ν := hq.coe_nnreal_ennreal.pow_const 2
  have hv : AEMeasurable v (θ.map T) := hp.coe_nnreal_ennreal.pow_const 2
  have hpush := withDensity_map_transport hTθ hv
  have hS' : AEMeasurable S ((θ.map T).withDensity v) :=
    hS.mono_ac (withDensity_absolutelyContinuous _ _)
  change ((θ.map T).withDensity v).map S =
    (ν.withDensity (fun y ↦ ((p (T y) * q y : ℝ≥0) : ℝ≥0∞) ^ 2)).map (S ∘ T)
  rw [hpush] at hS' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hS' (hTθ.mono_ac (withDensity_absolutelyContinuous _ _))]
  apply congrArg (Measure.map (S ∘ T))
  ext1 s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_lintegral_mul₀' hw (hv.comp_aemeasurable hTθ) hs]
  apply lintegral_congr
  intro y
  simp [w, v, mul_pow, mul_comm]

/-- Two successive weighted image measures compose by multiplying their growth factors. -/
theorem transportGrowthMeasure_comp (ν : Measure Y) {T : Y → X} {S : X → Z}
    {q : Y → ℝ≥0} {p : X → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (hS : Measurable S) (hp : Measurable p) :
    transportGrowthMeasure (transportGrowthMeasure ν T q) S p =
      transportGrowthMeasure ν (S ∘ T) (fun y ↦ p (T y) * q y) := by
  exact transportGrowthMeasure_comp_of_aemeasurable ν hT.aemeasurable hq.aemeasurable
    hS.aemeasurable hp.aemeasurable

/-- Square-integrability at the second step is equivalent to that of the composite growth. -/
theorem integrable_sq_transportGrowthMeasure_iff (ν : Measure Y) {T : Y → X}
    {q : Y → ℝ≥0} {p : X → ℝ≥0} (hT : Measurable T) (hq : Measurable q) (hp : Measurable p) :
    Integrable (fun x ↦ (p x : ℝ) ^ 2) (transportGrowthMeasure ν T q) ↔
      Integrable (fun y ↦ ((p (T y) * q y : ℝ≥0) : ℝ) ^ 2) ν := by
  rw [transportGrowthMeasure, integrable_map_measure
    (hp.coe_nnreal_real.pow_const 2).aestronglyMeasurable hT.aemeasurable]
  have he := integrable_withDensity_iff_integrable_coe_smul
    (μ := ν) (hq.pow_const 2) (g := fun y ↦ (p (T y) : ℝ) ^ 2)
  simpa only [Function.comp_def, ENNReal.coe_pow, NNReal.coe_pow, NNReal.coe_mul,
    smul_eq_mul, mul_pow, mul_comm] using he

/-- The composition identity for finite measures, assuming square integrability of
the first and composite growth factors. -/
theorem transportGrowth_comp (ν : FiniteMeasure Y) {T : Y → X} {S : X → Z}
    {q : Y → ℝ≥0} {p : X → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (hS : Measurable S) (hp : Measurable p)
    (hs : Integrable (fun y ↦ (q y : ℝ) ^ 2) (ν : Measure Y))
    (hscomp : Integrable (fun y ↦ ((p (T y) * q y : ℝ≥0) : ℝ) ^ 2) (ν : Measure Y)) :
    transportGrowth (transportGrowth ν T q hs) S p
        (by rw [toMeasure_transportGrowth]
            exact (integrable_sq_transportGrowthMeasure_iff (ν : Measure Y) hT hq hp).2 hscomp) =
      transportGrowth ν (S ∘ T) (fun y ↦ p (T y) * q y) hscomp := by
  apply FiniteMeasure.toMeasure_injective
  simp only [toMeasure_transportGrowth]
  exact transportGrowthMeasure_comp (ν : Measure Y) hT hq hS hp

end EVIPaper
