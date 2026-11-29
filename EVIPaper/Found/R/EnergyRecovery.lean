module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyNegative

/-! Author: codex. Extended energy along increasing measurable restrictions. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

/-- Restricting a finite measure sets its real density to zero off the restriction set. -/
theorem measureDensity_restrict_ae (μ : HKMeasure X) (reference : Measure X)
    [SigmaFinite reference] {s : Set X} (hs : MeasurableSet s) :
    measureDensity ⟨μ.toFiniteMeasure.restrict s⟩ reference =ᵐ[reference]
      s.indicator (measureDensity μ reference) := by
  filter_upwards [Measure.rnDeriv_restrict (μ.toFiniteMeasure : Measure X) reference hs] with x hx
  simp only [measureDensity, FiniteMeasure.restrict_measure_eq, hx]
  by_cases h : x ∈ s <;> simp [h, measureDensity]

/-- The singular mass retained by a restriction is the original singular measure of that set. -/
theorem singularMass_restrict (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    singularMass reference ⟨μ.toFiniteMeasure.restrict s⟩ =
      (μ.toFiniteMeasure : Measure X).singularPart reference s := by
  simp only [singularMass, FiniteMeasure.restrict_measure_eq, Measure.singularPart_restrict _ _ hs,
    Measure.restrict_apply_univ]

/-- The positive density integral after restriction is a fixed measure evaluated on the set. -/
theorem energyPositive_restrict (E : ℝ → ℝ) (h0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    energyPositive E reference ⟨μ.toFiniteMeasure.restrict s⟩ =
      reference.withDensity (fun x ↦ ENNReal.ofReal (E (measureDensity μ reference x))) s := by
  rw [energyPositive, withDensity_apply _ hs, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [measureDensity_restrict_ae μ reference hs] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h, h0]

/-- Finiteness of the negative integral for one measure suffices for every restriction. -/
theorem energyNegative_restrict_le (E : ℝ → ℝ) (h0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) {s : Set X}
    (hs : MeasurableSet s) :
    energyNegative E reference ⟨μ.toFiniteMeasure.restrict s⟩ ≤ energyNegative E reference μ := by
  change energyPositive (fun c ↦ -E c) reference _ ≤ _
  rw [energyPositive_restrict _ (by simp [h0]) reference μ hs]
  have h := measure_mono (μ := reference.withDensity
    (fun x ↦ ENNReal.ofReal (-E (measureDensity μ reference x)))) (subset_univ s)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, energyNegative] using h

variable {ι : Type*} [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)] {s : ι → Set X}

/-- The positive integral recovers its full value, including infinity, by continuity from below. -/
theorem energyPositive_tendsto_restrict (E : ℝ → ℝ) (h0 : E 0 = 0)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hm : Monotone s) (hs : ∀ i, MeasurableSet (s i)) (hu : ⋃ i, s i = univ) :
    Tendsto (fun i ↦ energyPositive E reference ⟨μ.toFiniteMeasure.restrict (s i)⟩)
      atTop (𝓝 (energyPositive E reference μ)) := by
  have hr (i : ι) := energyPositive_restrict E h0 reference μ (hs i)
  simp_rw [hr]
  simpa only [Function.comp_def, hu, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, energyPositive] using
    (tendsto_measure_iUnion_atTop (μ := reference.withDensity
      (fun x ↦ ENNReal.ofReal (E (measureDensity μ reference x)))) hm)

/-- A fixed extended coefficient times the retained singular mass converges, including at ∞·0. -/
theorem tendsto_mul_singularMass_restrict (L : EReal) (reference : Measure X)
    [SigmaFinite reference] (μ : HKMeasure X) (hm : Monotone s)
    (hs : ∀ i, MeasurableSet (s i)) (hu : ⋃ i, s i = univ) :
    Tendsto (fun i ↦ L * (singularMass reference ⟨μ.toFiniteMeasure.restrict (s i)⟩ : EReal))
      atTop (𝓝 (L * (singularMass reference μ : EReal))) := by
  let σ := (μ.toFiniteMeasure : Measure X).singularPart reference
  have hr (i : ι) := singularMass_restrict reference μ (hs i)
  simp_rw [hr]
  change Tendsto (fun i ↦ L * (σ (s i) : EReal)) atTop (𝓝 (L * (σ univ : EReal)))
  by_cases hz : σ univ = 0
  · have hzero (i : ι) : σ (s i) = 0 := le_antisymm
      ((measure_mono (subset_univ _)).trans hz.le) (by positivity)
    simp [hzero, hz, tendsto_const_nhds]
  · have hlim : Tendsto (fun i ↦ σ (s i)) atTop (𝓝 (σ univ)) := by
      simpa only [Function.comp_def, hu] using (tendsto_measure_iUnion_atTop (μ := σ) hm)
    exact EReal.Tendsto.const_mul (EReal.tendsto_coe_ennreal.mpr hlim)
      (.inr (EReal.coe_ennreal_ne_zero.mpr hz)) (.inr (EReal.coe_ennreal_ne_zero.mpr hz))

/-- Energy converges along an increasing measurable exhaustion whenever the full negative part
is finite. The limit energy and the recession slope may be infinite. -/
theorem relaxedEnergy_tendsto_restrict {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X)
    (hneg : energyNegative E reference μ ≠ ⊤) (hm : Monotone s)
    (hs : ∀ i, MeasurableSet (s i)) (hu : ⋃ i, s i = univ) :
    Tendsto (fun i ↦ relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict (s i)⟩
      (ne_top_of_le_ne_top hneg (energyNegative_restrict_le E hE.map_zero reference μ (hs i))))
      atTop (𝓝 (relaxedEnergy E hE reference μ hneg)) := by
  have hp := EReal.tendsto_coe_ennreal.mpr
    (energyPositive_tendsto_restrict E hE.map_zero reference μ hm hs hu)
  have hn := EReal.tendsto_coe_ennreal.mpr
    (energyPositive_tendsto_restrict (fun c ↦ -E c) (by simp [hE.map_zero]) reference μ hm hs hu)
  have hn' : -(energyNegative E reference μ : EReal) ≠ ⊥ := by simpa using hneg
  have hp' := EReal.coe_ennreal_ne_bot (energyPositive E reference μ)
  have hd := (EReal.continuousAt_add (.inr hn') (.inl hp')).tendsto.comp (hp.prodMk_nhds hn.neg)
  have hc := tendsto_mul_singularMass_restrict (Sec2.slopeInf E) reference μ hm hs hu
  have hparts := EReal.add_ne_bot_iff.mp (relaxedEnergy_ne_bot E hE reference μ hneg)
  exact (EReal.continuousAt_add (.inr hparts.2) (.inl hparts.1)).tendsto.comp (hd.prodMk_nhds hc)

end EVIPaper
