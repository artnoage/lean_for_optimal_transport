module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Truncation

/-! Author: codex. HK distance to restrictions along an increasing measurable exhaustion. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped Topology

/-- Restriction to an increasing measurable exhaustion recovers a finite measure in HK distance. -/
theorem hkDistance_tendsto_restrict {X ι : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)] (μ : HKMeasure X) {s : ι → Set X}
    (hm : Monotone s) (hs : ∀ i, MeasurableSet (s i)) (hu : ⋃ i, s i = univ) :
    Tendsto (fun i ↦ hkDistance μ ⟨μ.toFiniteMeasure.restrict (s i)⟩) atTop (𝓝 0) := by
  let m : Measure X := μ.toFiniteMeasure
  have hmass : Tendsto (fun i ↦ (m (s i)).toReal) atTop (𝓝 (m univ).toReal) := by
    apply (ENNReal.tendsto_toReal (measure_ne_top m univ)).comp
    simpa only [Function.comp_def, hu] using (tendsto_measure_iUnion_atTop (μ := m) hm)
  have hcompl (i : ι) : (m (s i)ᶜ).toReal = (m univ).toReal - (m (s i)).toReal := by
    rw [measure_compl (hs i) (measure_ne_top m _), ENNReal.toReal_sub_of_le
      (measure_mono (subset_univ _)) (measure_ne_top m _)]
  have htail : Tendsto (fun i ↦ (m (s i)ᶜ).toReal) atTop (𝓝 0) := by
    simp_rw [hcompl]
    simpa only [sub_self] using (tendsto_const_nhds (x := (m univ).toReal)).sub hmass
  apply squeeze_zero (fun _ ↦ hkDistance_nonneg _ _) (fun i ↦ hkDistance_restrict_le μ (hs i))
  simpa only [Real.sqrt_zero] using htail.sqrt

end EVIPaper
