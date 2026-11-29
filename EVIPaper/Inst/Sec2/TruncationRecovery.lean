module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.TruncationRecovery
public import EVIPaper.Found.R.EnergyRecovery

/-! Author: codex. Distance and energy recovery for the closed balls in Section 2. -/

@[expose] public section

namespace EVIPaper.Sec2

open MeasureTheory Set Filter
open scoped Topology

/-- The recovery assertion of `prelim:trunc`, with the paper's finite zero slope,
as the real radius tends to infinity. The limiting energy may be infinite. -/
theorem prelim_trunc_recovery {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference] (μ : HKMeasure X) (x : X)
    (hzero : slopeZero E ≠ ⊥) :
    Tendsto (fun R : ℝ ↦ hkDistance μ ⟨μ.toFiniteMeasure.restrict (Metric.closedBall x R)⟩)
      atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ relaxedEnergy E hE reference
      ⟨μ.toFiniteMeasure.restrict (Metric.closedBall x R)⟩
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero)) atTop
      (𝓝 (relaxedEnergy E hE reference μ
        (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero))) := by
  have hm : Monotone (Metric.closedBall x) := fun _ _ h ↦ Metric.closedBall_subset_closedBall h
  have hs (r : ℝ) : MeasurableSet (Metric.closedBall x r) :=
    Metric.isClosed_closedBall.measurableSet
  have hu : ⋃ r : ℝ, Metric.closedBall x r = univ :=
    eq_univ_of_forall (fun y ↦ mem_iUnion.mpr ⟨dist y x, Metric.mem_closedBall.mpr le_rfl⟩)
  exact ⟨hkDistance_tendsto_restrict μ hm hs hu,
    relaxedEnergy_tendsto_restrict hE reference μ
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero _ _ hzero) hm hs hu⟩

end EVIPaper.Sec2
