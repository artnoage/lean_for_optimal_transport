/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. The narrow lower semicontinuity assumption in P2.2 for finite measures
supplies both metric conclusions for that same energy, including its restriction to probabilities. -/

namespace Codex.NarrowEnergyReview

open EVIPaper MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- A single narrow lower semicontinuity proof for the guarded energy suffices for HK and SHK. -/
theorem relaxedEnergy_metric_lsc_of_narrow {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure X) [SigmaFinite reference]
    (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤)
    (hn : LowerSemicontinuous (fun m : FiniteMeasure X ↦
      relaxedEnergy E hE reference ⟨m⟩ (hneg ⟨m⟩))) :
    LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ (hneg μ)) ∧
      LowerSemicontinuous (fun ν : SHKMeasure X ↦
        relaxedEnergy E hE reference ν.toHKMeasure (hneg ν.toHKMeasure)) := by
  have hHK : LowerSemicontinuous (fun μ : HKMeasure X ↦
      relaxedEnergy E hE reference μ (hneg μ)) :=
    hn.comp HKMeasure.continuous_toFiniteMeasure
  exact ⟨hHK, hHK.comp SHKMeasure.lipschitzWith_toHKMeasure.continuous⟩

#print axioms relaxedEnergy_metric_lsc_of_narrow

end Codex.NarrowEnergyReview
