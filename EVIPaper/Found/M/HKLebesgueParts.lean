module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.M.TransportGrowth

/-! codex. The two finite measures in a Lebesgue decomposition and additivity of a
weighted pushforward in its source. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The absolutely continuous component of a finite HK measure relative to `m`. -/
noncomputable def HKMeasure.acPart (μ : HKMeasure X) (m : Measure X) : HKMeasure X :=
  ⟨⟨m.withDensity (μ.toFiniteMeasure.toMeasure.rnDeriv m), inferInstance⟩⟩

/-- The singular component of a finite HK measure relative to `m`. -/
noncomputable def HKMeasure.singularPart (μ : HKMeasure X) (m : Measure X) : HKMeasure X :=
  ⟨⟨μ.toFiniteMeasure.toMeasure.singularPart m, inferInstance⟩⟩

/-- Weighted pushforward with the same map and radius distributes over source measures. -/
theorem transportGrowthMeasure_add (μ ν : Measure X) {T : X → Y} (hT : Measurable T)
    (q : X → ℝ≥0) : transportGrowthMeasure (μ + ν) T q =
      transportGrowthMeasure μ T q + transportGrowthMeasure ν T q := by
  simp only [transportGrowthMeasure, withDensity_add_measure, Measure.map_add _ _ hT]

/-- Identifying a finite sum with one absolutely continuous and one singular component
identifies both components with the canonical ones. -/
theorem HKMeasure.eq_lebesgueParts_of_add (μ a b : HKMeasure X) (m : Measure X) [SigmaFinite m]
    (hsum : μ.toFiniteMeasure.toMeasure = a.toFiniteMeasure.toMeasure + b.toFiniteMeasure.toMeasure)
    (ha : a.toFiniteMeasure.toMeasure ≪ m) (hb : b.toFiniteMeasure.toMeasure ⟂ₘ m) :
    a = μ.acPart m ∧ b = μ.singularPart m := by
  let d := a.toFiniteMeasure.toMeasure.rnDeriv m
  have hd : m.withDensity d = a.toFiniteMeasure.toMeasure :=
    Measure.withDensity_rnDeriv_eq _ _ ha
  have hadd : μ.toFiniteMeasure.toMeasure = b.toFiniteMeasure.toMeasure + m.withDensity d := by
    rw [hd, add_comm, hsum]
  constructor <;> apply HKMeasure.equiv.injective <;> apply FiniteMeasure.toMeasure_injective
  · exact hd.symm.trans (Measure.eq_withDensity_rnDeriv (Measure.measurable_rnDeriv _ _) hb hadd)
  · exact Measure.eq_singularPart (Measure.measurable_rnDeriv _ _) hb hadd

end EVIPaper
