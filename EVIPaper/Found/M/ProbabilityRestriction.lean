module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures

/-! Author: codex. Restricting a probability and restoring the original total mass. -/

@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The probability obtained by conditioning on a measurable set with less than unit tail. -/
noncomputable def normalizedRestrict (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) : SHKMeasure X :=
  ⟨⟨ProbabilityTheory.cond (ν.toProbabilityMeasure : Measure X) s,
    ProbabilityTheory.cond_isProbabilityMeasure
      (fun hz ↦ htail.ne ((prob_compl_eq_one_iff hs).2 hz))⟩⟩

/-- The underlying measure is the restriction multiplied by the reciprocal of the retained mass. -/
theorem normalizedRestrict_toMeasure (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    ((ν.normalizedRestrict hs htail).toProbabilityMeasure : Measure X) =
      ((ν.toProbabilityMeasure : Measure X) s)⁻¹ •
        (ν.toProbabilityMeasure : Measure X).restrict s := rfl

/-- Conditioning increases the restricted measure on every set. -/
theorem restrict_le_normalizedRestrict (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    (ν.toProbabilityMeasure : Measure X).restrict s ≤
      ((ν.normalizedRestrict hs htail).toProbabilityMeasure : Measure X) := by
  let m : Measure X := ν.toProbabilityMeasure
  have hscale : (1 : ℝ≥0∞) ≤ (m s)⁻¹ := by
    simpa using ENNReal.inv_le_inv'
      (prob_le_one (μ := (ν.toProbabilityMeasure : Measure X)) (s := s))
  intro t
  change m.restrict s t ≤ (m s)⁻¹ * m.restrict s t
  calc
    m.restrict s t = 1 * m.restrict s t := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- Restoring total mass one adds exactly the mass discarded by restriction. -/
theorem normalizedRestrict_sub_restrict_mass (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    (((ν.normalizedRestrict hs htail).toProbabilityMeasure : Measure X) -
      (ν.toProbabilityMeasure : Measure X).restrict s) univ =
        (ν.toProbabilityMeasure : Measure X) sᶜ := by
  rw [Measure.sub_apply MeasurableSet.univ (ν.restrict_le_normalizedRestrict hs htail),
    measure_univ, Measure.restrict_apply_univ, prob_compl_eq_one_sub hs]

end EVIPaper.SHKMeasure
