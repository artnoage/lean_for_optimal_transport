module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures

/-! Author: codex. Mass identities for the Jordan parts of a difference of finite measures. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- Adding the positive variation of ν−μ to μ gives the same measure as
adding the negative variation to ν. Measure subtraction supplies the two Jordan parts. -/
theorem measure_variation_balance (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    (ν - μ) + μ = (μ - ν) + ν := by
  apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
  rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
  have h := sub_eq_sub_iff_add_eq_add.mp
    (Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := ν) (ν := μ))
  simpa only [add_comm] using h.symm

/-- For measures of equal mass, the positive and negative Jordan parts have equal mass. -/
theorem jordan_mass_eq_of_mass_eq (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hmass : ν univ = μ univ) :
    (ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.posPart univ =
      (ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.negPart univ := by
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have h := congrArg (fun σ : Measure X ↦ σ univ) (measure_variation_balance ν μ)
  simp only [Measure.add_apply, hmass] at h
  exact (ENNReal.add_left_inj (measure_ne_top μ univ)).mp h

end EVIPaper
