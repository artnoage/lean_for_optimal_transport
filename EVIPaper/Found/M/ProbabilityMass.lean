module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ProbabilityRestriction

/-! Author: codex. Probability measures as finite measures of mass one. -/

@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A probability measure exists on each nonempty measurable space. -/
instance instNonempty [Nonempty X] : Nonempty (SHKMeasure X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⟨(Measure.dirac x).toProbabilityMeasure⟩⟩

theorem nonempty_iff : Nonempty (SHKMeasure X) ↔ Nonempty X :=
  ⟨fun ⟨ν⟩ ↦ nonempty_of_isProbabilityMeasure (ν.toProbabilityMeasure : Measure X),
   fun _ ↦ inferInstance⟩

/-- Forgetting normalization identifies probabilities with finite measures of real mass one. -/
def equivMassOne : SHKMeasure X ≃
    {μ : HKMeasure X // ((μ.toFiniteMeasure : Measure X) univ).toReal = 1} where
  toFun ν := ⟨ν.toHKMeasure, by change ((ν.toProbabilityMeasure : Measure X) univ).toReal = 1; simp⟩
  invFun μ := ⟨⟨μ.1.toFiniteMeasure, ⟨(ENNReal.toReal_eq_one_iff _).mp μ.2⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conditioning is scalar multiplication of the retained finite measure by its inverse mass. -/
theorem normalizedRestrict_toFiniteMeasure (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    (ν.normalizedRestrict hs htail).toHKMeasure.toFiniteMeasure =
      (ν.toHKMeasure.toFiniteMeasure.restrict s).mass⁻¹ • ν.toHKMeasure.toFiniteMeasure.restrict s := by
  have hpos : ν.toProbabilityMeasure s ≠ 0 := by
    intro h
    exact htail.ne ((prob_compl_eq_one_iff hs).2
      ((ν.toProbabilityMeasure.null_iff_toMeasure_null s).mp h))
  rw [FiniteMeasure.restrict_mass]
  apply FiniteMeasure.toMeasure_injective
  change ((ν.normalizedRestrict hs htail).toProbabilityMeasure : Measure X) =
    (ν.toProbabilityMeasure s)⁻¹ • (ν.toProbabilityMeasure : Measure X).restrict s
  rw [normalizedRestrict_toMeasure]
  ext1 t _
  rw [Measure.coe_nnreal_smul_apply, ENNReal.coe_inv hpos,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rfl

end EVIPaper.SHKMeasure
