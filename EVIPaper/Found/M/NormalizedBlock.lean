module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures

/-! codex. A normalized restriction of a finite reference measure. -/

@[expose] public section

namespace EVIPaper.SHKMeasure

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- The reference measure restricted to a block of positive mass and normalized to one. -/
noncomputable def normalizedBlock (m : Measure X) [IsFiniteMeasure m] (A : Set X)
    (hA₀ : m A ≠ 0) : SHKMeasure X :=
  ⟨⟨ProbabilityTheory.cond m A, ProbabilityTheory.cond_isProbabilityMeasure hA₀⟩⟩

end EVIPaper.SHKMeasure
