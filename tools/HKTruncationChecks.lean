/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Hypothesis and boundary checks for actual measure restriction. -/

open EVIPaper MeasureTheory Set

-- The two orientations need no relation between the pseudometric and measurable structure.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : HKMeasure X) {s : Set X} (hs : MeasurableSet s) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict s⟩ ^ 2 ≤
        ((μ.toFiniteMeasure : Measure X) sᶜ).toReal ∧
      hkDistance ⟨μ.toFiniteMeasure.restrict s⟩ μ ^ 2 ≤
        ((μ.toFiniteMeasure : Measure X) sᶜ).toReal :=
  ⟨hkDistance_restrict_sq_le μ hs, hkDistance_restrict_rev_sq_le μ hs⟩

-- No base point is needed, including when both the base and retained set are empty.
example (s : Set Empty) :
    hkDistance (⟨0⟩ : HKMeasure Empty) ⟨(0 : FiniteMeasure Empty).restrict s⟩ = 0 := by
  apply hkDistance_restrict_eq_zero_of_compl_null _ (by measurability)
  simp

-- A full-space restriction has zero distance without invoking separation.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] (μ : HKMeasure X) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict univ⟩ = 0 := by
  apply hkDistance_restrict_eq_zero_of_compl_null _ MeasurableSet.univ
  simp

-- Discarding everything attains the bound exactly, for every finite measure.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] (μ : HKMeasure X) :
    hkDistance μ ⟨μ.toFiniteMeasure.restrict ∅⟩ ^ 2 =
      ((μ.toFiniteMeasure : Measure X) univ).toReal := by
  have hz : μ.toFiniteMeasure.restrict ∅ = 0 := by
    apply (FiniteMeasure.restrict_eq_zero_iff _ _).mpr
    simp
  rw [hz, hkDistance_zero_right_sq]

-- Zero measures can be restricted to any measurable set with zero cost.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    {s : Set X} (hs : MeasurableSet s) :
    hkDistance (⟨0⟩ : HKMeasure X) ⟨(0 : FiniteMeasure X).restrict s⟩ = 0 := by
  apply hkDistance_restrict_eq_zero_of_compl_null _ hs
  simp
