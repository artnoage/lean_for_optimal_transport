/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Hypothesis and boundary checks for sums, diagonals and swaps. -/

open EVIPaper MeasureTheory PhysicalCone
open scoped ENNReal

-- Adding and swapping constraints uses only measurable spaces.
example {X : Type*} [MeasurableSpace X] {μ₀ μ₁ ν₀ ν₁ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan ν₀ ν₁ β) :
    AdmissiblePlan ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩
      ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ((α + β).map Prod.swap) :=
  (hα.add hβ).swap

-- Arbitrary measurable structure: no Borel or distance-measurability hypothesis.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (α.map Prod.swap) = conePlanCost α := conePlanCost_swap α

-- A pseudometric base suffices for both identities, without separation or completeness.
example {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] (μ ν : HKMeasure X) :
    hkDistance μ μ = 0 ∧ hkDistance μ ν = hkDistance ν μ :=
  ⟨hkDistance_self μ, hkDistance_comm μ ν⟩

-- Subadditivity requires only a distance function, with no metric axioms.
example {X : Type*} [MeasurableSpace X] [Dist X] (μ₀ μ₁ ν₀ ν₁ : HKMeasure X) :
    hkDistance ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩
      ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ^ 2 ≤
        hkDistance μ₀ μ₁ ^ 2 + hkDistance ν₀ ν₁ ^ 2 :=
  hkDistance_sq_add_le μ₀ μ₁ ν₀ ν₁

-- Empty bases and zero measures are included in the diagonal construction.
example : hkDistance (⟨0⟩ : HKMeasure Empty) ⟨0⟩ = 0 := hkDistance_self ⟨0⟩

-- A zero-cost plan need not have zero ordinary mass: the full source mass is retained.
example (μ : HKMeasure ℝ) :
    ∃ α : FiniteMeasure (PhysicalCone ℝ × PhysicalCone ℝ),
      AdmissiblePlan μ μ α ∧ conePlanCost α = 0 ∧ α.mass = μ.toFiniteMeasure.mass := by
  refine ⟨μ.toFiniteMeasure.map (fun x ↦ (unitLift x, unitLift x)),
    diagonalPlan_admissible μ, diagonalPlan_cost μ, ?_⟩
  exact FiniteMeasureOps.mass_map μ.toFiniteMeasure
    (measurable_unitLift.prodMk measurable_unitLift)
