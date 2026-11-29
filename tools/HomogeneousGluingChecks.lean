/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Boundary and hypothesis checks for actual finite homogeneous gluing.
The zero-middle case must restore a nonzero plan when an outer measure is nonzero. -/

open EVIPaper MeasureTheory PhysicalCone Set
open scoped ENNReal

example {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (β : Measure Ω) :
    homogeneousMarginal (β.map (fun _ ↦ (apex : PhysicalCone X))) = 0 :=
  homogeneousMarginal_const_apex β

example {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Dist X]
    (β : FiniteMeasure Ω) :
    conePlanCost (β.map (fun _ ↦ ((apex : PhysicalCone X), apex))) = 0 :=
  conePlanCost_const_apex β

example {X : Type*} [MeasurableSpace X] (α : Measure (PhysicalCone X × PhysicalCone X)) :
    ∀ᵐ p ∂α.restrict {p | 0 < radius (ConePair.coord 0 p)}ᶜ, ConePair.coord 0 p = apex :=
  ConePair.ae_apex_on_zero 0 α

example {X : Type*} [MeasurableSpace X] {μ₀ μ₁ μ₂ : HKMeasure X}
    {γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X)}
    (h₀₁ : AdmissiblePlan μ₀ μ₁ (FinitePlan.first γ))
    (h₁₂ : AdmissiblePlan μ₁ μ₂ (γ.map (fun p ↦ (p.1.2, p.2)))) :
    AdmissiblePlan μ₀ μ₂ (γ.map (fun p ↦ (p.1.1, p.2))) :=
  admissiblePlan_outer_of_adjacent h₀₁ h₁₂

example {μ₀ μ₁ μ₂ : HKMeasure Empty}
    {α β : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone Empty × PhysicalCone Empty) × PhysicalCone Empty),
      AdmissiblePlan μ₀ μ₂ (γ.map (fun p ↦ (p.1.1, p.2))) ∧
      conePlanCost (FinitePlan.first γ) = conePlanCost α ∧
      conePlanCost (γ.map (fun p ↦ (p.1.2, p.2))) = conePlanCost β := by
  obtain ⟨γ, h₀₁, h₁₂, hc₀₁, hc₁₂⟩ := exists_homogeneous_gluing hα hβ
  exact ⟨γ, admissiblePlan_outer_of_adjacent h₀₁ h₁₂, hc₀₁, hc₁₂⟩

example {μ₀ μ₂ : HKMeasure ℝ} (hμ : μ₀.toFiniteMeasure ≠ 0)
    {α β : FiniteMeasure (PhysicalCone ℝ × PhysicalCone ℝ)}
    (hα : AdmissiblePlan μ₀ ⟨0⟩ α) (hβ : AdmissiblePlan ⟨0⟩ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone ℝ × PhysicalCone ℝ) × PhysicalCone ℝ),
      γ ≠ 0 ∧ AdmissiblePlan μ₀ μ₂ (γ.map (fun p ↦ (p.1.1, p.2))) ∧
      conePlanCost (FinitePlan.first γ) = conePlanCost α ∧
      conePlanCost (γ.map (fun p ↦ (p.1.2, p.2))) = conePlanCost β := by
  obtain ⟨γ, h₀₁, h₁₂, hc₀₁, hc₁₂⟩ := exists_homogeneous_gluing hα hβ
  refine ⟨γ, ?_, admissiblePlan_outer_of_adjacent h₀₁ h₁₂, hc₀₁, hc₁₂⟩
  intro hz
  have hs := h₀₁.1
  rw [hz] at hs
  apply hμ
  apply FiniteMeasure.toMeasure_injective
  simpa [FinitePlan.first, homogeneousMarginalAt, FiniteMeasureOps.map_zero] using hs.symm

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X)) :
    conePlanCost (γ.map (fun p ↦ (p.1.1, p.2))) =
      ∫⁻ p, cost p.1.1 p.2 ∂(γ : Measure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X)) :=
  conePlanCost_map γ ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
