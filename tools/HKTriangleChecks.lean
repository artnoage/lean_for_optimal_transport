/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Hypothesis and boundary checks for the actual HK triangle inequality. -/

open EVIPaper MeasureTheory PhysicalCone
open scoped ENNReal

-- Square-integral comparison permits a zero majorant and an arbitrary, possibly infinite measure.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {g h : Ω → ℝ}
    (hg : AEMeasurable g μ) (hg₀ : ∀ w, 0 ≤ g w) (hh₀ : ∀ w, 0 ≤ h w)
    (hle : ∀ w, h w ≤ g w) (hgint : (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ) ≠ ⊤) :
    Real.sqrt (∫⁻ w, ENNReal.ofReal (h w ^ 2) ∂μ).toReal ≤
      Real.sqrt (∫⁻ w, ENNReal.ofReal (g w ^ 2) ∂μ).toReal := by
  simpa using sqrt_lintegral_sq_le_add (f := fun _ ↦ 0) aemeasurable_const hg
    (fun _ ↦ le_rfl) hg₀ hh₀ (by simpa using hle) (by simp) hgint

-- Approximation works with an arbitrary distance function, before any metric or topology.
example {X : Type*} [MeasurableSpace X] [Dist X] (μ ν : HKMeasure X) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ α : FiniteMeasure (PhysicalCone X × PhysicalCone X), AdmissiblePlan μ ν α ∧
      Real.sqrt (conePlanCost α).toReal < hkDistance μ ν + ε :=
  exists_admissiblePlan_sqrt_cost_lt μ ν hε

-- The integrated estimate needs neither completeness nor an optimizer nor admissibility.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X))
    (h₀₁ : conePlanCost (FinitePlan.first γ) ≠ ⊤)
    (h₁₂ : conePlanCost (γ.map (fun p ↦ (p.1.2, p.2))) ≠ ⊤) :
    Real.sqrt (conePlanCost (γ.map (fun p ↦ (p.1.1, p.2)))).toReal ≤
      Real.sqrt (conePlanCost (FinitePlan.first γ)).toReal +
        Real.sqrt (conePlanCost (γ.map (fun p ↦ (p.1.2, p.2)))).toReal :=
  conePlanCost_outer_sqrt_le γ h₀₁ h₁₂

-- No hidden nonempty-base assumption in the final infimum argument.
example (μ₀ μ₁ μ₂ : HKMeasure Empty) :
    hkDistance μ₀ μ₂ ≤ hkDistance μ₀ μ₁ + hkDistance μ₁ μ₂ :=
  hkDistance_triangle μ₀ μ₁ μ₂

-- The middle homogeneous measure may be zero with arbitrary nonzero outer endpoints.
example (μ ν : HKMeasure ℝ) :
    hkDistance μ ν ≤ hkDistance μ ⟨0⟩ + hkDistance ⟨0⟩ ν :=
  hkDistance_triangle μ ⟨0⟩ ν

-- Vanishing adjacent costs force zero outer distance, without separation or attainment.
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] {μ₀ μ₁ μ₂ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β)
    (hcα : conePlanCost α = 0) (hcβ : conePlanCost β = 0) : hkDistance μ₀ μ₂ = 0 := by
  obtain ⟨ζ, hζ, hcζ⟩ := exists_admissiblePlan_triangle hα hβ
  have h := (hkDistance_le_sqrt_cost hζ).trans hcζ
  simp only [hcα, hcβ, ENNReal.toReal_zero, Real.sqrt_zero, add_zero] at h
  exact le_antisymm h (hkDistance_nonneg _ _)
