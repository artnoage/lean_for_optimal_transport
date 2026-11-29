module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ApexPlans

/-! Author: codex. Finite homogeneous three-plan gluing with both zero-middle-radius
pieces restored. Adjacent costs are preserved exactly; probability normalization,
radial support bounds and the integrated triangle inequality are separate steps. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Change of variables for the cone cost under a measurable finite-plan map. -/
theorem conePlanCost_map [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Ω : Type*} [MeasurableSpace Ω] (β : FiniteMeasure Ω)
    {f : Ω → PhysicalCone X × PhysicalCone X} (hf : Measurable f) :
    conePlanCost (β.map f) = ∫⁻ w, cost (f w).1 (f w).2 ∂(β : Measure Ω) :=
  lintegral_map measurable_cost hf

/-- The outer projection has the corresponding homogeneous endpoints. -/
theorem admissiblePlan_outer_of_adjacent {μ₀ μ₁ μ₂ : HKMeasure X}
    {γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X)}
    (h₀₁ : AdmissiblePlan μ₀ μ₁ (FinitePlan.first γ))
    (h₁₂ : AdmissiblePlan μ₁ μ₂ (γ.map (fun p ↦ (p.1.2, p.2)))) :
    AdmissiblePlan μ₀ μ₂ (γ.map (fun p ↦ (p.1.1, p.2))) := by
  have h₀₂ : Measurable (fun p : (PhysicalCone X × PhysicalCone X) × PhysicalCone X ↦
      (p.1.1, p.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₁₂m : Measurable (fun p : (PhysicalCone X × PhysicalCone X) × PhysicalCone X ↦
      (p.1.2, p.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hfirst : FinitePlan.first (γ.map (fun p ↦ (p.1.1, p.2))) =
      FinitePlan.first (FinitePlan.first γ) := by
    unfold FinitePlan.first
    rw [FiniteMeasureOps.map_map γ h₀₂ measurable_fst,
      FiniteMeasureOps.map_map γ measurable_fst measurable_fst]
    rfl
  have hsecond : FinitePlan.second (γ.map (fun p ↦ (p.1.1, p.2))) =
      FinitePlan.second (γ.map (fun p ↦ (p.1.2, p.2))) := by
    unfold FinitePlan.second
    rw [FiniteMeasureOps.map_map γ h₀₂ measurable_snd,
      FiniteMeasureOps.map_map γ h₁₂m measurable_snd]
    rfl
  constructor
  · rw [homogeneousMarginalAt_first, hfirst, ← homogeneousMarginalAt_first]
    exact h₀₁.1
  · rw [homogeneousMarginalAt_second, hsecond, ← homogeneousMarginalAt_second]
    exact h₁₂.2

/-- Arbitrary admissible finite cone pairs glue homogeneously with unchanged adjacent costs.
The ordinary pair marginals may change by normalization and harmless apex padding. -/
theorem exists_homogeneous_gluing [MetricSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] {μ₀ μ₁ μ₂ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X),
      AdmissiblePlan μ₀ μ₁ (FinitePlan.first γ) ∧
      AdmissiblePlan μ₁ μ₂ (γ.map (fun p ↦ (p.1.2, p.2))) ∧
      conePlanCost (FinitePlan.first γ) = conePlanCost α ∧
      conePlanCost (γ.map (fun p ↦ (p.1.2, p.2))) = conePlanCost β := by
  obtain ⟨γp, hfirst, hsecond, _⟩ := exists_gluing_normalized hα hβ
  let α₀ := α.restrict {p | 0 < radius (ConePair.coord 1 p)}ᶜ
  let β₀ := β.restrict {p | 0 < radius (ConePair.coord 0 p)}ᶜ
  let left : PhysicalCone X × PhysicalCone X →
      (PhysicalCone X × PhysicalCone X) × PhysicalCone X := fun p ↦ (p, apex)
  let right : PhysicalCone X × PhysicalCone X →
      (PhysicalCone X × PhysicalCone X) × PhysicalCone X := fun p ↦ ((apex, p.1), p.2)
  have hl : Measurable left := measurable_id.prodMk measurable_const
  have hr : Measurable right := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h₂₃ : Measurable (fun p : (PhysicalCone X × PhysicalCone X) × PhysicalCone X ↦
      (p.1.2, p.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hαzero : ∀ᵐ p ∂(α₀ : Measure (PhysicalCone X × PhysicalCone X)), p.2 = apex := by
    simpa only [α₀, FiniteMeasure.restrict_measure_eq, ConePair.coord, Fin.one_eq_zero_iff,
      Nat.reduceEqDiff, ite_false] using
        ConePair.ae_apex_on_zero 1 (α : Measure (PhysicalCone X × PhysicalCone X))
  have hβzero : ∀ᵐ p ∂(β₀ : Measure (PhysicalCone X × PhysicalCone X)), p.1 = apex := by
    simpa only [β₀, FiniteMeasure.restrict_measure_eq, ConePair.coord, ite_true] using
      ConePair.ae_apex_on_zero 0 (β : Measure (PhysicalCone X × PhysicalCone X))
  have hcrossα : α₀.map (fun p ↦ (p.2, (apex : PhysicalCone X))) =
      α₀.map (fun _ ↦ ((apex : PhysicalCone X), apex)) := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.map_congr (hαzero.mono fun p hp ↦ by simp only [hp])
  have hcrossβ : β₀.map (fun p ↦ ((apex : PhysicalCone X), p.1)) =
      β₀.map (fun _ ↦ ((apex : PhysicalCone X), apex)) := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.map_congr (hβzero.mono fun p hp ↦ by simp only [hp])
  let γ := γp + α₀.map left + β₀.map right
  have h₀₁ : FinitePlan.first γ =
      (hα.normalizedPlan 1 + α₀) + β₀.map (fun _ ↦ ((apex : PhysicalCone X), apex)) := by
    change (γp + α₀.map left + β₀.map right).map Prod.fst = _
    rw [FiniteMeasure.map_add measurable_fst, FiniteMeasure.map_add measurable_fst,
      FiniteMeasureOps.map_map α₀ hl measurable_fst,
      FiniteMeasureOps.map_map β₀ hr measurable_fst]
    change (FinitePlan.first γp + α₀.map id) + β₀.map (fun p ↦ (apex, p.1)) = _
    rw [hfirst, FiniteMeasureOps.map_id, hcrossβ]
  have h₁₂ : γ.map (fun p ↦ (p.1.2, p.2)) =
      (hβ.normalizedPlan 0 + β₀) + α₀.map (fun _ ↦ ((apex : PhysicalCone X), apex)) := by
    change (γp + α₀.map left + β₀.map right).map (fun p ↦ (p.1.2, p.2)) = _
    rw [FiniteMeasure.map_add h₂₃, FiniteMeasure.map_add h₂₃,
      FiniteMeasureOps.map_map α₀ hl h₂₃, FiniteMeasureOps.map_map β₀ hr h₂₃]
    change (γp.map (fun p ↦ (p.1.2, p.2)) + α₀.map (fun p ↦ (p.2, apex))) + β₀.map id = _
    rw [hsecond, hcrossα, FiniteMeasureOps.map_id]
    ac_rfl
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [h₀₁]
    exact (hα.normalizedPlan_add_zero_admissible 1).add_const_apex β₀
  · rw [h₁₂]
    exact (hβ.normalizedPlan_add_zero_admissible 0).add_const_apex α₀
  · rw [h₀₁, conePlanCost_add, conePlanCost_const_apex, add_zero]
    exact hα.normalizedPlan_add_zero_cost 1
  · rw [h₁₂, conePlanCost_add, conePlanCost_const_apex, add_zero]
    exact hβ.normalizedPlan_add_zero_cost 0

end EVIPaper
