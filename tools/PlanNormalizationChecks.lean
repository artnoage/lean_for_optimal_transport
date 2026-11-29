/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Actual-carrier and zero-boundary checks for homogeneous
normalization, including hypotheses weaker than the eventual Polish gluing. -/

open EVIPaper MeasureTheory PhysicalCone Set
open scoped ENNReal

noncomputable section

example {X : Type*} [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (liftTest f) := measurable_liftTest hf

example (α : Measure ℝ) :
    homogeneousMarginal ((α.withDensity (fun x ↦ ENNReal.ofReal ((max x 0) ^ 2))).map
      (fun x ↦ scale (max x 0)⁻¹ (unitLift x))) =
    homogeneousMarginal ((α.restrict {x | 0 < max x 0}).map unitLift) :=
  homogeneousMarginal_weighted_scale_inv α measurable_unitLift
    (measurable_id.max measurable_const) (fun _ ↦ le_max_right _ _)

example (α : Measure (PhysicalCone Empty)) :
    (α.withDensity (fun p ↦ ENNReal.ofReal (radius p ^ 2))).map
      (fun p ↦ scale (radius p)⁻¹ p) = (homogeneousMarginal α).map unitLift :=
  normalize_weighted_eq_unitLift α

example {X : Type*} [MeasurableSpace X] {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) := h.normalizedPlan 1

example {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h : AdmissiblePlan μ ν α) :
    FinitePlan.second (h.normalizedPlan 1) = ν.toFiniteMeasure.map unitLift :=
  h.normalizedPlan_second

example {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h : AdmissiblePlan μ ν α) :
    AdmissiblePlan μ ν (h.normalizedPlan 0 + α.restrict {p | 0 < radius (ConePair.coord 0 p)}ᶜ) :=
  h.normalizedPlan_add_zero_admissible 0

example (α : Measure (PhysicalCone ℝ × PhysicalCone ℝ)) :
    ∫⁻ p, cost p.1 p.2 ∂ConePair.normalizeMeasure 1 α =
      ∫⁻ p in {p | 0 < radius (ConePair.coord 1 p)}, cost p.1 p.2 ∂α :=
  ConePair.normalizeMeasure_cost 1 α

example {μ₀ μ₁ μ₂ : HKMeasure Empty}
    {α β : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone Empty × PhysicalCone Empty) × PhysicalCone Empty),
      FinitePlan.first γ = hα.normalizedPlan 1 ∧
      γ.map (fun p ↦ (p.1.2, p.2)) = hβ.normalizedPlan 0 ∧ γ.mass = μ₁.toFiniteMeasure.mass :=
  exists_gluing_normalized hα hβ

example {μ₀ μ₂ : HKMeasure ℝ}
    {α β : FiniteMeasure (PhysicalCone ℝ × PhysicalCone ℝ)}
    (hα : AdmissiblePlan μ₀ ⟨0⟩ α) (hβ : AdmissiblePlan ⟨0⟩ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone ℝ × PhysicalCone ℝ) × PhysicalCone ℝ),
      FinitePlan.first γ = hα.normalizedPlan 1 ∧
      γ.map (fun p ↦ (p.1.2, p.2)) = hβ.normalizedPlan 0 ∧ γ = 0 := by
  obtain ⟨γ, hfirst, hsecond, hmass⟩ := exists_gluing_normalized hα hβ
  exact ⟨γ, hfirst, hsecond, (FiniteMeasure.mass_zero_iff γ).mp (by simpa using hmass)⟩
