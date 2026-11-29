/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Boundary and hypothesis-separation checks for rescaling
on the actual cone and finiteness of admissible radius-weighted plans. -/

open EVIPaper MeasureTheory
open scoped ENNReal

example : PhysicalCone.scale (-1) (PhysicalCone.apex : PhysicalCone Empty) =
    PhysicalCone.apex := PhysicalCone.scale_apex _

example {X : Type*} [MetricSpace X] :
    Continuous (fun z : ℝ × PhysicalCone X ↦ PhysicalCone.scale z.1 z.2) :=
  PhysicalCone.continuous_scale

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun p : PhysicalCone X ↦ PhysicalCone.scale (PhysicalCone.radius p)⁻¹ p) :=
  PhysicalCone.measurable_normalize

example : Measurable (fun p : PhysicalCone Empty ↦
    PhysicalCone.scale (PhysicalCone.radius p)⁻¹ p) := PhysicalCone.measurable_normalize

example {X : Type*} [MeasurableSpace X] (α : Measure (PhysicalCone X)) :
    homogeneousMarginal α Set.univ =
      ∫⁻ p, ENNReal.ofReal (PhysicalCone.radius p ^ 2) ∂α :=
  homogeneousMarginal_mass α

example {X : Type*} [MeasurableSpace X] {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α) :
    IsFiniteMeasure ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
      (fun p ↦ ENNReal.ofReal (PhysicalCone.radius p.2 ^ 2))) :=
  h.withDensity_second_finite

example {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α) :
    conePlanCost α ≠ ⊤ := h.cost_ne_top

example {μ ν : HKMeasure Empty}
    {α : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty)} (h : AdmissiblePlan μ ν α) :
    conePlanCost α ≠ ⊤ := h.cost_ne_top
