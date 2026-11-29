/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Verify that finite gluing applies to the concrete physical
cone and to each empty-factor boundary case, without Nonempty assumptions. -/

open EVIPaper MeasureTheory

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (α β : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (h : FinitePlan.second α = FinitePlan.first β) :
    ∃ γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X),
      FinitePlan.first γ = α ∧ γ.map (fun p ↦ (p.1.2, p.2)) = β ∧ γ.mass = α.mass :=
  FinitePlan.exists_gluing α β h

example (α β : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty))
    (h : FinitePlan.second α = FinitePlan.first β) :
    ∃ η : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty),
      FinitePlan.first η = FinitePlan.first α ∧
      FinitePlan.second η = FinitePlan.second β ∧ η.mass = α.mass :=
  FinitePlan.exists_outer α β h

example (α : FiniteMeasure (ℝ × ℝ)) (β : FiniteMeasure (ℝ × Empty))
    (h : FinitePlan.second α = FinitePlan.first β) :
    ∃ γ : FiniteMeasure ((ℝ × ℝ) × Empty),
      FinitePlan.first γ = α ∧ γ.map (fun p ↦ (p.1.2, p.2)) = β ∧ γ.mass = α.mass :=
  FinitePlan.exists_gluing α β h

example (α : FiniteMeasure (ℝ × Empty)) (β : FiniteMeasure (Empty × ℝ))
    (h : FinitePlan.second α = FinitePlan.first β) :
    ∃ γ : FiniteMeasure ((ℝ × Empty) × ℝ),
      FinitePlan.first γ = α ∧ γ.map (fun p ↦ (p.1.2, p.2)) = β ∧ γ.mass = α.mass :=
  FinitePlan.exists_gluing α β h

example (α : FiniteMeasure (Empty × ℝ)) (β : FiniteMeasure (ℝ × ℝ))
    (h : FinitePlan.second α = FinitePlan.first β) :
    ∃ γ : FiniteMeasure ((Empty × ℝ) × ℝ),
      FinitePlan.first γ = α ∧ γ.map (fun p ↦ (p.1.2, p.2)) = β ∧ γ.mass = α.mass :=
  FinitePlan.exists_gluing α β h
