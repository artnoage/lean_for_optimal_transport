/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Check that the generic finite-plan API applies to the
existing cone carriers and to empty/closed subtype inclusions. -/

open EVIPaper MeasureTheory Topology

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Continuous (FinitePlan.first :
      FiniteMeasure (PhysicalCone X × PhysicalCone X) → FiniteMeasure (PhysicalCone X)) :=
  FinitePlan.continuous_first

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Continuous (FinitePlan.second :
      FiniteMeasure (PhysicalCone X × PhysicalCone X) → FiniteMeasure (PhysicalCone X)) :=
  FinitePlan.continuous_second

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : IsClosed s) :
    IsEmbedding (fun μ : FiniteMeasure s ↦ μ.map (Subtype.val : s → X)) :=
  FiniteMeasureOps.isEmbedding_extend hs

example : Continuous (fun μ : FiniteMeasure (∅ : Set ℝ) ↦
    μ.map (Subtype.val : (∅ : Set ℝ) → ℝ)) :=
  FiniteMeasureOps.continuous_extend ∅

example [MeasurableSpace Empty] (α : FiniteMeasure (PhysicalCone Empty × PhysicalCone Empty)) :
    homogeneousMarginalAt 0 α = homogeneousMarginal (FinitePlan.first α) :=
  homogeneousMarginalAt_first α

example : ¬ Continuous (fun μ : FiniteMeasure ℝ ↦ μ.restrict {0}) :=
  FiniteMeasureOps.not_continuous_restrict_singleton
