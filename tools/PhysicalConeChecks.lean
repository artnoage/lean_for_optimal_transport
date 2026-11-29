/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Interface regressions for the physical-cone topology.
These checks keep the three hypothesis sets separate and exercise the
topology/measure API used by the forthcoming cone-plan arguments. -/

open EVIPaper MeasureTheory

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    BorelSpace (PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] :
    TopologicalSpace.SeparableSpace (PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X] :
    PolishSpace (PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace (PhysicalCone X)) = borel (PhysicalCone X) :=
  BorelSpace.measurable_eq

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] : BorelSpace (PhysicalCone X × PhysicalCone X) := inferInstance

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ dist p.1 p.2) :=
  continuous_dist.measurable

example : BorelSpace (PhysicalCone Empty) := inferInstance
example : SecondCountableTopology (PhysicalCone Empty) := inferInstance
example : CompleteSpace (PhysicalCone Empty) := inferInstance

example : BorelSpace (PhysicalCone ℝ × PhysicalCone ℝ) := inferInstance
example : PolishSpace (PhysicalCone ℝ) := inferInstance
