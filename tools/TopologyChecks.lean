/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. The named narrow topologies and the inherited HK and SHK metric topologies. -/

open EVIPaper MeasureTheory

-- The base hypotheses for the narrow topology alone do not install it on either wrapper.
example {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] : True := by
  fail_if_success have _ : TopologicalSpace (HKMeasure X) := inferInstance
  fail_if_success have _ : TopologicalSpace (SHKMeasure X) := inferInstance
  trivial

-- On the real line the concrete HK metric supplies the inherited topology.
example : (inferInstance : TopologicalSpace (HKMeasure ℝ)) =
    (HKMeasure.instMetricSpace (X := ℝ)).toUniformSpace.toTopologicalSpace := rfl

example : (inferInstance : TopologicalSpace (SHKMeasure ℝ)) =
    (SHKMeasure.instMetricSpace (X := ℝ)).toUniformSpace.toTopologicalSpace := rfl

-- The explicitly chosen topology still has precisely its intended meaning.
example : @Continuous (HKMeasure ℝ) (FiniteMeasure ℝ)
    HKMeasure.narrowTopology inferInstance HKMeasure.toFiniteMeasure :=
  continuous_induced_dom

example : @Continuous (SHKMeasure ℝ) (ProbabilityMeasure ℝ)
    SHKMeasure.narrowTopology inferInstance SHKMeasure.toProbabilityMeasure :=
  continuous_induced_dom

-- A metric's inherited topology is now definitionally the topology Lean uses.
example (m : MetricSpace (HKMeasure ℝ)) : True := by
  let _ := m
  have : (inferInstance : TopologicalSpace (HKMeasure ℝ)) =
      m.toUniformSpace.toTopologicalSpace := rfl
  trivial

example (m : MetricSpace (SHKMeasure ℝ)) : True := by
  let _ := m
  have : (inferInstance : TopologicalSpace (SHKMeasure ℝ)) =
      m.toUniformSpace.toTopologicalSpace := rfl
  trivial
