module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Author: codex. Concrete carriers and named narrow topologies.
The narrow topologies are not global instances: a future HK/SHK metric supplies
its own topology, compared with these definitions in E7/S3. No metric is asserted here. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory

/-- Finite measures, kept separate from any later metric realization. -/
structure HKMeasure (X : Type*) [MeasurableSpace X] where
  toFiniteMeasure : FiniteMeasure X

/-- Probability measures, kept separate from any later metric realization. -/
structure SHKMeasure (X : Type*) [MeasurableSpace X] where
  toProbabilityMeasure : ProbabilityMeasure X

variable {X : Type*} [MeasurableSpace X]

/-- The carrier equivalence to actual finite measures. -/
def HKMeasure.equiv : HKMeasure X ≃ FiniteMeasure X where
  toFun := HKMeasure.toFiniteMeasure
  invFun := HKMeasure.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The carrier equivalence to actual probability measures. -/
def SHKMeasure.equiv : SHKMeasure X ≃ ProbabilityMeasure X where
  toFun := SHKMeasure.toProbabilityMeasure
  invFun := SHKMeasure.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forgetting probability normalization. -/
def SHKMeasure.toHKMeasure (μ : SHKMeasure X) : HKMeasure X :=
  ⟨μ.toProbabilityMeasure.toFiniteMeasure⟩

-- codex, 2026-11-18: retain the initial public names as ordinary definitions,
-- removing only their instance registration to avoid a future topology diamond.
@[instance_reducible]
noncomputable def instTopologicalSpaceHKMeasureOfOpensMeasurableSpace
    [TopologicalSpace X] [OpensMeasurableSpace X] :
    TopologicalSpace (HKMeasure X) :=
  TopologicalSpace.induced HKMeasure.toFiniteMeasure inferInstance

@[instance_reducible]
noncomputable def instTopologicalSpaceSHKMeasureOfOpensMeasurableSpace
    [TopologicalSpace X] [OpensMeasurableSpace X] :
    TopologicalSpace (SHKMeasure X) :=
  TopologicalSpace.induced SHKMeasure.toProbabilityMeasure inferInstance

/-- Narrow topology, available explicitly without fixing the eventual HK metric topology. -/
@[instance_reducible]
noncomputable def HKMeasure.narrowTopology [TopologicalSpace X] [OpensMeasurableSpace X] :
    TopologicalSpace (HKMeasure X) := instTopologicalSpaceHKMeasureOfOpensMeasurableSpace

/-- Narrow topology, available explicitly without fixing the eventual SHK metric topology. -/
@[instance_reducible]
noncomputable def SHKMeasure.narrowTopology [TopologicalSpace X] [OpensMeasurableSpace X] :
    TopologicalSpace (SHKMeasure X) := instTopologicalSpaceSHKMeasureOfOpensMeasurableSpace

end EVIPaper
