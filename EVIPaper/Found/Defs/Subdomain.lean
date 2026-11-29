module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Transport

/-! Author: codex. Extension by zero from a subtype and the corresponding inclusion of cones. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {X : Type*} {s : Set X}

/-- The cone inclusion preserves the apex, base point and positive radius. -/
def PhysicalCone.subtypeInclusion (p : PhysicalCone s) : PhysicalCone X :=
  ⟨Sum.map id (Prod.map Subtype.val id) p.raw⟩

/-- Include both coordinates of a plan on the cone over a subset. -/
def ConePair.subtypeInclusion : PhysicalCone s × PhysicalCone s → PhysicalCone X × PhysicalCone X :=
  Prod.map PhysicalCone.subtypeInclusion PhysicalCone.subtypeInclusion

variable [MeasurableSpace X]

/-- Extension by zero of a finite measure is its push-forward under the subtype inclusion. -/
noncomputable def HKMeasure.extend (μ : HKMeasure s) : HKMeasure X :=
  ⟨μ.toFiniteMeasure.map Subtype.val⟩

/-- Extension by zero of a probability measure along the same inclusion. -/
noncomputable def SHKMeasure.extend (ν : SHKMeasure s) : SHKMeasure X :=
  ⟨ν.toProbabilityMeasure.map Subtype.val⟩

end EVIPaper
