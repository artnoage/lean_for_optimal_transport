module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.Defs.PhysicalScale

/-! Author: codex. Radius scaling of a finite measure and independent scaling of cone endpoints. -/

@[expose] public section

namespace EVIPaper

open scoped NNReal

/-- Multiplication of the radius by r multiplies the measure by r². -/
noncomputable def HKMeasure.scaleRadius {X : Type*} [MeasurableSpace X]
    (μ : HKMeasure X) (r : ℝ≥0) : HKMeasure X :=
  ⟨(r ^ 2) • μ.toFiniteMeasure⟩

/-- Map on cone pairs sending the first radius to r times itself and the second to s times itself. -/
noncomputable def ConePair.scaleRadii {X : Type*} (r s : ℝ≥0) (p : PhysicalCone X × PhysicalCone X) :
    PhysicalCone X × PhysicalCone X :=
  (PhysicalCone.scale r p.1, PhysicalCone.scale s p.2)

end EVIPaper
