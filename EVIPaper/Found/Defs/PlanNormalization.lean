module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalScale
public import EVIPaper.Found.Defs.Transport

/-! Author: codex. Simultaneous rescaling of both cone-plan coordinates by
one endpoint's inverse radius, weighted by that radius squared. -/

@[expose] public section

namespace EVIPaper.ConePair

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*}

/-- The selected endpoint, compatible with homogeneousMarginalAt. -/
def coord (i : Fin 2) (p : PhysicalCone X × PhysicalCone X) : PhysicalCone X :=
  if i = 0 then p.1 else p.2

/-- Rescale both endpoints by the selected inverse radius; zero radius maps
the pair to the two apexes and is killed by the measure weight. -/
noncomputable def normalize (i : Fin 2) (p : PhysicalCone X × PhysicalCone X) :
    PhysicalCone X × PhysicalCone X :=
  (scale (radius (coord i p))⁻¹ p.1, scale (radius (coord i p))⁻¹ p.2)

/-- Weighted normalization as an ordinary measure. Measurability and finite
mass under the appropriate hypotheses are proved separately. -/
noncomputable def normalizeMeasure [MeasurableSpace X] (i : Fin 2)
    (α : Measure (PhysicalCone X × PhysicalCone X)) :
    Measure (PhysicalCone X × PhysicalCone X) :=
  (α.withDensity (fun p ↦ ENNReal.ofReal (radius (coord i p) ^ 2))).map (normalize i)

end EVIPaper.ConePair
