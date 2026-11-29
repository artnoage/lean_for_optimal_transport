module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Author: codex. Canonical apex/positive-radius representation of the physical cone.
Only its measurable structure is installed. In particular the sum topology (which
would isolate the apex) is not installed as the cone topology. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

/-- A point is either the unique apex or a base point with strictly positive radius. -/
structure PhysicalCone (X : Type*) where
  raw : PUnit ⊕ (X × Set.Ioi (0 : ℝ))

namespace PhysicalCone

variable {X : Type*}

/-- The unique apex, also when the base is empty. -/
def apex : PhysicalCone X := ⟨Sum.inl PUnit.unit⟩

/-- The positive-radius part of the cone. -/
def positive (p : X × Set.Ioi (0 : ℝ)) : PhysicalCone X := ⟨Sum.inr p⟩

/-- Radius-one inclusion of the base. -/
def unitLift (x : X) : PhysicalCone X := positive (x, ⟨1, zero_lt_one⟩)

/-- Radial coordinate; the apex has radius zero. -/
def radius (p : PhysicalCone X) : ℝ := p.raw.elim (fun _ ↦ 0) (fun q ↦ q.2.1)

instance [MeasurableSpace X] : MeasurableSpace (PhysicalCone X) :=
  MeasurableSpace.comap raw inferInstance

/-- Measurable identification with an apex plus the positive part. -/
def measurableEquiv [MeasurableSpace X] :
    PhysicalCone X ≃ᵐ PUnit ⊕ (X × Set.Ioi (0 : ℝ)) where
  toFun := raw
  invFun := PhysicalCone.mk
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := comap_measurable raw
  measurable_invFun := by
    exact measurable_comap_iff.mpr measurable_id

/-- Physical squared cone cost, with angular truncation at π, not π/2. -/
noncomputable def costSq [Dist X] (p q : PhysicalCone X) : ℝ :=
  p.raw.elim (fun _ ↦ radius q ^ 2) (fun u ↦
    q.raw.elim (fun _ ↦ (u.2.1 : ℝ) ^ 2) (fun v ↦
      (u.2.1 : ℝ) ^ 2 + (v.2.1 : ℝ) ^ 2 -
        2 * u.2.1 * v.2.1 * Real.cos (min (dist u.1 v.1) Real.pi)))

/-- Extended nonnegative transport cost. Nonnegativity of `costSq` is proved in G. -/
noncomputable def cost [Dist X] (p q : PhysicalCone X) : ℝ≥0∞ :=
  ENNReal.ofReal (costSq p q)

end PhysicalCone
end EVIPaper
