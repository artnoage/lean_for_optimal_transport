module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalCone

/-! Author: codex. Nonnegative test functions lifted to the physical cone
with the squared-radius weight and zero value at the apex. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open scoped ENNReal

/-- A homogeneous test lift, defined without a default base point. -/
noncomputable def liftTest {X : Type*} (f : X → ℝ≥0∞) (p : PhysicalCone X) : ℝ≥0∞ :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ ENNReal.ofReal ((q.2 : ℝ) ^ 2) * f q.1)

end EVIPaper.PhysicalCone
