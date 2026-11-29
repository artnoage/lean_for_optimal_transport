module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalCone

/-! Author: codex. A base test extended with degree one in the physical radius. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

/-- The lift is zero at the apex and equals r times the base test on the positive chart. -/
def linearTest {X : Type*} (f : X → ℝ) (p : PhysicalCone X) : ℝ :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ (q.2 : ℝ) * f q.1)

end EVIPaper.PhysicalCone
