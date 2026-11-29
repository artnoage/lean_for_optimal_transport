module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalCone

/-! Author: codex. Radial scaling of the actual physical cone, including
the empty-base apex. Nonpositive factors send every point to the apex. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

variable {X : Type*}

/-- Radial scaling, with an explicit apex value for nonpositive factors. -/
noncomputable def scale (t : ℝ) (p : PhysicalCone X) : PhysicalCone X :=
  if ht : 0 < t then
    p.raw.elim (fun _ ↦ apex) (fun q ↦ positive (q.1, ⟨t * q.2, mul_pos ht q.2.2⟩))
  else apex

end EVIPaper.PhysicalCone
