module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.MS.RealTools

/-!
# Section 5.5, real-variable tools for the proof of Theorem `cp:abstract`

Paper: `sec-compact.tex`, proof of Theorem `cp:abstract`, Steps 1 and 2.

The real-analysis facts that this file used to prove are needed already in the Section 2
layer, for the proofs of the results of Muratori–Savaré quoted there (`prelim:EVIprop`,
`prelim:MS-convex`).  They were therefore **moved to `EVIPaper/Sec2/MS/RealTools.lean`**
(namespace `EVIPaper.Sec2`), unchanged.  This file only re-exports them, so that the names
`EVIPaper.Sec5.le_add_integral_of_dini` etc. used by the later files of Section 5 and by
Section 6 keep working.  Nothing is restated or re-proved here.

* `le_add_integral_of_dini`: integration of a one-sided differential inequality.
* `gronwall_integral`: a Gronwall inequality with integrable forcing.
* `tendsto_intervalIntegral_of_dist_le`: uniform convergence implies convergence of the
  integrals.
* `fatou_intervalIntegral`: Fatou's lemma for interval integrals.
* `hasDerivWithinAt_primitive_right`, `intervalIntegral_le_of_nonneg`: auxiliary.
-/

@[expose] public section

namespace EVIPaper.Sec5

export EVIPaper.Sec2 (hasDerivWithinAt_primitive_right le_add_integral_of_dini
  gronwall_integral tendsto_intervalIntegral_of_dist_le fatou_intervalIntegral
  intervalIntegral_le_of_nonneg)

end EVIPaper.Sec5
