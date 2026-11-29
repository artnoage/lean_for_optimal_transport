module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Foundation split: codex, 2026-11-17. Original declarations/docstrings preserved. -/
public import Mathlib

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology

/-- **Standing assumption on energy densities** (Section `prelim:ss-energy`):
`E : [0,∞) → ℝ` is convex, continuous at zero, and `E 0 = 0`. -/
structure IsEnergyDensity (E : ℝ → ℝ) : Prop where
  /-- Convex on `[0,∞)`. -/
  convexOn : ConvexOn ℝ (Ici (0 : ℝ)) E
  /-- Normalisation `E 0 = 0`. -/
  map_zero : E 0 = 0
  /-- Continuity at zero (from the right). -/
  continuousWithinAt_zero : ContinuousWithinAt E (Ici (0 : ℝ)) 0

/-- The slope at zero density `e₀ = E'(0⁺) ∈ [-∞, ∞)`, defined as `inf_{c>0} E(c)/c`. -/
noncomputable def slopeZero (E : ℝ → ℝ) : EReal :=
  ⨅ c : Ioi (0 : ℝ), ((E c / c : ℝ) : EReal)

/-- The recession slope `E'_∞ = lim_{c→∞} E(c)/c ∈ (-∞, ∞]`, defined as
`sup_{c>0} E(c)/c`. -/
noncomputable def slopeInf (E : ℝ → ℝ) : EReal :=
  ⨆ c : Ioi (0 : ℝ), ((E c / c : ℝ) : EReal)

/-- `e₀⁻ = max {-e₀, 0}` as an extended real; it equals `+∞` when `e₀ = -∞`. -/
noncomputable def slopeZeroNeg (E : ℝ → ℝ) : EReal := max (-slopeZero E) 0

/-- The positive quadrant `(0,∞)²` of the variables `(ρ, γ)`. -/
def positiveQuadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- **The auxiliary function `prelim:eq-N`**:
`N_{λ,E}(ρ, γ) = (ρ/γ)^d E(γ^{d+2}/ρ^d) - (λ/2) γ²`, with `z = (ρ, γ)`. -/
noncomputable def Nfun (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (z.1 / z.2) ^ d * E (z.2 ^ (d + 2) / z.1 ^ d) - lam / 2 * z.2 ^ 2

/-- **The LMS condition `prelim:eq-LMScond`** ("`E` satisfies the LMS condition with
constant `λ`" in dimension `d`): `N_{λ,E}` is convex on `(0,∞)²` and
`ρ ↦ (d-1) N_{λ,E}(ρ, γ)` is non-increasing for every `γ > 0`. Definition only:
it is an algebraic predicate also at `d = 0`; its internal-energy interpretation
below is restricted to `1 ≤ d` and admissible energy densities. -/
def LMSCondition (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) : Prop :=
  ConvexOn ℝ positiveQuadrant (Nfun d lam E) ∧
    ∀ γ : ℝ, 0 < γ → AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0)


end EVIPaper.Sec2
