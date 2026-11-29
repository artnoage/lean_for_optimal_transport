module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Foundation split: codex, 2026-11-17. Original declarations/docstrings preserved. -/
public import Mathlib
public import EVIPaper.Found.Defs.Energy
public import EVIPaper.Found.G.Convexity

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology

/-! ### Interfaces for Theorem `prelim:LMS` -/

/-- **Interface for Theorem `prelim:LMS`, sufficiency** \cite[Thm. 7.2]{LMS23}.
`LMSSufficiency d E 𝓔` says: the functional `𝓔` on the metric space `X` (in the paper: the
relaxed internal energy `prelim:eq-energy` with density `E` on `(M(Ω), HK)`,
`Ω ⊂ ℝ^d`) is strongly geodesically `λ`-convex whenever `E` satisfies the LMS condition
with constant `λ`, under `IsEnergyDensity E` and `1 ≤ d`. A hypothesis of later
theorems; not proved, not an axiom, and not an assertion for arbitrary pairs `(E, 𝓔)`. -/
def LMSSufficiency {X : Type*} [PseudoMetricSpace X] (d : ℕ) (E : ℝ → ℝ) (𝓔 : X → EReal) :
    Prop :=
  ∀ lam : ℝ, IsEnergyDensity E → 1 ≤ d →
    LMSCondition d lam E → StronglyGeodesicallyConvex 𝓔 lam

/-- **Interface for Theorem `prelim:LMS`, necessity** \cite[Thm. 7.5]{LMS23} (for
`E ∈ C²((0,∞))`): for a normalized admissible density in positive dimension,
strong geodesic `λ`-convexity of `𝓔` implies the LMS condition. This is a conditional
interface; the relationship between `𝓔` and its density is not constructed here. -/
def LMSNecessity {X : Type*} [PseudoMetricSpace X] (d : ℕ) (E : ℝ → ℝ) (𝓔 : X → EReal) :
    Prop :=
  ∀ lam : ℝ, IsEnergyDensity E → 1 ≤ d → ContDiffOn ℝ 2 E (Ioi 0) →
    StronglyGeodesicallyConvex 𝓔 lam → LMSCondition d lam E


end EVIPaper.Sec2
