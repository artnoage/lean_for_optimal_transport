module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec7.Exhaustion

/-!
# Section 7: Theorem `shk:mm` without the hypothesis from Muratori–Savaré

`Sec7/Exhaustion.lean` proves the rate of convergence of exact minimizing movements on
`(𝓟(Ω), SHK)` (`shk_mm`) relative to the `Prop` `MSErrorEstimate` (\cite[Thm. 5.9]{MuS20},
estimate `prelim:eq-MSerror`).  That `Prop` is a theorem (`EVIPaper.Sec5.msErrorEstimate`,
proved in the Section 2 layer, `Sec2/MS/Error.lean`).  This file states the result without
it.  It is in a separate file because `Sec5/MSDischarge.lean` is not imported by
`Sec7/Exhaustion.lean`.

Nothing at the level of measures is proved here; `shk_mm'` is a statement about a functional
on a geodesic metric space with `e₀ ≤ 𝓔 ≤ E'_∞`, lower semicontinuity, strong geodesic
`λ`-convexity and a given `EVI_λ` flow, exactly as `shk_mm`.
-/

@[expose] public section

namespace EVIPaper.Sec7

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6

/-- **Theorem `shk:mm`**, with no hypothesis from \cite{MuS20}.  Let `e₀ ≤ 𝓔 ≤ E'_∞` on the
geodesic space `(𝓟(Ω), SHK)`, let `𝓔` be lower semicontinuous and strongly geodesically
`λ`-convex (Corollary `tr:global` on `Ω`) and let `Sf` be its `EVI_λ` flow (Theorem
`shk:main`).  Then every exact scheme `U` with step `0 < τ < 1`, `-12λ₀τ ≤ 1`,
`λ₀ = min{λ,0}`, satisfies, for every `T ≥ 0` and `t ∈ [0,T]`,
`SHK(Sf t U⁰, Ū_τ(t)) ≤ 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √ω · τ^{1/4}`, `ω = E'_∞ - e₀`. -/
theorem shk_mm' {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] {𝓔 : Y → EReal} {e0 Einf : ℝ}
    {lam : ℝ} (hge : ∀ ν : Y, ((e0 : ℝ) : EReal) ≤ 𝓔 ν)
    (hle : ∀ ν : Y, 𝓔 ν ≤ ((Einf : ℝ) : EReal)) (hlsc : LowerSemicontinuous 𝓔)
    (hconv : StronglyGeodesicallyConvex 𝓔 lam) {Sf : ℝ → Y → Y}
    (hS : IsEVIFlow 𝓔 lam univ Sf) {τ : ℝ} {U : ℕ → Y} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hsmall : -12 * min lam 0 * τ ≤ 1) (hU : IsMMScheme 𝓔 τ U) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T, dist (Sf t (U 0)) (piecewiseConstant τ U t)
      ≤ 10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * min lam 0 * (T + 1)) * √(Einf - e0)
        * τ ^ (1 / 4 : ℝ) :=
  shk_mm hge hle hlsc hconv hS (msErrorEstimate 𝓔 (min lam 0)) hτ hτ1 hsmall hU hT

end EVIPaper.Sec7
