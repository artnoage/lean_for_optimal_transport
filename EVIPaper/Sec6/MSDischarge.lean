module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec6.Minimiser

/-!
# Section 6: Theorem `hk:mm` without the hypothesis from Muratori–Savaré

`Sec6/Minimiser.lean` proves the rate of convergence of exact minimizing movements
(`mm_rate_of_envelope_bound`, `hk_mm`) relative to the `Prop` `MSErrorEstimate`
(\cite[Thm. 5.9]{MuS20}, estimate `prelim:eq-MSerror`).  That `Prop` is a theorem
(`EVIPaper.Sec5.msErrorEstimate`, proved in the Section 2 layer, `Sec2/MS/Error.lean`).  This
file states the two results without it.  They are in a separate file because
`Sec5/MSDischarge.lean` is not imported by `Sec6/Minimiser.lean`.

* `mm_rate_of_envelope_bound'` — from a bound on the Moreau–Yosida difference to the rate
  `τ^{1/4}`, in any geodesic metric space.
* `hk_mm'` — Theorem `hk:mm`, first three sentences.

Nothing at the level of measures is proved here; `hk_mm'` is a statement about a functional
on an `HKSpace` with the lower bound `𝓔 ≥ e₀ μ(Ω)`, lower semicontinuity, strong geodesic
`λ`-convexity and a given `EVI_λ` flow, exactly as `hk_mm`.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

/-- **From the estimate `prelim:eq-MSerror` to a rate**, with no hypothesis from \cite{MuS20}.
In a geodesic metric space, let `λ₀ ≤ 0`, `φ : Y → (-∞, +∞]` lower semicontinuous and weakly
geodesically `λ₀`-convex with an `EVI_{λ₀}` flow `S` on `closure (dom φ)`, and let `U` be an
exact scheme with step `0 < τ < 1`, `-12λ₀τ ≤ 1`.  If `φ(U⁰) - φ_σ(U⁰) ≤ B` for all
`0 < σ ≤ ∫_0^{3√(T+1)} e^{λ₀ r} dr`, then
`d(S_t U⁰, Ū_τ(t)) ≤ 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √B · τ^{1/4}` for `t ∈ [0,T]`. -/
theorem mm_rate_of_envelope_bound' {Y : Type*} [MetricSpace Y] [GeodesicSpace Y]
    {φ : Y → EReal} {lam0 : ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam0 : lam0 ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam0)
    {S : ℝ → Y → Y} (hS : IsEVIFlow φ lam0 (closure (dom φ)) S) {τ : ℝ} {U : ℕ → Y}
    (hτ : 0 < τ) (hτ1 : τ < 1) (hsmall : -12 * lam0 * τ ≤ 1) (hU : IsMMScheme φ τ U)
    {T B : ℝ} (hT : 0 ≤ T)
    (henv : ∀ σ : ℝ, 0 < σ → σ ≤ ∫ r in (0 : ℝ)..3 * √(T + 1), Real.exp (lam0 * r) →
      (φ (U 0)).toReal - (moreauYosida φ σ (U 0)).toReal ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) T, dist (S t (U 0)) (piecewiseConstant τ U t)
      ≤ 10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * lam0 * (T + 1)) * √B
        * τ ^ (1 / 4 : ℝ) :=
  mm_rate_of_envelope_bound hbot hlsc hlam0 hw hS (msErrorEstimate φ lam0) hτ hτ1 hsmall hU hT
    henv

/-- **Theorem `hk:mm`** (exact minimizing movements on `(𝓜(Ω), HK)`), with no hypothesis from
\cite{MuS20}.  Let `𝓔 ≥ e₀ μ(Ω)` be lower semicontinuous and strongly geodesically
`λ`-convex with `λ ≤ 2e₀`, and let `S` be its `EVI_λ` flow on `closure (dom 𝓔)` (Theorem
`hk:main`).  For every `μ₀ ∈ dom 𝓔` and `T ≥ 0` there is a constant `C` such that every exact
scheme `U` started at `μ₀`, with step `0 < τ < 1`, `-12λ₀τ ≤ 1`, `λ₀ = min{λ,0}`, satisfies
`d(S_t μ₀, Ū_τ(t)) ≤ C τ^{1/4}` on `[0,T]`. -/
theorem hk_mm' {M : Type*} [MetricSpace M] [GeodesicSpace M] {H : HKSpace M} {𝓔 : M → EReal}
    {lam e0 : ℝ} (hE : ∀ ν : M, ((e0 * H.mass ν : ℝ) : EReal) ≤ 𝓔 ν)
    (hlsc : LowerSemicontinuous 𝓔) (hconv : StronglyGeodesicallyConvex 𝓔 lam)
    (hlam : lam ≤ 2 * e0) {S : ℝ → M → M} (hS : IsEVIFlow 𝓔 lam (closure (dom 𝓔)) S) {μ₀ : M}
    (hμ₀ : μ₀ ∈ dom 𝓔) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ (τ : ℝ) (U : ℕ → M), 0 < τ → τ < 1 → -12 * min lam 0 * τ ≤ 1 →
      IsMMScheme 𝓔 τ U → U 0 = μ₀ → ∀ t ∈ Icc (0 : ℝ) T,
        dist (S t μ₀) (piecewiseConstant τ U t) ≤ C * τ ^ (1 / 4 : ℝ) :=
  hk_mm hE hlsc hconv hlam hS (msErrorEstimate 𝓔 (min lam 0)) hμ₀ hT

end EVIPaper.Sec6
