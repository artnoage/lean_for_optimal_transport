module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec3.Transfer
public import EVIPaper.Sec3.Recession
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Criterion

/-!
# Corollary `tr:consequences` at the level of the interfaces

Paper: `sec-transfer.tex`, Corollary `tr:consequences` (i), (ii).

`IsInternalEnergy S d E 𝓔` bundles the measure-level facts that the paper quotes or proves
for the relaxed internal energy `𝓔` with density `E` on `(M(Ω), HK)`, `Ω ⊂ ℝ^d`, as
hypotheses on a functional `𝓔 : M → EReal` over an `HKSpace` with a `Sphere`:

| field | paper |
|---|---|
| `density`, `dimension_pos` | Normalized convex density, continuous at zero; `d ≥ 1` |
| `lsc` | Lemma `prelim:lsc` |
| `neverBot` | `𝓔 > -∞` (Definition `prelim:energy`) |
| `lms` | Theorem `prelim:LMS`, sufficiency (`LMSSufficiency`, Sec2) |
| `growth` | proof of Corollary `tr:global`: `𝓔(r²ν) - 𝓔(s²ν) ≤ (r²-s²) L` whenever `E'_∞ ≤ L` (`RadialGrowthBound`, Sec3) |

`isInternalEnergy_relaxedEnergy_subdomain` in `Inst/Sec4/InternalEnergy.lean` supplies all
six fields for the guarded relaxed energy on positive-dimensional closed Euclidean subdomains.

`tr_consequences` composes them with Sections 2–3: if `E` satisfies `LMSCondition d λ E`
(Sec2) then `𝓔` is strongly geodesically `λ`-convex on the cone and, if `E'_∞ ≤ L`,
strongly geodesically `(λ - 2L)`-convex on the sphere.  `ex_reduced_consequences` and
`ex_Kd_consequences` are the composites with the reduced form and with the sufficient
criterion of this section.

For part (iii), `Inst/Sec4/ReactionEnergy.lean` proves `necessary_on_compact_convex` and
uses it in `not_weaklyConvex_above_sharp_rate`. References checked by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2 EVIPaper.Sec3

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}

/-- **Interface: `𝓔` is the relaxed internal energy with density `E` in dimension `d`.** -/
structure IsInternalEnergy (S : H.Sphere P) [Nonempty P] (d : ℕ) (E : ℝ → ℝ) (𝓔 : M → EReal) :
    Prop where
  /-- The scalar density satisfies the paper's standing endpoint and convexity assumptions. -/
  density : IsEnergyDensity E
  /-- Positive spatial dimension for the internal-energy interpretation. -/
  dimension_pos : 1 ≤ d
  /-- Lower semicontinuity with respect to `HK` (Lemma `prelim:lsc`). -/
  lsc : LowerSemicontinuous 𝓔
  /-- `𝓔 > -∞`. -/
  neverBot : NeverBot 𝓔
  /-- The LMS theorem \cite[Thm. 7.2]{LMS23} (Theorem `prelim:LMS`). -/
  lms : LMSSufficiency d E 𝓔
  /-- The radial growth bound for finite recession slope (proof of `tr:global`). -/
  growth : ∀ L : ℝ, slopeInf E ≤ (L : EReal) → RadialGrowthBound S.toMetricCone 𝓔 L

variable {S : H.Sphere P} [Nonempty P] {d : ℕ} {E : ℝ → ℝ} {𝓔 : M → EReal}

/-- **Corollary `tr:consequences` (i), (ii).**  If `E` satisfies the LMS condition with
constant `λ`, then `𝓔` is strongly geodesically `λ`-convex on `(M, HK)`; if moreover
`E'_∞ ≤ L < ∞`, then `𝓔` is strongly geodesically `(λ - 2L)`-convex on `(P, SHK)`. -/
theorem tr_consequences (h : IsInternalEnergy S d E 𝓔) {lam : ℝ}
    (hcond : LMSCondition d lam E) :
    StronglyGeodesicallyConvex 𝓔 lam ∧
      ∀ L : ℝ, slopeInf E ≤ (L : EReal) →
        StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (lam - 2 * L) := by
  have h1 := h.lms lam h.density h.dimension_pos hcond
  refine ⟨h1, fun L hL => ?_⟩
  have h2 := tr_global_of_baseDiam S.toMetricCone S.baseDiamLeHalfPi h.lsc h.neverBot h1
    (h.growth L hL)
  have e : (fun ν' : P => 𝓔 (S.toMetricCone.scale 1 ν')) = fun ν : P => 𝓔 (S.toM ν) := by
    funext ν'
    show 𝓔 (H.scale 1 (S.toM ν')) = 𝓔 (S.toM ν')
    rw [H.scale_one]
  rw [e] at h2
  exact h2

variable {E1 E2 : ℝ → ℝ}

/-- Proposition `ex:reduced` composed with `tr:consequences`: the three inequalities
`ex:eq-three` and `(d-1)R ≥ 0` give the constants on both spaces. -/
theorem ex_reduced_consequences (h : IsInternalEnergy S d E 𝓔) (hd : d ≠ 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u) {lam : ℝ}
    (h3 : ∀ u : ℝ, 0 < u →
      0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u) :
    StronglyGeodesicallyConvex 𝓔 lam ∧
      ∀ L : ℝ, slopeInf E ≤ (L : EReal) →
        StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (lam - 2 * L) :=
  tr_consequences h (ex_reduced_sufficient hd hE1 hE2 hR h3)

/-- Theorem `ex:Kd` composed with `tr:consequences`: under the sufficient criterion, `𝓔`
has the constant `2e₀` on `HK` and `2(e₀ - L)` on `SHK` for every `L ≥ E'_∞`. -/
theorem ex_Kd_consequences (h : IsInternalEnergy S d E 𝓔) (hd : d ≠ 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ Rq E E1 u) {e0 : ℝ} (he0 : (e0 : EReal) ≤ slopeZero E)
    (hK : ∀ u : ℝ, 0 < u → (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq E E1 u ≤ Aq E2 u) :
    StronglyGeodesicallyConvex 𝓔 (2 * e0) ∧
      ∀ L : ℝ, slopeInf E ≤ (L : EReal) →
        StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (2 * e0 - 2 * L) :=
  tr_consequences h (ex_Kd hd hE1 hE2 hR he0 hK)

end EVIPaper.Sec4
