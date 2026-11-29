module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Convex
public import EVIPaper.Sec2.MS.Flow
public import EVIPaper.Sec2.MS.Regular
public import EVIPaper.Sec2.MS.Error
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact

/-!
# Section 5: the statements of Muratori–Savaré are theorems

`Sec5/Generation.lean` states five `Prop`s, and `Sec5/Compact.lean` a sixth, that stand for
results of Muratori–Savaré (arXiv:1810.03939v1), and they prove Theorem `cp:abstract`,
Corollary `cp:strong`, Theorem `cp:main` and Corollary `cp:weakstrong` relative to them.  This
file proves the six `Prop`s from the Section 2 layer (`EVIPaper/Sec2/MS/`) and states the
resulting unconditional forms.

| `Prop` | proved by | source |
|---|---|---|
| `MSContraction φ lam` | `msContraction` (Sec2 `evi_contraction`) | Thm. 3.5 |
| `MSUnique φ lam` | `msUnique` | Thm. 3.5 |
| `MSCor312 φ` | `msCor312` (Sec2 `ms_cor_3_12`) | Cor. 3.12 |
| `MSCor38 φ lam` | `msCor38` (Sec2 `ms_cor_3_8`) | Cor. 3.8 |
| `MSThm310 φ lam` | `msThm310` (Sec2 `prelim_MS_convex`) | Thm. 3.10(4) |
| `MSErrorEstimate φ lam` | `msErrorEstimate` (Sec2 `prelim_eq_MSerror`) | Thm. 5.9 |

`MSContraction` and `MSUnique` hold as they were stated, for every `φ : X → EReal`.  The
other four were restated with the standing assumptions of the source on `φ`
(`NeverBot φ`; `LowerSemicontinuous φ` for `MSCor312`, `MSThm310`, `MSErrorEstimate`) before
they could be proved; see the project's working notes (not part of this repository), chapter "Muratori–Savaré".

Unconditional forms: `cp_abstract'`, `cp_strong'`, `cp_strong_univ'`,
`cp_strong_of_abstract'`, `MeasureInterface.cp_main'`, `MeasureInterface.cp_weakstrong'`,
`cp_main_HK'`, `cp_main_SHK'`.  They depend on no statement of \cite{MuS20} as a hypothesis;
`cp_main'`, `cp_weakstrong'` and `cp_main_error'` still depend on the measure-level interface
`MeasureInterface`.

In addition: `prelim_MS_error_slope` is an alias of the Section 2 theorem
`prelim_eq_MSslope` (the second estimate `prelim:eq-MSslope` of Theorem `prelim:MS-error`(a)
for exact schemes, \cite[Cor. 5.6]{MuS20}; proved in `Sec2/MS/Error.lean`);
`MeasureInterface.cp_main_slope'` is its instance for the flow of Theorem `cp:main`.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-! ### The five statements -/

/-- **\cite[Thm. 3.5]{MuS20}, `λ`-contraction** (`prelim:eq-contraction`): `MSContraction`
holds for every functional. -/
theorem msContraction (φ : X → EReal) (lam : ℝ) : MSContraction φ lam :=
  fun _ _ hu hv _ _ hs hst => evi_contraction hu hv hs hst.le

/-- **\cite[Thm. 3.5]{MuS20}, uniqueness**: `MSUnique` holds for every functional. -/
theorem msUnique (φ : X → EReal) (lam : ℝ) : MSUnique φ lam := (msContraction φ lam).unique

/-- **\cite[Cor. 3.12]{MuS20}**: `MSCor312` holds. -/
theorem msCor312 (φ : X → EReal) : MSCor312 φ :=
  fun hbot hlsc _ _ _ hconv _ hu => ms_cor_3_12 hbot hlsc hconv hu

/-- **\cite[Cor. 3.8]{MuS20}**: `MSCor38` holds. -/
theorem msCor38 (φ : X → EReal) (lam : ℝ) : MSCor38 φ lam :=
  fun hbot _ _ hcomplete hsol => ms_cor_3_8 hbot hcomplete hsol

/-- **\cite[Thm. 3.10(4)]{MuS20}** (Theorem `prelim:MS-convex`): `MSThm310` holds. -/
theorem msThm310 (φ : X → EReal) (lam : ℝ) : MSThm310 φ lam :=
  fun hbot hlsc _ _ _ hS _ hγ hin => prelim_MS_convex hbot hlsc hS hγ hin

/-- **\cite[Thm. 5.9]{MuS20} with `η = 0`** (Theorem `prelim:MS-error`(a), first estimate
`prelim:eq-MSerror`): `MSErrorEstimate` holds.  Of its hypotheses, `GeodesicSpace X` and
`τ < 1` are not used. -/
theorem msErrorEstimate (φ : X → EReal) (lam : ℝ) : MSErrorEstimate φ lam :=
  fun hbot hlsc _ hlam hw _ hS _ _ hτ _ hsmall hU _ hu₀ _ ht =>
    prelim_eq_MSerror hbot hlsc hlam hw hS subset_closure hτ hsmall hU hu₀ ht

/-! ### Unconditional forms of the theorems of Section 5.5 -/

/-- **Theorem `cp:abstract`**, with no hypothesis from \cite{MuS20}.  There is an `EVI_λ` flow
`S` of `φ` on `closure (dom φ)`; every `EVI_λ` solution starting at a point `x` of
`closure (dom φ)` is `t ↦ S t x`; and for every regular `x₀` all geodesic interpolants of all
exact schemes started at `x₀` converge to `t ↦ S t x₀` uniformly on `[0,T]` as `τ ↓ 0`, with
the rate `√τ`. -/
theorem cp_abstract' [CompleteSpace X] {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X} {κ : ℕ → ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : WeaklyGeodesicallyConvex φ lam)
    (hH : AbstractHyp φ A κ) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      (∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x) ∧
      ∀ x₀ ∈ ⋃ j, A j, ∀ T : ℝ, 0 < T → ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ U : ℕ → X, U 0 = x₀ → IsMMSchemeUpTo φ τ ⌈T / τ⌉₊ U → ∀ w : ℝ → X,
          IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
            dist (w t) (S t x₀) ≤ C * Real.sqrt τ :=
  cp_abstract hbot hlsc hw hH (msCor312 φ) (msCor38 φ lam) (msUnique φ lam)

/-- **Corollary `cp:strong`**, with no hypothesis from \cite{MuS20}: if
`φ : X → (-∞, +∞]` is lower semicontinuous and has an `EVI_λ` flow on `closure (dom φ)`, then
`φ` is `λ`-convex along every geodesic that lies in `closure (dom φ)`. -/
theorem cp_strong' {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (dom φ)) : IsLamConvexAlong φ lam γ :=
  cp_strong hbot hlsc (msThm310 φ lam) hS hγ hin

/-- **Corollary `cp:strong`**, second sentence, with no hypothesis from \cite{MuS20}. -/
theorem cp_strong_univ' {φ : X → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam (closure (dom φ)) S) (hdense : closure (dom φ) = univ) :
    StronglyGeodesicallyConvex φ lam :=
  cp_strong_univ hbot hlsc (msThm310 φ lam) hS hdense

/-- **Corollary `cp:strong` under the assumptions of Theorem `cp:abstract`**, with no
hypothesis from \cite{MuS20}. -/
theorem cp_strong_of_abstract' [CompleteSpace X] {φ : X → EReal} {lam : ℝ} {A : ℕ → Set X}
    {κ : ℕ → ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hH : AbstractHyp φ A κ) {γ : ℝ → X}
    (hγ : IsGeodesic γ) (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (dom φ)) :
    IsLamConvexAlong φ lam γ :=
  cp_strong_of_abstract hbot hlsc hw hH (msCor312 φ) (msCor38 φ lam) (msUnique φ lam)
    (msThm310 φ lam) hγ hin

/-! ### Unconditional forms of the theorems of Section 5.7 -/

namespace MeasureInterface

variable {Y : Type*} [MetricSpace Y] {𝓔 : Y → EReal}

/-- **Theorem `cp:main`**, relative to the measure-level interface only (no hypothesis from
\cite{MuS20}).  Let `𝓔` be weakly geodesically `λ`-convex.

(i) There is an `EVI_λ` flow `S` of `𝓔` on the whole space; every `EVI_λ` solution starting
at `μ₀` is `t ↦ S t μ₀`; and `d(S t μ₀, S t ν₀) ≤ e^{-λt} d(μ₀, ν₀)`.

(ii) For every initial measure `μ₀` with density bounded above and below and finite slope,
exact schemes exist for all small steps, and all geodesic interpolants of all exact schemes
started at `μ₀` converge to `t ↦ S t μ₀` uniformly on `[0,T]`, at the rate `√τ`. -/
theorem cp_main' [CompleteSpace Y] (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : Y) (u : ℝ → Y), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ (μ₀ ν₀ : Y) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀) ∧
      ∀ μ₀ ∈ ⋃ j, I.A j, ∀ T : ℝ, 0 < T →
        (∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ (U : ℕ → Y) (w : ℝ → Y), U 0 = μ₀ ∧
          IsMMSchemeUpTo 𝓔 τ ⌈T / τ⌉₊ U ∧ IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w) ∧
        ∃ C τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∀ U : ℕ → Y, U 0 = μ₀ →
          IsMMSchemeUpTo 𝓔 τ ⌈T / τ⌉₊ U → ∀ w : ℝ → Y,
            IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w → ∀ t ∈ Icc (0 : ℝ) T,
              dist (w t) (S t μ₀) ≤ C * Real.sqrt τ :=
  I.cp_main hw (msCor312 𝓔) (msCor38 𝓔 lam) (msContraction 𝓔 lam)

/-- **Corollary `cp:weakstrong`**: weak and strong geodesic `λ`-convexity coincide, relative
to the measure-level interface only (no hypothesis from \cite{MuS20}). -/
theorem cp_weakstrong' [CompleteSpace Y] (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) : StronglyGeodesicallyConvex 𝓔 lam :=
  I.cp_weakstrong hw (msCor312 𝓔) (msCor38 𝓔 lam) (msContraction 𝓔 lam) (msThm310 𝓔 lam)

end MeasureInterface

/-- **Theorem `cp:main`(ii), the error bound**, relative to the measure-level interface only
(no hypothesis from \cite{MuS20}): the flow of Theorem `cp:main` and every exact scheme `U`
(step `0 < τ < 1`, `12ℓτ ≤ 1`) satisfy `prelim:eq-MSerror` with the constant `-ℓ` and
`u₀ = U⁰`. -/
theorem cp_main_error' {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [GeodesicSpace Y]
    {𝓔 : Y → EReal} (I : MeasureInterface 𝓔) {lam : ℝ} (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧ ∀ (τ : ℝ) (U : ℕ → Y), 0 < τ → τ < 1 →
      12 * ell lam * τ ≤ 1 → IsMMScheme 𝓔 τ U → ∀ t : ℝ, 0 ≤ t →
        dist (S t (U 0)) (piecewiseConstant τ U t)
          ≤ 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
            * Real.exp (6 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ))
            * Real.sqrt ((𝓔 (U 0)).toReal - (moreauYosida 𝓔
                (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)),
                  Real.exp (-ell lam * r)) (U 0)).toReal) :=
  cp_main_error I hw (msCor312 𝓔) (msCor38 𝓔 lam) (msContraction 𝓔 lam)
    (msErrorEstimate 𝓔 (-ell lam))

/-! ### The error estimate with the slope for exact schemes -/

/-- **Theorem `prelim:MS-error`(a), second estimate `prelim:eq-MSslope`**
(\cite[Cor. 5.6]{MuS20} with `η = 0`): let `λ ≤ 0`, let `φ : Y → (-∞, +∞]` be lower
semicontinuous and weakly geodesically `λ`-convex, let `S` be an `EVI_λ` flow in a set
`D ⊇ dom φ`, and let `U` be an exact minimizing movement scheme with step `τ`,
`-12 λ τ ≤ 1`, whose initial point has finite slope.  Then for `u₀ ∈ D`, `t ≥ 0`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + (√(τ t_τ) + t_τ - t) e^{-3λ t_τ} |∂φ|(U⁰)`.

This is the Section 2 theorem `EVIPaper.Sec2.prelim_eq_MSslope` (`Sec2/MS/Error.lean`), with
the slope written as Sec5 `slopeR`; the name is kept for the files that use it. -/
theorem prelim_MS_error_slope {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {D : Set Y} {S : ℝ → Y → Y}
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → Y} (hU : IsMMScheme φ τ U)
    (hfin : metricSlope φ (U 0) < ⊤) {u₀ : Y} (hu₀ : u₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t)
      ≤ Real.exp (-lam * t) * dist u₀ (U 0)
        + (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t))
          * Real.exp (-3 * lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * slopeR φ (U 0) :=
  prelim_eq_MSslope hbot hlsc hlam hw hS hD hτ hsmall hU hfin hu₀ ht

/-- **Theorem `cp:main`(ii), the error bound with the slope**: relative to the measure-level
interface only, the flow of Theorem `cp:main` and every exact scheme `U` with step `τ`,
`12ℓτ ≤ 1`, whose initial measure has finite slope satisfy `prelim:eq-MSslope` with the
constant `-ℓ`. -/
theorem MeasureInterface.cp_main_slope' {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {𝓔 : Y → EReal} (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧ ∀ (τ : ℝ) (U : ℕ → Y), 0 < τ →
      12 * ell lam * τ ≤ 1 → IsMMScheme 𝓔 τ U → metricSlope 𝓔 (U 0) < ⊤ →
      ∀ (μ₀ : Y) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (piecewiseConstant τ U t)
          ≤ Real.exp (ell lam * t) * dist μ₀ (U 0)
            + (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t))
              * Real.exp (3 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * slopeR 𝓔 (U 0) := by
  obtain ⟨S, hS, -, -, -⟩ := I.cp_main' hw
  refine ⟨S, hS, fun τ U hτ hsmall hU hfin μ₀ t ht => ?_⟩
  have hS' : IsEVIFlow 𝓔 (-ell lam) univ S := isEVIFlow_mono_lam hS (neg_ell_le lam)
  have h := prelim_MS_error_slope I.neverBot I.lsc (by linarith [ell_nonneg lam])
    (hw.mono (neg_ell_le lam)) hS' (subset_univ _) hτ (by linarith) hU hfin (mem_univ μ₀) ht
  have e1 : -(-ell lam) * t = ell lam * t := by ring
  have e2 : -3 * -ell lam * ((⌈t / τ⌉₊ : ℝ) * τ) = 3 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ) := by
    ring
  rw [e1, e2] at h
  exact h

/-- **Theorem `cp:main` on `(𝓜(X), HK)`**, relative to the measure-level interface only. -/
theorem cp_main_HK' {M : Type*} [MetricSpace M] [CompleteSpace M] (H : HKSpace M)
    {𝓔 : M → EReal} (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → M → M, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : M) (u : ℝ → M), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      ∀ (μ₀ ν₀ : M) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀ :=
  cp_main_HK H I hw (msCor312 𝓔) (msCor38 𝓔 lam) (msContraction 𝓔 lam)

/-- **Theorem `cp:main` on `(𝓟(X), SHK)`**, relative to the measure-level interface only. -/
theorem cp_main_SHK' {M P : Type*} [MetricSpace M] [MetricSpace P] [CompleteSpace P]
    {H : HKSpace M} (Sph : H.Sphere P) {𝓔 : P → EReal} (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → P → P, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (μ₀ : P) (u : ℝ → P), IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      ∀ (μ₀ ν₀ : P) (t : ℝ), 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀ :=
  cp_main_SHK Sph I hw (msCor312 𝓔) (msCor38 𝓔 lam) (msContraction 𝓔 lam)

end EVIPaper.Sec5
