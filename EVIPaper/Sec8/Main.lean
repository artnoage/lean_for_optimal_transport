module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec3.Powers
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec6.Comparison
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec8.Generation
public import EVIPaper.Sec8.Scheme
public import EVIPaper.Sec8.Powers

/-!
# Section 8.4–8.5: the theorem on sums of powers, relative to interfaces

Paper: `sec-sublevel.tex`, Theorem `sub:powers-compact` = `sub:powers-unbdd`.

Nothing at the level of measures is proved here.  The measure-level facts enter through

* `MeasureInterface 𝓔` (Section 5) for the compact case: density-bounded sets, semiconcavity
  (A1), the maximum principle, recovery;
* `PowerSphere Sph 𝓔M p` for the power energy on the cone over the sphere: the hypotheses of
  Sec3 `tr_powers` (Theorem `tr:powers`), from which (SL) with `λ_c = -p 2^{p+1} c`,
  `g(c) = 2^p c` follows (`PowerSphere.sl`);
* `SubExhaustion φ lamc` for the unbounded case: the flows on the balls, the normalised
  truncation with the estimate `sub:eq-cut`, tightness for bounded, compactly supported data
  (`sub:eq-tight`), and their density in energy.

## Compact case

`sub_invariance`: (A1)–(A3) under (SL) (Sec5 `cp_invariance_of_cset`).
`sub_powers_compact`: Theorem `sub:powers-compact` (i)–(iv) from `sub_abstract` and `sub_mm`.

## Unbounded case: why the Section 6 skeleton does not apply, and what replaces it

Sec6 `Exhaustion φ lam` cannot be instantiated for a sublevel flow, for two reasons.

1. Its field `flow` asks for an `EVI_λ` flow of the restricted functional on all of `XR R`
   with **one** constant `λ`.  Here the constant depends on the energy level, so an `EVI`
   with one constant is available only for the functional restricted to a sublevel
   `{φ ≤ c}`.
2. For the functional restricted to a sublevel, the fields `P_mem`, `trunc_dist`,
   `trunc_energy` fail: the normalised truncation **raises the level** (`sub:eq-cut`:
   `φ(P_R x) ≤ (1 + K_t ε) φ(x)`), so it does not map the sublevel into itself, and the
   energy estimate is multiplicative, not additive with a fixed constant.

`SubExhaustion` therefore keeps the levels explicit: the flows on the balls are sublevel
solutions of the restricted functionals; the truncation estimate is multiplicative; the
comparison of `S^R x` and `S^{R'} x` (Sec6 `hk_comparison_rate`, reused unchanged) is made at
the common level `c_* = (1 + K_t/2) φ(x)` with `K = K_t φ(x)`, `D = φ(x)`; tightness is asked
only for a core of data.  The limit curve satisfies `sub:eq-base` on each level `C ≥ φ(x)`
with the constant `λ_{(1+K_t/2)C}`; data of finite energy are reached by the stability
theorem (`finite_energy_of_core`), and the constant `λ_c` is restored by `restore_constant`
(`exists_sublevelSolution_of_base`).  **No continuity of `c ↦ λ_c` is used** (the paper's
proof uses `λ_{c_R} → λ_c`).
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.Sec6

/-! ### The scheme estimate for a sublevel flow with nonnegative energy -/

section Flow

variable {X : Type*} [MetricSpace X] [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}

/-- **Theorem `sub:powers-compact` (iv), from Theorem `sub:mm`**: for a family `S` with the
properties (i), (iii) of Theorem `sub:abstract` and `φ ≥ 0` (so `m ≥ 0`, `B ≤ c`), every
exact scheme with step `τ ∈ (0,1]`, `12ℓτ ≤ 1`, `ℓ = -λ_c`, `c = φ(ν₀)`, satisfies
`d(S_t ν₀, Ū_τ(t)) ≤ C_{T,ℓ} √c τ^{1/4}` on `[0,T]`, and every geodesic interpolant `w`
satisfies `d(S_t ν₀, w(t)) ≤ C_{T,ℓ} √c τ^{1/4} + √(2τc)`. -/
theorem sub_mm_flow (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hnonneg : ∀ y : X, 0 ≤ φ y) {S : ℝ → X → X}
    (h1 : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S t x))
    (h3 : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    {ν₀ : X} (hν₀ : ν₀ ∈ dom φ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * (-lamc (φ ν₀).toReal) * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U)
    (hU0 : U 0 = ν₀) {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (S t ν₀) (piecewiseConstant τ U t)
        ≤ rateConst T (-lamc (φ ν₀).toReal) * Real.sqrt (φ ν₀).toReal * τ ^ ((1 : ℝ) / 4) ∧
      ∀ w : ℝ → X, IsGeodesicInterpolant τ U w →
        dist (S t ν₀) (w t)
          ≤ rateConst T (-lamc (φ ν₀).toReal) * Real.sqrt (φ ν₀).toReal * τ ^ ((1 : ℝ) / 4)
            + Real.sqrt (2 * τ * (φ ν₀).toReal) := by
  have hbot : NeverBot φ := fun x h => by
    have h0 := hnonneg x
    rw [h] at h0
    exact absurd h0 (not_le.2 EReal.bot_lt_zero)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (φ ν₀).toReal := ⟨_, rfl⟩
  have hc : φ ν₀ = (c : EReal) := by
    rw [hcdef]
    exact (coe_toReal_of_mem_dom hbot hν₀).symm
  rw [← hcdef] at hsmall ⊢
  have hdom : ∀ y ∈ sublevel φ c, y ∈ dom φ := fun y hy => sublevel_subset_dom φ c hy
  have hS0 : ∀ y ∈ sublevel φ c, S 0 y = y := fun y hy => (h1 y (hdom y hy)).1
  have hSsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ y ∈ sublevel φ c, S (s + t) y = S s (S t y) :=
    fun s t hs ht y hy => h3 y (hdom y hy) t s ht hs
  have hSsol : ∀ y ∈ sublevel φ c, IsBaseSolution φ c (lamc c) (fun t : ℝ => S t y) :=
    fun y hy => (h1 y (hdom y hy)).2.isBaseSolution (by
      show φ (S 0 y) ≤ (c : EReal)
      rw [hS0 y hy]
      exact hy)
  have hm : ∀ y ∈ sublevel φ c, ((0 : ℝ) : EReal) ≤ φ y := fun y _ => by
    rw [EReal.coe_zero]
    exact hnonneg y
  have e0 : c - 0 = c := sub_zero c
  constructor
  · have h := sub_mm hbot hlsc hSL hc hS0 hSsemi hSsol hm hτ hτ1 hsmall hU hU0 ht
    rwa [e0] at h
  · intro w hw
    have h := sub_mm_geodesic hbot hlsc hSL hc hS0 hSsemi hSsol hm hτ hτ1 hsmall hU hU0 hw ht
    rwa [e0] at h

end Flow

/-! ### The compact case -/

section Compact

variable {Y : Type*} [MetricSpace Y] {𝓔 : Y → EReal}

/-- **(A1)–(A3) under (SL)** (proof of Theorem `sub:powers-compact`): the sets `A j` of
`cp:eq-Aj` satisfy the hypotheses of Theorem `sub:abstract`.  The slope bound of (A2) is
`cp:eq-incr` on the sublevel `𝒳_{g(c)}`, `c = 𝓔(μ₀)`, with `ℓ = -λ_{g(c)}`. -/
theorem sub_invariance [GeodesicSpace Y] (I : MeasureInterface 𝓔)
    {lamc g : ℝ → ℝ} (hSL : SL 𝓔 lamc g) : AbstractHyp 𝓔 I.A I.κ :=
  I.cp_invariance_of_cset fun x₀ hx₀ =>
    ⟨-lamc (g (𝓔 x₀).toReal), neg_nonneg.2 (hSL.lam_nonpos _), sublevel 𝓔 (g (𝓔 x₀).toReal),
      hSL.isConvexitySet le_rfl (le_of_eq (coe_toReal_of_mem_dom I.neverBot hx₀).symm)⟩

/-- **Theorem `sub:powers-compact` (bounded `Ω`), relative to the measure-level interface.**
Let `𝓔 ≥ 0` on the complete geodesic space `Y` (`= (𝓟(X), SHK)`, `X` compact) satisfy (SL)
with the constants `c ↦ λ_c` (Theorem `tr:powers`), let `I : MeasureInterface 𝓔`, and let
exact steps exist for every `τ > 0` (Lemma `cp:exist`, compactness of `𝓟(X)`).  Then there is
a family `S t` on `dom 𝓔` with:

* (i) `t ↦ S t ν₀` is a sublevel solution with `S 0 ν₀ = ν₀`;
* (ii) `SHK(S_t ν₀, S_t ν₁) ≤ e^{-λ_c t} SHK(ν₀, ν₁)` if `𝓔(ν₀), 𝓔(ν₁) ≤ c`;
* (iii) `S_{t+s} = S_t S_s`; `t ↦ 𝓔(S_t ν₀)` is non-increasing; a continuous curve in
  `{𝓔 ≤ c}` satisfying `sub:eq-EVIpow` for this `c` is a trajectory;
* (iv) for `ν₀ ∈ dom 𝓔`, `c = 𝓔(ν₀)`, `ℓ = -λ_c`, `τ ∈ (0,1]`, `12ℓτ ≤ 1`: exact schemes
  exist, and each satisfies `SHK(S_t ν₀, Ū_τ(t)) ≤ C_{T,ℓ} √c τ^{1/4}` on `[0,T]`, and the
  geodesic interpolants satisfy the same bound up to `√(2τc)`;
* the family is unique. -/
theorem sub_powers_compact [CompleteSpace Y] [GeodesicSpace Y] (I : MeasureInterface 𝓔)
    {lamc g : ℝ → ℝ} (hSL : SL 𝓔 lamc g) (hnonneg : ∀ y : Y, 0 ≤ 𝓔 y)
    (hexist : ∀ τ : ℝ, 0 < τ → ∀ y ∈ dom 𝓔, ∃ y' : Y, IsMMStep 𝓔 τ y y') :
    ∃ S : ℝ → Y → Y,
      (∀ ν₀ ∈ dom 𝓔, S 0 ν₀ = ν₀ ∧ IsSublevelSolution 𝓔 lamc (fun t : ℝ => S t ν₀)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel 𝓔 c, ∀ ν₁ ∈ sublevel 𝓔 c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-lamc c * t) * dist ν₀ ν₁) ∧
      (∀ ν₀ ∈ dom 𝓔, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν₀ = S t (S s ν₀)) ∧
      (∀ ν₀ ∈ dom 𝓔, ∀ a b : ℝ, 0 ≤ a → a ≤ b → 𝓔 (S b ν₀) ≤ 𝓔 (S a ν₀)) ∧
      (∀ c : ℝ, ∀ u : ℝ → Y, IsBaseSolution 𝓔 c (lamc c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ dom 𝓔, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 12 * (-lamc (𝓔 ν₀).toReal) * τ ≤ 1 →
        (∃ U : ℕ → Y, U 0 = ν₀ ∧ IsMMScheme 𝓔 τ U) ∧
        ∀ U : ℕ → Y, IsMMScheme 𝓔 τ U → U 0 = ν₀ → ∀ T t : ℝ, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t)
              ≤ rateConst T (-lamc (𝓔 ν₀).toReal) * Real.sqrt (𝓔 ν₀).toReal
                * τ ^ ((1 : ℝ) / 4) ∧
            ∀ w : ℝ → Y, IsGeodesicInterpolant τ U w →
              dist (S t ν₀) (w t)
                ≤ rateConst T (-lamc (𝓔 ν₀).toReal) * Real.sqrt (𝓔 ν₀).toReal
                    * τ ^ ((1 : ℝ) / 4) + Real.sqrt (2 * τ * (𝓔 ν₀).toReal)) ∧
      (∀ S' : ℝ → Y → Y,
        (∀ x ∈ dom 𝓔, S' 0 x = x ∧ IsSublevelSolution 𝓔 lamc (fun t : ℝ => S' t x)) →
        ∀ x ∈ dom 𝓔, ∀ t : ℝ, 0 ≤ t → S' t x = S t x) := by
  obtain ⟨S, h1, h2, h3, h4, h5, -, h7⟩ :=
    sub_abstract I.neverBot I.lsc hSL (sub_invariance I hSL)
  refine ⟨S, h1, h2, h3, h4, h5, ?_, h7⟩
  intro ν₀ hν₀ τ hτ hτ1 hsmall
  refine ⟨?_, fun U hU hU0 T t ht =>
    sub_mm_flow I.lsc hSL hnonneg h1 h3 hν₀ hτ hτ1 hsmall hU hU0 ht⟩
  refine sub_exists_scheme (c := (𝓔 ν₀).toReal) hτ
    (fun y hy => hexist τ hτ y (sublevel_subset_dom 𝓔 _ hy)) ?_
  exact le_of_eq (coe_toReal_of_mem_dom I.neverBot hν₀).symm

end Compact

/-! ### The power energy on the sphere of an `HKSpace` -/

/-- **The measure-level input of Theorem `tr:powers`** for the energy `𝓔M` on `(𝓜(Ω), HK)`
with `E(c) = ∑ αᵢ c^{pᵢ}`, `p = max pᵢ`: lower semicontinuity (Lemma `prelim:lsc`), `𝓔 ≥ 0`,
strong geodesic `0`-convexity on the cone (\cite[Cor. 7.3]{LMS23}), the dilation bound
`𝓔(mμ) ≤ m^p 𝓔(μ)` for `m ≥ 1` (from `E(az) ≤ a^p E(z)`, Sec8 `powerE_scale`), and the radial
derivative bound `D_r 𝓔 ≤ 2p 𝓔`. -/
structure PowerSphere {M P : Type*} [MetricSpace M] [MetricSpace P] [Nonempty P]
    {H : HKSpace M} (Sph : H.Sphere P) (𝓔M : M → EReal) (p : ℝ) : Prop where
  /-- `p ≥ 0` (in the paper `p > 1`). -/
  p_nonneg : 0 ≤ p
  /-- Lemma `prelim:lsc`. -/
  lsc : LowerSemicontinuous 𝓔M
  /-- `𝓔 ≥ 0`. -/
  nonneg : ∀ μ : M, 0 ≤ 𝓔M μ
  /-- \cite[Cor. 7.3]{LMS23} with Theorem `prelim:LMS`. -/
  convex : StronglyGeodesicallyConvex 𝓔M 0
  /-- `𝓔(mμ) ≤ m^p 𝓔(μ)` for `m ≥ 1`. -/
  dilation : ∀ ν : P, ∀ ρ m : ℝ, 0 < ρ → 1 ≤ m → Sph.toMetricCone.scale ρ ν ∈ dom 𝓔M →
    𝓔M (Sph.toMetricCone.scale (√m * ρ) ν)
      ≤ ((m ^ p * (𝓔M (Sph.toMetricCone.scale ρ ν)).toReal : ℝ) : EReal)
  /-- `D_r 𝓔 ≤ 2p 𝓔`. -/
  radial : ∀ ν : P, Sph.toMetricCone.scale 1 ν ∈ dom 𝓔M →
    radialDeriv Sph.toMetricCone 𝓔M ν
      ≤ ((2 * p * (𝓔M (Sph.toMetricCone.scale 1 ν)).toReal : ℝ) : EReal)

/-- **Theorem `tr:powers` is (SL) on `(𝓟(Ω), SHK)`** with `λ_c = -p 2^{p+1} c`,
`g(c) = 2^p c` (`sub:eq-lam`), relative to `PowerSphere`. -/
theorem PowerSphere.sl {M P : Type*} [MetricSpace M] [MetricSpace P] [Nonempty P]
    {H : HKSpace M} {Sph : H.Sphere P} {𝓔M : M → EReal} {p : ℝ} (h : PowerSphere Sph 𝓔M p) :
    SL (fun ν : P => 𝓔M (Sph.toM ν)) (powerLam p) (powerG p) := by
  have key := sl_of_tr_powers Sph.toMetricCone Sph.baseDiamLeHalfPi h.p_nonneg h.lsc h.nonneg
    h.convex h.dilation h.radial
  have e : (fun ν : P => 𝓔M (Sph.toMetricCone.scale 1 ν)) = fun ν : P => 𝓔M (Sph.toM ν) := by
    funext ν
    rw [HKSpace.Sphere.toMetricCone_scale, H.scale_one]
  rw [e] at key
  exact key

/-! ### The unbounded case: exhaustion with level-dependent constants -/

variable {X : Type*} [MetricSpace X]

/-- **The abstract setting of the proof of Theorem `sub:powers-unbdd` for unbounded `Ω`.**
`φ ≥ 0` is the energy on `𝓟(Ω)`, `XR R = 𝓟(Ω_R)`, `S R` the flow there (Theorem
`sub:powers-compact` on `Ω_R`), `P R` the normalised restriction `P̃_R`, `tail R x` the mass
of `x` outside `B̄_R`, and `core` the bounded, compactly supported densities.  Compared with
Sec6 `Exhaustion`: the flows are sublevel solutions (no single constant), the energy estimate
of the truncation is multiplicative (`sub:eq-cut`: the truncation raises the level), and
tightness is asked for the core only. -/
structure SubExhaustion (φ : X → EReal) (lamc : ℝ → ℝ) where
  /-- `XR R = 𝓟(Ω_R)` as a subset of `𝓟(Ω)`. -/
  XR : ℝ → Set X
  /-- `S R t x = S^R_t x`. -/
  S : ℝ → ℝ → X → X
  /-- The normalised restriction `P̃_R`. -/
  P : ℝ → X → X
  /-- `tail R x = x(Ω ∖ B̄_R)`. -/
  tail : ℝ → X → ℝ
  /-- The bounded, compactly supported data. -/
  core : Set X
  /-- The radius from which `Ω_R` has nonempty interior. -/
  Rmin : ℝ
  /-- The constant in the distance estimate of the truncation (`π/2`). -/
  δ : ℝ
  /-- The constant in the energy estimate of the truncation (`2(2^p - 1)`). -/
  Kt : ℝ
  Kt_nonneg : 0 ≤ Kt
  /-- `𝓔 ≥ 0`. -/
  nonneg : ∀ x : X, 0 ≤ φ x
  /-- `𝓟(Ω_R)` is closed. -/
  closed : ∀ R : ℝ, IsClosed (XR R)
  mono : ∀ R R' : ℝ, R ≤ R' → XR R ⊆ XR R'
  /-- **Theorem `sub:powers-compact` on `Ω_R` and Lemma `prelim:normalise`**: the trajectories
  of `S R` are sublevel solutions of the functional restricted to `XR R`. -/
  flow : ∀ R : ℝ, Rmin ≤ R → ∀ x ∈ XR R ∩ dom φ,
    S R 0 x = x ∧ IsSublevelSolution (restrictTo φ (XR R)) lamc (fun t : ℝ => S R t x)
  P_mem : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, P R x ∈ XR R
  tail_nonneg : ∀ (R : ℝ) (x : X), 0 ≤ tail R x
  tail_tendsto : ∀ x : X, Tendsto (fun R : ℝ => tail R x) atTop (𝓝 0)
  /-- `prelim:eq-truncSHK`. -/
  trunc_dist : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, dist (P R x) x ^ 2 ≤ δ ^ 2 * tail R x
  /-- **`sub:eq-cut`**: `𝓔(P̃_R ν) ≤ (1 + K_t ε) 𝓔(ν)` for a tail mass `ε ≤ ½`. -/
  trunc_energy : ∀ R : ℝ, Rmin ≤ R → ∀ x ∈ dom φ, tail R x ≤ 1 / 2 →
    φ (P R x) ≤ (((1 + Kt * tail R x) * (φ x).toReal : ℝ) : EReal)
  core_dom : core ⊆ dom φ
  /-- The core data are compactly supported. -/
  core_supp : ∀ x ∈ core, ∃ R₀ : ℝ, Rmin ≤ R₀ ∧ x ∈ XR R₀
  /-- **`sub:eq-tight`**: uniform tightness of the flows from a core datum. -/
  tight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ x ∈ core ∩ XR R₀, ∀ T : ℝ, 0 < T →
    ∃ C₁ R₁ : ℝ, 0 ≤ C₁ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
      ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T, tail R (S R' t x) ≤ C₁ / R
  /-- "By normalized truncation and cell averaging choose bounded, compactly supported
  `ν₀^j → ν₀` with `𝓔(ν₀^j) → 𝓔(ν₀)`." -/
  core_recovery : ∀ x ∈ dom φ, ∃ xs : ℕ → X, (∀ m : ℕ, xs m ∈ core) ∧
    Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun m => φ (xs m)) atTop (𝓝 (φ x))

namespace SubExhaustion

variable {φ : X → EReal} {lamc : ℝ → ℝ}

theorem neverBot (E : SubExhaustion φ lamc) : NeverBot φ := fun x h => by
  have h0 := E.nonneg x
  rw [h] at h0
  exact absurd h0 (not_le.2 EReal.bot_lt_zero)

theorem toReal_nonneg (E : SubExhaustion φ lamc) (x : X) : 0 ≤ (φ x).toReal :=
  EReal.toReal_nonneg (E.nonneg x)

/-! #### The trajectories on the balls -/

section Traj

variable (E : SubExhaustion φ lamc) {R : ℝ} (hR : E.Rmin ≤ R) {x : X}
  (hx : x ∈ E.XR R ∩ dom φ)

include hR hx

theorem traj_zero : E.S R 0 x = x := (E.flow R hR x hx).1

/-- The trajectory stays in `XR R` and below the initial energy. -/
theorem traj_mem {t : ℝ} (ht : 0 ≤ t) : E.S R t x ∈ E.XR R ∧ φ (E.S R t x) ≤ φ x := by
  have h : restrictTo φ (E.XR R) (E.S R t x) ≤ restrictTo φ (E.XR R) (E.S R 0 x) :=
    (E.flow R hR x hx).2.energy_le t ht
  rw [E.traj_zero hR hx, restrictTo_of_mem hx.1] at h
  by_cases hm : E.S R t x ∈ E.XR R
  · rw [restrictTo_of_mem hm] at h
    exact ⟨hm, h⟩
  · have e : restrictTo φ (E.XR R) (E.S R t x) = ⊤ := by simp [restrictTo, hm]
    rw [e] at h
    exact absurd (lt_of_le_of_lt h hx.2) (lt_irrefl _)

theorem traj_continuousOn : ContinuousOn (fun r : ℝ => E.S R r x) (Ici (0 : ℝ)) :=
  (E.flow R hR x hx).2.continuousOn

/-- On every level `c ≥ φ(x)` the trajectory satisfies `sub:eq-base` for the restricted
functional with the constant `λ_c`. -/
theorem traj_base {c : ℝ} (hc : φ x ≤ (c : EReal)) :
    IsBaseSolution (restrictTo φ (E.XR R)) c (lamc c) (fun t : ℝ => E.S R t x) :=
  (E.flow R hR x hx).2.isBaseSolution (by
    show restrictTo φ (E.XR R) (E.S R 0 x) ≤ (c : EReal)
    rw [E.traj_zero hR hx, restrictTo_of_mem hx.1]
    exact hc)

/-- The integrated inequality of the trajectory, in terms of `φ`, for observers in `XR R` of
energy at most `c`. -/
theorem traj_evi {c : ℝ} (hc : φ x ≤ (c : EReal)) {w : X} (hwR : w ∈ E.XR R)
    (hwc : φ w ≤ (c : EReal)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    EVIInequality φ (lamc c) (fun r : ℝ => E.S R r x) w s t := by
  have hw : w ∈ sublevel (restrictTo φ (E.XR R)) c := by
    show restrictTo φ (E.XR R) w ≤ (c : EReal)
    rw [restrictTo_of_mem hwR]
    exact hwc
  exact (eviInequality_restrictTo_iff hst.le
    (fun r hr => (E.traj_mem hR hx (hs.trans hr.1)).1) hwR).1
    ((E.traj_base hR hx hc).evi w hw s t hs hst)

/-- The exponential inequality of the trajectory, in terms of `φ`. -/
theorem traj_expEVI (hlsc : LowerSemicontinuous φ) {c : ℝ} (hc : φ x ≤ (c : EReal)) {w : X}
    (hwR : w ∈ E.XR R) (hwc : φ w ≤ (c : EReal)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ExpEVIInequality φ (lamc c) (fun r : ℝ => E.S R r x) w s t := by
  have hw : w ∈ sublevel (restrictTo φ (E.XR R)) c := by
    show restrictTo φ (E.XR R) w ≤ (c : EReal)
    rw [restrictTo_of_mem hwR]
    exact hwc
  have key : 1 / 2 * dist (E.S R t x) w ^ 2
      ≤ 1 / 2 * Real.exp (-lamc c * (t - s)) * dist (E.S R s x) w ^ 2
        + expWeight (lamc c) (t - s) * ((restrictTo φ (E.XR R) w).toReal
          - (restrictTo φ (E.XR R) (E.S R t x)).toReal) :=
    (E.traj_base hR hx hc).expEVI (neverBot_restrictTo E.neverBot _)
      (lowerSemicontinuous_restrictTo hlsc (E.closed R)) hw hs hst
  rw [restrictTo_of_mem hwR, restrictTo_of_mem (E.traj_mem hR hx (hs.trans hst.le)).1] at key
  exact key

/-- The energy is non-increasing along the trajectory. -/
theorem traj_energy_mono (hlsc : LowerSemicontinuous φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (φ (E.S R t x)).toReal ≤ (φ (E.S R s x)).toReal := by
  have h : restrictTo φ (E.XR R) (E.S R t x) ≤ restrictTo φ (E.XR R) (E.S R s x) :=
    (E.flow R hR x hx).2.energy_antitone (neverBot_restrictTo E.neverBot _)
      (lowerSemicontinuous_restrictTo hlsc (E.closed R)) hs hst
  have hms := E.traj_mem hR hx hs
  have hmt := E.traj_mem hR hx (hs.trans hst)
  rw [restrictTo_of_mem hmt.1, restrictTo_of_mem hms.1] at h
  exact EReal.toReal_le_toReal h (E.neverBot _) (ne_of_lt (lt_of_le_of_lt hms.2 hx.2))

end Traj

/-! #### The truncation -/

theorem dist_P_le (E : SubExhaustion φ lamc) {R : ℝ} (hR : E.Rmin ≤ R) (x : X) :
    dist (E.P R x) x ≤ |E.δ| * √(E.tail R x) :=
  dist_le_abs_mul_sqrt (E.tail_nonneg R x) (E.trunc_dist R hR x)

theorem tendsto_P (E : SubExhaustion φ lamc) (x : X) :
    Tendsto (fun R : ℝ => E.P R x) atTop (𝓝 x) :=
  tendsto_of_dist_le_abs_mul_sqrt (E.tail_tendsto x) fun _ hR => E.dist_P_le hR x

/-- The truncation of a point of finite energy with tail mass at most `½` has finite energy,
at most `(1 + K_t ε)` times the energy. -/
theorem P_energy (E : SubExhaustion φ lamc) {R : ℝ} (hR : E.Rmin ≤ R) {x : X}
    (hx : x ∈ dom φ) (ht : E.tail R x ≤ 1 / 2) :
    E.P R x ∈ dom φ ∧ (φ (E.P R x)).toReal ≤ (1 + E.Kt * E.tail R x) * (φ x).toReal := by
  have h := E.trunc_energy R hR x hx ht
  exact ⟨lt_of_le_of_lt h (EReal.coe_lt_top _), toReal_le_of_le_coe E.neverBot h⟩

/-- The truncations recover a point of finite energy in energy. -/
theorem tendsto_energy_P (E : SubExhaustion φ lamc) (hlsc : LowerSemicontinuous φ) {x : X}
    (hx : x ∈ dom φ) :
    Tendsto (fun R : ℝ => (φ (E.P R x)).toReal) atTop (𝓝 (φ x).toReal) := by
  have hhalf : ∀ᶠ R in atTop, E.tail R x ≤ 1 / 2 :=
    (E.tail_tendsto x).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : ((a : ℝ) : EReal) < φ x := by
      rw [← coe_toReal_of_mem_dom E.neverBot hx]
      exact EReal.coe_lt_coe_iff.2 ha
    filter_upwards [(E.tendsto_P x).eventually (hlsc x a ha'), eventually_ge_atTop E.Rmin,
      hhalf] with R hR1 hR2 hR3
    have hd := (E.P_energy hR2 hx hR3).1
    have h1 : ((a : ℝ) : EReal) < (((φ (E.P R x)).toReal : ℝ) : EReal) := by
      rw [coe_toReal_of_mem_dom E.neverBot hd]
      exact hR1
    exact EReal.coe_lt_coe_iff.1 h1
  · intro a ha
    have h1 : Tendsto (fun R : ℝ => (1 + E.Kt * E.tail R x) * (φ x).toReal) atTop
        (𝓝 ((1 + E.Kt * 0) * (φ x).toReal)) :=
      (((E.tail_tendsto x).const_mul E.Kt).const_add 1).mul_const _
    rw [mul_zero, add_zero, one_mul] at h1
    filter_upwards [h1.eventually (gt_mem_nhds ha), eventually_ge_atTop E.Rmin, hhalf]
      with R hR1 hR2 hR3
    exact lt_of_le_of_lt (E.P_energy hR2 hx hR3).2 hR1

/-! #### The Cauchy estimate at a common level -/

/-- **`sub:eq-cauchy`** in the abstract setting: for a core datum `x ∈ XR R₀` and `T > 0`,
`sup_{t ≤ T} d(S^R_t x, S^{R'}_t x) ≤ C₂ R^{-1/6}` for `R' ≥ R ≥ R₂`.  The comparison (Sec6
`hk_comparison_rate`) is made with the constant `λ_{c_*}` of the common level
`c_* = (1 + K_t/2) φ(x)`, with `K = K_t φ(x)` and `D = φ(x)`. -/
theorem cauchy (E : SubExhaustion φ lamc) (hlsc : LowerSemicontinuous φ) {R₀ : ℝ}
    (hR₀ : E.Rmin ≤ R₀) {x : X} (hx : x ∈ E.core ∩ E.XR R₀) {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₂ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₂ ∧ 1 ≤ R₂ ∧ ∀ R R' : ℝ, R₂ ≤ R → R ≤ R' →
      ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t x) (E.S R' t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨C₁, R₁, hC₁, hR₁, hR₁1, htail⟩ := E.tight R₀ hR₀ x hx T hT
  have hxd : x ∈ dom φ := E.core_dom hx.1
  have hKt := E.Kt_nonneg
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = (φ x).toReal := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := by rw [hω]; exact E.toReal_nonneg x
  have hφx : φ x = (ω : EReal) := by
    rw [hω]
    exact (coe_toReal_of_mem_dom E.neverBot hxd).symm
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = (1 + E.Kt / 2) * ω := ⟨_, rfl⟩
  have hωcs : ω ≤ cs := by
    rw [hcs]
    nlinarith
  have hc1 : φ x ≤ (cs : EReal) := by
    rw [hφx]
    exact EReal.coe_le_coe_iff.2 hωcs
  refine ⟨√(compConst T (lamc cs) |E.δ| (E.Kt * ω) * (5 * C₁ + ω)), max R₁ (2 * C₁),
    Real.sqrt_nonneg _, hR₁.trans (le_max_left _ _), hR₁1.trans (le_max_left _ _), ?_⟩
  intro R R' hR hRR' t ht
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR1 : (1 : ℝ) ≤ R := hR₁1.trans hRR₁
  have hRpos : 0 < R := by linarith
  have hε : C₁ / R ≤ 1 / 2 := by
    rw [div_le_iff₀ hRpos]
    have := (le_max_right R₁ (2 * C₁)).trans hR
    linarith
  have hRmin : E.Rmin ≤ R := hR₀.trans (hR₁.trans hRR₁)
  have hRmin' : E.Rmin ≤ R' := hRmin.trans hRR'
  have hxR : x ∈ E.XR R ∩ dom φ := ⟨E.mono R₀ R (hR₁.trans hRR₁) hx.2, hxd⟩
  have hxR' : x ∈ E.XR R' ∩ dom φ := ⟨E.mono R R' hRR' hxR.1, hxd⟩
  have hen : ∀ (R'' : ℝ) (hR'' : E.Rmin ≤ R'') (_ : x ∈ E.XR R'' ∩ dom φ) (r : ℝ), 0 ≤ r →
      0 ≤ (φ (E.S R'' r x)).toReal ∧ (φ (E.S R'' r x)).toReal ≤ 0 + ω :=
    fun R'' hR'' hx'' r hr => by
      refine ⟨E.toReal_nonneg _, ?_⟩
      have h1 := toReal_le_of_le_coe E.neverBot
        ((E.traj_mem hR'' hx'' hr).2.trans (le_of_eq hφx))
      linarith
  refine hk_comparison_rate (φ := φ) (u := fun r => E.S R r x) (v := fun r => E.S R' r x)
    (P := E.P R) (c₀ := 0) (lam := lamc cs) hω0 hR1 hC₁ (mul_nonneg hKt hω0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · show E.S R 0 x = E.S R' 0 x
    rw [E.traj_zero hRmin hxR, E.traj_zero hRmin' hxR']
  · exact fun r hr => hen R hRmin hxR r hr.1
  · exact fun r hr => hen R' hRmin' hxR' r hr.1
  · exact fun s r hs hsr _ => E.traj_energy_mono hRmin' hxR' hlsc hs hsr
  · intro s hs
    have h1 := E.dist_P_le hRmin (E.S R' s x)
    have h2 := htail R R' hRR₁ hRR' s hs
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (abs_nonneg _))
  · intro s hs
    have hm := E.traj_mem hRmin' hxR' hs.1
    have hd : E.S R' s x ∈ dom φ := lt_of_le_of_lt hm.2 hxd
    have h2 := htail R R' hRR₁ hRR' s hs
    have h3 := (E.P_energy hRmin hd (h2.trans hε)).2
    have h4 := hen R' hRmin' hxR' s hs.1
    have ht0 := E.tail_nonneg R (E.S R' s x)
    show (φ (E.P R (E.S R' s x))).toReal ≤ (φ (E.S R' s x)).toReal + E.Kt * ω * (C₁ / R)
    have h5 : E.Kt * E.tail R (E.S R' s x) * (φ (E.S R' s x)).toReal
        ≤ E.Kt * (C₁ / R) * ω :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 hKt) (by linarith [h4.2]) h4.1
        (mul_nonneg hKt (div_nonneg hC₁ hRpos.le))
    nlinarith
  · intro s r hs hsr hrT
    have hm := E.traj_mem hRmin' hxR' hs
    have hd : E.S R' s x ∈ dom φ := lt_of_le_of_lt hm.2 hxd
    have h2 := htail R R' hRR₁ hRR' s ⟨hs, hsr.le.trans hrT⟩
    have h3 := E.P_energy hRmin hd (h2.trans hε)
    have h4 := hen R' hRmin' hxR' s hs
    have hPc : φ (E.P R (E.S R' s x)) ≤ (cs : EReal) := by
      rw [← coe_toReal_of_mem_dom E.neverBot h3.1]
      refine EReal.coe_le_coe_iff.2 (h3.2.trans ?_)
      rw [hcs]
      have h6 : 1 + E.Kt * E.tail R (E.S R' s x) ≤ 1 + E.Kt / 2 := by
        nlinarith [h2.trans hε]
      exact mul_le_mul h6 (by linarith [h4.2]) h4.1 (by linarith)
    exact E.traj_expEVI hRmin hxR hlsc hc1 (E.P_mem R hRmin _) hPc hs hsr
  · intro s r hs hsr _
    have hm := E.traj_mem hRmin hxR (hs.trans hsr.le)
    exact E.traj_expEVI hRmin' hxR' hlsc hc1 (E.mono R R' hRR' hm.1) (hm.2.trans hc1) hs hsr

/-! #### The limit curve for core data -/

/-- **The limit curve** `u(t) = lim_{R→∞} S^R_t x` (along the integers). -/
noncomputable def limitCurve (E : SubExhaustion φ lamc) (x : X) (t : ℝ) : X :=
  have : Nonempty X := ⟨x⟩
  limUnder atTop fun k : ℕ => E.S (k : ℝ) t x

section Limit

variable [CompleteSpace X] (E : SubExhaustion φ lamc) (hlsc : LowerSemicontinuous φ) {R₀ : ℝ}
  (hR₀ : E.Rmin ≤ R₀) {x : X} (hx : x ∈ E.core ∩ E.XR R₀)

include hlsc hR₀ hx

theorem tendsto_limitCurve {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => E.S (k : ℝ) t x) atTop (𝓝 (E.limitCurve x t)) := by
  obtain ⟨C₂, R₁, -, -, -, hc⟩ := E.cauchy hlsc hR₀ hx (by linarith : (0 : ℝ) < t + 1)
  have : Nonempty X := ⟨x⟩
  exact tendsto_limUnder_of_cauchy_rate (F := fun R r => E.S R r x) hc ⟨ht, by linarith⟩

/-- **Theorem `sub:powers-unbdd` (v)** for the limit curve: `d(S^R_t x, u(t)) ≤ C₂ R^{-1/6}`
on `[0,T]` for `R ≥ R₁`. -/
theorem limitCurve_rate {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
      dist (E.S R t x) (E.limitCurve x t) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨C₂, R₁, hC₂, hR₁, hR₁1, hc⟩ := E.cauchy hlsc hR₀ hx hT
  have : Nonempty X := ⟨x⟩
  exact ⟨C₂, R₁, hC₂, hR₁, hR₁1, fun R hR t ht =>
    dist_limUnder_le_of_cauchy_rate (F := fun R r => E.S R r x) hc hR ht⟩

theorem exists_approx {T : ℝ} (hT : 0 < T) (Rw : ℝ) :
    ∃ ρ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k : ℕ, R₀ ≤ ρ k ∧ Rw ≤ ρ k) ∧
      ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, dist (E.S (ρ k) t x) (E.limitCurve x t) ≤ δ k := by
  obtain ⟨C₂, R₁, -, hR₁, -, hc⟩ := E.limitCurve_rate hlsc hR₀ hx hT
  exact exists_approx_of_rate (F := fun R r => E.S R r x) hc hR₁ Rw

theorem limitCurve_zero : E.limitCurve x 0 = x := by
  have hlim := E.tendsto_limitCurve hlsc hR₀ hx le_rfl
  refine tendsto_nhds_unique hlim ?_
  refine tendsto_const_nhds.congr' ?_
  have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop R₀)] with k hk
  exact (E.traj_zero (hR₀.trans hk) ⟨E.mono R₀ k hk hx.2, E.core_dom hx.1⟩).symm

/-- The energy along the limit curve is at most the initial energy. -/
theorem limitCurve_energy {t : ℝ} (ht : 0 ≤ t) : φ (E.limitCurve x t) ≤ φ x := by
  have hxd := E.core_dom hx.1
  have hlim := E.tendsto_limitCurve hlsc hR₀ hx ht
  have h1 : φ (E.limitCurve x t) ≤ (((φ x).toReal : ℝ) : EReal) := by
    refine le_coe_of_tendsto E.neverBot hlsc hlim ?_
    have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (eventually_ge_atTop R₀)] with k hk
    have hxk : x ∈ E.XR k ∩ dom φ := ⟨E.mono R₀ k hk hx.2, hxd⟩
    have hm := E.traj_mem (hR₀.trans hk) hxk ht
    exact ⟨lt_of_le_of_lt hm.2 hxd,
      EReal.toReal_le_toReal hm.2 (E.neverBot _) (ne_of_lt hxd)⟩
  rwa [coe_toReal_of_mem_dom E.neverBot hxd] at h1

theorem limitCurve_continuousOn : ContinuousOn (E.limitCurve x) (Ici 0) := by
  refine continuousOn_Ici_of_forall_Icc fun T hT => ?_
  obtain ⟨ρ, δ, hδ, hρ, hd⟩ := E.exists_approx hlsc hR₀ hx hT R₀
  refine continuousOn_of_uniform_limit (uk := fun k r => E.S (ρ k) r x) (fun k => ?_) hδ hd
  exact (E.traj_continuousOn (hR₀.trans (hρ k).1)
    ⟨E.mono R₀ (ρ k) (hρ k).1 hx.2, E.core_dom hx.1⟩).mono Icc_subset_Ici_self

/-- **The integrated inequality of the limit curve for compactly supported observers** of
energy at most `c`, with the constant `λ_c`, `c ≥ φ(x)` (Fatou's lemma, using `φ ≥ 0`). -/
theorem limitCurve_evi_core {c : ℝ} (hc : φ x ≤ (c : EReal)) {Rw : ℝ} {w : X}
    (hwR : w ∈ E.XR Rw) (hwc : φ w ≤ (c : EReal)) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    EVIInequality φ (lamc c) (E.limitCurve x) w s t := by
  have hbot := E.neverBot
  have hxd := E.core_dom hx.1
  have ht0 : 0 < t := lt_of_le_of_lt hs hst
  obtain ⟨ρ, δ, hδ, hρ, hd⟩ := E.exists_approx hlsc hR₀ hx ht0 Rw
  have hsub : Icc s t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hs
  have hsubI : Icc s t ⊆ Ici (0 : ℝ) := fun r hr => hs.trans hr.1
  have hcu : ContinuousOn (E.limitCurve x) (Icc s t) :=
    (E.limitCurve_continuousOn hlsc hR₀ hx).mono hsubI
  have hmemu : ∀ r ∈ Icc s t, E.limitCurve x r ∈ sublevel φ c := fun r hr =>
    (E.limitCurve_energy hlsc hR₀ hx (hsubI hr)).trans hc
  have hxk : ∀ k : ℕ, x ∈ E.XR (ρ k) ∩ dom φ := fun k =>
    ⟨E.mono R₀ (ρ k) (hρ k).1 hx.2, hxd⟩
  have hRk : ∀ k : ℕ, E.Rmin ≤ ρ k := fun k => hR₀.trans (hρ k).1
  have hmemk : ∀ k : ℕ, ∀ r ∈ Icc s t, E.S (ρ k) r x ∈ sublevel φ c := fun k r hr =>
    (E.traj_mem (hRk k) (hxk k) (hsubI hr)).2.trans hc
  refine eviInequality_of_tendsto_curves hbot hlsc (uk := fun k r => E.S (ρ k) r x) (c₀ := 0)
    hst.le ?_ ?_ hcu ?_ (intervalIntegrable_energy_of_mem hbot hlsc hst.le hcu hmemu) ?_
    (fun r hr => sublevel_subset_dom φ c (hmemu r hr)) ?_ ?_ hδ
    (fun k r hr => hd k r (hsub hr))
  · exact fun k => E.traj_evi (hRk k) (hxk k) hc (E.mono Rw (ρ k) (hρ k).2 hwR) hwc hs hst
  · exact fun k => (E.traj_continuousOn (hRk k) (hxk k)).mono hsubI
  · exact fun k => intervalIntegrable_energy_of_mem hbot hlsc hst.le
      ((E.traj_continuousOn (hRk k) (hxk k)).mono hsubI) (hmemk k)
  · exact fun k r hr => sublevel_subset_dom φ c (hmemk k r hr)
  · intro k r _
    rw [neg_zero]
    exact E.toReal_nonneg _
  · intro r _
    rw [neg_zero]
    exact E.toReal_nonneg _

/-- **The limit curve satisfies `sub:eq-base`** on every level `C ≥ φ(x)`, with the constant
`λ_{(1+K_t/2)C}`: an observer of energy at most `C` is approximated by its truncations, whose
energies are at most `(1 + K_t/2) C`. -/
theorem limitCurve_base {C : ℝ} (hC : φ x ≤ (C : EReal)) :
    IsBaseSolution φ C (lamc ((1 + E.Kt / 2) * C)) (E.limitCurve x) := by
  have hbot := E.neverBot
  have hKt := E.Kt_nonneg
  have hcont := E.limitCurve_continuousOn hlsc hR₀ hx
  have hC0 : 0 ≤ C := EReal.coe_nonneg.1 ((E.nonneg x).trans hC)
  have hCC : C ≤ (1 + E.Kt / 2) * C := by nlinarith
  have hmem : ∀ t : ℝ, 0 ≤ t → E.limitCurve x t ∈ sublevel φ C := fun t ht =>
    (E.limitCurve_energy hlsc hR₀ hx ht).trans hC
  refine ⟨hcont, hmem, fun w hw s t hs hst => ?_⟩
  have hwd : w ∈ dom φ := sublevel_subset_dom φ C hw
  obtain ⟨Rs, hRs⟩ := eventually_atTop.1
    ((E.tail_tendsto w).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => Nat.cast_nonneg k
  have hρ : Tendsto (fun k : ℕ => (k : ℝ) + max E.Rmin Rs) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hcI : ContinuousOn (E.limitCurve x) (Icc s t) := hcont.mono fun r hr => hs.trans hr.1
  refine eviInequality_of_tendsto_observers
    (wk := fun k : ℕ => E.P ((k : ℝ) + max E.Rmin Rs) w) hst.le (fun k => ?_) hcI
    (intervalIntegrable_energy_of_mem hbot hlsc hst.le hcI
      (fun r hr => hmem r (hs.trans hr.1)))
    ((E.tendsto_P w).comp hρ) ((E.tendsto_energy_P hlsc hwd).comp hρ)
  have hRk : E.Rmin ≤ (k : ℝ) + max E.Rmin Rs := by
    linarith [hk0 k, le_max_left E.Rmin Rs]
  have htail : E.tail ((k : ℝ) + max E.Rmin Rs) w ≤ 1 / 2 :=
    hRs _ (by linarith [hk0 k, le_max_right E.Rmin Rs])
  have hP := E.P_energy hRk hwd htail
  have hPc : φ (E.P ((k : ℝ) + max E.Rmin Rs) w) ≤ (((1 + E.Kt / 2) * C : ℝ) : EReal) := by
    rw [← coe_toReal_of_mem_dom hbot hP.1]
    refine EReal.coe_le_coe_iff.2 (hP.2.trans ?_)
    have hw1 : (φ w).toReal ≤ C := toReal_le_of_le_coe hbot hw
    have hw0 := E.toReal_nonneg w
    have h6 : 1 + E.Kt * E.tail ((k : ℝ) + max E.Rmin Rs) w ≤ 1 + E.Kt / 2 := by nlinarith
    exact mul_le_mul h6 hw1 hw0 (by linarith)
  exact E.limitCurve_evi_core hlsc hR₀ hx (hC.trans (EReal.coe_le_coe_iff.2 hCC))
    (E.P_mem _ hRk w) hPc hs hst

end Limit

/-- **Theorem `sub:powers-unbdd` (unbounded `Ω`) in the abstract setting.**  Let `X` be a
complete geodesic metric space, `φ ≥ 0` lower semicontinuous with (SL), and let
`E : SubExhaustion φ lamc`.  Then there is a family of maps `S t` on `dom φ` with the
properties (i)–(iv) of Theorem `sub:abstract`, it is unique, and for a core datum
`x ∈ XR R₀` the flows on the balls converge with the rate
`sup_{t ≤ T} d(S^R_t x, S_t x) ≤ C₂ R^{-1/6}` (`R ≥ R₁`). -/
theorem main [CompleteSpace X] [GeodesicSpace X] (E : SubExhaustion φ lamc)
    (hlsc : LowerSemicontinuous φ) {g : ℝ → ℝ} (hSL : SL φ lamc g) :
    ∃ S : ℝ → X → X,
      (∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S t x)) ∧
      (∀ c : ℝ, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lamc c * t) * dist x y) ∧
      (∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x)) ∧
      (∀ x ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b x) ≤ φ (S a x)) ∧
      (∀ c : ℝ, ∀ u : ℝ → X, IsBaseSolution φ c (lamc c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → X → X,
        (∀ x ∈ dom φ, S' 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S' t x)) →
        ∀ x ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t x = S t x) ∧
      ∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.core ∩ E.XR R₀, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (E.S R t x) (S t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  have hbot := E.neverBot
  have hKt := E.Kt_nonneg
  have hκ : Antitone (fun C : ℝ => lamc ((1 + E.Kt / 2) * C)) := fun a b hab =>
    hSL.lam_antitone (mul_le_mul_of_nonneg_left hab (by linarith))
  have hcore : ∀ x ∈ E.core, ∀ C : ℝ, φ x ≤ (C : EReal) →
      ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (lamc ((1 + E.Kt / 2) * C)) u :=
    fun x hx C hC => by
      obtain ⟨R₀, hR₀, hxR⟩ := E.core_supp x hx
      exact ⟨E.limitCurve x, E.limitCurve_zero hlsc hR₀ ⟨hx, hxR⟩,
        E.limitCurve_base hlsc hR₀ ⟨hx, hxR⟩ hC⟩
  have hfin : ∀ x ∈ dom φ, ∀ C : ℝ, φ x < (C : EReal) →
      ∃ u : ℝ → X, u 0 = x ∧ IsBaseSolution φ C (lamc ((1 + E.Kt / 2) * C)) u :=
    fun x hx C hC =>
      finite_energy_of_core hbot hlsc (κc := fun C => lamc ((1 + E.Kt / 2) * C)) hcore
        E.core_recovery hx hC
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := sub_flow_of_solutions hbot hlsc
    (fun x hx => exists_sublevelSolution_of_base hbot hlsc hSL hκ hfin hx)
  refine ⟨S, h1, h2, h3, h4, h5, h6, ?_⟩
  intro R₀ hR₀ x hx T hT
  have hxd := E.core_dom hx.1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, φ x = (c : EReal) :=
    ⟨(φ x).toReal, (coe_toReal_of_mem_dom hbot hxd).symm⟩
  have hc0 : 0 ≤ c := EReal.coe_nonneg.1 (by rw [← hc]; exact E.nonneg x)
  have hu := E.limitCurve_base hlsc hR₀ hx (le_of_eq hc)
  have hS : IsBaseSolution φ c (lamc c) (fun t : ℝ => S t x) :=
    (h1 x hxd).2.isBaseSolution (by
      show φ (S 0 x) ≤ (c : EReal)
      rw [(h1 x hxd).1]
      exact le_of_eq hc)
  have hB := hS.mono_lam hbot hlsc
    (hSL.lam_antitone (by nlinarith : c ≤ (1 + E.Kt / 2) * c))
  have heq : ∀ t : ℝ, 0 ≤ t → E.limitCurve x t = S t x := fun t ht =>
    hu.eq_of_init hbot hlsc hB
      (by rw [E.limitCurve_zero hlsc hR₀ hx]; exact ((h1 x hxd).1).symm) ht
  obtain ⟨C₂, R₁, hC₂, hR₁, hR₁1, hrate⟩ := E.limitCurve_rate hlsc hR₀ hx hT
  refine ⟨C₂, R₁, hC₂, hR₁, hR₁1, fun R hR t ht => ?_⟩
  rw [← heq t ht.1]
  exact hrate R hR t ht

end SubExhaustion

/-- **Theorem `sub:powers-unbdd` (unbounded `Ω`), relative to `SubExhaustion`**: the flow of
Theorem `SubExhaustion.main`, together with (iv): for `ν₀ ∈ dom 𝓔`, `c = 𝓔(ν₀)`, `ℓ = -λ_c`,
`τ ∈ (0,1]` with `12ℓτ ≤ 1`, every exact scheme started at `ν₀` satisfies
`d(S_t ν₀, Ū_τ(t)) ≤ C_{T,ℓ} √c τ^{1/4}` on `[0,T]` (and the geodesic interpolants up to
`√(2τc)`); and exact schemes exist as soon as the step functional attains its minimum from
every point of `{𝓔 ≤ c}` (Theorem `sub:resolvent`, which needs `2^{p+6} τ c ≤ 1`). -/
theorem sub_powers_unbdd [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal}
    {lamc g : ℝ → ℝ} (E : SubExhaustion φ lamc) (hlsc : LowerSemicontinuous φ)
    (hSL : SL φ lamc g) :
    ∃ S : ℝ → X → X,
      (∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S t x)) ∧
      (∀ c : ℝ, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lamc c * t) * dist x y) ∧
      (∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x)) ∧
      (∀ x ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b x) ≤ φ (S a x)) ∧
      (∀ c : ℝ, ∀ u : ℝ → X, IsBaseSolution φ c (lamc c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ dom φ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 12 * (-lamc (φ ν₀).toReal) * τ ≤ 1 →
        ((∀ y ∈ sublevel φ (φ ν₀).toReal, ∃ y' : X, IsMMStep φ τ y y') →
          ∃ U : ℕ → X, U 0 = ν₀ ∧ IsMMScheme φ τ U) ∧
        ∀ U : ℕ → X, IsMMScheme φ τ U → U 0 = ν₀ → ∀ T t : ℝ, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t)
              ≤ rateConst T (-lamc (φ ν₀).toReal) * Real.sqrt (φ ν₀).toReal
                * τ ^ ((1 : ℝ) / 4) ∧
            ∀ w : ℝ → X, IsGeodesicInterpolant τ U w →
              dist (S t ν₀) (w t)
                ≤ rateConst T (-lamc (φ ν₀).toReal) * Real.sqrt (φ ν₀).toReal
                    * τ ^ ((1 : ℝ) / 4) + Real.sqrt (2 * τ * (φ ν₀).toReal)) ∧
      (∀ S' : ℝ → X → X,
        (∀ x ∈ dom φ, S' 0 x = x ∧ IsSublevelSolution φ lamc (fun t : ℝ => S' t x)) →
        ∀ x ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t x = S t x) ∧
      ∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.core ∩ E.XR R₀, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (E.S R t x) (S t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ := E.main hlsc hSL
  refine ⟨S, h1, h2, h3, h4, h5, ?_, h6, h7⟩
  intro ν₀ hν₀ τ hτ hτ1 hsmall
  refine ⟨fun hmin => sub_exists_scheme hτ hmin
    (le_of_eq (coe_toReal_of_mem_dom E.neverBot hν₀).symm), fun U hU hU0 T t ht =>
    sub_mm_flow hlsc hSL E.nonneg h1 h3 hν₀ hτ hτ1 hsmall hU hU0 ht⟩

end EVIPaper.Sec8
