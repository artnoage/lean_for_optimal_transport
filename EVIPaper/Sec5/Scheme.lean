module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.ErrorIntegral

/-!
# Section 5.4: estimates for the minimizing movement scheme

Paper: `sec-compact.tex`, Section `cp:ss-error`: admissible geodesics, facts (S1), (S2),
Lemma `cp:euler`, Lemma `cp:error`, Proposition `cp:approxEVI`.

The space is a `MetricSpace X` (the slope inequality `cp:euler`(b) for `y` at distance zero
from `x` needs `y = x`).  Functionals are `φ : X → EReal` with `NeverBot φ`, as in Section 2;
convexity is Sec2 `IsLamConvexAlong`, `WeaklyGeodesicallyConvex`; a step of the scheme is Sec2
`IsMMStep`; the slope is Sec2 `metricSlope`.

## Design

* All statements are for a number `ℓ ≥ 0` and a functional that is weakly geodesically
  `(-ℓ)`-convex.  For the paper's `ℓ = -min{λ,0}` (`ell lam`) this follows from weak
  `λ`-convexity (`cp_S1`, `Standing.of_weak`).  `lamHat lam = -2(ℓ+1)`.
* `IsAdmissible φ ℓ γ`: `γ` is a geodesic joining two points of `dom φ` along which `φ` is
  `(-ℓ)`-convex.
* `IsMMSchemeUpTo φ τ N U`: `U 0 ∈ dom φ` and `U (n+1)` is an exact step from `U n` for
  `n < N` ("the scheme exists up to the index `N`").
* `Standing φ ℓ τ N U`: the standing assumptions of the subsection.
* `StandingOn φ K ℓ τ N U`: the same assumptions with the convexity hypothesis **localised to
  a set `K ⊆ dom φ`** (`IsConvexitySet φ ℓ K (U 0)`): `K` contains the sublevel of the
  initial point, any two points of `K` are joined by a geodesic along which `φ` is
  `(-ℓ)`-convex (`WeaklyConvexOn φ (-ℓ) K`), and such geodesics between points of the
  sublevel of the initial point stay in `K`.  All lemmas of the subsection are proved for
  `StandingOn`, with observers in `K`; `Standing` is the case `K = dom φ` (`Standing.toOn`),
  and the lemmas named `Standing.*` are the specialisations.  The localised form is what
  Section 8 (hypothesis (SL), `K = {φ ≤ c̄}`) needs.
* `slopeR φ x = (metricSlope φ x).toReal` (`ς`), `dseq U n = d(U (n-1), U n)` (`d_n`).
* `IsAdmInterp φ ℓ τ N U fwd u`: `fwd n` is an admissible geodesic from `U n` to `U (n+1)`
  for `n < N`, and `u ((n+θ)τ) = fwd n θ` (the admissible geodesic interpolant).
  `IsBackChoice N U back`: `back (n+1)` is a geodesic from `U (n+1)` to `U n`.
  `Dseq fwd back n = Δ²(back n, fwd n)` (`D_n`).
* `schemeError` is the paper's `Er^{τ,κ}` on `[0,T)` (Sec5 `errorFunction`).

## One-step estimates

The one-step estimates of Lemma `cp:euler` that do not involve the angle (`cp_euler_slope_step`,
`cp_euler_slope_on`, `cp_euler_energy_on`, `StandingOn.cp_euler_d1/d2/d3`) and the real forms
of minimality, convexity and the slope are **derived from `Sec2/MS/Apriori.lean`**
(\cite[Lemma 5.3]{MuS20} with `η = 0`, stated there for convexity along one geodesic), with
`λ = -ℓ`; they are not proved again here.  Only `cp_euler_dir` (a), which needs the first
variation of Section 5.3, is proved in this file.

## Results

* `cp_S1`, `IsAdmissible.reverse`, `IsAdmissible.restrict` — (S1), (S2).
* `cp_euler_dir` (a), `cp_euler_slope` (b), `cp_euler_energy` (c), `cp_euler_slope_step`,
  `Standing.cp_euler_d1/d2/d3` (d), `Standing.cp_eq_incr_slope`, `Standing.cp_eq_incr_dist`
  (`cp:eq-incr`).
* `Standing.cp_eq_telescope` (`cp:eq-telescope`), `Standing.cp_error` (`cp:eq-error`, both
  the plain and the weighted integral).
* `Standing.cp_eq_phiu` (`cp:eq-phiu`), `Standing.cp_approxEVI_cell` (the approximate EVI in
  integrated form on a cell, with the node energy), `Standing.cp_approxEVI` (Proposition
  `cp:approxEVI` with the upper right Dini derivative, at every `t ∈ [0,T)`).
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

/-! ### The constants `ℓ` and `λ̂` -/

/-- `ℓ = -min{λ,0} ≥ 0`. -/
noncomputable def ell (lam : ℝ) : ℝ := -min lam 0

theorem ell_nonneg (lam : ℝ) : 0 ≤ ell lam := by
  unfold ell
  linarith [min_le_right lam 0]

theorem neg_ell_le (lam : ℝ) : -ell lam ≤ lam := by
  unfold ell
  rw [neg_neg]
  exact min_le_left _ _

/-- `λ̂ = -2(ℓ+1)`. -/
noncomputable def lamHat (lam : ℝ) : ℝ := -2 * (ell lam + 1)

theorem lamHat_lt (lam : ℝ) : lamHat lam < lam := by
  unfold lamHat
  linarith [ell_nonneg lam, neg_ell_le lam]

theorem lamHat_neg (lam : ℝ) : lamHat lam < 0 := by
  unfold lamHat
  linarith [ell_nonneg lam]

/-! ### Admissible geodesics, (S1) and (S2) -/

/-- An **admissible geodesic**: a geodesic joining two points of `dom φ` along which `φ` is
`(-ℓ)`-convex. -/
def IsAdmissible (φ : X → EReal) (ℓ : ℝ) (γ : ℝ → X) : Prop :=
  IsGeodesic γ ∧ γ 0 ∈ dom φ ∧ γ 1 ∈ dom φ ∧ IsLamConvexAlong φ (-ℓ) γ

/-- **(S1)**: any two points of `dom φ` are joined by an admissible geodesic. -/
theorem cp_S1 {φ : X → EReal} {lam ℓ : ℝ} (hw : WeaklyGeodesicallyConvex φ lam)
    (hl : -ℓ ≤ lam) {x y : X} (hx : x ∈ dom φ) (hy : y ∈ dom φ) :
    ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧ IsAdmissible φ ℓ γ := by
  obtain ⟨γ, hγ, hc⟩ := hw x hx y hy
  exact ⟨γ, hγ, hγ.1, by rw [hγ.2.1]; exact hx, by rw [hγ.2.2]; exact hy, hc.mono hl⟩

namespace IsAdmissible

variable {φ : X → EReal} {ℓ : ℝ} {γ : ℝ → X}

theorem mem_dom (h : IsAdmissible φ ℓ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ dom φ :=
  h.2.2.2.mem_dom h.2.1 h.2.2.1 ht

/-- **(S2)**, reversal. -/
theorem reverse (h : IsAdmissible φ ℓ γ) : IsAdmissible φ ℓ (fun t : ℝ => γ (1 - t)) := by
  refine ⟨h.1.reverse, ?_, ?_, h.2.2.2.reverse⟩
  · show γ (1 - 0) ∈ dom φ
    rw [sub_zero]
    exact h.2.2.1
  · show γ (1 - 1) ∈ dom φ
    rw [sub_self]
    exact h.2.1

/-- **(S2)**, restriction to a subinterval, reparametrised on `[0,1]`. -/
theorem restrict (h : IsAdmissible φ ℓ γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IsAdmissible φ ℓ (fun u : ℝ => γ (a + u * (b - a))) := by
  refine ⟨h.1.reparam ha hb, ?_, ?_, h.2.2.2.reparam h.1 ha hb⟩
  · show γ (a + 0 * (b - a)) ∈ dom φ
    exact h.mem_dom (affine_mem_unit ha hb zero_mem_unit)
  · show γ (a + 1 * (b - a)) ∈ dom φ
    exact h.mem_dom (affine_mem_unit ha hb one_mem_unit)

/-- The convexity inequality along an admissible geodesic, in real numbers:
`φ(γ θ) ≤ (1-θ) φ(γ 0) + θ φ(γ 1) + (ℓ/2) θ(1-θ) d²`. -/
theorem toReal_le (h : IsAdmissible φ ℓ γ) (hbot : NeverBot φ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (φ (γ θ)).toReal ≤ (1 - θ) * (φ (γ 0)).toReal + θ * (φ (γ 1)).toReal
      + ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2 := by
  have hR := IsLamConvexAlong.toReal_le h.2.2.2 hbot h.2.1 h.2.2.1 hθ
  have e : -ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2
      = -(ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2) := by ring
  linarith

end IsAdmissible

/-! ### Convexity localised to a set -/

/-- **Weak `λ`-convexity between the points of `K`**: any two points of `K` are joined by at
least one geodesic along which `φ` is `λ`-convex.  For `K = dom φ` this is Sec2
`WeaklyGeodesicallyConvex φ lam` (by definition). -/
def WeaklyConvexOn (φ : X → EReal) (lam : ℝ) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧ IsLamConvexAlong φ lam γ

theorem weaklyConvexOn_dom {φ : X → EReal} {lam : ℝ} :
    WeaklyConvexOn φ lam (dom φ) ↔ WeaklyGeodesicallyConvex φ lam := Iff.rfl

theorem WeaklyConvexOn.mono {φ : X → EReal} {lam lam' : ℝ} {K K' : Set X}
    (h : WeaklyConvexOn φ lam K) (hle : lam' ≤ lam) (hK : K' ⊆ K) :
    WeaklyConvexOn φ lam' K' := fun x hx y hy => by
  obtain ⟨γ, hγ, hc⟩ := h x (hK hx) y (hK hy)
  exact ⟨γ, hγ, hc.mono hle⟩

/-- **A convexity set for the scheme started at `x₀`.**  `K ⊆ dom φ` contains the sublevel
`{φ ≤ φ(x₀)}` (hence all nodes of a scheme started at `x₀`), any two points of `K` are joined
by a geodesic along which `φ` is `(-ℓ)`-convex, and every `(-ℓ)`-convex geodesic between two
points of `{φ ≤ φ(x₀)}` stays in `K` (hence the admissible interpolants stay in `K`).

These are exactly the uses of convexity in Lemmas `cp:euler`–`cp:error`, Proposition
`cp:approxEVI` and Steps 1–2 of Theorem `cp:abstract`: between consecutive nodes, between a
node and an observer (observers are taken in `K`), and between the initial point and a point
of an interpolant or of the limit curve. -/
structure IsConvexitySet (φ : X → EReal) (ℓ : ℝ) (K : Set X) (x₀ : X) : Prop where
  /-- `K ⊆ dom φ`. -/
  subset_dom : K ⊆ dom φ
  /-- `K` contains the sublevel of `x₀`. -/
  sub : ∀ y : X, φ y ≤ φ x₀ → y ∈ K
  /-- Weak `(-ℓ)`-convexity between the points of `K`. -/
  weak : WeaklyConvexOn φ (-ℓ) K
  /-- `(-ℓ)`-convex geodesics between points of the sublevel of `x₀` stay in `K`. -/
  geod : ∀ γ : ℝ → X, IsGeodesic γ → φ (γ 0) ≤ φ x₀ → φ (γ 1) ≤ φ x₀ →
    IsLamConvexAlong φ (-ℓ) γ → ∀ θ ∈ Icc (0 : ℝ) 1, γ θ ∈ K

/-- `dom φ` is a convexity set for a weakly geodesically `(-ℓ)`-convex functional. -/
theorem isConvexitySet_dom {φ : X → EReal} {ℓ : ℝ} (hw : WeaklyGeodesicallyConvex φ (-ℓ))
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) : IsConvexitySet φ ℓ (dom φ) x₀ :=
  ⟨Subset.rfl, fun _ hy => lt_of_le_of_lt hy hx₀, hw,
    fun _ _ h0 h1 hc _ hθ => hc.mem_dom (lt_of_le_of_lt h0 hx₀) (lt_of_le_of_lt h1 hx₀) hθ⟩

/-! ### Real forms of minimality and of the slope -/

/-- Minimality of a step, in real numbers, against a competitor of finite energy (Sec2
`IsMMStep.toReal_le`). -/
theorem mmStep_toReal_le {φ : X → EReal} {τ : ℝ} {U V W : X} (h : IsMMStep φ τ U V)
    (hbot : NeverBot φ) (hV : V ∈ dom φ) (hW : W ∈ dom φ) :
    (φ V).toReal + dist U V ^ 2 / (2 * τ) ≤ (φ W).toReal + dist U W ^ 2 / (2 * τ) :=
  IsMMStep.toReal_le h hbot hV hW

/-- The metric slope as a real number (`ς`); meaningful when `metricSlope φ x < ⊤`. -/
noncomputable def slopeR (φ : X → EReal) (x : X) : ℝ := (metricSlope φ x).toReal

theorem slopeR_nonneg (φ : X → EReal) (x : X) : 0 ≤ slopeR φ x :=
  EReal.toReal_nonneg (metricSlope_nonneg φ x)

theorem coe_slopeR {φ : X → EReal} {x : X} (hfin : metricSlope φ x < ⊤) :
    (slopeR φ x : EReal) = metricSlope φ x :=
  EReal.coe_toReal hfin.ne (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ x)).ne'

/-- A lower bound for the slope along a geodesic emanating from `x` (Sec2
`le_metricSlope_of_geodesic`). -/
theorem le_metricSlope_of_curve {φ : X → EReal} (hbot : NeverBot φ) {x : X} (hx : x ∈ dom φ)
    {γ : ℝ → X} (hγ : IsGeodesic γ) (h0 : γ 0 = x) (hpos : 0 < dist (γ 0) (γ 1)) {c : ℝ}
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ dom φ ∧
      c * (s * dist (γ 0) (γ 1)) ≤ (φ x).toReal - (φ (γ s)).toReal) :
    (c : EReal) ≤ metricSlope φ x :=
  le_metricSlope_of_geodesic hbot hx hγ h0 hpos h

/-- An upper bound for the slope from an eventual bound on the difference quotients (Sec2
`metricSlope_le_of_eventually_le`). -/
theorem metricSlope_le_of_eventually {φ : X → EReal} (hbot : NeverBot φ) {x : X}
    (hx : x ∈ dom φ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[≠] x, z ∈ dom φ →
      (φ x).toReal - (φ z).toReal ≤ (S + ε) * dist x z) :
    metricSlope φ x ≤ (S : EReal) :=
  metricSlope_le_of_eventually_le hbot hx hS h

/-! ### Lemma `cp:euler`, one step -/

/-- **Lemma `cp:euler`(a)**, `cp:eq-dir`: the Euler–Lagrange inequality in the direction of
`v`.  `x'` is an exact step from `x`, `γ_b` any geodesic from `x'` back to `x`, and `γ_v` an
admissible geodesic from `x'` to `v ∈ dom φ`.  Then
`(1/τ) ⟨γ_b, γ_v⟩_up - (ℓ/2) d²(x', v) + φ(x') ≤ φ(v)`. -/
theorem cp_euler_dir {φ : X → EReal} {ℓ τ : ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hτ : 0 < τ)
    {x x' v : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) {γb γv : ℝ → X}
    (hb : IsGeodesicBetween γb x' x) (hγv : IsGeodesicBetween γv x' v)
    (hadm : IsAdmissible φ ℓ γv) :
    1 / τ * upProd γb γv - ℓ / 2 * dist x' v ^ 2 + (φ x').toReal ≤ (φ v).toReal := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  have hd : dist (γv 0) (γv 1) = dist x' v := hγv.dist_endpoints
  have hηb : IsGeodesicBetween γb (γv 0) x := by rw [hγv.2.1]; exact hb
  have key : ∀ ε : ℝ, 0 < ε →
      1 / τ * upProd γb γv - ℓ / 2 * dist x' v ^ 2 + (φ x').toReal ≤ (φ v).toReal + ε := by
    intro ε hε
    have hfv := cp_firstvar_eventually hγv.1 hηb (mul_pos hτ hε)
    obtain ⟨s, hq, hs⟩ := (hfv.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hs0 : 0 < s := hs.1
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hsd := hadm.mem_dom hs'
    have hmin := mmStep_toReal_le hstep hbot hx' hsd
    have hle := hadm.toReal_le hbot hs'
    rw [hd, hγv.2.1, hγv.2.2] at hle
    rw [hγv.2.1, upProd_comm γv γb, div_le_iff₀ (by positivity)] at hq
    rw [dist_comm x (γv s), dist_comm x x'] at hmin
    have hr2 : 0 ≤ dist x' v ^ 2 := sq_nonneg _
    -- from minimality: `φ x' - φ (γv s) ≤ (d²(γv s, x) - d²(x', x)) / (2τ)`
    have h1 : (φ x').toReal - (φ (γv s)).toReal
        ≤ (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ) := by
      have e : dist (γv s) x ^ 2 / (2 * τ) - dist x' x ^ 2 / (2 * τ)
          = (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ) := by ring
      linarith
    have h2 : (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ)
        ≤ (-upProd γb γv + τ * ε) * (2 * s) / (2 * τ) :=
      div_le_div_of_nonneg_right hq (by positivity)
    have e2 : (-upProd γb γv + τ * ε) * (2 * s) / (2 * τ)
        = s * (-(1 / τ * upProd γb γv) + ε) := by
      field_simp
    rw [e2] at h2
    generalize 1 / τ * upProd γb γv = A at *
    generalize (φ x').toReal = a' at *
    generalize (φ (γv s)).toReal = b at *
    generalize (φ v).toReal = w at *
    generalize dist x' v ^ 2 = r2 at *
    have h3 : s * (A - ℓ / 2 * (1 - s) * r2 + a' - w - ε) ≤ 0 := by nlinarith
    have h4 : A - ℓ / 2 * (1 - s) * r2 + a' - w - ε ≤ 0 := by
      by_contra hcon
      have := mul_pos hs0 (not_le.1 hcon)
      linarith
    have h5 : 0 ≤ ℓ / 2 * s * r2 := by positivity
    nlinarith
  exact le_of_forall_pos_le_add key

/-- **Lemma `cp:euler`(b)**: for `x ∈ dom |∂φ|` and `y ∈ dom φ`,
`φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) + (ℓ/2) d²(x,y)`.  (For `φ(y) = +∞` there is nothing to
prove.)  Stated for `x, y` in a set `K ⊆ dom φ` between whose points `φ` is weakly
`(-ℓ)`-convex; only one `(-ℓ)`-convex geodesic from `x` to `y` is used. -/
theorem cp_euler_slope_on {φ : X → EReal} {K : Set X} {ℓ : ℝ} (hbot : NeverBot φ)
    (hℓ : 0 ≤ ℓ) (hK : K ⊆ dom φ) (hw : WeaklyConvexOn φ (-ℓ) K) {x y : X} (hxK : x ∈ K)
    (hfin : metricSlope φ x < ⊤) (hyK : y ∈ K) :
    (φ x).toReal - (φ y).toReal ≤ slopeR φ x * dist x y + ℓ / 2 * dist x y ^ 2 := by
  obtain ⟨γ, hγ, hc⟩ := hw x hxK y hyK
  have h := ms_slope_inequality_along hbot (by linarith : -ℓ ≤ 0) (hK hxK) hfin (hK hyK) hγ hc
  have e : (metricSlope φ x).toReal * dist x y - -ℓ / 2 * dist x y ^ 2
      = slopeR φ x * dist x y + ℓ / 2 * dist x y ^ 2 := by
    unfold slopeR
    ring
  rw [e] at h
  exact h

/-- **Lemma `cp:euler`(b)** for a weakly geodesically `(-ℓ)`-convex functional (the case
`K = dom φ` of `cp_euler_slope_on`). -/
theorem cp_euler_slope {φ : X → EReal} {ℓ : ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hw : WeaklyGeodesicallyConvex φ (-ℓ)) {x y : X} (hx : x ∈ dom φ)
    (hfin : metricSlope φ x < ⊤) (hy : y ∈ dom φ) :
    (φ x).toReal - (φ y).toReal ≤ slopeR φ x * dist x y + ℓ / 2 * dist x y ^ 2 :=
  cp_euler_slope_on hbot hℓ Subset.rfl hw hx hfin hy

/-- **Lemma `cp:euler`(c)**: `φ(x) - φ(x') ≥ (1/τ - ℓ/2) d²(x, x')` for an exact step `x'`
from `x`, when `x` and `x'` lie in a set `K ⊆ dom φ` between whose points `φ` is weakly
`(-ℓ)`-convex. -/
theorem cp_euler_energy_on {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} (hbot : NeverBot φ)
    (hK : K ⊆ dom φ) (hw : WeaklyConvexOn φ (-ℓ) K) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hxK : x ∈ K) (hx'K : x' ∈ K) :
    (1 / τ - ℓ / 2) * dist x x' ^ 2 ≤ (φ x).toReal - (φ x').toReal := by
  obtain ⟨γ, hγ, hc⟩ := hw x' hx'K x hxK
  have h := ms_step_energy_along hbot hτ hstep (hK hxK) hγ hc
  have hτ1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  have e : (1 + -ℓ * τ / 2) * (dist x x' ^ 2 / τ) = (1 / τ - ℓ / 2) * dist x x' ^ 2 := by
    linear_combination (-(ℓ / 2 * dist x x' ^ 2)) * hτ1
  rw [e] at h
  exact h

/-- **Lemma `cp:euler`(c)** for a weakly geodesically `(-ℓ)`-convex functional (the case
`K = dom φ` of `cp_euler_energy_on`). -/
theorem cp_euler_energy {φ : X → EReal} {ℓ τ : ℝ} (hbot : NeverBot φ)
    (hw : WeaklyGeodesicallyConvex φ (-ℓ)) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) :
    (1 / τ - ℓ / 2) * dist x x' ^ 2 ≤ (φ x).toReal - (φ x').toReal :=
  cp_euler_energy_on hbot Subset.rfl hw hτ hstep hx (hstep.mem_dom hτ hx)

/-- **Lemma `cp:euler`(d), first inequality**: `|∂φ|(x') ≤ d(x, x')/τ` after an exact step.
No convexity is used; in particular the slope is finite after one step. -/
theorem cp_euler_slope_step {φ : X → EReal} {τ : ℝ} (hbot : NeverBot φ) (hτ : 0 < τ)
    {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) :
    metricSlope φ x' ≤ ((dist x x' / τ : ℝ) : EReal) :=
  ms_step_slope_le hbot hτ hstep hx

/-! ### Schemes up to an index and the standing assumptions -/

/-- **An exact scheme up to the index `N`**: `U 0 ∈ dom φ` and `U (n+1)` is an exact step
from `U n` for every `n < N` ("the scheme exists up to the index `N`", Lemma `cp:error`). -/
structure IsMMSchemeUpTo (φ : X → EReal) (τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  /-- `U 0 ∈ dom φ`. -/
  init_mem_dom : U 0 ∈ dom φ
  /-- The first `N` steps are exact. -/
  step : ∀ n : ℕ, n < N → IsMMStep φ τ (U n) (U (n + 1))

/-- A Sec2 scheme is a scheme up to every index. -/
theorem isMMSchemeUpTo_of_scheme {φ : X → EReal} {τ : ℝ} {U : ℕ → X} (h : IsMMScheme φ τ U)
    (N : ℕ) : IsMMSchemeUpTo φ τ N U :=
  ⟨h.init_mem_dom, fun n _ => h.step n⟩

namespace IsMMSchemeUpTo

variable {φ : X → EReal} {τ : ℝ} {N M : ℕ} {U : ℕ → X}

theorem mono (h : IsMMSchemeUpTo φ τ N U) (hM : M ≤ N) : IsMMSchemeUpTo φ τ M U :=
  ⟨h.init_mem_dom, fun n hn => h.step n (lt_of_lt_of_le hn hM)⟩

theorem mem_dom (h : IsMMSchemeUpTo φ τ N U) (hτ : 0 < τ) :
    ∀ n : ℕ, n ≤ N → U n ∈ dom φ := by
  intro n
  induction n with
  | zero => exact fun _ => h.init_mem_dom
  | succ n ih => exact fun hn => (h.step n hn).mem_dom hτ (ih (Nat.le_of_succ_le hn))

theorem energy_le_init (h : IsMMSchemeUpTo φ τ N U) (hτ : 0 < τ) :
    ∀ n : ℕ, n ≤ N → φ (U n) ≤ φ (U 0) := by
  intro n
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih =>
    exact fun hn => ((h.step n hn).energy_le hτ).trans (ih (Nat.le_of_succ_le hn))

end IsMMSchemeUpTo

/-- **The standing assumptions of Section `cp:ss-error` with the convexity hypothesis
localised to a set `K`**, for a number `ℓ ≥ 0`: `φ : X → (-∞,∞]`, `K` is a convexity set for
the initial point `U 0` (`IsConvexitySet`), `0 < τ ≤ 1`, `ℓτ ≤ ½`, the points `U 0, …, U N`
form an exact scheme, and `|∂φ|(U 0) < ∞`.  For `K = dom φ` these are the standing assumptions
of the paper (`Standing`, `Standing.toOn`). -/
structure StandingOn (φ : X → EReal) (K : Set X) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `ℓ ≥ 0`. -/
  ell_nonneg : 0 ≤ ℓ
  /-- `K` is a convexity set for the initial point. -/
  cset : IsConvexitySet φ ℓ K (U 0)
  /-- `τ > 0`. -/
  tau_pos : 0 < τ
  /-- `τ ≤ 1`. -/
  tau_le_one : τ ≤ 1
  /-- `ℓτ ≤ ½`. -/
  small : ℓ * τ ≤ 1 / 2
  /-- The scheme. -/
  scheme : IsMMSchemeUpTo φ τ N U
  /-- Finite initial slope. -/
  slope_fin : metricSlope φ (U 0) < ⊤

/-- **The standing assumptions of Section `cp:ss-error`**, for a number `ℓ ≥ 0`:
`φ : X → (-∞,∞]` is weakly geodesically `(-ℓ)`-convex, `0 < τ ≤ 1`, `ℓτ ≤ ½`, the points
`U 0, …, U N` form an exact scheme, and `|∂φ|(U 0) < ∞`. -/
structure Standing (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `ℓ ≥ 0`. -/
  ell_nonneg : 0 ≤ ℓ
  /-- Weak geodesic `(-ℓ)`-convexity: (S1). -/
  weak : WeaklyGeodesicallyConvex φ (-ℓ)
  /-- `τ > 0`. -/
  tau_pos : 0 < τ
  /-- `τ ≤ 1`. -/
  tau_le_one : τ ≤ 1
  /-- `ℓτ ≤ ½`. -/
  small : ℓ * τ ≤ 1 / 2
  /-- The scheme. -/
  scheme : IsMMSchemeUpTo φ τ N U
  /-- Finite initial slope. -/
  slope_fin : metricSlope φ (U 0) < ⊤

/-- The standing assumptions for the paper's `ℓ = -min{λ,0}` from weak `λ`-convexity. -/
theorem Standing.of_weak {φ : X → EReal} {lam τ : ℝ} {N : ℕ} {U : ℕ → X} (hbot : NeverBot φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : ell lam * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U)
    (hfin : metricSlope φ (U 0) < ⊤) : Standing φ (ell lam) τ N U :=
  ⟨hbot, _root_.EVIPaper.Sec5.ell_nonneg lam, hw.mono (neg_ell_le lam), hτ, hτ1, hsmall, hsch,
    hfin⟩

/-- The paper's standing assumptions are the localised ones with `K = dom φ`. -/
theorem Standing.toOn {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} (h : Standing φ ℓ τ N U) :
    StandingOn φ (dom φ) ℓ τ N U :=
  ⟨h.neverBot, h.ell_nonneg, isConvexitySet_dom h.weak h.scheme.init_mem_dom, h.tau_pos,
    h.tau_le_one, h.small, h.scheme, h.slope_fin⟩

/-- `d_n = d(U (n-1), U n)`. -/
noncomputable def dseq (U : ℕ → X) (n : ℕ) : ℝ := dist (U (n - 1)) (U n)

theorem dseq_succ (U : ℕ → X) (n : ℕ) : dseq U (n + 1) = dist (U n) (U (n + 1)) := by
  simp [dseq]

theorem dseq_one (U : ℕ → X) : dseq U 1 = dist (U 0) (U 1) := by
  simp [dseq]

namespace StandingOn

variable {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}

theorem mono {M : ℕ} (h : StandingOn φ K ℓ τ N U) (hM : M ≤ N) : StandingOn φ K ℓ τ M U :=
  ⟨h.neverBot, h.ell_nonneg, h.cset, h.tau_pos, h.tau_le_one, h.small, h.scheme.mono hM,
    h.slope_fin⟩

theorem half_le (h : StandingOn φ K ℓ τ N U) : 1 / 2 ≤ 1 - ℓ * τ := by linarith [h.small]

theorem mem_dom (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ dom φ :=
  h.scheme.mem_dom h.tau_pos n hn

/-- The nodes lie in the convexity set. -/
theorem mem (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ K :=
  h.cset.sub _ (h.scheme.energy_le_init h.tau_pos n hn)

/-- After the first step all slopes are finite. -/
theorem slope_fin_all (h : StandingOn φ K ℓ τ N U) : ∀ n : ℕ, n ≤ N → metricSlope φ (U n) < ⊤ := by
  intro n
  cases n with
  | zero => exact fun _ => h.slope_fin
  | succ n =>
    exact fun hn => lt_of_le_of_lt (cp_euler_slope_step h.neverBot h.tau_pos
      (h.scheme.step n hn) (h.mem_dom (Nat.le_of_succ_le hn))) (EReal.coe_lt_top _)

/-- **Lemma `cp:euler`(c)** along the scheme. -/
theorem cp_euler_c (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal :=
  cp_euler_energy_on h.neverBot h.cset.subset_dom h.cset.weak h.tau_pos (h.scheme.step n hn)
    (h.mem hn.le) (h.mem hn)

/-- The energy does not increase along the scheme (real form). -/
theorem energy_step_le (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    (φ (U (n + 1))).toReal ≤ (φ (U n)).toReal :=
  EReal.toReal_le_toReal ((h.scheme.step n hn).energy_le h.tau_pos) (h.neverBot _)
    (ne_of_lt (h.mem_dom hn.le))

/-- **Lemma `cp:euler`(d)**, first inequality: `ς_{n+1} ≤ d_{n+1}/τ`. -/
theorem cp_euler_d1 (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    slopeR φ (U (n + 1)) ≤ dist (U n) (U (n + 1)) / τ :=
  ms_step_slope_toReal_le h.neverBot h.tau_pos (h.scheme.step n hn) (h.mem_dom hn.le)

/-- **Lemma `cp:euler`(d)**, second inequality: `(1-ℓτ) d_{n+1}/τ ≤ ς_n`. -/
theorem cp_euler_d2 (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.cset.weak (U n) (h.mem hn.le) (U (n + 1)) (h.mem (Nat.succ_le_of_lt hn))
  have h1 := ms_step_dist_le_slope_along h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (h.scheme.step n hn) (h.mem_dom hn.le) (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (dist (U n) (U (n + 1)) / τ)
      = (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ := by ring
  rw [e] at h1
  exact h1

/-- **Lemma `cp:euler`(d)**, third inequality: `(1-ℓτ) ς_{n+1} ≤ ς_n`. -/
theorem cp_euler_d3 (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * slopeR φ (U (n + 1)) ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.cset.weak (U n) (h.mem hn.le) (U (n + 1)) (h.mem (Nat.succ_le_of_lt hn))
  have h1 := ms_step_slope_mono_along h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (by linarith [h.half_le] : 0 ≤ 1 + -ℓ * τ) (h.scheme.step n hn) (h.mem_dom hn.le)
    (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (metricSlope φ (U (n + 1))).toReal
      = (1 - ℓ * τ) * slopeR φ (U (n + 1)) := by
    unfold slopeR
    ring
  rw [e] at h1
  exact h1

theorem slope_pow (h : StandingOn φ K ℓ τ N U) :
    ∀ n : ℕ, n ≤ N → (1 - ℓ * τ) ^ n * slopeR φ (U n) ≤ slopeR φ (U 0) := by
  intro n
  induction n with
  | zero => exact fun _ => by simp
  | succ n ih =>
    intro hn
    have h1 := h.cp_euler_d3 (n := n) hn
    have hp : 0 ≤ (1 - ℓ * τ) ^ n := pow_nonneg (by linarith [h.half_le]) n
    have h2 := mul_le_mul_of_nonneg_left h1 hp
    have h3 := ih (Nat.le_of_succ_le hn)
    rw [pow_succ, mul_assoc]
    linarith

theorem dist_pow (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) ^ (n + 1) * dist (U n) (U (n + 1)) ≤ τ * slopeR φ (U 0) := by
  have h1 := h.cp_euler_d2 hn
  rw [div_le_iff₀ h.tau_pos] at h1
  have hp : 0 ≤ (1 - ℓ * τ) ^ n := pow_nonneg (by linarith [h.half_le]) n
  have h2 := mul_le_mul_of_nonneg_left h1 hp
  have h3 := mul_le_mul_of_nonneg_left (h.slope_pow n hn.le) h.tau_pos.le
  rw [pow_succ, mul_assoc]
  nlinarith

theorem one_le_pow_mul_exp (h : StandingOn φ K ℓ τ N U) (n : ℕ) :
    1 ≤ (1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
  have h0 := one_le_one_sub_pow_mul_exp_pow (mul_nonneg h.ell_nonneg h.tau_pos.le) h.small n
  have e : Real.exp (2 * ℓ * ((n : ℝ) * τ)) = Real.exp (2 * (ℓ * τ)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e]
  exact h0

/-- **`cp:eq-incr`**, in the form used for the error estimate:
`d_{n+1} ≤ τ e^{2ℓ(n+1)τ} ς_0`. -/
theorem dist_le_exp (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    dist (U n) (U (n + 1))
      ≤ τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * slopeR φ (U 0) := by
  have h1 := h.dist_pow hn
  have h2 := h.one_le_pow_mul_exp (n + 1)
  have hd0 : 0 ≤ dist (U n) (U (n + 1)) := dist_nonneg
  have hE : 0 ≤ Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) := (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left h2 hd0
  have h4 := mul_le_mul_of_nonneg_right h1 hE
  nlinarith

/-- **`cp:eq-incr`**, slopes: `ς_n ≤ (1-ℓτ)^{-n} ς_0`. -/
theorem cp_eq_incr_slope (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n ≤ N) :
    slopeR φ (U n) ≤ ((1 - ℓ * τ) ^ n)⁻¹ * slopeR φ (U 0) := by
  have hp : 0 < (1 - ℓ * τ) ^ n := pow_pos (by linarith [h.half_le]) n
  rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
  exact h.slope_pow n hn

/-- **`cp:eq-incr`**, step lengths:
`d_{n+1} ≤ τ (1-ℓτ)^{-(n+1)} ς_0 ≤ τ e^{2ℓ(n+1)τ} ς_0`. -/
theorem cp_eq_incr_dist (h : StandingOn φ K ℓ τ N U) {n : ℕ} (hn : n < N) :
    dist (U n) (U (n + 1)) ≤ τ * ((1 - ℓ * τ) ^ (n + 1))⁻¹ * slopeR φ (U 0) ∧
      τ * ((1 - ℓ * τ) ^ (n + 1))⁻¹ * slopeR φ (U 0)
        ≤ τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * slopeR φ (U 0) := by
  have hp : 0 < (1 - ℓ * τ) ^ (n + 1) := pow_pos (by linarith [h.half_le]) (n + 1)
  constructor
  · have h1 := h.dist_pow hn
    calc dist (U n) (U (n + 1))
        = ((1 - ℓ * τ) ^ (n + 1))⁻¹ * ((1 - ℓ * τ) ^ (n + 1) * dist (U n) (U (n + 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      _ ≤ ((1 - ℓ * τ) ^ (n + 1))⁻¹ * (τ * slopeR φ (U 0)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
      _ = τ * ((1 - ℓ * τ) ^ (n + 1))⁻¹ * slopeR φ (U 0) := by ring
  · have h2 := h.one_le_pow_mul_exp (n + 1)
    have hinv : ((1 - ℓ * τ) ^ (n + 1))⁻¹ ≤ Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) := by
      calc ((1 - ℓ * τ) ^ (n + 1))⁻¹ = ((1 - ℓ * τ) ^ (n + 1))⁻¹ * 1 := (mul_one _).symm
        _ ≤ ((1 - ℓ * τ) ^ (n + 1))⁻¹
            * ((1 - ℓ * τ) ^ (n + 1) * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ))) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hp.le)
        _ = Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv h.tau_pos.le)
      (slopeR_nonneg φ _)

/-- On a bounded time interval the steps are at most `τ M`, `M = e^{2ℓ(T+1)} ς_0`. -/
theorem dist_le_M (h : StandingOn φ K ℓ τ N U) {T : ℝ} {n : ℕ} (hn : n < N)
    (hnT : ((n + 1 : ℕ) : ℝ) * τ ≤ T + 1) :
    dist (U n) (U (n + 1)) ≤ τ * (Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0)) := by
  have h1 := h.dist_le_exp hn
  have he : Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) ≤ Real.exp (2 * ℓ * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnT (by linarith [h.ell_nonneg]))
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (slopeR_nonneg φ (U 0))) h.tau_pos.le
  linarith [mul_assoc τ (Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ))) (slopeR φ (U 0))]

end StandingOn

/-! ### Admissible interpolants, the mismatch `D_n` and the error function -/

/-- **The admissible geodesic interpolant.**  `fwd n` is an admissible geodesic from `U n`
to `U (n+1)` for `n < N`, and `u ((n+θ)τ) = fwd n θ` for `θ ∈ [0,1]`. -/
structure IsAdmInterp (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) (fwd : ℕ → ℝ → X)
    (u : ℝ → X) : Prop where
  /-- `fwd n` joins `U n` and `U (n+1)`. -/
  between : ∀ n : ℕ, n < N → IsGeodesicBetween (fwd n) (U n) (U (n + 1))
  /-- `φ` is `(-ℓ)`-convex along `fwd n`. -/
  convex : ∀ n : ℕ, n < N → IsLamConvexAlong φ (-ℓ) (fwd n)
  /-- `u` runs along `fwd n` on `[nτ, (n+1)τ]`. -/
  eq : ∀ n : ℕ, n < N → ∀ θ ∈ Icc (0 : ℝ) 1, u ((n + θ) * τ) = fwd n θ

/-- A choice of geodesics back to the previous node: `back (n+1)` joins `U (n+1)` to `U n`
(the geodesic `γ_{x_n x_{n-1}}` fixed in the definition of `D_n`). -/
def IsBackChoice (N : ℕ) (U : ℕ → X) (back : ℕ → ℝ → X) : Prop :=
  ∀ n : ℕ, n + 1 < N → IsGeodesicBetween (back (n + 1)) (U (n + 1)) (U n)

/-- `D_n = Δ²(γ_{x_n x_{n-1}}, γ_{x_n x_{n+1}})`. -/
noncomputable def Dseq (fwd back : ℕ → ℝ → X) (n : ℕ) : ℝ := DeltaSq (back n) (fwd n)

/-- The paper's error function `Er^{τ,κ}` on `[0,T)` for the scheme `U` with the chosen
geodesics (`cp:eq-Er`). -/
noncomputable def schemeError (φ : X → EReal) (ℓ κ τ T : ℝ) (U : ℕ → X)
    (fwd back : ℕ → ℝ → X) : ℝ → ℝ :=
  errorFunction τ T ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) ⌈T / τ⌉₊

theorem errorValue_zero (τ ℓ κ S : ℝ) (d D : ℕ → ℝ) :
    errorValue τ ℓ κ S d D 0 = (1 + 2 * ℓ) * d 1 ^ 2 + (1 + (1 - ℓ * τ)⁻¹) * S ^ 2 := by
  simp [errorValue]

theorem errorValue_succ (τ ℓ κ S : ℝ) (d D : ℕ → ℝ) (n : ℕ) :
    errorValue τ ℓ κ S d D (n + 1)
      = (1 + 2 * ℓ + κ / τ) * d (n + 2) ^ 2 + D (n + 1) / τ ^ 2 := by
  simp [errorValue]

namespace IsAdmInterp

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {u : ℝ → X}

/-- The reversed forward geodesics are a choice of back geodesics. -/
theorem backChoice (hI : IsAdmInterp φ ℓ τ N U fwd u) :
    IsBackChoice N U (fun n t => fwd (n - 1) (1 - t)) := by
  intro n hn
  have h := (hI.between n (Nat.lt_of_succ_lt hn)).reverse
  simpa using h

/-- On the cell `[nτ,(n+1)τ]` the interpolant is `fwd n` at the parameter `t/τ - n`. -/
theorem eq_cell (hI : IsAdmInterp φ ℓ τ N U fwd u) (hτ : 0 < τ) {n : ℕ} (hn : n < N) {t : ℝ}
    (h1 : (n : ℝ) * τ ≤ t) (h3 : t ≤ ((n : ℝ) + 1) * τ) :
    t / τ - n ∈ Icc (0 : ℝ) 1 ∧ u t = fwd n (t / τ - n) := by
  have hθ : t / τ - n ∈ Icc (0 : ℝ) 1 := by
    constructor
    · have := (le_div_iff₀ hτ).2 h1
      linarith
    · have := (div_le_iff₀ hτ).2 h3
      linarith
  refine ⟨hθ, ?_⟩
  have e : ((n : ℝ) + (t / τ - n)) * τ = t := by
    field_simp
    ring
  have := hI.eq n hn (t / τ - n) hθ
  rwa [e] at this

/-- The interpolant passes through the nodes. -/
theorem eq_node (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ} (hn : n < N) :
    u ((n : ℝ) * τ) = U n := by
  have := hI.eq n hn 0 zero_mem_unit
  rw [add_zero, (hI.between n hn).2.1] at this
  exact this

/-- Within a cell the interpolant has constant speed `d_{n+1}/τ`. -/
theorem dist_cell (hI : IsAdmInterp φ ℓ τ N U fwd u) (hτ : 0 < τ) {n : ℕ} (hn : n < N)
    {s t : ℝ} (h1 : (n : ℝ) * τ ≤ s) (h2 : s ≤ t) (h3 : t ≤ ((n : ℝ) + 1) * τ) :
    dist (u s) (u t) = (t - s) / τ * dist (U n) (U (n + 1)) := by
  obtain ⟨hθs, hus⟩ := hI.eq_cell hτ hn h1 (h2.trans h3)
  obtain ⟨hθt, hut⟩ := hI.eq_cell hτ hn (h1.trans h2) h3
  have hb := hI.between n hn
  rw [hus, hut, hb.1.dist_eq _ hθs _ hθt, hb.2.1, hb.2.2]
  have e : t / τ - n - (s / τ - n) = (t - s) / τ := by ring
  rw [e, abs_of_nonneg (div_nonneg (sub_nonneg.2 h2) hτ.le)]

/-- The interpolant is `L`-Lipschitz on `[0, Nτ]` if all steps are at most `τ L`. -/
theorem dist_le (hI : IsAdmInterp φ ℓ τ N U fwd u) (hτ : 0 < τ) {L : ℝ}
    (hL : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ τ * L) :
    ∀ k : ℕ, k ≤ N → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ (k : ℝ) * τ →
      dist (u s) (u t) ≤ L * (t - s) := by
  have hcell : ∀ n : ℕ, n < N → ∀ s t : ℝ, (n : ℝ) * τ ≤ s → s ≤ t → t ≤ ((n : ℝ) + 1) * τ →
      dist (u s) (u t) ≤ L * (t - s) := by
    intro n hn s t h1 h2 h3
    rw [hI.dist_cell hτ hn h1 h2 h3]
    have h4 := mul_le_mul_of_nonneg_left (hL n hn) (div_nonneg (sub_nonneg.2 h2) hτ.le)
    have e : (t - s) / τ * (τ * L) = L * (t - s) := by
      field_simp
    linarith
  intro k
  induction k with
  | zero =>
    intro _ s t hs hst ht
    have ht0 : t = 0 := by
      have : t ≤ 0 := by simpa using ht
      linarith
    have hs0 : s = 0 := by linarith
    subst ht0
    subst hs0
    simp
  | succ k ih =>
    intro hk s t hs hst ht
    have hkN : k < N := hk
    push_cast at ht
    rcases le_total t ((k : ℝ) * τ) with htk | htk
    · exact ih (Nat.le_of_succ_le hk) s t hs hst htk
    · rcases le_total ((k : ℝ) * τ) s with hsk | hsk
      · exact hcell k hkN s t hsk hst ht
      · have h1 := ih (Nat.le_of_succ_le hk) s ((k : ℝ) * τ) hs hsk le_rfl
        have h2 := hcell k hkN ((k : ℝ) * τ) t le_rfl htk ht
        have h3 := dist_triangle (u s) (u ((k : ℝ) * τ)) (u t)
        linarith

end IsAdmInterp

namespace StandingOn

variable {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X} {u : ℝ → X}

theorem admissible_fwd (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) : IsAdmissible φ ℓ (fwd n) := by
  have hf := hI.between n hn
  exact ⟨hf.1, by rw [hf.2.1]; exact h.mem_dom hn.le, by rw [hf.2.2]; exact h.mem_dom hn,
    hI.convex n hn⟩

/-- The points of an admissible interpolant lie in the convexity set. -/
theorem interp_mem (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : fwd n θ ∈ K := by
  have hf := hI.between n hn
  exact h.cset.geod (fwd n) hf.1
    (by rw [hf.2.1]; exact h.scheme.energy_le_init h.tau_pos n hn.le)
    (by rw [hf.2.2]; exact h.scheme.energy_le_init h.tau_pos (n + 1) hn) (hI.convex n hn) θ hθ

/-- **`cp:eq-telescope`**: `D_n ≤ d_n² - d_{n+1}² + 2ℓτ d_{n+1}²` for `1 ≤ n ≤ N-1`
(here the index is `n+1`). -/
theorem cp_eq_telescope (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {n : ℕ} (hn : n + 1 < N) :
    Dseq fwd back (n + 1)
      ≤ dseq U (n + 1) ^ 2 - dseq U (n + 2) ^ 2 + 2 * ℓ * τ * dseq U (n + 2) ^ 2 := by
  have hb := hB n hn
  have hf := hI.between (n + 1) hn
  have hadm := h.admissible_fwd hI hn
  have hτ := h.tau_pos
  have hdir := cp_euler_dir h.neverBot h.ell_nonneg hτ
    (h.scheme.step n (Nat.lt_of_succ_lt hn)) (h.mem_dom (Nat.le_of_succ_le hn.le)) hb hf hadm
  have hen := h.cp_euler_c hn
  have e1 : dseq U (n + 2) = dist (U (n + 1)) (U (n + 1 + 1)) := dseq_succ U (n + 1)
  unfold Dseq DeltaSq
  rw [hb.2.1, hb.2.2, hf.2.1, hf.2.2, dseq_succ, e1, dist_comm (U (n + 1)) (U n)]
  have i1 : τ * (1 / τ * upProd (back (n + 1)) (fwd (n + 1))) = upProd (back (n + 1)) (fwd (n + 1)) := by
    field_simp
  have i2 : τ * ((1 / τ - ℓ / 2) * dist (U (n + 1)) (U (n + 1 + 1)) ^ 2)
      = dist (U (n + 1)) (U (n + 1 + 1)) ^ 2
        - τ * (ℓ / 2) * dist (U (n + 1)) (U (n + 1 + 1)) ^ 2 := by
    field_simp
  have m1 := mul_le_mul_of_nonneg_left hdir hτ.le
  have m2 := mul_le_mul_of_nonneg_left hen hτ.le
  rw [i2] at m2
  nlinarith

/-- **Lemma `cp:error`**, `cp:eq-error`: the time integral of the error function, and the
weighted integral with the weight `e^{2λ̂t}`, `2λ̂ = -4(ℓ+1)`, are at most
`τ e^{4ℓ(T+1)} ς_0² [4 + T(1 + 4ℓ + κ)]`. -/
theorem cp_error (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {T κ : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ) (hN : ⌈T / τ⌉₊ ≤ N) :
    (∫ t in (0 : ℝ)..T, schemeError φ ℓ κ τ T U fwd back t)
        ≤ τ * Real.exp (4 * ℓ * (T + 1)) * slopeR φ (U 0) ^ 2 * (4 + T * (1 + 4 * ℓ + κ)) ∧
      (∫ t in (0 : ℝ)..T, Real.exp (-4 * (ℓ + 1) * t) * schemeError φ ℓ κ τ T U fwd back t)
        ≤ τ * Real.exp (4 * ℓ * (T + 1)) * slopeR φ (U 0) ^ 2 * (4 + T * (1 + 4 * ℓ + κ)) := by
  have hd : ∀ n : ℕ, n < ⌈T / τ⌉₊ → 0 ≤ dseq U (n + 1) := fun n _ => by
    rw [dseq_succ]
    exact dist_nonneg
  have hSpeed : ∀ n : ℕ, n < ⌈T / τ⌉₊ →
      dseq U (n + 1) ≤ τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * slopeR φ (U 0) :=
    fun n hn => by
      rw [dseq_succ]
      exact h.dist_le_exp (lt_of_lt_of_le hn hN)
  have hDpos : ∀ n : ℕ, n < ⌈T / τ⌉₊ - 1 → 0 ≤ Dseq fwd back (n + 1) := fun n hn => by
    have hn' : n + 1 < N := by omega
    have hb := hB n hn'
    have hf := hI.between (n + 1) hn'
    exact DeltaSq_nonneg hb.1 hf.1 (by rw [hb.2.1, hf.2.1])
  have hMis : ∀ n : ℕ, n < ⌈T / τ⌉₊ - 1 → Dseq fwd back (n + 1)
      ≤ dseq U (n + 1) ^ 2 - dseq U (n + 2) ^ 2 + 2 * ℓ * τ * dseq U (n + 2) ^ 2 :=
    fun n hn => h.cp_eq_telescope hI hB (by omega)
  have key := paper_integral_error τ T ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back)
    h.tau_pos h.tau_le_one hT h.ell_nonneg hκ (slopeR_nonneg φ _) h.small hd hSpeed hDpos hMis
  have hw := weighted_integral_error_le τ T ℓ κ (slopeR φ (U 0)) (-4 * (ℓ + 1)) (dseq U)
    (Dseq fwd back) ⌈T / τ⌉₊ h.tau_pos h.ell_nonneg hκ h.small hDpos
    (by linarith [h.ell_nonneg])
  unfold schemeError
  exact ⟨(intervalIntegral_eq_setIntegral T _ hT.le).trans_le key,
    (intervalIntegral_eq_setIntegral T _ hT.le).trans_le (hw.trans key)⟩

/-- **`cp:eq-phiu`**, first part: on the `n`-th segment the interpolant has finite energy and
`φ(u) ≤ φ(x_n) + (ℓ/8) d_{n+1}²`. -/
theorem cp_eq_phiu (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    fwd n θ ∈ dom φ ∧
      (φ (fwd n θ)).toReal ≤ (φ (U n)).toReal + ℓ / 8 * dist (U n) (U (n + 1)) ^ 2 := by
  have hadm := h.admissible_fwd hI hn
  have hf := hI.between n hn
  refine ⟨hadm.mem_dom hθ, ?_⟩
  have hle := hadm.toReal_le h.neverBot hθ
  rw [hf.2.1, hf.2.2] at hle
  have hen := h.energy_step_le hn
  have hq : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have hd2 : 0 ≤ dist (U n) (U (n + 1)) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hen hθ.1
  have h2 := mul_le_mul_of_nonneg_left hq (mul_nonneg (by linarith [h.ell_nonneg] : 0 ≤ ℓ / 2) hd2)
  nlinarith

end StandingOn

/-! ### Proposition `cp:approxEVI` -/

/-- The arithmetic of the case `n ≥ 1` of Proposition `cp:approxEVI`.  `L` is the increment
of `½d²`, `up` the up-product of the back geodesic with the geodesic to the observer,
`sD = √D_n`, `E = D_n/τ²`, `K = κ/τ`. -/
theorem cell_scalar_succ {τ ℓ K E sD up R' a r w a₁ θ θ' L : ℝ} (hτ : 0 < τ) (hℓ : 0 ≤ ℓ)
    (hK : 0 ≤ K) (hE0 : 0 ≤ E) (hsD : sD ^ 2 = E * τ ^ 2) (hθθ' : θ ≤ θ')
    (hθ' : θ' ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ R' + a)
    (hsec : L ≤ (θ' - θ) * (up + r * sD) + K * τ / 2 * a ^ 2 * (θ' ^ 2 - θ ^ 2))
    (hdir : 1 / τ * up - ℓ / 2 * r ^ 2 + a₁ ≤ w) :
    L ≤ (θ' - θ) * τ * (w - a₁ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ + K) * a ^ 2 + E)
      - ℓ / 8 * a ^ 2) := by
  have hδ : 0 ≤ θ' - θ := sub_nonneg.2 hθθ'
  -- Euler inequality: `up ≤ τ (w - a₁ + (ℓ/2) r²)`
  have hup' : up ≤ τ * (w - a₁ + ℓ / 2 * r ^ 2) := by
    have i1 : τ * (1 / τ * up) = up := by field_simp
    have hup := mul_le_mul_of_nonneg_left hdir hτ.le
    nlinarith
  -- Young: `r √D ≤ τ r²/2 + τ E/2`
  have hy : r * sD ≤ τ * r ^ 2 / 2 + τ * E / 2 := by
    have hy1 : τ * (2 * (r * sD)) ≤ τ * (τ * r ^ 2 + τ * E) := by
      nlinarith [sq_nonneg (τ * r - sD)]
    have := le_of_mul_le_mul_left hy1 hτ
    linarith
  -- the concavity term
  have hκ' : K * τ / 2 * a ^ 2 * (θ' ^ 2 - θ ^ 2) ≤ (θ' - θ) * (τ * (K * a ^ 2)) := by
    have h1 : 0 ≤ (θ' - θ) * (K * τ * a ^ 2) :=
      mul_nonneg hδ (mul_nonneg (mul_nonneg hK hτ.le) (sq_nonneg a))
    nlinarith [mul_nonneg h1 (by linarith : (0 : ℝ) ≤ 2 - (θ' + θ))]
  have hr2 : r ^ 2 ≤ 2 * R' ^ 2 + 2 * a ^ 2 := by
    have := pow_le_pow_left₀ hr0 hr 2
    nlinarith [sq_nonneg (R' - a)]
  have hinner : up + r * sD + τ * (K * a ^ 2)
      ≤ τ * (w - a₁ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ + K) * a ^ 2 + E) - ℓ / 8 * a ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hr2
      (mul_nonneg hτ.le (by linarith : (0 : ℝ) ≤ (ℓ + 1) / 2))
    nlinarith [mul_nonneg hτ.le hE0, mul_nonneg hτ.le (mul_nonneg hℓ (sq_nonneg a))]
  have hfin := mul_le_mul_of_nonneg_left hinner hδ
  have e : (θ' - θ) * (τ * (w - a₁ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ + K) * a ^ 2 + E)
      - ℓ / 8 * a ^ 2)) = (θ' - θ) * τ * (w - a₁ + (ℓ + 1) * R' ^ 2
        + ((1 + 2 * ℓ + K) * a ^ 2 + E) - ℓ / 8 * a ^ 2) := by ring
  have e2 : (θ' - θ) * (up + r * sD + τ * (K * a ^ 2))
      = (θ' - θ) * (up + r * sD) + (θ' - θ) * (τ * (K * a ^ 2)) := by ring
  linarith

namespace StandingOn

variable {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X} {u : ℝ → X}

/-- **The approximate EVI on a cell, parameter form.**  For `0 ≤ θ ≤ θ' ≤ 1` on the `n`-th
segment and an observer `v ∈ A^g ∩ K`,
`½d²(γ θ', v) - ½d²(γ θ, v)
  ≤ (θ'-θ) τ [φ(v) - φ(x_n) + (ℓ+1) d²(γ θ', v) + Er_n - (ℓ/8) d_{n+1}²]`. -/
theorem cell_estimate (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A) (hv : v ∈ K) {n : ℕ}
    (hn : n < N) {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθθ' : θ ≤ θ') (hθ' : θ' ≤ 1) :
    1 / 2 * dist (fwd n θ') v ^ 2 - 1 / 2 * dist (fwd n θ) v ^ 2
      ≤ (θ' - θ) * τ * ((φ v).toReal - (φ (U n)).toReal + (ℓ + 1) * dist (fwd n θ') v ^ 2
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
          - ℓ / 8 * dist (U n) (U (n + 1)) ^ 2) := by
  have hτ := h.tau_pos
  have hℓ := h.ell_nonneg
  have hκ := hG.nonneg
  have hf := hI.between n hn
  have hθm : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ, hθθ'.trans hθ'⟩
  have hθ'm : θ' ∈ Icc (0 : ℝ) 1 := ⟨hθ.trans hθθ', hθ'⟩
  have hδ : 0 ≤ θ' - θ := sub_nonneg.2 hθθ'
  -- `d(x_n, v) ≤ d(γ θ', v) + d_{n+1}`
  have hr : dist (U n) v ≤ dist (fwd n θ') v + dist (U n) (U (n + 1)) := by
    have h1 := dist_triangle (U n) (fwd n θ') v
    have h2 := hf.1.dist_zero_left hθ'm
    rw [hf.2.1, hf.2.2] at h2
    have h3 : θ' * dist (U n) (U (n + 1)) ≤ 1 * dist (U n) (U (n + 1)) :=
      mul_le_mul_of_nonneg_right hθ' dist_nonneg
    linarith
  have hr0 : 0 ≤ dist (U n) v := dist_nonneg
  have hR'0 : 0 ≤ dist (fwd n θ') v := dist_nonneg
  have ha0 : 0 ≤ dist (U n) (U (n + 1)) := dist_nonneg
  cases n with
  | zero =>
    -- the first cell: metric speed and the slope inequality at `x_0`
    have hRR : dist (fwd 0 θ') v - dist (fwd 0 θ) v ≤ (θ' - θ) * dist (U 0) (U (0 + 1)) := by
      have h1 := dist_triangle (fwd 0 θ') (fwd 0 θ) v
      have h2 := hf.1.dist_eq θ' hθ'm θ hθm
      rw [hf.2.1, hf.2.2, abs_sub_comm, abs_of_nonneg hδ] at h2
      linarith
    have hslope := cp_euler_slope_on h.neverBot hℓ h.cset.subset_dom h.cset.weak
      (h.mem (Nat.zero_le N)) h.slope_fin hv
    have hd2 := h.cp_euler_d2 hn
    rw [div_le_iff₀ hτ] at hd2
    have hp : 0 < 1 - ℓ * τ := by linarith [h.half_le]
    have hq1 : (1 - ℓ * τ)⁻¹ * (1 - ℓ * τ) = 1 := inv_mul_cancel₀ hp.ne'
    have hq0 : 0 ≤ (1 - ℓ * τ)⁻¹ := inv_nonneg.2 hp.le
    have hς0 := slopeR_nonneg φ (U 0)
    have hR0 : 0 ≤ dist (fwd 0 θ) v := dist_nonneg
    rw [errorValue_zero, dseq_one]
    generalize (1 - ℓ * τ)⁻¹ = q at *
    generalize slopeR φ (U 0) = ς at *
    generalize dist (fwd 0 θ') v = R' at *
    generalize dist (fwd 0 θ) v = R at *
    generalize dist (U 0) (U (0 + 1)) = a at *
    generalize dist (U 0) v = r at *
    generalize (φ v).toReal = w at *
    generalize (φ (U 0)).toReal = a₀ at *
    have hq2 : q ≤ 2 := by nlinarith [h.half_le]
    have hq1' : 1 ≤ q := by nlinarith [mul_nonneg hq0 (mul_nonneg hℓ hτ.le)]
    -- `a ≤ τ ς q`
    have f1 : a ≤ τ * ς * q := by
      have := mul_le_mul_of_nonneg_left hd2 hq0
      nlinarith
    -- (i) `½R'² - ½R² ≤ (θ'-θ) a R'`
    have s1 : 1 / 2 * R' ^ 2 - 1 / 2 * R ^ 2 ≤ (θ' - θ) * (a * R') := by
      rcases le_total R R' with hRle | hRle
      · nlinarith [mul_nonneg (mul_nonneg hδ ha0) (sub_nonneg.2 hRle),
          mul_nonneg (sub_nonneg.2 hRle) (sub_nonneg.2 hRR)]
      · nlinarith [mul_nonneg (mul_nonneg hδ ha0) hR'0]
    -- (ii) `a R' ≤ τ (q ς² + R'²/2)`
    have g1 : a * R' ≤ τ * (q * ς ^ 2 + R' ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_right f1 hR'0
      nlinarith [mul_nonneg hτ.le (sq_nonneg (q * ς - R')),
        mul_nonneg hτ.le (mul_nonneg (sq_nonneg ς) (mul_nonneg hq0 (sub_nonneg.2 hq2)))]
    -- (iii) the slope inequality at `x_0`
    have g2 : 0 ≤ w - a₀ + ς ^ 2 + R' ^ 2 / 2 + a ^ 2 / 2 + ℓ * R' ^ 2 + ℓ * a ^ 2 := by
      have hrr : ς * r ≤ ς * (R' + a) := mul_le_mul_of_nonneg_left hr hς0
      have hr2 : r ^ 2 ≤ (R' + a) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      have hℓr : ℓ / 2 * r ^ 2 ≤ ℓ / 2 * (R' + a) ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (by linarith)
      nlinarith [sq_nonneg (ς - R'), sq_nonneg (ς - a), mul_nonneg hℓ (sq_nonneg (R' - a))]
    have hkey : a * R' ≤ τ * (w - a₀ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ) * a ^ 2
        + (1 + q) * ς ^ 2) - ℓ / 8 * a ^ 2) := by
      nlinarith [mul_nonneg hτ.le g2,
        mul_nonneg hτ.le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 + 7 * ℓ / 8) (sq_nonneg a))]
    have hfin := mul_le_mul_of_nonneg_left hkey hδ
    calc 1 / 2 * R' ^ 2 - 1 / 2 * R ^ 2 ≤ (θ' - θ) * (a * R') := s1
      _ ≤ (θ' - θ) * (τ * (w - a₀ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ) * a ^ 2
            + (1 + q) * ς ^ 2) - ℓ / 8 * a ^ 2)) := hfin
      _ = (θ' - θ) * τ * (w - a₀ + (ℓ + 1) * R' ^ 2 + ((1 + 2 * ℓ) * a ^ 2
            + (1 + q) * ς ^ 2) - ℓ / 8 * a ^ 2) := by ring
  | succ m =>
    -- a later cell: derivative estimate and Euler inequality at `x_n`
    have hb := hB m hn
    obtain ⟨γv, hγv, hcv⟩ := h.cset.weak (U (m + 1)) (h.mem hn.le) v hv
    have hadmv : IsAdmissible φ ℓ γv :=
      ⟨hγv.1, by rw [hγv.2.1]; exact h.mem_dom hn.le,
        by rw [hγv.2.2]; exact h.cset.subset_dom hv, hcv⟩
    have hηv : IsGeodesicBetween γv (fwd (m + 1) 0) v := by rw [hf.2.1]; exact hγv
    have hsec := hG.deriv_secant hf.1 (by rw [hf.2.1]; exact hA _ hn.le)
      (by rw [hf.2.2]; exact hA _ hn) hvA hηv hb.1 (by rw [hb.2.1, hf.2.1]) hθ hθθ' hθ'
    rw [hf.2.1, hf.2.2, DeltaSq_comm] at hsec
    have hdir := cp_euler_dir h.neverBot hℓ hτ (h.scheme.step m (Nat.lt_of_succ_lt hn))
      (h.mem_dom (Nat.le_of_succ_le hn.le)) hb hγv hadmv
    have hD0 : 0 ≤ DeltaSq (back (m + 1)) (fwd (m + 1)) :=
      DeltaSq_nonneg hb.1 hf.1 (by rw [hb.2.1, hf.2.1])
    have hsD : Real.sqrt (DeltaSq (back (m + 1)) (fwd (m + 1))) ^ 2
        = DeltaSq (back (m + 1)) (fwd (m + 1)) / τ ^ 2 * τ ^ 2 := by
      rw [Real.sq_sqrt hD0]
      field_simp
    have e1 : dseq U (m + 2) = dist (U (m + 1)) (U (m + 1 + 1)) := dseq_succ U (m + 1)
    rw [errorValue_succ, e1]
    have hDseq : Dseq fwd back (m + 1) = DeltaSq (back (m + 1)) (fwd (m + 1)) := rfl
    rw [hDseq]
    have eκ : κ / 2 = κ / τ * τ / 2 := by field_simp
    rw [eκ] at hsec
    exact cell_scalar_succ hτ hℓ (div_nonneg hκ hτ.le) (div_nonneg hD0 (sq_nonneg τ)) hsD
      hθθ' hθ' hr0 hr hsec hdir

/-- **The approximate EVI on a cell, time form** (the integrated form of
`cp:eq-approxEVI` with the node energy): for `nτ ≤ t ≤ t' ≤ (n+1)τ`,
`½d²(u t', v) - ½d²(u t, v)
  ≤ (t'-t) [φ(v) - φ(x_n) + (ℓ+1) d²(u t', v) + Er_n - (ℓ/8) d_{n+1}²]`. -/
theorem cp_approxEVI_cell (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A) (hv : v ∈ K) {n : ℕ}
    (hn : n < N) {t t' : ℝ} (h1 : (n : ℝ) * τ ≤ t) (h2 : t ≤ t') (h3 : t' ≤ ((n : ℝ) + 1) * τ) :
    1 / 2 * dist (u t') v ^ 2 - 1 / 2 * dist (u t) v ^ 2
      ≤ (t' - t) * ((φ v).toReal - (φ (U n)).toReal + (ℓ + 1) * dist (u t') v ^ 2
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
          - ℓ / 8 * dist (U n) (U (n + 1)) ^ 2) := by
  have hτ := h.tau_pos
  obtain ⟨hθ, hut⟩ := hI.eq_cell hτ hn h1 (h2.trans h3)
  obtain ⟨hθ', hut'⟩ := hI.eq_cell hτ hn (h1.trans h2) h3
  have hle : t / τ - n ≤ t' / τ - n := by
    have := div_le_div_of_nonneg_right h2 hτ.le
    linarith
  have key := h.cell_estimate hI hB hG hA hvA hv hn hθ.1 hle hθ'.2
  rw [← hut, ← hut'] at key
  have e : (t' / τ - n - (t / τ - n)) * τ = t' - t := by
    field_simp
    ring
  rw [e] at key
  exact key

/-- The energy of the interpolant in a cell, time form (`cp:eq-phiu`). -/
theorem phiu_cell (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) {t : ℝ} (h1 : (n : ℝ) * τ ≤ t) (h3 : t ≤ ((n : ℝ) + 1) * τ) :
    u t ∈ dom φ ∧
      (φ (u t)).toReal ≤ (φ (U n)).toReal + ℓ / 8 * dist (U n) (U (n + 1)) ^ 2 := by
  obtain ⟨hθ, hut⟩ := hI.eq_cell h.tau_pos hn h1 h3
  rw [hut]
  exact h.cp_eq_phiu hI hn hθ

end StandingOn

/-- An upper bound for the upper right Dini derivative from eventual bounds on the
difference quotient. -/
theorem upperRightDini_le {f : ℝ → ℝ} {t C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), (f (t + r) - f t) / r ≤ C + ε) :
    upperRightDini f t ≤ (C : EReal) := by
  unfold upperRightDini
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hCc : C < c := EReal.coe_lt_coe_iff.1 hc1
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (((f (t + r) - f t) / r : ℝ) : EReal) ≤ (c : EReal) := by
    filter_upwards [h (c - C) (by linarith)] with r hr
    rw [EReal.coe_le_coe_iff]
    linarith
  have hle := Filter.limsup_le_of_le (h := hev)
  exact absurd hc2 (not_lt.2 hle)

namespace StandingOn

variable {φ : X → EReal} {K : Set X} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X} {u : ℝ → X}

/-- **Proposition `cp:approxEVI`** (`cp:eq-approxEVI`), with the upper right Dini derivative
and at **every** `t ∈ [0,T)`: for an observer `v ∈ A^g` of finite energy,
`d⁺/dt ½d²(u(t), v) + (λ̂/2) d²(u(t), v) ≤ φ(v) - φ(u(t)) + Er(t)`, `λ̂/2 = -(ℓ+1)`. -/
theorem cp_approxEVI (h : StandingOn φ K ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A) (hv : v ∈ K) {T : ℝ}
    (hN : ⌈T / τ⌉₊ ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    upperRightDini (fun r : ℝ => 1 / 2 * dist (u r) v ^ 2) t
        + ((-(ℓ + 1) * dist (u t) v ^ 2 : ℝ) : EReal)
      ≤ (((φ v).toReal - (φ (u t)).toReal + schemeError φ ℓ κ τ T U fwd back t : ℝ) : EReal) := by
  have hτ := h.tau_pos
  obtain ⟨n, hnT, h1, h2⟩ := exists_cell_index hτ ht0 htT
  have hn : n < N := lt_of_lt_of_le hnT hN
  have h2' : t < ((n : ℝ) + 1) * τ := by
    push_cast at h2
    exact h2
  have hEr : schemeError φ ℓ κ τ T U fwd back t
      = errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n :=
    errorFunction_eq_on_cell τ T ℓ κ _ _ _ _ n hτ hnT t h1 h2 htT
  obtain ⟨-, hphi⟩ := h.phiu_cell hI hn h1 h2'.le
  have ha0 : 0 ≤ dist (U n) (U (n + 1)) := dist_nonneg
  have hR0 : 0 ≤ dist (u t) v := dist_nonneg
  have hℓ := h.ell_nonneg
  -- the Dini derivative
  have hD : upperRightDini (fun r : ℝ => 1 / 2 * dist (u r) v ^ 2) t
      ≤ (((φ v).toReal - (φ (u t)).toReal
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
          + (ℓ + 1) * dist (u t) v ^ 2 : ℝ) : EReal) := by
    refine upperRightDini_le fun ε hε => ?_
    have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (ℓ + 1) * (2 * dist (u t) v * (dist (U n) (U (n + 1)) / τ) * r
          + (dist (U n) (U (n + 1)) / τ) ^ 2 * r ^ 2) < ε := by
      have hc : Tendsto (fun r : ℝ => (ℓ + 1) * (2 * dist (u t) v
          * (dist (U n) (U (n + 1)) / τ) * r + (dist (U n) (U (n + 1)) / τ) ^ 2 * r ^ 2))
          (𝓝[>] (0 : ℝ)) (𝓝 ((ℓ + 1) * (2 * dist (u t) v
          * (dist (U n) (U (n + 1)) / τ) * 0 + (dist (U n) (U (n + 1)) / τ) ^ 2 * 0 ^ 2))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
      have e0 : (ℓ + 1) * (2 * dist (u t) v * (dist (U n) (U (n + 1)) / τ) * 0
          + (dist (U n) (U (n + 1)) / τ) ^ 2 * 0 ^ 2) = 0 := by ring
      rw [e0] at hc
      exact (tendsto_order.1 hc).2 ε hε
    filter_upwards [hsmall, Ioo_mem_nhdsGT (sub_pos.2 h2')] with r hr hrI
    have hr0 : 0 < r := hrI.1
    have hcell := h.cp_approxEVI_cell hI hB hG hA hvA hv hn h1 (by linarith : t ≤ t + r)
      (by linarith [hrI.2] : t + r ≤ ((n : ℝ) + 1) * τ)
    have hdist := hI.dist_cell hτ hn h1 (by linarith : t ≤ t + r)
      (by linarith [hrI.2] : t + r ≤ ((n : ℝ) + 1) * τ)
    have htri : dist (u (t + r)) v ≤ dist (u t) v + r * (dist (U n) (U (n + 1)) / τ) := by
      have h3 := dist_triangle (u (t + r)) (u t) v
      rw [dist_comm (u (t + r)) (u t), hdist] at h3
      have e : (t + r - t) / τ * dist (U n) (U (n + 1)) = r * (dist (U n) (U (n + 1)) / τ) := by
        field_simp
        ring
      linarith
    have hsq : dist (u (t + r)) v ^ 2
        ≤ (dist (u t) v + r * (dist (U n) (U (n + 1)) / τ)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have e2 : t + r - t = r := by ring
    rw [e2] at hcell
    rw [div_le_iff₀ hr0]
    have hb : 0 ≤ dist (U n) (U (n + 1)) / τ := div_nonneg ha0 hτ.le
    generalize dist (U n) (U (n + 1)) / τ = b at *
    generalize dist (u (t + r)) v = R' at *
    generalize dist (u t) v = R at *
    have h5 : (ℓ + 1) * R' ^ 2 ≤ (ℓ + 1) * R ^ 2 + ε := by
      have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ ℓ + 1)
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
    have h7 := mul_le_mul_of_nonneg_left hphi hr0.le
    nlinarith
  have hadd := add_le_add hD (le_refl ((-(ℓ + 1) * dist (u t) v ^ 2 : ℝ) : EReal))
  refine hadd.trans_eq ?_
  rw [← EReal.coe_add, hEr]
  congr 1
  ring

/-- Admissible interpolants exist for every scheme under the standing assumptions. -/
theorem exists_admInterp (h : StandingOn φ K ℓ τ N U) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X), IsAdmInterp φ ℓ τ N U fwd u := by
  classical
  have hex : ∀ n : ℕ, ∃ γ : ℝ → X, γ 0 = U n ∧
      (n < N → IsGeodesicBetween γ (U n) (U (n + 1)) ∧ IsLamConvexAlong φ (-ℓ) γ) := by
    intro n
    by_cases hn : n < N
    · obtain ⟨γ, hγ, hc⟩ := h.cset.weak (U n) (h.mem hn.le) (U (n + 1)) (h.mem hn)
      exact ⟨γ, hγ.2.1, fun _ => ⟨hγ, hc⟩⟩
    · exact ⟨fun _ => U n, rfl, fun hn' => absurd hn' hn⟩
  choose fwd hfwd0 hfwd using hex
  refine ⟨fwd, fun t => fwd ⌊t / τ⌋₊ (t / τ - ⌊t / τ⌋₊), ?_⟩
  refine ⟨fun n hn => (hfwd n hn).1, fun n hn => (hfwd n hn).2, ?_⟩
  intro n hn θ hθ
  have hτ := h.tau_pos
  have e : ((n : ℝ) + θ) * τ / τ = n + θ := by field_simp
  show fwd ⌊((n : ℝ) + θ) * τ / τ⌋₊ (((n : ℝ) + θ) * τ / τ - ⌊((n : ℝ) + θ) * τ / τ⌋₊)
    = fwd n θ
  rw [e]
  rcases eq_or_lt_of_le hθ.2 with h1 | hlt
  · -- `θ = 1`: the next cell starts at the node
    rw [h1]
    have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl]
    have e2 : (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [e2, hfwd0 (n + 1), (hfwd n hn).1.2.2]
  · have hfl : ⌊(n : ℝ) + θ⌋₊ = n := by
      rw [Nat.floor_eq_iff (by linarith [hθ.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      exact ⟨by linarith [hθ.1], by linarith⟩
    rw [hfl]
    congr 1
    ring

end StandingOn

/-! ### The paper's standing assumptions (`K = dom φ`)

The lemmas of this file for `Standing`, i.e. for a weakly geodesically `(-ℓ)`-convex
functional, as specialisations of the lemmas for `StandingOn`. -/

namespace Standing

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X} {u : ℝ → X}

theorem mono {M : ℕ} (h : Standing φ ℓ τ N U) (hM : M ≤ N) : Standing φ ℓ τ M U :=
  ⟨h.neverBot, h.ell_nonneg, h.weak, h.tau_pos, h.tau_le_one, h.small, h.scheme.mono hM,
    h.slope_fin⟩

theorem half_le (h : Standing φ ℓ τ N U) : 1 / 2 ≤ 1 - ℓ * τ := h.toOn.half_le

theorem mem_dom (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ dom φ :=
  h.toOn.mem_dom hn

theorem slope_fin_all (h : Standing φ ℓ τ N U) : ∀ n : ℕ, n ≤ N → metricSlope φ (U n) < ⊤ :=
  h.toOn.slope_fin_all

theorem cp_euler_c (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal :=
  h.toOn.cp_euler_c hn

/-- **Lemma `cp:euler`(d)**, first inequality: `ς_{n+1} ≤ d_{n+1}/τ`. -/
theorem cp_euler_d1 (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    slopeR φ (U (n + 1)) ≤ dist (U n) (U (n + 1)) / τ :=
  h.toOn.cp_euler_d1 hn

/-- **Lemma `cp:euler`(d)**, second inequality: `(1-ℓτ) d_{n+1}/τ ≤ ς_n`. -/
theorem cp_euler_d2 (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ ≤ slopeR φ (U n) :=
  h.toOn.cp_euler_d2 hn

/-- **Lemma `cp:euler`(d)**, third inequality: `(1-ℓτ) ς_{n+1} ≤ ς_n`. -/
theorem cp_euler_d3 (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * slopeR φ (U (n + 1)) ≤ slopeR φ (U n) :=
  h.toOn.cp_euler_d3 hn

theorem one_le_pow_mul_exp (h : Standing φ ℓ τ N U) (n : ℕ) :
    1 ≤ (1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ)) :=
  h.toOn.one_le_pow_mul_exp n

/-- **`cp:eq-incr`**, slopes: `ς_n ≤ (1-ℓτ)^{-n} ς_0`. -/
theorem cp_eq_incr_slope (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n ≤ N) :
    slopeR φ (U n) ≤ ((1 - ℓ * τ) ^ n)⁻¹ * slopeR φ (U 0) :=
  h.toOn.cp_eq_incr_slope hn

/-- **`cp:eq-incr`**, step lengths:
`d_{n+1} ≤ τ (1-ℓτ)^{-(n+1)} ς_0 ≤ τ e^{2ℓ(n+1)τ} ς_0`. -/
theorem cp_eq_incr_dist (h : Standing φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    dist (U n) (U (n + 1)) ≤ τ * ((1 - ℓ * τ) ^ (n + 1))⁻¹ * slopeR φ (U 0) ∧
      τ * ((1 - ℓ * τ) ^ (n + 1))⁻¹ * slopeR φ (U 0)
        ≤ τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * slopeR φ (U 0) :=
  h.toOn.cp_eq_incr_dist hn

/-- **`cp:eq-telescope`**. -/
theorem cp_eq_telescope (h : Standing φ ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {n : ℕ} (hn : n + 1 < N) :
    Dseq fwd back (n + 1)
      ≤ dseq U (n + 1) ^ 2 - dseq U (n + 2) ^ 2 + 2 * ℓ * τ * dseq U (n + 2) ^ 2 :=
  h.toOn.cp_eq_telescope hI hB hn

/-- **Lemma `cp:error`**, `cp:eq-error`. -/
theorem cp_error (h : Standing φ ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {T κ : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ) (hN : ⌈T / τ⌉₊ ≤ N) :
    (∫ t in (0 : ℝ)..T, schemeError φ ℓ κ τ T U fwd back t)
        ≤ τ * Real.exp (4 * ℓ * (T + 1)) * slopeR φ (U 0) ^ 2 * (4 + T * (1 + 4 * ℓ + κ)) ∧
      (∫ t in (0 : ℝ)..T, Real.exp (-4 * (ℓ + 1) * t) * schemeError φ ℓ κ τ T U fwd back t)
        ≤ τ * Real.exp (4 * ℓ * (T + 1)) * slopeR φ (U 0) ^ 2 * (4 + T * (1 + 4 * ℓ + κ)) :=
  h.toOn.cp_error hI hB hT hκ hN

/-- **`cp:eq-phiu`**, first part. -/
theorem cp_eq_phiu (h : Standing φ ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    fwd n θ ∈ dom φ ∧
      (φ (fwd n θ)).toReal ≤ (φ (U n)).toReal + ℓ / 8 * dist (U n) (U (n + 1)) ^ 2 :=
  h.toOn.cp_eq_phiu hI hn hθ

/-- **The approximate EVI on a cell, time form**, observers in `A^g ∩ dom φ`. -/
theorem cp_approxEVI_cell (h : Standing φ ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A) (hv : v ∈ dom φ) {n : ℕ}
    (hn : n < N) {t t' : ℝ} (h1 : (n : ℝ) * τ ≤ t) (h2 : t ≤ t') (h3 : t' ≤ ((n : ℝ) + 1) * τ) :
    1 / 2 * dist (u t') v ^ 2 - 1 / 2 * dist (u t) v ^ 2
      ≤ (t' - t) * ((φ v).toReal - (φ (U n)).toReal + (ℓ + 1) * dist (u t') v ^ 2
          + errorValue τ ℓ κ (slopeR φ (U 0)) (dseq U) (Dseq fwd back) n
          - ℓ / 8 * dist (U n) (U (n + 1)) ^ 2) :=
  h.toOn.cp_approxEVI_cell hI hB hG hA hvA hv hn h1 h2 h3

/-- **Proposition `cp:approxEVI`** (`cp:eq-approxEVI`), with the upper right Dini derivative
and at **every** `t ∈ [0,T)`, observers in `A^g ∩ dom φ`. -/
theorem cp_approxEVI (h : Standing φ ℓ τ N U) (hI : IsAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    (hA : ∀ n : ℕ, n ≤ N → U n ∈ A) {v : X} (hvA : v ∈ geodCover A) (hv : v ∈ dom φ) {T : ℝ}
    (hN : ⌈T / τ⌉₊ ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    upperRightDini (fun r : ℝ => 1 / 2 * dist (u r) v ^ 2) t
        + ((-(ℓ + 1) * dist (u t) v ^ 2 : ℝ) : EReal)
      ≤ (((φ v).toReal - (φ (u t)).toReal + schemeError φ ℓ κ τ T U fwd back t : ℝ) : EReal) :=
  h.toOn.cp_approxEVI hI hB hG hA hvA hv hN ht0 htT

/-- Admissible interpolants exist for every scheme under the standing assumptions. -/
theorem exists_admInterp (h : Standing φ ℓ τ N U) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X), IsAdmInterp φ ℓ τ N U fwd u :=
  h.toOn.exists_admInterp

end Standing

end EVIPaper.Sec5
