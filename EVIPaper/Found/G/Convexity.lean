module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic

/-!
# Section 2.1: geodesic `λ`-convexity — strong, weak, and on sublevels

Paper: `sec-prelim.tex`, Definition `prelim:convexity` and Remark `prelim:rem-convexity`.

## Codomain of functionals (design decision, used by all later sections)

A functional is a map `φ : X → EReal`.  The paper's functionals take values in `(-∞, +∞]`;
this is expressed, where it is needed, by the explicit hypothesis `φ x ≠ ⊥`
(see `NeverBot`).  `EReal` is chosen over `WithTop ℝ` because

* it is a complete linear order, so the Moreau–Yosida envelope (`⨅`) and the metric slope
  (`limsup`) of `Sec2/EVI.lean` are defined without side conditions, and the envelope may
  honestly take the value `-∞`;
* it has the larger Mathlib API (`EReal.toReal`, `EReal.coe_toReal`, `norm_cast` lemmas,
  `lift x to ℝ`, topology and measurability).

To keep later use painless, **no extended-real arithmetic appears in the definitions**.
The effective domain is `dom φ = {x | φ x < ⊤}`, and every convexity inequality has the form

`φ (point) ≤ ((real expression in (φ ·).toReal) : EReal)`,

asked only when the points on the right-hand side lie in `dom φ`.  For a functional that is
never `-∞` this is exactly the paper's inequality with the convention that it is void when
the right-hand side is `+∞`.  The bridge to Mathlib's real-valued `ConvexOn` is
`isLamConvexAlong_iff_convexOn`: along a curve with finite values,
`IsLamConvexAlong φ lam γ` is the statement that
`t ↦ (φ (γ t)).toReal - lam / 2 * d(γ 0, γ 1)² * t²` is `ConvexOn ℝ (Icc 0 1)`, which is the
wording of Definition `prelim:convexity`(a).

## Contents

* `dom`, `NeverBot`
* `IsLamConvexAlong` — Definition `prelim:convexity`(a); `EndpointInequality` — the
  inequality `prelim:eq-convex`
* `IsLamConvexBetween φ lam S` — `λ`-convex along every geodesic joining two points of `S`
* `StronglyGeodesicallyConvex` (b), `WeaklyGeodesicallyConvex` (c),
  `StronglyGeodesicallySemiconvex`, `WeaklyGeodesicallySemiconvex` (d)
* `sublevel`, `SemiconvexOnSublevels` — the convexity clause of Section 8's hypothesis (SL)
* `prelim_rem_convexity_i_strong_weak`: strong ⇒ weak in a geodesic space
* `prelim_rem_convexity_i_endpoint_iff`: strong convexity ⇔ the endpoint inequality
  `prelim:eq-convex` along every geodesic
* `IsLamConvexAlong.mono` (smaller `λ`), `IsLamConvexAlong.reverse`,
  `IsLamConvexAlong.reparam`
* `isLamConvexAlong_add_coe_iff`, `stronglyGeodesicallyConvex_add_coe_iff`: adding a
  real-valued function that is exactly `κ`-quadratic along geodesics shifts the constant by
  `κ` (the mechanism of Remark `prelim:normalisation`)
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set

section Domain

variable {X : Type*}

/-- The effective domain `{φ < +∞}` of an extended-real functional. -/
def dom (φ : X → EReal) : Set X := {x | φ x < ⊤}

theorem mem_dom {φ : X → EReal} {x : X} : x ∈ dom φ ↔ φ x < ⊤ := Iff.rfl

/-- The functional never takes the value `-∞`, i.e. it is a map into `(-∞, +∞]`. -/
def NeverBot (φ : X → EReal) : Prop := ∀ x, φ x ≠ ⊥

/-- The sublevel set `{φ ≤ c}`. -/
def sublevel (φ : X → EReal) (c : ℝ) : Set X := {x | φ x ≤ (c : EReal)}

theorem mem_sublevel {φ : X → EReal} {c : ℝ} {x : X} : x ∈ sublevel φ c ↔ φ x ≤ (c : EReal) :=
  Iff.rfl

/-- Sublevels are contained in the effective domain. -/
theorem sublevel_subset_dom (φ : X → EReal) (c : ℝ) : sublevel φ c ⊆ dom φ :=
  fun _ hx => lt_of_le_of_lt hx (EReal.coe_lt_top c)

/-- Sublevels increase with the level. -/
theorem sublevel_mono (φ : X → EReal) {c c' : ℝ} (h : c ≤ c') : sublevel φ c ⊆ sublevel φ c' :=
  fun _ hx => le_trans hx (EReal.coe_le_coe_iff.2 h)

/-! ### Adding a real number in `EReal` -/

/-- `x + c < ⊤ ↔ x < ⊤` for a real `c`. -/
theorem add_coe_lt_top_iff {x : EReal} {c : ℝ} : x + (c : EReal) < ⊤ ↔ x < ⊤ := by
  induction x with
  | bot => rw [EReal.bot_add]
  | coe a =>
    rw [← EReal.coe_add]
    exact ⟨fun _ => EReal.coe_lt_top a, fun _ => EReal.coe_lt_top _⟩
  | top => rw [EReal.top_add_coe]

/-- `x + c ≤ R ↔ x ≤ R - c` for reals `c, R`. -/
theorem add_coe_le_coe_iff {x : EReal} {c R : ℝ} :
    x + (c : EReal) ≤ (R : EReal) ↔ x ≤ ((R - c : ℝ) : EReal) := by
  induction x with
  | bot =>
    rw [EReal.bot_add]
    exact ⟨fun _ => bot_le, fun _ => bot_le⟩
  | coe a =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  | top =>
    rw [EReal.top_add_coe]
    exact ⟨fun h => absurd h (not_le.2 (EReal.coe_lt_top R)),
      fun h => absurd h (not_le.2 (EReal.coe_lt_top _))⟩

/-- `(x + c).toReal = x.toReal + c` for finite `x`. -/
theorem toReal_add_coe {x : EReal} (hx : x ≠ ⊤) (hx' : x ≠ ⊥) (c : ℝ) :
    (x + (c : EReal)).toReal = x.toReal + c := by
  rw [EReal.toReal_add hx hx' (EReal.coe_ne_top c) (EReal.coe_ne_bot c), EReal.toReal_coe]

/-- Adding a real-valued function does not change the effective domain. -/
theorem dom_add_coe (φ : X → EReal) (g : X → ℝ) :
    dom (fun x => φ x + (g x : EReal)) = dom φ := by
  ext x
  exact add_coe_lt_top_iff (x := φ x) (c := g x)

end Domain

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition `prelim:convexity`(a).**  `φ` is `λ`-convex along the curve `γ`:
`t ↦ φ (γ t) - (λ/2) d²(γ 0, γ 1) t²` is convex on `[0,1]`.

Written out: for `s, t ∈ [0,1]` with `φ (γ s), φ (γ t) < ∞` and `θ ∈ [0,1]`,
`φ (γ ((1-θ)s + θt)) ≤ (1-θ) φ (γ s) + θ φ (γ t) - (λ/2) θ (1-θ) (t-s)² d²(γ 0, γ 1)`.
(The quadratic term comes from
`(1-θ) s² + θ t² - ((1-θ)s + θt)² = θ (1-θ) (t-s)²`.)  When one of the two values is `+∞`
the paper's inequality is void, which is why it is only asked for `γ s, γ t ∈ dom φ`.
See `isLamConvexAlong_iff_convexOn` for the equivalence with `ConvexOn`. -/
def IsLamConvexAlong (φ : X → EReal) (lam : ℝ) (γ : ℝ → X) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ∈ dom φ → γ t ∈ dom φ →
    ∀ θ ∈ Icc (0 : ℝ) 1,
      φ (γ ((1 - θ) * s + θ * t)) ≤
        (((1 - θ) * (φ (γ s)).toReal + θ * (φ (γ t)).toReal
          - lam / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal)

/-- **Inequality `prelim:eq-convex`** along `γ`:
`φ (γ t) ≤ (1-t) φ (γ 0) + t φ (γ 1) - (λ/2) t (1-t) d²(γ 0, γ 1)` for `t ∈ [0,1]`,
asked when both endpoints are in `dom φ`. -/
def EndpointInequality (φ : X → EReal) (lam : ℝ) (γ : ℝ → X) : Prop :=
  γ 0 ∈ dom φ → γ 1 ∈ dom φ → ∀ t ∈ Icc (0 : ℝ) 1,
    φ (γ t) ≤
      (((1 - t) * (φ (γ 0)).toReal + t * (φ (γ 1)).toReal
        - lam / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal)

/-- `φ` is `λ`-convex along **every** geodesic joining two points of `S`.  The geodesic need
not stay in `S`. -/
def IsLamConvexBetween (φ : X → EReal) (lam : ℝ) (S : Set X) : Prop :=
  ∀ γ : ℝ → X, IsGeodesic γ → γ 0 ∈ S → γ 1 ∈ S → IsLamConvexAlong φ lam γ

/-- **Definition `prelim:convexity`(b).**  Strongly geodesically `λ`-convex: `λ`-convex along
every geodesic joining two points of `dom φ`. -/
def StronglyGeodesicallyConvex (φ : X → EReal) (lam : ℝ) : Prop :=
  IsLamConvexBetween φ lam (dom φ)

/-- **Definition `prelim:convexity`(c).**  Weakly geodesically `λ`-convex: any two points of
`dom φ` are joined by at least one geodesic along which `φ` is `λ`-convex. -/
def WeaklyGeodesicallyConvex (φ : X → EReal) (lam : ℝ) : Prop :=
  ∀ x ∈ dom φ, ∀ y ∈ dom φ, ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧ IsLamConvexAlong φ lam γ

/-- **Definition `prelim:convexity`(d)**, strong form. -/
def StronglyGeodesicallySemiconvex (φ : X → EReal) : Prop :=
  ∃ lam : ℝ, StronglyGeodesicallyConvex φ lam

/-- **Definition `prelim:convexity`(d)**, weak form. -/
def WeaklyGeodesicallySemiconvex (φ : X → EReal) : Prop :=
  ∃ lam : ℝ, WeaklyGeodesicallyConvex φ lam

/-- For every level `c`, some `λ_c` gives convexity along every geodesic between points of
`{φ ≤ c}`. This is the convexity clause of Section 8's hypothesis (SL), `sub:SL`. -/
def SemiconvexOnSublevels (φ : X → EReal) : Prop :=
  ∀ c : ℝ, ∃ lam : ℝ, IsLamConvexBetween φ lam (sublevel φ c)

/-! ### Elementary properties of convexity along a curve -/

namespace IsLamConvexAlong

variable {φ : X → EReal} {lam lam' : ℝ} {γ : ℝ → X}

/-- (a) implies the endpoint inequality `prelim:eq-convex`
("for a single geodesic, (a) is the stronger requirement"). -/
theorem endpointInequality (h : IsLamConvexAlong φ lam γ) : EndpointInequality φ lam γ := by
  intro h0 h1 t ht
  have key := h 0 zero_mem_unit 1 one_mem_unit h0 h1 t ht
  have hm : (1 - t) * 0 + t * 1 = t := by ring
  rw [hm] at key
  refine key.trans_eq ?_
  congr 1
  ring

/-- Along a curve with finite endpoint values, `λ`-convexity forces finite values. -/
theorem mem_dom (h : IsLamConvexAlong φ lam γ) (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ dom φ :=
  lt_of_le_of_lt (h.endpointInequality h0 h1 t ht) (EReal.coe_lt_top _)

/-- `λ`-convexity along `γ` implies `λ'`-convexity for every `λ' ≤ λ`. -/
theorem mono (h : IsLamConvexAlong φ lam γ) (hle : lam' ≤ lam) :
    IsLamConvexAlong φ lam' γ := by
  intro s hs t ht hsd htd θ hθ
  refine (h s hs t ht hsd htd θ hθ).trans (EReal.coe_le_coe_iff.2 ?_)
  have hq : 0 ≤ θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.2 hθ.2)) (sq_nonneg _)) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right hle hq
  linarith

/-- **Reversal invariance.**  `λ`-convexity along `γ` implies `λ`-convexity along
`t ↦ γ (1 - t)`.  No geodesic hypothesis is needed. -/
theorem reverse (h : IsLamConvexAlong φ lam γ) :
    IsLamConvexAlong φ lam (fun t : ℝ => γ (1 - t)) := by
  intro s hs t ht hsd htd θ hθ
  have hsd' : γ (1 - s) ∈ dom φ := hsd
  have htd' : γ (1 - t) ∈ dom φ := htd
  have key := h (1 - s) (one_sub_mem_unit hs) (1 - t) (one_sub_mem_unit ht) hsd' htd' θ hθ
  show φ (γ (1 - ((1 - θ) * s + θ * t))) ≤
      (((1 - θ) * (φ (γ (1 - s))).toReal + θ * (φ (γ (1 - t))).toReal
        - lam / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ (1 - 0)) (γ (1 - 1)) ^ 2 : ℝ) : EReal)
  have hm : 1 - ((1 - θ) * s + θ * t) = (1 - θ) * (1 - s) + θ * (1 - t) := by ring
  have e0 : (1 : ℝ) - 0 = 1 := by ring
  have e1 : (1 : ℝ) - 1 = 0 := by ring
  rw [hm, e0, e1, dist_comm (γ 1) (γ 0)]
  refine key.trans_eq ?_
  congr 1
  ring

/-- **Restriction invariance.**  If `φ` is `λ`-convex along the geodesic `γ`, it is
`λ`-convex along every affine reparametrisation `u ↦ γ (a + u (b - a))`, `a, b ∈ [0,1]`
(restriction to a subinterval, possibly reversed). -/
theorem reparam (h : IsLamConvexAlong φ lam γ) (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsLamConvexAlong φ lam (fun u : ℝ => γ (a + u * (b - a))) := by
  intro s hs t ht hsd htd θ hθ
  have hsd' : γ (a + s * (b - a)) ∈ dom φ := hsd
  have htd' : γ (a + t * (b - a)) ∈ dom φ := htd
  have key := h (a + s * (b - a)) (affine_mem_unit ha hb hs) (a + t * (b - a))
    (affine_mem_unit ha hb ht) hsd' htd' θ hθ
  show φ (γ (a + ((1 - θ) * s + θ * t) * (b - a))) ≤
      (((1 - θ) * (φ (γ (a + s * (b - a)))).toReal + θ * (φ (γ (a + t * (b - a)))).toReal
        - lam / 2 * θ * (1 - θ) * (t - s) ^ 2
          * dist (γ (a + 0 * (b - a))) (γ (a + 1 * (b - a))) ^ 2 : ℝ) : EReal)
  have hm : a + ((1 - θ) * s + θ * t) * (b - a)
      = (1 - θ) * (a + s * (b - a)) + θ * (a + t * (b - a)) := by ring
  have e0 : a + 0 * (b - a) = a := by ring
  have e1 : a + 1 * (b - a) = b := by ring
  rw [hm, e0, e1, hγ.dist_sq ha hb]
  refine key.trans_eq ?_
  congr 1
  ring

/-- **Bridge to Mathlib, direction 1.**  If `φ` is finite (and not `-∞`) along `γ` and
`λ`-convex along `γ`, then the real function `t ↦ φ (γ t) - (λ/2) d²(γ 0, γ 1) t²` is convex
on `[0,1]` in the sense of Mathlib. -/
theorem convexOn (h : IsLamConvexAlong φ lam γ)
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dom φ) (hbot : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) ≠ ⊥) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => (φ (γ t)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hθ : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have ha' : a = 1 - b := by linarith
  subst ha'
  have key := h x hx y hy (hfin x hx) (hfin y hy) b hθ
  have hm : (1 - b) * x + b * y ∈ Icc (0 : ℝ) 1 := convexComb_mem_unit hx hy hθ
  have hR := EReal.toReal_le_toReal key (hbot _ hm) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hR
  show (φ (γ ((1 - b) * x + b * y))).toReal
        - lam / 2 * dist (γ 0) (γ 1) ^ 2 * ((1 - b) * x + b * y) ^ 2
      ≤ (1 - b) * ((φ (γ x)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * x ^ 2)
        + b * ((φ (γ y)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * y ^ 2)
  linarith

end IsLamConvexAlong

variable {φ : X → EReal} {lam : ℝ} {γ : ℝ → X}

/-- **Bridge to Mathlib, direction 2.** -/
theorem isLamConvexAlong_of_convexOn
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dom φ) (hbot : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) ≠ ⊥)
    (hc : ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => (φ (γ t)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2)) :
    IsLamConvexAlong φ lam γ := by
  intro s hs t ht _ _ θ hθ
  have key := hc.2 hs ht (sub_nonneg.2 hθ.2) hθ.1 (by ring : 1 - θ + θ = 1)
  have key' : (φ (γ ((1 - θ) * s + θ * t))).toReal
        - lam / 2 * dist (γ 0) (γ 1) ^ 2 * ((1 - θ) * s + θ * t) ^ 2
      ≤ (1 - θ) * ((φ (γ s)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * s ^ 2)
        + θ * ((φ (γ t)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) := key
  have hm : (1 - θ) * s + θ * t ∈ Icc (0 : ℝ) 1 := convexComb_mem_unit hs ht hθ
  rw [← EReal.coe_toReal (ne_of_lt (hfin _ hm)) (hbot _ hm), EReal.coe_le_coe_iff]
  linarith

/-- **Definition `prelim:convexity`(a) in Mathlib's terms.**  For a curve with endpoints in
`dom φ` along which `φ ≠ -∞`: `φ` is `λ`-convex along `γ` iff `φ` is finite along `γ` and
`t ↦ φ (γ t) - (λ/2) d²(γ 0, γ 1) t²` is `ConvexOn ℝ (Icc 0 1)`. -/
theorem isLamConvexAlong_iff_convexOn (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ)
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) ≠ ⊥) :
    IsLamConvexAlong φ lam γ ↔
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dom φ) ∧
        ConvexOn ℝ (Icc (0 : ℝ) 1)
          (fun t : ℝ => (φ (γ t)).toReal - lam / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2) :=
  ⟨fun h => ⟨fun _ ht => h.mem_dom h0 h1 ht, h.convexOn (fun _ ht => h.mem_dom h0 h1 ht) hbot⟩,
    fun h => isLamConvexAlong_of_convexOn h.1 hbot h.2⟩

/-- If the endpoint inequality `prelim:eq-convex` holds along every restriction of the
geodesic `γ`, then `φ` is `λ`-convex along `γ`. -/
theorem isLamConvexAlong_of_endpointInequality_restrictions (hγ : IsGeodesic γ)
    (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      EndpointInequality φ lam (fun u : ℝ => γ (a + u * (b - a)))) :
    IsLamConvexAlong φ lam γ := by
  intro s hs t ht hsd htd θ hθ
  have e0 : s + 0 * (t - s) = s := by ring
  have e1 : s + 1 * (t - s) = t := by ring
  have hsd' : γ (s + 0 * (t - s)) ∈ dom φ := by rw [e0]; exact hsd
  have htd' : γ (s + 1 * (t - s)) ∈ dom φ := by rw [e1]; exact htd
  have key : φ (γ (s + θ * (t - s))) ≤
      (((1 - θ) * (φ (γ (s + 0 * (t - s)))).toReal + θ * (φ (γ (s + 1 * (t - s)))).toReal
        - lam / 2 * θ * (1 - θ)
          * dist (γ (s + 0 * (t - s))) (γ (s + 1 * (t - s))) ^ 2 : ℝ) : EReal) :=
    h s hs t ht hsd' htd' θ hθ
  rw [e0, e1, hγ.dist_sq hs ht] at key
  have hm : (1 - θ) * s + θ * t = s + θ * (t - s) := by ring
  rw [hm]
  refine key.trans_eq ?_
  congr 1
  ring

/-! ### Convexity along all geodesics between points of a set -/

namespace IsLamConvexBetween

variable {S T : Set X} {lam' : ℝ}

/-- Smaller constant. -/
theorem mono_lam (h : IsLamConvexBetween φ lam S) (hle : lam' ≤ lam) :
    IsLamConvexBetween φ lam' S :=
  fun γ hγ h0 h1 => (h γ hγ h0 h1).mono hle

/-- Smaller set of endpoints. -/
theorem mono_set (h : IsLamConvexBetween φ lam S) (hTS : T ⊆ S) :
    IsLamConvexBetween φ lam T :=
  fun γ hγ h0 h1 => h γ hγ (hTS h0) (hTS h1)

end IsLamConvexBetween

/-- Strong `λ`-convexity implies strong `λ'`-convexity for `λ' ≤ λ`. -/
theorem StronglyGeodesicallyConvex.mono {lam' : ℝ} (h : StronglyGeodesicallyConvex φ lam)
    (hle : lam' ≤ lam) : StronglyGeodesicallyConvex φ lam' :=
  IsLamConvexBetween.mono_lam h hle

/-- Weak `λ`-convexity implies weak `λ'`-convexity for `λ' ≤ λ`. -/
theorem WeaklyGeodesicallyConvex.mono {lam' : ℝ} (h : WeaklyGeodesicallyConvex φ lam)
    (hle : lam' ≤ lam) : WeaklyGeodesicallyConvex φ lam' := by
  intro x hx y hy
  obtain ⟨γ, hγ, hc⟩ := h x hx y hy
  exact ⟨γ, hγ, hc.mono hle⟩

/-- A strongly geodesically `λ`-convex functional is semiconvex on sublevels (with the same
constant on every sublevel), because sublevels lie in the domain. -/
theorem StronglyGeodesicallyConvex.semiconvexOnSublevels
    (h : StronglyGeodesicallyConvex φ lam) : SemiconvexOnSublevels φ :=
  fun c => ⟨lam, IsLamConvexBetween.mono_set h (sublevel_subset_dom φ c)⟩

/-- **Remark `prelim:rem-convexity`(i), first sentence.**  In a geodesic space, strong
geodesic `λ`-convexity implies weak geodesic `λ`-convexity. -/
theorem prelim_rem_convexity_i_strong_weak [GeodesicSpace X]
    (h : StronglyGeodesicallyConvex φ lam) : WeaklyGeodesicallyConvex φ lam := by
  intro x hx y hy
  obtain ⟨γ, hγ, h0, h1⟩ := GeodesicSpace.exists_geodesic x y
  have h0' : γ 0 ∈ dom φ := by rw [h0]; exact hx
  have h1' : γ 1 ∈ dom φ := by rw [h1]; exact hy
  exact ⟨γ, ⟨hγ, h0, h1⟩, h γ hγ h0' h1'⟩

/-- **Remark `prelim:rem-convexity`(i), second sentence.**  For (b), requiring only the
endpoint inequality `prelim:eq-convex` along every geodesic (between points of `dom φ`; the
inequality is void otherwise) is equivalent to (a) along every such geodesic, because
restrictions of geodesics are geodesics. -/
theorem prelim_rem_convexity_i_endpoint_iff :
    StronglyGeodesicallyConvex φ lam ↔
      ∀ γ : ℝ → X, IsGeodesic γ → EndpointInequality φ lam γ := by
  constructor
  · intro h γ hγ h0 h1
    exact (h γ hγ h0 h1).endpointInequality h0 h1
  · intro h γ hγ _ _
    exact isLamConvexAlong_of_endpointInequality_restrictions hγ
      (fun a ha b hb => h _ (hγ.reparam ha hb))

/-! ### Adding a function that is exactly quadratic along geodesics

This is the mechanism of Remark `prelim:normalisation`: if a real-valued `g` satisfies the
convexity inequality with constant `κ` *with equality* along `γ` (as the mass does along
`HK` geodesics with `κ = 2`), then adding `g` shifts the convexity constant by exactly `κ`. -/

/-- If `g` is exactly `κ`-quadratic along `γ`, then `φ + g` is `(λ + κ)`-convex along `γ`
iff `φ` is `λ`-convex along `γ`. -/
theorem isLamConvexAlong_add_coe_iff {g : X → ℝ} {κ : ℝ}
    (hbot : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) ≠ ⊥)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      g (γ ((1 - θ) * s + θ * t)) = (1 - θ) * g (γ s) + θ * g (γ t)
        - κ / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2) :
    IsLamConvexAlong (fun x => φ x + (g x : EReal)) (lam + κ) γ ↔ IsLamConvexAlong φ lam γ := by
  have core : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s ∈ dom φ → γ t ∈ dom φ →
      ∀ θ ∈ Icc (0 : ℝ) 1,
      (φ (γ ((1 - θ) * s + θ * t)) + (g (γ ((1 - θ) * s + θ * t)) : EReal) ≤
        (((1 - θ) * (φ (γ s) + (g (γ s) : EReal)).toReal
          + θ * (φ (γ t) + (g (γ t) : EReal)).toReal
          - (lam + κ) / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal)) ↔
      (φ (γ ((1 - θ) * s + θ * t)) ≤
        (((1 - θ) * (φ (γ s)).toReal + θ * (φ (γ t)).toReal
          - lam / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal)) := by
    intro s hs t ht hsd htd θ hθ
    rw [add_coe_le_coe_iff, toReal_add_coe (ne_of_lt hsd) (hbot s hs),
      toReal_add_coe (ne_of_lt htd) (hbot t ht), hg s hs t ht θ hθ]
    constructor <;> intro h <;> refine h.trans_eq ?_ <;> congr 1 <;> ring
  constructor
  · intro h s hs t ht hsd htd θ hθ
    have hsψ : γ s ∈ dom (fun x => φ x + (g x : EReal)) :=
      (add_coe_lt_top_iff (x := φ (γ s)) (c := g (γ s))).2 hsd
    have htψ : γ t ∈ dom (fun x => φ x + (g x : EReal)) :=
      (add_coe_lt_top_iff (x := φ (γ t)) (c := g (γ t))).2 htd
    exact (core s hs t ht hsd htd θ hθ).1 (h s hs t ht hsψ htψ θ hθ)
  · intro h s hs t ht hsd htd θ hθ
    have hsd' : γ s ∈ dom φ := (add_coe_lt_top_iff (x := φ (γ s)) (c := g (γ s))).1 hsd
    have htd' : γ t ∈ dom φ := (add_coe_lt_top_iff (x := φ (γ t)) (c := g (γ t))).1 htd
    exact (core s hs t ht hsd' htd' θ hθ).2 (h s hs t ht hsd' htd' θ hθ)

/-- If `g` is exactly `κ`-quadratic along every geodesic, then `φ + g` is strongly
geodesically `(λ + κ)`-convex iff `φ` is strongly geodesically `λ`-convex. -/
theorem stronglyGeodesicallyConvex_add_coe_iff {g : X → ℝ} {κ : ℝ} (hbot : NeverBot φ)
    (hg : ∀ γ : ℝ → X, IsGeodesic γ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ θ ∈ Icc (0 : ℝ) 1,
      g (γ ((1 - θ) * s + θ * t)) = (1 - θ) * g (γ s) + θ * g (γ t)
        - κ / 2 * θ * (1 - θ) * (t - s) ^ 2 * dist (γ 0) (γ 1) ^ 2) :
    StronglyGeodesicallyConvex (fun x => φ x + (g x : EReal)) (lam + κ) ↔
      StronglyGeodesicallyConvex φ lam := by
  unfold StronglyGeodesicallyConvex IsLamConvexBetween
  rw [dom_add_coe]
  refine forall_congr' fun γ => forall_congr' fun hγ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact isLamConvexAlong_add_coe_iff (fun t _ => hbot _) (hg γ hγ)

end EVIPaper.Sec2
