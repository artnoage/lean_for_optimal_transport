module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Migration to foundations: codex, 2026-11-17. Names and proof bodies preserved. -/

public import Mathlib
public import EVIPaper.Found.G.Geodesic

/-!
# Section 5.3: angles and the derivative of the squared distance

Paper: `sec-compact.tex`, Section `cp:ss-geom`.

Everything here holds in an arbitrary (pseudo)metric space `X`; no functional occurs.
Curves are total functions `ℝ → X` and geodesics are Sec2 `IsGeodesic`.

## Contents and comparison with the paper

* `geodCover A` — the geodesic cover `A^g`; `subset_geodCover`.
* `Theta γ η s t` — the quantity `Θ(s,t)` of two curves; the paper's `Θ` is this number for two
  geodesics with `γ 0 = η 0`.  `abs_Theta_le` is the first half of `cp:eq-Theta`.
* `upProd γ η : ℝ` — the up-product `⟨γ,η⟩_up = liminf_{s,t↓0} Θ(s,t)` (`cp:eq-up`).  The
  lower limit is taken in `ℝ` along the product filter `𝓝[>] 0 ×ˢ 𝓝[>] 0`.  For geodesics from
  a common point the family is bounded (`abs_Theta_le`), so this is the paper's lower limit;
  for other curves the value is whatever Mathlib's `liminf` returns and no statement is made.
  `upProd_comm`, `abs_upProd_le` (second part of `cp:eq-Theta`), `exists_delta_of_lt_upProd`.
* `DeltaSq γ η` — `Δ²(γ,η)` (`cp:eq-up`); `DeltaSq_nonneg` (third part of `cp:eq-Theta`).
* `upAngle γ η` — the upper angle, `arccos (⟨γ,η⟩_up / (|γ| |η|))`; `upProd_eq_cos_upAngle`.
* `LAC x` — the local angle condition at `x`.
* `cp_firstvar_eventually`, `cp_firstvar` — Lemma `cp:firstvar`.  The first is the statement
  "for every `ε > 0`, eventually as `t ↓ 0` the quotient is `≤ -⟨γ,η⟩_up + ε`"; the second is
  the paper's inequality with `Filter.limsup` in `ℝ` (the quotient is bounded, see the proof).
* `cp_CS` — Lemma `cp:CS`.
* `GeomHyp κ A` — Definition `cp:def-G`, hypothesis `(G_κ)` on `A`.
* `cp_deriv0_secant`, `cp_deriv_secant`, `cp_deriv0`, `cp_deriv`, `GeomHyp.deriv_secant`,
  `GeomHyp.deriv` — Lemma `cp:deriv`. The `secant` forms give, for all `0 ≤ t ≤ t' ≤ 1`,
  `g(t') - g(t) ≤ (t'-t) (-⟨γ,η⟩_up) + (κ/2) d²(x,y) (t'² - t²)`, `g = ½ d²(γ ·, v)`,
  with no differentiability assumption; this is the integral over `[t,t']` of
  `cp:eq-deriv0`.  The forms `cp_deriv0`, `cp_deriv` are the paper's: at every `t ∈ (0,1)`
  where `g` has a derivative `g'`, `g' ≤ …`.
* `sqDist_absolutelyContinuous` proves absolute continuity of `g` from the geodesic
  property alone, hence a.e. differentiability by Mathlib.
* `DerivGeomHyp κ A` is the weaker, a.e. derivative-only A1 of Theorem 8.4.
  `GeomHyp.toDerivGeomHyp` supplies it under the full Section 5 geometry.
  `DerivGeomHyp.deriv_secant` integrates A1 using absolute continuity, so all subsequent
  scheme and generation arguments need only this weaker hypothesis.
-/

@[expose] public section

namespace EVIPaper.Sec5

open Set Filter Topology
open EVIPaper.Sec2

variable {X : Type*} [PseudoMetricSpace X]

/-! ### The geodesic cover -/

/-- The **geodesic cover** `A^g`: all points of all geodesics joining two points of `A`. -/
def geodCover (A : Set X) : Set X :=
  {p | ∃ γ : ℝ → X, IsGeodesic γ ∧ γ 0 ∈ A ∧ γ 1 ∈ A ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t = p}

/-- The geodesic cover contains the set. -/
theorem subset_geodCover (A : Set X) : A ⊆ geodCover A :=
  fun x hx => ⟨fun _ => x, isGeodesic_const x, hx, hx, 0, zero_mem_unit, rfl⟩

/-- The geodesic cover is monotone. -/
theorem geodCover_mono {A B : Set X} (h : A ⊆ B) : geodCover A ⊆ geodCover B := by
  rintro p ⟨γ, hγ, h0, h1, t, ht, rfl⟩
  exact ⟨γ, hγ, h h0, h h1, t, ht, rfl⟩

/-- A point of a geodesic between two points of `A` lies in the geodesic cover. -/
theorem mem_geodCover {A : Set X} {γ : ℝ → X} (hγ : IsGeodesic γ) (h0 : γ 0 ∈ A)
    (h1 : γ 1 ∈ A) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ geodCover A :=
  ⟨γ, hγ, h0, h1, t, ht, rfl⟩

/-! ### The quantity `Θ` and the up-product -/

/-- `Θ(s,t) = (d²(x, γ s) + d²(x, η t) - d²(γ s, η t)) / (2 s t)` for two curves emanating
from `x = γ 0 = η 0`. -/
noncomputable def Theta (γ η : ℝ → X) (s t : ℝ) : ℝ :=
  (dist (γ 0) (γ s) ^ 2 + dist (η 0) (η t) ^ 2 - dist (γ s) (η t) ^ 2) / (2 * s * t)

theorem Theta_comm (γ η : ℝ → X) (s t : ℝ) : Theta γ η s t = Theta η γ t s := by
  unfold Theta
  rw [dist_comm (γ s) (η t)]
  ring

/-- **First part of `cp:eq-Theta`**: `|Θ(s,t)| ≤ d(x,y) d(x,z)` for `s, t ∈ (0,1]`. -/
theorem abs_Theta_le {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) :
    |Theta γ η s t| ≤ dist (γ 0) (γ 1) * dist (η 0) (η 1) := by
  have hA : dist (γ 0) (γ s) = s * dist (γ 0) (γ 1) := hγ.dist_zero_left ⟨hs.1.le, hs.2⟩
  have hB : dist (η 0) (η t) = t * dist (η 0) (η 1) := hη.dist_zero_left ⟨ht.1.le, ht.2⟩
  have hC1 : dist (γ s) (η t) ≤ dist (γ 0) (γ s) + dist (η 0) (η t) := by
    have h := dist_triangle (γ s) (γ 0) (η t)
    rw [dist_comm (γ s) (γ 0)] at h
    rw [h0] at h ⊢
    exact h
  have hC2 : dist (γ 0) (γ s) ≤ dist (η 0) (η t) + dist (γ s) (η t) := by
    have h := dist_triangle (γ 0) (η t) (γ s)
    rw [dist_comm (η t) (γ s)] at h
    rw [h0] at h ⊢
    exact h
  have hC3 : dist (η 0) (η t) ≤ dist (γ 0) (γ s) + dist (γ s) (η t) := by
    have h := dist_triangle (γ 0) (γ s) (η t)
    rw [h0] at h ⊢
    exact h
  have hC0 : 0 ≤ dist (γ s) (η t) := dist_nonneg
  have hst : 0 < 2 * s * t := by
    have h1 := hs.1
    have h2 := ht.1
    positivity
  unfold Theta
  rw [abs_div, abs_of_pos hst, div_le_iff₀ hst, abs_le]
  rw [hA, hB] at hC1 hC2 hC3 ⊢
  generalize dist (γ 0) (γ 1) = a at *
  generalize dist (η 0) (η 1) = b at *
  generalize dist (γ s) (η t) = C at *
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hC1) (add_nonneg (add_nonneg (sub_nonneg.2 hC2)
      (sub_nonneg.2 hC3)) hC0)]
  · rcases le_total (s * a) (t * b) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 hC3) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hC2) (sub_nonneg.2 h)]

/-- **The up-product** `⟨γ,η⟩_up = liminf_{s,t↓0} Θ(s,t)` of `cp:eq-up`. -/
noncomputable def upProd (γ η : ℝ → X) : ℝ :=
  Filter.liminf (fun p : ℝ × ℝ => Theta γ η p.1 p.2) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))

/-- Eventually as `s, t ↓ 0`, both parameters are in `(0,1]`. -/
theorem eventually_dbl_mem :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
  have h : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  exact Filter.eventually_of_mem (Filter.prod_mem_prod h h) (fun p hp => hp)

theorem isBoundedUnder_Theta_ge {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (fun p : ℝ × ℝ => Theta γ η p.1 p.2) :=
  isBoundedUnder_of_eventually_ge (a := -(dist (γ 0) (γ 1) * dist (η 0) (η 1)))
    (eventually_dbl_mem.mono fun _ hp => (abs_le.1 (abs_Theta_le hγ hη h0 hp.1 hp.2)).1)

theorem isBoundedUnder_Theta_le {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))
      (fun p : ℝ × ℝ => Theta γ η p.1 p.2) :=
  isBoundedUnder_of_eventually_le (a := dist (γ 0) (γ 1) * dist (η 0) (η 1))
    (eventually_dbl_mem.mono fun _ hp => (abs_le.1 (abs_Theta_le hγ hη h0 hp.1 hp.2)).2)

/-- The up-product is symmetric. -/
theorem upProd_comm (γ η : ℝ → X) : upProd γ η = upProd η γ := by
  unfold upProd
  have e : (fun p : ℝ × ℝ => Theta γ η p.1 p.2)
      = (fun p : ℝ × ℝ => Theta η γ p.1 p.2) ∘ Prod.swap := by
    funext p
    exact Theta_comm γ η p.1 p.2
  rw [e, Filter.liminf_comp, ← Filter.prod_comm]

/-- **Second part of `cp:eq-Theta`**: `|⟨γ,η⟩_up| ≤ d(x,y) d(x,z)`. -/
theorem abs_upProd_le {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) :
    |upProd γ η| ≤ dist (γ 0) (γ 1) * dist (η 0) (η 1) := by
  rw [abs_le]
  constructor
  · exact Filter.le_liminf_of_le (isBoundedUnder_Theta_le hγ hη h0).isCoboundedUnder_ge
      (eventually_dbl_mem.mono fun _ hp => (abs_le.1 (abs_Theta_le hγ hη h0 hp.1 hp.2)).1)
  · exact Filter.liminf_le_of_frequently_le
      (eventually_dbl_mem.mono fun _ hp =>
        (abs_le.1 (abs_Theta_le hγ hη h0 hp.1 hp.2)).2).frequently
      (isBoundedUnder_Theta_ge hγ hη h0)

/-- If the first geodesic is constant, the up-product vanishes. -/
theorem upProd_eq_zero_left {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) (hc : dist (γ 0) (γ 1) = 0) : upProd γ η = 0 := by
  have h := abs_upProd_le hγ hη h0
  rw [hc, zero_mul] at h
  exact abs_nonpos_iff.1 h

/-- If the second geodesic is constant, the up-product vanishes. -/
theorem upProd_eq_zero_right {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) (hc : dist (η 0) (η 1) = 0) : upProd γ η = 0 := by
  have h := abs_upProd_le hγ hη h0
  rw [hc, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- Below the up-product, `Θ` is eventually larger: if `c < ⟨γ,η⟩_up` there is `δ > 0` with
`c < Θ(s,t)` for all `s, t ∈ (0,δ)`. -/
theorem exists_delta_of_lt_upProd {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) {c : ℝ} (hc : c < upProd γ η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Ioo (0 : ℝ) δ, c < Theta γ η s t := by
  have h := Filter.eventually_lt_of_lt_liminf hc (isBoundedUnder_Theta_ge hγ hη h0)
  obtain ⟨pa, hpa, pb, hpb, H⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨δ₁, hδ₁, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpa
  obtain ⟨δ₂, hδ₂, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hpb
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs t ht => ?_⟩
  exact H (h1 ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
    (h2 ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)

/-! ### `Δ²`, the upper angle and the local angle condition -/

/-- `Δ²(γ,η) = d²(x,y) + d²(x,z) + 2 ⟨γ,η⟩_up` (`cp:eq-up`). -/
noncomputable def DeltaSq (γ η : ℝ → X) : ℝ :=
  dist (γ 0) (γ 1) ^ 2 + dist (η 0) (η 1) ^ 2 + 2 * upProd γ η

theorem DeltaSq_comm (γ η : ℝ → X) : DeltaSq γ η = DeltaSq η γ := by
  unfold DeltaSq
  rw [upProd_comm γ η]
  ring

/-- **Third part of `cp:eq-Theta`**: `Δ² ≥ 0`. -/
theorem DeltaSq_nonneg {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) :
    0 ≤ DeltaSq γ η := by
  have h := (abs_le.1 (abs_upProd_le hγ hη h0)).1
  unfold DeltaSq
  nlinarith [sq_nonneg (dist (γ 0) (γ 1) - dist (η 0) (η 1))]

/-- `Δ² ≤ (d(x,y) + d(x,z))²`. -/
theorem DeltaSq_le {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0) :
    DeltaSq γ η ≤ (dist (γ 0) (γ 1) + dist (η 0) (η 1)) ^ 2 := by
  have h := (abs_le.1 (abs_upProd_le hγ hη h0)).2
  unfold DeltaSq
  nlinarith

/-- **The upper angle** between two geodesics emanating from the same point, in `[0,π]`:
`⟨γ,η⟩_up = d(x,y) d(x,z) cos ∢_up(γ,η)`.  Meaningful for nonconstant geodesics. -/
noncomputable def upAngle (γ η : ℝ → X) : ℝ :=
  Real.arccos (upProd γ η / (dist (γ 0) (γ 1) * dist (η 0) (η 1)))

theorem upAngle_comm (γ η : ℝ → X) : upAngle γ η = upAngle η γ := by
  unfold upAngle
  rw [upProd_comm γ η, mul_comm]

theorem upAngle_mem (γ η : ℝ → X) : upAngle γ η ∈ Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- The defining relation of the upper angle for nonconstant geodesics. -/
theorem upProd_eq_cos_upAngle {γ η : ℝ → X} (hγ : IsGeodesic γ) (hη : IsGeodesic η)
    (h0 : γ 0 = η 0) (ha : 0 < dist (γ 0) (γ 1)) (hb : 0 < dist (η 0) (η 1)) :
    upProd γ η = dist (γ 0) (γ 1) * dist (η 0) (η 1) * Real.cos (upAngle γ η) := by
  have hab : 0 < dist (γ 0) (γ 1) * dist (η 0) (η 1) := mul_pos ha hb
  have h := abs_le.1 (abs_upProd_le hγ hη h0)
  unfold upAngle
  rw [Real.cos_arccos]
  · field_simp
  · rw [le_div_iff₀ hab]
    linarith [h.1]
  · rw [div_le_iff₀ hab]
    linarith [h.2]

/-- **The local angle condition (LAC)** at `x`: for any three nonconstant geodesics
emanating from `x` the three upper angles between them add up to at most `2π`. -/
def LAC (x : X) : Prop :=
  ∀ γ₁ γ₂ γ₃ : ℝ → X, IsGeodesic γ₁ → IsGeodesic γ₂ → IsGeodesic γ₃ →
    γ₁ 0 = x → γ₂ 0 = x → γ₃ 0 = x →
    0 < dist (γ₁ 0) (γ₁ 1) → 0 < dist (γ₂ 0) (γ₂ 1) → 0 < dist (γ₃ 0) (γ₃ 1) →
    upAngle γ₁ γ₂ + upAngle γ₂ γ₃ + upAngle γ₁ γ₃ ≤ 2 * Real.pi

/-! ### Lemma `cp:firstvar`: first variation of the squared distance -/

/-- A geodesic tends to its initial point as `t ↓ 0`. -/
theorem tendsto_geodesic_zero {γ : ℝ → X} (hγ : IsGeodesic γ) :
    Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)) :=
  Filter.Tendsto.mono_left (hγ.continuousOn 0 zero_mem_unit)
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))

/-- **Lemma `cp:firstvar`**, `ε`-form.  Let `γ` be a geodesic from `x` and `η` a geodesic
from `x` to `v`.  For every `ε > 0`, eventually as `t ↓ 0`,
`(d²(γ t, v) - d²(x, v)) / (2t) ≤ -⟨γ,η⟩_up + ε`. -/
theorem cp_firstvar_eventually {γ η : ℝ → X} {v : X} (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (dist (γ t) v ^ 2 - dist (γ 0) v ^ 2) / (2 * t) ≤ -upProd γ η + ε := by
  obtain ⟨hηg, hη0, hη1⟩ := hη
  have h0 : γ 0 = η 0 := hη0.symm
  have hrη : dist (η 0) (η 1) = dist (γ 0) v := by rw [hη0, hη1]
  have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist (γ 0) (γ 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = dist (γ 0) v := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ dist_nonneg
  have hr0 : 0 ≤ r := hr ▸ dist_nonneg
  rw [← hr] at hrη ⊢
  rcases eq_or_lt_of_le hr0 with hrz | hrpos
  · -- the case `d(x,v) = 0`
    have hL : upProd γ η = 0 := upProd_eq_zero_right hγ hηg h0 (by rw [hrη, ← hrz])
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * a ^ 2 / 2 < ε := by
      have hc : Tendsto (fun t : ℝ => t * a ^ 2 / 2) (𝓝[>] (0 : ℝ)) (𝓝 (0 * a ^ 2 / 2)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
      rw [zero_mul, zero_div] at hc
      exact (tendsto_order.1 hc).2 ε hε
    filter_upwards [hI, hsmall] with t ht hts
    have ht0 : 0 < t := ht.1
    have hd : dist (γ t) v ≤ t * a := by
      have h1 := dist_triangle (γ t) (γ 0) v
      rw [dist_comm (γ t) (γ 0), hγ.dist_zero_left ⟨ht.1.le, ht.2⟩, ← ha, ← hr, ← hrz,
        add_zero] at h1
      exact h1
    have hd2 : dist (γ t) v ^ 2 ≤ (t * a) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [hL, neg_zero, zero_add, ← hrz, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ht0 (sub_pos.2 hts)]
  · -- the case `d(x,v) > 0`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = upProd γ η - ε / 2 := ⟨_, rfl⟩
    have hcL : c < upProd γ η := by rw [hc]; linarith
    obtain ⟨δ, hδ, hΘ⟩ := exists_delta_of_lt_upProd hγ hηg h0 hcL
    obtain ⟨s, hs0, hsδ, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s < δ ∧ s ≤ 1 :=
      ⟨min (δ / 2) 1, lt_min (by positivity) one_pos,
        lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
    have hB : dist (η 0) (η s) = s * r := by rw [hηg.dist_zero_left hs, hrη]
    have hw0 : dist (γ 0) (η s) = s * r := by rw [h0, hB]
    have hwv : dist (η s) v = (1 - s) * r := by rw [← hη1, hηg.dist_one_right hs, hrη]
    have hγt := tendsto_geodesic_zero hγ
    have h1 : Tendsto (fun t => dist (γ t) v) (𝓝[>] (0 : ℝ)) (𝓝 r) := by
      have h := hγt.dist (tendsto_const_nhds (x := v))
      rwa [← hr] at h
    have h2 : Tendsto (fun t => dist (γ t) (η s)) (𝓝[>] (0 : ℝ)) (𝓝 (s * r)) := by
      have h := hγt.dist (tendsto_const_nhds (x := η s))
      rwa [hw0] at h
    have hsr : 0 < s * r := mul_pos hs0 hrpos
    have hden : s * r + s * r ≠ 0 := by positivity
    have hQ : Tendsto (fun t => (dist (γ t) v + r) / (dist (γ t) (η s) + s * r))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r + r) / (s * r + s * r))) :=
      (h1.add tendsto_const_nhds).div (h2.add tendsto_const_nhds) hden
    have hlin : Tendsto (fun t : ℝ => t * a ^ 2 / 2 - s * c) (𝓝[>] (0 : ℝ))
        (𝓝 (0 * a ^ 2 / 2 - s * c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
    have hprod := hlin.mul hQ
    have hval : (0 * a ^ 2 / 2 - s * c) * ((r + r) / (s * r + s * r)) = -c := by
      field_simp
      ring
    rw [hval] at hprod
    have hev := (tendsto_order.1 hprod).2 (-upProd γ η + ε) (by rw [hc]; linarith)
    have hIδ : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
    filter_upwards [hI, hIδ, hev] with t ht htδ hlt
    refine le_trans ?_ hlt.le
    have ht0 : 0 < t := ht.1
    have hΘt := hΘ t htδ s ⟨hs0, hsδ⟩
    have hA : dist (γ 0) (γ t) = t * a := by rw [hγ.dist_zero_left ⟨ht.1.le, ht.2⟩, ha]
    have hstep1 : dist (γ t) v - r ≤ dist (γ t) (η s) - s * r := by
      have h := dist_triangle (γ t) (η s) v
      rw [hwv] at h
      linarith
    have hts : 0 < 2 * t * s := by positivity
    unfold Theta at hΘt
    rw [hA, hB, lt_div_iff₀ hts] at hΘt
    have hP0 : 0 ≤ dist (γ t) v := dist_nonneg
    have hW0 : 0 ≤ dist (γ t) (η s) := dist_nonneg
    generalize dist (γ t) v = P at *
    generalize dist (γ t) (η s) = W at *
    have hden' : 0 < W + s * r := by linarith
    have hPr : 0 < P + r := by linarith
    -- Steps 1–3 of the paper's proof
    have k1 : (P - r) * (P + r) ≤ (W - s * r) * (P + r) :=
      mul_le_mul_of_nonneg_right hstep1 hPr.le
    have k2 : (W - s * r) * (W + s * r) ≤ (t ^ 2 * a ^ 2 - 2 * t * s * c) := by nlinarith
    have key : (P ^ 2 - r ^ 2) * (W + s * r) ≤ (t ^ 2 * a ^ 2 - 2 * t * s * c) * (P + r) := by
      have k3 := mul_le_mul_of_nonneg_right k1 hden'.le
      have k4 := mul_le_mul_of_nonneg_right k2 hPr.le
      nlinarith
    have hid : (t * a ^ 2 / 2 - s * c) * ((P + r) / (W + s * r)) - (P ^ 2 - r ^ 2) / (2 * t)
        = ((t ^ 2 * a ^ 2 - 2 * t * s * c) * (P + r) - (P ^ 2 - r ^ 2) * (W + s * r))
          / (2 * t * (W + s * r)) := by
      field_simp
    have hnn : 0 ≤ ((t ^ 2 * a ^ 2 - 2 * t * s * c) * (P + r) - (P ^ 2 - r ^ 2) * (W + s * r))
          / (2 * t * (W + s * r)) :=
      div_nonneg (sub_nonneg.2 key) (by positivity)
    linarith

/-- The quotient of Lemma `cp:firstvar` is bounded below near `0`. -/
theorem firstvar_quotient_ge {γ : ℝ → X} {v : X} (hγ : IsGeodesic γ) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    -(dist (γ 0) v * dist (γ 0) (γ 1)) ≤ (dist (γ t) v ^ 2 - dist (γ 0) v ^ 2) / (2 * t) := by
  have ht0 : 0 < t := ht.1
  have h1 := dist_triangle (γ 0) (γ t) v
  rw [hγ.dist_zero_left ⟨ht.1.le, ht.2⟩] at h1
  have hP0 : 0 ≤ dist (γ t) v := dist_nonneg
  have hr0 : 0 ≤ dist (γ 0) v := dist_nonneg
  have ha0 : 0 ≤ dist (γ 0) (γ 1) := dist_nonneg
  rw [le_div_iff₀ (by positivity)]
  generalize dist (γ t) v = P at *
  generalize dist (γ 0) v = r at *
  generalize dist (γ 0) (γ 1) = a at *
  have hta : 0 ≤ t * a := mul_nonneg ht0.le ha0
  rcases le_total (t * a) r with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) hP0, mul_nonneg hr0 hta]
  · nlinarith [mul_nonneg hr0 hta, mul_nonneg hr0 (sub_nonneg.2 h), sq_nonneg P]

/-- **Lemma `cp:firstvar`** (`cp:eq-firstvar`), with the upper limit in `ℝ`:
`limsup_{t↓0} (d²(γ t, v) - d²(x, v)) / (2t) ≤ -⟨γ,η⟩_up`. -/
theorem cp_firstvar {γ η : ℝ → X} {v : X} (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v) :
    Filter.limsup (fun t : ℝ => (dist (γ t) v ^ 2 - dist (γ 0) v ^ 2) / (2 * t))
      (𝓝[>] (0 : ℝ)) ≤ -upProd γ η := by
  have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
  have hcob : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun t : ℝ => (dist (γ t) v ^ 2 - dist (γ 0) v ^ 2) / (2 * t)) :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ))
      (x := -(dist (γ 0) v * dist (γ 0) (γ 1)))
      (Filter.eventually_of_mem hI fun _ ht => firstvar_quotient_ge hγ ht)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact Filter.limsup_le_of_le hcob (cp_firstvar_eventually hγ hη hε)

/-! ### Lemma `cp:CS` -/

/-- The planar inequality in the proof of Lemma `cp:CS` (`cp:eq-CS1`): for `a_y, a_z ≥ 0`,
angles `α', β', θ ∈ [0,π]` with `θ ≤ α' + β'`,
`a_y cos α' + a_z cos β' ≤ (a_y² + a_z² + 2 a_y a_z cos θ)^{1/2}`. -/
theorem cs_planar {ay az α β θ : ℝ} (hay : 0 ≤ ay) (haz : 0 ≤ az)
    (hα : α ∈ Icc (0 : ℝ) Real.pi) (hβ : β ∈ Icc (0 : ℝ) Real.pi)
    (hθ : θ ∈ Icc (0 : ℝ) Real.pi) (hsum : θ ≤ α + β) :
    ay * Real.cos α + az * Real.cos β
      ≤ Real.sqrt (ay ^ 2 + az ^ 2 + 2 * ay * az * Real.cos θ) := by
  -- `α'' = min α θ`, `β'' = θ - α''`
  have h1 : Real.cos α ≤ Real.cos (min α θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_min hα.1 hθ.1) hα.2 (min_le_left _ _)
  have hβ'' : θ - min α θ ≤ β := by
    rcases le_total α θ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [hβ.1]
  have h2 : Real.cos β ≤ Real.cos (θ - min α θ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 (min_le_right _ _)) hβ.2 hβ''
  have h3 : ay * Real.cos α + az * Real.cos β
      ≤ ay * Real.cos (min α θ) + az * Real.cos (θ - min α θ) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hay) (mul_le_mul_of_nonneg_left h2 haz)
  refine h3.trans ?_
  rw [Real.cos_sub]
  have hcs := Real.sin_sq_add_cos_sq (min α θ)
  have hcs' := Real.sin_sq_add_cos_sq θ
  generalize Real.cos (min α θ) = c at *
  generalize Real.sin (min α θ) = s at *
  generalize Real.cos θ = C at *
  generalize Real.sin θ = S at *
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg ((ay + az * C) * s - az * S * c), sq_nonneg az, sq_nonneg ay,
    mul_nonneg (sq_nonneg az) (sq_nonneg s), mul_nonneg (sq_nonneg az) (sq_nonneg c)]

/-- **Lemma `cp:CS`** (`cp:eq-CS`).  If LAC holds at `x`, then for all geodesics `γ_y`,
`γ_z`, `γ_v` emanating from `x`,
`⟨γ_y,γ_v⟩_up + ⟨γ_z,γ_v⟩_up ≥ -d(x,v) Δ(γ_y,γ_z)`. -/
theorem cp_CS {x : X} (hLAC : LAC x) {γy γz γv : ℝ → X} (hy : IsGeodesic γy)
    (hz : IsGeodesic γz) (hv : IsGeodesic γv) (h0y : γy 0 = x) (h0z : γz 0 = x)
    (h0v : γv 0 = x) :
    -(dist (γv 0) (γv 1) * Real.sqrt (DeltaSq γy γz)) ≤ upProd γy γv + upProd γz γv := by
  have eyv : γy 0 = γv 0 := by rw [h0y, h0v]
  have ezv : γz 0 = γv 0 := by rw [h0z, h0v]
  have eyz : γy 0 = γz 0 := by rw [h0y, h0z]
  have hay : 0 ≤ dist (γy 0) (γy 1) := dist_nonneg
  have haz : 0 ≤ dist (γz 0) (γz 1) := dist_nonneg
  have hav : 0 ≤ dist (γv 0) (γv 1) := dist_nonneg
  rcases eq_or_lt_of_le hav with hv0 | hvpos
  · rw [upProd_eq_zero_right hy hv eyv hv0.symm, upProd_eq_zero_right hz hv ezv hv0.symm,
      ← hv0]
    simp
  rcases eq_or_lt_of_le hay with hy0 | hypos
  · have hD : DeltaSq γy γz = dist (γz 0) (γz 1) ^ 2 := by
      unfold DeltaSq
      rw [upProd_eq_zero_left hy hz eyz hy0.symm, ← hy0]
      ring
    rw [hD, Real.sqrt_sq haz, upProd_eq_zero_left hy hv eyv hy0.symm, zero_add]
    have h := (abs_le.1 (abs_upProd_le hz hv ezv)).1
    linarith [mul_comm (dist (γz 0) (γz 1)) (dist (γv 0) (γv 1))]
  rcases eq_or_lt_of_le haz with hz0 | hzpos
  · have hD : DeltaSq γy γz = dist (γy 0) (γy 1) ^ 2 := by
      unfold DeltaSq
      rw [upProd_eq_zero_right hy hz eyz hz0.symm, ← hz0]
      ring
    rw [hD, Real.sqrt_sq hay, upProd_eq_zero_left hz hv ezv hz0.symm, add_zero]
    have h := (abs_le.1 (abs_upProd_le hy hv eyv)).1
    linarith [mul_comm (dist (γy 0) (γy 1)) (dist (γv 0) (γv 1))]
  -- all three geodesics are nonconstant
  have hlac := hLAC γy γv γz hy hv hz h0y h0v h0z hypos hvpos hzpos
  rw [upAngle_comm γv γz] at hlac
  have hα := upAngle_mem γy γv
  have hβ := upAngle_mem γz γv
  have hθ := upAngle_mem γy γz
  have hpl := cs_planar hay haz
    (α := Real.pi - upAngle γy γv) (β := Real.pi - upAngle γz γv) (θ := upAngle γy γz)
    ⟨by linarith [hα.2], by linarith [hα.1]⟩ ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ hθ
    (by linarith)
  rw [Real.cos_pi_sub, Real.cos_pi_sub] at hpl
  have hD : DeltaSq γy γz = dist (γy 0) (γy 1) ^ 2 + dist (γz 0) (γz 1) ^ 2
      + 2 * dist (γy 0) (γy 1) * dist (γz 0) (γz 1) * Real.cos (upAngle γy γz) := by
    unfold DeltaSq
    rw [upProd_eq_cos_upAngle hy hz eyz hypos hzpos]
    ring
  rw [hD, upProd_eq_cos_upAngle hy hv eyv hypos hvpos,
    upProd_eq_cos_upAngle hz hv ezv hzpos hvpos]
  have hmul := mul_le_mul_of_nonneg_left hpl hav
  linarith

/-! ### Definition `cp:def-G` and Lemma `cp:deriv` -/

/-- **Definition `cp:def-G`**: the geometric hypothesis `(G_κ)` on `A`.  LAC holds at every
point of `A`, and for all `x, y ∈ A`, every geodesic `γ` from `x` to `y` and every observer
`v ∈ A^g` the function `t ↦ ½ d²(γ t, v) - (κ/2) d²(x,y) t²` is concave on `[0,1]`. -/
structure GeomHyp (κ : ℝ) (A : Set X) : Prop where
  /-- `κ ≥ 0`. -/
  nonneg : 0 ≤ κ
  /-- The local angle condition at every point of `A`. -/
  lac : ∀ x ∈ A, LAC x
  /-- `κ`-concavity of `½ d²(·, v)` along geodesics between points of `A`, for observers in
  the geodesic cover. -/
  concave : ∀ γ : ℝ → X, IsGeodesic γ → γ 0 ∈ A → γ 1 ∈ A → ∀ v ∈ geodCover A,
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2)

/-- The hypothesis passes to subsets. -/
theorem GeomHyp.mono {κ : ℝ} {A B : Set X} (h : GeomHyp κ B) (hAB : A ⊆ B) : GeomHyp κ A :=
  ⟨h.nonneg, fun x hx => h.lac x (hAB hx),
    fun γ hγ h0 h1 v hv => h.concave γ hγ (hAB h0) (hAB h1) v (geodCover_mono hAB hv)⟩

/-- Three-point form of concavity on `[0,1]`: for `0 ≤ p < r ≤ 1` and `p ≤ q ≤ r`,
`(r - p) f(q) ≥ (r - q) f(p) + (q - p) f(r)`. -/
theorem concaveOn_three {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {p q r : ℝ}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r ≤ 1) (hpr : p < r) :
    (r - q) * f p + (q - p) * f r ≤ (r - p) * f q := by
  have hrp : 0 < r - p := sub_pos.2 hpr
  have hpm : p ∈ Icc (0 : ℝ) 1 := ⟨hp, by linarith⟩
  have hrm : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hr⟩
  have hsum : (r - q) / (r - p) + (q - p) / (r - p) = 1 := by
    field_simp
    ring
  have h := hf.2 hpm hrm (div_nonneg (sub_nonneg.2 hqr) hrp.le)
    (div_nonneg (sub_nonneg.2 hpq) hrp.le) hsum
  have hne : r - p ≠ 0 := hrp.ne'
  have e : ((r - q) / (r - p)) • p + ((q - p) / (r - p)) • r = q := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hrp.le
  have e2 : (r - p) * ((r - q) / (r - p) * f p + (q - p) / (r - p) * f r)
      = (r - q) * f p + (q - p) * f r := by
    field_simp
  linarith

/-- For a concave function on `[0,1]`: if `f(s) - f(0) ≤ s m` for arbitrarily small `s > 0`
then `f(t') - f(t) ≤ (t' - t) m` for all `0 ≤ t ≤ t' ≤ 1`. -/
theorem concaveOn_secant_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {m : ℝ}
    (hm : ∃ᶠ s in 𝓝[>] (0 : ℝ), f s - f 0 ≤ s * m) {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t')
    (ht' : t' ≤ 1) : f t' - f t ≤ (t' - t) * m := by
  rcases eq_or_lt_of_le htt' with rfl | hlt
  · simp
  rcases eq_or_lt_of_le ht with rfl | htpos
  · -- `t = 0`
    obtain ⟨s, hs, hs0, hst'⟩ := (hm.and_eventually (Ioo_mem_nhdsGT hlt)).exists
    have h3 := concaveOn_three hf (p := 0) (q := s) (r := t') le_rfl hs0.le hst'.le ht' hlt
    have h4 : s * (f t' - f 0) ≤ s * (t' * m) := by
      have := mul_le_mul_of_nonneg_left hs hlt.le
      nlinarith
    have h5 := le_of_mul_le_mul_left h4 hs0
    linarith
  · -- `t > 0`
    obtain ⟨s, hs, hs0, hst⟩ := (hm.and_eventually (Ioo_mem_nhdsGT htpos)).exists
    have h3 := concaveOn_three hf (p := 0) (q := s) (r := t) le_rfl hs0.le hst.le
      (by linarith) htpos
    have h3' := concaveOn_three hf (p := 0) (q := t) (r := t') le_rfl htpos.le hlt.le ht'
      (by linarith)
    -- `f t - f 0 ≤ t m`
    have h4 : s * (f t - f 0) ≤ s * (t * m) := by
      have := mul_le_mul_of_nonneg_left hs htpos.le
      nlinarith
    have h5 := le_of_mul_le_mul_left h4 hs0
    have h6 : t * (f t' - f t) ≤ t * ((t' - t) * m) := by
      have := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hlt.le)
      nlinarith
    exact le_of_mul_le_mul_left h6 htpos

/-- **Lemma `cp:deriv`, estimate `cp:eq-deriv0` in secant (integrated) form.**  Let `γ` be a
geodesic from `x` to `y`, `κ ≥ 0`, and let `t ↦ ½ d²(γ t, v) - (κ/2) d²(x,y) t²` be concave
on `[0,1]`.  Then for every geodesic `η` from `x` to `v` and all `0 ≤ t ≤ t' ≤ 1`,
`½ d²(γ t', v) - ½ d²(γ t, v) ≤ (t' - t) (-⟨γ,η⟩_up) + (κ/2) d²(x,y) (t'² - t²)`. -/
theorem cp_deriv0_secant {γ η : ℝ → X} {v : X} {κ : ℝ} (hκ : 0 ≤ κ) (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2))
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ 1) :
    1 / 2 * dist (γ t') v ^ 2 - 1 / 2 * dist (γ t) v ^ 2
      ≤ (t' - t) * (-upProd γ η) + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t' ^ 2 - t ^ 2) := by
  have key : ∀ ε : ℝ, 0 < ε →
      (1 / 2 * dist (γ t') v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t' ^ 2)
        - (1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2)
        ≤ (t' - t) * (-upProd γ η + ε) := by
    intro ε hε
    refine concaveOn_secant_le hconc ?_ ht htt' ht'
    refine Filter.Eventually.frequently ?_
    filter_upwards [cp_firstvar_eventually hγ hη hε, self_mem_nhdsWithin] with s hs hs0
    have hs0' : (0 : ℝ) < s := hs0
    rw [div_le_iff₀ (by positivity)] at hs
    have hq : 0 ≤ κ / 2 * dist (γ 0) (γ 1) ^ 2 * s ^ 2 := by positivity
    show 1 / 2 * dist (γ s) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * s ^ 2
        - (1 / 2 * dist (γ 0) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * 0 ^ 2)
        ≤ s * (-upProd γ η + ε)
    nlinarith
  have hlim : (1 / 2 * dist (γ t') v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t' ^ 2)
        - (1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2)
        ≤ (t' - t) * (-upProd γ η) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (ε / (t' - t + 1)) (by have := sub_nonneg.2 htt'; positivity)
    have hfrac : (t' - t) * (ε / (t' - t + 1)) ≤ ε := by
      have hpos : 0 < t' - t + 1 := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith
    linarith
  linarith

/-- **Lemma `cp:deriv`, estimate `cp:eq-deriv` in secant (integrated) form**: if in addition
LAC holds at `x`, then for every geodesic `γ_z` emanating from `x`,
`½ d²(γ t', v) - ½ d²(γ t, v)
  ≤ (t' - t) (⟨γ_z,η⟩_up + d(x,v) Δ(γ,γ_z)) + (κ/2) d²(x,y) (t'² - t²)`. -/
theorem cp_deriv_secant {γ η γz : ℝ → X} {v : X} {κ : ℝ} (hκ : 0 ≤ κ) (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v) (hLAC : LAC (γ 0)) (hz : IsGeodesic γz)
    (hz0 : γz 0 = γ 0)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2))
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ 1) :
    1 / 2 * dist (γ t') v ^ 2 - 1 / 2 * dist (γ t) v ^ 2
      ≤ (t' - t) * (upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz))
        + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t' ^ 2 - t ^ 2) := by
  have h1 := cp_deriv0_secant hκ hγ hη hconc ht htt' ht'
  have hcs := cp_CS hLAC hγ hz hη.1 rfl hz0 hη.2.1
  rw [hη.2.1, hη.2.2] at hcs
  have h2 := mul_le_mul_of_nonneg_left
    (show -upProd γ η ≤ upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz) by linarith)
    (sub_nonneg.2 htt')
  linarith

/-- **Lemma `cp:deriv`, `cp:eq-deriv0`** as in the paper: at every `t ∈ (0,1)` where
`r ↦ ½ d²(γ r, v)` has a derivative `g'`,
`g' ≤ -⟨γ,η⟩_up + t κ d²(x,y)`. -/
theorem cp_deriv0 {γ η : ℝ → X} {v : X} {κ : ℝ} (hκ : 0 ≤ κ) (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2))
    {t g' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hg : HasDerivAt (fun r : ℝ => 1 / 2 * dist (γ r) v ^ 2) g' t) :
    g' ≤ -upProd γ η + t * κ * dist (γ 0) (γ 1) ^ 2 := by
  have hslope : Tendsto (slope (fun r : ℝ => 1 / 2 * dist (γ r) v ^ 2) t) (𝓝[>] t) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1 (hg.hasDerivWithinAt (s := Ioi t))
  have hrhs : Tendsto (fun r : ℝ => -upProd γ η + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (r + t))
      (𝓝[>] t) (𝓝 (-upProd γ η + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t + t))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) t)
  have hle : slope (fun r : ℝ => 1 / 2 * dist (γ r) v ^ 2) t
      ≤ᶠ[𝓝[>] t] fun r : ℝ => -upProd γ η + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (r + t) := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with r hr
    have hsec := cp_deriv0_secant hκ hγ hη hconc ht.1.le hr.1.le hr.2.le
    have hpos : 0 < r - t := sub_pos.2 hr.1
    rw [slope_def_field, div_le_iff₀ hpos]
    nlinarith
  have h := le_of_tendsto_of_tendsto hslope hrhs hle
  linarith

/-- **Lemma `cp:deriv`, `cp:eq-deriv`** as in the paper: with LAC at `x`, at every
`t ∈ (0,1)` where `r ↦ ½ d²(γ r, v)` has a derivative `g'`,
`g' ≤ ⟨γ_z,η⟩_up + d(x,v) Δ(γ,γ_z) + t κ d²(x,y)`. -/
theorem cp_deriv {γ η γz : ℝ → X} {v : X} {κ : ℝ} (hκ : 0 ≤ κ) (hγ : IsGeodesic γ)
    (hη : IsGeodesicBetween η (γ 0) v) (hLAC : LAC (γ 0)) (hz : IsGeodesic γz)
    (hz0 : γz 0 = γ 0)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => 1 / 2 * dist (γ t) v ^ 2 - κ / 2 * dist (γ 0) (γ 1) ^ 2 * t ^ 2))
    {t g' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hg : HasDerivAt (fun r : ℝ => 1 / 2 * dist (γ r) v ^ 2) g' t) :
    g' ≤ upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz)
      + t * κ * dist (γ 0) (γ 1) ^ 2 := by
  have h1 := cp_deriv0 hκ hγ hη hconc ht hg
  have hcs := cp_CS hLAC hγ hz hη.1 rfl hz0 hη.2.1
  rw [hη.2.1, hη.2.2] at hcs
  linarith

/-- **Lemma `cp:deriv`, last sentence, secant form**: under `(G_κ)` on `A`, the estimate
`cp:eq-deriv` holds for all `x, y ∈ A`, `v ∈ A^g`, `z ∈ X` and all geodesics. -/
theorem GeomHyp.deriv_secant {κ : ℝ} {A : Set X} (hG : GeomHyp κ A) {γ η γz : ℝ → X} {v : X}
    (hγ : IsGeodesic γ) (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A) (hv : v ∈ geodCover A)
    (hη : IsGeodesicBetween η (γ 0) v) (hz : IsGeodesic γz) (hz0 : γz 0 = γ 0)
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ 1) :
    1 / 2 * dist (γ t') v ^ 2 - 1 / 2 * dist (γ t) v ^ 2
      ≤ (t' - t) * (upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz))
        + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t' ^ 2 - t ^ 2) :=
  cp_deriv_secant hG.nonneg hγ hη (hG.lac _ h0) hz hz0 (hG.concave γ hγ h0 h1 v hv) ht htt' ht'

/-- **Lemma `cp:deriv`, last sentence**, derivative form. -/
theorem GeomHyp.deriv {κ : ℝ} {A : Set X} (hG : GeomHyp κ A) {γ η γz : ℝ → X} {v : X}
    (hγ : IsGeodesic γ) (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A) (hv : v ∈ geodCover A)
    (hη : IsGeodesicBetween η (γ 0) v) (hz : IsGeodesic γz) (hz0 : γz 0 = γ 0)
    {t g' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hg : HasDerivAt (fun r : ℝ => 1 / 2 * dist (γ r) v ^ 2) g' t) :
    g' ≤ upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz)
      + t * κ * dist (γ 0) (γ 1) ^ 2 :=
  cp_deriv hG.nonneg hγ hη (hG.lac _ h0) hz hz0 (hG.concave γ hγ h0 h1 v hv) ht hg

/-! ### The weaker geometric hypothesis used in Theorem 8.4 -/

open MeasureTheory

/-- Squared distance along a geodesic is absolutely continuous. This fact does not
require LAC or semiconcavity of squared distance. -/
theorem sqDist_absolutelyContinuous {γ : ℝ → X} (hγ : IsGeodesic γ) (v : X) :
    AbsolutelyContinuousOnInterval (fun t ↦ 1 / 2 * dist (γ t) v ^ 2) 0 1 := by
  have hd := (LipschitzWith.dist_left v).comp_lipschitzOnWith hγ.lipschitzOnWith
  have ha : AbsolutelyContinuousOnInterval (fun t ↦ dist (γ t) v) 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    simpa [uIcc_of_le zero_le_one, Function.comp_def] using hd
  simpa only [pow_two] using (ha.fun_mul ha).const_mul (1 / 2)

/-- Paper A1 of Theorem 8.4: only the a.e. geometric derivative estimate (5.17),
with nonnegative constant. No local angle or semiconcavity hypothesis is imposed. -/
structure DerivGeomHyp (κ : ℝ) (A : Set X) : Prop where
  nonneg : 0 ≤ κ
  bound : ∀ (γ η γz : ℝ → X) (v : X), IsGeodesic γ → γ 0 ∈ A → γ 1 ∈ A →
    v ∈ geodCover A → IsGeodesicBetween η (γ 0) v → IsGeodesic γz → γz 0 = γ 0 →
    ∀ᵐ t ∂volume, ∀ g' : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun r ↦ 1 / 2 * dist (γ r) v ^ 2) g' t →
      g' ≤ upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz)
        + t * κ * dist (γ 0) (γ 1) ^ 2

/-- The full geometric hypothesis of Section 5 implies the weaker paper A1. -/
theorem GeomHyp.toDerivGeomHyp {κ : ℝ} {A : Set X} (hG : GeomHyp κ A) :
    DerivGeomHyp κ A := by
  refine ⟨hG.nonneg, ?_⟩
  intro γ η γz v hγ h0 h1 hv hη hz hz0
  exact Filter.Eventually.of_forall fun _ _ ht hg ↦ hG.deriv hγ h0 h1 hv hη hz hz0 ht hg

/-- Integrating paper A1 gives the secant estimate used by the discrete EVI proof.
Absolute continuity and a.e. differentiability follow from the geodesic property. -/
theorem DerivGeomHyp.deriv_secant {κ : ℝ} {A : Set X} (hG : DerivGeomHyp κ A)
    {γ η γz : ℝ → X} {v : X} (hγ : IsGeodesic γ) (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A)
    (hv : v ∈ geodCover A) (hη : IsGeodesicBetween η (γ 0) v)
    (hz : IsGeodesic γz) (hz0 : γz 0 = γ 0) {t t' : ℝ}
    (ht : 0 ≤ t) (htt' : t ≤ t') (ht' : t' ≤ 1) :
    1 / 2 * dist (γ t') v ^ 2 - 1 / 2 * dist (γ t) v ^ 2 ≤
      (t' - t) * (upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz)) +
        κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t' ^ 2 - t ^ 2) := by
  let f : ℝ → ℝ := fun r ↦ 1 / 2 * dist (γ r) v ^ 2
  let a := upProd γz η + dist (γ 0) v * Real.sqrt (DeltaSq γ γz)
  have hac : AbsolutelyContinuousOnInterval f 0 1 := sqDist_absolutelyContinuous hγ v
  have hac' : AbsolutelyContinuousOnInterval f t t' := hac.mono (by
    rw [uIcc_of_le htt', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ht ht')
  have hi : IntervalIntegrable (fun r ↦ a + r * κ * dist (γ 0) (γ 1) ^ 2)
      volume t t' := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hb : deriv f ≤ᵐ[volume.restrict (Icc t t')]
      (fun r ↦ a + r * κ * dist (γ 0) (γ 1) ^ 2) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [hac.ae_differentiableAt, hG.bound γ η γz v hγ h0 h1 hv hη hz hz0,
      (show ∀ᵐ r : ℝ ∂volume, r ≠ 0 from by simp [ae_iff]),
      (show ∀ᵐ r : ℝ ∂volume, r ≠ 1 from by simp [ae_iff])]
      with r hr hb hr0 hr1 hrtt'
    have hrunit : r ∈ Icc (0 : ℝ) 1 := ⟨ht.trans hrtt'.1, hrtt'.2.trans ht'⟩
    exact hb _ ⟨lt_of_le_of_ne hrunit.1 (Ne.symm hr0), lt_of_le_of_ne hrunit.2 hr1⟩
      (hr (by simpa only [uIcc_of_le zero_le_one] using hrunit)).hasDerivAt
  have hle := intervalIntegral.integral_mono_ae_restrict htt'
    hac'.intervalIntegrable_deriv hi hb
  rw [hac'.integral_deriv_eq_sub] at hle
  have heq : (∫ r in t..t', a + r * κ * dist (γ 0) (γ 1) ^ 2) =
      (t' - t) * a + κ / 2 * dist (γ 0) (γ 1) ^ 2 * (t' ^ 2 - t ^ 2) := by
    have hlin : IntervalIntegrable (fun r ↦ r * κ * dist (γ 0) (γ 1) ^ 2)
        volume t t' := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin]
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [heq] at hle
  exact hle

end EVIPaper.Sec5
