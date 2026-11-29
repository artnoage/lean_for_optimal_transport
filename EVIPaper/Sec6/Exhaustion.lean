module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Comparison
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec6.Comparison
public import EVIPaper.Sec6.EVILimits

/-!
# Section 6.3–6.4: the exhaustion argument (Proposition `hk:cauchy`, Theorem `hk:main`)

Paper: `sec-hk-unbdd.tex`, Proposition `hk:cauchy` and the proof of Theorem `hk:main`.

The proof of Theorem `hk:main` uses the measures only through a short list of facts.  This
file states that list as the structure `Exhaustion φ λ` on a complete metric space and
**proves** from it everything the theorem asserts.  The results of Muratori–Savaré that the
paper quotes at this point (Proposition `prelim:EVIprop`: contraction, uniqueness,
monotonicity of the energy, the exponential form; stability and the construction of the
flow) are theorems of the Section 2 layer (`EVIPaper/Sec2/MS/`), so no theorem of this file
has a hypothesis standing for a result of \cite{MuS20}.

## The structure `Exhaustion φ λ` (interface fields, with the paper label each stands for)

* `XR R` — the subset `𝓜(Ω_R)`; `closed`: it is closed; `mono`: it increases with `R`.
* `S R` with `flow` — the `EVI_λ` flow of the restricted functional on `XR R`
  (Theorem `cp:main` on `Ω_R` and Lemma `prelim:normalise`), for `R ≥ Rmin`.
* `P R`, `tail R` with `P_mem`, `tail_nonneg`, `tail_tendsto`, `trunc_dist`, `trunc_energy`
  — the truncation and its two estimates (Lemma `prelim:trunc`: `prelim:eq-truncHK`, resp.
  `prelim:eq-truncSHK` and `prelim:eq-truncEs`), with constants `δ`, `K`.
* `tight` — Proposition `hk:tight` (resp. `shk:tight`): for data in `XR R₀ ∩ dom φ` and
  `T > 0`, the tails `tail R (S R' t x)` are at most `C₁/R` uniformly in `R' ≥ R ≥ R₁` and
  `t ≤ T`, and the energies stay above `φ(x) - D`.
* `neverBot` — `φ > -∞`.

A lower bound for the energy on bounded sets is **not** among the hypotheses (see
the project's working notes (not part of this repository), Findings).

## Proved here

* `Exhaustion.cauchy` — Proposition `hk:cauchy`, rate `R^{-1/6}` (from Lemma
  `hk:comparison`, Sec6 `hk_comparison_rate`).
* `Exhaustion.limitCurve` and its properties: limit of `S R t x` as `R → ∞`, initial value,
  energy bound, continuity, the rate.
* `Exhaustion.limitCurve_isEVISolution` — the limit is an `EVI_λ` solution of `φ` on the
  whole space (observers first in `⋃ XR`, by Fatou; then in `dom φ`, by truncation).
* `Exhaustion.main` — the flow on `closure (dom φ)` (Sec2 `ms_cor_3_8`, the stability of
  solutions under contraction), uniqueness, contraction, the convergence `hk:eq-exhaust` and
  the rate for data in `⋃ XR ∩ dom φ`.
* `HKExhaustion`, `hk_main` — the instance for an `HKSpace`: `δ = 1`, `K = e₀⁻`.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X]

/-- **The abstract setting of the proof of Theorem `hk:main`.**  `φ` is the energy on the
whole space, `XR R` the measures on `Ω_R`, `S R` the flow there, `P R` the truncation and
`tail R x` the mass of `x` outside `B̄_R`. -/
structure Exhaustion (φ : X → EReal) (lam : ℝ) where
  /-- `XR R = 𝓜(Ω_R)` (resp. `𝓟(Ω_R)`), as a subset of the whole space. -/
  XR : ℝ → Set X
  /-- `S R t x = S^R_t x`, the flow on `XR R`. -/
  S : ℝ → ℝ → X → X
  /-- The truncation `P_R` (resp. the normalised restriction `P̃_R`). -/
  P : ℝ → X → X
  /-- `tail R x = x(Ω ∖ B̄_R)`. -/
  tail : ℝ → X → ℝ
  /-- The radius from which `Ω_R` has nonempty interior. -/
  Rmin : ℝ
  /-- The constant `δ` in the distance estimate of the truncation. -/
  δ : ℝ
  /-- The constant `K` in the energy estimate of the truncation. -/
  K : ℝ
  K_nonneg : 0 ≤ K
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `XR R` is closed (`𝓜(Ω_R)` is narrowly closed in `𝓜(Ω)`). -/
  closed : ∀ R : ℝ, IsClosed (XR R)
  /-- The sets `XR R` increase. -/
  mono : ∀ R R' : ℝ, R ≤ R' → XR R ⊆ XR R'
  /-- **Theorem `cp:main` on `Ω_R`, with Lemma `prelim:normalise`**: `S R` is an `EVI_λ` flow
  of the restricted functional on `XR R`. -/
  flow : ∀ R : ℝ, Rmin ≤ R → IsEVIFlow (restrictTo φ (XR R)) lam (XR R) (S R)
  /-- The truncation maps into `XR R`. -/
  P_mem : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, P R x ∈ XR R
  tail_nonneg : ∀ (R : ℝ) (x : X), 0 ≤ tail R x
  /-- The tail of a fixed measure tends to zero. -/
  tail_tendsto : ∀ x : X, Tendsto (fun R : ℝ => tail R x) atTop (𝓝 0)
  /-- **Lemma `prelim:trunc`, distance** (`prelim:eq-truncHK` with `δ = 1`,
  `prelim:eq-truncSHK` with `δ = π/2`). -/
  trunc_dist : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, dist (P R x) x ^ 2 ≤ δ ^ 2 * tail R x
  /-- **Lemma `prelim:trunc`, energy** (`prelim:eq-truncHK` with `K = e₀⁻`,
  `prelim:eq-truncEs` with `K = ω`). -/
  trunc_energy : ∀ R : ℝ, Rmin ≤ R → ∀ x ∈ dom φ,
    φ (P R x) ≤ φ x + ((K * tail R x : ℝ) : EReal)
  /-- **Proposition `hk:tight`** (resp. `shk:tight`): uniform tightness of the flows and a
  common lower bound for their energies. -/
  tight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ x ∈ XR R₀ ∩ dom φ, ∀ T : ℝ, 0 < T →
    ∃ C₁ D R₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ D ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
      (∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T, tail R (S R' t x) ≤ C₁ / R) ∧
      (∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, (φ x).toReal - D ≤ (φ (S R t x)).toReal)

namespace Exhaustion

variable {φ : X → EReal} {lam : ℝ}

/-- The truncation of a point of finite energy has finite energy. -/
theorem P_dom (E : Exhaustion φ lam) {R : ℝ} (hR : E.Rmin ≤ R) {x : X} (hx : x ∈ dom φ) :
    E.P R x ∈ E.XR R ∩ dom φ :=
  ⟨E.P_mem R hR x, (toReal_le_of_le_add_coe E.neverBot hx (E.trunc_energy R hR x hx)).1⟩

theorem dist_P_le (E : Exhaustion φ lam) {R : ℝ} (hR : E.Rmin ≤ R) (x : X) :
    dist (E.P R x) x ≤ |E.δ| * √(E.tail R x) :=
  dist_le_abs_mul_sqrt (E.tail_nonneg R x) (E.trunc_dist R hR x)

/-- `P_R x → x` as `R → ∞`. -/
theorem tendsto_P (E : Exhaustion φ lam) (x : X) :
    Tendsto (fun R : ℝ => E.P R x) atTop (𝓝 x) :=
  tendsto_of_dist_le_abs_mul_sqrt (E.tail_tendsto x) fun _ hR => E.dist_P_le hR x

/-- **Lemma `prelim:trunc`, "finite-energy measures are recovered in distance and energy by
`P_R`"**: the energy part is derived from the energy estimate and lower semicontinuity. -/
theorem tendsto_energy_P (E : Exhaustion φ lam) (hlsc : LowerSemicontinuous φ) {x : X}
    (hx : x ∈ dom φ) :
    Tendsto (fun R : ℝ => (φ (E.P R x)).toReal) atTop (𝓝 (φ x).toReal) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ha' : ((a : ℝ) : EReal) < φ x := by
      rw [← coe_toReal_of_mem_dom E.neverBot hx]
      exact EReal.coe_lt_coe_iff.2 ha
    filter_upwards [(E.tendsto_P x).eventually (hlsc x a ha'), eventually_ge_atTop E.Rmin]
      with R hR1 hR2
    have hd := (E.P_dom hR2 hx).2
    have h1 : ((a : ℝ) : EReal) < (((φ (E.P R x)).toReal : ℝ) : EReal) := by
      rw [coe_toReal_of_mem_dom E.neverBot hd]
      exact hR1
    exact EReal.coe_lt_coe_iff.1 h1
  · intro a ha
    have h1 : Tendsto (fun R : ℝ => (φ x).toReal + E.K * E.tail R x) atTop
        (𝓝 ((φ x).toReal + E.K * 0)) := ((E.tail_tendsto x).const_mul E.K).const_add _
    rw [mul_zero, add_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds ha), eventually_ge_atTop E.Rmin] with R hR1 hR2
    exact lt_of_le_of_lt
      (toReal_le_of_le_add_coe E.neverBot hx (E.trunc_energy R hR2 x hx)).2 hR1

/-- **Proposition `hk:cauchy`** in the abstract setting: for data `x ∈ XR R₀ ∩ dom φ` and
`T > 0` there are `C₂`, `R₁ ≥ max{R₀, 1}` with
`sup_{t ≤ T} d(S^R_t x, S^{R'}_t x) ≤ C₂ R^{-1/6}` for all `R' ≥ R ≥ R₁`.  The constant is
`C₂ = √(C(T,λ,|δ|,K) (5 C₁ + D))`, with `C₁, D` from the tightness field. -/
theorem cauchy (E : Exhaustion φ lam) (hlsc : LowerSemicontinuous φ) {R₀ : ℝ}
    (hR₀ : E.Rmin ≤ R₀) {x : X} (hx : x ∈ E.XR R₀ ∩ dom φ) {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' →
      ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t x) (E.S R' t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨C₁, D, R₁, hC₁, hD, hR₁, hR₁1, htail, hen⟩ := E.tight R₀ hR₀ x hx T hT
  refine ⟨√(compConst T lam |E.δ| E.K * (5 * C₁ + D)), R₁, Real.sqrt_nonneg _, hR₁, hR₁1, ?_⟩
  intro R R' hR hRR' t ht
  have hbot := E.neverBot
  have hRmin : E.Rmin ≤ R := hR₀.trans (hR₁.trans hR)
  have hRmin' : E.Rmin ≤ R' := hRmin.trans hRR'
  have hxR : x ∈ E.XR R := E.mono R₀ R (hR₁.trans hR) hx.1
  have hxR' : x ∈ E.XR R' := E.mono R R' hRR' hxR
  have hS := E.flow R hRmin
  have hS' := E.flow R' hRmin'
  have hR1 : (1 : ℝ) ≤ R := hR₁1.trans hR
  refine hk_comparison_rate (φ := φ) (u := fun r => E.S R r x) (v := fun r => E.S R' r x)
    (P := E.P R) (c₀ := (φ x).toReal - D) hD hR1 hC₁ E.K_nonneg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · show E.S R 0 x = E.S R' 0 x
    rw [hS.map_zero x hxR, hS'.map_zero x hxR']
  · intro r hr
    refine ⟨hen R (hR₁.trans hR) r hr, ?_⟩
    have h1 := restrictedFlow_energy_mono hS (E.closed R) hbot hlsc hxR hx.2 le_rfl hr.1
    rw [hS.map_zero x hxR] at h1
    show (φ (E.S R r x)).toReal ≤ (φ x).toReal - D + D
    linarith
  · intro r hr
    refine ⟨hen R' (hR₁.trans (hR.trans hRR')) r hr, ?_⟩
    have h1 := restrictedFlow_energy_mono hS' (E.closed R') hbot hlsc hxR' hx.2 le_rfl hr.1
    rw [hS'.map_zero x hxR'] at h1
    show (φ (E.S R' r x)).toReal ≤ (φ x).toReal - D + D
    linarith
  · intro s r hs hsr _
    exact restrictedFlow_energy_mono hS' (E.closed R') hbot hlsc hxR' hx.2 hs hsr
  · intro s hs
    have h1 := E.dist_P_le hRmin (E.S R' s x)
    have h2 := htail R R' hR hRR' s hs
    have h3 : √(E.tail R (E.S R' s x)) ≤ √(C₁ / R) := Real.sqrt_le_sqrt h2
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  · intro s hs
    have hmem := restrictedFlow_mem hS' hxR' hx.2 hs.1
    have h1 := (toReal_le_of_le_add_coe hbot hmem.2 (E.trunc_energy R hRmin _ hmem.2)).2
    have h2 := mul_le_mul_of_nonneg_left (htail R R' hR hRR' s hs) E.K_nonneg
    show (φ (E.P R (E.S R' s x))).toReal ≤ (φ (E.S R' s x)).toReal + E.K * (C₁ / R)
    linarith
  · intro s r hs hsr _
    have hmem := restrictedFlow_mem hS' hxR' hx.2 hs
    exact restrictedFlow_expEVI hS (E.closed R) hbot hlsc hxR (E.P_dom hRmin hmem.2) hs hsr
  · intro s r hs hsr _
    have hmem := restrictedFlow_mem hS hxR hx.2 (hs.trans hsr.le)
    exact restrictedFlow_expEVI hS' (E.closed R') hbot hlsc hxR'
      ⟨E.mono R R' hRR' hmem.1, hmem.2⟩ hs hsr

/-- **The limit curve** `u(t) = lim_{R→∞} S^R_t x` (along the integers; `limitCurve_rate`
gives the convergence along all real `R`). -/
noncomputable def limitCurve (E : Exhaustion φ lam) (x : X) (t : ℝ) : X :=
  have : Nonempty X := ⟨x⟩
  limUnder atTop fun k : ℕ => E.S (k : ℝ) t x

section Limit

variable [CompleteSpace X] (E : Exhaustion φ lam) (hlsc : LowerSemicontinuous φ) {R₀ : ℝ}
  (hR₀ : E.Rmin ≤ R₀) {x : X} (hx : x ∈ E.XR R₀ ∩ dom φ)

include hlsc hR₀ hx

theorem tendsto_limitCurve {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ => E.S (k : ℝ) t x) atTop (𝓝 (E.limitCurve x t)) := by
  obtain ⟨C₂, R₁, -, -, -, hc⟩ := E.cauchy hlsc hR₀ hx (by linarith : (0 : ℝ) < t + 1)
  have : Nonempty X := ⟨x⟩
  exact tendsto_limUnder_of_cauchy_rate (F := fun R r => E.S R r x) hc ⟨ht, by linarith⟩

/-- **The rate of convergence to the limit curve** (Theorem `hk:main`, last assertion):
`d(S^R_t x, u(t)) ≤ C₂ R^{-1/6}` on `[0,T]` for `R ≥ R₁`. -/
theorem limitCurve_rate {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
      dist (E.S R t x) (E.limitCurve x t) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨C₂, R₁, hC₂, hR₁, hR₁1, hc⟩ := E.cauchy hlsc hR₀ hx hT
  have : Nonempty X := ⟨x⟩
  exact ⟨C₂, R₁, hC₂, hR₁, hR₁1, fun R hR t ht =>
    dist_limUnder_le_of_cauchy_rate (F := fun R r => E.S R r x) hc hR ht⟩

/-- A sequence of radii `ρ k → ∞`, above `R₀` and a prescribed `Rw`, along which the flows
converge to the limit curve uniformly on `[0,T]`. -/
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
  exact ((E.flow k (hR₀.trans hk)).map_zero x (E.mono R₀ k hk hx.1)).symm

/-- The limit curve has finite energy, at most the initial energy. -/
theorem limitCurve_energy {t : ℝ} (ht : 0 ≤ t) :
    E.limitCurve x t ∈ dom φ ∧ (φ (E.limitCurve x t)).toReal ≤ (φ x).toReal := by
  have hlim := E.tendsto_limitCurve hlsc hR₀ hx ht
  have h1 : φ (E.limitCurve x t) ≤ (((φ x).toReal : ℝ) : EReal) := by
    refine le_coe_of_tendsto E.neverBot hlsc hlim ?_
    have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnat.eventually (eventually_ge_atTop R₀)] with k hk
    have hS := E.flow k (hR₀.trans hk)
    have hxk := E.mono R₀ k hk hx.1
    refine ⟨(restrictedFlow_mem hS hxk hx.2 ht).2, ?_⟩
    have h2 := restrictedFlow_energy_mono hS (E.closed k) E.neverBot hlsc hxk hx.2 le_rfl ht
    rwa [hS.map_zero x hxk] at h2
  exact ⟨lt_of_le_of_lt h1 (EReal.coe_lt_top _), toReal_le_of_le_coe E.neverBot h1⟩

theorem limitCurve_continuousOn : ContinuousOn (E.limitCurve x) (Ici 0) := by
  refine continuousOn_Ici_of_forall_Icc fun T hT => ?_
  obtain ⟨ρ, δ, hδ, hρ, hd⟩ := E.exists_approx hlsc hR₀ hx hT R₀
  refine continuousOn_of_uniform_limit (uk := fun k r => E.S (ρ k) r x) (fun k => ?_) hδ hd
  exact (restrictedFlow_continuousOn (E.flow (ρ k) (hR₀.trans (hρ k).1))
    (E.mono R₀ (ρ k) (hρ k).1 hx.1)).mono Icc_subset_Ici_self

theorem limitCurve_startsAt : StartsAt (E.limitCurve x) x := by
  have hc := E.limitCurve_continuousOn hlsc hR₀ hx
  have h0 : ContinuousWithinAt (E.limitCurve x) (Ici 0) 0 := hc 0 (mem_Ici.2 le_rfl)
  have h2 : Tendsto (E.limitCurve x) (𝓝[>] 0) (𝓝 (E.limitCurve x 0)) :=
    continuousWithinAt_Ioi_iff_Ici.2 h0
  rwa [E.limitCurve_zero hlsc hR₀ hx] at h2

theorem limitCurve_intervalIntegrable {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r : ℝ => (φ (E.limitCurve x r)).toReal) volume s t := by
  have hsubI : Icc s t ⊆ Ici (0 : ℝ) := fun r hr => hs.trans hr.1
  have hcu : ContinuousOn (E.limitCurve x) (Icc s t) :=
    (E.limitCurve_continuousOn hlsc hR₀ hx).mono hsubI
  obtain ⟨c', hc'⟩ := exists_lower_on_curve E.neverBot hlsc hcu
  refine intervalIntegrable_energy hlsc hst hcu (a := -c') (b := (φ x).toReal) fun r hr => ?_
  have h1 := E.limitCurve_energy hlsc hR₀ hx (hsubI hr)
  exact ⟨coe_le_toReal (hc' r hr) h1.1, h1.2⟩

/-- **The integrated EVI of the limit curve for observers in `⋃ XR ∩ dom φ`** ("compactly
supported finite-energy observers"): Fatou's lemma with the common lower bound of the
energies. -/
theorem limitCurve_evi_core {Rw : ℝ} {w : X}
    (hw : w ∈ E.XR Rw ∩ dom φ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    EVIInequality φ lam (E.limitCurve x) w s t := by
  have hbot := E.neverBot
  have ht0 : 0 < t := hs.trans hst
  obtain ⟨ρ, δ, hδ, hρ, hd⟩ := E.exists_approx hlsc hR₀ hx ht0 Rw
  obtain ⟨C₁, D, R₁, -, -, -, -, -, hen⟩ := E.tight R₀ hR₀ x hx t ht0
  have hsub : Icc s t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hs.le
  have hsubI : Icc s t ⊆ Ici (0 : ℝ) := fun r hr => hs.le.trans hr.1
  have hcu : ContinuousOn (E.limitCurve x) (Icc s t) :=
    (E.limitCurve_continuousOn hlsc hR₀ hx).mono hsubI
  obtain ⟨c', hc'⟩ := exists_lower_on_curve E.neverBot hlsc hcu
  have hdomu : ∀ r ∈ Icc s t, E.limitCurve x r ∈ dom φ := fun r hr =>
    (E.limitCurve_energy hlsc hR₀ hx (hsubI hr)).1
  have hlowu : ∀ r ∈ Icc s t, -c' ≤ (φ (E.limitCurve x r)).toReal := fun r hr =>
    coe_le_toReal (hc' r hr) (hdomu r hr)
  have hflow : ∀ k : ℕ, IsEVIFlow (restrictTo φ (E.XR (ρ k))) lam (E.XR (ρ k)) (E.S (ρ k)) :=
    fun k => E.flow (ρ k) (hR₀.trans (hρ k).1)
  have hxk : ∀ k : ℕ, x ∈ E.XR (ρ k) := fun k => E.mono R₀ (ρ k) (hρ k).1 hx.1
  refine eviInequality_of_tendsto_curves hbot hlsc (uk := fun k r => E.S (ρ k) r x)
    (c₀ := max c' (D - (φ x).toReal)) hst.le ?_ ?_ hcu ?_
    (E.limitCurve_intervalIntegrable hlsc hR₀ hx hs.le hst.le) ?_ hdomu ?_ ?_ hδ
    (fun k r hr => hd k r (hsub hr))
  · intro k
    exact (restrictedFlow_sol (hflow k) (hxk k)).evi w
      ⟨E.mono Rw (ρ k) (hρ k).2 hw.1, hw.2⟩ s t hs hst
  · intro k
    exact (restrictedFlow_continuousOn (hflow k) (hxk k)).mono hsubI
  · intro k
    exact (restrictedFlow_sol (hflow k) (hxk k)).intervalIntegrable s t hs hst.le
  · intro k r hr
    exact (restrictedFlow_mem (hflow k) (hxk k) hx.2 (hsubI hr)).2
  · intro k r hr
    have h1 := hen (ρ k) (hρ k).1 r (hsub hr)
    have h2 := le_max_right c' (D - (φ x).toReal)
    show -max c' (D - (φ x).toReal) ≤ (φ (E.S (ρ k) r x)).toReal
    linarith
  · intro r hr
    have h1 := hlowu r hr
    have h2 := le_max_left c' (D - (φ x).toReal)
    linarith

/-- **The limit curve is an `EVI_λ` solution of `φ` on the whole space** (integral form, all
observers in `dom φ`): observers of finite energy are approximated by their truncations. -/
theorem limitCurve_isEVISolution : IsEVISolution φ lam (E.limitCurve x) := by
  have hcont := E.limitCurve_continuousOn hlsc hR₀ hx
  refine ⟨fun t ht => (E.limitCurve_energy hlsc hR₀ hx ht.le).1,
    hcont.mono Ioi_subset_Ici_self,
    fun s t hs hst => E.limitCurve_intervalIntegrable hlsc hR₀ hx hs.le hst, ?_, Subset.rfl⟩
  intro w hw s t hs hst
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => Nat.cast_nonneg k
  have hρ : Tendsto (fun k : ℕ => (k : ℝ) + E.Rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine eviInequality_of_tendsto_observers (wk := fun k => E.P ((k : ℝ) + E.Rmin) w) hst.le
    (fun k => ?_) (hcont.mono fun r hr => hs.le.trans hr.1)
    (E.limitCurve_intervalIntegrable hlsc hR₀ hx hs.le hst.le)
    ((E.tendsto_P w).comp hρ) ((E.tendsto_energy_P hlsc hw).comp hρ)
  exact E.limitCurve_evi_core hlsc hR₀ hx
    (E.P_dom (by linarith [hk0 k] : E.Rmin ≤ (k : ℝ) + E.Rmin) hw) hs hst

end Limit

/-- The points of finite energy in some `XR R`, `R ≥ Rmin` ("compactly supported
finite-energy measures"). -/
def core (E : Exhaustion φ lam) : Set X :=
  {y | ∃ R : ℝ, E.Rmin ≤ R ∧ y ∈ E.XR R ∩ dom φ}

/-- The compactly supported points of finite energy are dense in `closure (dom φ)`. -/
theorem closure_dom_subset (E : Exhaustion φ lam) : closure (dom φ) ⊆ closure E.core := by
  refine closure_minimal (fun y hy => ?_) isClosed_closure
  have hk0 : ∀ k : ℕ, (0 : ℝ) ≤ (k : ℝ) := fun k => Nat.cast_nonneg k
  have hρ : Tendsto (fun k : ℕ => (k : ℝ) + E.Rmin) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => E.P ((k : ℝ) + E.Rmin) y) atTop (𝓝 y) :=
    (E.tendsto_P y).comp hρ
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  have hR : E.Rmin ≤ (k : ℝ) + E.Rmin := by linarith [hk0 k]
  exact ⟨(k : ℝ) + E.Rmin, hR, E.P_dom hR hy⟩

/-- **Theorem `hk:main` in the abstract setting.**  Let `X` be complete, `φ` lower
semicontinuous, and let `E : Exhaustion φ λ`.  There is a map `S` such that

1. `S` is an `EVI_λ` flow of `φ` on `closure (dom φ)`;
2. every `EVI_λ` solution starting at `x ∈ closure (dom φ)` is `t ↦ S t x`;
3. `S` is `λ`-contractive;
4. (`hk:eq-exhaust`) `sup_{t ≤ T} d(S^R_t (P_R x), S_t x) → 0` as `R → ∞`, for every
   `x ∈ closure (dom φ)` and `T > 0`;
5. for `x ∈ XR R₀ ∩ dom φ` the convergence `S^R_t x → S_t x` on `[0,T]` has the rate
   `C₂ R^{-1/6}`, `R ≥ R₁`.

The flow on `closure (dom φ)` is obtained from the solutions with compactly supported
finite-energy data by Sec2 `ms_cor_3_8` (contraction, stability, the regularising estimate
`hk:eq-regular`); uniqueness and contraction are Sec2 `evi_unique`, `evi_contraction`. -/
theorem main [CompleteSpace X] (E : Exhaustion φ lam) (hlsc : LowerSemicontinuous φ) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      (∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x) ∧
      (∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y) ∧
      (∀ x ∈ closure (dom φ), ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t (E.P R x)) (S t x) ≤ η) ∧
      ∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.XR R₀ ∩ dom φ, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (E.S R t x) (S t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  have hbot := E.neverBot
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  have hsol : ∀ x ∈ E.core, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x := by
    rintro x ⟨R₀, hR₀, hx⟩
    exact ⟨E.limitCurve x, E.limitCurve_isEVISolution hlsc hR₀ hx,
      E.limitCurve_startsAt hlsc hR₀ hx⟩
  obtain ⟨S, hS⟩ := ms_cor_3_8 hbot hcomplete hsol
  have hclos : closure (E.core ∪ {y | ∃ x ∈ E.core, ∃ u : ℝ → X, IsEVISolution φ lam u ∧
      StartsAt u x ∧ ∃ t : ℝ, 0 < t ∧ y = u t}) = closure (dom φ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (⟨R, -, hy⟩ | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · exact hy.2
      · exact hu.mem_dom t ht
    · exact E.closure_dom_subset.trans (closure_mono subset_union_left)
  rw [hclos] at hS
  have huniq : ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
      ∀ t : ℝ, 0 < t → u t = S t x := fun x hx u hu hst t ht =>
    evi_unique hu (hS.solution x hx) hst (hS.startsAt x hx) ht
  have hSeq : ∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.XR R₀ ∩ dom φ, ∀ t : ℝ, 0 ≤ t →
      S t x = E.limitCurve x t := by
    intro R₀ hR₀ x hx t ht
    have hxc : x ∈ closure (dom φ) := subset_closure hx.2
    rcases eq_or_lt_of_le ht with h0 | hpos
    · rw [← h0, hS.map_zero x hxc, E.limitCurve_zero hlsc hR₀ hx]
    · exact (huniq x hxc _ (E.limitCurve_isEVISolution hlsc hR₀ hx)
        (E.limitCurve_startsAt hlsc hR₀ hx) t hpos).symm
  have hrate : ∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.XR R₀ ∩ dom φ, ∀ T : ℝ, 0 < T →
      ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
        dist (E.S R t x) (S t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
    intro R₀ hR₀ x hx T hT
    obtain ⟨C₂, R₁, h1, h2, h3, hc⟩ := E.limitCurve_rate hlsc hR₀ hx hT
    refine ⟨C₂, R₁, h1, h2, h3, fun R hR t ht => ?_⟩
    rw [hSeq R₀ hR₀ x hx t ht.1]
    exact hc R hR t ht
  have hSc : ∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
      dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y :=
    fun x hx y hy t ht => isEVIFlow_dist_le hS hx hy ht
  refine ⟨S, hS, huniq, hSc, ?_, hrate⟩
  intro x hx T hT η hη
  obtain ⟨CT, hCT⟩ : ∃ CT : ℝ, CT = Real.exp (|lam| * T) := ⟨_, rfl⟩
  have hCT0 : 0 < CT := by
    rw [hCT]
    exact Real.exp_pos _
  have hexp : ∀ t ∈ Icc (0 : ℝ) T, Real.exp (-lam * t) ≤ CT := by
    intro t ht
    rw [hCT]
    refine Real.exp_le_exp.2 ?_
    have h1 : -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1
    have h2 : |lam| * t ≤ |lam| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
    linarith
  obtain ⟨y, hycore, hy⟩ : ∃ y ∈ E.core, dist x y < η / (6 * CT) :=
    Metric.mem_closure_iff.1 (E.closure_dom_subset hx) (η / (6 * CT)) (by positivity)
  obtain ⟨Ry, hRy, hyR⟩ := hycore
  obtain ⟨C₂, R₁, -, hR₁, -, hc⟩ := hrate Ry hRy y hyR T hT
  have ev1 : ∀ᶠ R : ℝ in atTop, CT * dist (E.P R x) x < η / 3 := by
    have h1 := (tendsto_iff_dist_tendsto_zero.1 (E.tendsto_P x)).const_mul CT
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  have ev2 : ∀ᶠ R : ℝ in atTop, C₂ * R ^ (-(1 / 6) : ℝ) < η / 3 := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C₂
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨Rs, hRs⟩ := eventually_atTop.1 (ev1.and (ev2.and (eventually_ge_atTop R₁)))
  refine ⟨Rs, fun R hR t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hRs R hR
  have hRmin : E.Rmin ≤ R := hRy.trans (hR₁.trans h3)
  have hyR' : y ∈ E.XR R := E.mono Ry R (hR₁.trans h3) hyR.1
  have hyc : y ∈ closure (dom φ) := subset_closure hyR.2
  have t1 := isEVIFlow_dist_le (E.flow R hRmin) (E.P_mem R hRmin x) hyR' ht.1
  have t2 := hc R h3 t ht
  have t3 := hSc y hyc x hx t ht.1
  rw [dist_comm y x] at t3
  have tri1 := dist_triangle (E.S R t (E.P R x)) (E.S R t y) (S t x)
  have tri2 := dist_triangle (E.S R t y) (S t y) (S t x)
  have tri3 := dist_triangle (E.P R x) x y
  have e1 := hexp t ht
  have a1 : Real.exp (-lam * t) * dist (E.P R x) y ≤ CT * dist (E.P R x) y :=
    mul_le_mul_of_nonneg_right e1 dist_nonneg
  have a2 : Real.exp (-lam * t) * dist x y ≤ CT * dist x y :=
    mul_le_mul_of_nonneg_right e1 dist_nonneg
  have a3 : CT * dist (E.P R x) y ≤ CT * (dist (E.P R x) x + dist x y) :=
    mul_le_mul_of_nonneg_left tri3 hCT0.le
  have a4 : CT * dist x y < η / 6 := by
    have h4 := mul_lt_mul_of_pos_left hy hCT0
    have e : CT * (η / (6 * CT)) = η / 6 := by
      field_simp
    linarith
  linarith

end Exhaustion

/-! ### The instance for `(𝓜(Ω), HK)` -/

/-- **The measure-level input of Theorem `hk:main`**, for an energy `𝓔` on an `HKSpace`
with `𝓔 ≥ e₀ μ(Ω)`.  Compared with `Exhaustion`: `δ = 1`, `K = e₀⁻ = max{-e₀, 0}`, and the
tightness field is Proposition `hk:tight` (i), (iii); the common lower bound of the energies
(Proposition `hk:tight` (ii)) is derived from (i). -/
structure HKExhaustion {M : Type*} [MetricSpace M] (H : HKSpace M) (𝓔 : M → EReal)
    (lam e0 : ℝ) where
  /-- `XR R = 𝓜(Ω_R)`. -/
  XR : ℝ → Set M
  /-- The flows `S^R` of Theorem `cp:main`. -/
  S : ℝ → ℝ → M → M
  /-- The truncation `P_R μ = μ|_{B̄_R}`. -/
  P : ℝ → M → M
  /-- `tail R μ = μ(Ω ∖ B̄_R)`. -/
  tail : ℝ → M → ℝ
  Rmin : ℝ
  /-- `𝓔(μ) ≥ e₀ μ(Ω)` (`prelim:eq-energybounds`). -/
  energy_ge : ∀ μ : M, ((e0 * H.mass μ : ℝ) : EReal) ≤ 𝓔 μ
  mono : ∀ R R' : ℝ, R ≤ R' → XR R ⊆ XR R'
  /-- `𝓜(Ω_R)` is closed in `(𝓜(Ω), HK)`. -/
  closed : ∀ R : ℝ, IsClosed (XR R)
  /-- Theorem `cp:main` on `Ω_R` and Lemma `prelim:normalise`. -/
  flow : ∀ R : ℝ, Rmin ≤ R → IsEVIFlow (restrictTo 𝓔 (XR R)) lam (XR R) (S R)
  P_mem : ∀ R : ℝ, Rmin ≤ R → ∀ μ : M, P R μ ∈ XR R
  tail_nonneg : ∀ (R : ℝ) (μ : M), 0 ≤ tail R μ
  tail_tendsto : ∀ μ : M, Tendsto (fun R : ℝ => tail R μ) atTop (𝓝 0)
  /-- `prelim:eq-truncHK`, distance. -/
  trunc_dist : ∀ R : ℝ, Rmin ≤ R → ∀ μ : M, dist (P R μ) μ ^ 2 ≤ tail R μ
  /-- `prelim:eq-truncHK`, energy. -/
  trunc_energy : ∀ R : ℝ, Rmin ≤ R → ∀ μ ∈ dom 𝓔,
    𝓔 (P R μ) ≤ 𝓔 μ + ((max (-e0) 0 * tail R μ : ℝ) : EReal)
  /-- Proposition `hk:tight` (i) and (iii). -/
  tight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ μ₀ ∈ XR R₀ ∩ dom 𝓔, ∀ T : ℝ, 0 < T →
    ∃ Km C₁ R₁ : ℝ, 0 ≤ C₁ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
      (∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, H.mass (S R t μ₀) ≤ Km) ∧
      (∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T, tail R (S R' t μ₀) ≤ C₁ / R)

namespace HKExhaustion

variable {M : Type*} [MetricSpace M] {H : HKSpace M} {𝓔 : M → EReal} {lam e0 : ℝ}

theorem neverBot (I : HKExhaustion H 𝓔 lam e0) : NeverBot 𝓔 := fun μ hμ => by
  have h := I.energy_ge μ
  rw [hμ] at h
  exact (not_le.2 (EReal.bot_lt_coe _)) h

/-- The abstract setting of Theorem `hk:main` for an `HKSpace`: `δ = 1`, `K = e₀⁻`. -/
noncomputable def toExhaustion (I : HKExhaustion H 𝓔 lam e0) : Exhaustion 𝓔 lam where
  XR := I.XR
  S := I.S
  P := I.P
  tail := I.tail
  Rmin := I.Rmin
  δ := 1
  K := max (-e0) 0
  K_nonneg := le_max_right _ _
  neverBot := I.neverBot
  closed := I.closed
  mono := I.mono
  flow := I.flow
  P_mem := I.P_mem
  tail_nonneg := I.tail_nonneg
  tail_tendsto := I.tail_tendsto
  trunc_dist := fun R hR μ => by
    rw [one_pow, one_mul]
    exact I.trunc_dist R hR μ
  trunc_energy := I.trunc_energy
  tight := by
    intro R₀ hR₀ μ₀ hμ₀ T hT
    obtain ⟨Km, C₁, R₁, hC₁, hR₁, hR₁1, hmass, htail⟩ := I.tight R₀ hR₀ μ₀ hμ₀ T hT
    refine ⟨C₁, |(𝓔 μ₀).toReal| + max (-e0) 0 * |Km|, R₁, hC₁, ?_, hR₁, hR₁1, htail, ?_⟩
    · have := le_max_right (-e0) 0
      positivity
    · intro R hR t ht
      have hRmin : I.Rmin ≤ R := hR₀.trans hR
      have hmem := restrictedFlow_mem (I.flow R hRmin) (I.mono R₀ R hR hμ₀.1) hμ₀.2 ht.1
      have h1 := coe_le_toReal (I.energy_ge (I.S R t μ₀)) hmem.2
      have hm := H.mass_nonneg (I.S R t μ₀)
      have h2 : H.mass (I.S R t μ₀) ≤ |Km| := (hmass R hR t ht).trans (le_abs_self _)
      have he : -max (-e0) 0 ≤ e0 := by linarith [le_max_left (-e0) 0]
      have h3 : -max (-e0) 0 * H.mass (I.S R t μ₀) ≤ e0 * H.mass (I.S R t μ₀) :=
        mul_le_mul_of_nonneg_right he hm
      have h4 : max (-e0) 0 * H.mass (I.S R t μ₀) ≤ max (-e0) 0 * |Km| :=
        mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      linarith [le_abs_self (𝓔 μ₀).toReal]

end HKExhaustion

/-- **Theorem `hk:main`**, relative to the measure-level interface `HKExhaustion` (no
hypothesis from \cite{MuS20}): the `EVI_λ` flow of `𝓔` on `closure (dom 𝓔)` in
`(𝓜(Ω), HK)`, uniqueness, `λ`-contraction, the convergence `hk:eq-exhaust` of the flows on
the balls, and the rate `R^{-1/6}` for compactly supported finite-energy data. -/
theorem hk_main {M : Type*} [MetricSpace M] [CompleteSpace M] {H : HKSpace M} {𝓔 : M → EReal}
    {lam e0 : ℝ} (I : HKExhaustion H 𝓔 lam e0) (hlsc : LowerSemicontinuous 𝓔) :
    ∃ S : ℝ → M → M, IsEVIFlow 𝓔 lam (closure (dom 𝓔)) S ∧
      (∀ μ₀ ∈ closure (dom 𝓔), ∀ u : ℝ → M, IsEVISolution 𝓔 lam u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ μ₀ ∈ closure (dom 𝓔), ∀ ν₀ ∈ closure (dom 𝓔), ∀ t : ℝ, 0 ≤ t →
        dist (S t μ₀) (S t ν₀) ≤ Real.exp (-lam * t) * dist μ₀ ν₀) ∧
      (∀ μ₀ ∈ closure (dom 𝓔), ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist (I.S R t (I.P R μ₀)) (S t μ₀) ≤ η) ∧
      ∀ R₀ : ℝ, I.Rmin ≤ R₀ → ∀ μ₀ ∈ I.XR R₀ ∩ dom 𝓔, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (I.S R t μ₀) (S t μ₀) ≤ C₂ * R ^ (-(1 / 6) : ℝ) :=
  I.toExhaustion.main hlsc

/-- **Proposition `hk:cauchy`**, relative to `HKExhaustion`: for `μ₀ ∈ dom 𝓔` supported in
`Ω_{R₀}` and `T > 0`, `sup_{t ≤ T} HK(S^R_t μ₀, S^{R'}_t μ₀) ≤ C₂ R^{-1/6}` for
`R' ≥ R ≥ R₁`. -/
theorem hk_cauchy {M : Type*} [MetricSpace M] {H : HKSpace M} {𝓔 : M → EReal} {lam e0 : ℝ}
    (I : HKExhaustion H 𝓔 lam e0) (hlsc : LowerSemicontinuous 𝓔) {R₀ : ℝ} (hR₀ : I.Rmin ≤ R₀)
    {μ₀ : M} (hμ₀ : μ₀ ∈ I.XR R₀ ∩ dom 𝓔) {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' →
      ∀ t ∈ Icc (0 : ℝ) T, dist (I.S R t μ₀) (I.S R' t μ₀) ≤ C₂ * R ^ (-(1 / 6) : ℝ) :=
  I.toExhaustion.cauchy hlsc hR₀ hμ₀ hT

end EVIPaper.Sec6
