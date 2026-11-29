module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI

/-!
# Section 2.4: a priori estimates for one exact step of the scheme

Paper: `sec-prelim.tex`, Definition `prelim:MM` and the hypotheses `prelim:eq-MSreg` of Theorem
`prelim:MS-error`.
Source: Muratori–Savaré, arXiv:1810.03939v1, Lemma 5.3 (`lem:disc-stab`), with `η = 0` there
(exact minimisers), and the slope inequality of Proposition 2.16 (`lem:app-conv-slope`) used
in its proof.  Equations of the source are cited by their TeX labels.

For an exact step `x'` from `x ∈ dom φ` with step `τ > 0`, and `φ : X → (-∞, +∞]`:

* `ms_step_slope_le` (`eq:5`): `|∂φ|(x') ≤ d(x, x')/τ`.  No convexity.
  `ms_step_slope_toReal_le` is the same bound in real numbers.
* `ms_slope_inequality` (Prop. 2.16, `|∂φ| = 𝔏_λ[φ]`, as an inequality): for `λ ≤ 0`, `φ` weakly
  geodesically `λ`-convex, `x` of finite slope and `y ∈ dom φ`,
  `φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) - (λ/2) d²(x,y)`.
* `ms_step_energy` (`eq:6`): `(1 + λτ/2) d²(x, x')/τ ≤ φ(x) - φ(x')`.
* `ms_step_dist_le_slope` (`eq:cap4:2a`, first): `(1 + λτ) d(x, x')/τ ≤ |∂φ|(x)`.
* `ms_step_slope_mono` (`eq:cap4:2a`, second): `(1 + λτ) |∂φ|(x') ≤ |∂φ|(x)`.
* `ms_step_dist_mono`: for two consecutive exact steps `x → x' → x''`,
  `(1 + λτ) d(x', x'') ≤ d(x, x')`.

**One proof per statement.**  Each estimate that uses convexity is proved once, in the form
that uses convexity along **one geodesic** only: `ms_slope_inequality_along` (a `λ`-convex
geodesic from `x` to `y`), `ms_step_energy_along` (a `λ`-convex geodesic from `x'` to `x`),
`ms_step_dist_le_slope_along`, `ms_step_slope_mono_along` (a `λ`-convex geodesic from `x` to
`x'`).  The statements for a weakly geodesically `λ`-convex functional (Sec2
`WeaklyGeodesicallyConvex`) listed above are the instances in which the geodesic is supplied
by weak convexity.  The space need not be geodesic.

**Relation to Section 5.**  Lemma `cp:euler` of `Sec5/Scheme.lean` is derived from this file,
with `ℓ = -λ`: `cp_euler_slope_step` is `ms_step_slope_le`; `cp_euler_slope_on`,
`cp_euler_energy_on` (convexity localised to a set `K`, used by Section 8) and their cases
`K = dom φ`, `cp_euler_slope`, `cp_euler_energy`, are instances of the `_along` forms;
`StandingOn.cp_euler_d1/d2/d3` are `ms_step_slope_toReal_le`, `ms_step_dist_le_slope_along`,
`ms_step_slope_mono_along`.  The auxiliary names `mmStep_toReal_le`, `le_metricSlope_of_curve`,
`metricSlope_le_of_eventually`, `IsAdmissible.toReal_le` of that file are aliases of
`IsMMStep.toReal_le`, `le_metricSlope_of_geodesic`, `metricSlope_le_of_eventually_le`,
`IsLamConvexAlong.toReal_le` here.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology

variable {X : Type*} [MetricSpace X]

/-! ### Real forms of minimality, of convexity and of the slope -/

/-- Minimality of a step, in real numbers, against a competitor of finite energy. -/
theorem IsMMStep.toReal_le {φ : X → EReal} {τ : ℝ} {U V W : X} (h : IsMMStep φ τ U V)
    (hbot : NeverBot φ) (hV : V ∈ dom φ) (hW : W ∈ dom φ) :
    (φ V).toReal + dist U V ^ 2 / (2 * τ) ≤ (φ W).toReal + dist U W ^ 2 / (2 * τ) := by
  have key := h W
  unfold mmFunctional at key
  rw [← EReal.coe_toReal (ne_of_lt hV) (hbot V), ← EReal.coe_toReal (ne_of_lt hW) (hbot W),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at key
  exact key

/-- The convexity inequality along a curve with endpoints in `dom φ`, in real numbers:
`φ(γ θ) ≤ (1-θ) φ(γ 0) + θ φ(γ 1) - (λ/2) θ(1-θ) d²(γ 0, γ 1)`. -/
theorem IsLamConvexAlong.toReal_le {φ : X → EReal} {lam : ℝ} {γ : ℝ → X}
    (h : IsLamConvexAlong φ lam γ) (hbot : NeverBot φ) (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (φ (γ θ)).toReal ≤ (1 - θ) * (φ (γ 0)).toReal + θ * (φ (γ 1)).toReal
      - lam / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2 := by
  have key := h.endpointInequality h0 h1 θ hθ
  have hR := EReal.toReal_le_toReal key (hbot _) (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at hR

/-- A lower bound for the slope along a geodesic emanating from `x`. -/
theorem le_metricSlope_of_geodesic {φ : X → EReal} (hbot : NeverBot φ) {x : X} (hx : x ∈ dom φ)
    {γ : ℝ → X} (hγ : IsGeodesic γ) (h0 : γ 0 = x) (hpos : 0 < dist (γ 0) (γ 1)) {c : ℝ}
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∈ dom φ ∧
      c * (s * dist (γ 0) (γ 1)) ≤ (φ x).toReal - (φ (γ s)).toReal) :
    (c : EReal) ≤ metricSlope φ x := by
  rw [metricSlope_eq_of_mem_dom hx]
  refine le_max_of_le_right ?_
  refine Filter.le_limsup_of_frequently_le ?_
  have hγ0 : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (γ 0)) :=
    Filter.Tendsto.mono_left (hγ.continuousOn 0 zero_mem_unit)
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨h0 ▸ hγ0, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    rw [mem_compl_singleton_iff]
    intro hEq
    have hd : dist (γ 0) (γ s) = s * dist (γ 0) (γ 1) := hγ.dist_zero_left ⟨hs.1.le, hs.2⟩
    rw [hEq, h0, dist_self] at hd
    have := mul_pos hs.1 hpos
    rw [h0] at this
    linarith
  refine htend.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  obtain ⟨hsd, hineq⟩ := h s hs
  have hds : dist x (γ s) = s * dist (γ 0) (γ 1) := by
    rw [← h0]
    exact hγ.dist_zero_left ⟨hs.1.le, hs.2⟩
  have hdpos : 0 < dist x (γ s) := by
    rw [hds]
    exact mul_pos hs.1 hpos
  have e1 : φ x - φ (γ s) = (((φ x).toReal - (φ (γ s)).toReal : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_toReal (ne_of_lt hx) (hbot x),
      EReal.coe_toReal (ne_of_lt hsd) (hbot _)]
  calc (c : EReal) ≤ ((((φ x).toReal - (φ (γ s)).toReal) / dist x (γ s) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, le_div_iff₀ hdpos, hds]
        exact hineq
    _ = (φ x - φ (γ s)) / ((dist x (γ s) : ℝ) : EReal) := by rw [e1, EReal.coe_div]
    _ ≤ max (φ x - φ (γ s)) 0 / ((dist x (γ s) : ℝ) : EReal) :=
        EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hdpos.le) (le_max_left _ _)

/-- An upper bound for the slope from an eventual bound on the difference quotients. -/
theorem metricSlope_le_of_eventually_le {φ : X → EReal} (hbot : NeverBot φ) {x : X}
    (hx : x ∈ dom φ) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[≠] x, z ∈ dom φ →
      (φ x).toReal - (φ z).toReal ≤ (S + ε) * dist x z) :
    metricSlope φ x ≤ (S : EReal) := by
  rw [metricSlope_eq_of_mem_dom hx]
  refine max_le (EReal.coe_nonneg.2 hS) ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have hSc : S < c := EReal.coe_lt_coe_iff.1 hc1
  have hev : ∀ᶠ z in 𝓝[≠] x,
      max (φ x - φ z) 0 / ((dist x z : ℝ) : EReal) ≤ (c : EReal) := by
    filter_upwards [h (c - S) (by linarith), self_mem_nhdsWithin] with z hz hzne
    have hzne' : z ≠ x := hzne
    have hdpos : 0 < dist x z := dist_pos.2 (Ne.symm hzne')
    have hc0 : (0 : EReal) ≤ (c : EReal) := EReal.coe_nonneg.2 (by linarith)
    rcases max_choice (φ x - φ z) 0 with hm | hm
    · rw [hm]
      rcases eq_or_lt_of_le (le_top : φ z ≤ ⊤) with htop | hfin
      · rw [htop, EReal.sub_top, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hdpos)
          (EReal.coe_ne_top _)]
        exact bot_le
      · have e1 : φ x - φ z = (((φ x).toReal - (φ z).toReal : ℝ) : EReal) := by
          rw [EReal.coe_sub, EReal.coe_toReal (ne_of_lt hx) (hbot x),
            EReal.coe_toReal (ne_of_lt hfin) (hbot _)]
        rw [e1, ← EReal.coe_div, EReal.coe_le_coe_iff, div_le_iff₀ hdpos]
        have := hz hfin
        have e : S + (c - S) = c := by ring
        rw [e] at this
        exact this
    · rw [hm, EReal.zero_div]
      exact hc0
  have hle := Filter.limsup_le_of_le (h := hev)
  exact absurd hc2 (not_lt.2 hle)

/-- A bound for the slope by a real number, in real numbers. -/
theorem metricSlope_toReal_le {φ : X → EReal} {x : X} {c : ℝ}
    (h : metricSlope φ x ≤ ((c : ℝ) : EReal)) : (metricSlope φ x).toReal ≤ c := by
  have h2 := EReal.toReal_le_toReal h
    (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ x)).ne' (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at h2

/-- From `|∂φ|(y) ≤ d/τ` to `τ |∂φ|(y)² ≤ d²/τ` (the form of `eq:5` used by
\cite[Thm. 5.5]{MuS20}, `prelim_MS_regular`). -/
theorem tau_mul_metricSlope_sq_le {φ : X → EReal} {y : X} {d τ : ℝ} (hτ : 0 < τ)
    (h : metricSlope φ y ≤ ((d / τ : ℝ) : EReal)) :
    τ * (metricSlope φ y).toReal ^ 2 ≤ d ^ 2 / τ := by
  have h3 : (metricSlope φ y).toReal ≤ d / τ := metricSlope_toReal_le h
  have h4 : 0 ≤ (metricSlope φ y).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ _)
  have h5 := pow_le_pow_left₀ h4 h3 2
  have h6 := mul_le_mul_of_nonneg_left h5 hτ.le
  have e : τ * (d / τ) ^ 2 = d ^ 2 / τ := by
    field_simp
  rw [e] at h6
  exact h6

/-! ### \cite[Lemma 5.3]{MuS20} with `η = 0` -/

variable {φ : X → EReal} {lam τ : ℝ}

/-- **\cite[Lemma 5.3]{MuS20}, first estimate** (`eq:5` with `η = 0`):
`|∂φ|(x') ≤ d(x, x')/τ` after an exact step.  No convexity is used; in particular the slope
is finite after one step. -/
theorem ms_step_slope_le (hbot : NeverBot φ) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) :
    metricSlope φ x' ≤ ((dist x x' / τ : ℝ) : EReal) := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  refine metricSlope_le_of_eventually_le hbot hx' (by positivity) ?_
  intro ε hε
  have hball : ∀ᶠ z in 𝓝[≠] x', dist z x' < 2 * τ * ε :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x' (by positivity))
  filter_upwards [hball] with z hz hzd
  have hmin := hstep.toReal_le hbot hx' hzd
  have htri : dist x z ≤ dist x x' + dist x' z := dist_triangle _ _ _
  have hD : dist x' z < 2 * τ * ε := by rwa [dist_comm] at hz
  have hD0 : 0 ≤ dist x' z := dist_nonneg
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  have h1 : (φ x').toReal - (φ z).toReal ≤ (dist x z ^ 2 - dist x x' ^ 2) / (2 * τ) := by
    have e : dist x z ^ 2 / (2 * τ) - dist x x' ^ 2 / (2 * τ)
        = (dist x z ^ 2 - dist x x' ^ 2) / (2 * τ) := by ring
    linarith
  have h2 : dist x z ^ 2 - dist x x' ^ 2 ≤ dist x' z * (2 * dist x x' + dist x' z) := by
    have := pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith
  have h3 : (dist x z ^ 2 - dist x x' ^ 2) / (2 * τ)
      ≤ dist x' z * (2 * dist x x' + dist x' z) / (2 * τ) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : dist x' z * (2 * dist x x' + dist x' z) / (2 * τ)
      ≤ (dist x x' / τ + ε) * dist x' z := by
    rw [div_le_iff₀ (by positivity)]
    have e : (dist x x' / τ + ε) * dist x' z * (2 * τ)
        = dist x' z * (2 * dist x x' + 2 * τ * ε) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hD0
  linarith

/-- **\cite[Lemma 5.3]{MuS20}, first estimate, in real numbers**:
`|∂φ|(x') ≤ d(x, x')/τ` for the real value of the slope. -/
theorem ms_step_slope_toReal_le (hbot : NeverBot φ) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) :
    (metricSlope φ x').toReal ≤ dist x x' / τ :=
  metricSlope_toReal_le (ms_step_slope_le hbot hτ hstep hx)

/-- **The slope inequality along one geodesic** (\cite[Prop. 2.16]{MuS20},
`|∂φ| ≥ 𝔏_λ[φ]`), for `λ ≤ 0`: if `x` has finite slope, `y ∈ dom φ` and `φ` is `λ`-convex along
one geodesic from `x` to `y`, then `φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) - (λ/2) d²(x,y)`. -/
theorem ms_slope_inequality_along (hbot : NeverBot φ) (hlam : lam ≤ 0) {x y : X}
    (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤) (hy : y ∈ dom φ) {γ : ℝ → X}
    (hγ : IsGeodesicBetween γ x y) (hc : IsLamConvexAlong φ lam γ) :
    (φ x).toReal - (φ y).toReal
      ≤ (metricSlope φ x).toReal * dist x y - lam / 2 * dist x y ^ 2 := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hxy : x = y := dist_eq_zero.1 h0.symm
    rw [hxy]
    simp
  have h0d : γ 0 ∈ dom φ := by
    rw [hγ.2.1]
    exact hx
  have h1d : γ 1 ∈ dom φ := by
    rw [hγ.2.2]
    exact hy
  have hd : dist (γ 0) (γ 1) = dist x y := hγ.dist_endpoints
  have hcoe : (((metricSlope φ x).toReal : ℝ) : EReal) = metricSlope φ x :=
    EReal.coe_toReal hfin.ne (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ x)).ne'
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = -lam := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by linarith
  have key : ((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y
      ≤ (metricSlope φ x).toReal := by
    have h1 : ((((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y : ℝ) : EReal)
        ≤ metricSlope φ x := by
      refine le_metricSlope_of_geodesic hbot hx hγ.1 hγ.2.1 (by rw [hd]; exact hpos) ?_
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      refine ⟨hc.mem_dom h0d h1d hs', ?_⟩
      have hle := hc.toReal_le hbot h0d h1d hs'
      rw [hd, hγ.2.1, hγ.2.2] at hle
      rw [hd]
      have e : (((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y) * (s * dist x y)
          = s * ((φ x).toReal - (φ y).toReal) - ℓ / 2 * s * dist x y ^ 2 := by
        field_simp
      rw [e]
      have h5 : 0 ≤ ℓ / 2 * s * s * dist x y ^ 2 := by
        have := hs.1
        positivity
      rw [hℓ] at h5 ⊢
      nlinarith
    rw [← hcoe, EReal.coe_le_coe_iff] at h1
    exact h1
  have h2 := mul_le_mul_of_nonneg_right key hpos.le
  have e : (((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y) * dist x y
      = (φ x).toReal - (φ y).toReal - ℓ / 2 * dist x y ^ 2 := by
    field_simp
  rw [hℓ] at h2 e
  linarith

/-- **The slope inequality** (\cite[Prop. 2.16]{MuS20}, `|∂φ| ≥ 𝔏_λ[φ]`), for `λ ≤ 0`: if `φ`
is weakly geodesically `λ`-convex, `x` has finite slope and `y ∈ dom φ`, then
`φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) - (λ/2) d²(x,y)`. -/
theorem ms_slope_inequality (hbot : NeverBot φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {x y : X} (hx : x ∈ dom φ)
    (hfin : metricSlope φ x < ⊤) (hy : y ∈ dom φ) :
    (φ x).toReal - (φ y).toReal
      ≤ (metricSlope φ x).toReal * dist x y - lam / 2 * dist x y ^ 2 := by
  obtain ⟨γ, hγ, hc⟩ := hw x hx y hy
  exact ms_slope_inequality_along hbot hlam hx hfin hy hγ hc

/-- **\cite[Lemma 5.3]{MuS20}, second estimate, along one geodesic** (`eq:6` with `η = 0`):
`(1 + λτ/2) d²(x, x')/τ ≤ φ(x) - φ(x')` for an exact step `x'` from `x ∈ dom φ`, when `φ` is
`λ`-convex along one geodesic from `x'` to `x`. -/
theorem ms_step_energy_along (hbot : NeverBot φ) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) {γ : ℝ → X} (hγ : IsGeodesicBetween γ x' x)
    (hc : IsLamConvexAlong φ lam γ) :
    (1 + lam * τ / 2) * (dist x x' ^ 2 / τ) ≤ (φ x).toReal - (φ x').toReal := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  have h0d : γ 0 ∈ dom φ := by
    rw [hγ.2.1]
    exact hx'
  have h1d : γ 1 ∈ dom φ := by
    rw [hγ.2.2]
    exact hx
  have hd : dist (γ 0) (γ 1) = dist x x' := by rw [hγ.2.1, hγ.2.2, dist_comm]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (2 - s) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - s) * dist x x' ^ 2
        ≤ (φ x).toReal - (φ x').toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs0 : 0 < s := hs.1
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hsd := hc.mem_dom h0d h1d hs'
    have hmin := hstep.toReal_le hbot hx' hsd
    have hle := hc.toReal_le hbot h0d h1d hs'
    have hdist : dist x (γ s) = (1 - s) * dist x x' := by
      have h := hγ.1.dist_one_right hs'
      rw [hd] at h
      rw [hγ.2.2] at h
      rw [dist_comm]
      exact h
    rw [hd, hγ.2.1, hγ.2.2] at hle
    rw [hdist] at hmin
    have e1 : ((1 - s) * dist x x') ^ 2 / (2 * τ) = (1 - s) ^ 2 * (dist x x' ^ 2 / (2 * τ)) := by
      ring
    rw [e1] at hmin
    generalize dist x x' ^ 2 / (2 * τ) = K at *
    generalize dist x x' ^ 2 = d2 at *
    generalize (φ x').toReal = a' at *
    generalize (φ (γ s)).toReal = b at *
    generalize (φ x).toReal = a at *
    have h3 : s * ((2 - s) * K + lam / 2 * (1 - s) * d2 - (a - a')) ≤ 0 := by nlinarith
    by_contra hcon
    have := mul_pos hs0 (sub_pos.2 (not_le.1 hcon))
    nlinarith
  have htend : Tendsto (fun s : ℝ => (2 - s) * (dist x x' ^ 2 / (2 * τ))
      + lam / 2 * (1 - s) * dist x x' ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 - 0) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - 0) * dist x x' ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  have h := le_of_tendsto htend hev
  have e : (2 - 0) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - 0) * dist x x' ^ 2
      = (1 + lam * τ / 2) * (dist x x' ^ 2 / τ) := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- **\cite[Lemma 5.3]{MuS20}, second estimate** (`eq:6` with `η = 0`):
`(1 + λτ/2) d²(x, x')/τ ≤ φ(x) - φ(x')` for an exact step `x'` from `x`, when `φ` is weakly
geodesically `λ`-convex. -/
theorem ms_step_energy (hbot : NeverBot φ) (hw : WeaklyGeodesicallyConvex φ lam) (hτ : 0 < τ)
    {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) :
    (1 + lam * τ / 2) * (dist x x' ^ 2 / τ) ≤ (φ x).toReal - (φ x').toReal := by
  obtain ⟨γ, hγ, hc⟩ := hw x' (hstep.mem_dom hτ hx) x hx
  exact ms_step_energy_along hbot hτ hstep hx hγ hc

/-- **\cite[Lemma 5.3]{MuS20}, third estimate, first inequality, along one geodesic**
(`eq:cap4:2a` with `η = 0`), for `λ ≤ 0`: `(1 + λτ) d(x, x')/τ ≤ |∂φ|(x)` for an exact step `x'`
from a point `x` of finite slope, when `φ` is `λ`-convex along one geodesic from `x` to `x'`
(the slope inequality along it and the energy estimate along its reversal). -/
theorem ms_step_dist_le_slope_along (hbot : NeverBot φ) (hlam : lam ≤ 0) (hτ : 0 < τ)
    {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤)
    {γ : ℝ → X} (hγ : IsGeodesicBetween γ x x') (hcv : IsLamConvexAlong φ lam γ) :
    (1 + lam * τ) * (dist x x' / τ) ≤ (metricSlope φ x).toReal := by
  have hc := ms_step_energy_along hbot hτ hstep hx hγ.reverse hcv.reverse
  have hb := ms_slope_inequality_along hbot hlam hx hfin (hstep.mem_dom hτ hx) hγ hcv
  have hς : 0 ≤ (metricSlope φ x).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ x)
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  generalize (metricSlope φ x).toReal = ς at *
  generalize dist x x' = d at *
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · rw [← h0]
    simpa using hς
  · have h1 : d * ((1 + lam * τ) * (d / τ)) ≤ d * ς := by
      have e : d * ((1 + lam * τ) * (d / τ))
          = (1 + lam * τ / 2) * (d ^ 2 / τ) + lam / 2 * d ^ 2 := by
        field_simp
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h1 hpos

/-- **\cite[Lemma 5.3]{MuS20}, third estimate, first inequality** (`eq:cap4:2a` with `η = 0`), for
`λ ≤ 0`: `(1 + λτ) d(x, x')/τ ≤ |∂φ|(x)` for an exact step `x'` from a point `x` of finite
slope. -/
theorem ms_step_dist_le_slope (hbot : NeverBot φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) (hτ : 0 < τ) {x x' : X} (hstep : IsMMStep φ τ x x')
    (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤) :
    (1 + lam * τ) * (dist x x' / τ) ≤ (metricSlope φ x).toReal := by
  obtain ⟨γ, hγ, hc⟩ := hw x hx x' (hstep.mem_dom hτ hx)
  exact ms_step_dist_le_slope_along hbot hlam hτ hstep hx hfin hγ hc

/-- **\cite[Lemma 5.3]{MuS20}, third estimate, second inequality, along one geodesic**
(`eq:cap4:2a` with `η = 0`, so that `λ' = -λ`), for `λ ≤ 0` and `λτ ≥ -1`:
`(1 + λτ) |∂φ|(x') ≤ |∂φ|(x)`, when `φ` is `λ`-convex along one geodesic from `x` to `x'`. -/
theorem ms_step_slope_mono_along (hbot : NeverBot φ) (hlam : lam ≤ 0) (hτ : 0 < τ)
    (hq : 0 ≤ 1 + lam * τ) {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ)
    (hfin : metricSlope φ x < ⊤) {γ : ℝ → X} (hγ : IsGeodesicBetween γ x x')
    (hcv : IsLamConvexAlong φ lam γ) :
    (1 + lam * τ) * (metricSlope φ x').toReal ≤ (metricSlope φ x).toReal :=
  (mul_le_mul_of_nonneg_left (ms_step_slope_toReal_le hbot hτ hstep hx) hq).trans
    (ms_step_dist_le_slope_along hbot hlam hτ hstep hx hfin hγ hcv)

/-- **\cite[Lemma 5.3]{MuS20}, third estimate, second inequality** (`eq:cap4:2a` with
`η = 0`, so that `λ' = -λ`), for `λ ≤ 0` and `λτ ≥ -1`: `(1 + λτ) |∂φ|(x') ≤ |∂φ|(x)`. -/
theorem ms_step_slope_mono (hbot : NeverBot φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) (hτ : 0 < τ) (hq : 0 ≤ 1 + lam * τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤) :
    (1 + lam * τ) * (metricSlope φ x').toReal ≤ (metricSlope φ x).toReal := by
  obtain ⟨γ, hγ, hc⟩ := hw x hx x' (hstep.mem_dom hτ hx)
  exact ms_step_slope_mono_along hbot hlam hτ hq hstep hx hfin hγ hc

/-- **Consecutive steps** (`eq:5` and the first inequality of `eq:cap4:2a`), for `λ ≤ 0`:
if `x'` is an exact step from `x ∈ dom φ` and `x''` an exact step from `x'`, then
`(1 + λτ) d(x', x'') ≤ d(x, x')`. -/
theorem ms_step_dist_mono (hbot : NeverBot φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) (hτ : 0 < τ) {x x' x'' : X}
    (hstep : IsMMStep φ τ x x') (hstep' : IsMMStep φ τ x' x'') (hx : x ∈ dom φ) :
    (1 + lam * τ) * dist x' x'' ≤ dist x x' := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  have hs := ms_step_slope_le hbot hτ hstep hx
  have hfin : metricSlope φ x' < ⊤ := lt_of_le_of_lt hs (EReal.coe_lt_top _)
  have h3 := ms_step_dist_le_slope hbot hlam hw hτ hstep' hx' hfin
  have h4 : (metricSlope φ x').toReal ≤ dist x x' / τ := metricSlope_toReal_le hs
  have h7 := mul_le_mul_of_nonneg_right (h3.trans h4) hτ.le
  have e1 : (1 + lam * τ) * (dist x' x'' / τ) * τ = (1 + lam * τ) * dist x' x'' := by
    field_simp
  have e2 : dist x x' / τ * τ = dist x x' := by field_simp
  rw [e1, e2] at h7
  exact h7

end EVIPaper.Sec2
