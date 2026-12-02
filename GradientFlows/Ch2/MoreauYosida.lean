module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.Discrete
public import EVIPaper.Sec2.MS.Apriori

/-!
# AGS Section 3.1: the Moreau–Yosida approximation

For every real `p > 1` (the book proves `p = 2` and states the `p`-forms in Remark 3.1.7):

* `GradientFlows.moreauYosidaP_antitone` — `τ ↦ φ_τ(u)` is nonincreasing and `≤ φ(u)` ((3.1.5),
  first relation).
* `GradientFlows.dist_le_dist_of_mem_resolvent`, `GradientFlows.le_of_mem_resolvent` — for
  `τ₀ < τ₁`, minimisers satisfy `d(u_{τ₀}, u) ≤ d(u_{τ₁}, u)` and `φ(u_{τ₁}) ≤ φ(u_{τ₀})`
  ((3.1.5)).
* `GradientFlows.metricSlope_le_of_mem_resolvent` — **Lemma 3.1.3**:
  `|∂φ|(u_τ) ≤ (d(u_τ, u)/τ)^{p-1}` ((3.1.9), (3.1.24)).

The standing assumption is that `φ` is proper (`NeverBot φ` and `dom φ` nonempty), as in (1.2.1).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-- `x^p - y^p ≤ p x^{p-1} (x - y)` for `0 ≤ y ≤ x` and `p ≥ 1` (Bernoulli). -/
theorem rpow_sub_rpow_le {x y p : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hp : 1 ≤ p) :
    x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y) := by
  rcases eq_or_lt_of_le (hy.trans hyx) with hx0 | hx0
  · have : y = 0 := le_antisymm (hx0 ▸ hyx) hy
    subst this; rw [← hx0]; simp
  -- `(y/x)^p ≥ 1 + p (y/x - 1)`
  have hb := one_add_mul_self_le_rpow_one_add (s := y / x - 1)
    (by have := div_nonneg hy hx0.le; linarith) hp
  rw [add_sub_cancel, Real.div_rpow hy hx0.le, le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)] at hb
  have hxp : x ^ p = x ^ (p - 1) * x := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have e : (1 + p * (y / x - 1)) * x ^ p = x ^ p - p * x ^ (p - 1) * (x - y) := by
    rw [hxp]; field_simp; ring
  linarith

variable {X : Type*} [MetricSpace X]

/-- `Φ(τ, u; v) = φ(v) + τ^{1-p}/p · d(u, v)^p` for `τ > 0`. -/
theorem mmFunctionalP_eq {φ : X → EReal} {p τ : ℝ} (hτ : 0 < τ) (u v : X) :
    mmFunctionalP φ p τ u v = φ v + ((τ ^ (1 - p) / p * dist u v ^ p : ℝ) : EReal) := by
  rw [mmFunctionalP, div_eq_mul_one_div (dist u v ^ p), one_div_mul_rpow_sub_one hτ, mul_comm]

/-- **AGS (3.1.5), first relation**: for `p ≥ 1`, `τ ↦ φ_τ(u)` is nonincreasing on `(0, ∞)`. -/
theorem moreauYosidaP_antitone {φ : X → EReal} {p : ℝ} (hp : 1 ≤ p) (u : X) :
    AntitoneOn (fun τ => moreauYosidaP φ p τ u) (Ioi 0) := by
  intro τ₀ h₀ τ₁ _ hτ
  have h₀' : (0 : ℝ) < τ₀ := h₀
  refine iInf_mono fun v => ?_
  rw [mmFunctionalP_eq h₀', mmFunctionalP_eq (h₀'.trans_le hτ)]
  refine add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos h₀' hτ (by linarith))
    (by linarith)

/-- A minimiser has finite energy when `φ` is proper. -/
theorem mem_dom_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ : ℝ} {u v : X} (hv : v ∈ resolvent φ p τ u) : v ∈ dom φ := by
  obtain ⟨w, hw⟩ := hD
  have h := hv w
  rw [mmFunctionalP] at h
  have hfin : φ w + ((dist u w ^ p / (p * τ ^ (p - 1)) : ℝ) : EReal) < ⊤ := by
    rw [← EReal.coe_toReal (mem_dom.1 hw).ne (hnb w), ← EReal.coe_add]
    exact EReal.coe_lt_top _
  rw [mmFunctionalP] at h
  by_contra hv'
  rw [mem_dom, not_lt, top_le_iff] at hv'
  rw [hv', EReal.top_add_coe] at h
  exact absurd (lt_of_le_of_lt h hfin) (lt_irrefl _)

/-- Minimality of `v ∈ J_τ[u]` against `w ∈ dom φ`, in real numbers. -/
theorem toReal_add_le_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ) {p τ : ℝ} (hτ : 0 < τ)
    {u v w : X} (hv : v ∈ resolvent φ p τ u) (hvD : v ∈ dom φ) (hw : w ∈ dom φ) :
    (φ v).toReal + τ ^ (1 - p) / p * dist u v ^ p ≤
      (φ w).toReal + τ ^ (1 - p) / p * dist u w ^ p := by
  have h := hv w
  rw [mmFunctionalP_eq hτ, mmFunctionalP_eq hτ, ← EReal.coe_toReal (mem_dom.1 hvD).ne (hnb v),
    ← EReal.coe_toReal (mem_dom.1 hw).ne (hnb w), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  exact h

/-- **AGS (3.1.5)**: for `τ₀ < τ₁` and minimisers `u₀ ∈ J_{τ₀}[u]`, `u₁ ∈ J_{τ₁}[u]`,
`d(u₀, u) ≤ d(u₁, u)` and `φ(u₁) ≤ φ(u₀)`. -/
theorem dist_le_dist_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ₀ τ₁ : ℝ} (hp : 1 < p) (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) {u u₀ u₁ : X}
    (h₀ : u₀ ∈ resolvent φ p τ₀ u) (h₁ : u₁ ∈ resolvent φ p τ₁ u) :
    dist u₀ u ≤ dist u₁ u ∧ φ u₁ ≤ φ u₀ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans hτ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD₀ := mem_dom_of_mem_resolvent hnb hD h₀
  have hD₁ := mem_dom_of_mem_resolvent hnb hD h₁
  have e₀ := toReal_add_le_of_mem_resolvent hnb hτ₀ h₀ hD₀ hD₁
  have e₁ := toReal_add_le_of_mem_resolvent hnb hτ₁ h₁ hD₁ hD₀
  set c₀ := τ₀ ^ (1 - p) / p
  set c₁ := τ₁ ^ (1 - p) / p
  have hc : c₁ < c₀ := div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_neg hτ₀ hτ (by linarith)) hp0
  have hc₁ : 0 < c₁ := div_pos (Real.rpow_pos_of_pos hτ₁ _) hp0
  have hdp : dist u u₀ ^ p ≤ dist u u₁ ^ p := by nlinarith
  have hd : dist u u₀ ≤ dist u u₁ :=
    (Real.rpow_le_rpow_iff dist_nonneg dist_nonneg hp0).1 hdp
  refine ⟨by rwa [dist_comm u₀, dist_comm u₁], ?_⟩
  rw [← EReal.coe_toReal (mem_dom.1 hD₁).ne (hnb u₁),
    ← EReal.coe_toReal (mem_dom.1 hD₀).ne (hnb u₀), EReal.coe_le_coe_iff]
  nlinarith

/-- **AGS Lemma 3.1.3** (`p`-form (3.1.24)): a minimiser `u_τ ∈ J_τ[u]` has finite slope,
`|∂φ|(u_τ) ≤ (d(u_τ, u)/τ)^{p-1}`; for `p = 2` this is (3.1.9). -/
theorem metricSlope_le_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ)
    (hD : (dom φ).Nonempty) {p τ : ℝ} (hp : 1 < p) (hτ : 0 < τ) {u uτ : X}
    (h : uτ ∈ resolvent φ p τ u) :
    metricSlope φ uτ ≤ (((dist uτ u / τ) ^ (p - 1) : ℝ) : EReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD' := mem_dom_of_mem_resolvent hnb hD h
  set d₀ := dist u uτ
  refine metricSlope_le_of_eventually_le hnb hD' (by positivity) fun ε hε => ?_
  -- continuity of `r ↦ τ^{1-p} (d₀ + r)^{p-1}` at `r = 0`
  have hcont : ContinuousAt (fun r : ℝ => τ ^ (1 - p) * (d₀ + r) ^ (p - 1)) 0 :=
    continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inr (by linarith)))
  have hval : τ ^ (1 - p) * (d₀ + 0) ^ (p - 1) = (dist uτ u / τ) ^ (p - 1) := by
    rw [add_zero, dist_comm, Real.div_rpow dist_nonneg hτ.le,
      show 1 - p = -(p - 1) by ring, Real.rpow_neg hτ.le]
    ring
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), τ ^ (1 - p) * (d₀ + r) ^ (p - 1) <
      (dist uτ u / τ) ^ (p - 1) + ε := by
    exact hcont.eventually (Iio_mem_nhds (by simp only [] at hval ⊢; rw [hval]; linarith))
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : ∀ᶠ z in 𝓝[≠] uτ, dist z uτ < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds uτ hδ)
  filter_upwards [hball] with z hz hzD
  have hmin := toReal_add_le_of_mem_resolvent hnb hτ h hD' hzD
  set c := τ ^ (1 - p) / p
  have hc : 0 ≤ c := div_nonneg (Real.rpow_nonneg hτ.le _) hp0.le
  have hdz : dist uτ z = dist z uτ := dist_comm _ _
  have hbound : τ ^ (1 - p) * (d₀ + dist z uτ) ^ (p - 1) ≤ (dist uτ u / τ) ^ (p - 1) + ε :=
    (hδev (by simpa using hz)).le
  -- `d(u,z)^p - d₀^p ≤ p (d₀ + d(z,uτ))^{p-1} d(z,uτ)`
  have htri : dist u z ≤ d₀ + dist z uτ := by
    have := dist_triangle u uτ z; rw [dist_comm uτ z] at this; exact this
  have hpow : dist u z ^ p - d₀ ^ p ≤ p * (d₀ + dist z uτ) ^ (p - 1) * dist z uτ := by
    have h1 : dist u z ^ p ≤ (d₀ + dist z uτ) ^ p :=
      Real.rpow_le_rpow dist_nonneg htri hp0.le
    have h2 := rpow_sub_rpow_le (dist_nonneg (x := u) (y := uτ))
      (le_add_of_nonneg_right (dist_nonneg (x := z) (y := uτ))) hp.le
    have e : d₀ + dist z uτ - d₀ = dist z uτ := by ring
    rw [e] at h2
    linarith
  have hkey : (φ uτ).toReal - (φ z).toReal ≤ c * (p * (d₀ + dist z uτ) ^ (p - 1) * dist z uτ) := by
    have := mul_le_mul_of_nonneg_left hpow hc
    nlinarith
  have hcp : c * p = τ ^ (1 - p) := by
    simp only [c]; field_simp
  calc (φ uτ).toReal - (φ z).toReal
      ≤ c * (p * (d₀ + dist z uτ) ^ (p - 1) * dist z uτ) := hkey
    _ = τ ^ (1 - p) * (d₀ + dist z uτ) ^ (p - 1) * dist uτ z := by
        rw [hdz, ← hcp]; ring
    _ ≤ ((dist uτ u / τ) ^ (p - 1) + ε) * dist uτ z :=
        mul_le_mul_of_nonneg_right hbound dist_nonneg

/-! ### The limits as `τ ↓ 0` ((3.1.6)) -/

/-- The bound (2.2.6) with the splitting `s = 1/2`, valid for every `τ > 0`:
`Φ(τ, u; v) ≥ (τ^{1-p} - 2^{p-1} τ*^{1-p})/p · d(v,u)^p + m - 2^{p-1} τ*^{1-p}/p · d(u,u*)^p`. -/
theorem le_mmFunctionalP_half {φ : X → EReal} {p τ τs m : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ)
    (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (u v : X) :
    (((τ ^ (1 - p) - 2 ^ (p - 1) * τs ^ (1 - p)) / p * dist v u ^ p + m -
      2 ^ (p - 1) * τs ^ (1 - p) / p * dist u us ^ p : ℝ) : EReal) ≤ mmFunctionalP φ p τ u v := by
  have h := le_mmFunctionalP hp hτ hτs (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hm u v
  have e : (1 / 2 : ℝ) ^ (1 - p) = 2 ^ (p - 1) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
  have e' : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rwa [e', e] at h

/-- The coefficient `(τ^{1-p} - K)/p` tends to `+∞` as `τ ↓ 0`, for `p > 1`. -/
theorem tendsto_coeff_atTop {p K : ℝ} (hp : 1 < p) :
    Tendsto (fun τ : ℝ => (τ ^ (1 - p) - K) / p) (𝓝[>] 0) atTop :=
  ((tendsto_rpow_neg_nhdsGT_zero (by linarith : 1 - p < 0)).atTop_add
    (tendsto_const_nhds (x := -K))).atTop_div_const (zero_lt_one.trans hp) |>.congr
    fun τ => by ring_nf

/-- **AGS (3.1.6), distance part**: for `u ∈ D(φ)`, minimisers converge to `u` as `τ ↓ 0`,
uniformly in the choice of the minimiser (`d⁺_τ(u) → 0`). No lower semicontinuity is needed. -/
theorem eventually_dist_lt_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ}
    (hp : 1 < p) (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {u : X}
    (hu : u ∈ dom φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] 0, ∀ v ∈ resolvent φ p τ u, dist v u < ε := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set K := 2 ^ (p - 1) * τs ^ (1 - p)
  set C := (φ u).toReal - m + K / p * dist u us ^ p
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  filter_upwards [(tendsto_coeff_atTop (K := K) hp).eventually_gt_atTop (max C 0 / ε ^ p),
    self_mem_nhdsWithin] with τ hA hτ v hv
  have hτ' : (0 : ℝ) < τ := hτ
  set A := (τ ^ (1 - p) - K) / p
  have hApos : 0 < A := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hεp.le) hA
  have hup : mmFunctionalP φ p τ u v ≤ (((φ u).toReal : ℝ) : EReal) := by
    refine (hv u).trans ?_
    rw [mmFunctionalP_self φ hp0, EReal.coe_toReal (mem_dom.1 hu).ne (hnb u)]
  have hlow := le_mmFunctionalP_half hp.le hτ' hτs hm u v
  have hle : A * dist v u ^ p ≤ C := by
    have := EReal.coe_le_coe_iff.1 (hlow.trans hup)
    simp only [A, C, K] at this ⊢
    linarith
  by_contra hge
  push Not at hge
  have h1 : A * ε ^ p ≤ A * dist v u ^ p :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hge hp0.le) hApos.le
  have h2 : max C 0 < A * ε ^ p := by rw [div_lt_iff₀ hεp] at hA; linarith
  linarith [le_max_left C 0]

/-- **AGS (3.1.6), first limit**: for lower semicontinuous `φ`, `φ_τ(u) → φ(u)` as `τ ↓ 0`, for
every `u` (also `φ(u) = +∞`). -/
theorem tendsto_moreauYosidaP {φ : X → EReal} (hlsc : LowerSemicontinuous φ) {p τs m : ℝ}
    (hp : 1 < p) (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) (u : X) :
    Tendsto (fun τ => moreauYosidaP φ p τ u) (𝓝[>] 0) (𝓝 (φ u)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun τ => (moreauYosidaP_le φ hp0 τ u).trans_lt ha⟩
  obtain ⟨a', haa', ha'⟩ := exists_between ha
  have ha'top : a' ≠ ⊤ := ne_top_of_lt ha'
  have ha'bot : a' ≠ ⊥ := ne_bot_of_gt haa'
  set r := a'.toReal
  have hr : a' = r := (EReal.coe_toReal ha'top ha'bot).symm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc u a' ha')
  set K := 2 ^ (p - 1) * τs ^ (1 - p)
  have hδp : 0 < δ ^ p := Real.rpow_pos_of_pos hδ p
  filter_upwards [(tendsto_coeff_atTop (K := K) hp).eventually_gt_atTop
      (max ((r - m + K / p * dist u us ^ p) / δ ^ p) 0), self_mem_nhdsWithin] with τ hA hτ
  have hτ' : (0 : ℝ) < τ := hτ
  set A := (τ ^ (1 - p) - K) / p
  have hApos : 0 < A := lt_of_le_of_lt (le_max_right _ _) hA
  refine haa'.trans_le (le_iInf fun v => ?_)
  rcases lt_or_ge (dist v u) δ with hvδ | hvδ
  · refine (hball hvδ).le.trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 ?_))
    exact div_nonneg (Real.rpow_nonneg dist_nonneg _)
      (mul_pos hp0 (Real.rpow_pos_of_pos hτ' _)).le
  · refine le_trans ?_ (le_mmFunctionalP_half hp.le hτ' hτs hm u v)
    rw [hr, EReal.coe_le_coe_iff]
    have h1 : A * δ ^ p ≤ A * dist v u ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hvδ hp0.le) hApos.le
    have h2 : r - m + K / p * dist u us ^ p < A * δ ^ p := by
      have := (le_max_left _ _).trans_lt hA
      rwa [div_lt_iff₀ hδp] at this
    simp only [A, K] at h1 h2 ⊢
    linarith

/-- **AGS (3.1.6), energy part**: for lower semicontinuous proper `φ` and `u ∈ D(φ)`,
`φ(u_τ) → φ(u)` as `τ ↓ 0`, uniformly in the minimiser; moreover `φ(u_τ) ≤ φ(u)`. -/
theorem eventually_lt_of_mem_resolvent {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {p τs m : ℝ} (hp : 1 < p) (hτs : 0 < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {u : X} (hu : u ∈ dom φ) {a : EReal}
    (ha : a < φ u) : ∀ᶠ τ in 𝓝[>] 0, ∀ v ∈ resolvent φ p τ u, a < φ v := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc u a ha)
  filter_upwards [eventually_dist_lt_of_mem_resolvent hnb hp hτs hm hu hδ] with τ h v hv
  exact hball (h v hv)

/-- A minimiser has energy at most `φ(u)`: `φ(u_τ) ≤ Φ(τ, u; u_τ) ≤ Φ(τ, u; u) = φ(u)`. -/
theorem le_of_mem_resolvent {φ : X → EReal} {p τ : ℝ} (hp : 0 < p) (hτ : 0 < τ) {u v : X}
    (hv : v ∈ resolvent φ p τ u) : φ v ≤ φ u := by
  refine le_trans ?_ ((hv u).trans_eq (mmFunctionalP_self φ hp τ u))
  rw [mmFunctionalP_eq hτ]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg
    (div_nonneg (Real.rpow_nonneg hτ.le _) hp.le) (Real.rpow_nonneg dist_nonneg _)))

/-! ### `d±_τ(u)` and the bounds (3.1.13)–(3.1.15) -/

/-- `d⁺_τ(u) = sup {d(u_τ, u) : u_τ ∈ J_τ[u]}` (AGS (3.1.3)); `0` if `J_τ[u] = ∅`. -/
noncomputable def dPlus (φ : X → EReal) (p τ : ℝ) (u : X) : ℝ :=
  sSup ((fun v => dist v u) '' resolvent φ p τ u)

/-- `d⁻_τ(u) = inf {d(u_τ, u) : u_τ ∈ J_τ[u]}` (AGS (3.1.3)); `0` if `J_τ[u] = ∅`. -/
noncomputable def dMinus (φ : X → EReal) (p τ : ℝ) (u : X) : ℝ :=
  sInf ((fun v => dist v u) '' resolvent φ p τ u)

/-- `c(τ) = τ^{1-p}/p`, the coefficient of `d^p` in `Φ(τ, ·; ·)`. -/
noncomputable def coeffP (p τ : ℝ) : ℝ := τ ^ (1 - p) / p

theorem coeffP_strictAntiOn {p : ℝ} (hp : 1 < p) : StrictAntiOn (coeffP p) (Ioi 0) :=
  fun _ ha _ _ hab => div_lt_div_of_pos_right
    (Real.rpow_lt_rpow_of_neg ha hab (by linarith)) (zero_lt_one.trans hp)

/-- The values of `Φ(τ, u; ·)` at points of `D(φ)` are real. -/
theorem mmFunctionalP_eq_coe {φ : X → EReal} (hnb : NeverBot φ) {p τ : ℝ} (hτ : 0 < τ) {u v : X}
    (hv : v ∈ dom φ) :
    mmFunctionalP φ p τ u v = (((φ v).toReal + coeffP p τ * dist u v ^ p : ℝ) : EReal) := by
  rw [mmFunctionalP_eq hτ, EReal.coe_add, EReal.coe_toReal (mem_dom.1 hv).ne (hnb v), coeffP]

/-- For a minimiser `v`, `φ_τ(u) = φ(v) + c(τ) d(u, v)^p`, a real number. -/
theorem moreauYosidaP_eq_of_mem_resolvent {φ : X → EReal} (hnb : NeverBot φ)
    (hD : (dom φ).Nonempty) {p τ : ℝ} (hτ : 0 < τ) {u v : X} (hv : v ∈ resolvent φ p τ u) :
    moreauYosidaP φ p τ u = (((φ v).toReal + coeffP p τ * dist u v ^ p : ℝ) : EReal) := by
  rw [← mmFunctionalP_eq_moreauYosidaP hv,
    mmFunctionalP_eq_coe hnb hτ (mem_dom_of_mem_resolvent hnb hD hv)]

/-- `φ_τ(u) ≤ Φ(τ, u; w)` in real numbers, for `w ∈ D(φ)`. -/
theorem moreauYosidaP_toReal_le {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ : ℝ} (hτ : 0 < τ) {u v w : X} (hv : v ∈ resolvent φ p τ u) (hw : w ∈ dom φ) :
    (moreauYosidaP φ p τ u).toReal ≤ (φ w).toReal + coeffP p τ * dist u w ^ p := by
  have h : moreauYosidaP φ p τ u ≤ mmFunctionalP φ p τ u w := iInf_le _ w
  rw [moreauYosidaP_eq_of_mem_resolvent hnb hD hτ hv, mmFunctionalP_eq_coe hnb hτ hw,
    EReal.coe_le_coe_iff] at h
  rw [moreauYosidaP_eq_of_mem_resolvent hnb hD hτ hv, EReal.toReal_coe]
  exact h

/-- **AGS (3.1.13)–(3.1.14)**: for `τ₀ < τ₁` and minimisers `u₀ ∈ J_{τ₀}[u]`, `u₁ ∈ J_{τ₁}[u]`,
`(c(τ₀) - c(τ₁)) d(u,u₀)^p ≤ φ_{τ₀}(u) - φ_{τ₁}(u) ≤ (c(τ₀) - c(τ₁)) d(u,u₁)^p`. -/
theorem moreauYosidaP_sub_bounds {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁) {u u₀ u₁ : X}
    (h₀ : u₀ ∈ resolvent φ p τ₀ u) (h₁ : u₁ ∈ resolvent φ p τ₁ u) :
    (coeffP p τ₀ - coeffP p τ₁) * dist u u₀ ^ p ≤
        (moreauYosidaP φ p τ₀ u).toReal - (moreauYosidaP φ p τ₁ u).toReal ∧
      (moreauYosidaP φ p τ₀ u).toReal - (moreauYosidaP φ p τ₁ u).toReal ≤
        (coeffP p τ₀ - coeffP p τ₁) * dist u u₁ ^ p := by
  have a₀ := moreauYosidaP_toReal_le hnb hD hτ₀ h₀ (mem_dom_of_mem_resolvent hnb hD h₁)
  have a₁ := moreauYosidaP_toReal_le hnb hD hτ₁ h₁ (mem_dom_of_mem_resolvent hnb hD h₀)
  have e₀ : (moreauYosidaP φ p τ₀ u).toReal = (φ u₀).toReal + coeffP p τ₀ * dist u u₀ ^ p := by
    rw [moreauYosidaP_eq_of_mem_resolvent hnb hD hτ₀ h₀, EReal.toReal_coe]
  have e₁ : (moreauYosidaP φ p τ₁ u).toReal = (φ u₁).toReal + coeffP p τ₁ * dist u u₁ ^ p := by
    rw [moreauYosidaP_eq_of_mem_resolvent hnb hD hτ₁ h₁, EReal.toReal_coe]
  constructor <;> nlinarith

/-- Distances of minimisers are bounded for `0 < τ < τ*` (Lemma 2.2.1). -/
theorem bddAbove_dist_resolvent {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ τs : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hττs : τ < τs) {us : X}
    (hus : ⊥ < moreauYosidaP φ p τs us) (u : X) :
    BddAbove ((fun v => dist v u) '' resolvent φ p τ u) := by
  obtain ⟨w, hw⟩ := hD
  set c := (φ w).toReal + coeffP p τ * dist u w ^ p
  obtain ⟨R, hR⟩ :=
    (isBounded_sublevel_mmFunctionalP hp hτ hττs hus u c).subset_closedBall u
  refine ⟨R, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hR ((hv w).trans_eq (mmFunctionalP_eq_coe hnb hτ hw))

theorem dist_le_dPlus {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ τs : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hττs : τ < τs) {us : X}
    (hus : ⊥ < moreauYosidaP φ p τs us) {u v : X} (hv : v ∈ resolvent φ p τ u) :
    dist v u ≤ dPlus φ p τ u :=
  le_csSup (bddAbove_dist_resolvent hnb hD hp hτ hττs hus u) ⟨v, hv, rfl⟩

theorem dMinus_le_dist {φ : X → EReal} {p τ : ℝ} {u v : X} (hv : v ∈ resolvent φ p τ u) :
    dMinus φ p τ u ≤ dist v u :=
  csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact dist_nonneg⟩ ⟨v, hv, rfl⟩

theorem dPlus_nonneg (φ : X → EReal) (p τ : ℝ) (u : X) : 0 ≤ dPlus φ p τ u :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ dist_nonneg

theorem dMinus_nonneg (φ : X → EReal) (p τ : ℝ) (u : X) : 0 ≤ dMinus φ p τ u :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ dist_nonneg

theorem dMinus_le_dPlus {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ τs : ℝ} (hp : 1 < p) (hτ : 0 < τ) (hττs : τ < τs) {us : X}
    (hus : ⊥ < moreauYosidaP φ p τs us) {u : X} (hJ : (resolvent φ p τ u).Nonempty) :
    dMinus φ p τ u ≤ dPlus φ p τ u := by
  obtain ⟨v, hv⟩ := hJ
  exact (dMinus_le_dist hv).trans (dist_le_dPlus hnb hD hp hτ hττs hus hv)

/-- **AGS (3.1.5), last relation**: `d⁺_{τ₀}(u) ≤ d⁻_{τ₁}(u)` for `τ₀ < τ₁`. -/
theorem dPlus_le_dMinus {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τ₀ τ₁ : ℝ} (hp : 1 < p) (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) {u : X}
    (hJ₀ : (resolvent φ p τ₀ u).Nonempty) (hJ₁ : (resolvent φ p τ₁ u).Nonempty) :
    dPlus φ p τ₀ u ≤ dMinus φ p τ₁ u := by
  refine csSup_le (hJ₀.image _) ?_
  rintro _ ⟨v₀, h₀, rfl⟩
  refine le_csInf (hJ₁.image _) ?_
  rintro _ ⟨v₁, h₁, rfl⟩
  exact (dist_le_dist_of_mem_resolvent hnb hD hp hτ₀ hτ h₀ h₁).1

/-- `τ ↦ d⁺_τ(u)` is nondecreasing on `(0, τ*)` when minimisers exist there. -/
theorem dPlus_monotoneOn {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) :
    MonotoneOn (fun τ => dPlus φ p τ u) (Ioo 0 τs) := by
  intro τ₀ h₀ τ₁ h₁ hτ
  rcases eq_or_lt_of_le hτ with rfl | hlt
  · exact le_rfl
  exact (dPlus_le_dMinus hnb hD hp h₀.1 hlt (hJ _ h₀) (hJ _ h₁)).trans
    (dMinus_le_dPlus hnb hD hp h₁.1 h₁.2 hus (hJ _ h₁))

/-- **AGS (3.1.7)**: `d⁻_τ(u) = d⁺_τ(u)` at every `τ ∈ (0, τ*)` where `τ ↦ d⁺_τ(u)` is
left-continuous; hence outside a countable set. -/
theorem dMinus_eq_dPlus_of_continuousWithinAt {φ : X → EReal} (hnb : NeverBot φ)
    (hD : (dom φ).Nonempty) {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us)
    {u : X} (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {τ : ℝ} (hτ : τ ∈ Ioo 0 τs)
    (hc : ContinuousWithinAt (fun τ => dPlus φ p τ u) (Ioo 0 τs ∩ Iio τ) τ) :
    dMinus φ p τ u = dPlus φ p τ u := by
  refine le_antisymm (dMinus_le_dPlus hnb hD hp hτ.1 hτ.2 hus (hJ τ hτ)) ?_
  have hne : (𝓝[Ioo 0 τs ∩ Iio τ] τ).NeBot := by
    rw [show Ioo 0 τs ∩ Iio τ = Ioo 0 τ by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hτ.2⟩, h2⟩]
    exact right_nhdsWithin_Ioo_neBot hτ.1
  refine le_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with τ' hτ'
  exact dPlus_le_dMinus hnb hD hp hτ'.1.1 hτ'.2 (hJ _ hτ'.1) (hJ τ hτ)

theorem countable_dMinus_ne_dPlus {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) :
    {τ ∈ Ioo 0 τs | dMinus φ p τ u ≠ dPlus φ p τ u}.Countable := by
  refine ((dPlus_monotoneOn hnb hD hp hus hJ).countable_not_continuousWithinAt_Iio).mono ?_
  rintro τ ⟨hτ, hne⟩
  exact ⟨hτ, fun hc => hne (dMinus_eq_dPlus_of_continuousWithinAt hnb hD hp hus hJ hτ hc)⟩

/-! ### The derivative of `τ ↦ φ_τ(u)` (Theorem 3.1.4) -/

theorem hasDerivAt_coeffP {p τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (coeffP p) ((1 - p) * τ ^ (-p) / p) τ := by
  have h := (Real.hasDerivAt_rpow_const (x := τ) (p := 1 - p) (Or.inl hτ.ne')).div_const p
  rw [show 1 - p - 1 = -p by ring] at h
  exact h

/-- **AGS (3.1.15)** with `d±`: for `0 < τ₀ < τ₁ < τ*` (minimisers existing at both),
`(c(τ₀) - c(τ₁)) d⁺_{τ₀}(u)^p ≤ φ_{τ₀}(u) - φ_{τ₁}(u) ≤ (c(τ₀) - c(τ₁)) d⁻_{τ₁}(u)^p`. -/
theorem moreauYosidaP_sub_bounds_dPlus_dMinus {φ : X → EReal} (hnb : NeverBot φ)
    (hD : (dom φ).Nonempty) {p τ₀ τ₁ : ℝ} (hp : 1 < p) (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) {u : X}
    (hJ₀ : (resolvent φ p τ₀ u).Nonempty) (hJ₁ : (resolvent φ p τ₁ u).Nonempty) :
    (coeffP p τ₀ - coeffP p τ₁) * dPlus φ p τ₀ u ^ p ≤
        (moreauYosidaP φ p τ₀ u).toReal - (moreauYosidaP φ p τ₁ u).toReal ∧
      (moreauYosidaP φ p τ₀ u).toReal - (moreauYosidaP φ p τ₁ u).toReal ≤
        (coeffP p τ₀ - coeffP p τ₁) * dMinus φ p τ₁ u ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hτ₁ : 0 < τ₁ := hτ₀.trans hτ
  set k := coeffP p τ₀ - coeffP p τ₁
  have hk : 0 < k := sub_pos.2 (coeffP_strictAntiOn hp hτ₀ hτ₁ hτ)
  set Δ := (moreauYosidaP φ p τ₀ u).toReal - (moreauYosidaP φ p τ₁ u).toReal
  obtain ⟨u₀, h₀⟩ := hJ₀
  obtain ⟨u₁, h₁⟩ := hJ₁
  have hΔ : 0 ≤ Δ := le_trans (mul_nonneg hk.le (Real.rpow_nonneg dist_nonneg _))
    (moreauYosidaP_sub_bounds hnb hD hτ₀ hτ₁ h₀ h₁).1
  have hΔk : 0 ≤ Δ / k := div_nonneg hΔ hk.le
  constructor
  · have hle : dPlus φ p τ₀ u ≤ (Δ / k) ^ p⁻¹ := by
      refine csSup_le ⟨_, u₀, h₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Real.le_rpow_inv_iff_of_pos dist_nonneg hΔk hp0, le_div_iff₀ hk, mul_comm, dist_comm]
      exact (moreauYosidaP_sub_bounds hnb hD hτ₀ hτ₁ hv h₁).1
    have := (Real.le_rpow_inv_iff_of_pos (dPlus_nonneg _ _ _ _) hΔk hp0).1 hle
    rw [le_div_iff₀ hk] at this
    linarith
  · have hle : (Δ / k) ^ p⁻¹ ≤ dMinus φ p τ₁ u := by
      refine le_csInf ⟨_, u₁, h₁, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Real.rpow_inv_le_iff_of_pos hΔk dist_nonneg hp0, div_le_iff₀ hk, mul_comm, dist_comm]
      exact (moreauYosidaP_sub_bounds hnb hD hτ₀ hτ₁ h₀ hv).2
    have := (Real.rpow_inv_le_iff_of_pos hΔk (dMinus_nonneg _ _ _ _) hp0).1 hle
    rw [div_le_iff₀ hk] at this
    linarith

/-- **AGS Theorem 3.1.4, (3.1.11)/(3.1.26)**: at every `τ ∈ (0, τ*)` where `τ ↦ d⁺_τ(u)` is
continuous (all but countably many), `τ ↦ φ_τ(u)` is differentiable with derivative
`c'(τ) d⁺_τ(u)^p = -(p-1)/p · d±_τ(u)^p / τ^p`. Minimisers are assumed to exist on `(0, τ*)`
((3.1.4)). -/
theorem hasDerivAt_moreauYosidaP {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {τ : ℝ} (hτ : τ ∈ Ioo 0 τs)
    (hc : ContinuousWithinAt (fun r => dPlus φ p r u) (Ioo 0 τs) τ) :
    HasDerivAt (fun r => (moreauYosidaP φ p r u).toReal)
      ((1 - p) * τ ^ (-p) / p * dPlus φ p τ u ^ p) τ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set F := fun r => (moreauYosidaP φ p r u).toReal
  set D := dPlus φ p τ u
  set c' := (1 - p) * τ ^ (-p) / p
  have hslope_c : Tendsto (slope (coeffP p) τ) (𝓝[≠] τ) (𝓝 c') :=
    hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_coeffP hτ.1)
  have hI : Ioo 0 τs ∈ 𝓝 τ := Ioo_mem_nhds hτ.1 hτ.2
  have hDcont : Tendsto (fun r => dPlus φ p r u) (𝓝 τ) (𝓝 D) :=
    (hc.continuousAt hI).tendsto
  have hlimD : Tendsto (fun r => c' * 0 + slope (coeffP p) τ r * dPlus φ p r u ^ p) (𝓝[≠] τ)
      (𝓝 (c' * 0 + c' * D ^ p)) :=
    tendsto_const_nhds.add (hslope_c.mul
      ((hDcont.mono_left nhdsWithin_le_nhds).rpow_const (Or.inr hp0.le)))
  simp only [mul_zero, zero_add] at hlimD
  -- right derivative
  have hR : HasDerivWithinAt F (c' * D ^ p) (Ioi τ) τ := by
    refine (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ)).2 ?_
    have hmin : Tendsto (fun r => slope (coeffP p) τ r * dMinus φ p r u ^ p) (𝓝[>] τ)
        (𝓝 (c' * D ^ p)) := by
      have hDm : Tendsto (fun r => dMinus φ p r u) (𝓝[>] τ) (𝓝 D) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (hDcont.mono_left nhdsWithin_le_nhds) ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT hτ.2] with r hr
          exact dPlus_le_dMinus hnb hD hp hτ.1 hr.1 (hJ τ hτ) (hJ r ⟨hτ.1.trans hr.1, hr.2⟩)
        · filter_upwards [Ioo_mem_nhdsGT hτ.2] with r hr
          exact dMinus_le_dPlus hnb hD hp (hτ.1.trans hr.1) hr.2 hus
            (hJ r ⟨hτ.1.trans hr.1, hr.2⟩)
      exact (hslope_c.mono_left (nhdsWithin_mono _ fun r hr => ne_of_gt hr)).mul
        (hDm.rpow_const (Or.inr hp0.le))
    have hmax : Tendsto (fun r => slope (coeffP p) τ r * D ^ p) (𝓝[>] τ) (𝓝 (c' * D ^ p)) :=
      (hslope_c.mono_left (nhdsWithin_mono _ fun r hr => ne_of_gt hr)).mul_const _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_ <;>
    · filter_upwards [Ioo_mem_nhdsGT hτ.2] with r hr
      have hr0 : 0 < r := hτ.1.trans hr.1
      obtain ⟨b1, b2⟩ := moreauYosidaP_sub_bounds_dPlus_dMinus hnb hD hp hτ.1 hr.1 (hJ τ hτ)
        (hJ r ⟨hr0, hr.2⟩)
      have hpos : 0 < r - τ := sub_pos.2 hr.1
      simp only [slope_def_field, F]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpos]; nlinarith
  -- left derivative
  have hL : HasDerivWithinAt F (c' * D ^ p) (Iio τ) τ := by
    refine (hasDerivWithinAt_iff_tendsto_slope' (f := F) (s := Iio τ) (lt_irrefl τ)).2 ?_
    have hDm : dMinus φ p τ u = D :=
      dMinus_eq_dPlus_of_continuousWithinAt hnb hD hp hus hJ hτ (hc.mono inter_subset_left)
    have hmin : Tendsto (fun r => slope (coeffP p) τ r * dMinus φ p τ u ^ p) (𝓝[<] τ)
        (𝓝 (c' * D ^ p)) := by
      rw [hDm]
      exact (hslope_c.mono_left (nhdsWithin_mono _ fun r hr => ne_of_lt hr)).mul_const _
    have hmax : Tendsto (fun r => slope (coeffP p) τ r * dPlus φ p r u ^ p) (𝓝[<] τ)
        (𝓝 (c' * D ^ p)) :=
      hlimD.mono_left (nhdsWithin_mono _ fun r hr => ne_of_lt hr)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_ <;>
    · filter_upwards [Ioo_mem_nhdsLT hτ.1] with r hr
      obtain ⟨b1, b2⟩ := moreauYosidaP_sub_bounds_dPlus_dMinus hnb hD hp hr.1 hr.2
        (hJ r ⟨hr.1, hr.2.trans hτ.2⟩) (hJ τ hτ)
      have hneg : r - τ < 0 := sub_neg.2 hr.2
      simp only [slope_def_field, F]
      rw [div_mul_eq_mul_div, div_le_div_right_of_neg hneg]; nlinarith
  have hL' := (hasDerivWithinAt_Iio_iff_Iic.1 hL)
  have hR' := (hasDerivWithinAt_Ioi_iff_Ici.1 hR)
  have := hL'.union hR'
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **AGS Lemma 3.1.3, last sentence**: when minimisers exist for small `τ`, every point of `D(φ)`
is a limit of points of finite slope: `D(|∂φ|)` is dense in `D(φ)`. -/
theorem mem_closure_finite_slope {φ : X → EReal} (hnb : NeverBot φ) {p τs m : ℝ} (hp : 1 < p)
    (hτs : 0 < τs) {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {u : X}
    (hu : u ∈ dom φ) (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) :
    u ∈ closure {v | metricSlope φ v < ⊤} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨τ, hτ, hτI⟩ := ((eventually_dist_lt_of_mem_resolvent hnb hp hτs hm hu hε).and
    (Ioo_mem_nhdsGT hτs)).exists
  obtain ⟨v, hv⟩ := hJ τ hτI
  refine ⟨v, ?_, by rw [dist_comm]; exact hτ v hv⟩
  exact lt_of_le_of_lt (metricSlope_le_of_mem_resolvent hnb ⟨u, hu⟩ hp hτI.1 hv)
    (EReal.coe_lt_top _)

end GradientFlows
