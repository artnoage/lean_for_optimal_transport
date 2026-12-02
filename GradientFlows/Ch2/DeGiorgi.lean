module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.MoreauYosida

/-!
# AGS Theorem 3.1.4: De Giorgi's identity

For every real `p > 1`, when minimisers exist on `(0, τ*)` ((3.1.4)):

* `GradientFlows.continuousOn_moreauYosidaP` — `τ ↦ φ_τ(u)` is continuous on `(0, τ*)` (part of
  Lemma 3.1.2);
* `GradientFlows.integral_deGiorgiIntegrand` —
  `∫_a^τ (p-1)/p · d⁺_r(u)^p / r^p dr = φ_a(u) - φ_τ(u)`;
* `GradientFlows.deGiorgi_identity` — **(3.1.12)/(3.1.27)**:
  `d(u_τ, u)^p/(p τ^{p-1}) + ∫_0^τ (p-1)/p · d⁺_r(u)^p / r^p dr = φ(u) - φ(u_τ)` for `u ∈ D(φ)`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]


/-- The integrand `(p-1)/p · d⁺_r(u)^p / r^p` of (3.1.27). -/
noncomputable def deGiorgiIntegrand (φ : X → EReal) (p : ℝ) (u : X) (r : ℝ) : ℝ :=
  (p - 1) / p * r ^ (-p) * dPlus φ p r u ^ p

/-- The Lipschitz-type bound behind the continuity of `τ ↦ φ_τ(u)`: on `[a, b] ⊆ (0, τ*)`,
`|φ_x(u) - φ_y(u)| ≤ d⁺_b(u)^p |c(x) - c(y)|`. -/
theorem abs_moreauYosidaP_sub_le {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {a b : ℝ} (ha : 0 < a) (hb : b < τs)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |(moreauYosidaP φ p x u).toReal - (moreauYosidaP φ p y u).toReal| ≤
      dPlus φ p b u ^ p * |coeffP p x - coeffP p y| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmono := dPlus_monotoneOn hnb hD hp hus hJ
  have hI : ∀ z ∈ Icc a b, z ∈ Ioo 0 τs := fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
  -- the one-sided bound for `x < y`
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      |(moreauYosidaP φ p x u).toReal - (moreauYosidaP φ p y u).toReal| ≤
        dPlus φ p b u ^ p * |coeffP p x - coeffP p y| := by
    intro x hx y hy hxy
    obtain ⟨b1, b2⟩ := moreauYosidaP_sub_bounds_dPlus_dMinus hnb hD hp (hI x hx).1 hxy
      (hJ x (hI x hx)) (hJ y (hI y hy))
    have hk : 0 < coeffP p x - coeffP p y :=
      sub_pos.2 (coeffP_strictAntiOn hp (hI x hx).1 (hI y hy).1 hxy)
    have hdm : dMinus φ p y u ^ p ≤ dPlus φ p b u ^ p := by
      refine Real.rpow_le_rpow (dMinus_nonneg _ _ _ _) ?_ hp0.le
      exact (dMinus_le_dPlus hnb hD hp (hI y hy).1 (hI y hy).2 hus (hJ y (hI y hy))).trans
        (hmono (hI y hy) ⟨ha.trans_le (hx.1.trans hx.2), hb⟩ hy.2)
    have h0 : 0 ≤ (coeffP p x - coeffP p y) * dPlus φ p x u ^ p :=
      mul_nonneg hk.le (Real.rpow_nonneg (dPlus_nonneg _ _ _ _) _)
    rw [abs_of_nonneg (h0.trans b1), abs_of_pos hk]
    nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact key x hx y hy hxy
  · simp
  · rw [abs_sub_comm, abs_sub_comm (coeffP p x)]
    exact key y hy x hx hxy

theorem continuousOn_moreauYosidaP {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {a b : ℝ} (ha : 0 < a) (hb : b < τs) :
    ContinuousOn (fun r => (moreauYosidaP φ p r u).toReal) (Icc a b) := by
  intro x hx
  have hc : ContinuousWithinAt (coeffP p) (Icc a b) x :=
    (hasDerivAt_coeffP (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun y => dPlus φ p b u ^ p * dist (coeffP p y) (coeffP p x))
      (𝓝[Icc a b] x) (𝓝 (dPlus φ p b u ^ p * 0)) :=
    tendsto_const_nhds.mul ((tendsto_iff_dist_tendsto_zero.1 hc))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_moreauYosidaP_sub_le hnb hD hp hus hJ ha hb hy hx

/-- The fundamental theorem of calculus for `τ ↦ φ_τ(u)` on `[a, τ] ⊆ (0, τ*)`:
`∫_a^τ (p-1)/p · d⁺_r(u)^p / r^p dr = φ_a(u) - φ_τ(u)`. -/
theorem integral_deGiorgiIntegrand {φ : X → EReal} (hnb : NeverBot φ) (hD : (dom φ).Nonempty)
    {p τs : ℝ} (hp : 1 < p) {us : X} (hus : ⊥ < moreauYosidaP φ p τs us) {u : X}
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {a τ : ℝ} (ha : 0 < a) (haτ : a ≤ τ)
    (hτ : τ < τs) :
    IntervalIntegrable (deGiorgiIntegrand φ p u) volume a τ ∧
      ∫ r in a..τ, deGiorgiIntegrand φ p u r =
        (moreauYosidaP φ p a u).toReal - (moreauYosidaP φ p τ u).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set F := fun r => (moreauYosidaP φ p r u).toReal
  set f' := fun r => (1 - p) * r ^ (-p) / p * dPlus φ p r u ^ p
  have hsub : uIcc a τ ⊆ Ioo 0 τs := by
    rw [uIcc_of_le haτ]; exact fun z hz => ⟨ha.trans_le hz.1, hz.2.trans_lt hτ⟩
  have hmono : MonotoneOn (fun r => dPlus φ p r u ^ p) (uIcc a τ) := fun x hx y hy hxy =>
    Real.rpow_le_rpow (dPlus_nonneg _ _ _ _)
      (dPlus_monotoneOn hnb hD hp hus hJ (hsub hx) (hsub hy) hxy) hp0.le
  have hrpow : ContinuousOn (fun r : ℝ => (p - 1) / p * r ^ (-p)) (uIcc a τ) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (hsub hx).1.ne')
  have hi : IntervalIntegrable (deGiorgiIntegrand φ p u) volume a τ :=
    hmono.intervalIntegrable.continuousOn_mul hrpow
  refine ⟨hi, ?_⟩
  set S := {r ∈ Ioo 0 τs | ¬ContinuousWithinAt (fun r => dPlus φ p r u) (Ioo 0 τs) r}
  have hS : S.Countable := (dPlus_monotoneOn hnb hD hp hus hJ).countable_not_continuousWithinAt
  have hf' : f' = fun r => -deGiorgiIntegrand φ p u r := by
    funext r; simp only [f', deGiorgiIntegrand]; ring
  have hd : ∀ x ∈ Ioo a τ \ S, HasDerivAt F (f' x) x := by
    rintro x ⟨hx, hxS⟩
    have hxI : x ∈ Ioo 0 τs := ⟨ha.trans hx.1, hx.2.trans hτ⟩
    have hc : ContinuousWithinAt (fun r => dPlus φ p r u) (Ioo 0 τs) x := by
      by_contra h; exact hxS ⟨hxI, h⟩
    exact hasDerivAt_moreauYosidaP hnb hD hp hus hJ hxI hc
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le F f' haτ hS
    (continuousOn_moreauYosidaP hnb hD hp hus hJ ha hτ) hd (by rw [hf']; exact hi.neg)
  rw [hf', intervalIntegral.integral_neg] at hFTC
  simp only [F] at hFTC
  linarith

/-- **AGS Theorem 3.1.4, (3.1.12)/(3.1.27): De Giorgi's identity.** For lower semicontinuous
proper coercive `φ` (`m ≤ φ_{τ*}(u*)`), `u ∈ D(φ)`, minimisers on `(0, τ*)`, `τ ∈ (0, τ*)` and
`u_τ ∈ J_τ[u]`: the integrand is integrable on `(0, τ]` and
`c(τ) d(u, u_τ)^p + ∫_0^τ (p-1)/p · d⁺_r(u)^p / r^p dr = φ(u) - φ(u_τ)`. -/
theorem deGiorgi_identity {φ : X → EReal} (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {p τs m : ℝ} (hp : 1 < p) (hτs : 0 < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ p τs us) {u : X} (hu : u ∈ dom φ)
    (hJ : ∀ τ ∈ Ioo 0 τs, (resolvent φ p τ u).Nonempty) {τ : ℝ} (hτ : τ ∈ Ioo 0 τs) {uτ : X}
    (huτ : uτ ∈ resolvent φ p τ u) :
    IntegrableOn (deGiorgiIntegrand φ p u) (Ioc 0 τ) ∧
      coeffP p τ * dist u uτ ^ p + ∫ r in (0 : ℝ)..τ, deGiorgiIntegrand φ p u r =
        (φ u).toReal - (φ uτ).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hD : (dom φ).Nonempty := ⟨u, hu⟩
  have hus : ⊥ < moreauYosidaP φ p τs us := lt_of_lt_of_le (EReal.bot_lt_coe m) hm
  set F := fun r => (moreauYosidaP φ p r u).toReal
  set g := deGiorgiIntegrand φ p u
  have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal (mem_dom.1 hu).ne (hnb u)).symm
  have hFτ : F τ = (φ uτ).toReal + coeffP p τ * dist u uτ ^ p := by
    simp only [F]; rw [moreauYosidaP_eq_of_mem_resolvent hnb hD hτ.1 huτ, EReal.toReal_coe]
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 (φ u).toReal) :=
    (EReal.tendsto_toReal (mem_dom.1 hu).ne (hnb u)).comp (tendsto_moreauYosidaP hlsc hp hτs hm u)
  have hFle : ∀ a ∈ Ioo 0 τs, F a ≤ (φ u).toReal := by
    intro a ha
    obtain ⟨v, hv⟩ := hJ a ha
    have h := moreauYosidaP_le φ hp0 a u
    simp only [F]
    rw [moreauYosidaP_eq_of_mem_resolvent hnb hD ha.1 hv] at h ⊢
    rw [hφu, EReal.coe_le_coe_iff] at h
    rwa [EReal.toReal_coe]
  have hg0 : ∀ r, 0 < r → 0 ≤ g r := fun r hr =>
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) hp0.le) (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (dPlus_nonneg _ _ _ _) _)
  -- the integrals over `[a, τ]`
  have hseg : ∀ a, 0 < a → a ≤ τ → IntervalIntegrable g volume a τ ∧
      ∫ r in a..τ, g r = F a - F τ := fun a ha haτ =>
    integral_deGiorgiIntegrand hnb hD hp hus hJ ha haτ hτ.2
  -- integrability on `(0, τ]`
  set a : ℕ → ℝ := fun n => τ / (n + 2)
  have ha0 : ∀ n, 0 < a n := fun n => div_pos hτ.1 (by positivity)
  have haτ : ∀ n, a n ≤ τ := fun n =>
    div_le_self hτ.1.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hat : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hInt : IntegrableOn g (Ioc 0 τ) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := (φ u).toReal - F τ)
      (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le (haτ n)).1
        (hseg _ (ha0 n) (haτ n)).1) hat (Eventually.of_forall fun n => ?_)
    have e : ∫ x in Ioc (a n) τ, ‖g x‖ = ∫ x in Ioc (a n) τ, g x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        Real.norm_of_nonneg (hg0 x ((ha0 n).trans hx.1))
    rw [e, ← intervalIntegral.integral_of_le (haτ n), (hseg _ (ha0 n) (haτ n)).2]
    linarith [hFle (a n) ⟨ha0 n, (haτ n).trans_lt hτ.2⟩]
  refine ⟨hInt, ?_⟩
  -- the limit `a ↓ 0`
  have hIcc : IntegrableOn g (uIcc 0 τ) := by
    rw [uIcc_of_le hτ.1.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hInt
  have hprim : Tendsto (fun x => ∫ t in x..τ, g t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..τ, g t)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left hIcc 0 left_mem_uIcc
    rw [uIcc_of_le hτ.1.le] at hc
    refine hc.tendsto.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT hτ.1]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hlim2 : Tendsto (fun x => ∫ t in x..τ, g t) (𝓝[>] 0) (𝓝 ((φ u).toReal - F τ)) := by
    refine (hFlim.sub_const (F τ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with x hx
    exact ((hseg x hx.1 hx.2.le).2).symm
  have := tendsto_nhds_unique hprim hlim2
  rw [this, hFτ]
  ring

end GradientFlows
