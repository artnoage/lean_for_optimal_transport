module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Section 2.4, real-variable tools for the theory of EVI solutions

Nothing in this file mentions a metric space.

## Moved here from `EVIPaper/Sec5/Comparison.lean`

The first six statements were proved for Step 1 and 2 of Theorem `cp:abstract`
(`sec-compact.tex`).  They are needed already for the proofs of the results of
Muratori–Savaré quoted in Section 2 (`prelim:EVIprop`, `prelim:MS-convex`), so they live in
the Section 2 layer; `EVIPaper/Sec5/Comparison.lean` re-exports them under their old names.

* `le_add_integral_of_dini`: a continuous function whose lower right Dini derivative is
  bounded by a right-continuous integrable function `h` at **every** point satisfies
  `f t ≤ f a + ∫_a^t h`.
* `gronwall_integral`: if `G` is continuous, `G 0 ≤ 0`, and the Dini derivative of `G` is at
  most `c G + E` with `E ≥ 0` right-continuous and integrable, then
  `G t ≤ e^{ct} ∫_0^t E`.
* `tendsto_intervalIntegral_of_dist_le`: uniform convergence on `[a,b]` implies convergence
  of the integrals.
* `fatou_intervalIntegral`: Fatou's lemma for interval integrals of real functions bounded
  below.

## New

* `integral_shift_sub`: `∫_a^b K(r+h) dr - ∫_a^b K = ∫_b^{b+h} K - ∫_a^{a+h} K`.
* `exists_delta_average`: for `K` continuous on `[a,b]`,
  `|∫_x^{x+h} K - h K(x)| ≤ ε h` uniformly in `x`, for small `h`.
* `antitoneOn_of_average_le`: a continuous `m` with
  `∫_x^{x+k} m ≤ k m(x) + ε k²` for small `k`, uniformly in `x` and for every `ε > 0`, is
  non-increasing.
* `le_exp_mul_of_integral_le`: Gronwall's inequality in integral form:
  `G b - G a + c ∫_a^b G ≤ 0` on all subintervals implies `G t ≤ e^{-c(t-s)} G s`.
* `exp_mul_sub_le_integral`: variation of constants for an integral inequality with a
  right-continuous forcing term.
* `integral_affine`, `exp_le_one_add_half`, `exp_neg_two_mul_le`: elementary.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

/-- The primitive of a function that is integrable on `[a,b]` and right-continuous at
`x ∈ [a,b)` has right derivative `h x` at `x`. -/
theorem hasDerivWithinAt_primitive_right {h : ℝ → ℝ} {a b x : ℝ}
    (hint : IntegrableOn h (Icc a b)) (hx : x ∈ Ico a b)
    (hc : ContinuousWithinAt h (Ioi x) x) :
    HasDerivWithinAt (fun t => ∫ r in a..t, h r) (h x) (Ici x) x := by
  have hi : IntervalIntegrable h volume a x :=
    (hint.mono_set (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
  have hsub : Ioo x b ⊆ Icc a b := fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩
  have hmeas : StronglyMeasurableAtFilter h (𝓝[>] x) volume :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hint.mono_set hsub).aestronglyMeasurable (Ioo_mem_nhdsGT hx.2)
  exact intervalIntegral.integral_hasDerivWithinAt_right hi hmeas hc

/-- **Integration of a one-sided differential inequality.**  If `f` is continuous on `[a,b]`,
`h` is integrable on `[a,b]` and right-continuous on `[a,b)`, and at every `x ∈ [a,b)` the
lower right Dini derivative of `f` is at most `h x`, then `f t ≤ f a + ∫_a^t h` on `[a,b]`. -/
theorem le_add_integral_of_dini {f h : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hint : IntegrableOn h (Icc a b)) (hrc : ∀ x ∈ Ico a b, ContinuousWithinAt h (Ioi x) x)
    (hdini : ∀ x ∈ Ico a b, ∀ r, h x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) :
    ∀ t ∈ Icc a b, f t ≤ f a + ∫ r in a..t, h r := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η * (1 + (b - a)) = ε := by
    have hpos : 0 < 1 + (b - a) := by linarith
    exact ⟨ε / (1 + (b - a)), div_pos hε hpos, div_mul_cancel₀ ε hpos.ne'⟩
  have hprim : ContinuousOn (fun x => ∫ r in a..x, h r) (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := h) (a := a)
      (b := b) (by rw [uIcc_of_le hab]; exact hint)
    rwa [uIcc_of_le hab] at this
  have hB : ContinuousOn (fun x => (f a + η * (1 + (x - a))) + ∫ r in a..x, h r) (Icc a b) :=
    (Continuous.continuousOn (by fun_prop)).add hprim
  have hB' : ∀ x ∈ Ico a b, HasDerivWithinAt
      (fun x => (f a + η * (1 + (x - a))) + ∫ r in a..x, h r) (η * 1 + h x) (Ici x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => f a + η * (1 + (y - a))) (η * 1) x :=
      ((((hasDerivAt_id' x).sub_const a).const_add 1).const_mul η).const_add (f a)
    exact h1.hasDerivWithinAt.add (hasDerivWithinAt_primitive_right hint hx (hrc x hx))
  have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := f) (f' := h) hf hdini
    (B := fun x => (f a + η * (1 + (x - a))) + ∫ r in a..x, h r)
    (B' := fun x => η * 1 + h x)
    (by simp only [sub_self, add_zero, mul_one, intervalIntegral.integral_same]; linarith)
    hB hB' (fun x _ _ => by linarith) ht
  have hle : η * (1 + (t - a)) ≤ ε := by
    rw [← hηε]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hη.le
  linarith

/-- **A Gronwall inequality with integrable forcing.**  Let `G` be continuous on `[0,T]`
with `G 0 ≤ 0`, let `c ≥ 0`, and let `E ≥ 0` be integrable on `[0,T]` and right-continuous on
`[0,T)`.  If at every `x ∈ [0,T)` the lower right Dini derivative of `G` is at most
`c G(x) + E(x)`, then `G(t) ≤ e^{ct} ∫_0^t E` on `[0,T]`. -/
theorem gronwall_integral {G E : ℝ → ℝ} {c T : ℝ} (hc : 0 ≤ c)
    (hG : ContinuousOn G (Icc 0 T)) (hG0 : G 0 ≤ 0) (hE0 : ∀ x, 0 ≤ E x)
    (hint : IntegrableOn E (Icc 0 T)) (hrc : ∀ x ∈ Ico 0 T, ContinuousWithinAt E (Ioi x) x)
    (hdini : ∀ x ∈ Ico 0 T, ∀ r, c * G x + E x < r → ∃ᶠ z in 𝓝[>] x, slope G x z < r) :
    ∀ t ∈ Icc 0 T, G t ≤ Real.exp (c * t) * ∫ r in (0 : ℝ)..t, E r := by
  intro t ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ Real.exp (c * t) * (η * (1 + t)) = ε := by
    have hpos : 0 < Real.exp (c * t) * (1 + t) := mul_pos (Real.exp_pos _) (by linarith [ht.1])
    refine ⟨ε / (Real.exp (c * t) * (1 + t)), div_pos hε hpos, ?_⟩
    calc Real.exp (c * t) * (ε / (Real.exp (c * t) * (1 + t)) * (1 + t))
        = ε * (Real.exp (c * t) * (1 + t)) / (Real.exp (c * t) * (1 + t)) := by ring
      _ = ε := mul_div_cancel_right₀ ε hpos.ne'
  have hprim : ContinuousOn (fun x => ∫ r in (0 : ℝ)..x, E r) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := E) (a := 0)
      (b := T) (by rw [uIcc_of_le hT]; exact hint)
    rwa [uIcc_of_le hT] at this
  have hB : ContinuousOn
      (fun x => Real.exp (c * x) * (η * (1 + x) + ∫ r in (0 : ℝ)..x, E r)) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((Continuous.continuousOn (by fun_prop)).add hprim)
  have hB' : ∀ x ∈ Ico 0 T, HasDerivWithinAt
      (fun x => Real.exp (c * x) * (η * (1 + x) + ∫ r in (0 : ℝ)..x, E r))
      (Real.exp (c * x) * (c * 1) * (η * (1 + x) + ∫ r in (0 : ℝ)..x, E r)
        + Real.exp (c * x) * (η * 1 + E x)) (Ici x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => Real.exp (c * y)) (Real.exp (c * x) * (c * 1)) x :=
      ((hasDerivAt_id' x).const_mul c).exp
    have h2 : HasDerivAt (fun y : ℝ => η * (1 + y)) (η * 1) x :=
      ((hasDerivAt_id' x).const_add 1).const_mul η
    exact h1.hasDerivWithinAt.mul
      (h2.hasDerivWithinAt.add (hasDerivWithinAt_primitive_right hint hx (hrc x hx)))
  have key := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := G)
    (f' := fun x => c * G x + E x) hG hdini
    (B := fun x => Real.exp (c * x) * (η * (1 + x) + ∫ r in (0 : ℝ)..x, E r))
    (B' := fun x => Real.exp (c * x) * (c * 1) * (η * (1 + x) + ∫ r in (0 : ℝ)..x, E r)
        + Real.exp (c * x) * (η * 1 + E x))
    (by
      simp only [mul_zero, Real.exp_zero, add_zero, mul_one, one_mul,
        intervalIntegral.integral_same]
      linarith)
    hB hB' (fun x hx hGB => by
      have he : 1 ≤ Real.exp (c * x) := Real.one_le_exp (mul_nonneg hc hx.1)
      have hE := hE0 x
      rw [hGB]
      nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ η * 1 + E x)]) ht
  have e : Real.exp (c * t) * (η * (1 + t) + ∫ r in (0 : ℝ)..t, E r)
      = Real.exp (c * t) * (∫ r in (0 : ℝ)..t, E r) + Real.exp (c * t) * (η * (1 + t)) := by ring
  linarith

/-- Uniform convergence on `[a,b]` implies convergence of the interval integrals. -/
theorem tendsto_intervalIntegral_of_dist_le {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {δ : ℕ → ℝ} (hf : ∀ k, IntervalIntegrable (f k) volume a b)
    (hg : IntervalIntegrable g volume a b) (hδ : Tendsto δ atTop (𝓝 0))
    (hbound : ∀ k, ∀ r ∈ Icc a b, |f k r - g r| ≤ δ k) :
    Tendsto (fun k => ∫ r in a..b, f k r) atTop (𝓝 (∫ r in a..b, g r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k => δ k * |b - a|) atTop (𝓝 0) := by
    simpa using hδ.mul_const |b - a|
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim
  rw [← intervalIntegral.integral_sub (hf k) hg]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [uIoc_of_le hab] at hr
  rw [Real.norm_eq_abs]
  exact hbound k r ⟨hr.1.le, hr.2⟩

/-- **Fatou's lemma for interval integrals.**  Let `f k`, `g` be integrable on `[a,b]` and
bounded below by `-c₀` there, and suppose `g r ≤ liminf_k f k r` on `(a,b]` in the form:
for every `y < g r`, eventually `y < f k r`.  If `∫_a^b f k ≤ R k` eventually and `R k → R₀`,
then `∫_a^b g ≤ R₀`. -/
theorem fatou_intervalIntegral {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b c₀ : ℝ} (hab : a ≤ b)
    (hf : ∀ k, IntervalIntegrable (f k) volume a b) (hg : IntervalIntegrable g volume a b)
    (hlow : ∀ k, ∀ r ∈ Ioc a b, -c₀ ≤ f k r) (hglow : ∀ r ∈ Ioc a b, -c₀ ≤ g r)
    (hlsc : ∀ r ∈ Ioc a b, ∀ y : ℝ, y < g r → ∀ᶠ k in atTop, y < f k r)
    {R : ℕ → ℝ} {R₀ : ℝ} (hR : Tendsto R atTop (𝓝 R₀))
    (hle : ∀ᶠ k in atTop, ∫ r in a..b, f k r ≤ R k) :
    ∫ r in a..b, g r ≤ R₀ := by
  have hmem : ∀ᵐ r ∂(volume.restrict (Ioc a b)), r ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  have hconst : ∫ _ in Ioc a b, c₀ = c₀ * (b - a) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_comm]
  -- conversion between the Lebesgue and the Bochner integral for functions `≥ -c₀`
  have conv : ∀ F : ℝ → ℝ, IntervalIntegrable F volume a b → (∀ r ∈ Ioc a b, -c₀ ≤ F r) →
      ∫⁻ r in Ioc a b, ENNReal.ofReal (F r + c₀)
        = ENNReal.ofReal ((∫ r in a..b, F r) + c₀ * (b - a)) := by
    intro F hF hFlow
    have hFi : IntegrableOn F (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hF
    have hFc : Integrable (fun r => F r + c₀) (volume.restrict (Ioc a b)) :=
      hFi.add (integrable_const c₀)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun r => F r + c₀ :=
      hmem.mono fun r hr => by
        have := hFlow r hr
        show (0 : ℝ) ≤ F r + c₀
        linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hFc hnn, integral_add hFi (integrable_const c₀),
      hconst, intervalIntegral.integral_of_le hab]
  have nonneg_int : ∀ F : ℝ → ℝ, IntervalIntegrable F volume a b → (∀ r ∈ Ioc a b, -c₀ ≤ F r) →
      0 ≤ (∫ r in a..b, F r) + c₀ * (b - a) := by
    intro F hF hFlow
    have hFi : IntegrableOn F (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hF
    have h1 : 0 ≤ ∫ r in Ioc a b, (F r + c₀) :=
      integral_nonneg_of_ae (hmem.mono fun r hr => by
        have := hFlow r hr
        show (0 : ℝ) ≤ F r + c₀
        linarith)
    rw [integral_add hFi (integrable_const c₀), hconst,
      ← intervalIntegral.integral_of_le hab] at h1
    exact h1
  -- pointwise lower semicontinuity in `ℝ≥0∞`
  have h1 : ∫⁻ r in Ioc a b, ENNReal.ofReal (g r + c₀)
      ≤ ∫⁻ r in Ioc a b, liminf (fun k => ENNReal.ofReal (f k r + c₀)) atTop := by
    refine lintegral_mono_ae (hmem.mono fun r hr => ?_)
    refine le_of_forall_lt_imp_le_of_dense fun z hz => ?_
    have hzt : z ≠ ⊤ := ne_top_of_lt hz
    have hz' : z.toReal < g r + c₀ := (ENNReal.lt_ofReal_iff_toReal_lt hzt).1 hz
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [hlsc r hr (z.toReal - c₀) (by linarith)] with k hk
    calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hzt).symm
      _ ≤ ENNReal.ofReal (f k r + c₀) := ENNReal.ofReal_le_ofReal (by linarith)
  have h2 := lintegral_liminf_le' (μ := volume.restrict (Ioc a b))
    (f := fun k r => ENNReal.ofReal (f k r + c₀)) (u := atTop) (fun k => by
      have hFi : IntegrableOn (f k) (Ioc a b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hf k)
      exact (hFi.aemeasurable.add_const c₀).ennreal_ofReal)
  have h3 : liminf (fun k => ∫⁻ r in Ioc a b, ENNReal.ofReal (f k r + c₀)) atTop
      ≤ ENNReal.ofReal (R₀ + c₀ * (b - a)) := by
    have hfun : (fun k => ∫⁻ r in Ioc a b, ENNReal.ofReal (f k r + c₀))
        = fun k => ENNReal.ofReal ((∫ r in a..b, f k r) + c₀ * (b - a)) :=
      funext fun k => conv (f k) (hf k) (hlow k)
    rw [hfun]
    have ht : Tendsto (fun k => ENNReal.ofReal (R k + c₀ * (b - a))) atTop
        (𝓝 (ENNReal.ofReal (R₀ + c₀ * (b - a)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (hR.add_const _)
    rw [← ht.liminf_eq]
    exact Filter.liminf_le_liminf (hle.mono fun k hk => ENNReal.ofReal_le_ofReal (by linarith))
  have hpos : 0 ≤ R₀ + c₀ * (b - a) :=
    ge_of_tendsto (hR.add_const _) (hle.mono fun k hk => by
      have := nonneg_int (f k) (hf k) (hlow k)
      linarith)
  have hfin := (conv g hg hglow) ▸ (h1.trans (h2.trans h3))
  rw [ENNReal.ofReal_le_ofReal_iff hpos] at hfin
  linarith

/-- For a nonnegative integrable function the integral over a subinterval is at most the
integral over the interval. -/
theorem intervalIntegral_le_of_nonneg {E : ℝ → ℝ} (hE : ∀ x, 0 ≤ E x) (hi : Integrable E)
    {a s t b : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    ∫ r in s..t, E r ≤ ∫ r in a..b, E r := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := a) (b := s)) (hi.intervalIntegrable (a := s) (b := t))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := a) (b := t)) (hi.intervalIntegrable (a := t) (b := b))
  have n1 : 0 ≤ ∫ r in a..s, E r := intervalIntegral.integral_nonneg has fun r _ => hE r
  have n2 : 0 ≤ ∫ r in t..b, E r := intervalIntegral.integral_nonneg htb fun r _ => hE r
  linarith

/-! ### New tools -/

/-- A subinterval of `[a,b]` as an inclusion of unordered intervals. -/
theorem uIcc_subset_uIcc_of_le {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    uIcc c d ⊆ uIcc a b := by
  rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]
  exact Icc_subset_Icc hac hdb

/-- **Shift identity.**
`∫_a^b K(r+h) dr - ∫_a^b K(r) dr = ∫_b^{b+h} K - ∫_a^{a+h} K`. -/
theorem integral_shift_sub {K : ℝ → ℝ} {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    (hK : IntervalIntegrable K volume a (b + h)) :
    (∫ r in a..b, K (r + h)) - ∫ r in a..b, K r
      = (∫ r in b..b + h, K r) - ∫ r in a..a + h, K r := by
  rw [intervalIntegral.integral_comp_add_right]
  have i1 : IntervalIntegrable K volume a (a + h) :=
    hK.mono_set (uIcc_subset_uIcc_of_le le_rfl (by linarith) (by linarith))
  have i2 : IntervalIntegrable K volume (a + h) (b + h) :=
    hK.mono_set (uIcc_subset_uIcc_of_le (by linarith) (by linarith) le_rfl)
  have i3 : IntervalIntegrable K volume a b :=
    hK.mono_set (uIcc_subset_uIcc_of_le le_rfl hab (by linarith))
  have i4 : IntervalIntegrable K volume b (b + h) :=
    hK.mono_set (uIcc_subset_uIcc_of_le hab (by linarith) le_rfl)
  have e1 := intervalIntegral.integral_add_adjacent_intervals i1 i2
  have e2 := intervalIntegral.integral_add_adjacent_intervals i3 i4
  linarith

/-- **Uniform convergence of averages.**  For `K` continuous on `[a,b]` and `ε > 0` there is
`δ > 0` with `|∫_x^{x+h} K - h K(x)| ≤ ε h` for all `x ∈ [a,b]`, `0 < h < δ`, `x + h ≤ b`. -/
theorem exists_delta_average {K : ℝ → ℝ} {a b : ℝ} (hK : ContinuousOn K (Icc a b)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc a b, ∀ h : ℝ, 0 < h → h < δ → x + h ≤ b →
      |(∫ y in x..x + h, K y) - h * K x| ≤ ε * h := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hK
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨δ, hδ, fun x hx h hh hhδ hxb => ?_⟩
  have hxh : x ≤ x + h := by linarith
  have hsub : uIcc x (x + h) ⊆ Icc a b := by
    rw [uIcc_of_le hxh]
    exact Icc_subset_Icc hx.1 hxb
  have hint : IntervalIntegrable K volume x (x + h) := (hK.mono hsub).intervalIntegrable
  have e : (∫ y in x..x + h, K y) - h * K x = ∫ y in x..x + h, (K y - K x) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e]
  have key := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + h) (C := ε)
    (f := fun y => K y - K x) (by
      intro y hy
      rw [uIoc_of_le hxh] at hy
      have hy' : y ∈ Icc a b := hsub (by rw [uIcc_of_le hxh]; exact ⟨hy.1.le, hy.2⟩)
      have h1 := H y hy' x hx (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2])
      rw [Real.dist_eq] at h1
      rw [Real.norm_eq_abs]
      exact h1.le)
  rw [Real.norm_eq_abs] at key
  calc |∫ y in x..x + h, (K y - K x)| ≤ ε * |x + h - x| := key
    _ = ε * h := by rw [add_sub_cancel_left, abs_of_pos hh]

/-- **A continuous function whose forward averages are almost below its values is
non-increasing.**  If `m` is continuous on `[a,b]` and for every `ε > 0` there is `δ > 0` with
`∫_x^{x+k} m ≤ k m(x) + ε k²` for `x ∈ [a,b]`, `0 < k < δ`, `x + k ≤ b`, then `m` is
non-increasing on `[a,b]`. -/
theorem antitoneOn_of_average_le {m : ℝ → ℝ} {a b : ℝ} (hm : ContinuousOn m (Icc a b))
    (H : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc a b, ∀ k : ℝ, 0 < k → k < δ →
      x + k ≤ b → ∫ y in x..x + k, m y ≤ k * m x + ε * k ^ 2) :
    AntitoneOn m (Icc a b) := by
  intro x1 hx1 x2 hx2 h12
  by_contra hcon
  have hcon' : m x1 < m x2 := not_le.1 hcon
  have hlt : x1 < x2 := by
    rcases eq_or_lt_of_le h12 with h | h
    · rw [h] at hcon'
      exact absurd hcon' (lt_irrefl _)
    · exact h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (m x2 - m x1) / (x2 - x1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (by linarith) (by linarith)
  have hcm : c * (x2 - x1) = m x2 - m x1 := by
    rw [hc]
    exact div_mul_cancel₀ _ (by linarith : x2 - x1 ≠ 0)
  have hsub : Icc x1 x2 ⊆ Icc a b := Icc_subset_Icc hx1.1 hx2.2
  have hp : ContinuousOn (fun y : ℝ => m y - c / 2 * (y - x1)) (Icc x1 x2) :=
    (hm.mono hsub).sub (Continuous.continuousOn (by fun_prop))
  obtain ⟨xs, hxs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hlt.le) hp
  have hmin' : ∀ y ∈ Icc x1 x2, m xs - c / 2 * (xs - x1) ≤ m y - c / 2 * (y - x1) :=
    fun y hy => isMinOn_iff.1 hmin y hy
  have hxs2 : xs < x2 := by
    rcases eq_or_lt_of_le hxs.2 with h | h
    · exfalso
      have h1 := hmin' x1 (left_mem_Icc.2 hlt.le)
      rw [h] at h1
      have h2 : 0 < c * (x2 - x1) := mul_pos hcpos (by linarith)
      linarith
    · exact h
  obtain ⟨δ, hδ, Hδ⟩ := H (c / 8) (by positivity)
  obtain ⟨k, hk, hkδ, hkx⟩ : ∃ k : ℝ, 0 < k ∧ k < δ ∧ xs + k ≤ x2 :=
    ⟨min (δ / 2) (x2 - xs), lt_min (by positivity) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith),
      by linarith [min_le_right (δ / 2) (x2 - xs)]⟩
  have hxk : xs ≤ xs + k := by linarith
  have h1 := Hδ xs (hsub hxs) k hk hkδ (by linarith [hx2.2])
  have h2 : ∫ y in xs..xs + k, (m xs + c / 2 * (y - xs)) ≤ ∫ y in xs..xs + k, m y := by
    refine intervalIntegral.integral_mono_on hxk
      (Continuous.intervalIntegrable (by fun_prop) _ _) ((hm.mono ?_).intervalIntegrable) ?_
    · rw [uIcc_of_le hxk]
      exact (Icc_subset_Icc hxs.1 hkx).trans hsub
    · intro y hy
      have h3 := hmin' y ⟨hxs.1.trans hy.1, hy.2.trans hkx⟩
      linarith
  have h3 : ∫ y in xs..xs + k, (m xs + c / 2 * (y - xs)) = k * m xs + c / 4 * k ^ 2 := by
    have hd : ∀ y ∈ uIcc xs (xs + k), HasDerivAt
        (fun y : ℝ => m xs * y + c / 4 * ((y - xs) * (y - xs))) (m xs + c / 2 * (y - xs)) y := by
      intro y _
      have hsub1 : HasDerivAt (fun z : ℝ => z - xs) 1 y := (hasDerivAt_id' y).sub_const xs
      have h4 := ((hasDerivAt_id' y).const_mul (m xs)).add ((hsub1.mul hsub1).const_mul (c / 4))
      convert h4 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have h4 : 0 < c * k ^ 2 := by positivity
  linarith

/-- **Gronwall's inequality in integral form.**  Let `G` be continuous on `[s,t]` and suppose
`G b - G a + c ∫_a^b G ≤ 0` for all `s ≤ a < b ≤ t`.  Then `G t ≤ e^{-c(t-s)} G s`. -/
theorem le_exp_mul_of_integral_le {G : ℝ → ℝ} {c s t : ℝ} (hst : s ≤ t)
    (hG : ContinuousOn G (Icc s t))
    (H : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → G b - G a + c * ∫ r in a..b, G r ≤ 0) :
    G t ≤ Real.exp (-c * (t - s)) * G s := by
  have hg : ContinuousOn (fun r : ℝ => -c * G r) (Icc s t) := continuousOn_const.mul hG
  -- the Dini derivative of `G` is at most `-c G`
  have stepB : ∀ x ∈ Ico s t, ∀ r : ℝ, -c * G x < r → ∃ᶠ z in 𝓝[>] x, slope G x z < r := by
    intro x hx r hr
    refine Filter.Eventually.frequently ?_
    obtain ⟨r', hr1, hr2⟩ := exists_between hr
    have hxmem : x ∈ Icc s t := ⟨hx.1, hx.2.le⟩
    have hev : ∀ᶠ ρ in 𝓝[Icc s t] x, -c * G ρ < r' := (hg x hxmem).eventually (gt_mem_nhds hr1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hmem : Ioo x (min (x + δ) t) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (lt_min (by linarith) hx.2)
    filter_upwards [hmem] with z hz
    have hzx : x < z := hz.1
    have hzδ : z < x + δ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    have hzt : z ≤ t := (lt_of_lt_of_le hz.2 (min_le_right _ _)).le
    have h1 := H x z hx.1 hzx hzt
    have hsub : Icc x z ⊆ Icc s t := Icc_subset_Icc hx.1 hzt
    have hgi : IntervalIntegrable (fun r : ℝ => -c * G r) volume x z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hzx.le]
      exact hg.mono hsub
    have h2 : ∫ ρ in x..z, (-c * G ρ) ≤ ∫ _ρ in x..z, r' := by
      refine intervalIntegral.integral_mono_on hzx.le hgi intervalIntegrable_const ?_
      intro ρ hρ
      have hρmem : ρ ∈ Metric.ball x δ ∩ Icc s t := by
        refine ⟨?_, hsub hρ⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hρ.1, hρ.2]
      exact (hball hρmem).le
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at h2
    rw [slope_def_field]
    have hpos : 0 < z - x := by linarith
    have h3 : (G z - G x) / (z - x) ≤ r' := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith
  -- comparison with `e^{-c(x-s)} G s + η e^{L(x-s)}`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |c| + 1 := ⟨_, rfl⟩
  have hLc : 0 < L + c := by
    rw [hL]
    linarith [neg_abs_le c]
  have main : ∀ η : ℝ, 0 < η →
      G t ≤ Real.exp (-c * (t - s)) * G s + η * Real.exp (L * (t - s)) := by
    intro η hη
    have hB' : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ => Real.exp (-c * (x - s)) * G s + η * Real.exp (L * (x - s)))
        (Real.exp (-c * (x - s)) * (-c * 1) * G s + η * (Real.exp (L * (x - s)) * (L * 1)))
        x := by
      intro x
      have hsub1 : HasDerivAt (fun y : ℝ => y - s) 1 x := (hasDerivAt_id' x).sub_const s
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-c * (y - s)))
          (Real.exp (-c * (x - s)) * (-c * 1)) x := (hsub1.const_mul (-c)).exp
      have h3 : HasDerivAt (fun y : ℝ => Real.exp (L * (y - s)))
          (Real.exp (L * (x - s)) * (L * 1)) x := (hsub1.const_mul L).exp
      exact (h1.mul_const (G s)).add (h3.const_mul η)
    exact image_le_of_liminf_slope_right_lt_deriv_boundary' (f := G)
      (f' := fun x => -c * G x) hG stepB
      (B := fun x : ℝ => Real.exp (-c * (x - s)) * G s + η * Real.exp (L * (x - s)))
      (B' := fun x : ℝ => Real.exp (-c * (x - s)) * (-c * 1) * G s
          + η * (Real.exp (L * (x - s)) * (L * 1)))
      (by
        simp only [sub_self, mul_zero, Real.exp_zero, one_mul, mul_one]
        linarith)
      (fun x _ => (hB' x).continuousAt.continuousWithinAt)
      (fun x _ => (hB' x).hasDerivWithinAt)
      (fun x _ hGB => by
        have hpos : 0 < η * Real.exp (L * (x - s)) * (L + c) :=
          mul_pos (mul_pos hη (Real.exp_pos _)) hLc
        show -c * G x < _
        rw [hGB]
        linarith [hpos])
      (right_mem_Icc.2 hst)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hE : 0 < Real.exp (L * (t - s)) := Real.exp_pos _
  have h1 := main (ε / Real.exp (L * (t - s))) (div_pos hε hE)
  rw [div_mul_cancel₀ ε hE.ne'] at h1
  exact h1

/-- `∫_s^h (C - K r) dr = C (h - s) - K (h² - s²)/2`. -/
theorem integral_affine (C K s h : ℝ) :
    ∫ r in s..h, (C - K * r) = C * (h - s) - K * ((h ^ 2 - s ^ 2) / 2) := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- `e^y ≤ 1 + y/2` for `-1 ≤ y ≤ 0`. -/
theorem exp_le_one_add_half {y : ℝ} (hy1 : -1 ≤ y) (hy0 : y ≤ 0) : Real.exp y ≤ 1 + y / 2 := by
  have h1 : 1 - y ≤ Real.exp (-y) := by
    have := Real.add_one_le_exp (-y)
    linarith
  have hpos : 0 < 1 - y := by linarith
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp y * (1 - y) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
    linarith
  have h4 : (1 : ℝ) ≤ (1 + y / 2) * (1 - y) := by nlinarith
  have h5 : Real.exp y * (1 - y) ≤ (1 + y / 2) * (1 - y) := h3.trans h4
  exact le_of_mul_le_mul_right h5 hpos

/-- `e^{-2x} ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hpos : 0 < 1 + 2 * x := by linarith
  have h2 : Real.exp (-2 * x) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]
    have : -2 * x + 2 * x = 0 := by ring
    rw [this, Real.exp_zero]
  have h3 : Real.exp (-2 * x) * (1 + 2 * x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * x)).le
    linarith
  have h4 : (1 : ℝ) ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  exact le_of_mul_le_mul_right (h3.trans h4) hpos

/-- `1 ≤ ((1 - x) e^{2x})^n` for `0 ≤ x ≤ 1/2`, written as `1 ≤ (1 - x)^n (e^{2x})^n`.  (Used
with `x = -λτ` in `Sec2/MS/Error.lean` and with `x = ℓτ` in `Sec5/Scheme.lean`.) -/
theorem one_le_one_sub_pow_mul_exp_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    1 ≤ (1 - x) ^ n * Real.exp (2 * x) ^ n := by
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hbase : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have h1 := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 1 - x)
    nlinarith [mul_nonneg hx0 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  rw [← mul_pow]
  exact one_le_pow₀ hbase

/-- **Variation of constants for an integral inequality.**  Let `G` be continuous on `[s,t]`,
let `k` be integrable on `[s,t]` and right-continuous on `[s,t)`, and suppose
`G b - G a ≤ ∫_a^b (k - c G)` for all `s ≤ a < b ≤ t`.  Then for every `c'`
`e^{c' t} G t - e^{c' s} G s ≤ ∫_s^t e^{c' r} (k r + (c' - c) G r) dr`. -/
theorem exp_mul_sub_le_integral {G k : ℝ → ℝ} {c c' s t : ℝ} (hst : s ≤ t)
    (hG : ContinuousOn G (Icc s t)) (hk : IntervalIntegrable k volume s t)
    (hkrc : ∀ x ∈ Ico s t, ContinuousWithinAt k (Ioi x) x)
    (H : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t → G b - G a ≤ ∫ r in a..b, (k r - c * G r)) :
    Real.exp (c' * t) * G t - Real.exp (c' * s) * G s
      ≤ ∫ r in s..t, Real.exp (c' * r) * (k r + (c' - c) * G r) := by
  have hF : ContinuousOn (fun x => Real.exp (c' * x) * G x) (Icc s t) :=
    (Continuous.continuousOn (by fun_prop)).mul hG
  have hGi : IntervalIntegrable G volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst]
    exact hG
  have hkG : IntervalIntegrable (fun x => k x + (c' - c) * G x) volume s t :=
    hk.add (hGi.const_mul _)
  have hhi : IntervalIntegrable (fun x => Real.exp (c' * x) * (k x + (c' - c) * G x))
      volume s t :=
    hkG.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hint : IntegrableOn (fun x => Real.exp (c' * x) * (k x + (c' - c) * G x)) (Icc s t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hst).1 hhi
  have hGrc : ∀ x ∈ Ico s t, ContinuousWithinAt G (Ioi x) x := by
    intro x hx
    refine (hG x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Ioc_mem_nhdsGT hx.2) (fun y hy => ⟨hx.1.trans hy.1.le, hy.2⟩)
  have hrc : ∀ x ∈ Ico s t, ContinuousWithinAt
      (fun x => Real.exp (c' * x) * (k x + (c' - c) * G x)) (Ioi x) x := by
    intro x hx
    have h1 : ContinuousWithinAt (fun x : ℝ => Real.exp (c' * x)) (Ioi x) x :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (c' * x)).continuousWithinAt
    exact h1.mul ((hkrc x hx).add (continuousWithinAt_const.mul (hGrc x hx)))
  have hdini : ∀ x ∈ Ico s t, ∀ r₀ : ℝ,
      Real.exp (c' * x) * (k x + (c' - c) * G x) < r₀ →
      ∃ᶠ z in 𝓝[>] x, slope (fun x => Real.exp (c' * x) * G x) x z < r₀ := by
    intro x hx r₀ hr₀
    refine Filter.Eventually.frequently ?_
    have hE : 0 < Real.exp (c' * x) := Real.exp_pos _
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = k x - c * G x := ⟨_, rfl⟩
    obtain ⟨ε, hε, hεeq⟩ : ∃ ε : ℝ, 0 < ε ∧
        Real.exp (c' * x) * ε = (r₀ - Real.exp (c' * x) * (k x + (c' - c) * G x)) / 2 := by
      refine ⟨(r₀ - Real.exp (c' * x) * (k x + (c' - c) * G x)) / 2 / Real.exp (c' * x),
        div_pos (by linarith) hE, ?_⟩
      field_simp
    have hcw : ContinuousWithinAt (fun r => k r - c * G r) (Ioi x) x :=
      (hkrc x hx).sub (continuousWithinAt_const.mul (hGrc x hx))
    have hev1 : ∀ᶠ r in 𝓝[>] x, k r - c * G r < κ + ε :=
      hcw.eventually (gt_mem_nhds (by rw [hκ]; linarith))
    obtain ⟨b, hb, Hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev1
    have hb' : x < b := hb
    have hd : HasDerivAt (fun y : ℝ => Real.exp (c' * y)) (Real.exp (c' * x) * (c' * 1)) x :=
      ((hasDerivAt_id' x).const_mul c').exp
    have hslope : Tendsto (slope (fun y : ℝ => Real.exp (c' * y)) x) (𝓝[>] x)
        (𝓝 (Real.exp (c' * x) * (c' * 1))) :=
      (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
    have hΦ : Tendsto (fun z : ℝ => Real.exp (c' * z) * (κ + ε)
        + G x * slope (fun y : ℝ => Real.exp (c' * y)) x z) (𝓝[>] x)
        (𝓝 (Real.exp (c' * x) * (κ + ε) + G x * (Real.exp (c' * x) * (c' * 1)))) := by
      have h1 : Tendsto (fun z : ℝ => Real.exp (c' * z) * (κ + ε)) (𝓝[>] x)
          (𝓝 (Real.exp (c' * x) * (κ + ε))) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((by fun_prop : Continuous fun z : ℝ => Real.exp (c' * z) * (κ + ε)).tendsto x)
      exact h1.add (hslope.const_mul _)
    have hL : Real.exp (c' * x) * (κ + ε) + G x * (Real.exp (c' * x) * (c' * 1)) < r₀ := by
      have e : Real.exp (c' * x) * (κ + ε) + G x * (Real.exp (c' * x) * (c' * 1))
          = Real.exp (c' * x) * (k x + (c' - c) * G x) + Real.exp (c' * x) * ε := by
        rw [hκ]
        ring
      rw [e, hεeq]
      linarith
    filter_upwards [hΦ.eventually (gt_mem_nhds hL), Ioo_mem_nhdsGT (lt_min hb' hx.2)] with z hz1 hz2
    refine lt_of_le_of_lt ?_ hz1
    have hxz : x < z := hz2.1
    have hzb : z < b := lt_of_lt_of_le hz2.2 (min_le_left _ _)
    have hzt : z ≤ t := (lt_of_lt_of_le hz2.2 (min_le_right _ _)).le
    have hsub : uIcc x z ⊆ uIcc s t := uIcc_subset_uIcc_of_le hx.1 hxz.le hzt
    have hki : IntervalIntegrable (fun r => k r - c * G r) volume x z :=
      (hk.mono_set hsub).sub ((hGi.mono_set hsub).const_mul _)
    have h1 := H x z hx.1 hxz hzt
    have h2 : ∫ r in x..z, (k r - c * G r) ≤ ∫ _r in x..z, (κ + ε) := by
      refine intervalIntegral.integral_mono_on hxz.le hki intervalIntegrable_const (fun r hr => ?_)
      rcases eq_or_lt_of_le hr.1 with h | h
      · rw [← h, ← hκ]
        linarith
      · exact (Hb ⟨h, lt_of_le_of_lt hr.2 hzb⟩).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hpos : 0 < z - x := by linarith
    have hEz : 0 < Real.exp (c' * z) := Real.exp_pos _
    have h3 : Real.exp (c' * z) * (G z - G x) ≤ Real.exp (c' * z) * ((z - x) * (κ + ε)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) hEz.le
    rw [slope_def_field, slope_def_field, div_le_iff₀ hpos]
    have e : (Real.exp (c' * z) * (κ + ε) + G x * ((Real.exp (c' * z) - Real.exp (c' * x)) / (z - x)))
        * (z - x)
        = Real.exp (c' * z) * ((z - x) * (κ + ε)) + G x * (Real.exp (c' * z) - Real.exp (c' * x)) := by
      field_simp
    rw [e]
    linarith
  have key := le_add_integral_of_dini hF hint hrc hdini t (right_mem_Icc.2 hst)
  linarith

end EVIPaper.Sec2
