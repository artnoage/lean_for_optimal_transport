module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy

/-!
# Section 2.4: construction of EVI flows

Source: Muratori–Savaré, arXiv:1810.03939v1, Corollary 3.8 (`cor:gf`, "Construction of
`EVI_λ`-gradient flows") and the stability part of Theorem 3.5.  The paper uses it in Step 3
of the proof of Theorem `cp:abstract`.

`X` is a metric space, `φ : X → EReal` with `φ > -∞` (`NeverBot φ`), and solutions are in the
integral form (Sec2 `IsEVISolution`).

* `lowerSemicontinuous_of_isComplete_sublevel`: complete sublevels (and `φ > -∞`) imply
  lower semicontinuity.
* `exists_limit_solution` (**stability**, \cite[Thm. 3.5, "Stability"]{MuS20}): if
  `u_n` are `EVI_λ` solutions starting at `x_n → x`, `φ` is lower semicontinuous and has
  complete sublevels, then `u_n(t)` converges for every `t > 0`, and the limit is an `EVI_λ`
  solution starting at `x`.
* `ms_cor_3_8` (**Corollary 3.8**): if from every point of `D₀` there starts an `EVI_λ`
  solution and `φ` has complete sublevels, there is an `EVI_λ` flow on the closure of the
  set `D` of all points of these solutions.  The hypothesis `D₀ ⊆ closure (dom φ)` of the
  source is not needed (it follows from the existence of the solutions).

## Proof

As in the source: by the contraction estimate the solutions `u_n(t)` form a Cauchy sequence,
uniformly for `t` in bounded sets; by the regularising estimate
`φ(u_n(t)) ≤ φ(w) + e^{-λt} d²(x_n, w) / (2 M_λ(t))` they stay in one sublevel, which is
complete.  The source passes to the limit in the exponential form `(EVI_λ'')`; here the
limit is taken in the integral form `prelim:eq-intEVI`, the form in which solutions are
defined in this development: the distances converge uniformly on `[s,t]`, and the energy
term is handled by Fatou's lemma (`fatou_intervalIntegral`) and lower semicontinuity; the
uniform lower bound for the energies comes from the monotonicity of the energy and lower
semicontinuity at `u(t)`.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- A functional `φ > -∞` with complete sublevels is lower semicontinuous. -/
theorem lowerSemicontinuous_of_isComplete_sublevel (hbot : NeverBot φ)
    (hc : ∀ c : ℝ, IsComplete (sublevel φ c)) : LowerSemicontinuous φ := by
  intro x y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun x' => bot_lt_iff_ne_bot.2 (hbot x')
  | coe c =>
    have hopen : IsOpen (sublevel φ c)ᶜ := (hc c).isClosed.isOpen_compl
    have hx : x ∈ (sublevel φ c)ᶜ := fun h => absurd hy (not_lt.2 h)
    filter_upwards [hopen.mem_nhds hx] with x' hx'
    exact not_le.1 hx'
  | top => exact absurd hy not_top_lt

/-- **Stability of `EVI_λ` solutions** (\cite[Thm. 3.5]{MuS20}, used in the proof of
\cite[Cor. 3.8]{MuS20}).  Let `φ > -∞` be lower semicontinuous with complete sublevels, let
`us n` be `EVI_λ` solutions starting at `xs n`, and let `xs n → x`.  Then there is an `EVI_λ`
solution `u` starting at `x` with `us n t → u t` for every `t > 0`. -/
theorem exists_limit_solution (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c)) {xs : ℕ → X} {x : X}
    (hx : Tendsto xs atTop (𝓝 x)) {us : ℕ → ℝ → X}
    (hus : ∀ n, IsEVISolution φ lam (us n) ∧ StartsAt (us n) (xs n)) :
    ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x ∧
      ∀ t : ℝ, 0 < t → Tendsto (fun n => us n t) atTop (𝓝 (u t)) := by
  have : Nonempty X := ⟨x⟩
  have hsol : ∀ n, IsEVISolution φ lam (us n) := fun n => (hus n).1
  have hst : ∀ n, StartsAt (us n) (xs n) := fun n => (hus n).2
  obtain ⟨w0, hw0⟩ : ∃ w0 : X, w0 ∈ dom φ := ⟨us 0 1, (hsol 0).mem_dom 1 one_pos⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, dist (xs n) w0 ≤ B := by
    have h1 : Tendsto (fun n => dist (xs n) w0) atTop (𝓝 (dist x w0)) :=
      hx.dist tendsto_const_nhds
    obtain ⟨B, hB⟩ := h1.bddAbove_range
    exact ⟨B, fun n => hB (mem_range_self n)⟩
  have hcontr : ∀ n m : ℕ, ∀ t : ℝ, 0 < t →
      dist (us n t) (us m t) ≤ Real.exp (-lam * t) * dist (xs n) (xs m) :=
    fun n m t ht => evi_contraction_of_startsAt (hsol n) (hsol m) (hst n) (hst m) ht
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t =>
      (φ w0).toReal + Real.exp (-lam * t) * B ^ 2 / (2 * expWeight lam t) := ⟨_, rfl⟩
  have hct : ∀ t : ℝ,
      c t = (φ w0).toReal + Real.exp (-lam * t) * B ^ 2 / (2 * expWeight lam t) :=
    fun t => by rw [hc]
  have hlevel : ∀ n : ℕ, ∀ t : ℝ, 0 < t → us n t ∈ sublevel φ (c t) := by
    intro n t ht
    have h1 := (hsol n).energy_le_of_startsAt hbot hlsc (hst n) hw0 ht
    have hM : 0 < 2 * expWeight lam t := by
      have := expWeight_pos lam ht
      linarith
    have h2 : Real.exp (-lam * t) * dist (xs n) w0 ^ 2 / (2 * expWeight lam t)
        ≤ Real.exp (-lam * t) * B ^ 2 / (2 * expWeight lam t) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hB n) 2) (Real.exp_pos _).le)
        hM.le
    show φ (us n t) ≤ ((c t : ℝ) : EReal)
    rw [← coe_toReal_of_mem_dom hbot ((hsol n).mem_dom t ht), EReal.coe_le_coe_iff, hct t]
    linarith
  have hexists : ∀ t : ℝ, 0 < t →
      ∃ v : X, v ∈ sublevel φ (c t) ∧ Tendsto (fun n => us n t) atTop (𝓝 v) := by
    intro t ht
    have hcau : CauchySeq (fun n => us n t) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      have hE : 0 < Real.exp (-lam * t) := Real.exp_pos _
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq (ε / Real.exp (-lam * t))
        (div_pos hε hE)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := hcontr m n t ht
      have h2 := hN m hm n hn
      rw [lt_div_iff₀ hE] at h2
      linarith
    exact cauchySeq_tendsto_of_isComplete (hcomplete (c t)) (fun n => hlevel n t ht) hcau
  choose! u hu using hexists
  have hulev : ∀ t : ℝ, 0 < t → u t ∈ sublevel φ (c t) := fun t ht => (hu t ht).1
  have hulim : ∀ t : ℝ, 0 < t → Tendsto (fun n => us n t) atTop (𝓝 (u t)) :=
    fun t ht => (hu t ht).2
  have hudom : ∀ t : ℝ, 0 < t → u t ∈ dom φ := fun t ht => sublevel_subset_dom φ _ (hulev t ht)
  have hunif : ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      dist (us n t) (u t) ≤ Real.exp (-lam * t) * dist (xs n) x := by
    intro n t ht
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist (hulim t ht))
      (tendsto_const_nhds.mul (tendsto_const_nhds.dist hx)) (fun m => hcontr n m t ht)
  have hexpb : ∀ {t T : ℝ}, 0 < t → t ≤ T → Real.exp (-lam * t) ≤ Real.exp (|lam| * T) := by
    intro t T ht htT
    refine Real.exp_le_exp.2 ?_
    have h1 : -lam * t ≤ |lam| * t := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.le
    have h2 : |lam| * t ≤ |lam| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg _)
    linarith
  have hdx : Tendsto (fun n => dist (xs n) x) atTop (𝓝 0) := by
    have h1 := hx.dist (tendsto_const_nhds (x := x))
    rwa [dist_self] at h1
  -- continuity of the limit
  have hucont : ContinuousOn u (Ioi (0 : ℝ)) := by
    have hloc : TendstoLocallyUniformlyOn us u atTop (Ioi (0 : ℝ)) := by
      refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε t0 ht0 => ?_
      have ht0' : (0 : ℝ) < t0 := ht0
      refine ⟨Ioo 0 (t0 + 1), mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht0' (by linarith)), ?_⟩
      have hC : 0 < Real.exp (|lam| * (t0 + 1)) := Real.exp_pos _
      filter_upwards [hdx.eventually (gt_mem_nhds (div_pos hε hC))] with n hn y hy
      have h1 := hunif n y hy.1
      have h2 := hexpb hy.1 hy.2.le
      rw [lt_div_iff₀ hC] at hn
      rw [dist_comm]
      calc dist (us n y) (u y) ≤ Real.exp (-lam * y) * dist (xs n) x := h1
        _ ≤ Real.exp (|lam| * (t0 + 1)) * dist (xs n) x :=
            mul_le_mul_of_nonneg_right h2 dist_nonneg
        _ < ε := by linarith
    exact hloc.continuousOn
      (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => (hsol n).continuousOn))
  -- the limit starts at `x`
  have hstart : StartsAt u x := by
    show Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 x)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hC : 0 < Real.exp (|lam| * 1) + 1 := by positivity
    obtain ⟨n, hn⟩ := (hdx.eventually (gt_mem_nhds (div_pos (half_pos hε) hC))).exists
    rw [lt_div_iff₀ hC] at hn
    have hstn : Tendsto (us n) (𝓝[>] (0 : ℝ)) (𝓝 (xs n)) := hst n
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (us n t) (xs n) < ε / 2 :=
      Metric.tendsto_nhds.1 hstn (ε / 2) (half_pos hε)
    filter_upwards [h3, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht1 ht2
    have h1 := hunif n t ht2.1
    have h2 := hexpb ht2.1 ht2.2.le
    have h4 : dist (us n t) (u t) ≤ Real.exp (|lam| * 1) * dist (xs n) x :=
      h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
    have h5 : dist (u t) x ≤ dist (u t) (us n t) + dist (us n t) (xs n) + dist (xs n) x :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (u t) (us n t)] at h5
    linarith
  -- an upper bound for the energy of the limit
  have hupper : ∀ s r : ℝ, 0 < s → s ≤ r → u r ∈ sublevel φ (c s) := by
    intro s r hs hsr
    refine (hcomplete (c s)).isClosed.mem_of_tendsto (hulim r (lt_of_lt_of_le hs hsr))
      (Filter.Eventually.of_forall fun n => ?_)
    exact le_trans ((hsol n).energy_antitone' hbot hlsc hs hsr) (hlevel n s hs)
  -- integrability and a lower bound for the energy of the limit
  have hint : ∀ s t : ℝ, 0 < s → s ≤ t →
      IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t ∧
        ∃ m : ℝ, ∀ r ∈ Icc s t, m ≤ (φ (u r)).toReal := by
    intro s t hs hst'
    have hũ : Continuous (fun r : ℝ => u (max r s)) :=
      hucont.comp_continuous (continuous_id.max continuous_const)
        (fun r => lt_of_lt_of_le hs (le_max_right r s))
    have hψ : LowerSemicontinuous (fun r : ℝ => φ (u (max r s))) :=
      fun r y hy => (hũ.tendsto r).eventually (hlsc _ y hy)
    obtain ⟨a, ha, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn (nonempty_Icc.2 hst')
      isCompact_Icc (hψ.lowerSemicontinuousOn _)
    have hmax : ∀ r ∈ Icc s t, max r s = r := fun r hr => max_eq_left hr.1
    have hlow : ∀ r ∈ Icc s t, (φ (u a)).toReal ≤ (φ (u r)).toReal := by
      intro r hr
      have h1 : φ (u (max a s)) ≤ φ (u (max r s)) := isMinOn_iff.1 hmin r hr
      rw [hmax a ha, hmax r hr] at h1
      exact EReal.toReal_le_toReal h1 (hbot _) (ne_of_lt (hudom r (lt_of_lt_of_le hs hr.1)))
    have hup : ∀ r ∈ Icc s t, (φ (u r)).toReal ≤ c s := by
      intro r hr
      have h1 : φ (u r) ≤ ((c s : ℝ) : EReal) := hupper s r hs hr.1
      have h2 := coe_toReal_of_mem_dom hbot (hudom r (lt_of_lt_of_le hs hr.1))
      rw [← h2] at h1
      exact EReal.coe_le_coe_iff.1 h1
    refine ⟨?_, (φ (u a)).toReal, hlow⟩
    have hmeas : Measurable (fun r : ℝ => (φ (u (max r s))).toReal) :=
      hψ.measurable.ereal_toReal
    have hg : IntervalIntegrable (fun r : ℝ => (φ (u (max r s))).toReal) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst']
      have hconst : IntegrableOn (fun _ : ℝ => |(φ (u a)).toReal| + |c s|) (Ioc s t) volume :=
        (continuous_const.integrableOn_Icc (a := s) (b := t)).mono_set Ioc_subset_Icc_self
      refine Integrable.mono' hconst hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr' : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
      rw [hmax r hr', Real.norm_eq_abs, abs_le]
      have h1 := hlow r hr'
      have h2 := hup r hr'
      constructor <;>
        linarith [neg_abs_le (φ (u a)).toReal, le_abs_self (c s), abs_nonneg (c s),
          abs_nonneg (φ (u a)).toReal]
    refine (intervalIntegrable_congr ?_).1 hg
    intro r hr
    rw [uIoc_of_le hst'] at hr
    show (φ (u (max r s))).toReal = (φ (u r)).toReal
    rw [max_eq_left hr.1.le]
  refine ⟨u, ⟨hudom, hucont, fun s t hs hst' => (hint s t hs hst').1, ?_, Subset.rfl⟩,
    hstart, hulim⟩
  -- the integral inequality for the limit
  intro w hw s t hs hst'
  unfold EVIInequality
  have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le hs hr.1
  have hs_t : s ≤ t := hst'.le
  have ht0 : 0 < t := hs.trans hst'
  obtain ⟨hgint, m, hm⟩ := hint s t hs hs_t
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.exp (|lam| * t) := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    exact Real.exp_pos _
  have hη : ∀ n : ℕ, ∀ r ∈ Icc s t, dist (us n r) (u r) ≤ C * dist (xs n) x := by
    intro n r hr
    have hr0 : 0 < r := hsub hr
    rw [hC]
    exact (hunif n r hr0).trans (mul_le_mul_of_nonneg_right (hexpb hr0 hr.2) dist_nonneg)
  have hηlim : Tendsto (fun n => C * dist (xs n) x) atTop (𝓝 0) := by
    have h1 := hdx.const_mul C
    rwa [mul_zero] at h1
  have hevt : ∀ᶠ n in atTop, (φ (u t)).toReal - 1 < (φ (us n t)).toReal := by
    have h1 : (((φ (u t)).toReal - 1 : ℝ) : EReal) < φ (u t) :=
      lt_of_lt_of_eq (EReal.coe_lt_coe_iff.2 (by linarith))
        (coe_toReal_of_mem_dom hbot (hudom t ht0))
    filter_upwards [(hulim t ht0).eventually (hlsc (u t) _ h1)] with n hn
    rw [← coe_toReal_of_mem_dom hbot ((hsol n).mem_dom t ht0)] at hn
    exact EReal.coe_lt_coe_iff.1 hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevt
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = |(φ (u t)).toReal| + 1 + |m| := ⟨_, rfl⟩
  have hdc : ∀ v : ℝ → X, ContinuousOn v (Ioi (0 : ℝ)) →
      ContinuousOn (fun r => dist (v r) w ^ 2) (Icc s t) :=
    fun v hv => (continuousOn_dist (hv.mono hsub) continuousOn_const).pow 2
  have hdi : ∀ v : ℝ → X, ContinuousOn v (Ioi (0 : ℝ)) →
      IntervalIntegrable (fun r => dist (v r) w ^ 2) volume s t := by
    intro v hv
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs_t]
    exact hdc v hv
  obtain ⟨Bw, hBw⟩ : ∃ Bw : ℝ, ∀ r ∈ Icc s t, dist (u r) w ≤ Bw := by
    obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_dist (hucont.mono hsub) (continuousOn_const (c := w)))
    refine ⟨Bw, fun r hr => ?_⟩
    have h1 := hBw r hr
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hIlim : Tendsto (fun n => ∫ r in s..t, dist (us n r) w ^ 2) atTop
      (𝓝 (∫ r in s..t, dist (u r) w ^ 2)) := by
    refine tendsto_intervalIntegral_of_dist_le hs_t
      (δ := fun n => C * dist (xs n) x * (2 * Bw + C * dist (xs n) x))
      (fun n => hdi (us n) (hsol n).continuousOn) (hdi u hucont) ?_ ?_
    · have h1 : Tendsto (fun n => 2 * Bw + C * dist (xs n) x) atTop (𝓝 (2 * Bw + 0)) :=
        tendsto_const_nhds.add hηlim
      have h2 := hηlim.mul h1
      rwa [zero_mul] at h2
    · intro n r hr
      have h1 := hη n r hr
      have h2 : |dist (us n r) w - dist (u r) w| ≤ dist (us n r) (u r) := abs_dist_sub_le _ _ _
      have h3 := hBw r hr
      have hCd : 0 ≤ C * dist (xs n) x := mul_nonneg hC0.le dist_nonneg
      have e : dist (us n r) w ^ 2 - dist (u r) w ^ 2
          = (dist (us n r) w - dist (u r) w) * (dist (us n r) w + dist (u r) w) := by ring
      rw [e, abs_mul]
      have h4 : |dist (us n r) w + dist (u r) w| ≤ 2 * Bw + C * dist (xs n) x := by
        rw [abs_of_nonneg (by positivity)]
        have h5 := (abs_le.1 h2).2
        linarith
      exact mul_le_mul (h2.trans h1) h4 (abs_nonneg _) hCd
  obtain ⟨R, hR⟩ : ∃ R : (ℝ → X) → ℝ, R = fun v =>
      (t - s) * (φ w).toReal - 1 / 2 * dist (v t) w ^ 2 + 1 / 2 * dist (v s) w ^ 2
        - lam / 2 * ∫ r in s..t, dist (v r) w ^ 2 := ⟨_, rfl⟩
  have hRv : ∀ v : ℝ → X, R v = (t - s) * (φ w).toReal - 1 / 2 * dist (v t) w ^ 2
      + 1 / 2 * dist (v s) w ^ 2 - lam / 2 * ∫ r in s..t, dist (v r) w ^ 2 :=
    fun v => by rw [hR]
  have hRlim : Tendsto (fun n => R (us (n + N))) atTop (𝓝 (R u)) := by
    have h0 : Tendsto (fun n => R (us n)) atTop (𝓝 (R u)) := by
      have ht' : Tendsto (fun n => dist (us n t) w ^ 2) atTop (𝓝 (dist (u t) w ^ 2)) :=
        ((hulim t ht0).dist tendsto_const_nhds).pow 2
      have hs' : Tendsto (fun n => dist (us n s) w ^ 2) atTop (𝓝 (dist (u s) w ^ 2)) :=
        ((hulim s hs).dist tendsto_const_nhds).pow 2
      have h1 := ((tendsto_const_nhds (x := (t - s) * (φ w).toReal)).sub
        (ht'.const_mul (1 / 2))).add (hs'.const_mul (1 / 2))
      have h2 := h1.sub (hIlim.const_mul (lam / 2))
      rw [hRv u]
      refine h2.congr fun n => ?_
      rw [hRv (us n)]
    exact h0.comp (tendsto_add_atTop_nat N)
  have hRle : ∀ n : ℕ, ∫ r in s..t, (φ (us n r)).toReal ≤ R (us n) := by
    intro n
    have key := (hsol n).evi w hw s t hs hst'
    unfold EVIInequality at key
    have j : IntervalIntegrable (fun r => lam / 2 * dist (us n r) w ^ 2) volume s t :=
      (hdi (us n) (hsol n).continuousOn).const_mul _
    rw [intervalIntegral.integral_add ((hsol n).intervalIntegrable s t hs hs_t) j,
      intervalIntegral.integral_const_mul] at key
    rw [hRv (us n)]
    linarith
  have hlow : ∀ k : ℕ, ∀ r ∈ Ioc s t, -c₀ ≤ (φ (us (k + N) r)).toReal := by
    intro k r hr
    have h1 := (hsol (k + N)).energy_antitone hbot hlsc (hs.trans hr.1) hr.2
    have h2 := hN (k + N) (Nat.le_add_left N k)
    rw [hc₀]
    linarith [neg_abs_le (φ (u t)).toReal, abs_nonneg m]
  have hglow : ∀ r ∈ Ioc s t, -c₀ ≤ (φ (u r)).toReal := by
    intro r hr
    have h1 := hm r ⟨hr.1.le, hr.2⟩
    rw [hc₀]
    linarith [neg_abs_le m, abs_nonneg (φ (u t)).toReal]
  have hlscF : ∀ r ∈ Ioc s t, ∀ y : ℝ, y < (φ (u r)).toReal →
      ∀ᶠ k in atTop, y < (φ (us (k + N) r)).toReal := by
    intro r hr y hy
    have hr0 : 0 < r := hs.trans hr.1
    have h1 : ((y : ℝ) : EReal) < φ (u r) := by
      rw [← coe_toReal_of_mem_dom hbot (hudom r hr0)]
      exact EReal.coe_lt_coe_iff.2 hy
    have h2 : ∀ᶠ n in atTop, y < (φ (us n r)).toReal := by
      filter_upwards [(hulim r hr0).eventually (hlsc (u r) _ h1)] with n hn
      rw [← coe_toReal_of_mem_dom hbot ((hsol n).mem_dom r hr0)] at hn
      exact EReal.coe_lt_coe_iff.1 hn
    exact (tendsto_add_atTop_nat N).eventually h2
  have key := fatou_intervalIntegral (f := fun n r => (φ (us (n + N) r)).toReal)
    (g := fun r => (φ (u r)).toReal) (c₀ := c₀) hs_t
    (fun n => (hsol (n + N)).intervalIntegrable s t hs hs_t) hgint hlow hglow hlscF hRlim
    (Filter.Eventually.of_forall fun n => hRle (n + N))
  have j : IntervalIntegrable (fun r => lam / 2 * dist (u r) w ^ 2) volume s t :=
    (hdi u hucont).const_mul _
  rw [intervalIntegral.integral_add hgint j, intervalIntegral.integral_const_mul]
  rw [hRv u] at key
  linarith

/-- **\cite[Cor. 3.8]{MuS20}** ("Construction of `EVI_λ`-gradient flows").  Let `φ > -∞` have
complete sublevels, and suppose that from every point of `D₀` there starts an `EVI_λ`
solution.  Then there is an `EVI_λ` flow on the closure of the set of all points of these
solutions. -/
theorem ms_cor_3_8 (hbot : NeverBot φ) {D₀ : Set X}
    (hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c))
    (hsol : ∀ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam
      (closure (D₀ ∪ {y | ∃ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x ∧
        ∃ t : ℝ, 0 < t ∧ y = u t})) S := by
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_of_isComplete_sublevel hbot hcomplete
  obtain ⟨D, hD⟩ : ∃ D : Set X, D = D₀ ∪ {y | ∃ x ∈ D₀, ∃ u : ℝ → X,
      IsEVISolution φ lam u ∧ StartsAt u x ∧ ∃ t : ℝ, 0 < t ∧ y = u t} := ⟨_, rfl⟩
  rw [← hD]
  -- solutions from the points of `D` stay in `D`
  have hsolD : ∀ x ∈ D, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x ∧
      ∀ t : ℝ, 0 < t → u t ∈ D := by
    intro x hx
    rw [hD] at hx
    rcases hx with hx | ⟨x₀, hx₀, u, hu, hst, t₀, ht₀, rfl⟩
    · obtain ⟨u, hu, hst⟩ := hsol x hx
      refine ⟨u, hu, hst, fun t ht => ?_⟩
      rw [hD]
      exact Or.inr ⟨x, hx, u, hu, hst, t, ht, rfl⟩
    · refine ⟨fun t => u (t + t₀), hu.shift ht₀.le, hu.startsAt_shift ht₀, fun t ht => ?_⟩
      rw [hD]
      exact Or.inr ⟨x₀, hx₀, u, hu, hst, t + t₀, by linarith, rfl⟩
  -- solutions from the points of the closure
  have hsolcl : ∀ x ∈ closure D, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x ∧
      ∀ t : ℝ, 0 < t → u t ∈ closure D := by
    intro x hx
    obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
    choose us hus using fun n => hsolD (xs n) (hxs n)
    obtain ⟨u, hu, hst, hconv⟩ := exists_limit_solution hbot hlsc hcomplete hlim
      (us := us) (fun n => ⟨(hus n).1, (hus n).2.1⟩)
    exact ⟨u, hu, hst, fun t ht => mem_closure_of_tendsto (hconv t ht)
      (Filter.Eventually.of_forall fun n => (hus n).2.2 t ht)⟩
  choose! U hU using hsolcl
  have hUsol : ∀ x ∈ closure D, IsEVISolution φ lam (U x) := fun x hx => (hU x hx).1
  have hUst : ∀ x ∈ closure D, StartsAt (U x) x := fun x hx => (hU x hx).2.1
  have hUmem : ∀ x ∈ closure D, ∀ t : ℝ, 0 < t → U x t ∈ closure D := fun x hx => (hU x hx).2.2
  obtain ⟨S, hS⟩ : ∃ S : ℝ → X → X, S = fun t x => if 0 < t then U x t else x := ⟨_, rfl⟩
  have hSpos : ∀ t : ℝ, 0 < t → ∀ x : X, S t x = U x t := by
    intro t ht x
    simp [hS, ht]
  have hSzero : ∀ x : X, S 0 x = x := by
    intro x
    simp [hS]
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    rcases eq_or_lt_of_le ht with h0 | hpos
    · rw [← h0, hSzero]
      exact hx
    · rw [hSpos t hpos]
      exact hUmem x hx t hpos
  · exact fun x _ => hSzero x
  · intro s t hs ht x hx
    rcases eq_or_lt_of_le hs with hs0 | hspos
    · rw [← hs0, zero_add, hSzero]
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · rw [← ht0, add_zero, hSzero]
    rw [hSpos (s + t) (by linarith), hSpos t htpos, hSpos s hspos]
    have hy : U x t ∈ closure D := hUmem x hx t htpos
    exact evi_unique ((hUsol x hx).shift htpos.le) (hUsol (U x t) hy)
      ((hUsol x hx).startsAt_shift htpos) (hUst (U x t) hy) hspos
  · intro t ht
    rcases eq_or_lt_of_le ht with h0 | hpos
    · rw [← h0]
      exact continuousOn_id.congr fun x _ => hSzero x
    · have hlip : LipschitzOnWith ⟨Real.exp (-lam * t), (Real.exp_pos _).le⟩ (S t)
          (closure D) := by
        refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
        rw [hSpos t hpos, hSpos t hpos]
        exact evi_contraction_of_startsAt (hUsol x hx) (hUsol y hy) (hUst x hx) (hUst y hy) hpos
      exact hlip.continuousOn
  · intro x hx
    exact (hUsol x hx).congr fun t ht => hSpos t ht x
  · intro x hx
    have h1 : Tendsto (U x) (𝓝[>] (0 : ℝ)) (𝓝 x) := hUst x hx
    show Tendsto (fun t : ℝ => S t x) (𝓝[>] (0 : ℝ)) (𝓝 x)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hSpos t ht x).symm

end EVIPaper.Sec2
