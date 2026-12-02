module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   The limit of piecewise-constant interpolants of discrete EVIs with vanishing errors satisfies
   the integrated EVI.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import MetricFlows.DiscreteEVI

/-!
# Passing to the limit in the discrete EVI

Let `φ` be lower semicontinuous with a global real lower bound `m ≤ φ`. A family of schemes
`U i` with steps `τ i → 0` satisfies the discrete EVI with errors
(`DiscreteEVI φ ℓ (τ i) (N i) (U i) (e i) (β i)`) up to a horizon `T ≤ N i τ i`, starts at `x₀`,
and its total errors `∑ e i n + β i` tend to `0`. If the piecewise-constant interpolants
`pcInterp (τ i) (U i)` converge uniformly on `[0,T]` to a continuous curve `u`, then
`u t ∈ dom φ` with `φ (u t) ≤ φ x₀` and `r ↦ φ (u r)` is integrable on `[0,T]`, and the
integrated `EVI_{-ℓ}` inequality holds for `0 < s < t ≤ T` (`limit_evi`).

* Step functions of `⌈r/τ⌉₊`: `r ↦ q ⌈r/τ⌉₊` is interval integrable on every interval
  (`intervalIntegrable_ceil_comp`); its integral over `[pτ, kτ]` is `∑_{n=p+1}^{k} τ q n`
  (`integral_ceil_comp`); on `[t, ⌈t/τ⌉₊ τ]` it is constant (`integral_ceil_comp_tail`).
  Hence a sum over the cells between `s` and `t` is the integral over `[s,t]` up to two
  boundary cells (`sum_le_integral_ceil_comp`).
* `DiscreteEVI.integral_le`: the discrete EVI between the times `s < t` in integral form, with
  the boundary cells estimated by `τ`.
* `limit_evi`: the limit. The squared-distance term passes to the limit by dominated
  convergence; the energy term by Fatou's lemma (`fatou_intervalIntegral`), using the lower
  bound `m ≤ φ` and the lower semicontinuity of `φ`. Lower semicontinuity also gives
  `φ (u t) ≤ φ x₀`, and the measurability of `r ↦ φ (u r)`.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology MeasureTheory
open scoped Interval
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [PseudoMetricSpace X]

/-! ### Step functions of `⌈r/τ⌉₊` -/

theorem ceil_div_le_of_le {τ r : ℝ} (hτ : 0 < τ) {N : ℕ} (hr : r ≤ N * τ) : ⌈r / τ⌉₊ ≤ N :=
  Nat.ceil_le.2 ((div_le_iff₀ hτ).2 hr)

theorem le_ceil_div_mul {τ : ℝ} (hτ : 0 < τ) (t : ℝ) : t ≤ ⌈t / τ⌉₊ * τ :=
  (div_le_iff₀ hτ).1 (Nat.le_ceil _)

theorem ceil_div_mul_lt {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) : ⌈t / τ⌉₊ * τ < t + τ := by
  have h := Nat.ceil_lt_add_one (div_nonneg ht hτ.le)
  calc (⌈t / τ⌉₊ : ℝ) * τ < (t / τ + 1) * τ := mul_lt_mul_of_pos_right h hτ
    _ = t + τ := by field_simp

/-- `⌈r/τ⌉₊ = ⌈t/τ⌉₊` on the rest `[t, ⌈t/τ⌉₊ τ]` of the cell of `t`. -/
theorem ceil_div_eq_of_mem {τ t r : ℝ} (hτ : 0 < τ) (htr : t ≤ r) (hr : r ≤ ⌈t / τ⌉₊ * τ) :
    ⌈r / τ⌉₊ = ⌈t / τ⌉₊ :=
  le_antisymm (ceil_div_le_of_le hτ hr) (Nat.ceil_mono (div_le_div_of_nonneg_right htr hτ.le))

theorem measurable_ceil_comp (q : ℕ → ℝ) (τ : ℝ) : Measurable (fun r : ℝ => q ⌈r / τ⌉₊) :=
  measurable_from_nat.comp (measurable_id.div_const τ).nat_ceil

/-- A step function of `⌈r/τ⌉₊` is interval integrable on every interval. -/
theorem intervalIntegrable_ceil_comp (q : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => q ⌈r / τ⌉₊) volume a b := by
  refine IntervalIntegrable.mono_fun'
    (g := fun _ => ∑ n ∈ Finset.range (⌈max a b / τ⌉₊ + 1), |q n|)
    intervalIntegrable_const (measurable_ceil_comp q τ).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
  have hr' : r ≤ max a b := by
    rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hr) with h | h
    · exact le_max_of_le_right h.2
    · exact le_max_of_le_left h.2
  have hn : ⌈r / τ⌉₊ ∈ Finset.range (⌈max a b / τ⌉₊ + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono (div_le_div_of_nonneg_right hr' hτ.le)))
  simp only [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun n => |q n|) (fun n _ => abs_nonneg _) hn

/-- The integral of a step function of `⌈r/τ⌉₊` over `[pτ, kτ]` is the sum over the cells. -/
theorem integral_ceil_comp (q : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) {p k : ℕ} (hpk : p ≤ k) :
    ∫ r in (p : ℝ) * τ..(k : ℝ) * τ, q ⌈r / τ⌉₊ = ∑ n ∈ Finset.Icc (p + 1) k, τ * q n := by
  induction k, hpk using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (k : ℝ) * τ)
      (intervalIntegrable_ceil_comp q hτ _ _) (intervalIntegrable_ceil_comp q hτ _ _), ih,
      Finset.sum_Icc_succ_top (by omega)]
    congr 1
    have hle : (k : ℝ) * τ ≤ ((k + 1 : ℕ) : ℝ) * τ := by push_cast; linarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => q (k + 1))
      (Eventually.of_forall fun r hr => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast
      ring
    · rw [Set.uIoc_of_le hle] at hr
      have hc : ⌈r / τ⌉₊ = k + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]
        constructor
        · rw [Nat.add_sub_cancel, lt_div_iff₀ hτ]
          exact hr.1
        · rw [div_le_iff₀ hτ]
          exact hr.2
      rw [hc]

/-- On the rest `[t, ⌈t/τ⌉₊ τ]` of the cell of `t`, a step function of `⌈r/τ⌉₊` is constant. -/
theorem integral_ceil_comp_tail (q : ℕ → ℝ) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    ∫ r in t..(⌈t / τ⌉₊ : ℝ) * τ, q ⌈r / τ⌉₊ = ((⌈t / τ⌉₊ : ℝ) * τ - t) * q ⌈t / τ⌉₊ := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => q ⌈t / τ⌉₊)
    (Eventually.of_forall fun r hr => ?_), intervalIntegral.integral_const, smul_eq_mul]
  rw [Set.uIoc_of_le (le_ceil_div_mul hτ t)] at hr
  rw [ceil_div_eq_of_mem hτ hr.1.le hr.2]

theorem mul_le_mul_abs_of_le {x τ y : ℝ} (hx : 0 ≤ x) (hxτ : x ≤ τ) :
    x * y ≤ τ * |y| ∧ -(x * y) ≤ τ * |y| := by
  have h : |x * y| ≤ τ * |y| := by
    rw [abs_mul, abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right hxτ (abs_nonneg y)
  exact ⟨(le_abs_self _).trans h, (neg_le_abs _).trans h⟩

/-- The sum over the cells between `s` and `t` is the integral over `[s,t]` up to the two
boundary cells. -/
theorem sum_le_integral_ceil_comp (q : ℕ → ℝ) {τ s t : ℝ} (hτ : 0 < τ) (hs : 0 ≤ s)
    (hst : τ < t - s) :
    ⌈s / τ⌉₊ < ⌈t / τ⌉₊ ∧
    ∑ n ∈ Finset.Icc (⌈s / τ⌉₊ + 1) ⌈t / τ⌉₊, τ * q n
      ≤ (∫ r in s..t, q ⌈r / τ⌉₊) + τ * (|q ⌈t / τ⌉₊| + |q ⌈s / τ⌉₊|) := by
  have h1 := ceil_div_mul_lt hτ hs
  have h2 := le_ceil_div_mul hτ t
  have h3 := le_ceil_div_mul hτ s
  have h4 := ceil_div_mul_lt hτ (t := t) (by linarith)
  have hpk : ⌈s / τ⌉₊ < ⌈t / τ⌉₊ := by
    have : (⌈s / τ⌉₊ : ℝ) * τ < ⌈t / τ⌉₊ * τ := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hτ.le
  refine ⟨hpk, ?_⟩
  have hI := intervalIntegrable_ceil_comp q hτ
  rw [← integral_ceil_comp q hτ hpk.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hI _ s) (hI s _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI s t) (hI t _),
    intervalIntegral.integral_symm s, integral_ceil_comp_tail q hτ s,
    integral_ceil_comp_tail q hτ t]
  have b1 := (mul_le_mul_abs_of_le (x := (⌈s / τ⌉₊ : ℝ) * τ - s) (τ := τ) (y := q ⌈s / τ⌉₊)
    (by linarith) (by linarith)).2
  have b2 := (mul_le_mul_abs_of_le (x := (⌈t / τ⌉₊ : ℝ) * τ - t) (τ := τ) (y := q ⌈t / τ⌉₊)
    (by linarith) (by linarith)).1
  linarith

/-! ### The discrete EVI between two times -/

omit [PseudoMetricSpace X] in
theorem toReal_bounds {φ : X → EReal} {m : ℝ} {x₀ y : X} (hm : ∀ y : X, (m : EReal) ≤ φ y)
    (hx₀ : x₀ ∈ dom φ) (hy : φ y ≤ φ x₀) :
    m ≤ (φ y).toReal ∧ (φ y).toReal ≤ (φ x₀).toReal ∧ |(φ y).toReal| ≤ |m| + |(φ x₀).toReal| := by
  have hyt : φ y ≠ ⊤ := ne_top_of_le_ne_top (ne_of_lt hx₀) hy
  have h1 : m ≤ (φ y).toReal := by
    simpa using EReal.toReal_le_toReal (hm y) (EReal.coe_ne_bot m) hyt
  have h2 : (φ y).toReal ≤ (φ x₀).toReal :=
    EReal.toReal_le_toReal hy (ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm y)) (ne_of_lt hx₀)
  refine ⟨h1, h2, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [neg_abs_le m, abs_nonneg (φ x₀).toReal]
  · linarith [le_abs_self (φ x₀).toReal, abs_nonneg m]

namespace DiscreteEVI

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {e : ℕ → ℝ} {β : ℝ}

theorem energy_le_init (h : DiscreteEVI φ ℓ τ N U e β) {n : ℕ} (hn : n ≤ N) :
    φ (U n) ≤ φ (U 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (h.energy_anti n (by omega)).trans (ih (by omega))

/-- **The discrete EVI between the times `0 < s < t ≤ Nτ`, `t - s > τ`**, in integral form:
the sum over the cells between `s` and `t` is the integral over `[s,t]` of the step functions,
up to two boundary cells, each of which costs at most `τ` times the size of the integrand. -/
theorem integral_le (h : DiscreteEVI φ ℓ τ N U e β) {m : ℝ} {x₀ w : X}
    (hm : ∀ y : X, (m : EReal) ≤ φ y) (hU0 : U 0 = x₀) (hw : w ∈ dom φ) {s t : ℝ} (hs : 0 < s)
    (hst : τ < t - s) (htN : t ≤ N * τ) :
    ∫ r in s..t, (φ (U ⌈r / τ⌉₊)).toReal
      ≤ (t - s) * (φ w).toReal + ℓ / 2 * (∫ r in s..t, dist (U ⌈r / τ⌉₊) w ^ 2)
        + τ * (2 * (|(φ w).toReal| + |m| + |(φ x₀).toReal|)
          + ℓ / 2 * (dist (U ⌈t / τ⌉₊) w ^ 2 + dist (U ⌈s / τ⌉₊) w ^ 2))
        + (∑ n ∈ Finset.Icc 1 N, e n + β) - Fsq w (U ⌈t / τ⌉₊) + Fsq w (U ⌈s / τ⌉₊) := by
  have hτ := h.tau_pos
  have hℓ := h.ell_nonneg
  have hkN : ⌈t / τ⌉₊ ≤ N := ceil_div_le_of_le hτ htN
  have hx₀ : x₀ ∈ dom φ := hU0 ▸ h.mem_dom 0 (Nat.zero_le _)
  obtain ⟨hpk, hsum⟩ := sum_le_integral_ceil_comp
    (fun n => (φ w).toReal - (φ (U n)).toReal + ℓ / 2 * dist (U n) w ^ 2) hτ hs.le hst
  beta_reduce at hsum
  have hineq := h.ineq w hw (⌈s / τ⌉₊ + 1) ⌈t / τ⌉₊ (by omega) (by omega) hkN
  rw [Nat.add_sub_cancel, Finset.sum_add_distrib] at hineq
  have he : ∑ n ∈ Finset.Icc (⌈s / τ⌉₊ + 1) ⌈t / τ⌉₊, e n ≤ ∑ n ∈ Finset.Icc 1 N, e n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) hkN)
      (fun n _ _ => h.e_nonneg n)
  have i1 := intervalIntegrable_ceil_comp (fun n => (φ (U n)).toReal) hτ s t
  have i2 := intervalIntegrable_ceil_comp (fun n => dist (U n) w ^ 2) hτ s t
  have hQ : ∫ r in s..t, ((φ w).toReal - (φ (U ⌈r / τ⌉₊)).toReal
        + ℓ / 2 * dist (U ⌈r / τ⌉₊) w ^ 2)
      = (t - s) * (φ w).toReal - (∫ r in s..t, (φ (U ⌈r / τ⌉₊)).toReal)
        + ℓ / 2 * ∫ r in s..t, dist (U ⌈r / τ⌉₊) w ^ 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub i1) (i2.const_mul _),
      intervalIntegral.integral_sub intervalIntegrable_const i1, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
  have hb : ∀ n ≤ N, |(φ w).toReal - (φ (U n)).toReal + ℓ / 2 * dist (U n) w ^ 2|
      ≤ |(φ w).toReal| + |m| + |(φ x₀).toReal| + ℓ / 2 * dist (U n) w ^ 2 := by
    intro n hn
    have h1 := (toReal_bounds hm hx₀ (hU0 ▸ h.energy_le_init hn)).2.2
    have h2 : 0 ≤ ℓ / 2 * dist (U n) w ^ 2 := by positivity
    calc _ ≤ |(φ w).toReal - (φ (U n)).toReal| + |ℓ / 2 * dist (U n) w ^ 2| := abs_add_le _ _
      _ ≤ |(φ w).toReal| + |(φ (U n)).toReal| + ℓ / 2 * dist (U n) w ^ 2 := by
          rw [abs_of_nonneg h2]
          linarith [abs_sub ((φ w).toReal) ((φ (U n)).toReal)]
      _ ≤ _ := by linarith
  have hbt := mul_le_mul_of_nonneg_left (hb _ hkN) hτ.le
  have hbs := mul_le_mul_of_nonneg_left (hb _ (hpk.le.trans hkN)) hτ.le
  linarith

end DiscreteEVI

/-! ### The limit -/

/-- **The limit of discrete EVIs.** If the interpolants of schemes satisfying the discrete EVI
with errors (total errors tending to `0`, steps tending to `0`, horizon `T ≤ N i τ i`, common
start `x₀`) converge uniformly on `[0,T]` to a continuous curve `u`, then `u` stays in the
sublevel of `x₀`, `t ↦ φ (u t)` is interval integrable, and `u` satisfies the integrated
`EVI_{-ℓ}` for every observer of finite energy and all `0 < s < t ≤ T`. -/
theorem limit_evi {φ : X → EReal} {ℓ T m : ℝ} {x₀ : X}
    (hlsc : LowerSemicontinuous φ) (hm : ∀ y : X, (m : EReal) ≤ φ y)
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) {N : ℕ → ℕ} (hN : ∀ i, T ≤ (N i : ℝ) * τ i)
    {U : ℕ → ℕ → X} {e : ℕ → ℕ → ℝ} {β : ℕ → ℝ}
    (hD : ∀ i, DiscreteEVI φ ℓ (τ i) (N i) (U i) (e i) (β i)) (hU0 : ∀ i, U i 0 = x₀)
    (herr : Tendsto (fun i => ∑ n ∈ Finset.Icc 1 (N i), e i n + β i) atTop (𝓝 0))
    {u : ℝ → X} (hcont : ContinuousOn u (Icc 0 T))
    (hconv : TendstoUniformlyOn (fun i => pcInterp (τ i) (U i)) u atTop (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, u t ∈ dom φ ∧ φ (u t) ≤ φ x₀) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      IntervalIntegrable (fun r => (φ (u r)).toReal) MeasureTheory.volume s t) ∧
    ∀ w ∈ dom φ, ∀ s t, 0 < s → s < t → t ≤ T → EVIInequality φ (-ℓ) u w s t := by
  have hconv' : TendstoUniformlyOn (fun i r => U i ⌈r / τ i⌉₊) u atTop (Icc 0 T) := hconv
  have hlim : ∀ r ∈ Icc 0 T, Tendsto (fun i => U i ⌈r / τ i⌉₊) atTop (𝓝 (u r)) :=
    fun r hr => hconv'.tendsto_at hr
  have hx₀ : x₀ ∈ dom φ := hU0 0 ▸ (hD 0).mem_dom 0 (Nat.zero_le _)
  -- the nodes up to the horizon stay in the sublevel of `x₀`
  have hnode : ∀ i, ∀ r ≤ T, φ (U i ⌈r / τ i⌉₊) ≤ φ x₀ := fun i r hr =>
    hU0 i ▸ (hD i).energy_le_init (ceil_div_le_of_le (hD i).tau_pos (hr.trans (hN i)))
  -- Step 1: the energy along the limit
  have henergy : ∀ r ∈ Icc 0 T, φ (u r) ≤ φ x₀ := by
    intro r hr
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨i, hi⟩ := ((hlim r hr).eventually (hlsc (u r) (φ x₀) hcon)).exists
    exact (not_lt.2 (hnode i r hr.2)) hi
  have hdom : ∀ r ∈ Icc 0 T, u r ∈ dom φ := fun r hr =>
    lt_of_le_of_lt (henergy r hr) hx₀
  -- Step 2: integrability of the energy along the limit
  have hint : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t := by
    intro s t hs hst htT
    have hT : 0 ≤ T := by linarith
    have hvc : Continuous (fun r => u (max 0 (min T r))) :=
      hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun r => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩)
    have hmeas : Measurable (fun r => (φ (u (max 0 (min T r)))).toReal) :=
      (hlsc.comp hvc).measurable.ereal_toReal
    have hsub : ∀ r ∈ Ι s t, r ∈ Icc 0 T := fun r hr => by
      rw [Set.uIoc_of_le hst] at hr
      exact ⟨by linarith [hr.1], hr.2.trans htT⟩
    refine IntervalIntegrable.mono_fun' (g := fun _ => |m| + |(φ x₀).toReal|)
      intervalIntegrable_const (hmeas.aestronglyMeasurable.congr ?_) ?_
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      have h := hsub r hr
      simp only [min_eq_right h.2, max_eq_right h.1]
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      simpa [Real.norm_eq_abs] using (toReal_bounds hm hx₀ (henergy r (hsub r hr))).2.2
  refine ⟨fun t ht => ⟨hdom t ht, henergy t ht⟩, hint, ?_⟩
  -- Step 3: the EVI
  intro w hw s t hs hst htT
  have hsub : uIcc s t ⊆ Icc 0 T := by
    rw [uIcc_of_le hst.le]
    exact Icc_subset_Icc hs.le htT
  have hsI : s ∈ Icc 0 T := ⟨hs.le, hst.le.trans htT⟩
  have htI : t ∈ Icc 0 T := ⟨hs.le.trans hst.le, htT⟩
  have hIoc : ∀ r ∈ Ι s t, r ∈ Icc 0 T := fun r hr =>
    hsub (Set.uIoc_subset_uIcc hr)
  have hdc : ContinuousOn (fun r => dist (u r) w) (Icc 0 T) :=
    continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const)
  have hdu : IntervalIntegrable (fun r => dist (u r) w ^ 2) volume s t :=
    ((hdc.pow 2).mono hsub).intervalIntegrable
  -- the squared-distance term, by dominated convergence
  obtain ⟨D, hDb⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
  have hclose : ∀ᶠ i in atTop, ∀ r ∈ Icc 0 T, dist (u r) (U i ⌈r / τ i⌉₊) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 hconv' 1 one_pos
  have hT1 : Tendsto (fun i => ∫ r in s..t, dist (U i ⌈r / τ i⌉₊) w ^ 2) atTop
      (𝓝 (∫ r in s..t, dist (u r) w ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (D + 1) ^ 2)
      (Eventually.of_forall fun i => (measurable_ceil_comp (fun n => dist (U i n) w ^ 2)
        (τ i)).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · filter_upwards [hclose] with i hi
      refine Eventually.of_forall fun r hr => ?_
      have h1 := hi r (hIoc r hr)
      have h2 := hDb r (hIoc r hr)
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h2
      have h3 := dist_triangle (U i ⌈r / τ i⌉₊) (u r) w
      rw [dist_comm] at h1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
    · exact Eventually.of_forall fun r hr =>
        ((hlim r (hIoc r hr)).dist tendsto_const_nhds).pow 2
  -- the right-hand sides
  have hR : Tendsto (fun i => (t - s) * (φ w).toReal
      + ℓ / 2 * (∫ r in s..t, dist (U i ⌈r / τ i⌉₊) w ^ 2)
      + τ i * (2 * (|(φ w).toReal| + |m| + |(φ x₀).toReal|)
        + ℓ / 2 * (dist (U i ⌈t / τ i⌉₊) w ^ 2 + dist (U i ⌈s / τ i⌉₊) w ^ 2))
      + (∑ n ∈ Finset.Icc 1 (N i), e i n + β i)
      - Fsq w (U i ⌈t / τ i⌉₊) + Fsq w (U i ⌈s / τ i⌉₊)) atTop
      (𝓝 ((t - s) * (φ w).toReal + ℓ / 2 * (∫ r in s..t, dist (u r) w ^ 2)
        + 0 * (2 * (|(φ w).toReal| + |m| + |(φ x₀).toReal|)
          + ℓ / 2 * (dist (u t) w ^ 2 + dist (u s) w ^ 2))
        + 0 - Fsq w (u t) + Fsq w (u s))) := by
    have ht' := ((hlim t htI).dist (tendsto_const_nhds (x := w))).pow 2
    have hs' := ((hlim s hsI).dist (tendsto_const_nhds (x := w))).pow 2
    unfold Fsq
    exact (((((hT1.const_mul (ℓ / 2)).const_add _).add
      (hτ.mul (((ht'.add hs').const_mul (ℓ / 2)).const_add _))).add herr).sub
      (ht'.const_mul (1 / 2))).add (hs'.const_mul (1 / 2))
  have hsmall : ∀ᶠ i in atTop, τ i < t - s := (tendsto_order.1 hτ).2 _ (by linarith)
  -- Fatou's lemma for the energy term
  have hfatou := fatou_intervalIntegral (f := fun i r => (φ (U i ⌈r / τ i⌉₊)).toReal)
    (g := fun r => (φ (u r)).toReal) (c₀ := -m) hst.le
    (fun i => intervalIntegrable_ceil_comp (fun n => (φ (U i n)).toReal) (hD i).tau_pos s t)
    (hint s t hs.le hst.le htT)
    (fun i r hr => by
      rw [neg_neg]
      exact (toReal_bounds hm hx₀ (hnode i r (hr.2.trans htT))).1)
    (fun r hr => by
      rw [neg_neg]
      exact (toReal_bounds hm hx₀ (henergy r ⟨by linarith [hr.1], hr.2.trans htT⟩)).1)
    (fun r hr y hy => by
      have hrI : r ∈ Icc 0 T := ⟨by linarith [hr.1], hr.2.trans htT⟩
      have hy' : (y : EReal) < φ (u r) := by
        rw [← EReal.coe_toReal (ne_of_lt (hdom r hrI))
          (ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm _))]
        exact EReal.coe_lt_coe_iff.2 hy
      filter_upwards [(hlim r hrI).eventually (hlsc (u r) y hy')] with i hi
      have hfin : φ (U i ⌈r / τ i⌉₊) ≠ ⊤ :=
        ne_top_of_le_ne_top (ne_of_lt hx₀) (hnode i r hrI.2)
      rw [← EReal.coe_toReal hfin (ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm _))] at hi
      exact EReal.coe_lt_coe_iff.1 hi)
    hR (hsmall.mono fun i hi => (hD i).integral_le hm (hU0 i) hw hs hi
      ((htT.trans (hN i))))
  -- conclusion
  unfold EVIInequality
  have e1 : ∫ r in s..t, ((φ (u r)).toReal + -ℓ / 2 * dist (u r) w ^ 2)
      = (∫ r in s..t, (φ (u r)).toReal) + -ℓ / 2 * ∫ r in s..t, dist (u r) w ^ 2 := by
    rw [intervalIntegral.integral_add (hint s t hs.le hst.le htT) (hdu.const_mul _),
      intervalIntegral.integral_const_mul]
  rw [e1]
  unfold Fsq at hfatou
  simp only [zero_mul, add_zero] at hfatou
  linarith

end MetricFlows
