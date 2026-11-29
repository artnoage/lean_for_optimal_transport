module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Metric speed of locally Lipschitz curves

For the regularity clause of Lemma `sub:restrict`, we construct the two-sided metric derivative
and its minimal upper-gradient representative. Only the time parameter needs a countable dense
set. The ambient metric space is arbitrary.

Author: codex
-/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec8

open Filter MeasureTheory Set Topology
open scoped NNReal

variable {X : Type*} [MetricSpace X] {u : ℝ → X}

/-- Lipschitz continuity on each compact interval contained in positive time. -/
def LipschitzOnPositiveIntervals (u : ℝ → X) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)

/-- The forward difference-quotient representative of metric speed, extended by zero to `t ≤ 0`. -/
def metricSpeed (u : ℝ → X) (t : ℝ) : ℝ :=
  if 0 < t then liminf (fun n : ℕ ↦ (n : ℝ) * dist (u (t + 1 / n)) (u t)) atTop else 0

/-- Metric speed is nonnegative at every time, including exceptional points of differentiation. -/
theorem metricSpeed_nonneg (u : ℝ → X) (t : ℝ) : 0 ≤ metricSpeed u t := by
  unfold metricSpeed
  split_ifs with ht
  · rw [liminf_eq]
    by_cases hb : BddAbove {r : ℝ | ∀ᶠ n : ℕ in atTop, r ≤ (n : ℝ) * dist (u (t + 1 / n)) (u t)}
    · exact le_csSup hb (Eventually.of_forall fun n ↦ mul_nonneg n.cast_nonneg dist_nonneg)
    · rw [Real.sSup_of_not_bddAbove hb]
  · rfl

/-- The forward quotients are eventually bounded by the Lipschitz constant at every point
strictly before the right endpoint. -/
theorem eventually_forward_metric_quotient_le {a b t : ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (Icc a b)) (ht : t ∈ Ico a b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * dist (u (t + 1 / n)) (u t) ≤ K := by
  have hstep : Tendsto (fun n : ℕ ↦ t + 1 / (n : ℝ)) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hstep.eventually (gt_mem_nhds ht.2), eventually_gt_atTop (0 : ℕ)] with n hnb hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ (1 : ℝ) / n := by positivity
  have hd := hu.dist_le_mul (t + 1 / n)
    ⟨ht.1.trans (le_add_of_nonneg_right hs), hnb.le⟩ t ⟨ht.1, ht.2.le⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs] at hd
  calc
    (n : ℝ) * dist (u (t + 1 / n)) (u t) ≤ n * ((K : ℝ) * (1 / n)) :=
      mul_le_mul_of_nonneg_left hd hpos.le
    _ = K := by field_simp [hpos.ne']

/-- The representative inherits each local Lipschitz bound even at times where the derivative
may fail to exist. -/
theorem metricSpeed_le_of_lipschitzOnWith {a b t : ℝ} {K : ℝ≥0}
    (hu : LipschitzOnWith K u (Icc a b)) (ht : t ∈ Ico a b) : metricSpeed u t ≤ K := by
  unfold metricSpeed
  split_ifs
  · refine liminf_le_of_frequently_le (eventually_forward_metric_quotient_le hu ht).frequently
      ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * dist (u (t + 1 / n)) (u t)
    exact Eventually.of_forall (fun n ↦ mul_nonneg n.cast_nonneg dist_nonneg)
  · exact K.2

private theorem continuousOn_positive (hlip : LipschitzOnPositiveIntervals u) :
    ContinuousOn u (Ioi 0) := by
  intro t ht
  obtain ⟨K, hK⟩ := hlip (t / 2) (t + 1) (half_pos ht) (by linarith [show 0 < t from ht])
  have hmem : Icc (t / 2) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith [show 0 < t from ht])
    (lt_add_one t)
  exact (hK.continuousOn.continuousAt hmem).continuousWithinAt

/-- The forward representative is Borel measurable, even if the curve is arbitrary at
nonpositive times. -/
theorem metricSpeed_measurable (hlip : LipschitzOnPositiveIntervals u) :
    Measurable (metricSpeed u) := by
  classical
  let Q (n : ℕ) := (Ioi (0 : ℝ)).piecewise
    (fun t ↦ (n : ℝ) * dist (u (t + 1 / n)) (u t)) (fun _ ↦ 0)
  have hc := continuousOn_positive hlip
  have hQ (n : ℕ) : Measurable (Q n) := by
    apply ContinuousOn.measurable_piecewise _ continuous_const.continuousOn measurableSet_Ioi
    apply continuousOn_const.mul
    have hshift : ContinuousOn (fun t : ℝ ↦ u (t + 1 / n)) (Ioi 0) :=
      hc.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht ↦ lt_of_lt_of_le ht (le_add_of_nonneg_right (by positivity)))
    exact fun t ht ↦ Filter.Tendsto.dist (hshift t ht) (hc t ht)
  convert Measurable.liminf hQ using 1
  funext t
  by_cases ht : 0 < t <;> simp [metricSpeed, Q, ht]

private theorem abs_slopes_tendsto {f : ℝ → ℝ} {t z : ℝ} (hf : HasDerivAt f z t) :
    Tendsto (fun h : ℝ ↦ |f (t + h) - f t| / |h|) (𝓝[≠] 0) (𝓝 |z|) := by
  simpa [smul_eq_mul, abs_mul, div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero.abs

private theorem forward_tendsto_of_metric_limit {t z : ℝ}
    (h : Tendsto (fun h : ℝ ↦ dist (u (t + h)) (u t) / |h|) (𝓝[≠] 0) (𝓝 z)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * dist (u (t + 1 / n)) (u t)) atTop (𝓝 z) := by
  have hstep : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simpa using hn
  convert h.comp hstep using 1
  funext n
  simp [mul_comm]

/-- A global Lipschitz curve has an upper gradient which agrees almost everywhere with the
two-sided limit of distance quotients. Rational observation times suffice for every target space. -/
private theorem exists_metric_speed_of_lipschitz {K : ℝ≥0} (hu : LipschitzWith K u) :
    ∃ m : ℝ → ℝ, (∀ a b, IntervalIntegrable m volume a b) ∧
      (∀ a b : ℝ, a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, m r) ∧
      ∀ᵐ t : ℝ, Tendsto (fun h : ℝ ↦ dist (u (t + h)) (u t) / |h|) (𝓝[≠] 0) (𝓝 (m t)) := by
  let f (q : ℚ) (t : ℝ) := dist (u t) (u q)
  have hf (q : ℚ) : LipschitzWith K (f q) := by
    simpa [f, Function.comp_def] using (LipschitzWith.dist_left (u q)).comp hu
  let m (t : ℝ) := ⨆ q : ℚ, |deriv (f q) t|
  have hb (q : ℚ) (t : ℝ) : |deriv (f q) t| ≤ K := by
    simpa [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) (hf q))
  have hsup (q : ℚ) (t : ℝ) : |deriv (f q) t| ≤ m t :=
    le_ciSup ⟨(K : ℝ), forall_mem_range.2 fun i ↦ hb i t⟩ q
  have hnonneg (t : ℝ) : 0 ≤ m t := (abs_nonneg _).trans (hsup 0 t)
  have hmeas : Measurable m := Measurable.iSup (fun q : ℚ ↦ (measurable_deriv (f q)).abs)
  have hi (a b : ℝ) : IntervalIntegrable m volume a b := by
    apply (intervalIntegrable_const (c := (K : ℝ))).mono_fun' hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun t ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnonneg t)] using ciSup_le (fun q ↦ hb q t)
  have hd (a b : ℝ) (hab : a ≤ b) : dist (u a) (u b) ≤ ∫ r in a..b, m r := by
    have hq (q : ℚ) : f q b - f q a ≤ ∫ r in a..b, m r := by
      have hac : AbsolutelyContinuousOnInterval (f q) a b :=
        (hf q).lipschitzOnWith.absolutelyContinuousOnInterval
      rw [← hac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_on hab hac.intervalIntegrable_deriv (hi a b)
        (fun t _ ↦ (le_abs_self _).trans (hsup q t))
    have hevery (s : ℝ) : dist (u b) (u s) - dist (u a) (u s) ≤ ∫ r in a..b, m r := by
      exact Rat.denseRange_cast.induction_on
        (p := fun v : ℝ ↦ dist (u b) (u v) - dist (u a) (u v) ≤ ∫ r in a..b, m r)
        s (isClosed_le ((continuous_const.dist hu.continuous).sub
          (continuous_const.dist hu.continuous)) continuous_const) hq
    simpa [dist_comm (u b) (u a)] using hevery a
  refine ⟨m, hi, hd, ?_⟩
  have hm_loc : LocallyIntegrable m volume := by
    intro t
    refine ⟨Icc (t - 1) (t + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (hi _ _)
  filter_upwards [ae_all_iff.2 (fun q : ℚ ↦ (hf q).ae_differentiableAt_real),
    LocallyIntegrable.ae_hasDerivAt_integral hm_loc] with t hobs hprimitive
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨q, hq⟩ := exists_lt_of_lt_ciSup hz
    have hq_lim := abs_slopes_tendsto (hobs q).hasDerivAt
    filter_upwards [hq_lim.eventually (lt_mem_nhds hq)] with h hh
    exact hh.trans_le (div_le_div_of_nonneg_right (abs_dist_sub_le ..) (abs_nonneg h))
  · intro z hz
    have hlim : Tendsto (fun h : ℝ ↦ |∫ r in t..(t + h), m r| / |h|)
        (𝓝[≠] 0) (𝓝 (m t)) := by
      simpa [abs_of_nonneg (hnonneg t)] using abs_slopes_tendsto (hprimitive t)
    filter_upwards [hlim.eventually (gt_mem_nhds hz)] with h hh
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right _ (abs_nonneg h)) hh
    rcases le_total t (t + h) with hle | hle
    · exact (dist_comm (u t) (u (t + h)) ▸ hd t (t + h) hle).trans (le_abs_self _)
    · rw [intervalIntegral.integral_symm, abs_neg]
      exact (hd (t + h) t hle).trans (le_abs_self _)

/-- Extend one compact restriction by keeping its endpoint values fixed. On the interior,
all sufficiently small two-sided increments of the extension agree with the original curve. -/
private theorem metricSpeed_on_interval {a b : ℝ} (ha : 0 < a) (hab : a < b) {K : ℝ≥0}
    (hK : LipschitzOnWith K u (Icc a b)) :
    ∃ m : ℝ → ℝ, (∀ s t, IntervalIntegrable m volume s t) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, m r) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo a b → m t = metricSpeed u t ∧
        Tendsto (fun h : ℝ ↦ dist (u (t + h)) (u t) / |h|) (𝓝[≠] 0) (𝓝 (metricSpeed u t)) := by
  let v (t : ℝ) := u (projIcc a b hab.le t)
  have hv : LipschitzWith K v := by
    simpa [v, Function.comp_def, Set.domRestrict] using
      hK.to_restrict.comp (LipschitzWith.projIcc hab.le)
  have heq {t : ℝ} (ht : t ∈ Icc a b) : v t = u t := by simp [v, projIcc_of_mem hab.le ht]
  obtain ⟨m, hi, hd, hlim⟩ := exists_metric_speed_of_lipschitz hv
  refine ⟨m, hi, fun s hs t ht hst ↦ by simpa [heq hs, heq ht] using hd s t hst, ?_⟩
  filter_upwards [hlim] with t ht hin
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 (t + 0)))
  have hlimu : Tendsto (fun h : ℝ ↦ dist (u (t + h)) (u t) / |h|) (𝓝[≠] 0) (𝓝 (m t)) := by
    refine ht.congr' ?_
    filter_upwards [hshift (Ioo_mem_nhds hin.1 hin.2)] with h hh
    rw [heq (Ioo_subset_Icc_self hh), heq (Ioo_subset_Icc_self hin)]
  have hm : metricSpeed u t = m t := by
    simpa [metricSpeed, ha.trans hin.1] using (forward_tendsto_of_metric_limit hlimu).liminf_eq
  exact ⟨hm.symm, hm ▸ hlimu⟩

private theorem ae_of_ae_on_positive_intervals {P : ℝ → Prop}
    (hP : ∀ a b : ℝ, 0 < a → a < b → ∀ᵐ t : ℝ, t ∈ Ioo a b → P t) :
    ∀ᵐ t : ℝ, 0 < t → P t := by
  have hq (a b : ℚ) : ∀ᵐ t : ℝ, 0 < (a : ℝ) → t ∈ Ioo (a : ℝ) b → P t := by
    by_cases h : 0 < (a : ℝ) ∧ (a : ℝ) < b
    · exact (hP a b h.1 h.2).mono (fun t ht _ hin ↦ ht hin)
    · exact Eventually.of_forall (fun t ha ht ↦ (h ⟨ha, ht.1.trans ht.2⟩).elim)
  filter_upwards [ae_all_iff.2 (fun a : ℚ ↦ ae_all_iff.2 (hq a))] with t ht hpos
  obtain ⟨a, ha, hat⟩ := exists_rat_btwn hpos
  obtain ⟨b, htb, _⟩ := exists_rat_btwn (lt_add_one t)
  exact ht a b ha ⟨hat, htb⟩

/-- The two-sided metric derivative exists at almost every positive time and equals the
forward representative. -/
theorem ae_tendsto_metricSpeed (hlip : LipschitzOnPositiveIntervals u) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun h : ℝ ↦ dist (u (t + h)) (u t) / |h|)
      (𝓝[≠] 0) (𝓝 (metricSpeed u t)) := by
  apply ae_of_ae_on_positive_intervals
  intro a b ha hab
  obtain ⟨K, hK⟩ := hlip a b ha hab
  obtain ⟨m, _, _, hm⟩ := metricSpeed_on_interval ha hab hK
  exact hm.mono (fun t ht hin ↦ (ht hin).2)

/-- The forward quotients used in the representative converge almost everywhere in positive time. -/
theorem ae_tendsto_forward_metricSpeed (hlip : LipschitzOnPositiveIntervals u) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun n : ℕ ↦ (n : ℝ) * dist (u (t + 1 / n)) (u t))
      atTop (𝓝 (metricSpeed u t)) :=
  (ae_tendsto_metricSpeed hlip).mono (fun _ ht hpos ↦ forward_tendsto_of_metric_limit (ht hpos))

private theorem metricSpeed_integrable_upper (hlip : LipschitzOnPositiveIntervals u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (metricSpeed u) volume a b ∧
      dist (u a) (u b) ≤ ∫ r in a..b, metricSpeed u r := by
  have hext : a / 2 < b + 1 := by linarith
  obtain ⟨K, hK⟩ := hlip (a / 2) (b + 1) (half_pos ha) hext
  obtain ⟨m, hi, hd, hlim⟩ := metricSpeed_on_interval (half_pos ha) hext hK
  have heq : m =ᵐ[volume.restrict (uIoc a b)] metricSpeed u := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [hlim] with t ht hin
    rw [uIoc_of_le hab] at hin
    exact (ht ⟨by linarith [hin.1], by linarith [hin.2]⟩).1
  refine ⟨(hi a b).congr_ae heq, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict heq]
  exact hd a ⟨by linarith, by linarith⟩ b ⟨by linarith, by linarith⟩ hab

/-- The metric speed is integrable on every positive compact interval. -/
theorem metricSpeed_intervalIntegrable (hlip : LipschitzOnPositiveIntervals u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable (metricSpeed u) volume a b :=
  (metricSpeed_integrable_upper hlip ha hab).1

/-- The integral of the metric speed controls the distance between positive-time endpoints. -/
theorem dist_le_integral_metricSpeed (hlip : LipschitzOnPositiveIntervals u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : dist (u a) (u b) ≤ ∫ r in a..b, metricSpeed u r :=
  (metricSpeed_integrable_upper hlip ha hab).2

/-- The metric speed is a.e. minimal among locally integrable controls of all positive-time
endpoint distances. The upper-gradient inequality itself suffices for the sign of a control. -/
theorem ae_metricSpeed_le_of_upperGradient (hlip : LipschitzOnPositiveIntervals u) {m : ℝ → ℝ}
    (hi : ∀ a b : ℝ, 0 < a → a < b → IntervalIntegrable m volume a b)
    (hd : ∀ a b : ℝ, 0 < a → a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, m r) :
    ∀ᵐ t : ℝ, 0 < t → metricSpeed u t ≤ m t := by
  apply ae_of_ae_on_positive_intervals
  intro a b ha hab
  filter_upwards [ae_tendsto_metricSpeed hlip,
    IntervalIntegrable.ae_hasDerivAt_integral (hi a b ha hab)] with t ht hprim hin
  have hpos := ha.trans hin.1
  have hc : t ∈ uIcc a b := by simpa [uIcc_of_le hab.le] using Ioo_subset_Icc_self hin
  have hlim : Tendsto (fun h : ℝ ↦ (∫ r in t..(t + h), m r) / h) (𝓝[>] 0) (𝓝 (m t)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using (hprim hc t hc).tendsto_slope_zero_right
  apply le_of_tendsto_of_tendsto ((ht hpos).mono_left (nhdsGT_le_nhdsNE 0)) hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  rw [abs_of_pos hh', dist_comm]
  exact div_le_div_of_nonneg_right (hd t (t + h) hpos (by linarith)) hh'.le

end EVIPaper.Sec8
