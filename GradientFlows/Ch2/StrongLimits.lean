module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by claude (Anthropic) under the direction of Vaios Laschos. Proof of (2.3.7)–(2.3.8)
   by codex (channel, 2026-12-02 09:15). -/

public import GradientFlows.Ch2.GMMLimit

/-!
# AGS (2.3.7)–(2.3.8): strong convergence of slopes and speeds

The proof is codex's scalar argument (channel, 2026-12-02 09:15), which avoids uniform convexity
of `L^p`. The `p`-th powers of the speeds have pointwise `liminf ≥ |u'|^p` a.e. (Lemma 3.1.3 at
the nodes and the definition of `|∂⁻φ|`, with `|u'|^p = |∂⁻φ|(u)^q` a.e.) and `limsup` of
integrals `≤ ∫|u'|^p` (the discrete energy identity, Fatou for `G^p`, and the limit identity).
A Scheffé-type lemma gives `L¹` convergence, and `|a - b|^r ≤ |a^r - b^r|` gives `L^p`.

* `GradientFlows.tendsto_integral_abs_sub_of_min` — Scheffé-type lemma.
* `GradientFlows.abs_sub_rpow_le_abs_rpow_sub` — `|a - b|^r ≤ |a^r - b^r|` for `a, b ≥ 0`,
  `r ≥ 1`.
* `GradientFlows.DiscreteSolutionLimit.tendsto_integral_speed` — (2.3.8) along the sequence of
  Corollary 3.3.4.
* `GradientFlows.DiscreteSolutionLimit.tendsto_integral_slope` — (2.3.7) along that sequence.
* `GradientFlows.tendsto_integral_speed_and_slope_of_seq` — both along every sequence realising
  `u ∈ GMM(Φ; u₀)` with `u(0) = u₀`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal

/-- `|a - b|^r ≤ |a^r - b^r|` for `a, b ≥ 0` and `r ≥ 1`. -/
theorem abs_sub_rpow_le_abs_rpow_sub {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    |a - b| ^ r ≤ |a ^ r - b ^ r| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (a ^ r)]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2
    (Real.rpow_le_rpow hb hab (by linarith)))]
  have := Real.add_rpow_le_rpow_add (sub_nonneg.2 hab) hb hr
  rw [sub_add_cancel] at this
  linarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Scheffé-type lemma**: if `f_n, f ≥ 0` are integrable, `min(f_n, f) → f` a.e. and
`limsup ∫ f_n ≤ ∫ f`, then `∫ |f_n - f| → 0`. -/
theorem tendsto_integral_abs_sub_of_min {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ) (hf0 : ∀ n x, 0 ≤ f n x)
    (hg0 : ∀ x, 0 ≤ g x)
    (hmin : ∀ᵐ x ∂μ, Tendsto (fun n => min (f n x) (g x)) atTop (𝓝 (g x)))
    (hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ ∫ x, g x ∂μ + ε) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hM : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => ((hf n).inf hg).aestronglyMeasurable) hg (fun n => ?_) hmin
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (le_min (hf0 n x) (hg0 x))]; exact min_le_right _ _
  have hid : ∀ n, ∫ x, |f n x - g x| ∂μ =
      ∫ x, f n x ∂μ + ∫ x, g x ∂μ - 2 * ∫ x, min (f n x) (g x) ∂μ := by
    intro n
    have hpt : ∀ x, |f n x - g x| = f n x + g x - 2 * min (f n x) (g x) := fun x => by
      rcases le_total (f n x) (g x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    simp_rw [hpt]
    have h1 : Integrable (fun x => f n x + g x) μ := (hf n).add hg
    have h2 : Integrable (fun x => 2 * min (f n x) (g x)) μ := ((hf n).inf hg).const_mul 2
    rw [integral_sub h1 h2, integral_add (hf n) hg, integral_const_mul]
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (integral_nonneg fun x => abs_nonneg _), fun b hb => ?_⟩
  filter_upwards [hsup (b / 4) (by positivity), hM.eventually (Ioi_mem_nhds
    (show ∫ x, g x ∂μ - b / 4 < ∫ x, g x ∂μ by linarith))] with n h1 h2
  rw [hid n]
  have h2' : ∫ x, g x ∂μ - b / 4 < ∫ x, min (f n x) (g x) ∂μ := h2
  linarith

variable {X : Type*} [MetricSpace X]

/-- **Codex's node inequality, in the limit**: `|∂⁻φ|(u(t))^q ≤ liminf |U_n'|(t)^p` for `t > 0`.
At `t ∈ (t_{N-1}, t_N]`, Lemma 3.1.3 gives `|∂φ|(U_n^N) ≤ |U_n'|(t)^{p-1}`, and
`U_n(t) = U_n^N ⇀ u(t)` along a bounded sequence of bounded energy. -/
theorem DiscreteSolutionLimit.relaxedSlope_rpow_le_liminf_speed {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X}
    {V : ℕ → ℝ → X} {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ}
    (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ) {t : ℝ}
    (ht : 0 < t) :
    (relaxedSlope σ φ (u t)).toENNReal ^ p.conjExponent ≤
      liminf (fun n => ENNReal.ofReal ((P n).speed (U n) t ^ p)) atTop := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  have hq0 : 0 < p.conjExponent := by
    rw [Real.conjExponent]; exact div_pos hp0 (by linarith)
  have hint0 : ∀ n, (P n).interp (U n) 0 = U n 0 := fun n => by
    simp [Partition.interp, (P n).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hmesh.eventually_lt_const h.pos).and
    (((hL.energy_tendsto 0 le_rfl).eventually
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one (e 0))))).mono
        fun n hn => by rwa [hint0] at hn))
  obtain ⟨R, hR⟩ := hL.bounded t ht.le
  set K := max (R + dist u₀ (u t)) (e 0 + 1)
  have hrs : relaxedSlope σ φ (u t) ≤
      liminf (fun n => metricSlope φ ((P (n + N)).interp (U (n + N)) t)) atTop := by
    refine iInf_le_of_le (fun n => (P (n + N)).interp (U (n + N)) t) (iInf_le_of_le
      ((hL.step_tendsto t ht.le).comp (tendsto_add_atTop_nat N)) (iInf_le_of_le
        ⟨K, fun n => ⟨?_, ?_⟩⟩ le_rfl))
    · have := (hR (n + N) t ⟨ht.le, le_rfl⟩).1
      have : R + dist u₀ (u t) ≤ K := le_max_left _ _
      linarith [dist_triangle ((P (n + N)).interp (U (n + N)) t) u₀ (u t)]
    · have h1 := (hU (n + N)).antitone_energy hp0 (Nat.zero_le ((P (n + N)).index t))
      exact h1.trans ((hN (n + N) (by omega)).2.le.trans
        (EReal.coe_le_coe_iff.2 (le_max_right _ _)))
  have hsl : ∀ n, metricSlope φ ((P (n + N)).interp (U (n + N)) t) ≤
      (((P (n + N)).speed (U (n + N)) t ^ (p - 1) : ℝ) : EReal) := by
    intro n
    set Q := P (n + N)
    have hne : Q.index t ≠ 0 := fun h0' => by have := Q.index_eq_zero_iff.1 h0'; linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmem := (Q.index_eq_iff (Nat.succ_pos i)).1 hi
    simp only [Nat.succ_sub_one] at hmem
    rw [Q.speed_of_mem_Ioc (U (n + N)) hmem]
    have := metricSlope_le_of_mem_resolvent h.nb hD hp (Q.step_pos i) (hU (n + N) i)
    simpa [Partition.interp, hi] using this
  have h1 : relaxedSlope σ φ (u t) ≤
      liminf (fun n => (((P n).speed (U n) t ^ (p - 1) : ℝ) : EReal)) atTop := by
    refine hrs.trans ((liminf_le_liminf (Eventually.of_forall hsl)).trans_eq ?_)
    exact liminf_nat_add (fun n => (((P n).speed (U n) t ^ (p - 1) : ℝ) : EReal)) N
  have := rpow_toENNReal_le_liminf hq0 h1
  convert this using 3 with n
  rw [← Real.rpow_mul ((P n).speed_nonneg _ _), Real.conjExponent]
  congr 1
  field_simp [show p - 1 ≠ 0 by linarith]

/-- **AGS (3.2.4) on `(0, T]`, in real numbers**: both `p`-th powers are integrable and
`(1/p) ∫_0^T |U'|^p + ((p-1)/p) ∫_0^T G^p ≤ φ(U^0) - φ(U(T))`. -/
theorem discrete_energy_Ioc_le {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) {P : Partition} (hP : P.mesh < τs) {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) {T : ℝ} :
    IntegrableOn (fun t => P.speed U t ^ p) (Ioc 0 T) ∧
      IntegrableOn (fun t => deGiorgiG φ p P U t ^ p) (Ioc 0 T) ∧
      1 / p * (∫ t in Ioc 0 T, P.speed U t ^ p) +
        (p - 1) / p * (∫ t in Ioc 0 T, deGiorgiG φ p P U t ^ p) ≤
          (φ (U 0)).toReal - (φ (P.interp U T)).toReal := by
  have hp0 := h.p_pos
  have hp1 : 0 ≤ p - 1 := by linarith [h.one_lt]
  set N := P.index T
  obtain ⟨h1, h2, h3⟩ := discrete_energy_identity h hP hU h0 (Nat.zero_le N)
  simp only [Partition.t_zero] at h1 h2 h3
  have hN0 : 0 ≤ P.t N := P.t_nonneg N
  have h1' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).1 h1
  have h2' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hN0).1 h2
  have hsub : Ioc 0 T ⊆ Ioc 0 (P.t N) := Ioc_subset_Ioc_right (P.le_t_index T)
  rw [intervalIntegral.integral_of_le hN0, intervalIntegral.integral_of_le hN0] at h3
  have i1 : ∫ t in Ioc 0 T, P.speed U t ^ p ≤ ∫ t in Ioc 0 (P.t N), P.speed U t ^ p :=
    setIntegral_mono_set h1' (Eventually.of_forall fun t => Real.rpow_nonneg
      (P.speed_nonneg U t) _) hsub.eventuallyLE
  have i2 : ∫ t in Ioc 0 T, deGiorgiG φ p P U t ^ p ≤
      ∫ t in Ioc 0 (P.t N), deGiorgiG φ p P U t ^ p :=
    setIntegral_mono_set h2' (Eventually.of_forall fun t => Real.rpow_nonneg
      (deGiorgiG_nonneg φ p P U t) _) hsub.eventuallyLE
  refine ⟨h1'.mono_set hsub, h2'.mono_set hsub, ?_⟩
  have e1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 1 / p)
  have e2 := mul_le_mul_of_nonneg_left i2 (div_nonneg hp1 hp0.le : (0 : ℝ) ≤ (p - 1) / p)
  have : P.interp U T = U N := rfl
  rw [this]
  linarith

/-- **The `p`-th powers of the speeds converge in `L¹(0, T)`** along the sequence of
Corollary 3.3.4, when `|∂⁻φ|` is a strong upper gradient: `∫_0^T ||U_n'|^p - |u'|^p| → 0`. -/
theorem DiscreteSolutionLimit.tendsto_integral_abs_speed_rpow_sub {σ : TopologicalSpace X}
    {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    (hu₀ : u₀ ∈ dom φ) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |(P n).speed (U n) t ^ p - (metricDeriv u t).toReal ^ p|)
      atTop (𝓝 0) := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  set q := p.conjExponent with hq
  have hq0 : 0 < q := by rw [hq, Real.conjExponent]; exact div_pos hp0 (by linarith)
  have hqinv : (p - 1) / p = 1 / q := by
    rw [hq, Real.conjExponent]; field_simp
  set kp := ENNReal.ofReal p
  set kq := ENNReal.ofReal q
  have kq0 : kq ≠ 0 := by simpa [kq] using hq0
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  set g : X → ℝ≥0∞ := fun x => (relaxedSlope σ φ x).toENNReal
  obtain ⟨hmax, hid⟩ := hL.isCurveOfMaximalSlope h hmesh hU h0 hu₀ hg
  -- the metric derivative
  have hmdLp := (hL.ac T).memLp_metricDeriv ordConnected_Icc hp1
  set F : ℝ → ℝ := fun t => (metricDeriv u t).toReal ^ p with hFdef
  have hFint : IntegrableOn F (Ioc 0 T) := by
    have := hmdLp.integrable_norm_rpow hpne ENNReal.ofReal_ne_top
    rw [hpr] at this
    refine (this.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
      (Eventually.of_forall fun t => ?_)
    simp [F, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hmd_fin : ∀ᵐ t, t ∈ Icc 0 T → metricDeriv u t < ⊤ :=
    ((hL.ac T).ae_tendsto_metricDeriv ordConnected_Icc hp1).mono fun t ht ht' => (ht ht').1
  have hmd_eq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → metricDeriv u t ^ p = g (u t) ^ q := by
    obtain ⟨_, _, _, hae⟩ := hmax.ae_eq isOpen_Ioi ordConnected_Ioi hp
      (hg.isWeakUpperGradient h.nb)
    exact hae.mono fun t ht ht' => (ht ht').1
  -- the speeds
  set f : ℕ → ℝ → ℝ := fun n t => (P n).speed (U n) t ^ p with hfdef
  have hfint : ∀ n, IntegrableOn (f n) (Ioc 0 T) := fun n => by
    have := ((P n).memLp_speed (U n) hp0 T).integrable_norm_rpow hpne ENNReal.ofReal_ne_top
    rw [hpr] at this
    refine (this.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
      (Eventually.of_forall fun t => ?_)
    simp [f, Real.norm_eq_abs, abs_of_nonneg ((P n).speed_nonneg _ _)]
  have hf0 : ∀ n t, 0 ≤ f n t := fun n t => Real.rpow_nonneg ((P n).speed_nonneg _ _) _
  have hF0 : ∀ t, 0 ≤ F t := fun t => Real.rpow_nonneg ENNReal.toReal_nonneg _
  -- pointwise lower bound
  have hmin : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun n => min (f n t) (F t)) atTop (𝓝 (F t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hmd_fin,
      ae_restrict_of_ae hmd_eq] with t ht hfin heq
    have hlow : ENNReal.ofReal (F t) ≤ liminf (fun n => ENNReal.ofReal (f n t)) atTop := by
      have e1 : ENNReal.ofReal (F t) = metricDeriv u t ^ p := by
        rw [hFdef, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
          ENNReal.ofReal_toReal (hfin ⟨ht.1.le, ht.2⟩).ne]
      rw [e1, heq ht.1]
      exact hL.relaxedSlope_rpow_le_liminf_speed h hmesh hU h0 ht.1
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n =>
      lt_of_le_of_lt (min_le_right _ _) hb⟩
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha0 (le_min (hf0 n t) (hF0 t))
    · have hlt : ENNReal.ofReal a < liminf (fun n => ENNReal.ofReal (f n t)) atTop :=
        ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ha0 ha)).2 ha).trans_le hlow
      filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
      exact lt_min (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1 ha
  -- upper bound on the integrals
  have hsup : ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ t in Ioc 0 T, f n t ≤ (∫ t in Ioc 0 T, F t) + ε := by
    have hint0 : ∀ n, (P n).interp (U n) 0 = U n 0 := fun n => by
      simp [Partition.interp, (P n).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
    set B : ℕ → ℝ := fun n => ∫ t in Ioc 0 T, deGiorgiG φ p (P n) (U n) t ^ p
    set R : ℕ → ℝ := fun n => (φ (U n 0)).toReal - (φ ((P n).interp (U n) T)).toReal
    have hmeshev := hmesh.eventually_lt_const h.pos
    -- (E1) the discrete inequality
    have E1 : ∀ᶠ n in atTop, (∫ t in Ioc 0 T, f n t) + (p - 1) * B n ≤ p * R n := by
      filter_upwards [hmeshev] with n hn
      have := (discrete_energy_Ioc_le h hn (hU n) (h0 n) (T := T)).2.2
      have := mul_le_mul_of_nonneg_left this hp0.le
      have e : p * (1 / p * (∫ t in Ioc 0 T, f n t) + (p - 1) / p * B n) =
          (∫ t in Ioc 0 T, f n t) + (p - 1) * B n := by field_simp
      simp only [f, B, R] at this e ⊢
      linarith
    -- (E2) the right side converges
    have E2 : Tendsto R atTop (𝓝 (e 0 - e T)) := by
      have c0 := (EReal.tendsto_toReal (EReal.coe_ne_top (e 0)) (EReal.coe_ne_bot _)).comp
        (hL.energy_tendsto 0 le_rfl)
      have cT := (EReal.tendsto_toReal (EReal.coe_ne_top (e T)) (EReal.coe_ne_bot _)).comp
        (hL.energy_tendsto T hT.le)
      simp only [EReal.toReal_coe, Function.comp_def, hint0] at c0 cT
      exact c0.sub cT
    -- (E3) the limit identity
    set Ig := (∫⁻ r in Ioc 0 T, g (u r) ^ q) with hIg
    have hmdm : AEMeasurable (metricDeriv u) (volume.restrict (Ioc 0 T)) := by
      obtain ⟨_, _, δ, hδm, _, hδae⟩ := ((hL.ac T).one_of_Icc hp1).exists_measurable_ae_eq
        ordConnected_Icc le_rfl
      refine (hδm.aemeasurable.congr ?_).mono_set Ioc_subset_Icc_self
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hδae] with r hr hrI
      exact (hr hrI).1.symm
    have hdiv : ∀ (φ' : ℝ → ℝ≥0∞) (k : ℝ≥0∞), k ≠ 0 →
        ∫⁻ r in Ioc 0 T, φ' r / k = (∫⁻ r in Ioc 0 T, φ' r) / k := fun φ' k hk => by
      simp_rw [div_eq_mul_inv]; exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hk)
    have hFlin : ∫⁻ r in Ioc 0 T, metricDeriv u r ^ p = ENNReal.ofReal (∫ t in Ioc 0 T, F t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hF0)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hmd_fin] with t ht hfin
      rw [hFdef, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal (hfin ⟨ht.1.le, ht.2⟩).ne]
    have E3 : e 0 - e T = 1 / p * (∫ t in Ioc 0 T, F t) + 1 / q * Ig.toReal ∧ Ig ≠ ⊤ := by
      have h3 := (hid T hT).2.1
      rw [(hid T hT).2.2, ← hL.energy_initial] at h3
      set I := ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / kp + g (u r) ^ q / kq) with hIdef
      have hI : I ≠ ⊤ := by
        intro hc; rw [hc] at h3; simp at h3
      rw [← EReal.coe_ennreal_toReal hI, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h3
      have hsplit : I = (∫⁻ r in Ioc 0 T, metricDeriv u r ^ p) / kp + Ig / kq := by
        rw [hIdef, lintegral_add_left' ((hmdm.pow_const p).div_const _), hdiv _ _ hpne,
          hdiv _ _ kq0]
      rw [hsplit, hFlin] at hI h3
      have hIg : Ig / kq ≠ ⊤ := (ENNReal.add_ne_top.1 hI).2
      have hIgt : Ig ≠ ⊤ := by
        intro hc
        apply hIg
        rw [hc]
        exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
      refine ⟨?_, hIgt⟩
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hI).1 hIg, ENNReal.toReal_div,
        ENNReal.toReal_div, ENNReal.toReal_ofReal (integral_nonneg fun t => hF0 t), hpr,
        ENNReal.toReal_ofReal hq0.le] at h3
      rw [one_div_mul_eq_div, one_div_mul_eq_div]
      linarith
    obtain ⟨E3, hIgt⟩ := E3
    -- (E4) Fatou for `G_n^p`
    have E4 : ∀ c < Ig.toReal, ∀ᶠ n in atTop, c < B n := by
      intro c hc
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact Eventually.of_forall fun n => lt_of_lt_of_le hc0
          (setIntegral_nonneg measurableSet_Ioc fun t _ => Real.rpow_nonneg
            (deGiorgiG_nonneg _ _ _ _ _) _)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hmeshev
      have hGm : ∀ n, Measurable fun r =>
          ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p) := fun n =>
        ENNReal.measurable_ofReal.comp ((measurable_deGiorgiG h.nb hD hp h.bot_lt h.nonempty
          (fun k => ((P (n + N)).step_le_mesh k).trans_lt (hN (n + N) (by omega)))
          (U (n + N))).pow_const p)
      have hLshift : ∀ r, limGp φ p P U r =
          liminf (fun n => ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p)) atTop :=
        fun r => (liminf_nat_add (fun n => ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p))
          N).symm
      have hF1 : Ig ≤ liminf (fun n => ∫⁻ r in Ioc 0 T,
          ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) atTop := by
        refine (setLIntegral_mono' measurableSet_Ioc fun r hr =>
          hL.relaxedSlope_rpow_le_limGp hp hr.1).trans ?_
        simp_rw [hLshift]
        refine (lintegral_liminf_le hGm).trans_eq ?_
        exact liminf_nat_add (fun n => ∫⁻ r in Ioc 0 T,
          ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) N
      have hlt : ENNReal.ofReal c < liminf (fun n => ∫⁻ r in Ioc 0 T,
          ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) atTop :=
        ((ENNReal.ofReal_lt_iff_lt_toReal hc0 hIgt).2 hc).trans_le hF1
      filter_upwards [eventually_lt_of_lt_liminf hlt, hmeshev] with n hn hmn
      rw [← ofReal_integral_eq_lintegral_ofReal
        (discrete_energy_Ioc_le h hmn (hU n) (h0 n) (T := T)).2.1
        (Eventually.of_forall fun t => Real.rpow_nonneg (deGiorgiG_nonneg _ _ _ _ _) _)] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1
    -- combine
    intro ε hε
    set δ := ε / (2 * p) with hδ
    have hδ0 : 0 < δ := by positivity
    have hpδ : p * δ = ε / 2 := by rw [hδ]; field_simp
    filter_upwards [E1, E2.eventually (Iio_mem_nhds (show e 0 - e T < e 0 - e T + δ by linarith)),
      E4 (Ig.toReal - δ) (by linarith)] with n h1 h2 h4
    have h2' : R n < e 0 - e T + δ := h2
    have hpR : p * R n ≤ p * (e 0 - e T) + p * δ := by nlinarith
    have hB : (p - 1) * (Ig.toReal - δ) ≤ (p - 1) * B n :=
      mul_le_mul_of_nonneg_left h4.le (by linarith)
    have hE3 : p * (e 0 - e T) = (∫ t in Ioc 0 T, F t) + (p - 1) * Ig.toReal := by
      rw [E3, hq, Real.conjExponent]; field_simp
    have : (p - 1) * (Ig.toReal - δ) = (p - 1) * Ig.toReal - p * δ + δ := by ring
    linarith
  exact tendsto_integral_abs_sub_of_min hfint hFint hf0 hF0 hmin hsup

/-- `|v'|^p` is integrable on `(0, T]` for a curve in `AC^p([0, T])`. -/
theorem IsACp.integrableOn_metricDeriv_rpow {u : ℝ → X} {p T : ℝ} (hp0 : 0 < p)
    (hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p) (hu : IsACp (ENNReal.ofReal p) u (Icc 0 T)) :
    IntegrableOn (fun t => (metricDeriv u t).toReal ^ p) (Ioc 0 T) := by
  have := (hu.memLp_metricDeriv ordConnected_Icc hp1).integrable_norm_rpow (by simpa using hp0)
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at this
  refine (this.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
    (Eventually.of_forall fun t => ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

/-- **AGS (2.3.8) along the sequence of Corollary 3.3.4**: if `|∂⁻φ|` is a strong upper gradient,
the discrete speeds converge strongly in `L^p(0, T)` to the metric derivative of the limit:
`∫_0^T ||U_n'| - |u'||^p → 0`, for every real `p > 1`. Proof by codex (paper, 2026-12-02). -/
theorem DiscreteSolutionLimit.tendsto_integral_speed {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    (hu₀ : u₀ ∈ dom φ) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |(P n).speed (U n) t - (metricDeriv u t).toReal| ^ p)
      atTop (𝓝 0) := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hL1 := hL.tendsto_integral_abs_speed_rpow_sub h hmesh hU h0 hu₀ hg hT
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun t => by positivity)
    ?_ hL1
  filter_upwards [hmesh.eventually_lt_const h.pos] with n hn
  have hfi := (discrete_energy_Ioc_le h hn (hU n) (h0 n) (T := T)).1
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
    (hfi.sub ((hL.ac T).integrableOn_metricDeriv_rpow hp0 hp1)).abs
    (Eventually.of_forall fun t => ?_)
  exact abs_sub_rpow_le_abs_rpow_sub ((P n).speed_nonneg _ _) ENNReal.toReal_nonneg hp.le

/-- If `ofReal b ≤ liminf ofReal (a n)` with `a n, b ≥ 0`, then `min (a n) b → b`. -/
theorem tendsto_min_of_ofReal_le_liminf {a : ℕ → ℝ} {b : ℝ} (ha : ∀ n, 0 ≤ a n) (hb : 0 ≤ b)
    (h : ENNReal.ofReal b ≤ liminf (fun n => ENNReal.ofReal (a n)) atTop) :
    Tendsto (fun n => min (a n) b) atTop (𝓝 b) := by
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun d hd => Eventually.of_forall fun n =>
    lt_of_le_of_lt (min_le_right _ _) hd⟩
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact Eventually.of_forall fun n => lt_of_lt_of_le hc0 (le_min (ha n) hb)
  · have hlt : ENNReal.ofReal c < liminf (fun n => ENNReal.ofReal (a n)) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hc0 hc)).2 hc).trans_le h
    filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
    exact lt_min (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1 hc

/-- `|∂⁻φ| ≥ 0`. -/
theorem relaxedSlope_nonneg (σ : TopologicalSpace X) (φ : X → EReal) (x : X) :
    0 ≤ relaxedSlope σ φ x :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_liminf_of_le (by isBoundedDefault)
    (Eventually.of_forall fun _ => metricSlope_nonneg _ _)

/-- **Lemma 3.1.3 at the nodes**: `|∂φ|(U(t)) ≤ |U'|(t)^{p-1}` for `t > 0`. -/
theorem metricSlope_interp_le_speed {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) (hD : (dom φ).Nonempty) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) {t : ℝ} (ht : 0 < t) :
    metricSlope φ (P.interp U t) ≤ ((P.speed U t ^ (p - 1) : ℝ) : EReal) := by
  have hne : P.index t ≠ 0 := fun h0' => by have := P.index_eq_zero_iff.1 h0'; linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmem := (P.index_eq_iff (Nat.succ_pos i)).1 hi
  simp only [Nat.succ_sub_one] at hmem
  rw [P.speed_of_mem_Ioc U hmem]
  have := metricSlope_le_of_mem_resolvent h.nb hD h.one_lt (P.step_pos i) (hU i)
  simpa [Partition.interp, hi] using this

/-- `(∂φ)(U(t))` in real numbers is at most `|U'|(t)^{p-1}`, for `t > 0`. -/
theorem toReal_metricSlope_interp_le_speed {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) (hD : (dom φ).Nonempty) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) {t : ℝ} (ht : 0 < t) :
    metricSlope φ (P.interp U t) = ((metricSlope φ (P.interp U t)).toReal : EReal) ∧
      (metricSlope φ (P.interp U t)).toReal ≤ P.speed U t ^ (p - 1) := by
  have h1 := metricSlope_interp_le_speed h hD hU ht
  have h0 := metricSlope_nonneg φ (P.interp U t)
  have hne : metricSlope φ (P.interp U t) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  have hnb : metricSlope φ (P.interp U t) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) h0
  refine ⟨(EReal.coe_toReal hne hnb).symm, ?_⟩
  have := EReal.toReal_le_toReal h1 hnb (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at this

/-- **(3.3.11) at the nodes**: `|∂⁻φ|(u(t)) ≤ liminf |∂φ|(U_n(t))` for `t > 0`. -/
theorem DiscreteSolutionLimit.relaxedSlope_le_liminf_metricSlope {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X}
    {V : ℕ → ℝ → X} {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ}
    (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) {t : ℝ} (ht : 0 < t) :
    relaxedSlope σ φ (u t) ≤
      liminf (fun n => metricSlope φ ((P n).interp (U n) t)) atTop := by
  have hp0 := h.p_pos
  have hint0 : ∀ n, (P n).interp (U n) 0 = U n 0 := fun n => by
    simp [Partition.interp, (P n).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((hL.energy_tendsto 0 le_rfl).eventually
      (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one (e 0))))).mono
        fun n hn => by rwa [hint0] at hn)
  obtain ⟨R, hR⟩ := hL.bounded t ht.le
  set K := max (R + dist u₀ (u t)) (e 0 + 1)
  have hrs : relaxedSlope σ φ (u t) ≤
      liminf (fun n => metricSlope φ ((P (n + N)).interp (U (n + N)) t)) atTop := by
    refine iInf_le_of_le (fun n => (P (n + N)).interp (U (n + N)) t) (iInf_le_of_le
      ((hL.step_tendsto t ht.le).comp (tendsto_add_atTop_nat N)) (iInf_le_of_le
        ⟨K, fun n => ⟨?_, ?_⟩⟩ le_rfl))
    · have := (hR (n + N) t ⟨ht.le, le_rfl⟩).1
      have : R + dist u₀ (u t) ≤ K := le_max_left _ _
      linarith [dist_triangle ((P (n + N)).interp (U (n + N)) t) u₀ (u t)]
    · have h1 := (hU (n + N)).antitone_energy hp0 (Nat.zero_le ((P (n + N)).index t))
      exact h1.trans ((hN (n + N) (by omega)).le.trans
        (EReal.coe_le_coe_iff.2 (le_max_right _ _)))
  exact hrs.trans_eq (liminf_nat_add (fun n => metricSlope φ ((P n).interp (U n) t)) N)

/-- **AGS (2.3.7) along the sequence of Corollary 3.3.4**: if `|∂⁻φ|` is a strong upper gradient,
the slopes at the nodes converge strongly in `L^q(0, T)`, `q = p/(p-1)`:
`∫_0^T ||∂φ|(U_n(t)) - |∂⁻φ|(u(t))|^q → 0`, for every real `p > 1`. Proof by codex (paper,
2026-12-02). -/
theorem DiscreteSolutionLimit.tendsto_integral_slope {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    (hu₀ : u₀ ∈ dom φ) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n => ∫ t in Ioc 0 T, |(metricSlope φ ((P n).interp (U n) t)).toReal -
      (relaxedSlope σ φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0) := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  set q := p.conjExponent with hq
  have hq0 : 0 < q := by rw [hq, Real.conjExponent]; exact div_pos hp0 (by linarith)
  have hq1 : 1 ≤ q := by
    rw [hq, Real.conjExponent, le_div_iff₀ (by linarith)]; linarith
  have hpq : (p - 1) * q = p := by rw [hq, Real.conjExponent]; field_simp
  set g : X → ℝ≥0∞ := fun x => (relaxedSlope σ φ x).toENNReal
  obtain ⟨hmax, -⟩ := hL.isCurveOfMaximalSlope h hmesh hU h0 hu₀ hg
  have hmd_fin : ∀ᵐ t, t ∈ Icc 0 T → metricDeriv u t < ⊤ :=
    ((hL.ac T).ae_tendsto_metricDeriv ordConnected_Icc hp1).mono fun t ht ht' => (ht ht').1
  have hmd_eq : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → metricDeriv u t ^ p = g (u t) ^ q := by
    obtain ⟨_, _, _, hae⟩ := hmax.ae_eq isOpen_Ioi ordConnected_Ioi hp
      (hg.isWeakUpperGradient h.nb)
    exact hae.mono fun t ht ht' => (ht ht').1
  -- the limit function `G = |∂⁻φ|(u)^q`, equal a.e. to `|u'|^p`
  set G : ℝ → ℝ := fun t => (relaxedSlope σ φ (u t)).toReal ^ q with hGdef
  set F : ℝ → ℝ := fun t => (metricDeriv u t).toReal ^ p with hFdef
  have hFint := (hL.ac T).integrableOn_metricDeriv_rpow hp0 hp1
  have hGF : G =ᵐ[volume.restrict (Ioc 0 T)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hmd_fin,
      ae_restrict_of_ae hmd_eq] with t ht hfin heq
    have e1 := congrArg ENNReal.toReal (heq ht.1)
    rw [← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at e1
    have e2 : (g (u t)).toReal = (relaxedSlope σ φ (u t)).toReal :=
      EReal.toReal_toENNReal (relaxedSlope_nonneg σ φ (u t))
    rw [e2] at e1
    exact e1.symm
  have hGint : IntegrableOn G (Ioc 0 T) := hFint.congr hGF.symm
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    Real.rpow_nonneg (EReal.toReal_nonneg (relaxedSlope_nonneg σ φ (u t))) _
  have hGF' : ∫ t in Ioc 0 T, G t = ∫ t in Ioc 0 T, F t := integral_congr_ae hGF
  -- pass to a tail where the meshes are small
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually_lt_const h.pos)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  set s : ℕ → ℝ → ℝ := fun n t => (metricSlope φ ((P (n + N)).interp (U (n + N)) t)).toReal
  set f : ℕ → ℝ → ℝ := fun n t => s n t ^ q
  have hs0 : ∀ n t, 0 ≤ s n t := fun n t => EReal.toReal_nonneg (metricSlope_nonneg _ _)
  have hf0 : ∀ n t, 0 ≤ f n t := fun n t => Real.rpow_nonneg (hs0 n t) _
  have hfle : ∀ n, ∀ t, 0 < t → f n t ≤ (P (n + N)).speed (U (n + N)) t ^ p := by
    intro n t ht
    have := (toReal_metricSlope_interp_le_speed h hD (hU (n + N)) ht).2
    calc f n t ≤ ((P (n + N)).speed (U (n + N)) t ^ (p - 1)) ^ q :=
          Real.rpow_le_rpow (hs0 n t) this hq0.le
      _ = _ := by rw [← Real.rpow_mul ((P _).speed_nonneg _ _), hpq]
  have hvint : ∀ n, IntegrableOn (fun t => (P (n + N)).speed (U (n + N)) t ^ p) (Ioc 0 T) :=
    fun n => (discrete_energy_Ioc_le h (hN (n + N) (by omega)) (hU (n + N)) (h0 (n + N))).1
  have hfm : ∀ n, Measurable (f n) := fun n =>
    (measurable_from_nat (f := fun k =>
      (metricSlope φ (U (n + N) k)).toReal ^ q)).comp (P (n + N)).measurable_index
  have hfint : ∀ n, IntegrableOn (f n) (Ioc 0 T) := fun n =>
    (hvint n).mono' (hfm n).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hf0 n t)]; exact hfle n t ht.1)
  -- pointwise lower bound
  have hmin : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
      Tendsto (fun n => min (f n t) (G t)) atTop (𝓝 (G t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hmd_fin,
      ae_restrict_of_ae hmd_eq] with t ht hfin heq
    refine tendsto_min_of_ofReal_le_liminf (hf0 · t) (hG0 t) ?_
    have hrs := hL.relaxedSlope_le_liminf_metricSlope h hU ht.1
    rw [← liminf_nat_add _ N] at hrs
    have hrs' : relaxedSlope σ φ (u t) ≤ liminf (fun n => ((s n t : ℝ) : EReal)) atTop := by
      refine hrs.trans_eq (liminf_congr (Eventually.of_forall fun n => ?_))
      exact (toReal_metricSlope_interp_le_speed h hD (hU (n + N)) ht.1).1
    have := rpow_toENNReal_le_liminf hq0 hrs'
    have hgfin : g (u t) ≠ ⊤ := by
      intro hc
      have : metricDeriv u t ^ p = ⊤ := by rw [heq ht.1, hc, ENNReal.top_rpow_of_pos hq0]
      exact (ENNReal.rpow_eq_top_iff.1 this).elim (fun h' => by linarith [h'.2])
        (fun h' => (hfin ⟨ht.1.le, ht.2⟩).ne h'.1)
    have e : ENNReal.ofReal (G t) = g (u t) ^ q := by
      show ENNReal.ofReal ((relaxedSlope σ φ (u t)).toReal ^ q) = _
      rw [← EReal.toReal_toENNReal (relaxedSlope_nonneg σ φ (u t)),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le, ENNReal.ofReal_toReal hgfin]
    rw [e]
    exact this
  -- upper bound on the integrals
  have hsup : ∀ ε > 0, ∀ᶠ n in atTop,
      ∫ t in Ioc 0 T, f n t ≤ (∫ t in Ioc 0 T, G t) + ε := by
    intro ε hε
    have hL1 := (hL.tendsto_integral_abs_speed_rpow_sub h hmesh hU h0 hu₀ hg hT).comp
      (tendsto_add_atTop_nat N)
    filter_upwards [hL1.eventually (Iio_mem_nhds hε)] with n hn
    have h1 : ∫ t in Ioc 0 T, f n t ≤ ∫ t in Ioc 0 T, (P (n + N)).speed (U (n + N)) t ^ p :=
      setIntegral_mono_on (hfint n) (hvint n) measurableSet_Ioc fun t ht => hfle n t ht.1
    have h2 : (∫ t in Ioc 0 T, (P (n + N)).speed (U (n + N)) t ^ p) - ∫ t in Ioc 0 T, F t ≤
        ∫ t in Ioc 0 T, |(P (n + N)).speed (U (n + N)) t ^ p - F t| := by
      rw [← integral_sub (hvint n) hFint]
      exact (le_abs_self _).trans abs_integral_le_integral_abs
    have hn' : ∫ t in Ioc 0 T, |(P (n + N)).speed (U (n + N)) t ^ p - F t| < ε := hn
    linarith
  have hL1 := tendsto_integral_abs_sub_of_min hfint hGint hf0 hG0 hmin hsup
  refine squeeze_zero (fun n => integral_nonneg fun t => by positivity) (fun n => ?_) hL1
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity)
    ((hfint n).sub hGint).abs (Eventually.of_forall fun t => ?_)
  exact abs_sub_rpow_le_abs_rpow_sub (hs0 n t)
    (EReal.toReal_nonneg (relaxedSlope_nonneg σ φ (u t))) hq1

/-- **AGS (2.3.7)–(2.3.8) along the whole sequence**: for a sequence of discrete solutions
realising `u ∈ GMM(Φ; u₀)` with `u(0) = u₀`, under 2.1a–c with `|∂⁻φ|` a strong upper gradient,
the discrete speeds converge to `|u'|` in `L^p(0, T)` and the slopes at the nodes converge to
`|∂⁻φ|(u)` in `L^q(0, T)`, for every `T > 0` and every real `p > 1`. -/
theorem tendsto_integral_speed_and_slope_of_seq {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t)))
    (hu0 : u 0 = u₀) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ p)
        atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
        (relaxedSlope σ φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hC
  have key : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (V : ℕ → ℝ → X)
      (e A : ℝ → ℝ) (τs : ℝ) (us : X) (m : ℝ), DeGiorgiSetting φ p τs us m ∧
      (∀ n, U (ns (k n)) 0 ∈ dom φ) ∧
      DiscreteSolutionLimit σ φ p ((P ∘ ns) ∘ k) ((U ∘ ns) ∘ k) V u₀ u e A := by
    intro ns hns
    obtain ⟨k, V, e, A, τs, us, m, hk, hs, h0, -, hL⟩ := exists_discreteSolutionLimit_of_seq hσ hp
      hls hco hc hu₀ (hmesh.comp hns) (fun j => hU (ns j)) (hen.comp hns)
      ⟨C, fun j => hC (ns j)⟩ (fun t ht => (hconv t ht).comp hns) hu0
    exact ⟨k, hk, V, e, A, τs, us, m, hs, h0, hL⟩
  refine ⟨tendsto_of_subseq_tendsto fun ns hns => ?_, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  · obtain ⟨k, hk, V, e, A, τs, us, m, hs, h0, hL⟩ := key ns hns
    exact ⟨k, hL.tendsto_integral_speed hs ((hmesh.comp hns).comp hk.tendsto_atTop)
      (fun j => hU (ns (k j))) h0 hu₀ hg hT⟩
  · obtain ⟨k, hk, V, e, A, τs, us, m, hs, h0, hL⟩ := key ns hns
    exact ⟨k, hL.tendsto_integral_slope hs ((hmesh.comp hns).comp hk.tendsto_atTop)
      (fun j => hU (ns (k j))) h0 hu₀ hg hT⟩

end GradientFlows
