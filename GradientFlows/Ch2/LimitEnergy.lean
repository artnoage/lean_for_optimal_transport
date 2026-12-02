module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.APriori
public import GradientFlows.Ch2.DiscreteCompactness
public import GradientFlows.Ch2.SolutionLimit
public import GradientFlows.Ch2.DeGiorgiMeasurable
public import GradientFlows.Ch2.WeakLowerSemicontinuity
public import GradientFlows.Ch2.EnergyInequality
public import GradientFlows.Ch2.MaximalSlopeOfEnergy

/-!
# AGS Section 3.4: the energy inequality in the limit, and Theorem 2.3.3

* `GradientFlows.discrete_energy_lintegral_le` — the discrete energy identity (3.2.4) as an
  inequality of lower integrals on any `(s', t]` with `t_{N(s)} ≤ s'`.
* `GradientFlows.DiscreteSolutionLimit.lintegral_Ioc_le` — (3.4.1)/(3.4.4): in the limit of
  Corollary 3.3.4, `∫_s^t (|u'|^p/p + L/q) ≤ e(s) - e(t)` for `0 ≤ s ≤ t`, with
  `L = liminf G_n^p` (`GradientFlows.limGp`, a measurable majorant of `|∂⁻φ|(u)^q`). The
  ingredients: weak lower semicontinuity of `∫A^p`, Fatou for `G_n^p`, and convergence of the
  discrete energies.
* `GradientFlows.DiscreteSolutionLimit.relaxedSlope_rpow_le_limGp` — (3.3.11) raised to the
  power `q`.
* `GradientFlows.DiscreteSolutionLimit.isCurveOfMaximalSlope` — **Theorem 2.3.3** for the limit of
  Corollary 3.3.4: curve of maximal slope, energy identity (2.3.9), and `φ(U_n(t)) → φ(u(t))` for
  `t > 0` ((2.3.6)).
* `GradientFlows.IsGMM.isCurveOfMaximalSlope` — **Theorem 2.3.3** for every `u ∈ GMM(Φ; u₀)` with
  `u(0) = u₀`, under Assumptions 2.1a–c.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- `G_τ ≥ 0`. -/
theorem deGiorgiG_nonneg (φ : X → EReal) (p : ℝ) (P : Partition) (U : ℕ → X) (r : ℝ) :
    0 ≤ deGiorgiG φ p P U r := by
  unfold deGiorgiG; split
  · exact le_rfl
  · rename_i hr
    have := ((P.index_eq_iff (Nat.pos_of_ne_zero hr)).1 rfl).1
    exact div_nonneg (dPlus_nonneg _ _ _ _) (by linarith)

/-- **AGS (3.2.4) on `(s', t]`**: with `q = p/(p-1)`,
`∫_{s'}^t (|U'|^p/p + G^p/q) ≤ φ(U(s)) - φ(U(t))` whenever `t_{N(s)} ≤ s' ≤ t`. -/
theorem discrete_energy_lintegral_le {φ : X → EReal} {p τs : ℝ} {us : X} {m : ℝ}
    (h : DeGiorgiSetting φ p τs us m) {P : Partition} (hP : P.mesh < τs) {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (h0 : U 0 ∈ dom φ) {s s' t : ℝ}
    (hss' : P.t (P.index s) ≤ s') (hs't : s' ≤ t) :
    ∫⁻ r in Ioc s' t, (ENNReal.ofReal (P.speed U r ^ p) / ENNReal.ofReal p +
      ENNReal.ofReal (deGiorgiG φ p P U r ^ p) / ENNReal.ofReal p.conjExponent) ≤
      ENNReal.ofReal ((φ (P.interp U s)).toReal - (φ (P.interp U t)).toReal) := by
  have hp0 := h.p_pos
  have hp1 : 0 < p - 1 := by linarith [h.one_lt]
  set i := P.index s
  set j := P.index t
  have hst : s ≤ t := ((P.le_t_index s).trans hss').trans hs't
  have hij : i ≤ j := P.index_le_of_le_t (hst.trans (P.le_t_index t))
  have hjt : t ≤ P.t j := P.le_t_index t
  obtain ⟨hI1, hI2, hid⟩ := discrete_energy_identity h hP hU h0 hij
  have hab : P.t i ≤ P.t j := P.t_strictMono.monotone hij
  set F : ℝ → ℝ := fun r => 1 / p * P.speed U r ^ p + (p - 1) / p * deGiorgiG φ p P U r ^ p
    with hF
  have hspeed0 : ∀ r, 0 ≤ P.speed U r := P.speed_nonneg U
  have hG0 : ∀ r, 0 ≤ deGiorgiG φ p P U r := deGiorgiG_nonneg φ p P U
  have hF0 : ∀ r, 0 ≤ F r := fun r => add_nonneg
    (mul_nonneg (by positivity) (Real.rpow_nonneg (hspeed0 r) _))
    (mul_nonneg (div_nonneg hp1.le hp0.le) (Real.rpow_nonneg (hG0 r) _))
  have hq : p.conjExponent = p / (p - 1) := rfl
  have hpt : ∀ r, ENNReal.ofReal (P.speed U r ^ p) / ENNReal.ofReal p +
      ENNReal.ofReal (deGiorgiG φ p P U r ^ p) / ENNReal.ofReal p.conjExponent =
      ENNReal.ofReal (F r) := fun r => by
    rw [← ENNReal.ofReal_div_of_pos hp0, ← ENNReal.ofReal_div_of_pos (by rw [hq]; positivity),
      ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg (hspeed0 r) _) hp0.le)
        (div_nonneg (Real.rpow_nonneg (hG0 r) _) (by rw [hq]; positivity))]
    congr 1
    simp only [F, hq]
    field_simp
  simp_rw [hpt]
  have hFint : IntegrableOn F (Ioc (P.t i) (P.t j)) := by
    have := ((hI1.const_mul (1 / p)).add (hI2.const_mul ((p - 1) / p)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 this
  calc ∫⁻ r in Ioc s' t, ENNReal.ofReal (F r)
      ≤ ∫⁻ r in Ioc (P.t i) (P.t j), ENNReal.ofReal (F r) :=
        lintegral_mono_set (Ioc_subset_Ioc hss' hjt)
    _ = ENNReal.ofReal (∫ r in Ioc (P.t i) (P.t j), F r) :=
        (ofReal_integral_eq_lintegral_ofReal hFint (Eventually.of_forall hF0)).symm
    _ = _ := by
        congr 1
        rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add
          (hI1.const_mul _) (hI2.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hid]
        rfl

/-! ### Order lemmas for `liminf` -/

/-- `(liminf a)/k ≤ liminf (a/k)` in `ℝ≥0∞`. -/
theorem liminf_div_le_liminf_div {a : ℕ → ℝ≥0∞} {k : ℝ≥0∞} (hk0 : k ≠ 0) (hkt : k ≠ ⊤) :
    liminf a atTop / k ≤ liminf (fun n => a n / k) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have h1 : c * k < liminf a atTop := (ENNReal.lt_div_iff_mul_lt (Or.inl hk0) (Or.inl hkt)).1 hc
  exact le_liminf_of_le (by isBoundedDefault) ((eventually_lt_of_lt_liminf h1).mono fun n hn =>
    ((ENNReal.lt_div_iff_mul_lt (Or.inl hk0) (Or.inl hkt)).2 hn).le)

/-- If `x ≤ liminf a_n` in `EReal` with `a_n` real, then `x⁺^q ≤ liminf (a_n)^q` in `ℝ≥0∞`,
for `q > 0`. -/
theorem rpow_toENNReal_le_liminf {x : EReal} {a : ℕ → ℝ} {q : ℝ}
    (hq : 0 < q) (h : x ≤ liminf (fun n => (a n : EReal)) atTop) :
    x.toENNReal ^ q ≤ liminf (fun n => ENNReal.ofReal (a n ^ q)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  set d := c ^ (1 / q) with hd
  have hdx : d < x.toENNReal := by
    have := ENNReal.rpow_lt_rpow hc (one_div_pos.2 hq)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at this
  have hdt : d ≠ ⊤ := ne_top_of_lt hdx
  have hdE : ((d.toReal : ℝ) : EReal) < x := by
    rw [EReal.coe_ennreal_toReal hdt]
    rcases le_total x 0 with hx | hx
    · rw [EReal.toENNReal_of_nonpos hx] at hdx; exact absurd hdx (not_lt_zero)
    · have := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hdx
      rwa [EReal.coe_toENNReal hx] at this
  have hev := eventually_lt_of_lt_liminf (hdE.trans_le h)
  refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun n hn => ?_)
  have hn' : d.toReal < a n := EReal.coe_lt_coe_iff.1 hn
  have hc : c = d ^ q := by
    rw [hd, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  rw [hc, ← ENNReal.ofReal_toReal hdt, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg hn'.le hq.le)

/-- `liminf a + liminf b ≤ liminf (a + b)` in `ℝ≥0∞`. -/
theorem liminf_add_liminf_le (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (fun n => a n + b n) atTop := by
  simp only [liminf_eq_iSup_iInf_of_nat]
  have hm : ∀ c : ℕ → ℝ≥0∞, Monotone fun N => ⨅ i ≥ N, c i := fun c N M h =>
    biInf_mono fun i hi => h.trans hi
  rw [ENNReal.iSup_add_iSup_of_monotone (hm a) (hm b)]
  exact iSup_mono fun N => le_iInf₂ fun i hi => add_le_add (iInf₂_le i hi) (iInf₂_le i hi)

/-! ### The limit energy inequality -/

/-- The measurable bound `L(r) = liminf_n G_n(r)^p` that majorises `|∂⁻φ|(u(r))^q`. -/
noncomputable def limGp (φ : X → EReal) (p : ℝ) (P : ℕ → Partition) (U : ℕ → ℕ → X) (r : ℝ) :
    ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) atTop

/-- **AGS (3.4.1)/(3.4.4) on `(s', t]`, `s < s'`**: in the limit of Corollary 3.3.4,
`∫_{s'}^t (|u'|^p/p + L/q) ≤ e(s) - e(t)`, where `L = liminf G_n^p`. -/
theorem DiscreteSolutionLimit.lintegral_Ioc_le_of_lt {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    {s s' t : ℝ} (hs : 0 ≤ s) (hss' : s < s') (hs't : s' ≤ t) :
    ∫⁻ r in Ioc s' t, (metricDeriv u r ^ p / ENNReal.ofReal p +
      limGp φ p P U r / ENNReal.ofReal p.conjExponent) ≤ ENNReal.ofReal (e s - e t) := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  set q := p.conjExponent with hq
  have hq0 : 0 < q := by rw [hq, Real.conjExponent]; exact div_pos hp0 (by linarith)
  set kp := ENNReal.ofReal p
  set kq := ENNReal.ofReal q
  have kp0 : kp ≠ 0 := by simpa [kp] using hp0
  have kq0 : kq ≠ 0 := by simpa [kq] using hq0
  have hD : (dom φ).Nonempty := ⟨_, h0 0⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hmesh.eventually_lt_const h.pos).and (hmesh.eventually_lt_const (sub_pos.2 hss')))
  set S := Ioc s' t with hSdef
  have hS : MeasurableSet S := measurableSet_Ioc
  have hSI : S ⊆ Icc 0 t := fun r hr => ⟨by linarith [hr.1], hr.2⟩
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ r in S, ENNReal.ofReal ((P (n + N)).speed (U (n + N)) r ^ p)
  set b : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ r in S, ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p)
  -- weak lower semicontinuity
  have hA : ∫⁻ r in S, ENNReal.ofReal (A r ^ p) ≤ liminf a atTop :=
    (hL.speed_weak.comp (tendsto_add_atTop_nat N)).lintegral_rpow_le_liminf hp
      (fun n x => (P _).speed_nonneg _ x) hL.speed_nonneg hS hSI
  -- Fatou
  have hGm : ∀ n, Measurable fun r =>
      ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_deGiorgiG h.nb hD hp h.bot_lt h.nonempty
      (fun k => ((P (n + N)).step_le_mesh k).trans_lt (hN (n + N) (by omega)).1)
      (U (n + N))).pow_const p)
  have hLshift : ∀ r, limGp φ p P U r =
      liminf (fun n => ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p)) atTop :=
    fun r => (liminf_nat_add (fun n => ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) N).symm
  have hFatou : ∫⁻ r in S, limGp φ p P U r ≤ liminf b atTop := by
    simp_rw [hLshift]; exact lintegral_liminf_le hGm
  -- the metric derivative
  have hmd : ∀ᵐ r ∂(volume.restrict S), metricDeriv u r ^ p ≤ ENNReal.ofReal (A r ^ p) := by
    rw [ae_restrict_iff' hS]
    filter_upwards [hL.metricDeriv_le] with r hr hrS
    rw [← ENNReal.ofReal_rpow_of_nonneg (hL.speed_nonneg r) hp0.le]
    exact ENNReal.rpow_le_rpow (hr (by linarith [hrS.1])) hp0.le
  -- the discrete inequality
  have hspm : ∀ n, Measurable fun r => ENNReal.ofReal ((P (n + N)).speed (U (n + N)) r ^ p) /
      kp := fun n =>
    (ENNReal.measurable_ofReal.comp (((P (n + N)).measurable_speed _).pow_const p)).div_const _
  have hdiv : ∀ (f : ℝ → ℝ≥0∞) (k : ℝ≥0∞), k ≠ 0 →
      ∫⁻ r in S, f r / k = (∫⁻ r in S, f r) / k := fun f k hk => by
    simp_rw [div_eq_mul_inv]; exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hk)
  have hdisc : ∀ n, a n / kp + b n / kq ≤ ENNReal.ofReal
      ((φ ((P (n + N)).interp (U (n + N)) s)).toReal -
        (φ ((P (n + N)).interp (U (n + N)) t)).toReal) := by
    intro n
    have hmn := hN (n + N) (by omega)
    have key := discrete_energy_lintegral_le h hmn.1 (hU (n + N)) (h0 (n + N)) (s := s) (s' := s')
      (t := t) (by linarith [(P (n + N)).t_index_le_add_mesh hs, hmn.2]) hs't
    rw [lintegral_add_left (hspm n), hdiv _ _ kp0, hdiv _ _ kq0] at key
    exact key
  -- the right side converges
  have hR : Tendsto (fun n => ENNReal.ofReal
      ((φ ((P (n + N)).interp (U (n + N)) s)).toReal -
        (φ ((P (n + N)).interp (U (n + N)) t)).toReal)) atTop (𝓝 (ENNReal.ofReal (e s - e t))) := by
    have c1 := (EReal.tendsto_toReal (EReal.coe_ne_top (e s)) (EReal.coe_ne_bot _)).comp
      ((hL.energy_tendsto s hs).comp (tendsto_add_atTop_nat N))
    have c2 := (EReal.tendsto_toReal (EReal.coe_ne_top (e t)) (EReal.coe_ne_bot _)).comp
      ((hL.energy_tendsto t (by linarith)).comp (tendsto_add_atTop_nat N))
    simp only [EReal.toReal_coe] at c1 c2
    exact (ENNReal.continuous_ofReal.tendsto _).comp (c1.sub c2)
  calc ∫⁻ r in S, (metricDeriv u r ^ p / kp + limGp φ p P U r / kq)
      ≤ ∫⁻ r in S, (ENNReal.ofReal (A r ^ p) / kp + limGp φ p P U r / kq) :=
        lintegral_mono_ae (hmd.mono fun r hr => add_le_add (ENNReal.div_le_div_right hr _) le_rfl)
    _ = (∫⁻ r in S, ENNReal.ofReal (A r ^ p)) / kp + (∫⁻ r in S, limGp φ p P U r) / kq := by
        have hAm : Measurable fun r => ENNReal.ofReal (A r ^ p) / kp :=
          (ENNReal.measurable_ofReal.comp (hL.speed_measurable.pow_const p)).div_const _
        rw [lintegral_add_left hAm, hdiv _ _ kp0, hdiv _ _ kq0]
    _ ≤ liminf a atTop / kp + liminf b atTop / kq :=
        add_le_add (ENNReal.div_le_div_right hA _) (ENNReal.div_le_div_right hFatou _)
    _ ≤ liminf (fun n => a n / kp) atTop + liminf (fun n => b n / kq) atTop :=
        add_le_add (liminf_div_le_liminf_div kp0 ENNReal.ofReal_ne_top)
          (liminf_div_le_liminf_div kq0 ENNReal.ofReal_ne_top)
    _ ≤ liminf (fun n => a n / kp + b n / kq) atTop := liminf_add_liminf_le _ _
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall hdisc)
    _ = ENNReal.ofReal (e s - e t) := hR.liminf_eq

/-- **AGS (3.4.1)/(3.4.4)**: in the limit of Corollary 3.3.4, for `0 ≤ s ≤ t`,
`∫_s^t (|u'|^p/p + L/q) ≤ e(s) - e(t)`, where `L = liminf G_n^p`. -/
theorem DiscreteSolutionLimit.lintegral_Ioc_le {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫⁻ r in Ioc s t, (metricDeriv u r ^ p / ENNReal.ofReal p +
      limGp φ p P U r / ENNReal.ofReal p.conjExponent) ≤ ENNReal.ofReal (e s - e t) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  set D : ℝ → ℝ≥0∞ := fun r => metricDeriv u r ^ p / ENNReal.ofReal p +
    limGp φ p P U r / ENNReal.ofReal p.conjExponent
  set S : ℕ → Set ℝ := fun k => Ioc (s + (t - s) / (k + 2)) t with hSdef
  have hts : 0 < t - s := sub_pos.2 hlt
  have hpos : ∀ k : ℕ, 0 < (t - s) / ((k : ℝ) + 2) := fun k => by positivity
  have hle : ∀ k : ℕ, (t - s) / ((k : ℝ) + 2) ≤ t - s := fun k =>
    div_le_self hts.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hmono : Monotone S := fun k l hkl => Ioc_subset_Ioc_left (by
    have : (k : ℝ) + 2 ≤ (l : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hkl 2
    have := div_le_div_of_nonneg_left hts.le (by positivity) this
    linarith)
  have hUn : ⋃ k, S k = Ioc s t := by
    ext r
    simp only [mem_iUnion, S, mem_Ioc]
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨by linarith [hpos k], h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / (r - s))
      refine ⟨k, ?_, h2⟩
      have hrs : 0 < r - s := sub_pos.2 h1
      have : (t - s) / ((k : ℝ) + 2) < r - s := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hrs] at hk
        nlinarith
      linarith
  rw [← hUn, ← withDensity_apply _ (MeasurableSet.iUnion fun k => measurableSet_Ioc),
    hmono.measure_iUnion]
  refine iSup_le fun k => ?_
  rw [withDensity_apply _ measurableSet_Ioc]
  exact hL.lintegral_Ioc_le_of_lt h hmesh hU h0 hs (by linarith [hpos k]) (by linarith [hle k])

/-- **AGS (3.3.11) in the form used by (3.4.1)**: `|∂⁻φ|(u(r))^q ≤ liminf G_n(r)^p` for
`r > 0`. -/
theorem DiscreteSolutionLimit.relaxedSlope_rpow_le_limGp {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X}
    {V : ℕ → ℝ → X} {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ}
    (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A) (hp : 1 < p) {r : ℝ} (hr : 0 < r) :
    (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent ≤ limGp φ p P U r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < p.conjExponent := by
    rw [Real.conjExponent]; exact div_pos hp0 (by linarith)
  have := rpow_toENNReal_le_liminf hq0 (hL.relaxedSlope_le r hr)
  unfold limGp
  convert this using 3 with n
  rw [← Real.rpow_mul (deGiorgiG_nonneg _ _ _ _ _), Real.conjExponent]
  congr 1
  field_simp [show p - 1 ≠ 0 by linarith]

/-- `AC^p` on a compact interval implies `AC^1` there. -/
theorem IsACp.one_of_Icc {p : ℝ≥0∞} (hp : 1 ≤ p) {v : ℝ → X} {a b : ℝ}
    (hv : IsACp p v (Icc a b)) : IsACp 1 v (Icc a b) := by
  obtain ⟨m, hm, h⟩ := hv
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact ⟨m, hm.mono_exponent hp, h⟩

/-- An `AC` curve on `[0, 1]` is right-continuous at `0`. -/
theorem IsACp.tendsto_nhdsGT_zero {v : ℝ → X} (hv : IsACp 1 v (Icc 0 1)) :
    Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
  ((hv.continuousOn ordConnected_Icc le_rfl 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)).tendsto

/-- **AGS Theorem 2.3.3 (proof in Section 3.4)**: if `|∂⁻φ|` is a strong upper gradient, the
limit `u` of Corollary 3.3.4 is a `p`-curve of maximal slope for `φ` with respect to `|∂⁻φ|` on
`(0, ∞)`, satisfies the energy identity (2.3.9), and the energies converge:
`φ(U_n(t)) → φ(u(t))` for every `t > 0`. -/
theorem DiscreteSolutionLimit.isCurveOfMaximalSlope {σ : TopologicalSpace X} {φ : X → EReal}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    (hu₀ : u₀ ∈ dom φ) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal) :
    IsCurveOfMaximalSlope p φ (fun x => (relaxedSlope σ φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ ∧
        φ (u t) = (e t : EReal) := by
  have hp := h.one_lt
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  set g : X → ℝ≥0∞ := fun x => (relaxedSlope σ φ x).toENNReal
  -- the energy inequality
  have hI : ∀ t, 0 < t → ∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
      g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) ≤ ENNReal.ofReal (e 0 - e t) :=
    fun t ht => (setLIntegral_mono' measurableSet_Ioc fun r hr => add_le_add le_rfl
      (ENNReal.div_le_div_right (hL.relaxedSlope_rpow_le_limGp hp hr.1) _)).trans
      (hL.lintegral_Ioc_le h hmesh hU h0 le_rfl ht.le)
  have het : ∀ t, 0 < t → e t ≤ e 0 := fun t ht =>
    hL.energy_antitone (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht.le
  have hE : ∀ t, 0 < t → φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
      g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) ≤
        (e t : EReal) + ((e 0 - e t : ℝ) : EReal) := fun t ht => by
    refine add_le_add (hL.energy_ge t ht.le) ?_
    have := EReal.coe_ennreal_le_coe_ennreal_iff.2 (hI t ht)
    rwa [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 (het t ht))] at this
  have hsum : ∀ t, (e t : EReal) + ((e 0 - e t : ℝ) : EReal) = φ u₀ := fun t => by
    rw [← EReal.coe_add, add_sub_cancel, hL.energy_initial]
  -- the limit at `0` and absolute continuity
  have hAC1 : ∀ T, IsACp 1 u (Icc 0 T) := fun T => (hL.ac T).one_of_Icc hp1
  have hlim := hL.initial ▸ (hAC1 1).tendsto_nhdsGT_zero
  obtain ⟨hmax, hid⟩ := isCurveOfMaximalSlope_of_energy_le h.lsc h.nb hg hp hu₀ hlim
    (fun T _ => (hAC1 T).mono Ioo_subset_Icc_self)
    (fun t ht => (hE t ht).trans_eq (hsum t))
  refine ⟨hmax, fun t ht => ⟨(hid t ht).1, (hid t ht).2, le_antisymm (hL.energy_ge t ht.le) ?_⟩⟩
  -- `e t ≤ φ(u t)`: the identity and the bound `∫ ≤ e 0 - e t`
  have h1 := (hid t ht).2
  have h2 := EReal.coe_ennreal_le_coe_ennreal_iff.2 (hI t ht)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 (het t ht))] at h2
  have hdom := (hid t ht).1
  rw [← EReal.coe_toReal (mem_dom.1 hdom).ne (h.nb _)] at h1 ⊢
  rw [← hL.energy_initial] at h1
  set I := ∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
    g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent)
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hI t ht)
  rw [← EReal.coe_ennreal_toReal hIt] at h1 h2
  rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h1
  rw [EReal.coe_le_coe_iff] at h2 ⊢
  linarith

/-- The metric derivative at `t` depends only on the curve near `t`. -/
theorem metricDeriv_congr_of_eqOn {u v : ℝ → X} {I : Set ℝ} (hI : IsOpen I) (h : EqOn u v I)
    {t : ℝ} (ht : t ∈ I) : metricDeriv u t = metricDeriv v t := by
  unfold metricDeriv
  refine limsup_congr ?_
  filter_upwards [nhdsWithin_le_nhds (hI.mem_nhds ht)] with s hs
  rw [h hs, h ht]

/-- The conclusions of Corollary 3.3.4 depend only on the curve on `[0, ∞)`. -/
theorem DiscreteSolutionLimit.congr {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    {u₀ : X} {u v : ℝ → X} {e A : ℝ → ℝ} (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    (h : ∀ t, 0 ≤ t → u t = v t) : DiscreteSolutionLimit σ φ p P U V u₀ v e A where
  initial := (h 0 le_rfl).symm.trans hL.initial
  step_tendsto t ht := h t ht ▸ hL.step_tendsto t ht
  variational_tendsto t ht := h t ht ▸ hL.variational_tendsto t ht
  energy_antitone := hL.energy_antitone
  energy_tendsto := hL.energy_tendsto
  energy_ge t ht := h t ht ▸ hL.energy_ge t ht
  energy_initial := hL.energy_initial
  speed_measurable := hL.speed_measurable
  speed_nonneg := hL.speed_nonneg
  speed_weak := hL.speed_weak
  dist_le_integral s t hs hst := by
    rw [← h s hs, ← h t (hs.trans hst)]; exact hL.dist_le_integral hs hst
  ac T := by
    obtain ⟨m, hm, hd⟩ := hL.ac T
    exact ⟨m, hm, fun s hs t ht hst => by rw [← h s hs.1, ← h t ht.1]; exact hd hs ht hst⟩
  metricDeriv_le := by
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
      rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
    filter_upwards [hL.metricDeriv_le, h0] with t ht ht0 ht'
    rw [← metricDeriv_congr_of_eqOn isOpen_Ioi (fun r hr => h r (le_of_lt hr))
      (lt_of_le_of_ne ht' (Ne.symm ht0))]
    exact ht ht'
  relaxedSlope_le t ht := h t ht.le ▸ hL.relaxedSlope_le t ht
  bounded := hL.bounded

/-- **AGS Theorem 2.3.3 for generalized minimizing movements**, every real `p > 1`. Under
Assumptions 2.1a–c, if `|∂⁻φ|` is a strong upper gradient, every `u ∈ GMM(Φ; u₀)` with
`u₀ ∈ D(φ)` and `u(0) = u₀` is a `p`-curve of maximal slope for `φ` with respect to `|∂⁻φ|` on
`(0, ∞)` and satisfies the energy identity (2.3.9).

Compared with the book: the compactness assumption 2.1c is used (Corollary 3.3.4 needs it to
identify the limit of the variational interpolants), and `u(0) = u₀` is assumed, which the
definition (2.0.11) of `GMM(Φ; u₀)` does not force. -/
theorem IsGMM.isCurveOfMaximalSlope {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} (hu : IsGMM σ φ p u₀ u) (hu0 : u 0 = u₀)
    (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal) :
    IsCurveOfMaximalSlope p φ (fun x => (relaxedSlope σ φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  obtain ⟨P, U, hmesh, hU, hen, ⟨C, hC⟩, hconv⟩ := hu
  obtain ⟨τs, us, m, -, hs⟩ := exists_deGiorgiSetting_of_lt_tauStar (δ := 0) hσ hls hc hp
    le_rfl (by simpa only [ENNReal.ofReal_zero] using hco.tauStar_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hmesh.eventually_lt_const hs.pos).and
    (hen.eventually (Iio_mem_nhds (mem_dom.1 hu₀))))
  set P' : ℕ → Partition := fun n => P (n + N)
  set U' : ℕ → ℕ → X := fun n => U (n + N)
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  choose V hV hV0 using fun n => hs.exists_deGiorgiInterp (P' n) (U' n) (hN (n + N) (by omega)).1
  have hint0 : ∀ k, (P k).interp (U k) 0 = U k 0 := fun k => by
    simp [Partition.interp, (P k).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  have hinit : Tendsto (fun n => U' n 0) atTop (@nhds X σ u₀) := by
    have := (hconv 0 le_rfl).comp hsh
    simp only [Function.comp_def, hint0, hu0] at this
    exact this
  have hmesh' : Tendsto (fun n => (P' n).mesh) atTop (𝓝 0) := hmesh.comp hsh
  obtain ⟨k, u', e, A, hk, hL⟩ := discreteSolution_limit hσ hp hls hco hc hu₀ hmesh'
    (fun n => hU (n + N)) hV hV0 hinit (hen.comp hsh) ⟨C, Eventually.of_forall fun n => hC _⟩
  have heq : ∀ t, 0 ≤ t → u' t = u t := fun t ht => by
    let := σ
    have := hσ.t2
    exact tendsto_nhds_unique (hL.step_tendsto t ht) ((hconv t ht).comp (hsh.comp hk.tendsto_atTop))
  have hL' := hL.congr heq
  obtain ⟨hmax, hid⟩ := hL'.isCurveOfMaximalSlope hs (hmesh'.comp hk.tendsto_atTop)
    (fun n => hU (k n + N)) (fun n => mem_dom.2 (hN (k n + N) (by omega)).2) hu₀ hg
  exact ⟨hmax, fun t ht => ⟨(hid t ht).1, (hid t ht).2.1⟩⟩

end GradientFlows
