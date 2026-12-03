module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.Energy
public import GradientFlows.Ch2.ConvexSlope

/-!
# AGS Corollary 4.0.6 and `(4.3.4)`: asymptotics and `λ = 0` regularising bounds

The energy estimate, distance monotonicity and convergence to a minimum in Corollary 4.0.6
(p. 79) hold for every `IsEVISolution φ 0 u` starting at `u₀`. The slope estimates below use
a real function `g` satisfying `(T - s) * g(T)² ≤ φ(u(s)) - φ(u(T))`. The companion module
`EVISlopeDissipation` proves this inequality for the metric slope.

## Main theorems
* `GradientFlows.IsEVISolution.energy_sub_le_div_two_mul` — energy bound in AGS (4.0.12), p. 77:
  `φ(u(t)) − φ(v) ≤ d²(u₀, v) / (2 t)` for all `v ∈ dom φ`, `t > 0`.
* `GradientFlows.IsEVISolution.antitoneOn_dist_minimizer`,
  `GradientFlows.IsEVISolution.dist_minimizer_le_start` — AGS (4.0.18), third part:
  `t ↦ d(u(t), ū)` is nonincreasing on `(0, ∞)` and bounded by `d(u₀, ū)`.
* `GradientFlows.IsEVISolution.energy_sub_minimizer_le` — AGS (4.0.18), second part:
  `φ(u(t)) − φ(ū) ≤ d²(u₀, ū) / (2 t)`.
* `GradientFlows.IsEVISolution.half_sq_mul_le_of_evi_zero` — key integral estimate behind
  AGS (4.3.4) / (4.0.12) / (4.0.18):
  `(T² / 2) g(T)² ≤ T (φ(V) − φ(u(T))) + ½ d²(u₀, V) − ½ d²(u(T), V)`.
* `GradientFlows.IsEVISolution.slope_le_div_of_minimizer` — AGS (4.0.18), first part:
  `g(T) ≤ d(u₀, ū) / T`.
* `GradientFlows.IsEVISolution.slope_sq_le_of_convex` — AGS (4.0.12) / (4.3.4), second inequality:
  `g(T)² ≤ |∂φ|²(V) + d²(u₀, V) / T²`.
* `GradientFlows.IsEVISolution.tendsto_minimizer_of_compact_sublevel` — AGS Corollary 4.0.6,
  asymptotic convergence `u(t) → u_∞` to a minimum point when sublevels of `φ` are compact.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2

section Asymptotics

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {u : ℝ → X}

/-- **Energy bound in AGS (4.0.12) for `λ = 0`.** For any `EVI_0` solution `u`
starting at `u₀`, every `v ∈ dom φ`, and `t > 0`,
`φ(u(t)) − φ(v) ≤ d²(u₀, v) / (2 t)`. -/
theorem IsEVISolution.energy_sub_le_div_two_mul (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) {u₀ : X} (h0 : StartsAt u u₀) {v : X} (hv : v ∈ dom φ)
    {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal - (φ v).toReal ≤ dist u₀ v ^ 2 / (2 * t) := by
  have hexp := prelim_eq_expEVI_start hnb hlsc hu h0 hv ht
  have hw0 : expWeight 0 t = t := by
    simp [expWeight]
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, hw0] at hexp
  have hd_nn : 0 ≤ 1 / 2 * dist (u t) v ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity : 0 < 2 * t)]
  linarith

/-- **AGS (4.0.18), second part:** for a minimum point `uBar ∈ dom φ` of `φ` and any `t > 0`,
`φ(u(t)) − φ(uBar) ≤ d²(u₀, uBar) / (2 t)`. -/
theorem IsEVISolution.energy_sub_minimizer_le (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) {u₀ : X} (h0 : StartsAt u u₀) {uBar : X} (huBar : uBar ∈ dom φ)
    {t : ℝ} (ht : 0 < t) :
    (φ (u t)).toReal - (φ uBar).toReal ≤ dist u₀ uBar ^ 2 / (2 * t) :=
  IsEVISolution.energy_sub_le_div_two_mul hnb hlsc hu h0 huBar ht

/-- **AGS (4.0.18), third part:** if `uBar ∈ dom φ` is a minimum point of `φ`, then
`t ↦ d(u(t), uBar)` is nonincreasing on `(0, ∞)`. -/
theorem IsEVISolution.antitoneOn_dist_minimizer (hnb : NeverBot φ)
    (hu : IsEVISolution φ 0 u) {uBar : X} (huBar : uBar ∈ dom φ)
    (hmin : ∀ x : X, φ uBar ≤ φ x) :
    AntitoneOn (fun t : ℝ => dist (u t) uBar) (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hevi := hu.evi uBar huBar s t hs hlt
    simp only [EVIInequality, zero_div, zero_mul, add_zero] at hevi
    have hge : (t - s) * (φ uBar).toReal ≤ ∫ r in s..t, (φ (u r)).toReal := by
      have hconst : (t - s) * (φ uBar).toReal = ∫ _ in s..t, (φ uBar).toReal := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hst intervalIntegrable_const
        (hu.intervalIntegrable s t hs hst) fun r hr => ?_
      have hr_pos : 0 < r := lt_of_lt_of_le hs hr.1
      have hle := hmin (u r)
      rw [← EReal.coe_toReal (mem_dom.1 huBar).ne (hnb uBar),
        ← EReal.coe_toReal (mem_dom.1 (hu.mem_dom r hr_pos)).ne (hnb (u r)),
        EReal.coe_le_coe_iff] at hle
      exact hle
    have hsq : dist (u t) uBar ^ 2 ≤ dist (u s) uBar ^ 2 := by linarith
    nlinarith [dist_nonneg (x := u t) (y := uBar), dist_nonneg (x := u s) (y := uBar)]

/-- Extension of `antitoneOn_dist_minimizer` to time `0`: `d(u(t), uBar) ≤ d(u₀, uBar)` for all
`t > 0`. -/
theorem IsEVISolution.dist_minimizer_le_start (hnb : NeverBot φ)
    (hu : IsEVISolution φ 0 u) {u₀ : X} (h0 : StartsAt u u₀) {uBar : X} (huBar : uBar ∈ dom φ)
    (hmin : ∀ x : X, φ uBar ≤ φ x) {t : ℝ} (ht : 0 < t) :
    dist (u t) uBar ≤ dist u₀ uBar := by
  have hlim : Tendsto (fun s : ℝ => dist (u s) uBar) (𝓝[>] (0 : ℝ)) (𝓝 (dist u₀ uBar)) :=
    h0.dist tendsto_const_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact IsEVISolution.antitoneOn_dist_minimizer hnb hu huBar hmin hs.1 ht hs.2.le

/-- **Key integral estimate behind AGS (4.3.4) / (4.0.12) / (4.0.18):** for any `EVI_0` solution
`u` starting at `u₀` and any nonnegative antitone function `g : ℝ → ℝ` on `(0, ∞)` satisfying
`(T - s) * g(T)² ≤ φ(u(s)) − φ(u(T))` for all `0 < s ≤ T` (for instance `g(r) = |∂φ|(u(r))` when
`∫_s^T g² ≤ φ(u(s)) − φ(u(T))`), we have for every `V ∈ dom φ` and `T > 0`:
`(T² / 2) g(T)² ≤ T (φ(V) − φ(u(T))) + ½ d²(u₀, V) − ½ d²(u(T), V)`. -/
theorem IsEVISolution.half_sq_mul_le_of_evi_zero (hu : IsEVISolution φ 0 u)
    {u₀ : X} (h0 : StartsAt u u₀) {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hdiss : ∀ s ∈ Ioc 0 T, (T - s) * g T ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal)
    {V : X} (hV : V ∈ dom φ) :
    T ^ 2 / 2 * g T ^ 2 ≤
      T * ((φ V).toReal - (φ (u T)).toReal) +
        1 / 2 * dist u₀ V ^ 2 - 1 / 2 * dist (u T) V ^ 2 := by
  have hstep : ∀ δ ∈ Ioo 0 T,
      (T - δ) ^ 2 / 2 * g T ^ 2 ≤
        (T - δ) * ((φ V).toReal - (φ (u T)).toReal) +
          1 / 2 * dist (u δ) V ^ 2 - 1 / 2 * dist (u T) V ^ 2 := by
    intro δ hδ
    have hint_lhs : IntervalIntegrable (fun s => (T - s) * g T ^ 2) volume δ T :=
      (by fun_prop : Continuous _).intervalIntegrable δ T
    have hint_rhs : IntervalIntegrable (fun s => (φ (u s)).toReal - (φ (u T)).toReal) volume δ T :=
      (hu.intervalIntegrable δ T hδ.1 hδ.2.le).sub intervalIntegrable_const
    have hmono : ∫ s in δ..T, (T - s) * g T ^ 2 ≤
        ∫ s in δ..T, ((φ (u s)).toReal - (φ (u T)).toReal) :=
      intervalIntegral.integral_mono_on hδ.2.le hint_lhs hint_rhs fun s hs =>
        hdiss s ⟨lt_of_lt_of_le hδ.1 hs.1, hs.2⟩
    have hL : ∫ s in δ..T, (T - s) * g T ^ 2 = (T - δ) ^ 2 / 2 * g T ^ 2 := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) T, sub_self, integral_id]
      ring
    have hR : ∫ s in δ..T, ((φ (u s)).toReal - (φ (u T)).toReal) =
        (∫ s in δ..T, (φ (u s)).toReal) - (T - δ) * (φ (u T)).toReal := by
      rw [intervalIntegral.integral_sub (hu.intervalIntegrable δ T hδ.1 hδ.2.le)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hevi := hu.evi V hV δ T hδ.1 hδ.2
    simp only [EVIInequality, zero_div, zero_mul, add_zero] at hevi
    linarith
  have hL_lim : Tendsto (fun δ : ℝ => (T - δ) ^ 2 / 2 * g T ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (T ^ 2 / 2 * g T ^ 2)) := by
    have h1 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      ((by fun_prop : Continuous (fun δ : ℝ => (T - δ) ^ 2 / 2 * g T ^ 2)).tendsto 0)
    simpa using h1
  have hR_lim : Tendsto (fun δ : ℝ =>
        (T - δ) * ((φ V).toReal - (φ (u T)).toReal) +
          1 / 2 * dist (u δ) V ^ 2 - 1 / 2 * dist (u T) V ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (T * ((φ V).toReal - (φ (u T)).toReal) +
          1 / 2 * dist u₀ V ^ 2 - 1 / 2 * dist (u T) V ^ 2)) := by
    have h1 : Tendsto (fun δ : ℝ => (T - δ) * ((φ V).toReal - (φ (u T)).toReal)) (𝓝[>] (0 : ℝ))
        (𝓝 (T * ((φ V).toReal - (φ (u T)).toReal))) := by
      have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        ((by fun_prop : Continuous (fun δ : ℝ => (T - δ) * ((φ V).toReal - (φ (u T)).toReal))).tendsto 0)
      simpa using hc
    have h2 : Tendsto (fun δ : ℝ => 1 / 2 * dist (u δ) V ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (1 / 2 * dist u₀ V ^ 2)) :=
      ((h0.dist tendsto_const_nhds).pow 2).const_mul (1 / 2)
    exact (h1.add h2).sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hL_lim hR_lim
    (by filter_upwards [Ioo_mem_nhdsGT hT] with δ hδ; exact hstep δ hδ)

omit [MetricSpace X] in
/-- Helper connecting the integral dissipation bound `∫_s^T g² ≤ φ(u s) − φ(u T)` and
antitonicity of `g ≥ 0` to the pointwise hypothesis of `half_sq_mul_le_of_evi_zero`. -/
theorem dissipation_linear_of_antitone {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r) (hg_anti : AntitoneOn g (Ioi (0 : ℝ)))
    (hdiss : ∀ s ∈ Ioc 0 T,
      IntervalIntegrable (fun r => g r ^ 2) volume s T ∧
        ∫ r in s..T, g r ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal) :
    ∀ s ∈ Ioc 0 T, (T - s) * g T ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal := by
  intro s hs
  obtain ⟨hint, hle⟩ := hdiss s hs
  have hconst : (T - s) * g T ^ 2 = ∫ _ in s..T, g T ^ 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst]
  refine (intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const hint fun r hr => ?_).trans hle
  exact pow_le_pow_left₀ (hg_nn T hT) (hg_anti (lt_of_lt_of_le hs.1 hr.1) hT hr.2) 2

/-- **AGS (4.0.18), first part:** if `uBar ∈ dom φ` is a minimum point of `φ`, then under the
dissipation hypothesis of `half_sq_mul_le_of_evi_zero`, `g(T) ≤ d(u₀, uBar) / T` for `T > 0`. -/
theorem IsEVISolution.slope_le_div_of_minimizer (hnb : NeverBot φ) (hu : IsEVISolution φ 0 u)
    {u₀ : X} (h0 : StartsAt u u₀) {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hdiss : ∀ s ∈ Ioc 0 T, (T - s) * g T ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ x : X, φ uBar ≤ φ x) :
    g T ≤ dist u₀ uBar / T := by
  have hmain := IsEVISolution.half_sq_mul_le_of_evi_zero hu h0 hT hdiss huBar
  have hφ_le : (φ uBar).toReal ≤ (φ (u T)).toReal := by
    have hle := hmin (u T)
    rw [← EReal.coe_toReal (mem_dom.1 huBar).ne (hnb uBar),
      ← EReal.coe_toReal (mem_dom.1 (hu.mem_dom T hT)).ne (hnb (u T)),
      EReal.coe_le_coe_iff] at hle
    exact hle
  have hsq : T ^ 2 * g T ^ 2 ≤ dist u₀ uBar ^ 2 := by
    have hd_nn : 0 ≤ dist (u T) uBar ^ 2 := sq_nonneg _
    nlinarith
  have hsq' : (T * g T) ^ 2 ≤ dist u₀ uBar ^ 2 := by linarith
  have hlin : T * g T ≤ dist u₀ uBar := by
    nlinarith [dist_nonneg (x := u₀) (y := uBar)]
  rwa [le_div_iff₀ hT, mul_comm]

/-- **AGS (4.0.12) / (4.3.4), second inequality (for `λ = 0`):** under `HasConvexMMFunctional φ 0`,
for every `V ∈ dom φ` with `|∂φ|(V) < ∞` and `T > 0`,
`g(T)² ≤ |∂φ|²(V) + d²(u₀, V) / T²`. -/
theorem IsEVISolution.slope_sq_le_of_convex (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) (hu : IsEVISolution φ 0 u)
    {u₀ : X} (h0 : StartsAt u u₀) {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hdiss : ∀ s ∈ Ioc 0 T, (T - s) * g T ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal)
    {V : X} (hV : V ∈ dom φ) (hVfin : metricSlope φ V ≠ ⊤) :
    g T ^ 2 ≤ (metricSlope φ V).toReal ^ 2 + dist u₀ V ^ 2 / T ^ 2 := by
  have hmain := IsEVISolution.half_sq_mul_le_of_evi_zero hu h0 hT hdiss hV
  -- From `sub_le_metricSlope_mul_dist_sub` at `λ = 0`: `φ(V) − φ(u(T)) ≤ |∂φ|(V) d(V, u(T))`.
  have hsub : (φ V).toReal - (φ (u T)).toReal ≤ (metricSlope φ V).toReal * dist (u T) V := by
    have h1 := sub_le_metricSlope_mul_dist_sub hnb hconv hV (u T)
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero] at h1
    have hms_ne_bot : metricSlope φ V ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ V)).ne'
    rw [← EReal.coe_toReal (mem_dom.1 hV).ne (hnb V),
      ← EReal.coe_toReal (mem_dom.1 (hu.mem_dom T hT)).ne (hnb (u T)),
      ← EReal.coe_toReal hVfin hms_ne_bot,
      ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, dist_comm V (u T)] at h1
    exact h1
  have hyoung : T * ((φ V).toReal - (φ (u T)).toReal) - 1 / 2 * dist (u T) V ^ 2 ≤
      T ^ 2 / 2 * (metricSlope φ V).toReal ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsub hT.le
    nlinarith [sq_nonneg (T * (metricSlope φ V).toReal - dist (u T) V)]
  have hbound : T ^ 2 / 2 * g T ^ 2 ≤ T ^ 2 / 2 * (metricSlope φ V).toReal ^ 2 +
      1 / 2 * dist u₀ V ^ 2 := by linarith
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hdiv := div_le_div_of_nonneg_right hbound (by positivity : 0 ≤ T ^ 2 / 2)
  have hL : T ^ 2 / 2 * g T ^ 2 / (T ^ 2 / 2) = g T ^ 2 := by field_simp [hT2.ne']
  have hR : (T ^ 2 / 2 * (metricSlope φ V).toReal ^ 2 + 1 / 2 * dist u₀ V ^ 2) / (T ^ 2 / 2) =
      (metricSlope φ V).toReal ^ 2 + dist u₀ V ^ 2 / T ^ 2 := by field_simp [hT2.ne']
  rwa [hL, hR] at hdiv

/-- **AGS Corollary 4.0.6, asymptotic convergence under compact sublevels:** if `u` is an `EVI_0`
solution starting at `u₀`, `uBar ∈ dom φ` is a minimum point of `φ`, and the sublevel
`{x | φ x ≤ c}` is compact for some `c ≥ φ(uBar) + d²(u₀, uBar) / 2` (in particular, if all
sublevels of `φ` are compact), then `u(t)` converges as `t → ∞` to a minimum point `u_∞` of `φ`. -/
theorem IsEVISolution.tendsto_minimizer_of_compact_sublevel (hnb : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hu : IsEVISolution φ 0 u) {u₀ : X} (h0 : StartsAt u u₀)
    {uBar : X} (huBar : uBar ∈ dom φ) (hmin : ∀ x : X, φ uBar ≤ φ x)
    {c : EReal} (hc : (((φ uBar).toReal + dist u₀ uBar ^ 2 / 2 : ℝ) : EReal) ≤ c)
    (hcomp : IsCompact {x : X | φ x ≤ c}) :
    ∃ uInf ∈ dom φ, (∀ x : X, φ uInf ≤ φ x) ∧ Tendsto u atTop (𝓝 uInf) := by
  let seq : ℕ → X := fun n => u ((n + 1 : ℕ) : ℝ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ {x : X | φ x ≤ c} := by
    intro n
    have ht : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have ht1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hen := IsEVISolution.energy_sub_minimizer_le hnb hlsc hu h0 huBar ht
    have hdiv_le : dist u₀ uBar ^ 2 / (2 * ((n + 1 : ℕ) : ℝ)) ≤ dist u₀ uBar ^ 2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    have hreal : (φ (seq n)).toReal ≤ (φ uBar).toReal + dist u₀ uBar ^ 2 / 2 := by
      dsimp only [seq]; linarith
    have hdom_n : seq n ∈ dom φ := hu.mem_dom _ ht
    show φ (seq n) ≤ c
    calc φ (seq n) = ((φ (seq n)).toReal : EReal) :=
          (EReal.coe_toReal (mem_dom.1 hdom_n).ne (hnb _)).symm
      _ ≤ (((φ uBar).toReal + dist u₀ uBar ^ 2 / 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hreal
      _ ≤ c := hc
  obtain ⟨uInf, -, k, hk_mono, hk_lim⟩ := hcomp.tendsto_subseq hseq_mem
  have hk_top : Tendsto (fun n : ℕ => ((k n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((tendsto_add_atTop_nat 1).comp hk_mono.tendsto_atTop)
  -- Show `φ uInf ≤ φ uBar` using lower semicontinuity and `φ(u(t)) → φ(uBar)`.
  have hφ_le_uBar : φ uInf ≤ φ uBar := by
    rw [← EReal.coe_toReal (mem_dom.1 huBar).ne (hnb uBar)]
    have hle_eps : ∀ ε : ℝ, 0 < ε → φ uInf ≤ (((φ uBar).toReal + ε : ℝ) : EReal) := by
      intro ε hε
      have hclosed : IsClosed {x : X | φ x ≤ (((φ uBar).toReal + ε : ℝ) : EReal)} :=
        hlsc.isClosed_preimage _
      have hev : ∀ᶠ n in atTop, seq (k n) ∈ {x : X | φ x ≤ (((φ uBar).toReal + ε : ℝ) : EReal)} := by
        have hsmall : ∀ᶠ n in atTop, dist u₀ uBar ^ 2 / (2 * ε) < ((k n + 1 : ℕ) : ℝ) :=
          hk_top.eventually_gt_atTop _
        filter_upwards [hsmall] with n hn
        have ht : (0 : ℝ) < ((k n + 1 : ℕ) : ℝ) := by positivity
        have hen := IsEVISolution.energy_sub_minimizer_le hnb hlsc hu h0 huBar ht
        have hquot : dist u₀ uBar ^ 2 / (2 * ((k n + 1 : ℕ) : ℝ)) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).1 hn
          linarith
        have hdom_n : seq (k n) ∈ dom φ := hu.mem_dom _ ht
        show φ (seq (k n)) ≤ (((φ uBar).toReal + ε : ℝ) : EReal)
        rw [← EReal.coe_toReal (mem_dom.1 hdom_n).ne (hnb _), EReal.coe_le_coe_iff]
        dsimp only [seq] at hen ⊢
        linarith
      exact hclosed.mem_of_tendsto hk_lim hev
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hr_gt : (φ uBar).toReal < r := EReal.coe_lt_coe_iff.1 hr1
    have hbad := hle_eps (r - (φ uBar).toReal) (by linarith)
    have hrew : (φ uBar).toReal + (r - (φ uBar).toReal) = r := by ring
    rw [hrew] at hbad
    exact not_lt_of_ge hbad hr2
  have huInf_dom : uInf ∈ dom φ := lt_of_le_of_lt hφ_le_uBar (mem_dom.1 huBar)
  have huInf_min : ∀ x : X, φ uInf ≤ φ x := fun x => hφ_le_uBar.trans (hmin x)
  refine ⟨uInf, huInf_dom, huInf_min, ?_⟩
  -- Apply distance monotonicity to the limit minimizer `uInf`.
  have hanti := IsEVISolution.antitoneOn_dist_minimizer hnb hu huInf_dom huInf_min
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hk_lim) ε hε
  refine ⟨((k N + 1 : ℕ) : ℝ), fun t ht => ?_⟩
  have htN_pos : (0 : ℝ) < ((k N + 1 : ℕ) : ℝ) := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le htN_pos ht
  exact (hanti htN_pos ht_pos ht).trans_lt (hN N le_rfl)

end Asymptotics

end GradientFlows
