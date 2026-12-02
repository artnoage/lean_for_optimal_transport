module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.WeakLpCompactness

/-!
# Weak lower semicontinuity of `∫ A^p`

Used in AGS (3.4.1): if `v_n ⇀ A` weakly in `L^p(μ)` (tested against every continuous linear
functional), `v_n, A ≥ 0` and `p > 1`, then for every measurable `S`,
`∫_S A^p ≤ liminf ∫_S v_n^p`.

* `GradientFlows.tendsto_integral_mul_of_weak` — weak convergence tested against `w ∈ L^q`.
* `GradientFlows.lintegral_rpow_le_liminf_of_weak` — the lower semicontinuity, by testing against
  `w = 1_S A^{p-1}` and Hölder's inequality.
* `GradientFlows.TendstoWeakLpLoc.lintegral_rpow_le_liminf` — the same for codex's local weak
  convergence on `[0, T]`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Weak convergence in `L^p` tested against a function `w ∈ L^q`. -/
theorem tendsto_integral_mul_of_weak {p q : ℝ} (hpq : p.HolderConjugate q)
    [Fact (1 ≤ ENNReal.ofReal p)] {v : ℕ → α → ℝ} {A : α → ℝ}
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal p) μ) (hA : MemLp A (ENNReal.ofReal p) μ)
    (hw : ∀ F : StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ),
      Tendsto (fun n => F ((hv n).toLp (v n))) atTop (𝓝 (F (hA.toLp A))))
    {w : α → ℝ} (hwq : MemLp w (ENNReal.ofReal q) μ) :
    Tendsto (fun n => ∫ x, v n x * w x ∂μ) atTop (𝓝 (∫ x, A x * w x ∂μ)) := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := hpq.ennrealOfReal
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.HolderConjugate.one_le _ (ENNReal.ofReal p)⟩
  have h := hw (((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal p)
    (ENNReal.ofReal q)).flip (hwq.toLp w))
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
    ContinuousLinearMap.mul_apply'] at h
  have e : ∀ {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ),
      ∫ x, hf.toLp f x * hwq.toLp w x ∂μ = ∫ x, f x * w x ∂μ := fun hf => by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hwq.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  simpa only [e] using h

/-- **Weak lower semicontinuity of `∫_S A^p`**: if `v_n ⇀ A` weakly in `L^p(μ)`, with `v_n, A ≥ 0`
and `p > 1`, then `∫_S A^p ≤ liminf ∫_S v_n^p` for every measurable `S`. -/
theorem lintegral_rpow_le_liminf_of_weak {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {v : ℕ → α → ℝ} {A : α → ℝ}
    (hv : ∀ n, MemLp (v n) (ENNReal.ofReal p) μ) (hA : MemLp A (ENNReal.ofReal p) μ)
    (hw : ∀ F : StrongDual ℝ (Lp ℝ (ENNReal.ofReal p) μ),
      Tendsto (fun n => F ((hv n).toLp (v n))) atTop (𝓝 (F (hA.toLp A))))
    (hvnn : ∀ n x, 0 ≤ v n x) (hAnn : ∀ x, 0 ≤ A x) {S : Set α} (hS : MeasurableSet S) :
    ∫⁻ x in S, ENNReal.ofReal (A x ^ p) ∂μ ≤
      liminf (fun n => ∫⁻ x in S, ENNReal.ofReal (v n x ^ p) ∂μ) atTop := by
  set q := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  -- integrability of the `p`-th powers
  have hint : ∀ {f : α → ℝ}, MemLp f (ENNReal.ofReal p) μ → (∀ x, 0 ≤ f x) →
      IntegrableOn (fun x => f x ^ p) S μ := fun {f} hf hf0 => by
    have := hf.integrable_norm_rpow hpne ENNReal.ofReal_ne_top
    rw [hpr] at this
    exact (this.congr (Eventually.of_forall fun x => by
      simp [Real.norm_of_nonneg (hf0 x)])).integrableOn
  have hlin : ∀ {f : α → ℝ}, MemLp f (ENNReal.ofReal p) μ → (∀ x, 0 ≤ f x) →
      ∫⁻ x in S, ENNReal.ofReal (f x ^ p) ∂μ = ENNReal.ofReal (∫ x in S, f x ^ p ∂μ) :=
    fun hf hf0 => (ofReal_integral_eq_lintegral_ofReal (hint hf hf0)
      (Eventually.of_forall fun x => Real.rpow_nonneg (hf0 x) _)).symm
  rw [hlin hA hAnn]
  simp_rw [hlin (hv _) (hvnn _)]
  set J := ∫ x in S, A x ^ p ∂μ with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hS fun x _ => Real.rpow_nonneg (hAnn x) _
  rcases hJ0.eq_or_lt with hJz | hJpos
  · rw [← hJz, ENNReal.ofReal_zero]; exact bot_le
  -- the test function `w = 1_S A^{p-1}`
  set w : α → ℝ := S.indicator fun x => A x ^ (p - 1) with hwdef
  have hqp : ENNReal.ofReal p / ENNReal.ofReal (p - 1) = ENNReal.ofReal q := by
    rw [hq, Real.conjExponent, ENNReal.ofReal_div_of_pos (by linarith)]
  have hpw : (ENNReal.ofReal (p - 1)).toReal = p - 1 := ENNReal.toReal_ofReal (by linarith)
  have hApow : MemLp (fun x => A x ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have := hA.norm_rpow_div (ENNReal.ofReal (p - 1))
    rw [hqp, hpw] at this
    exact this.congr_norm (by
      exact (hA.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp [Real.norm_of_nonneg (hAnn x),
        Real.norm_of_nonneg (Real.rpow_nonneg (hAnn x) _)])
  have hwq : MemLp w (ENNReal.ofReal q) μ := hApow.indicator hS.nullMeasurableSet
  have hconv := tendsto_integral_mul_of_weak hpq hv hA hw hwq
  have hmulpow : ∀ x, A x * A x ^ (p - 1) = A x ^ p := fun x => by
    rw [← Real.rpow_one_add' (hAnn x) (by linarith)]; ring_nf
  have hlimit : ∫ x, A x * w x ∂μ = J := by
    simp_rw [hwdef, ← indicator_mul_right]
    rw [integral_indicator hS]
    exact setIntegral_congr_fun hS fun x _ => hmulpow x
  rw [hlimit] at hconv
  -- Hölder: `∫ v_n w ≤ (∫_S v_n^p)^{1/p} J^{1/q}`
  have hpowq : ∀ x, (A x ^ (p - 1)) ^ q = A x ^ p := fun x => by
    rw [← Real.rpow_mul (hAnn x), hq, Real.conjExponent]
    congr 1; field_simp [show p - 1 ≠ 0 by linarith]
  have hhold : ∀ n, ∫ x, v n x * w x ∂μ ≤ (∫ x in S, v n x ^ p ∂μ) ^ (1 / p) * J ^ (1 / q) := by
    intro n
    simp_rw [hwdef, ← indicator_mul_right]
    rw [integral_indicator hS]
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S) hpq
      (Eventually.of_forall fun x => hvnn n x)
      (Eventually.of_forall fun x => Real.rpow_nonneg (hAnn x) _) ((hv n).restrict S)
      (hApow.restrict S)
    simp_rw [hpowq] at this
    exact this
  -- conclusion
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hcfin : c ≠ ⊤ := ne_top_of_lt hc
  set b := c.toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbJ : b < J := by
    have := (ENNReal.toReal_lt_toReal hcfin ENNReal.ofReal_ne_top).2 hc
    rwa [ENNReal.toReal_ofReal hJ0] at this
  have hJq : 0 < J ^ (1 / q) := Real.rpow_pos_of_pos hJpos _
  have hkey : b ^ (1 / p) * J ^ (1 / q) < J := by
    have h1 : b ^ (1 / p) < J ^ (1 / p) := Real.rpow_lt_rpow hb0 hbJ (by positivity)
    have h2 : J ^ (1 / p) * J ^ (1 / q) = J := by
      rw [← Real.rpow_add hJpos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    calc b ^ (1 / p) * J ^ (1 / q) < J ^ (1 / p) * J ^ (1 / q) :=
          mul_lt_mul_of_pos_right h1 hJq
      _ = J := h2
  have hev : ∀ᶠ n in atTop, b ≤ ∫ x in S, v n x ^ p ∂μ := by
    filter_upwards [hconv.eventually (Ioi_mem_nhds hkey)] with n hn
    have h3 := lt_of_lt_of_le (mem_Ioi.1 hn) (hhold n)
    have h4 : b ^ (1 / p) < (∫ x in S, v n x ^ p ∂μ) ^ (1 / p) :=
      lt_of_mul_lt_mul_right h3 hJq.le
    have hI0 : 0 ≤ ∫ x in S, v n x ^ p ∂μ :=
      setIntegral_nonneg hS fun x _ => Real.rpow_nonneg (hvnn n x) _
    exact ((Real.rpow_lt_rpow_iff hb0 hI0 (by positivity)).1 h4).le
  rw [← ENNReal.ofReal_toReal hcfin]
  exact le_liminf_of_le (by isBoundedDefault)
    (hev.mono fun n hn => ENNReal.ofReal_le_ofReal hn)

/-- **Weak lower semicontinuity for local weak convergence**: under `TendstoWeakLpLoc`,
`∫_S A^p ≤ liminf ∫_S v_n^p` for every measurable `S ⊆ [0, T]`. -/
theorem TendstoWeakLpLoc.lintegral_rpow_le_liminf {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {v : ℕ → ℝ → ℝ} {A : ℝ → ℝ}
    (h : TendstoWeakLpLoc (ENNReal.ofReal p) v A) (hvnn : ∀ n x, 0 ≤ v n x)
    (hAnn : ∀ x, 0 ≤ A x) {T : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hST : S ⊆ Icc 0 T) :
    ∫⁻ x in S, ENNReal.ofReal (A x ^ p) ≤
      liminf (fun n => ∫⁻ x in S, ENNReal.ofReal (v n x ^ p)) atTop := by
  have := lintegral_rpow_le_liminf_of_weak (μ := volume.restrict (Icc 0 T)) hp (h.seq_memLp T)
    (h.limit_memLp T) (h.tendsto T) hvnn hAnn hS
  simpa only [Measure.restrict_restrict hS, inter_eq_left.2 hST] using this

end GradientFlows
