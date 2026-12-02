module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.UpperGradients
public import GradientFlows.Ch1.Reparametrization

/-!
# AGS Section 1.3: curves of maximal slope

* `IsCurveOfMaximalSlope p φ g u I` : **Definition 1.3.2** — `u` is a `p`-curve of maximal slope
  for `φ` with respect to the upper gradient `g` on the interval `I`.
* `IsCurveOfMaximalSlope.ae_eq` : **Remark 1.3.3, (1.3.14)** — for a weak upper gradient,
  `|u'|^p = g(u)^q = -ϕ'` a.e.

## Representation

`p > 1` is real and `q = p / (p - 1)` is `Real.conjExponent p`. "Locally absolutely continuous on
`I`" is `IsACp 1 u (Icc s t)` for all `s, t ∈ I`. Inequality (1.3.13) is stated in `[0, ∞]`:
`|u'|^p / p + g(u)^q / q ≤ (-ϕ')⁺`. This is the book's inequality: its right-hand side is
`-∞` when `|u'|(t)` or `g(u(t))` is infinite, and the form in `[0, ∞]` excludes exactly that.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- **AGS Definition 1.3.2 (Curves of maximal slope).** `u` is a `p`-curve of maximal slope for
`φ` with respect to its upper gradient `g` on the interval `I` if `u` is locally absolutely
continuous on `I` and `φ ∘ u` agrees a.e. on `I` with a non-increasing `ϕ` such that
`ϕ'(t) ≤ -|u'|^p(t)/p - g(u(t))^q/q` for a.e. `t ∈ I`, `q = p/(p-1)`. -/
def IsCurveOfMaximalSlope (p : ℝ) (φ : X → EReal) (g : X → ℝ≥0∞) (u : ℝ → X) (I : Set ℝ) :
    Prop :=
  (∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → IsACp 1 u (Icc s t)) ∧
  ∃ ϕ : ℝ → ℝ, AntitoneOn ϕ I ∧ (∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal)) ∧
    ∀ᵐ t, t ∈ I → metricDeriv u t ^ p / ENNReal.ofReal p +
      g (u t) ^ p.conjExponent / ENNReal.ofReal p.conjExponent ≤ ENNReal.ofReal (-deriv ϕ t)

/-- `AC^p` on `I` restricts to subsets of `I`. -/
theorem IsACp.mono {p : ℝ≥0∞} {v : ℝ → X} {I J : Set ℝ} (hv : IsACp p v I) (hJI : J ⊆ I) :
    IsACp p v J := by
  obtain ⟨m, hm, h⟩ := hv
  exact ⟨m, hm.mono_measure (Measure.restrict_mono hJI le_rfl),
    fun s hs t ht hst => h (hJI hs) (hJI ht) hst⟩

/-- An antitone function on `[s, t]` has bounded variation there. -/
theorem _root_.AntitoneOn.boundedVariationOn_Icc {ϕ : ℝ → ℝ} {s t : ℝ}
    (hϕ : AntitoneOn ϕ (Icc s t)) : BoundedVariationOn ϕ (Icc s t) := by
  have hneg : MonotoneOn (fun x => -ϕ x) (Icc s t) := fun x hx y hy hxy => neg_le_neg (hϕ hx hy hxy)
  rcases le_or_gt s t with hst | hst
  · have h := hneg.eVariationOn_eq (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    rw [inter_self] at h
    refine ne_top_of_le_ne_top (h ▸ ENNReal.ofReal_ne_top) ?_
    exact eVariationOn_le_of_edist_le fun x _ y _ => by rw [edist_neg_neg]
  · rw [Icc_eq_empty (not_le.2 hst)]
    exact BoundedVariationOn.of_subsingleton subsingleton_empty

/-- **AGS Remark 1.3.3, (1.3.14).** Let `I` be an open interval, `p > 1`, `q = p/(p-1)`, `g` a weak
upper gradient of `φ`, `u` locally absolutely continuous on `I`, and `ϕ` non-increasing on `I`,
equal a.e. to `φ ∘ u`, with `|u'|^p/p + g(u)^q/q ≤ -ϕ'` a.e. Then a.e. on `I`
`|u'|^p = g(u)^q = -ϕ'`. -/
theorem ae_eq_of_maximalSlope {p : ℝ} {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X} {I : Set ℝ}
    (hIo : IsOpen I) (hI : I.OrdConnected) (hp : 1 < p) (hg : IsWeakUpperGradient φ g)
    (hu : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → IsACp 1 u (Icc s t))
    {ϕ : ℝ → ℝ} (hϕ : AntitoneOn ϕ I) (hϕu : ∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal))
    (hineq : ∀ᵐ t, t ∈ I → metricDeriv u t ^ p / ENNReal.ofReal p +
      g (u t) ^ p.conjExponent / ENNReal.ofReal p.conjExponent ≤ ENNReal.ofReal (-deriv ϕ t)) :
    ∀ᵐ t, t ∈ I → metricDeriv u t ^ p = g (u t) ^ p.conjExponent ∧
      metricDeriv u t ^ p = ENNReal.ofReal (-deriv ϕ t) := by
  set q := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  -- the pointwise argument, at points where the weak upper gradient inequality is available
  have key : ∀ t, (metricDeriv u t ^ p / ENNReal.ofReal p + g (u t) ^ q / ENNReal.ofReal q ≤
      ENNReal.ofReal (-deriv ϕ t)) → (g (u t) < ⊤ →
      ENNReal.ofReal |deriv ϕ t| ≤ g (u t) * metricDeriv u t) →
      metricDeriv u t ^ p = g (u t) ^ q ∧ metricDeriv u t ^ p = ENNReal.ofReal (-deriv ϕ t) := by
    intro t h1 h2
    set A := metricDeriv u t
    set B := g (u t)
    have hX : ENNReal.ofReal (-deriv ϕ t) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hAp : A ^ p ≠ ⊤ := by
      intro h
      have : A ^ p / ENNReal.ofReal p = ⊤ := by
        rw [h]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
      exact hX (top_le_iff.1 (this ▸ le_self_add.trans h1))
    have hBq : B ^ q ≠ ⊤ := by
      intro h
      have : B ^ q / ENNReal.ofReal q = ⊤ := by
        rw [h]; exact ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
      exact hX (top_le_iff.1 (this ▸ le_add_self.trans h1))
    have hA : A ≠ ⊤ := fun h => hAp (by rw [h]; exact ENNReal.top_rpow_of_pos hp0)
    have hB : B ≠ ⊤ := fun h => hBq (by rw [h]; exact ENNReal.top_rpow_of_pos hq0)
    have hY := ENNReal.young_inequality A B hpq
    have h2 := h2 (lt_top_iff_ne_top.2 hB)
    have h3 : ENNReal.ofReal (-deriv ϕ t) ≤ ENNReal.ofReal |deriv ϕ t| :=
      ENNReal.ofReal_le_ofReal (neg_le_abs _)
    have hAB : A * B = A ^ p / ENNReal.ofReal p + B ^ q / ENNReal.ofReal q :=
      le_antisymm hY (h1.trans (h3.trans (h2.trans_eq (mul_comm _ _))))
    have hX' : A ^ p / ENNReal.ofReal p + B ^ q / ENNReal.ofReal q =
        ENNReal.ofReal (-deriv ϕ t) :=
      le_antisymm h1 (h3.trans (h2.trans (by rw [mul_comm, hAB])))
    have hApBq : A ^ p = B ^ q := by
      rcases (ENNReal.young_inequality_eq_iff A B hpq).1 hAB with h | h | h
      · exact absurd h.1 hA
      · exact absurd h.2 hB
      · exact h
    refine ⟨hApBq, ?_⟩
    rw [← hX', ← hApBq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← add_mul,
      ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp0.le) (inv_nonneg.2 hq0.le), hpq.inv_add_inv_eq_one,
      ENNReal.ofReal_one, one_mul]
  -- the weak upper gradient on every interval with rational endpoints in `I`
  have hloc : ∀ r : ℚ × ℚ, ∀ᵐ t, (r.1 : ℝ) ∈ I → (r.2 : ℝ) ∈ I → t ∈ Ioo (r.1 : ℝ) r.2 →
      g (u t) < ⊤ → ENNReal.ofReal |deriv ϕ t| ≤ g (u t) * metricDeriv u t := by
    rintro ⟨a, b⟩
    by_cases hab : (a : ℝ) ∈ I ∧ (b : ℝ) ∈ I
    swap
    · exact Eventually.of_forall fun t ha hb => absurd ⟨ha, hb⟩ hab
    obtain ⟨ha, hb⟩ := hab
    have hsub : Icc (a : ℝ) b ⊆ I := hI.out ha hb
    have hJ : Ioo (a : ℝ) b ⊆ Icc (a : ℝ) b := Ioo_subset_Icc_self
    have huJ : IsACp 1 u (Ioo (a : ℝ) b) := (hu ha hb).mono hJ
    have hϕJ : BoundedVariationOn ϕ (Ioo (a : ℝ) b) :=
      ((hϕ.mono hsub).boundedVariationOn_Icc).mono hJ
    have hϕuJ : ∀ᵐ t, t ∈ Ioo (a : ℝ) b → φ (u t) = (ϕ t : EReal) := by
      filter_upwards [hϕu] with t ht htJ using ht (hsub (hJ htJ))
    have hint : ∫⁻ r in Ioo (a : ℝ) b, g (u r) * metricDeriv u r < ⊤ := by
      rcases le_or_gt (a : ℝ) b with hle | hlt
      swap
      · rw [Ioo_eq_empty (not_lt.2 hlt.le)]; simp
      have hmono : MonotoneOn (fun x => -ϕ x) (uIcc (a : ℝ) b) := by
        rw [uIcc_of_le hle]
        exact fun x hx y hy hxy => neg_le_neg (hϕ (hsub hx) (hsub hy) hxy)
      have hdi : IntegrableOn (fun x => -deriv ϕ x) (Ioo (a : ℝ) b) volume := by
        have := (hmono.intervalIntegrable_deriv).1
        have hd : deriv (fun x => -ϕ x) = fun x => -deriv ϕ x := funext fun x => deriv.neg
        rw [hd] at this
        exact this.mono_set Ioo_subset_Ioc_self
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hdi.lintegral_lt_top
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hineq] with t ht htJ
      rw [mul_comm]
      exact (ENNReal.young_inequality _ _ hpq).trans (ht (hsub (hJ htJ)))
    filter_upwards [hg isOpen_Ioo ordConnected_Ioo huJ hint hϕJ hϕuJ] with t ht _ _ htJ hgt
    exact ht htJ hgt
  rw [← ae_all_iff] at hloc
  filter_upwards [hloc, hineq] with t hloct hineqt htI
  refine key t (hineqt htI) fun hgt => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo t htI
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  have hmem : ∀ x : ℝ, t - ε < x → x < t + ε → x ∈ I := fun x h1 h2 =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  exact hloct (a, b) (hmem _ ha1 (by linarith)) (hmem _ (by linarith) hb2) ⟨ha2, hb1⟩ hgt

/-- **AGS Remark 1.3.3, (1.3.14)**, for a curve of maximal slope as in Definition 1.3.2. -/
theorem IsCurveOfMaximalSlope.ae_eq {p : ℝ} {φ : X → EReal} {g : X → ℝ≥0∞} {u : ℝ → X}
    {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected) (hp : 1 < p)
    (hg : IsWeakUpperGradient φ g) (hu : IsCurveOfMaximalSlope p φ g u I) :
    ∃ ϕ : ℝ → ℝ, AntitoneOn ϕ I ∧ (∀ᵐ t, t ∈ I → φ (u t) = (ϕ t : EReal)) ∧
      ∀ᵐ t, t ∈ I → metricDeriv u t ^ p = g (u t) ^ p.conjExponent ∧
        metricDeriv u t ^ p = ENNReal.ofReal (-deriv ϕ t) := by
  obtain ⟨hac, ϕ, hϕ, hϕu, hineq⟩ := hu
  exact ⟨ϕ, hϕ, hϕu, ae_eq_of_maximalSlope hIo hI hp hg hac hϕ hϕu hineq⟩

/-! ### The energy identity (1.3.15) -/

/-- The derivative of a non-increasing function is `≤ 0` at interior points. -/
theorem _root_.AntitoneOn.deriv_nonpos {ϕ : ℝ → ℝ} {S : Set ℝ} (hϕ : AntitoneOn ϕ S) {t : ℝ}
    (ht : t ∈ interior S) : deriv ϕ t ≤ 0 := by
  by_cases hd : DifferentiableAt ℝ ϕ t
  · refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 ht)] with s hs hsS
    have htS := interior_subset ht
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hs with h | h
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hϕ hsS htS h.le)) (sub_nonpos.2 h.le)
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hϕ htS hsS h.le)) (sub_nonneg.2 h.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- For `ϕ` non-increasing on `[a, b]`: `∫_a^b (-ϕ')⁺ ≤ ϕ(a) - ϕ(b)`. -/
theorem _root_.AntitoneOn.lintegral_neg_deriv_le {ϕ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hϕ : AntitoneOn ϕ (Icc a b)) :
    ∫⁻ r in Ioc a b, ENNReal.ofReal (-deriv ϕ r) ≤ ENNReal.ofReal (ϕ a - ϕ b) := by
  have hmono : MonotoneOn (fun x => -ϕ x) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact fun x hx y hy hxy => neg_le_neg (hϕ hx hy hxy)
  have hd : deriv (fun x => -ϕ x) = fun x => -deriv ϕ x := funext fun x => deriv.neg
  have hint := hmono.intervalIntegrable_deriv
  have hmem := hmono.intervalIntegral_deriv_mem_uIcc
  rw [hd] at hint hmem
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun x => -deriv ϕ x := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hb] with x hxb hx
    have : x ∈ interior (Icc a b) := by
      rw [interior_Icc]; exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
    simpa using hϕ.deriv_nonpos this
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hab]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : 0 ≤ -ϕ b - -ϕ a := by
    have := hϕ (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab; linarith
  have := (uIcc_of_le hc ▸ hmem).2
  linarith

/-- A property holding a.e. holds at points arbitrarily close to `r` on the left. -/
theorem frequently_nhdsLT_of_ae {P : ℝ → Prop} (h : ∀ᵐ x, P x) (r : ℝ) : ∃ᶠ x in 𝓝[<] r, P x := by
  intro hev
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  have : volume (Ioo l r) = 0 := measure_mono_null hsub (ae_iff.1 h)
  rw [Real.volume_Ioo] at this
  exact absurd this (by simpa using hl)

/-- A property holding a.e. holds at points arbitrarily close to `r` on the right. -/
theorem frequently_nhdsGT_of_ae {P : ℝ → Prop} (h : ∀ᵐ x, P x) (r : ℝ) : ∃ᶠ x in 𝓝[>] r, P x := by
  intro hev
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have : volume (Ioo r u) = 0 := measure_mono_null hsub (ae_iff.1 h)
  rw [Real.volume_Ioo] at this
  exact absurd this (by simpa using hu)

/-- **AGS Remark 1.3.3, (1.3.15): the energy identity.** Let `I` be an open interval, `p > 1`,
`g` a strong upper gradient of `φ` (with `φ > -∞`), and `u` a `p`-curve of maximal slope for `φ`
with respect to `g` on `I`. Then `φ ∘ u` is finite on `I` and absolutely continuous on every
`[s, t] ⊆ I`, and `∫_s^t (|u'|^p/p + g(u)^q/q) = φ(u(s)) - φ(u(t))`. -/
theorem IsCurveOfMaximalSlope.energy_identity {p : ℝ} {φ : X → EReal} {g : X → ℝ≥0∞}
    {u : ℝ → X} {I : Set ℝ} (hIo : IsOpen I) (hI : I.OrdConnected) (hp : 1 < p)
    (hnb : NeverBot φ) (hg : IsStrongUpperGradient φ g) (hu : IsCurveOfMaximalSlope p φ g u I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    u s ∈ dom φ ∧ u t ∈ dom φ ∧ IsACp 1 (fun r => (φ (u r)).toReal) (Icc s t) ∧
      ∫⁻ r in Ioc s t, (metricDeriv u r ^ p / ENNReal.ofReal p +
        g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) =
        ENNReal.ofReal ((φ (u s)).toReal - (φ (u t)).toReal) := by
  obtain ⟨hac, ϕ, hϕ, hϕu, hineq⟩ := hu
  set q := p.conjExponent with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  -- an open interval `J = (a, b)` with `[s, t] ⊆ J` and `[a, b] ⊆ I`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo s hs
  obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 hIo t ht
  obtain ⟨a, ha_def⟩ : ∃ a, a = s - ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = t + ε' / 2 := ⟨_, rfl⟩
  have ha : a ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hb : b ∈ I := hball' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hab : a < b := by linarith
  have hsubI : Icc a b ⊆ I := hI.out ha hb
  set J := Ioo a b with hJ
  have hJI : J ⊆ I := Ioo_subset_Icc_self.trans hsubI
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have htJ : t ∈ J := ⟨by linarith, by linarith⟩
  have huJ : IsACp 1 u J := (hac ha hb).mono Ioo_subset_Icc_self
  -- finite energy on `J`
  have hϕab : AntitoneOn ϕ (Icc a b) := hϕ.mono hsubI
  have hint : ∫⁻ r in J, g (u r) * metricDeriv u r < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (hϕab.lintegral_neg_deriv_le hab.le)
      ENNReal.ofReal_lt_top)
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set Ioo_subset_Ioc_self)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hineq] with r hr hrJ
    rw [mul_comm]
    exact (ENNReal.young_inequality _ _ hpq).trans (hr (hJI hrJ))
  -- a point of `J` where `φ ∘ u` is finite
  have hϕuJ : ∀ᵐ r ∂volume.restrict J, φ (u r) = (ϕ r : EReal) :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (by filter_upwards [hϕu] with r hr hrJ using hr (hJI hrJ))
  have : (ae (volume.restrict J)).NeBot := by
    rw [ae_restrict_neBot, hJ, Real.volume_Ioo]; simpa using hab
  obtain ⟨t₀, ht₀⟩ := (hϕuJ.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hdom₀ : u t₀ ∈ dom φ := by
    show φ (u t₀) < ⊤; rw [ht₀.1]; exact EReal.coe_lt_top _
  have hdom : ∀ r ∈ J, u r ∈ dom φ := fun r hr =>
    hg.mem_dom_of_lintegral_lt_top hnb isOpen_Ioo ordConnected_Ioo huJ hint ht₀.2 hdom₀ hr
  have hACJ := (hg.isACp_comp hnb isOpen_Ioo ordConnected_Ioo huJ hint ht₀.2 hdom₀).1
  set f : ℝ → ℝ := fun r => (φ (u r)).toReal with hf
  have hfcont : ContinuousOn f J := hACJ.continuousOn ordConnected_Ioo le_rfl
  -- `φ ∘ u = ϕ` everywhere on `J`
  have hfϕ_ae : ∀ᵐ x, x ∈ J → f x = ϕ x := by
    filter_upwards [hϕu] with x hx hxJ
    simp [hf, hx (hJI hxJ)]
  have hfϕ : ∀ r ∈ J, f r = ϕ r := by
    intro r hr
    have hJn : J ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hT : Tendsto f (𝓝 r) (𝓝 (f r)) := (hfcont.continuousAt hJn).tendsto
    refine le_antisymm ?_ ?_
    · show f r ∈ Iic (ϕ r)
      refine isClosed_Iic.mem_of_frequently_of_tendsto (b := 𝓝[>] r) ?_
        (hT.mono_left nhdsWithin_le_nhds)
      refine ((frequently_nhdsGT_of_ae hfϕ_ae r).and_eventually
        (Filter.inter_mem (nhdsWithin_le_nhds hJn) self_mem_nhdsWithin)).mono ?_
      rintro x ⟨hx, hxJ, hxr⟩
      rw [mem_Iic, hx hxJ]
      exact hϕ (hJI hr) (hJI hxJ) (le_of_lt hxr)
    · show f r ∈ Ici (ϕ r)
      refine isClosed_Ici.mem_of_frequently_of_tendsto (b := 𝓝[<] r) ?_
        (hT.mono_left nhdsWithin_le_nhds)
      refine ((frequently_nhdsLT_of_ae hfϕ_ae r).and_eventually
        (Filter.inter_mem (nhdsWithin_le_nhds hJn) self_mem_nhdsWithin)).mono ?_
      rintro x ⟨hx, hxJ, hxr⟩
      rw [mem_Ici, hx hxJ]
      exact hϕ (hJI hxJ) (hJI hr) (le_of_lt hxr)
  refine ⟨hdom s hsJ, hdom t htJ, hACJ.mono ?_, le_antisymm ?_ ?_⟩
  · exact Icc_subset_Ioo hsJ.1 htJ.2
  · -- lower bound for the energy drop: (1.3.13) and `∫ -ϕ' ≤ ϕ(s) - ϕ(t)`
    calc ∫⁻ r in Ioc s t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          g (u r) ^ q / ENNReal.ofReal q)
        ≤ ∫⁻ r in Ioc s t, ENNReal.ofReal (-deriv ϕ r) := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hineq] with r hr hrst
          exact hr (hI.out hs ht (Ioc_subset_Icc_self hrst))
      _ ≤ ENNReal.ofReal (ϕ s - ϕ t) := (hϕ.mono (hI.out hs ht)).lintegral_neg_deriv_le hst
      _ = ENNReal.ofReal (f s - f t) := by rw [hfϕ s hsJ, hfϕ t htJ]
  · -- upper bound: the strong upper gradient and Young's inequality
    calc ENNReal.ofReal (f s - f t) ≤ ENNReal.ofReal |f t - f s| :=
          ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm]; exact le_abs_self _)
      _ ≤ ∫⁻ r in Ioc s t, g (u r) * metricDeriv u r :=
          hg.abs_sub_le hnb isOpen_Ioo ordConnected_Ioo huJ hsJ htJ hst (hdom s hsJ) (hdom t htJ)
      _ ≤ _ := lintegral_mono fun r => by
          rw [mul_comm]; exact ENNReal.young_inequality _ _ hpq

end GradientFlows
