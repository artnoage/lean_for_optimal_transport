module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapters 2 & 3.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch2.SlopeDuality
public import GradientFlows.Ch2.APriori
public import GradientFlows.Ch2.Helly

/-!
# AGS Theorem 2.4.15 & Remarks 2.4.16–2.4.17: Regularising effect for convex gradient flows

Formalises the regularising effect and right-derivative equation for `λ`-convex functionals
satisfying Assumption 2.4.5 (and the general `1 < p`, `λ = 0` case of Remark 2.4.17):

* `GradientFlows.antitone_metricSlope_discrete_of_zero` — discrete slope monotonicity along
  `p`-discrete solutions for `λ = 0` and any `1 < p` (from (3.1.28)).
* `GradientFlows.rightLimitAntitone` — right-continuous regularisation `G_r(t) = ⨆ s > t, G s`
  of an antitone `ℝ≥0∞`-valued function, with right-continuity, a.e. equality, and lsc dominance.
* `GradientFlows.exists_antitone_ae_eq_of_discrete_approx` and
  `GradientFlows.exists_antitone_ae_eq_of_discrete_approx_p` — Helly-selection + Fatou bridge from
  discrete solutions (`AGS-3.4.1`, `AGS-3.3.3`) to an antitone a.e. representative of
  `t ↦ e^{λ t} |∂φ|(u(t))` (resp. `t ↦ |∂φ|(u(t))` for `1 < p`, `λ = 0`).
* `GradientFlows.convex_regularity_of_monotone_slope` — **AGS Theorem 2.4.15 (i)–(iii)** and
  **Remark 2.4.16** (`p = 2`, all `λ ∈ ℝ`): local Lipschitzness, `u(t) ∈ D(|∂φ|)`, monotonicity and
  right-continuity of `t ↦ e^{λ t} |∂φ|(u(t))`, convexity of `t ↦ e^{2 min(λ, 0) t} (φ(u(t)) - φ̄)`
  (corrected per Erratum on Theorem 2.4.15(ii): subtracting `φ̄ ≤ inf φ ∘ u` is necessary when
  `λ < 0` and `φ < 0`), quantitative regularising bounds (2.4.23)–(2.4.24), existence of the right
  metric derivative `|u⁺'|(t) = |∂φ|(u(t))`, and the right-derivative equation (2.4.26) at every
  `t > 0` (and at `t = 0` when `u₀ ∈ D(|∂φ|)`).
* `GradientFlows.convex_regularity_of_monotone_slope_p` — **AGS Remark 2.4.17** (general `1 < p`,
  `λ = 0`): (2.4.27)–(2.4.28) and Remark 2.4.16 at `t = 0`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-! ### Helper 1: Discrete slope monotonicity for general `1 < p`, `λ = 0` -/

/-- Along any `p`-discrete solution (`1 < p`) of a `0`-convex functional (`HasConvexMMFunctional φ 0`)
starting in `dom φ`, the sequence `n ↦ |∂φ|(U n)` is nonincreasing (from (3.1.28)). -/
theorem antitone_metricSlope_discrete_of_zero {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ p P U) (hU0 : U 0 ∈ dom φ) :
    Antitone (fun n : ℕ => (metricSlope φ (U n)).toENNReal) := by
  set q : ℝ := p.conjExponent
  have hq0 : 0 < q := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hU_dom : ∀ n, U n ∈ dom φ := fun n => hU.mem_dom hnb hU0 n
  refine antitone_nat_of_succ_le fun n => ?_
  have hs0 : 0 < P.step n := P.step_pos n
  rcases eq_or_ne (metricSlope φ (U n)) ⊤ with htop | hntop
  · rw [htop, EReal.toENNReal_top]; exact le_top
  obtain ⟨hpartA, hpartB⟩ := slope_estimates_p_of_zero hnb hconv hp (hU_dom n) hs0
  obtain ⟨hdom1, h1, h2⟩ := hpartA (U (n + 1)) (hU n)
  have hms_n0 : 0 ≤ (metricSlope φ (U n)).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ (U n))
  have hms_s0 : 0 ≤ (metricSlope φ (U (n + 1))).toReal :=
    EReal.toReal_nonneg (metricSlope_nonneg φ (U (n + 1)))
  have hms_s_lt : metricSlope φ (U (n + 1)) < ⊤ :=
    lt_of_le_of_lt (metricSlope_le_of_mem_resolvent hnb hD hp hs0 (hU n)) (EReal.coe_lt_top _)
  have hmy_eq : moreauYosidaP φ p (P.step n) (U n) =
      mmFunctionalP φ p (P.step n) (U n) (U (n + 1)) :=
    (mmFunctionalP_eq_moreauYosidaP (hU n)).symm
  have hmy_fin : moreauYosidaP φ p (P.step n) (U n) ≠ ⊤ ∧
      moreauYosidaP φ p (P.step n) (U n) ≠ ⊥ := by
    rw [hmy_eq, mmFunctionalP, ← EReal.coe_toReal hdom1.ne (hnb _), ← EReal.coe_add]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hsub_eq : φ (U n) - moreauYosidaP φ p (P.step n) (U n) =
      (((φ (U n)).toReal - (moreauYosidaP φ p (P.step n) (U n)).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal (hU_dom n).ne (hnb _), ← EReal.coe_toReal hmy_fin.1 hmy_fin.2]
    rw [EReal.coe_sub]
  have h3_R : q * ((φ (U n)).toReal - (moreauYosidaP φ p (P.step n) (U n)).toReal) / P.step n ≤
      (metricSlope φ (U n)).toReal ^ q := by
    have hto : (((φ (U n)).toReal - (moreauYosidaP φ p (P.step n) (U n)).toReal : ℝ) : EReal).toENNReal =
        ENNReal.ofReal ((φ (U n)).toReal - (moreauYosidaP φ p (P.step n) (U n)).toReal) := by
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    rw [hsub_eq, hto, ← ENNReal.ofReal_div_of_pos hs0, ← ENNReal.ofReal_mul hq0.le,
      EReal.toENNReal_of_ne_top hntop, ENNReal.ofReal_rpow_of_nonneg hms_n0 hq0.le,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hms_n0 _)] at hpartB
    rwa [← mul_div_assoc] at hpartB
  have hpow_le : (metricSlope φ (U (n + 1))).toReal ^ q ≤ (metricSlope φ (U n)).toReal ^ q :=
    h1.trans (h2.trans h3_R)
  have hle : (metricSlope φ (U (n + 1))).toReal ≤ (metricSlope φ (U n)).toReal :=
    (Real.rpow_le_rpow_iff hms_s0 hms_n0 hq0).1 hpow_le
  rw [EReal.toENNReal_of_ne_top hms_s_lt.ne, EReal.toENNReal_of_ne_top hntop]
  exact ENNReal.ofReal_le_ofReal hle

/-! ### Helper 2: Right-continuous regularisation of an antitone function -/

/-- The right limit `G_r(t) := ⨆ s > t, G(s)` of an antitone `ℝ≥0∞`-valued function `G`. -/
noncomputable def rightLimitAntitone (G : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (s : ℝ) (_ : t < s), G s

theorem rightLimitAntitone_antitone (G : ℝ → ℝ≥0∞) : Antitone (rightLimitAntitone G) :=
  fun _ _ h12 => iSup₂_le fun s hs => le_iSup₂_of_le s (lt_of_le_of_lt h12 hs) le_rfl

theorem rightLimitAntitone_le {G : ℝ → ℝ≥0∞} (hG : AntitoneOn G (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    rightLimitAntitone G t ≤ G t :=
  iSup₂_le fun _ hs => hG ht (ht.trans hs) hs.le

theorem le_rightLimitAntitone_of_lt (G : ℝ → ℝ≥0∞) {t s : ℝ} (hts : t < s) :
    G s ≤ rightLimitAntitone G t :=
  le_iSup₂_of_le s hts le_rfl

theorem tendsto_rightLimitAntitone_nhdsGT (G : ℝ → ℝ≥0∞) (t : ℝ) :
    Tendsto (rightLimitAntitone G) (𝓝[>] t) (𝓝 (rightLimitAntitone G t)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold rightLimitAntitone at ha
    obtain ⟨s₀, hs₀⟩ := lt_iSup_iff.1 ha
    obtain ⟨hts₀, ha_lt⟩ := lt_iSup_iff.1 hs₀
    filter_upwards [Ioo_mem_nhdsGT hts₀] with s hs
    exact ha_lt.trans_le (le_rightLimitAntitone_of_lt G hs.2)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact (rightLimitAntitone_antitone G hs.le).trans_lt ha

theorem tendsto_antitone_nhdsGT {G : ℝ → ℝ≥0∞} (hG : AntitoneOn G (Ioi 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto G (𝓝[>] t) (𝓝 (rightLimitAntitone G t)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · unfold rightLimitAntitone at ha
    obtain ⟨s₀, hs₀⟩ := lt_iSup_iff.1 ha
    obtain ⟨hts₀, ha_lt⟩ := lt_iSup_iff.1 hs₀
    filter_upwards [Ioo_mem_nhdsGT hts₀] with s hs
    exact ha_lt.trans_le (hG (ht.trans_lt hs.1) (ht.trans_lt hts₀) hs.2.le)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact (le_rightLimitAntitone_of_lt G hs).trans_lt ha

theorem countable_rightLimitAntitone_ne {G : ℝ → ℝ≥0∞} (hG : AntitoneOn G (Ioi 0)) :
    {t ∈ Ioi (0 : ℝ) | rightLimitAntitone G t ≠ G t}.Countable := by
  set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | rightLimitAntitone G t ≠ G t}
  have hlt : ∀ t ∈ S, rightLimitAntitone G t < G t := fun t ht =>
    lt_of_le_of_ne (rightLimitAntitone_le hG ht.1) ht.2
  have hdisj : S.PairwiseDisjoint fun t => Ioo (rightLimitAntitone G t) (G t) := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : G t₂ ≤ rightLimitAntitone G t₁ := le_rightLimitAntitone_of_lt G h12
      exact not_lt.2 hle (hx₁.1.trans hx₂.2)
    · have hle : G t₁ ≤ rightLimitAntitone G t₂ := le_rightLimitAntitone_of_lt G h21
      exact not_lt.2 hle (hx₂.1.trans hx₁.2)
  exact hdisj.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun t ht => Set.nonempty_Ioo.2 (hlt t ht))

theorem ae_eq_rightLimitAntitone {G : ℝ → ℝ≥0∞} (hG : AntitoneOn G (Ioi 0)) :
    rightLimitAntitone G =ᵐ[volume.restrict (Ioi (0 : ℝ))] G := by
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hzero : volume {t ∈ Ioi (0 : ℝ) | rightLimitAntitone G t ≠ G t} = 0 :=
    (countable_rightLimitAntitone_ne hG).measure_zero volume
  filter_upwards [compl_mem_ae_iff.2 hzero] with t ht htpos
  by_contra hne
  exact ht ⟨htpos, hne⟩

theorem le_rightLimitAntitone_of_ae_eq {f G : ℝ → ℝ≥0∞}
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] G)
    (hlsc : ∀ t > 0, f t ≤ Filter.liminf f (𝓝[>] t)) {t : ℝ} (ht : 0 < t) :
    f t ≤ rightLimitAntitone G t := by
  refine (hlsc t ht).trans ?_
  refine Filter.liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨b, hb, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  have hmeas_pos : 0 < volume (Ioo t b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hb)
  have hnull : volume {s ∈ Ioi (0 : ℝ) | f s ≠ G s} = 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hae
    exact compl_mem_ae_iff.1 (hae.mono fun s hs hbad => hbad.2 (hs hbad.1))
  have hdiff_ne : (Ioo t b \ {s ∈ Ioi (0 : ℝ) | f s ≠ G s}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Ioo t b ⊆ {s ∈ Ioi (0 : ℝ) | f s ≠ G s} := Set.sdiff_eq_empty.1 hemp
    have := (measure_mono hsub).trans hnull.le
    exact hmeas_pos.ne' (le_antisymm this bot_le)
  obtain ⟨s, hs_Ioo, hs_eq⟩ := hdiff_ne
  refine ⟨s, hIoo hs_Ioo, ?_⟩
  have hfeq : f s = G s := by
    by_contra hne; exact hs_eq ⟨ht.trans hs_Ioo.1, hne⟩
  rw [hfeq]
  exact le_rightLimitAntitone_of_lt G hs_Ioo.1

/-! ### Helper 3: Right derivative of integral & convexity from monotone derivative -/

theorem hasDerivWithinAt_integral_of_tendsto_nhdsGT {f : ℝ → ℝ} {t₀ t c : ℝ}
    (hInt : ∃ δ > 0, ∀ x ∈ Icc t (t + δ), IntervalIntegrable f volume t₀ x)
    (htend : Tendsto f (𝓝[>] t) (𝓝 c)) :
    HasDerivWithinAt (fun x => ∫ r in t₀..x, f r) c (Ici t) t := by
  refine hasDerivWithinAt_Ioi_iff_Ici.1 ?_
  refine (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (lt_irrefl t)).2 ?_
  obtain ⟨δ₀, hδ₀, hInt₀⟩ := hInt
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b₁, hb₁, hIoo₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (htend.eventually (Metric.ball_mem_nhds c (half_pos hε)))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show t < t + δ₀ by linarith) hb₁)] with x hx
  have hx_gt : t < x := hx.1
  have hx_pos : 0 < x - t := sub_pos.2 hx_gt
  have hx_le0 : x ≤ t + δ₀ := hx.2.le.trans (min_le_left _ _)
  have hx_lt1 : x < b₁ := hx.2.trans_le (min_le_right _ _)
  have hI_t : IntervalIntegrable f volume t₀ t := hInt₀ t ⟨le_rfl, by linarith⟩
  have hI_x : IntervalIntegrable f volume t₀ x := hInt₀ x ⟨hx_gt.le, hx_le0⟩
  have hI_tx : IntervalIntegrable f volume t x := hI_t.symm.trans hI_x
  have hsub : (∫ r in t₀..x, f r) - (∫ r in t₀..t, f r) = ∫ r in t..x, f r := by
    have := intervalIntegral.integral_add_adjacent_intervals hI_t hI_tx
    linarith
  rw [slope_def_field, hsub, Real.dist_eq]
  have hconst : c = (∫ _ in t..x, c) / (x - t) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel_left₀ _ hx_pos.ne']
  rw [hconst, ← sub_div, ← intervalIntegral.integral_sub hI_tx intervalIntegrable_const,
    abs_div, abs_of_pos hx_pos]
  have hbd : |∫ r in t..x, (f r - c)| ≤ (ε / 2) * (x - t) := by
    calc |∫ r in t..x, (f r - c)|
        ≤ ∫ r in t..x, |f r - c| :=
          intervalIntegral.abs_integral_le_integral_abs hx_gt.le
      _ ≤ ∫ _ in t..x, (ε / 2) := by
          rw [intervalIntegral.integral_of_le hx_gt.le, intervalIntegral.integral_of_le hx_gt.le]
          refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx_gt.le).1
            (hI_tx.sub intervalIntegrable_const).abs)
            (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr => ?_
          have hball : dist (f r) c < ε / 2 := hIoo₁ ⟨hr.1, hr.2.trans_lt hx_lt1⟩
          rw [Real.dist_eq] at hball
          exact hball.le
      _ = (ε / 2) * (x - t) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hdiv : |∫ r in t..x, (f r - c)| / (x - t) ≤ ε / 2 := (div_le_iff₀ hx_pos).2 hbd
  linarith

theorem convexOn_Icc_of_integral_monotoneOn {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hInt : IntervalIntegrable g volume a b) (hmono : MonotoneOn g (Ioo a b))
    (hF : ∀ x ∈ Icc a b, F x - F a = ∫ r in a..x, g r) :
    ConvexOn ℝ (Icc a b) F := by
  refine ⟨convex_Icc a b, ?_⟩
  have hpair : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∀ u v : ℝ, 0 < u → 0 < v → u + v = 1 →
      F (u * x + v * y) ≤ u * F x + v * F y := by
    intro x hx y hy hxy u v hu hv huv
    set z : ℝ := u * x + v * y
    have hxz : x < z := by
      have hu1 : u = 1 - v := by linarith
      dsimp only [z]; rw [hu1]; nlinarith
    have hzy : z < y := by
      have hv1 : v = 1 - u := by linarith
      dsimp only [z]; rw [hv1]; nlinarith
    have hz_mem : z ∈ Icc a b := ⟨hx.1.trans (le_of_lt hxz), (le_of_lt hzy).trans hy.2⟩
    have hz_Ioo : z ∈ Ioo a b := ⟨lt_of_le_of_lt hx.1 hxz, lt_of_lt_of_le hzy hy.2⟩
    have hI_xz : IntervalIntegrable g volume x z :=
      hInt.mono_set (by rw [uIcc_of_le hxz.le, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 hz_mem.2)
    have hI_zy : IntervalIntegrable g volume z y :=
      hInt.mono_set (by rw [uIcc_of_le hzy.le, uIcc_of_le hab]; exact Icc_subset_Icc hz_mem.1 hy.2)
    have hI_ax : IntervalIntegrable g volume a x :=
      hInt.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hx.2)
    have hI_az : IntervalIntegrable g volume a z :=
      hInt.mono_set (by rw [uIcc_of_le hz_mem.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hz_mem.2)
    have hdiff_xz : F z - F x = ∫ r in x..z, g r := by
      have h1 := hF x hx; have h2 := hF z hz_mem
      have h3 := intervalIntegral.integral_add_adjacent_intervals hI_ax hI_xz
      linarith
    have hdiff_zy : F y - F z = ∫ r in z..y, g r := by
      have h1 := hF z hz_mem; have h2 := hF y hy
      have h3 := intervalIntegral.integral_add_adjacent_intervals hI_az hI_zy
      linarith
    have hle_xz : F z - F x ≤ (z - x) * g z := by
      rw [hdiff_xz, intervalIntegral.integral_of_le hxz.le]
      calc ∫ r in Ioc x z, g r
          ≤ ∫ _ in Ioc x z, g z := by
            refine setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxz.le).1 hI_xz)
              (integrableOn_const measure_Ioc_lt_top.ne) ?_
            have hIoo_ae : ∀ᵐ r ∂(volume.restrict (Ioc x z)), r ∈ Ioo x z := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := z))] with r hr hIoc
              exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
            filter_upwards [hIoo_ae] with r hr
            exact hmono ⟨hx.1.trans_lt hr.1, hr.2.trans hz_Ioo.2⟩ hz_Ioo hr.2.le
        _ = (z - x) * g z := by
            rw [← intervalIntegral.integral_of_le hxz.le, intervalIntegral.integral_const, smul_eq_mul]
    have hge_zy : (y - z) * g z ≤ F y - F z := by
      rw [hdiff_zy, intervalIntegral.integral_of_le hzy.le]
      calc (y - z) * g z
          = ∫ _ in Ioc z y, g z := by
            rw [← intervalIntegral.integral_of_le hzy.le, intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ r in Ioc z y, g r := by
            refine setIntegral_mono_ae_restrict (integrableOn_const measure_Ioc_lt_top.ne)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hzy.le).1 hI_zy) ?_
            have hIoo_ae : ∀ᵐ r ∂(volume.restrict (Ioc z y)), r ∈ Ioo z y := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := y))] with r hr hIoc
              exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hr⟩
            filter_upwards [hIoo_ae] with r hr
            exact hmono hz_Ioo ⟨hz_Ioo.1.trans hr.1, hr.2.trans_le hy.2⟩ hr.1.le
    have hbal : u * (z - x) = v * (y - z) := by
      dsimp only [z]
      have hu' : u = 1 - v := by linarith
      rw [hu']; ring
    have hmul1 : u * (F z - F x) ≤ v * ((y - z) * g z) := by
      have h := mul_le_mul_of_nonneg_left hle_xz hu.le
      calc u * (F z - F x) ≤ u * ((z - x) * g z) := h
        _ = (u * (z - x)) * g z := by ring
        _ = (v * (y - z)) * g z := by rw [hbal]
        _ = v * ((y - z) * g z) := by ring
    have hmul2 := mul_le_mul_of_nonneg_left hge_zy hv.le
    have h1 : u * (F z - F x) ≤ v * (F y - F z) := hmul1.trans hmul2
    have h2 : (u + v) * F z = F z := by rw [huv, one_mul]
    linarith
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [show v = 1 by linarith]
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [show u = 1 by linarith]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hpair x hx y hy hxy u v hu_pos hv_pos huv
  · rw [show u * x + v * x = (u + v) * x by ring, show u * F x + v * F x = (u + v) * F x by ring,
      huv, one_mul, one_mul]
  · rw [add_comm (u * x), add_comm (u * F x)]
    exact hpair y hy x hx hyx v u hv_pos hu_pos (by linarith)

/-- Integration by parts for `e^{c t} v(t)` when `v(x) - v(a) = ∫_a^x w` with bounded integrable `w`. -/
private theorem integral_exp_mul_sub_of_bdd {v w : ℝ → ℝ} {a b c M : ℝ} (hab : a ≤ b) (hM0 : 0 ≤ M)
    (hw_int : IntervalIntegrable w volume a b) (hw_bdd : ∀ r ∈ Icc a b, |w r| ≤ M)
    (hv : ∀ x ∈ Icc a b, v x - v a = ∫ r in a..x, w r) :
    IntervalIntegrable (fun r => Real.exp (c * r) * (w r + c * v r)) volume a b ∧
      Real.exp (c * b) * v b - Real.exp (c * a) * v a =
        ∫ r in a..b, Real.exp (c * r) * (w r + c * v r) := by
  have hv_lip : LipschitzOnWith ⟨M, hM0⟩ v (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hpair : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → |v t - v s| ≤ M * (t - s) := by
      intro s t hs ht hst
      have hI_as : IntervalIntegrable w volume a s :=
        hw_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hs.2)
      have hI_st : IntervalIntegrable w volume s t :=
        hw_int.mono_set (by rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2)
      have hsub : v t - v s = ∫ r in s..t, w r := by
        have h1 := hv s hs; have h2 := hv t ht
        have h3 := intervalIntegral.integral_add_adjacent_intervals hI_as hI_st
        linarith
      rw [hsub]
      calc |∫ r in s..t, w r|
          ≤ ∫ r in s..t, |w r| := intervalIntegral.abs_integral_le_integral_abs hst
        _ ≤ ∫ _ in s..t, M := by
            rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
            refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hI_st.abs)
              (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
              hw_bdd r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
        _ = M * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rcases le_total x y with hxy | hyx
    · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (v x), abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      exact hpair x y hx hy hxy
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]
      exact hpair y x hy hx hyx
  have hexp_lip : ∃ Ke : ℝ≥0, LipschitzOnWith Ke (fun r => Real.exp (c * r)) (Icc a b) := by
    have hdiff : ∀ x, HasDerivAt (fun r => Real.exp (c * r)) (c * Real.exp (c * x)) x :=
      fun x => by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
    set K : ℝ := |c| * max (Real.exp (c * a)) (Real.exp (c * b))
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg c) (le_trans (Real.exp_pos _).le (le_max_left _ _))
    refine ⟨⟨K, hK0⟩, Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun r _ => (hdiff r).differentiableAt)
      (fun x hx => ?_) (convex_Icc a b)⟩
    rw [(hdiff x).deriv]
    change ((‖c * Real.exp (c * x)‖₊ : ℝ≥0) : ℝ) ≤ K
    rw [coe_nnnorm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (c * x) ≤ max (Real.exp (c * a)) (Real.exp (c * b)) := by
      by_cases hc : 0 ≤ c
      · exact (Real.exp_le_exp.2 (by nlinarith [hx.2])).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.2 (by nlinarith [hx.1])).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left hexp_le (abs_nonneg c)
  obtain ⟨Ke, hKe⟩ := hexp_lip
  have hAC_prod : AbsolutelyContinuousOnInterval (fun r => Real.exp (c * r) * v r) a b := by
    have h1 : AbsolutelyContinuousOnInterval (fun r => Real.exp (c * r)) a b :=
      (by rwa [uIcc_of_le hab] : LipschitzOnWith Ke (fun r => Real.exp (c * r)) (uIcc a b)).absolutelyContinuousOnInterval
    have h2 : AbsolutelyContinuousOnInterval v a b :=
      (by rwa [uIcc_of_le hab] : LipschitzOnWith ⟨M, hM0⟩ v (uIcc a b)).absolutelyContinuousOnInterval
    exact h1.mul h2
  have hInt_g : IntervalIntegrable (fun r => Real.exp (c * r) * (w r + c * v r)) volume a b := by
    have hE_cont : ContinuousOn (fun r => Real.exp (c * r)) (uIcc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hv_cont : ContinuousOn v (uIcc a b) := by
      rw [uIcc_of_le hab]; exact hv_lip.continuousOn
    have h1 : IntervalIntegrable (fun r => Real.exp (c * r) * w r) volume a b :=
      hw_int.continuousOn_mul hE_cont
    have h2 : IntervalIntegrable (fun r => Real.exp (c * r) * (c * v r)) volume a b :=
      (hE_cont.mul (continuousOn_const.mul hv_cont)).intervalIntegrable
    rw [show (fun r => Real.exp (c * r) * (w r + c * v r)) =
      (fun r => Real.exp (c * r) * w r + Real.exp (c * r) * (c * v r)) by funext r; ring]
    exact h1.add h2
  refine ⟨hInt_g, ?_⟩
  set wExt : ℝ → ℝ := fun r => if r ∈ Icc a b then w r else 0
  have hwExt_loc : LocallyIntegrable wExt := by
    have hInt_Icc : IntegrableOn w (Icc a b) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hw_int
    exact (hInt_Icc.integrable_indicator measurableSet_Icc).locallyIntegrable.congr
      (Eventually.of_forall fun r => by simp [wExt, Set.indicator])
  have hD_ae := LocallyIntegrable.ae_hasDerivAt_integral hwExt_loc
  have hderiv_ae : ∀ᵐ r, r ∈ Ioc a b →
      deriv (fun x => Real.exp (c * x) * v x) r = Real.exp (c * r) * (w r + c * v r) := by
    filter_upwards [compl_mem_ae_iff.2 (Real.volume_singleton (a := b)), hD_ae] with r hrb hDr hr_Ioc
    have hr : r ∈ Ioo a b := ⟨hr_Ioc.1, lt_of_le_of_ne hr_Ioc.2 hrb⟩
    have hDr_a := hDr a
    have hv_deriv : HasDerivAt v (w r) r := by
      have h1 : HasDerivAt (fun x => v a + ∫ s in a..x, wExt s) (wExt r) r := by
        simpa using hDr_a.const_add (v a)
      have hEq : (fun x => v a + ∫ s in a..x, wExt s) =ᶠ[𝓝 r] v := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
        have hx_Icc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
        have hint_eq : ∫ s in a..x, wExt s = ∫ s in a..x, w s :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le hx.1.le] at hs
            exact ite_eq_left ⟨hs.1, hs.2.trans hx.2.le⟩
        rw [hint_eq, ← hv x hx_Icc]; ring
      rw [show wExt r = w r from ite_eq_left ⟨hr.1.le, hr.2.le⟩] at h1
      exact h1.congr_of_eventuallyEq hEq.symm
    have hexp_deriv : HasDerivAt (fun x => Real.exp (c * x)) (c * Real.exp (c * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id r).const_mul c).exp
    have hprod : HasDerivAt (fun x => Real.exp (c * x) * v x)
        (c * Real.exp (c * r) * v r + Real.exp (c * r) * w r) r := hexp_deriv.mul hv_deriv
    rw [hprod.deriv]; ring
  rw [← hAC_prod.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact setIntegral_congr_ae measurableSet_Ioc hderiv_ae

/-! ### Helper 4: Unified right-derivative squeeze lemma ((3.4.11)–(3.4.14)) -/

private lemma liminf_const_mul_ennreal {α : Type*} {l : Filter α} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hctop : c ≠ ⊤) (f : α → ℝ≥0∞) :
    Filter.liminf (fun x => c * f x) l = c * Filter.liminf f l := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have h1 : ∀ᶠ x in l, a < c * f x := Filter.eventually_lt_of_lt_liminf ha
    have h2 : a / c ≤ Filter.liminf f l := by
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [h1] with x hx
      rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm]
      exact hx.le
    calc a = c * (a / c) := by rw [mul_comm, ENNReal.div_mul_cancel hc0 hctop]
      _ ≤ c * Filter.liminf f l := mul_le_mul_right h2 c
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    have hlt : a / c < Filter.liminf f l := by
      rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop), mul_comm]
      exact ha
    have h1 : ∀ᶠ x in l, a / c < f x := Filter.eventually_lt_of_lt_liminf hlt
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h1] with x hx
    calc a = c * (a / c) := by rw [mul_comm, ENNReal.div_mul_cancel hc0 hctop]
      _ ≤ c * f x := mul_le_mul_right hx.le c

private lemma mul_liminf_le_liminf_mul_of_tendsto {α : Type*} {l : Filter α} {g f : α → ℝ≥0∞}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hg : Tendsto g l (𝓝 c)) :
    c * Filter.liminf f l ≤ Filter.liminf (fun x => g x * f x) l := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  have hlt : a / c < Filter.liminf f l := by
    rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop), mul_comm]; exact ha
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt (hb2.trans_le le_top)
  rcases eq_or_ne b 0 with rfl | hb0
  · exact absurd hb1 not_lt_bot
  have hlt_c : a / b < c := by
    rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb_ne_top), mul_comm]
    exact (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).1 hb1
  have h1 : ∀ᶠ x in l, a / b < g x := hg.eventually (lt_mem_nhds hlt_c)
  have h2 : ∀ᶠ x in l, b < f x := Filter.eventually_lt_of_lt_liminf hb2
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2] with x hx1 hx2
  calc a = a / b * b := (ENNReal.div_mul_cancel hb0 hb_ne_top).symm
    _ ≤ g x * f x := mul_le_mul' hx1.le hx2.le

private theorem right_deriv_squeeze {φ : X → EReal} (hnb : NeverBot φ) {p : ℝ} (hp : 1 < p)
    {u : ℝ → X} {t Sr : ℝ} (hSr0 : 0 ≤ Sr) (hut : u t ∈ dom φ)
    (hdom_ev : ∀ᶠ s in 𝓝[>] t, u s ∈ dom φ) (hcont_right : Tendsto u (𝓝[>] t) (𝓝 (u t)))
    (hms_le : (metricSlope φ (u t)).toENNReal ≤ ENNReal.ofReal Sr)
    (hlimsup_d : Filter.limsup (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) ≤
      ENNReal.ofReal (Sr ^ (p.conjExponent - 1)))
    (hderiv : HasDerivWithinAt (fun s => (φ (u s)).toReal) (-(Sr ^ p.conjExponent)) (Ici t) t) :
    metricSlope φ (u t) < ⊤ ∧
      (metricSlope φ (u t)).toReal = Sr ∧
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (Sr ^ (p.conjExponent - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal)
        (-((metricSlope φ (u t)).toReal ^ p.conjExponent)) (Ici t) t := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hqm1 : 0 < q - 1 := sub_pos.2 hq1
  have hms_lt : metricSlope φ (u t) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, EReal.toENNReal_top] at hms_le
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hms_le)
  set M : ℝ := (metricSlope φ (u t)).toReal
  have hM0 : 0 ≤ M := EReal.toReal_nonneg (metricSlope_nonneg φ (u t))
  have hM_le : M ≤ Sr := by
    rw [EReal.toENNReal_of_ne_top hms_lt.ne] at hms_le
    exact (ENNReal.ofReal_le_ofReal_iff hSr0).1 hms_le
  rcases eq_or_lt_of_le hSr0 with rfl | hSr_pos
  · have hM_eq : M = 0 := le_antisymm hM_le hM0
    rw [Real.zero_rpow hqm1.ne', ENNReal.ofReal_zero] at hlimsup_d
    have htend_enn : Tendsto (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le (by exact bot_le) hlimsup_d
    have htend_R : Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 0) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
      simp only [ENNReal.toReal_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      dsimp only [Function.comp_apply]
      exact ENNReal.toReal_ofReal (div_nonneg dist_nonneg (sub_pos.2 hs).le)
    refine ⟨hms_lt, hM_eq, ?_, ?_⟩
    · rwa [Real.zero_rpow hqm1.ne']
    · rwa [hM_eq]
  · set Linf : ℝ≥0∞ := Filter.liminf (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t)
    set Lsup : ℝ≥0∞ := Filter.limsup (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t)
    have hLinf_le_Lsup : Linf ≤ Lsup := Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)
    have hLinf_ne_top : Linf ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hLinf_le_Lsup.trans hlimsup_d)
    set linf : ℝ := Linf.toReal
    have hlinf0 : 0 ≤ linf := ENNReal.toReal_nonneg
    have hlinf_le : linf ≤ Sr ^ (q - 1) := by
      have h1 := hLinf_le_Lsup.trans hlimsup_d
      rw [← ENNReal.ofReal_toReal hLinf_ne_top] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hSr_pos.le _)).1 h1
    have hsq_eps : ∀ ε > 0, Sr ^ q ≤ (M + ε) * linf := by
      intro ε hε
      have hslope_ev : ∀ᶠ w in 𝓝[≠] (u t), slopeQuotient φ (u t) w < ((M + ε : ℝ) : EReal) := by
        have hlt : Filter.limsup (slopeQuotient φ (u t)) (𝓝[≠] (u t)) < ((M + ε : ℝ) : EReal) := by
          have h1 : Filter.limsup (slopeQuotient φ (u t)) (𝓝[≠] (u t)) ≤ metricSlope φ (u t) := by
            rw [metricSlope, ite_eq_left hut]; exact le_max_right _ _
          have hnb_ms : metricSlope φ (u t) ≠ ⊥ :=
            ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ (u t)))
          exact h1.trans_lt (by rw [← EReal.coe_toReal hms_lt.ne hnb_ms, EReal.coe_lt_coe_iff]; linarith)
        exact Filter.eventually_lt_of_limsup_lt hlt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope_ev
      obtain ⟨δ, hδ0, hδ⟩ := hslope_ev
      have hdrop_ev : ∀ᶠ s in 𝓝[>] t,
          ENNReal.ofReal (((φ (u t)).toReal - (φ (u s)).toReal) / (s - t)) ≤
            ENNReal.ofReal (M + ε) * ENNReal.ofReal (dist (u s) (u t) / (s - t)) := by
        filter_upwards [hdom_ev, hcont_right.eventually (Metric.ball_mem_nhds (u t) hδ0),
          self_mem_nhdsWithin] with s hs_dom hs_ball (hs_gt : t < s)
        have hdrop : (φ (u t)).toReal - (φ (u s)).toReal ≤ (M + ε) * dist (u s) (u t) := by
          by_cases heq : u s = u t
          · rw [heq, sub_self, dist_self, mul_zero]
          · have hsq := hδ hs_ball heq
            have hd_pos : 0 < dist (u t) (u s) := dist_pos.2 (Ne.symm heq)
            rw [slopeQuotient, ite_eq_right hd_pos.ne'] at hsq
            have hu_eq : φ (u t) = ((φ (u t)).toReal : EReal) := (EReal.coe_toReal hut.ne (hnb _)).symm
            have hs_eq : φ (u s) = ((φ (u s)).toReal : EReal) := (EReal.coe_toReal hs_dom.ne (hnb _)).symm
            rw [hu_eq, hs_eq, ← EReal.coe_sub] at hsq
            rcases le_total ((φ (u t)).toReal - (φ (u s)).toReal) 0 with h | h
            · exact h.trans (mul_nonneg (by linarith) dist_nonneg)
            · rw [max_eq_left (EReal.coe_nonneg.2 h), ← EReal.coe_div, EReal.coe_lt_coe_iff,
                div_lt_iff₀ hd_pos] at hsq
              rw [dist_comm]; exact hsq.le
        rw [← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hdrop (sub_pos.2 hs_gt).le
      have hderiv_slope : Tendsto (fun s => ((φ (u t)).toReal - (φ (u s)).toReal) / (s - t))
          (𝓝[>] t) (𝓝 (Sr ^ q)) := by
        have h1 := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
          (hasDerivWithinAt_Ioi_iff_Ici.2 hderiv)
        have h2 := h1.neg
        rw [neg_neg] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        rw [slope_def_field]; ring
      have hlim_lhs : Tendsto (fun s => ENNReal.ofReal (((φ (u t)).toReal - (φ (u s)).toReal) / (s - t)))
          (𝓝[>] t) (𝓝 (ENNReal.ofReal (Sr ^ q))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hderiv_slope
      have hlim_le : ENNReal.ofReal (Sr ^ q) ≤ ENNReal.ofReal (M + ε) * Linf := by
        calc ENNReal.ofReal (Sr ^ q)
            = Filter.liminf (fun s => ENNReal.ofReal (((φ (u t)).toReal - (φ (u s)).toReal) / (s - t)))
                (𝓝[>] t) := hlim_lhs.liminf_eq.symm
          _ ≤ Filter.liminf (fun s => ENNReal.ofReal (M + ε) *
                ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) :=
              Filter.liminf_le_liminf hdrop_ev (by isBoundedDefault) (by isBoundedDefault)
          _ = ENNReal.ofReal (M + ε) * Linf := by
              rw [liminf_const_mul_ennreal (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top]
      rw [← ENNReal.ofReal_toReal hLinf_ne_top, ← ENNReal.ofReal_mul (by linarith),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hlinf0)] at hlim_le
      exact hlim_le
    have hsq : Sr ^ q ≤ M * linf := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ : ℝ := ε / (linf + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have h1 := hsq_eps δ hδ
      have h2 : δ * linf ≤ ε := by
        have : δ * linf ≤ δ * (linf + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        have : δ * (linf + 1) = ε := by dsimp only [δ]; field_simp [show (linf + 1 : ℝ) ≠ 0 by linarith]
        linarith
      nlinarith
    have hpow_prod : Sr * Sr ^ (q - 1) = Sr ^ q := by
      rw [← Real.rpow_one_add' hSr_pos.le (by linarith)]; congr 1; ring
    have hM_eq : M = Sr := by
      refine le_antisymm hM_le ?_
      by_contra hlt; push Not at hlt
      have h1 : M * linf ≤ M * Sr ^ (q - 1) := mul_le_mul_of_nonneg_left hlinf_le hM0
      have h2 : M * Sr ^ (q - 1) < Sr * Sr ^ (q - 1) :=
        mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hSr_pos _)
      linarith
    have hlinf_eq : linf = Sr ^ (q - 1) := by
      refine le_antisymm hlinf_le ?_
      by_contra hlt; push Not at hlt
      have h1 : Sr * linf < Sr * Sr ^ (q - 1) := mul_lt_mul_of_pos_left hlt hSr_pos
      rw [hM_eq] at hsq
      linarith
    have hLinf_eq : Linf = ENNReal.ofReal (Sr ^ (q - 1)) := by
      rw [← ENNReal.ofReal_toReal hLinf_ne_top, show Linf.toReal = linf from rfl, hlinf_eq]
    have htend_enn : Tendsto (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t)
        (𝓝 (ENNReal.ofReal (Sr ^ (q - 1)))) :=
      tendsto_of_le_liminf_of_limsup_le hLinf_eq.ge hlimsup_d
    have htend_R : Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (Sr ^ (q - 1))) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp htend_enn
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hSr_pos.le _)] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      dsimp only [Function.comp_apply]
      exact ENNReal.toReal_ofReal (div_nonneg dist_nonneg (sub_pos.2 hs).le)
    exact ⟨hms_lt, hM_eq, htend_R, hM_eq.symm ▸ hderiv⟩

/-! ### Helper 5: General `1 < p`, `λ ∈ ℝ` core regularity engine -/

/-- Distance bound via integral of `metricDeriv` on `(a, b]`: for a curve `u` that is `AC^1` on
every compact `[s, t] ⊂ (0, ∞)` and `0 < s ≤ t`, `edist (u s) (u t) ≤ ∫⁻ r in Ioc s t, metricDeriv u r`. -/
private theorem edist_le_lintegral_metricDeriv_of_curve {φ : X → EReal} {p : ℝ} {g : X → ℝ≥0∞}
    {u : ℝ → X} (hcurve : IsCurveOfMaximalSlope p φ g u (Ioi 0)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    edist (u s) (u t) ≤ ∫⁻ r in Ioc s t, metricDeriv u r := by
  have hAC : IsACp 1 u (Icc s t) := hcurve.1 hs (hs.trans_le hst)
  have hd := hAC.dist_le_integral_metricDeriv ordConnected_Icc le_rfl (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have hmem := hAC.memLp_metricDeriv ordConnected_Icc le_rfl
  have hint : IntegrableOn (fun r => (metricDeriv u r).toReal) (Ioc s t) :=
    IntegrableOn.mono_set (memLp_one_iff_integrable.1 hmem) Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hst] at hd
  rw [edist_dist]
  calc ENNReal.ofReal (dist (u s) (u t))
      ≤ ENNReal.ofReal (∫ r in Ioc s t, (metricDeriv u r).toReal) := ENNReal.ofReal_le_ofReal hd
    _ = ∫⁻ r in Ioc s t, ENNReal.ofReal (metricDeriv u r).toReal :=
        ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    _ ≤ ∫⁻ r in Ioc s t, metricDeriv u r :=
        lintegral_mono fun r => ENNReal.ofReal_toReal_le

/-- Integral bound for `dist (u t) (u₀)` as `s ↓ 0` using `Tendsto u (𝓝[>] 0) (𝓝 u₀)`. -/
private theorem edist_zero_le_lintegral_metricDeriv {φ : X → EReal} {p : ℝ} {g : X → ℝ≥0∞}
    {u : ℝ → X} {u₀ : X} (hlim : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (hcurve : IsCurveOfMaximalSlope p φ g u (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    edist u₀ (u t) ≤ ∫⁻ r in Ioc 0 t, metricDeriv u r := by
  have hcont : Tendsto (fun s => edist (u s) (u t)) (𝓝[>] 0) (𝓝 (edist u₀ (u t))) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).tendsto u₀ |>.comp hlim
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact (edist_le_lintegral_metricDeriv_of_curve hcurve hs.1 hs.2.le).trans
    (lintegral_mono_set (Ioc_subset_Ioc_left hs.1.le))

/-- Hölder inequality on `(0, T]`: `(∫⁻_{(0, T]} f)^p ≤ ENNReal.ofReal T ^ (p - 1) * ∫⁻_{(0, T]} f^p`. -/
private theorem lintegral_rpow_le_mul_lintegral {p T : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioc 0 T))) (hp : 1 < p) :
    (∫⁻ r in Ioc 0 T, f r) ^ p ≤ ENNReal.ofReal T ^ (p - 1) * ∫⁻ r in Ioc 0 T, f r ^ p := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 T)) hpq hf aemeasurable_const
    (g := fun _ => (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter, Real.volume_Ioc, sub_zero, one_mul] at hH
  have hpow := ENNReal.rpow_le_rpow hH hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
  have hdiv : 1 / q * p = p - 1 := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
  rw [hdiv, mul_comm] at hpow
  exact hpow

/-! ### Main Theorem A: `AGS-2.4.15` (i)–(iii) & Remark 2.4.16 (`p = 2`, all `λ ∈ ℝ`) -/

set_option maxHeartbeats 400000 in
/-- **AGS Theorem 2.4.15 (i)–(iii) & Remark 2.4.16 (`p = 2`, all `λ ∈ ℝ`):**
for a `d`-lsc functional `φ` satisfying Assumption 2.4.5 and a `2`-curve of maximal slope `u` with
energy identity whose rescaled slope `t ↦ e^{λ t} |∂φ|(u(t))` agrees a.e. on `(0, ∞)` with an
antitone function `G` (supplied for `u ∈ GMM(Φ; u₀)` by `exists_antitone_ae_eq_of_discrete_approx`).

Note on Theorem 2.4.15(ii) (Erratum): when `λ < 0` and `φ < 0`, `t ↦ e^{-2 λ⁻ t} φ(u(t))` can be
strictly concave (e.g. `φ ≡ -1`, `λ = -1`). The true statement (matching the book's own proof on
p. 74) is that `t ↦ e^{2 min(λ, 0) t} (φ(uExt(t)) - φ̄)` is convex on `[0, T]` for every
`φ̄ ≤ inf_{t ∈ [0, T]} φ(uExt(t))` (and for `λ ≥ 0`, `t ↦ φ(uExt(t))` itself is convex). -/
theorem convex_regularity_of_monotone_slope {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {u : ℝ → X} {u₀ : X}
    (hu₀ : u₀ ∈ dom φ) (hlim : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (hcurve : IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0))
    (hE : ∀ t, 0 < t → u t ∈ dom φ ∧
      φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) : ℝ≥0∞) : EReal) = φ u₀)
    (hmono : ∃ G : ℝ → ℝ≥0∞, AntitoneOn G (Ioi 0) ∧
      (fun t => ENNReal.ofReal (Real.exp (lam * t)) * (metricSlope φ (u t)).toENNReal) =ᵐ[volume.restrict (Ioi 0)] G) :
    let uExt : ℝ → X := fun t => if t = 0 then u₀ else u t
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => Real.exp (lam * t) * (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ∀ φBar : ℝ, φBar ≤ (φ u₀).toReal → (∀ t ∈ Ioc 0 T, φBar ≤ (φ (u t)).toReal) →
      ConvexOn ℝ (Icc 0 T) (fun t => Real.exp (2 * min lam 0 * t) * ((φ (uExt t)).toReal - φBar))) ∧
    (∀ T > 0, ENNReal.ofReal (T / 2 * (metricSlope φ (u T)).toReal ^ 2) ≤
      ENNReal.ofReal (Real.exp (2 * max (-lam) 0 * T)) * (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ 2 ≤
        (1 + 2 * max lam 0 * T) * Real.exp (-2 * lam * T) *
          ((φ u₀).toReal - (⨅ v : X, φ v).toReal)) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (metricSlope φ (u t)).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ 2)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T)) ∧
      Tendsto (fun s => Real.exp (lam * s) * (metricSlope φ (uExt s)).toReal) (𝓝[>] 0)
        (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (uExt s) u₀ / s) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-((metricSlope φ u₀).toReal ^ 2)) (Ici 0) 0) := by
  intro uExt
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have h2conj : (2 : ℝ).conjExponent = 2 := by rw [Real.conjExponent]; norm_num
  obtain ⟨G, hG_anti, hG_ae⟩ := hmono
  set Gr : ℝ → ℝ≥0∞ := rightLimitAntitone G
  set Sr : ℝ → ℝ := fun t => Real.exp (-lam * t) * (Gr t).toReal
  have hdom_all : ∀ t > 0, u t ∈ dom φ := fun t ht => (hE t ht).1
  have huExt_eq : ∀ t > 0, uExt t = u t := fun t ht => ite_eq_right ht.ne'
  have huExt_zero : uExt 0 = u₀ := ite_eq_left rfl
  have hGr_meas : Measurable Gr := (rightLimitAntitone_antitone G).measurable
  -- Continuity of `u` on `Ioi 0`
  have hu_cont : ContinuousOn u (Ioi 0) := by
    intro t (ht : 0 < t)
    have hAC : IsACp 1 u (Icc (t / 2) (t + 1)) := hcurve.1 (half_pos ht) (show 0 < t + 1 by linarith)
    have hI : Icc (t / 2) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact ((hAC.continuousOn ordConnected_Icc le_rfl).continuousAt hI).continuousWithinAt
  -- `|u'| = |∂φ|(u)` a.e. on `Ioi 0`
  have hae_eq_md : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      metricDeriv u r = (metricSlope φ (u r)).toENNReal := by
    have hstrong := isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    obtain ⟨_, _, _, hae⟩ := hcurve.ae_eq isOpen_Ioi ordConnected_Ioi hp2 (hstrong.isWeakUpperGradient hnb)
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with r hr hr0
    have h1 := (hr hr0).1
    rw [h2conj] at h1
    have h2 := congrArg (fun x : ℝ≥0∞ => x ^ ((1 / 2 : ℝ))) h1
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at h2
  -- `|∂φ|(u) = e^{-λ t} Gr` a.e. on `Ioi 0`
  have hae_slope_Gr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      (metricSlope φ (u r)).toENNReal = ENNReal.ofReal (Real.exp (-lam * r)) * Gr r := by
    filter_upwards [hG_ae, ae_eq_rightLimitAntitone hG_anti] with r hr1 hr2
    have hmul := congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-lam * r)) * x) (hr1.trans hr2.symm)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -lam * r + lam * r = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hmul
    exact hmul
  -- Finiteness of `∫⁻_{(0, T]} |∂φ|(u)^2` and energy identity in real numbers
  have hInt_fin : ∀ T > 0,
      ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) < ⊤ := by
    intro T hT
    have h := (hE T hT).2
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, EReal.coe_ennreal_top, ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
      EReal.coe_add_top] at h
    exact (mem_dom.1 hu₀).ne h.symm
  have hE_slope : ∀ t > 0,
      ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤ ∧
      (φ u₀).toReal - (φ (u t)).toReal =
        (∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal := by
    intro t ht
    have hEq_Ioc : (fun r => metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) =ᵐ[volume.restrict (Ioc 0 t)]
        (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md
      filter_upwards [hsub] with r hr
      rw [hr, ← ENNReal.add_div, ← mul_two, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.mul_div_right_comm, ENNReal.div_mul_cancel (by norm_num) ENNReal.ofReal_ne_top]
    have hint_eq := lintegral_congr_ae hEq_Ioc
    have hfin : ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤ :=
      hint_eq ▸ hInt_fin t ht
    refine ⟨hfin, ?_⟩
    have h := (hE t ht).2
    rw [hint_eq, ← EReal.coe_toReal (hdom_all t ht).ne (hnb _),
      ← EReal.coe_toReal hu₀.ne (hnb _), ← EReal.coe_ennreal_toReal hfin.ne,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    linarith
  -- `Gr t < ⊤` for EVERY `t > 0`
  have hGr_lt_top : ∀ t > 0, Gr t < ⊤ := by
    intro t ht
    have hfin := (hE_slope t ht).1
    have hae_sub := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
    have hmeas_sq : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ))
        (volume.restrict (Ioc 0 t)) := by
      refine (Measurable.aemeasurable ?_).congr (hae_sub.mono fun r hr => congrArg (· ^ (2 : ℝ)) hr.symm)
      exact ((ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul hGr_meas).pow_const _
    have hae_lt : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤ :=
      ae_lt_top' hmeas_sq hfin.ne
    have hmeas_pos : 0 < volume (Ioc 0 t) := by
      rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_pos.2 ht
    have hne : (ae (volume.restrict (Ioc 0 t))).NeBot := by
      rw [ae_neBot]
      intro h0
      apply hmeas_pos.ne'
      rw [← Measure.restrict_apply_univ, h0]
      simp
    obtain ⟨r, hr_Ioc, hr_eq, hr_fin⟩ :=
      ((ae_restrict_mem measurableSet_Ioc).and (hae_sub.and hae_lt)).exists
    have hGr_r_lt : Gr r < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [hr_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne',
        ENNReal.top_rpow_of_pos (by norm_num)] at hr_fin
      exact lt_irrefl ⊤ hr_fin
    exact (rightLimitAntitone_antitone G hr_Ioc.2).trans_lt hGr_r_lt
  -- `Sr t ≥ 0`, right-continuous on `(0, ∞)`, and `e^{λ t} |∂φ|(u t) ≤ Gr t` everywhere on `(0, ∞)`
  have hSr_nonneg : ∀ t, 0 ≤ Sr t := fun t => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  have hSr_eq_enn : ∀ t > 0, ENNReal.ofReal (Sr t) = ENNReal.ofReal (Real.exp (-lam * t)) * Gr t := by
    intro t ht
    dsimp only [Sr]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hGr_lt_top t ht).ne]
  have hGr_right_cont : ∀ t > 0, Tendsto (fun s => (Gr s).toReal) (𝓝[>] t) (𝓝 (Gr t).toReal) :=
    fun t ht => (ENNReal.tendsto_toReal (hGr_lt_top t ht).ne).comp (tendsto_rightLimitAntitone_nhdsGT G t)
  have hSr_right_cont : ∀ t > 0, Tendsto Sr (𝓝[>] t) (𝓝 (Sr t)) := fun t ht =>
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto t |>.mono_left
      nhdsWithin_le_nhds).mul (hGr_right_cont t ht)
  -- Lower semicontinuity of `t ↦ e^{λ t} |∂φ|(u t)` gives `e^{λ t} |∂φ|(u t) ≤ Gr t` everywhere
  have hms_le_Sr : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤ ENNReal.ofReal (Sr t) := by
    intro t ht
    have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    have hcomp_lsc : ∀ s > 0, ENNReal.ofReal (Real.exp (lam * s)) * (metricSlope φ (u s)).toENNReal ≤
        Filter.liminf (fun r => ENNReal.ofReal (Real.exp (lam * r)) * (metricSlope φ (u r)).toENNReal) (𝓝[>] s) := by
      intro s hs
      have hu_right : Tendsto u (𝓝[>] s) (𝓝 (u s)) :=
        (hu_cont s hs).tendsto.mono_left (nhdsWithin_mono _ fun r hr => hs.trans hr)
      have hms_lsc_enn : (metricSlope φ (u s)).toENNReal ≤
          Filter.liminf (fun r => (metricSlope φ (u r)).toENNReal) (𝓝[>] s) := by
        refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
        have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
        have hlt_ereal : ((c.toReal : ℝ) : EReal) < metricSlope φ (u s) := by
          rcases eq_or_ne (metricSlope φ (u s)) ⊤ with htop | hntop
          · rw [htop]; exact EReal.coe_lt_top _
          · rw [EReal.toENNReal_of_ne_top hntop, ← ENNReal.ofReal_toReal hc_ne] at hc
            have hms_pos : 0 < (metricSlope φ (u s)).toReal := by
              by_contra hle; push Not at hle
              rw [ENNReal.ofReal_of_nonpos hle] at hc
              exact not_lt_bot hc
            rw [ENNReal.ofReal_lt_ofReal_iff hms_pos] at hc
            have hnb_ms : metricSlope φ (u s) ≠ ⊥ :=
              ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))
            rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]
            exact hc
        have hev := hu_right.eventually (hlsc_ms (u s) _ hlt_ereal)
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hev] with r hr
        have h1 := EReal.toENNReal_le_toENNReal hr.le
        rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
          ENNReal.ofReal_toReal hc_ne] at h1
        exact h1
      have hexp_lim : Tendsto (fun r => ENNReal.ofReal (Real.exp (lam * r))) (𝓝[>] s)
          (𝓝 (ENNReal.ofReal (Real.exp (lam * s)))) :=
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).tendsto s |>.mono_left nhdsWithin_le_nhds
      exact (mul_le_mul_right hms_lsc_enn _).trans
        (mul_liminf_le_liminf_mul_of_tendsto (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top hexp_lim)
    have hle_Gr := le_rightLimitAntitone_of_ae_eq hG_ae hcomp_lsc ht
    rw [hSr_eq_enn t ht]
    calc (metricSlope φ (u t)).toENNReal
        = ENNReal.ofReal (Real.exp (-lam * t)) *
            (ENNReal.ofReal (Real.exp (lam * t)) * (metricSlope φ (u t)).toENNReal) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show -lam * t + lam * t = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-lam * t)) * Gr t := mul_le_mul_right hle_Gr _
  -- Energy integral expressed directly as a real interval integral of `Sr^2` on `[a, b] ⊂ (0, ∞)`
  have hSr_bdd_on : ∀ a b, 0 < a → a ≤ b → ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc a b, Sr r ≤ M := by
    intro a b ha hab
    set M : ℝ := max (Real.exp (-lam * a)) (Real.exp (-lam * b)) * (Gr a).toReal
    refine ⟨M, mul_nonneg (le_trans (Real.exp_pos _).le (le_max_left _ _)) ENNReal.toReal_nonneg, ?_⟩
    intro r hr
    have hexp_le : Real.exp (-lam * r) ≤ max (Real.exp (-lam * a)) (Real.exp (-lam * b)) := by
      by_cases hlam : 0 ≤ lam
      · exact (Real.exp_le_exp.2 (by nlinarith [hr.1])).trans (le_max_left _ _)
      · exact (Real.exp_le_exp.2 (by nlinarith [hr.2])).trans (le_max_right _ _)
    have hGr_le : (Gr r).toReal ≤ (Gr a).toReal :=
      ENNReal.toReal_mono (hGr_lt_top a ha).ne (rightLimitAntitone_antitone G hr.1)
    exact mul_le_mul hexp_le hGr_le ENNReal.toReal_nonneg
      (le_trans (Real.exp_pos _).le (le_max_left _ _))
  have hSr_int : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable (fun r => Sr r ^ 2) volume a b := by
    intro a b ha hab
    obtain ⟨M, hM0, hM⟩ := hSr_bdd_on a b ha hab
    have hmeas : Measurable (fun r => Sr r ^ 2) :=
      (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (ENNReal.measurable_toReal.comp hGr_meas)).pow_const 2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.mono' (integrableOn_const (C := M ^ 2) measure_Ioc_lt_top.ne)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hSr_nonneg r) (hM r ⟨hr.1.le, hr.2⟩) 2
  have hφ_sub_integral : ∀ a b, 0 < a → a ≤ b →
      (φ (u a)).toReal - (φ (u b)).toReal = ∫ r in a..b, Sr r ^ 2 := by
    intro a b ha hab
    have hEa := hE_slope a ha
    have hEb := hE_slope b (ha.trans_le hab)
    have hsplit : ∫⁻ r in Ioc 0 b, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) =
        (∫⁻ r in Ioc 0 a, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) +
        ∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc ha.le hab]
    have hfin_ab : ∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_left ha.le)) hEb.1
    have hdiff_enn : (φ (u a)).toReal - (φ (u b)).toReal =
        (∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal := by
      have h1 := ENNReal.toReal_add hEa.1.ne hfin_ab.ne
      rw [← hsplit] at h1
      linarith [hEa.2, hEb.2]
    rw [hdiff_enn, intervalIntegral.integral_of_le hab]
    have hae_ab : (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioc a b)]
        (fun r => ENNReal.ofReal (Sr r ^ 2)) := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (show Ioc a b ⊆ Ioi 0 from fun _ hr => ha.trans hr.1) hae_slope_Gr
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
      rw [hr_eq, ← hSr_eq_enn r (ha.trans hr.1), ENNReal.rpow_two, ENNReal.ofReal_pow (hSr_nonneg r)]
    rw [lintegral_congr_ae hae_ab]
    have hInt_Ioc : IntegrableOn (fun r => Sr r ^ 2) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hSr_int a b ha hab)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_Ioc (Eventually.of_forall fun r => sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r _ => sq_nonneg _)]
  -- Distance bound: for `0 < s ≤ t`, `dist (u s) (u t) ≤ ∫ r in s..t, Sr r`
  have hdist_le_Sr : ∀ s t, 0 < s → s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, Sr r := by
    intro s t hs hst
    have h1 := edist_le_lintegral_metricDeriv_of_curve hcurve hs hst
    have hae_st : metricDeriv u =ᵐ[volume.restrict (Ioc s t)] (fun r => ENNReal.ofReal (Sr r)) := by
      have hsub1 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc s t ⊆ Ioi 0 from fun _ hr => hs.trans hr.1) hae_eq_md
      have hsub2 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc s t ⊆ Ioi 0 from fun _ hr => hs.trans hr.1) hae_slope_Gr
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub1, hsub2] with r hr h1 h2
      rw [h1, h2, ← hSr_eq_enn r (hs.trans hr.1)]
    rw [lintegral_congr_ae hae_st] at h1
    obtain ⟨M, hM0, hM⟩ := hSr_bdd_on s t hs hst
    have hmeas_Sr : Measurable Sr :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (ENNReal.measurable_toReal.comp hGr_meas)
    have hInt_Sr : IntegrableOn Sr (Ioc s t) := by
      refine Integrable.mono' (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
        hmeas_Sr.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (hSr_nonneg r)]
      exact hM r ⟨hr.1.le, hr.2⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_Sr (Eventually.of_forall hSr_nonneg),
      edist_dist, ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioc
        fun r _ => hSr_nonneg r)] at h1
    rwa [intervalIntegral.integral_of_le hst]
  -- (1) Local Lipschitz on `(0, ∞)`
  have hlip : ∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b) := by
    intro a b ha hab
    obtain ⟨M, hM0, hM⟩ := hSr_bdd_on a b ha hab
    refine ⟨⟨M, hM0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    have hpair : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → dist (u s) (u t) ≤ M * (t - s) := by
      intro s t hs ht hst
      have h1 := hdist_le_Sr s t (ha.trans_le hs.1) hst
      have hmeas_Sr : Measurable Sr :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (ENNReal.measurable_toReal.comp hGr_meas)
      have hInt_Sr : IntervalIntegrable Sr volume s t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
        refine Integrable.mono' (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
          hmeas_Sr.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (hSr_nonneg r)]
        exact hM r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
      calc dist (u s) (u t)
          ≤ ∫ r in s..t, Sr r := h1
        _ ≤ ∫ _ in s..t, M := by
            rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
            refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hInt_Sr)
              (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
              hM r ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
        _ = M * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rcases le_total x y with hxy | hyx
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
      exact hpair x y hx hy hxy
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]
      exact hpair y x hy hx hyx
  -- (2) Right-derivative squeeze at every `t > 0`!
  have hpointwise : ∀ t > 0,
      metricSlope φ (u t) < ⊤ ∧
      (metricSlope φ (u t)).toReal = Sr t ∧
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (metricSlope φ (u t)).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ 2)) (Ici t) t := by
    intro t ht
    -- `limsup_{s ↓ t} dist (u s) (u t) / (s - t) ≤ Sr t`
    have hlimsup_d : Filter.limsup (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) ≤
        ENNReal.ofReal (Sr t ^ ((2 : ℝ).conjExponent - 1)) := by
      rw [h2conj, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          Filter.limsup (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) ≤
            ENNReal.ofReal (Sr t + ε) := by
        intro ε hε
        have hSr_ev := (hSr_right_cont t ht).eventually (gt_mem_nhds (show Sr t < Sr t + ε by linarith))
        obtain ⟨b₁, hb₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hSr_ev
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Ioo_mem_nhdsGT hb₁] with s hs
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (sub_pos.2 hs.1), dist_comm]
        have h1 := hdist_le_Sr t s ht hs.1.le
        have hmeas_Sr : Measurable Sr :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (ENNReal.measurable_toReal.comp hGr_meas)
        have hInt_Sr : IntervalIntegrable Sr volume t s := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le]
          refine Integrable.mono' (integrableOn_const (C := Sr t + ε) measure_Ioc_lt_top.ne)
            hmeas_Sr.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (hSr_nonneg r)]
          exact (hIoo ⟨hr.1, hr.2.trans_lt hs.2⟩).le
        calc dist (u t) (u s)
            ≤ ∫ r in t..s, Sr r := h1
          _ ≤ ∫ _ in t..s, (Sr t + ε) := by
              rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
              refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).1 hInt_Sr)
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
                (hIoo ⟨hr.1, hr.2.trans_lt hs.2⟩).le
          _ = (Sr t + ε) * (s - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hcont_eps : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (Sr t + ε)) 0 :=
        ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
      have hlim_eps : Tendsto (fun ε : ℝ => ENNReal.ofReal (Sr t + ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Sr t))) := by
        simpa using hcont_eps.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim_eps (Filter.eventually_of_mem self_mem_nhdsWithin hle_eps)
    -- Right derivative of `s ↦ (φ (u s)).toReal` is `-(Sr t)^2`
    have hderiv_Sr : HasDerivWithinAt (fun s => (φ (u s)).toReal) (-(Sr t ^ (2 : ℝ).conjExponent)) (Ici t) t := by
      have hInt_ex : ∃ δ > 0, ∀ x ∈ Icc t (t + δ), IntervalIntegrable (fun r => -(Sr r ^ 2)) volume t x :=
        ⟨1, zero_lt_one, fun x hx => (hSr_int t x ht hx.1).neg⟩
      have htend_sq : Tendsto (fun r => -(Sr r ^ 2)) (𝓝[>] t) (𝓝 (-(Sr t ^ 2))) :=
        ((hSr_right_cont t ht).pow 2).neg
      have h1 := hasDerivWithinAt_integral_of_tendsto_nhdsGT hInt_ex htend_sq
      have h2 := h1.const_add (φ (u t)).toReal
      rw [h2conj, Real.rpow_two]
      refine h2.congr (fun s (hs : t ≤ s) => ?_) (by simp)
      rw [intervalIntegral.integral_neg, ← hφ_sub_integral t s ht hs]; ring
    have hdom_ev : ∀ᶠ s in 𝓝[>] t, u s ∈ dom φ :=
      Eventually.mono self_mem_nhdsWithin fun s (hs : t < s) => hdom_all s (ht.trans hs)
    have hcont_right : Tendsto u (𝓝[>] t) (𝓝 (u t)) :=
      (hu_cont t ht).tendsto.mono_left (nhdsWithin_mono _ fun s hs => ht.trans hs)
    obtain ⟨hlt, heq, hd, hder⟩ := right_deriv_squeeze hnb hp2 (hSr_nonneg t) (hdom_all t ht)
      hdom_ev hcont_right (hms_le_Sr t ht) hlimsup_d hderiv_Sr
    rw [h2conj, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← heq] at hd
    rw [h2conj, Real.rpow_two] at hder
    exact ⟨hlt, heq, hd, hder⟩
  have hms_lt_all : ∀ t > 0, metricSlope φ (u t) < ⊤ := fun t ht => (hpointwise t ht).1
  have hms_eq_Sr : ∀ t > 0, (metricSlope φ (u t)).toReal = Sr t := fun t ht => (hpointwise t ht).2.1
  -- `e^{λ t} |∂φ|(u t) = (Gr t).toReal` on `(0, ∞)`
  have hexp_ms_eq_Gr : ∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal = (Gr t).toReal := by
    intro t ht
    rw [hms_eq_Sr t ht]
    dsimp only [Sr]
    rw [← mul_assoc, ← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]
  -- (3) Monotonicity & right-continuity of `e^{λ t} |∂φ|(u t)`
  have hanti_ms : AntitoneOn (fun t => Real.exp (lam * t) * (metricSlope φ (u t)).toReal) (Ioi 0) := by
    intro s hs t ht hst
    dsimp only
    rw [hexp_ms_eq_Gr s hs, hexp_ms_eq_Gr t ht]
    exact ENNReal.toReal_mono (hGr_lt_top s hs).ne (rightLimitAntitone_antitone G hst)
  have hrcont_ms : ∀ t > 0, ContinuousWithinAt (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (Ioi t) t := by
    intro t ht
    rw [ContinuousWithinAt, hexp_ms_eq_Gr t ht]
    refine (hGr_right_cont t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    exact (hexp_ms_eq_Gr s (ht.trans hs)).symm
  -- (4) Corrected convexity of `F(t) = e^{2 min(λ, 0) t} (φ(uExt t) - φ̄)` on `[0, T]`
  have hconvex_E : ∀ T > 0, ∀ φBar : ℝ, φBar ≤ (φ u₀).toReal →
      (∀ t ∈ Ioc 0 T, φBar ≤ (φ (u t)).toReal) →
      ConvexOn ℝ (Icc 0 T) (fun t => Real.exp (2 * min lam 0 * t) * ((φ (uExt t)).toReal - φBar)) := by
    intro T hT φBar hBar0 hBarT
    set μ : ℝ := min lam 0
    have hμ0 : μ ≤ 0 := min_le_right _ _
    have hμlam : μ ≤ lam := min_le_left _ _
    set F : ℝ → ℝ := fun t => Real.exp (2 * μ * t) * ((φ (uExt t)).toReal - φBar)
    set g : ℝ → ℝ := fun t => Real.exp (2 * μ * t) *
      (-(Sr t ^ 2) + 2 * μ * ((φ (uExt t)).toReal - φBar))
    -- First show `φ ∘ uExt` is continuous at `0` from the right: `(φ (u t)).toReal → (φ u₀).toReal`
    have hφ_lim0 : Tendsto (fun t => (φ (uExt t)).toReal) (𝓝[>] 0) (𝓝 (φ u₀).toReal) := by
      have h1 : Tendsto (fun t => (∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal)
          (𝓝[>] 0) (𝓝 0) := by
        have hfinT := (hE_slope T hT).1
        have hmeas_sq : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ))
            (volume.restrict (Ioc 0 T)) := by
          have hae_sub := ae_restrict_of_ae_restrict_of_subset
            (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
          refine (Measurable.aemeasurable ?_).congr (hae_sub.mono fun r hr => congrArg (· ^ (2 : ℝ)) hr.symm)
          exact ((ENNReal.continuous_ofReal.measurable.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul hGr_meas).pow_const _
        have hIntT : IntegrableOn (fun r => ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal) (Ioc 0 T) :=
          integrable_toReal_of_lintegral_ne_top hmeas_sq hfinT.ne
        have hIcc : IntegrableOn (fun r => ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal) (uIcc 0 T) := by
          rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hIntT
        have hc := intervalIntegral.continuousOn_primitive_interval hIcc 0 left_mem_uIcc
        rw [uIcc_of_le hT.le] at hc
        have hlim_int : Tendsto (fun t => ∫ r in (0 : ℝ)..t, ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal)
            (𝓝[>] 0) (𝓝 0) := by
          have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
            rw [← nhdsWithin_Ioo_eq_nhdsGT hT]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
          have h2 := hc.tendsto.mono_left hsub_nhds
          simpa using h2
        refine hlim_int.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        rw [intervalIntegral.integral_of_le ht.1.le,
          integral_toReal (hmeas_sq.mono_set (Ioc_subset_Ioc_right ht.2.le))
            (ae_lt_top' (hmeas_sq.mono_set (Ioc_subset_Ioc_right ht.2.le)) (hE_slope t ht.1).1.ne)]
      have h2 := (tendsto_const_nhds (x := (φ u₀).toReal)).sub h1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [huExt_eq t ht]; linarith [(hE_slope t ht).2]
    -- Show `g` is `MonotoneOn` on `Ioo 0 T`
    have hg_mono : MonotoneOn g (Ioo 0 T) := by
      intro s hs t ht hst
      dsimp only [g]
      -- Term 1: `-e^{2 μ t} Sr(t)^2` is nondecreasing since `μ ≤ λ`
      have hterm1 : -(Real.exp (2 * μ * s) * Sr s ^ 2) ≤ -(Real.exp (2 * μ * t) * Sr t ^ 2) := by
        have hle : Real.exp (2 * μ * t) * Sr t ^ 2 ≤ Real.exp (2 * μ * s) * Sr s ^ 2 := by
          have h1 : Real.exp (2 * μ * t) * Sr t ^ 2 =
              Real.exp (2 * (μ - lam) * t) * (Real.exp (lam * t) * Sr t) ^ 2 := by
            have he : Real.exp (2 * μ * t) =
                Real.exp (2 * (μ - lam) * t) * Real.exp (lam * t) ^ 2 := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
            rw [he]; ring
          have h2 : Real.exp (2 * μ * s) * Sr s ^ 2 =
              Real.exp (2 * (μ - lam) * s) * (Real.exp (lam * s) * Sr s) ^ 2 := by
            have he : Real.exp (2 * μ * s) =
                Real.exp (2 * (μ - lam) * s) * Real.exp (lam * s) ^ 2 := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
            rw [he]; ring
          rw [h1, h2]
          have hexp : Real.exp (2 * (μ - lam) * t) ≤ Real.exp (2 * (μ - lam) * s) :=
            Real.exp_le_exp.2 (by nlinarith)
          have hms : Real.exp (lam * t) * Sr t ≤ Real.exp (lam * s) * Sr s := by
            rw [← hms_eq_Sr t ht.1, ← hms_eq_Sr s hs.1]
            exact hanti_ms hs.1 ht.1 hst
          exact mul_le_mul hexp (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hSr_nonneg t)) hms 2)
            (sq_nonneg _) (Real.exp_pos _).le
        linarith
      -- Term 2: `2 μ e^{2 μ t} (φ(u t) - φ̄)` is nondecreasing since `μ ≤ 0`, `φ ∘ u` is nonincreasing, `φ(u t) - φ̄ ≥ 0`
      have hterm2 : 2 * μ * (Real.exp (2 * μ * s) * ((φ (uExt s)).toReal - φBar)) ≤
          2 * μ * (Real.exp (2 * μ * t) * ((φ (uExt t)).toReal - φBar)) := by
        have hφ_anti : (φ (uExt t)).toReal - φBar ≤ (φ (uExt s)).toReal - φBar := by
          rw [huExt_eq s hs.1, huExt_eq t ht.1]
          have := hφ_sub_integral s t hs.1 hst
          have hnn : 0 ≤ ∫ r in s..t, Sr r ^ 2 :=
            intervalIntegral.integral_nonneg hst fun r _ => sq_nonneg _
          linarith
        have hφ_nn : 0 ≤ (φ (uExt t)).toReal - φBar := by
          rw [huExt_eq t ht.1]; linarith [hBarT t ⟨ht.1, ht.2.le⟩]
        have hexp : Real.exp (2 * μ * t) ≤ Real.exp (2 * μ * s) :=
          Real.exp_le_exp.2 (by nlinarith)
        have hprod : Real.exp (2 * μ * t) * ((φ (uExt t)).toReal - φBar) ≤
            Real.exp (2 * μ * s) * ((φ (uExt s)).toReal - φBar) :=
          mul_le_mul hexp hφ_anti hφ_nn (Real.exp_pos _).le
        nlinarith
      nlinarith
    -- On every `[a, b] ⊂ (0, T]`, `F b - F a = ∫ r in a..b, g r` via `integral_exp_mul_sub_of_bdd`
    have hF_FTC : ∀ a b, 0 < a → a ≤ b → b ≤ T →
        IntervalIntegrable g volume a b ∧ F b - F a = ∫ r in a..b, g r := by
      intro a b ha hab _
      obtain ⟨M, hM0, hM⟩ := hSr_bdd_on a b ha hab
      exact integral_exp_mul_sub_of_bdd (v := fun r => (φ (uExt r)).toReal - φBar)
        (w := fun r => -(Sr r ^ 2)) (c := 2 * μ) (M := M ^ 2) hab (sq_nonneg M)
        (hSr_int a b ha hab).neg
        (fun r hr => by
          rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hSr_nonneg r) (hM r hr) 2)
        (fun x hx => by
          rw [intervalIntegral.integral_neg, huExt_eq x (ha.trans_le hx.1), huExt_eq a ha,
            ← hφ_sub_integral a x ha hx.1]; ring)
    -- Convexity on `[a, T]` for every `0 < a < T`, then send `a ↓ 0` using `F(a) → F(0)`!
    have hconv_pos : ∀ a, 0 < a → a ≤ T → ConvexOn ℝ (Icc a T) F := fun a ha haT =>
      convexOn_Icc_of_integral_monotoneOn haT (hF_FTC a T ha haT le_rfl).1
        (hg_mono.mono (Ioo_subset_Ioo ha.le le_rfl))
        (fun x hx => (hF_FTC a x ha hx.1 hx.2).2)
    refine ⟨convex_Icc 0 T, fun x hx y hy u_c v_c hu_c hv_c huv => ?_⟩
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le hu_c with rfl | hu_pos
    · simp [show v_c = 1 by linarith]
    rcases eq_or_lt_of_le hv_c with rfl | hv_pos
    · simp [show u_c = 1 by linarith]
    have hF_lim0 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := by
      dsimp only [F]
      rw [huExt_zero, mul_zero, Real.exp_zero]
      have h1 := ((Real.continuous_exp.comp
        ((continuous_const (y := 2 * μ)).mul continuous_id)).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).mul (hφ_lim0.sub_const φBar)
      simpa using h1
    have hF_cont_pos : ContinuousOn F (Ioc 0 T) := by
      intro t ht
      have hInt_Icc : IntegrableOn g (uIcc (t / 2) T) := by
        rw [uIcc_of_le (by linarith [ht.1, ht.2]), integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1, ht.2])).1
          (hF_FTC (t / 2) T (half_pos ht.1) (by linarith [ht.1, ht.2]) le_rfl).1
      have hc := intervalIntegral.continuousOn_primitive_interval hInt_Icc
      rw [uIcc_of_le (by linarith [ht.1, ht.2])] at hc
      have hF_eq_Icc : ∀ s ∈ Icc (t / 2) T, F s = F (t / 2) + ∫ r in (t / 2)..s, g r := fun s hs => by
        linarith [(hF_FTC (t / 2) s (half_pos ht.1) hs.1 hs.2).2]
      have h1 : ContinuousWithinAt F (Icc (t / 2) T) t :=
        ((continuousOn_const.add hc).congr hF_eq_Icc) t ⟨by linarith [ht.1], ht.2⟩
      exact h1.mono_of_mem_nhdsWithin (mem_nhdsWithin.2
        ⟨Ioi (t / 2), isOpen_Ioi, show t / 2 < t by linarith [ht.1], fun s ⟨hs1, hs2⟩ => ⟨hs1.le, hs2.2⟩⟩)
    -- Approximate `x, y` from `(0, T]` if either is `0`
    have hpair0 : ∀ y' ∈ Ioc 0 T, F (u_c * 0 + v_c * y') ≤ u_c * F 0 + v_c * F y' := by
      intro y' hy'
      have hcomb_pos : 0 < v_c * y' := mul_pos hv_pos hy'.1
      have hcomb_le : v_c * y' ≤ T := by nlinarith [hy'.2, hu_pos]
      have hlim_L : Tendsto (fun a : ℝ => F (u_c * a + v_c * y')) (𝓝[>] 0) (𝓝 (F (v_c * y'))) := by
        have hlin : Tendsto (fun a : ℝ => u_c * a + v_c * y') (𝓝[>] 0) (𝓝[Ioc 0 T] (v_c * y')) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have : Tendsto (fun a : ℝ => u_c * a + v_c * y') (𝓝 0) (𝓝 (u_c * 0 + v_c * y')) :=
              ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hy'.1] with a ha
            exact ⟨by nlinarith [ha.1], by nlinarith [ha.2, hy'.2]⟩
        exact (hF_cont_pos (v_c * y') ⟨hcomb_pos, hcomb_le⟩).tendsto.comp hlin
      have hlim_R : Tendsto (fun a : ℝ => u_c * F a + v_c * F y') (𝓝[>] 0) (𝓝 (u_c * F 0 + v_c * F y')) :=
        (hF_lim0.const_mul u_c).add tendsto_const_nhds
      rw [mul_zero, zero_add]
      refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
      filter_upwards [Ioo_mem_nhdsGT hy'.1] with a ha
      exact hconv_pos a ha.1 (ha.2.le.trans hy'.2) |>.2 ⟨le_rfl, ha.2.le.trans hy'.2⟩
        ⟨ha.2.le, hy'.2⟩ hu_c hv_c huv
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simp [show u_c * F 0 + v_c * F 0 = (u_c + v_c) * F 0 by ring, huv]
      · exact hpair0 y ⟨hy_pos, hy.2⟩
    · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · have hcomb_pos : 0 < u_c * x := mul_pos hu_pos hx_pos
        have hcomb_le : u_c * x ≤ T := by nlinarith [hx.2, hv_pos]
        have hlim_L : Tendsto (fun a : ℝ => F (u_c * x + v_c * a)) (𝓝[>] 0) (𝓝 (F (u_c * x))) := by
          have hlin : Tendsto (fun a : ℝ => u_c * x + v_c * a) (𝓝[>] 0) (𝓝[Ioc 0 T] (u_c * x)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have : Tendsto (fun a : ℝ => u_c * x + v_c * a) (𝓝 0) (𝓝 (u_c * x + v_c * 0)) :=
                (continuous_const.add (continuous_const.mul continuous_id)).tendsto 0
              simpa using this.mono_left nhdsWithin_le_nhds
            · filter_upwards [Ioo_mem_nhdsGT hx_pos] with a ha
              exact ⟨by nlinarith [ha.1], by nlinarith [ha.2, hx.2]⟩
          exact (hF_cont_pos (u_c * x) ⟨hcomb_pos, hcomb_le⟩).tendsto.comp hlin
        have hlim_R : Tendsto (fun a : ℝ => u_c * F x + v_c * F a) (𝓝[>] 0) (𝓝 (u_c * F x + v_c * F 0)) :=
          tendsto_const_nhds.add (hF_lim0.const_mul v_c)
        rw [mul_zero, add_zero]
        refine le_of_tendsto_of_tendsto hlim_L hlim_R ?_
        filter_upwards [Ioo_mem_nhdsGT hx_pos] with a ha
        exact hconv_pos a ha.1 (ha.2.le.trans hx.2) |>.2 ⟨ha.2.le, hx.2⟩
          ⟨le_rfl, ha.2.le.trans hx.2⟩ hu_c hv_c huv
      · set m : ℝ := min x y
        exact (hconv_pos m (lt_min hx_pos hy_pos) ((min_le_left _ _).trans hx.2)).2
          ⟨min_le_left _ _, hx.2⟩ ⟨min_le_right _ _, hy.2⟩ hu_c hv_c huv
  -- (5) Quantitative bound (2.4.23): `(T/2) |∂φ|²(u T) ≤ e^{2 λ⁻ T} (φ(u₀) - φ_T(u₀))`
  have hbound_2423 : ∀ T > 0, ENNReal.ofReal (T / 2 * (metricSlope φ (u T)).toReal ^ 2) ≤
      ENNReal.ofReal (Real.exp (2 * max (-lam) 0 * T)) * (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal := by
    intro T hT
    -- `T / 2 * e^{-2 λ⁻ T} * |∂φ|²(u T) ≤ (1/2) ∫_{(0, T]} |∂φ|(u)^2`
    have h1 : ENNReal.ofReal (T / 2 * Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2) ≤
        (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) / ENNReal.ofReal 2 := by
      have hpw : ∀ r ∈ Ioc 0 T,
          ENNReal.ofReal (Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2) ≤
            ENNReal.ofReal (Sr r ^ 2) := by
        intro r hr
        refine ENNReal.ofReal_le_ofReal ?_
        have hanti := hanti_ms hr.1 hT hr.2
        dsimp only at hanti
        rw [hms_eq_Sr r hr.1] at hanti
        have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (EReal.toReal_nonneg (metricSlope_nonneg φ _))) hanti 2
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
        push_cast at hsq
        rw [← mul_assoc, ← mul_assoc] at hsq
        have hfactor : Real.exp (-2 * max (-lam) 0 * T) ≤ Real.exp (2 * lam * (T - r)) := by
          refine Real.exp_le_exp.2 ?_
          by_cases hlam : 0 ≤ lam
          · rw [max_eq_right (by linarith)]; nlinarith [hr.2]
          · rw [max_eq_left (by linarith)]; nlinarith [hr.1]
        have h2 : Real.exp (2 * lam * (T - r)) * (metricSlope φ (u T)).toReal ^ 2 ≤ Sr r ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-(2 * lam * r))).le
          have hL : Real.exp (-(2 * lam * r)) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) =
              Real.exp (2 * lam * (T - r)) * (metricSlope φ (u T)).toReal ^ 2 := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          have hR : Real.exp (-(2 * lam * r)) * (Real.exp (2 * lam * r) * Sr r ^ 2) = Sr r ^ 2 := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          linarith
        exact (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)).trans h2
      have hae_T : (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioc 0 T)]
          (fun r => ENNReal.ofReal (Sr r ^ 2)) := by
        have hsub := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
        rw [hr_eq, ← hSr_eq_enn r hr.1, ENNReal.rpow_two, ENNReal.ofReal_pow (hSr_nonneg r)]
      rw [lintegral_congr_ae hae_T]
      have hlint : ENNReal.ofReal T *
            ENNReal.ofReal (Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2) ≤
          ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Sr r ^ 2) := by
        calc ENNReal.ofReal T *
              ENNReal.ofReal (Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2)
            = ∫⁻ _ in Ioc 0 T,
                ENNReal.ofReal (Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2) := by
              rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm]
          _ ≤ ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Sr r ^ 2) :=
              setLIntegral_mono_ae (by exact (ENNReal.continuous_ofReal.measurable.comp
                (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
                  (ENNReal.measurable_toReal.comp hGr_meas)).pow_const 2)).aemeasurable)
                (Eventually.of_forall hpw)
      have hdiv := ENNReal.div_le_div_right hlint (ENNReal.ofReal 2)
      refine le_trans ?_ hdiv
      rw [← ENNReal.ofReal_mul hT.le, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    -- `(1/2) ∫_{(0, T]} |∂φ|(u)^2 ≤ (φ u₀ - φ_T(u₀)).toENNReal`
    have h2 : (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) / ENNReal.ofReal 2 ≤
        (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal := by
      -- By Hölder (Cauchy–Schwarz): `d(u₀, u T)^2 / (2 T) ≤ (1/2) ∫_{(0, T]} |u'|^2`
      have hmeas_md : AEMeasurable (metricDeriv u) (volume.restrict (Ioc 0 T)) := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
        refine (Measurable.aemeasurable ?_).congr
          ((hsub1.and hsub2).mono fun r ⟨h1, h2⟩ => (h1.trans h2).symm)
        exact (ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul hGr_meas
      have hCS : ENNReal.ofReal (dist u₀ (u T) ^ 2 / (2 * T)) ≤
          (∫⁻ r in Ioc 0 T, metricDeriv u r ^ (2 : ℝ)) / ENNReal.ofReal 2 := by
        have hd := edist_zero_le_lintegral_metricDeriv hlim hcurve hT
        have hH := lintegral_rpow_le_mul_lintegral hmeas_md hp2
        have hpow_d := ENNReal.rpow_le_rpow hd (by norm_num : (0 : ℝ) ≤ 2)
        have hcomb := hpow_d.trans hH
        rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg,
          show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hcomb
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        -- Direct algebraic rearrangement in `ℝ≥0∞`
        have hle2 : ENNReal.ofReal (dist u₀ (u T) ^ 2) / (ENNReal.ofReal 2 * ENNReal.ofReal T) ≤
            (∫⁻ r in Ioc 0 T, metricDeriv u r ^ (2 : ℝ)) / ENNReal.ofReal 2 := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 hT).ne'))
            (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
          calc ENNReal.ofReal (dist u₀ (u T) ^ 2)
              ≤ ENNReal.ofReal T * ∫⁻ r in Ioc 0 T, metricDeriv u r ^ (2 : ℝ) := hcomb
            _ = (∫⁻ r in Ioc 0 T, metricDeriv u r ^ (2 : ℝ)) / ENNReal.ofReal 2 *
                  (ENNReal.ofReal 2 * ENNReal.ofReal T) := by
                rw [mul_comm (ENNReal.ofReal 2), ← mul_assoc, mul_comm _ (ENNReal.ofReal T),
                  mul_assoc, ENNReal.div_mul_cancel (by norm_num) ENNReal.ofReal_ne_top]
        simpa [ENNReal.div_eq_inv_mul] using hle2
      have hmd_eq_ms : ∫⁻ r in Ioc 0 T, metricDeriv u r ^ (2 : ℝ) =
          ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) :=
        lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md).mono
          fun r hr => congrArg (· ^ (2 : ℝ)) hr)
      rw [hmd_eq_ms] at hCS
      have hfinT := (hE_slope T hT).1
      have hdiff_R : (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal / 2 ≤
          (φ u₀).toReal - ((φ (u T)).toReal + dist u₀ (u T) ^ 2 / (2 * T)) := by
        have hCS_R : dist u₀ (u T) ^ 2 / (2 * T) ≤
            (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal / 2 := by
          rw [← ENNReal.ofReal_toReal hfinT.ne, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
            ENNReal.ofReal_le_ofReal_iff (div_nonneg ENNReal.toReal_nonneg (by norm_num))] at hCS
          exact hCS
        linarith [(hE_slope T hT).2]
      have hmy_le : moreauYosidaP φ 2 T u₀ ≤ mmFunctionalP φ 2 T u₀ (u T) := iInf_le _ (u T)
      have hdiff_E : (((∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal / 2 : ℝ) : EReal) ≤
          φ u₀ - moreauYosidaP φ 2 T u₀ := by
        refine le_trans ?_ (EReal.sub_le_sub (le_refl (φ u₀)) hmy_le)
        rw [mmFunctionalP_two, mmFunctional]
        conv_rhs => rw [← EReal.coe_toReal hu₀.ne (hnb _), ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
          ← EReal.coe_add, ← EReal.coe_sub]
        rw [EReal.coe_le_coe_iff]
        exact hdiff_R
      have hto := EReal.toENNReal_le_toENNReal hdiff_E
      rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_toReal hfinT.ne] at hto
      exact hto
    have hcomb := h1.trans h2
    have hmul := mul_le_mul_right hcomb (ENNReal.ofReal (Real.exp (2 * max (-lam) 0 * T)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
    refine le_trans ?_ hmul
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp1 : Real.exp (2 * max (-lam) 0 * T) * Real.exp (-2 * max (-lam) 0 * T) = 1 := by
      rw [← Real.exp_add, show 2 * max (-lam) 0 * T + -2 * max (-lam) 0 * T = 0 by ring, Real.exp_zero]
    calc T / 2 * (metricSlope φ (u T)).toReal ^ 2
        = T / 2 * (Real.exp (2 * max (-lam) 0 * T) * Real.exp (-2 * max (-lam) 0 * T)) *
            (metricSlope φ (u T)).toReal ^ 2 := by rw [hexp1, mul_one]
      _ = Real.exp (2 * max (-lam) 0 * T) *
            (T / 2 * Real.exp (-2 * max (-lam) 0 * T) * (metricSlope φ (u T)).toReal ^ 2) := by ring
  -- (6) Quantitative bound (2.4.24): `T |∂φ|²(u T) ≤ (1 + 2 λ⁺ T) e^{-2 λ T} (φ(u₀) - inf φ)`
  have hbound_2424 : ∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ 2 ≤
        (1 + 2 * max lam 0 * T) * Real.exp (-2 * lam * T) *
          ((φ u₀).toReal - (⨅ v : X, φ v).toReal) := by
    intro T hT hinf_bot
    set φBar : ℝ := (⨅ v : X, φ v).toReal
    have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u₀).trans_lt hu₀
    have hBar_le : ∀ w ∈ dom φ, φBar ≤ (φ w).toReal := fun w hw => by
      have h1 : ⨅ v : X, φ v ≤ φ w := iInf_le φ w
      rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', ← EReal.coe_toReal hw.ne (hnb w),
        EReal.coe_le_coe_iff] at h1
      exact h1
    by_cases hlam : 0 ≤ lam
    · -- `λ ≥ 0`: integrate `d/dt [e^{2 λ t} (φ(u t) - φBar)]` via `integral_exp_mul_sub_of_bdd`
      rw [max_eq_left hlam]
      have hφ_lim0 : Tendsto (fun t => (φ (u t)).toReal) (𝓝[>] 0) (𝓝 (φ u₀).toReal) := by
        have h1 : Tendsto (fun t => (∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal)
            (𝓝[>] 0) (𝓝 0) := by
          have hfinT := (hE_slope T hT).1
          have hmeas_sq : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ))
              (volume.restrict (Ioc 0 T)) := by
            have hae_sub := ae_restrict_of_ae_restrict_of_subset
              (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
            refine (Measurable.aemeasurable ?_).congr (hae_sub.mono fun r hr => congrArg (· ^ (2 : ℝ)) hr.symm)
            exact ((ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul hGr_meas).pow_const _
          have hIntT : IntegrableOn (fun r => ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal) (Ioc 0 T) :=
            integrable_toReal_of_lintegral_ne_top hmeas_sq hfinT.ne
          have hIcc : IntegrableOn (fun r => ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal) (uIcc 0 T) := by
            rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hIntT
          have hc := intervalIntegral.continuousOn_primitive_interval hIcc 0 left_mem_uIcc
          rw [uIcc_of_le hT.le] at hc
          have hlim_int : Tendsto (fun t => ∫ r in (0 : ℝ)..t, ((metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal)
              (𝓝[>] 0) (𝓝 0) := by
            have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
              rw [← nhdsWithin_Ioo_eq_nhdsGT hT]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
            have h2 := hc.tendsto.mono_left hsub_nhds
            simpa using h2
          refine hlim_int.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hT] with t ht
          rw [intervalIntegral.integral_of_le ht.1.le,
            integral_toReal (hmeas_sq.mono_set (Ioc_subset_Ioc_right ht.2.le))
              (ae_lt_top' (hmeas_sq.mono_set (Ioc_subset_Ioc_right ht.2.le)) (hE_slope t ht.1).1.ne)]
        have h2 := (tendsto_const_nhds (x := (φ u₀).toReal)).sub h1
        rw [sub_zero] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        linarith [(hE_slope t ht).2]
      have hFTC_lam : ∀ a b, 0 < a → a ≤ b →
          IntervalIntegrable (fun r => Real.exp (2 * lam * r) * (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar))) volume a b ∧
          Real.exp (2 * lam * b) * ((φ (u b)).toReal - φBar) -
              Real.exp (2 * lam * a) * ((φ (u a)).toReal - φBar) =
            ∫ r in a..b, Real.exp (2 * lam * r) * (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar)) := by
        intro a b ha hab
        obtain ⟨M, hM0, hM⟩ := hSr_bdd_on a b ha hab
        exact integral_exp_mul_sub_of_bdd (v := fun r => (φ (u r)).toReal - φBar)
          (w := fun r => -(Sr r ^ 2)) (c := 2 * lam) (M := M ^ 2) hab (sq_nonneg M)
          (hSr_int a b ha hab).neg
          (fun r hr => by
            rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hSr_nonneg r) (hM r hr) 2)
          (fun x hx => by rw [intervalIntegral.integral_neg, ← hφ_sub_integral a x ha hx.1]; ring)
      -- `e^{2 λ t} (φ(u t) - φBar) ≤ φ(u₀) - φBar` for all `t > 0`
      have hdecay : ∀ t > 0, Real.exp (2 * lam * t) * ((φ (u t)).toReal - φBar) ≤ (φ u₀).toReal - φBar := by
        intro t ht
        rcases eq_or_lt_of_le hlam with rfl | hlam_pos
        · simp only [mul_zero, zero_mul, Real.exp_zero, one_mul]
          linarith [(hE_slope t ht).2,
            ENNReal.toReal_nonneg (a := ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ))]
        · have hanti_a : ∀ a, 0 < a → a ≤ t →
              Real.exp (2 * lam * t) * ((φ (u t)).toReal - φBar) ≤
                Real.exp (2 * lam * a) * ((φ (u a)).toReal - φBar) := by
            intro a ha hat
            have hftc := (hFTC_lam a t ha hat).2
            have hnonpos : ∫ r in a..t, Real.exp (2 * lam * r) *
                (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar)) ≤ 0 := by
              rw [← neg_nonneg, ← intervalIntegral.integral_neg]
              refine intervalIntegral.integral_nonneg hat fun r hr => neg_nonneg.2 ?_
              refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
              have hPL := sub_iInf_le_metricSlope_sq_div hnb hconv hlam_pos (hdom_all r (ha.trans_le hr.1))
              have hms_lt := hms_lt_all r (ha.trans_le hr.1)
              have hms_nn : 0 ≤ (metricSlope φ (u r)).toReal :=
                EReal.toReal_nonneg (metricSlope_nonneg φ _)
              rw [← EReal.coe_toReal (hdom_all r (ha.trans_le hr.1)).ne (hnb _),
                ← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', ← EReal.coe_sub,
                EReal.toENNReal_of_ne_top hms_lt.ne, ← ENNReal.ofReal_pow hms_nn,
                ← ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 * lam),
                EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff] at hPL
              rw [← hms_eq_Sr r (ha.trans_le hr.1)]
              have := (le_div_iff₀ (by linarith : 0 < 2 * lam)).1 hPL
              linarith
            linarith
          have hlim_a : Tendsto (fun a => Real.exp (2 * lam * a) * ((φ (u a)).toReal - φBar))
              (𝓝[>] 0) (𝓝 ((φ u₀).toReal - φBar)) := by
            have h1 := ((Real.continuous_exp.comp
              ((continuous_const (y := 2 * lam)).mul continuous_id)).tendsto 0 |>.mono_left
              nhdsWithin_le_nhds).mul (hφ_lim0.sub_const φBar)
            simpa using h1
          exact ge_of_tendsto hlim_a (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht)
            fun a ha => hanti_a a ha.1 ha.2.le)
      -- For every `a ∈ (0, T)`, `(T - a) e^{2 λ T} |∂φ|²(u T) ≤ e^{2 λ a}(φ(u a) - φBar) + 2 λ (T - a)(φ(u₀) - φBar)`
      have hstep_a : ∀ a ∈ Ioo (0 : ℝ) T,
          (T - a) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) ≤
            Real.exp (2 * lam * a) * ((φ (u a)).toReal - φBar) +
              2 * lam * (T - a) * ((φ u₀).toReal - φBar) := by
        intro a ha
        have hftc := (hFTC_lam a T ha.1 ha.2.le).2
        have hE_cont : ContinuousOn (fun r => Real.exp (2 * lam * r)) (uIcc a T) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hInt1 : IntervalIntegrable (fun r => Real.exp (2 * lam * r) * Sr r ^ 2) volume a T :=
          (hSr_int a T ha.1 ha.2.le).continuousOn_mul hE_cont
        have hInt2 : IntervalIntegrable (fun r => Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar))) volume a T := by
          have h1 := (hFTC_lam a T ha.1 ha.2.le).1.add hInt1
          have heq : (fun r => Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar))) =
              (fun r => Real.exp (2 * lam * r) * (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar)) +
                Real.exp (2 * lam * r) * Sr r ^ 2) := by funext r; ring
          rwa [heq]
        have hsplit : ∫ r in a..T, Real.exp (2 * lam * r) * (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar)) =
            -(∫ r in a..T, Real.exp (2 * lam * r) * Sr r ^ 2) +
              ∫ r in a..T, Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar)) := by
          have hInt1n : IntervalIntegrable (fun r => -(Real.exp (2 * lam * r) * Sr r ^ 2)) volume a T := hInt1.neg
          have heq : (fun r => Real.exp (2 * lam * r) * (-(Sr r ^ 2) + 2 * lam * ((φ (u r)).toReal - φBar))) =
              (fun r => -(Real.exp (2 * lam * r) * Sr r ^ 2) +
                Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar))) := by funext r; ring
          rw [heq, intervalIntegral.integral_add hInt1n hInt2, intervalIntegral.integral_neg]
        have hlow1 : (T - a) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) ≤
            ∫ r in a..T, Real.exp (2 * lam * r) * Sr r ^ 2 := by
          calc (T - a) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2)
              = ∫ _ in a..T, (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
            _ ≤ ∫ r in a..T, Real.exp (2 * lam * r) * Sr r ^ 2 := by
                rw [intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le ha.2.le]
                refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).1 hInt1)
                  measurableSet_Ioc fun r hr => ?_
                have hanti := hanti_ms (ha.1.trans hr.1) hT hr.2
                dsimp only at hanti
                rw [hms_eq_Sr r (ha.1.trans hr.1)] at hanti
                have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
                  (EReal.toReal_nonneg (metricSlope_nonneg φ _))) hanti 2
                rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
                push_cast at hsq
                rwa [← mul_assoc, ← mul_assoc] at hsq
        have hup2 : ∫ r in a..T, Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar)) ≤
            2 * lam * (T - a) * ((φ u₀).toReal - φBar) := by
          calc ∫ r in a..T, Real.exp (2 * lam * r) * (2 * lam * ((φ (u r)).toReal - φBar))
              ≤ ∫ _ in a..T, (2 * lam * ((φ u₀).toReal - φBar)) := by
                rw [intervalIntegral.integral_of_le ha.2.le, intervalIntegral.integral_of_le ha.2.le]
                refine setIntegral_mono_on
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.2.le).1 hInt2)
                  (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr => ?_
                have hd := hdecay r (ha.1.trans hr.1)
                have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * lam by linarith)
                linarith
            _ = 2 * lam * (T - a) * ((φ u₀).toReal - φBar) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hnnT : 0 ≤ Real.exp (2 * lam * T) * ((φ (u T)).toReal - φBar) :=
          mul_nonneg (Real.exp_pos _).le (by linarith [hBar_le (u T) (hdom_all T hT)])
        linarith
      -- Send `a ↓ 0`
      have hlimL : Tendsto (fun a : ℝ => (T - a) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2))
          (𝓝[>] 0) (𝓝 (T * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2))) := by
        have h1 : Tendsto (fun a : ℝ => (T - a) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2))
            (𝓝[>] 0) (𝓝 ((T - 0) * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2))) :=
          ((tendsto_const_nhds (x := T)).sub
            (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _
        simpa only [sub_zero] using h1
      have hlimR : Tendsto (fun a : ℝ => Real.exp (2 * lam * a) * ((φ (u a)).toReal - φBar) +
            2 * lam * (T - a) * ((φ u₀).toReal - φBar))
          (𝓝[>] 0) (𝓝 ((1 + 2 * lam * T) * ((φ u₀).toReal - φBar))) := by
        have h1 := ((Real.continuous_exp.comp
          ((continuous_const (y := 2 * lam)).mul continuous_id)).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds).mul (hφ_lim0.sub_const φBar)
        have h3 := h1.add (((tendsto_const_nhds (x := 2 * lam)).mul
          (((continuous_const (y := T)).sub continuous_id).tendsto 0 |>.mono_left nhdsWithin_le_nhds)).mul_const
            ((φ u₀).toReal - φBar))
        simpa [show ((φ u₀).toReal - φBar) + 2 * lam * T * ((φ u₀).toReal - φBar) =
          (1 + 2 * lam * T) * ((φ u₀).toReal - φBar) by ring] using h3
      have hlim_le := le_of_tendsto_of_tendsto hlimL hlimR
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT) hstep_a)
      have hmul := mul_le_mul_of_nonneg_left hlim_le (Real.exp_pos (-2 * lam * T)).le
      have hexp1 : Real.exp (-2 * lam * T) * Real.exp (2 * lam * T) = 1 := by
        rw [← Real.exp_add, show -2 * lam * T + 2 * lam * T = 0 by ring, Real.exp_zero]
      have hL : Real.exp (-2 * lam * T) * (T * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2)) =
          T * (metricSlope φ (u T)).toReal ^ 2 := by
        calc Real.exp (-2 * lam * T) * (T * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2))
            = T * (Real.exp (-2 * lam * T) * Real.exp (2 * lam * T)) * (metricSlope φ (u T)).toReal ^ 2 := by ring
          _ = T * (metricSlope φ (u T)).toReal ^ 2 := by rw [hexp1, mul_one]
      have hR : Real.exp (-2 * lam * T) * ((1 + 2 * lam * T) * ((φ u₀).toReal - φBar)) =
          (1 + 2 * lam * T) * Real.exp (-2 * lam * T) * ((φ u₀).toReal - φBar) := by ring
      linarith
    · -- `λ < 0`: `T e^{2 λ T} |∂φ|²(u T) ≤ ∫_0^T |∂φ|²(u r) dr = φ(u₀) - φ(u T) ≤ φ(u₀) - φBar`
      rw [max_eq_right (le_of_not_ge hlam), mul_zero, zero_mul, add_zero, one_mul]
      have hle_int : T * Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2 ≤
          (φ u₀).toReal - (φ (u T)).toReal := by
        have hpw : ∀ r ∈ Ioc 0 T,
            Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2 ≤ Sr r ^ 2 := by
          intro r hr
          have hanti := hanti_ms hr.1 hT hr.2
          dsimp only at hanti
          rw [hms_eq_Sr r hr.1] at hanti
          have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
            (EReal.toReal_nonneg (metricSlope_nonneg φ _))) hanti 2
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
          push_cast at hsq
          rw [← mul_assoc, ← mul_assoc] at hsq
          have hexp_le : Real.exp (2 * lam * r) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hr.1])
          have h1 : Real.exp (2 * lam * r) * Sr r ^ 2 ≤ Sr r ^ 2 := by nlinarith [sq_nonneg (Sr r)]
          linarith
        -- Integrate over `(0, T]` using `(hE_slope T hT).2`
        have hfinT := (hE_slope T hT).1
        have hae_T : (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioc 0 T)]
            (fun r => ENNReal.ofReal (Sr r ^ 2)) := by
          have hsub := ae_restrict_of_ae_restrict_of_subset
            (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
          rw [hr_eq, ← hSr_eq_enn r hr.1, ENNReal.rpow_two, ENNReal.ofReal_pow (hSr_nonneg r)]
        have hlint : ENNReal.ofReal (T * (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2)) ≤
            ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
          rw [lintegral_congr_ae hae_T, ENNReal.ofReal_mul hT.le]
          calc ENNReal.ofReal T * ENNReal.ofReal (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2)
              = ∫⁻ _ in Ioc 0 T, ENNReal.ofReal (Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_comm]
            _ ≤ ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Sr r ^ 2) :=
                setLIntegral_mono_ae (by exact (ENNReal.continuous_ofReal.measurable.comp
                  (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
                    (ENNReal.measurable_toReal.comp hGr_meas)).pow_const 2)).aemeasurable)
                  (Eventually.of_forall fun r hr => ENNReal.ofReal_le_ofReal (hpw r hr))
        rw [← ENNReal.ofReal_toReal hfinT.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hlint
        linarith [(hE_slope T hT).2]
      have hBarT := hBar_le (u T) (hdom_all T hT)
      have hmul := mul_le_mul_of_nonneg_left (show T * Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2 ≤
        (φ u₀).toReal - φBar by linarith) (Real.exp_pos (-2 * lam * T)).le
      have hexp1 : Real.exp (-2 * lam * T) * Real.exp (2 * lam * T) = 1 := by
        rw [← Real.exp_add, show -2 * lam * T + 2 * lam * T = 0 by ring, Real.exp_zero]
      have hL : Real.exp (-2 * lam * T) * (T * Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2) =
          T * (metricSlope φ (u T)).toReal ^ 2 := by
        calc Real.exp (-2 * lam * T) * (T * Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2)
            = T * (Real.exp (-2 * lam * T) * Real.exp (2 * lam * T)) * (metricSlope φ (u T)).toReal ^ 2 := by ring
          _ = T * (metricSlope φ (u T)).toReal ^ 2 := by rw [hexp1, mul_one]
      linarith
  -- (7) Remark 2.4.16: extension up to `t = 0` when `metricSlope φ u₀ < ⊤`
  have hrem2416 : metricSlope φ u₀ < ⊤ →
      (∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T)) ∧
      Tendsto (fun s => Real.exp (lam * s) * (metricSlope φ (uExt s)).toReal) (𝓝[>] 0)
        (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (uExt s) u₀ / s) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-((metricSlope φ u₀).toReal ^ 2)) (Ici 0) 0 := by
    intro hms0_lt
    set M₀ : ℝ := (metricSlope φ u₀).toReal
    have hM₀0 : 0 ≤ M₀ := EReal.toReal_nonneg (metricSlope_nonneg φ u₀)
    -- Step 7a: for small `T > 0` with `1 + λ T > 0`, (2.4.23) + (3.1.20) give `|∂φ|²(u T) ≤ e^{2 λ⁻ T}/(1 + λ T) M₀²`
    have hsmall_bd : ∀ T > 0, 0 < 1 + lam * T →
        (metricSlope φ (u T)).toReal ^ 2 ≤ Real.exp (2 * max (-lam) 0 * T) / (1 + lam * T) * M₀ ^ 2 := by
      intro T hT hTadm
      have h1 := hbound_2423 T hT
      have h2 := moreauYosida_sub_le_metricSlope_sq_of_convex hnb hconv hu₀ hT hTadm
      have h3 : (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal ≤
          ENNReal.ofReal (M₀ ^ 2 * T / (2 * (1 + lam * T))) := by
        rw [EReal.toENNReal_of_ne_top hms0_lt.ne, ← ENNReal.ofReal_pow hM₀0,
          ← ENNReal.ofReal_div_of_pos hTadm] at h2
        have hdiv : (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal / ENNReal.ofReal T ≤
            ENNReal.ofReal (M₀ ^ 2 / (2 * (1 + lam * T))) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          rw [ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 hTadm).ne'))
            (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
          rw [ENNReal.ofReal_div_of_pos hTadm] at h2
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hTadm).ne')
            (Or.inl ENNReal.ofReal_ne_top)] at h2
          calc (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal / ENNReal.ofReal T *
                (ENNReal.ofReal 2 * ENNReal.ofReal (1 + lam * T))
              = ENNReal.ofReal 2 * ((φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal / ENNReal.ofReal T) *
                  ENNReal.ofReal (1 + lam * T) := by ring
            _ ≤ ENNReal.ofReal (M₀ ^ 2) := h2
        rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 hT).ne')
          (Or.inl ENNReal.ofReal_ne_top)] at hdiv
        refine hdiv.trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have h4 := h1.trans (mul_le_mul_right h3 _)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      have h5 := div_le_div_of_nonneg_right h4 (show 0 ≤ T / 2 by linarith)
      have hL : T / 2 * (metricSlope φ (u T)).toReal ^ 2 / (T / 2) = (metricSlope φ (u T)).toReal ^ 2 := by
        field_simp [hT.ne']
      have hR : Real.exp (2 * max (-lam) 0 * T) * (M₀ ^ 2 * T / (2 * (1 + lam * T))) / (T / 2) =
          Real.exp (2 * max (-lam) 0 * T) / (1 + lam * T) * M₀ ^ 2 := by
        field_simp [hT.ne', hTadm.ne']
      linarith
    -- Send `T ↓ 0` using monotonicity of `t ↦ e^{λ t} |∂φ|(u t)` to get `e^{λ t} |∂φ|(u t) ≤ M₀` for ALL `t > 0`!
    have hbd_all : ∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal ≤ M₀ := by
      intro t ht
      have hsq_le : (Real.exp (lam * t) * (metricSlope φ (u t)).toReal) ^ 2 ≤ M₀ ^ 2 := by
        have hlimR : Tendsto (fun T : ℝ => Real.exp (2 * lam * T) *
              (Real.exp (2 * max (-lam) 0 * T) / (1 + lam * T) * M₀ ^ 2))
            (𝓝[>] 0) (𝓝 (M₀ ^ 2)) := by
          have hcont : ContinuousAt (fun T : ℝ => Real.exp (2 * lam * T) *
              (Real.exp (2 * max (-lam) 0 * T) / (1 + lam * T) * M₀ ^ 2)) 0 := by
            refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul ?_
            refine (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).div
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)).mul
              continuousAt_const
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlimR ?_
        have hadm_ev : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < 1 + lam * T :=
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto.mono_left
            nhdsWithin_le_nhds).eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + lam * 0))
        filter_upwards [Ioo_mem_nhdsGT ht, hadm_ev] with T hT hTadm
        have hanti := hanti_ms hT.1 ht hT.2.le
        dsimp only at hanti
        have hsq1 := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
          (EReal.toReal_nonneg (metricSlope_nonneg φ _))) hanti 2
        have hsq1' : (Real.exp (lam * t) * (metricSlope φ (u t)).toReal) ^ 2 ≤
            Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2 := by
          have he : (Real.exp (lam * T) * (metricSlope φ (u T)).toReal) ^ 2 =
              Real.exp (2 * lam * T) * (metricSlope φ (u T)).toReal ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; push_cast; ring
          exact hsq1.trans_eq he
        have hsq2 := mul_le_mul_of_nonneg_left (hsmall_bd T hT.1 hTadm) (Real.exp_pos (2 * lam * T)).le
        exact hsq1'.trans hsq2
      nlinarith [mul_nonneg (Real.exp_pos (lam * t)).le (EReal.toReal_nonneg (metricSlope_nonneg φ (u t)))]
    -- `Gr 0 ≤ ENNReal.ofReal M₀` and `Sr t ≤ e^{-λ t} M₀`
    have hGr0_le : Gr 0 ≤ ENNReal.ofReal M₀ := by
      refine iSup₂_le fun s (hs : 0 < s) => ?_
      -- Use rightLimitAntitone_antitone: `G s ≤ ...`? Even easier: `tendsto_antitone_nhdsGT`!
      -- Actually, `Gr s ≤ ENNReal.ofReal M₀` for all `s > 0`, and `Gr 0 = lim_{s ↓ 0} Gr s`!
      have hGr_s : ∀ r > 0, Gr r ≤ ENNReal.ofReal M₀ := fun r hr => by
        rw [← ENNReal.ofReal_toReal (hGr_lt_top r hr).ne, ← hexp_ms_eq_Gr r hr]
        exact ENNReal.ofReal_le_ofReal (hbd_all r hr)
      have hlim_Gr := tendsto_rightLimitAntitone_nhdsGT G 0
      have hle0 : Gr 0 ≤ ENNReal.ofReal M₀ :=
        le_of_tendsto hlim_Gr (Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) => hGr_s r hr)
      exact (le_rightLimitAntitone_of_lt G hs).trans hle0
    -- By `d`-lsc of `|∂φ|` at `u₀`, `M₀ ≤ liminf_{s ↓ 0} e^{λ s} |∂φ|(u s) ≤ M₀`, so `e^{λ s} |∂φ|(u s) → M₀`!
    have hms_lim0 : Tendsto (fun s => Real.exp (lam * s) * (metricSlope φ (uExt s)).toReal)
        (𝓝[>] 0) (𝓝 M₀) := by
      have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
      · -- `a < M₀`: eventually `a < e^{λ s} |∂φ|(u s)`
        rcases lt_or_ge a 0 with ha0 | ha0
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          rw [huExt_eq s hs]
          exact ha0.trans_le (mul_nonneg (Real.exp_pos _).le (EReal.toReal_nonneg (metricSlope_nonneg φ _)))
        · obtain ⟨b, hab, hbM⟩ := exists_between ha
          have hb_lt : (b : EReal) < metricSlope φ u₀ := by
            have hnb0 : metricSlope φ u₀ ≠ ⊥ :=
              ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u₀))
            rw [← EReal.coe_toReal hms0_lt.ne hnb0, EReal.coe_lt_coe_iff]; exact hbM
          have hms_ev := hlim.eventually (hlsc_ms u₀ b hb_lt)
          have hb_pos : 0 < b := ha0.trans_lt hab
          have hexp_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), a / b < Real.exp (lam * s) :=
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0 |>.mono_left
              nhdsWithin_le_nhds).eventually (lt_mem_nhds (by
                simp only [Function.comp_apply, Pi.mul_apply, id_eq, mul_zero, Real.exp_zero]
                exact (div_lt_one hb_pos).2 hab))
          filter_upwards [self_mem_nhdsWithin, hms_ev, hexp_ev] with s (hs : 0 < s) hms_s hexp_s
          rw [huExt_eq s hs]
          have hms_s_gt : b < (metricSlope φ (u s)).toReal := by
            have hnb_s : metricSlope φ (u s) ≠ ⊥ :=
              ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))
            rw [gt_iff_lt, ← EReal.coe_toReal (hms_lt_all s hs).ne hnb_s, EReal.coe_lt_coe_iff] at hms_s
            exact hms_s
          have h1 : a < Real.exp (lam * s) * b := by
            rw [div_lt_iff₀ hb_pos] at hexp_s; linarith
          have h2 : Real.exp (lam * s) * b < Real.exp (lam * s) * (metricSlope φ (u s)).toReal :=
            mul_lt_mul_of_pos_left hms_s_gt (Real.exp_pos _)
          linarith
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [huExt_eq s hs]
        exact (hbd_all s hs).trans_lt ha
    have hSr_lim0 : Tendsto Sr (𝓝[>] 0) (𝓝 M₀) := by
      have h1 := ((Real.continuous_exp.comp
        ((continuous_const (y := -lam)).mul continuous_id)).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).mul hms_lim0
      simp only [Function.comp_apply, Pi.mul_apply, id_eq, mul_zero, Real.exp_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [huExt_eq s hs, hms_eq_Sr s hs, ← mul_assoc, ← Real.exp_add,
        show -lam * s + lam * s = 0 by ring, Real.exp_zero, one_mul]
    -- Boundedness of `Sr` on `(0, T]` and local Lipschitz of `uExt` on `[0, T]`
    have hSr_bdd0 : ∀ T > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Ioc 0 T, Sr r ≤ M := by
      intro T hT
      set M : ℝ := max 1 (Real.exp (-lam * T)) * M₀
      refine ⟨M, mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hM₀0, fun r hr => ?_⟩
      have hexp : Real.exp (-lam * r) ≤ max 1 (Real.exp (-lam * T)) := by
        by_cases hlam : 0 ≤ lam
        · exact (Real.exp_le_one_iff.2 (by nlinarith [hr.1])).trans (le_max_left _ _)
        · exact (Real.exp_le_exp.2 (by nlinarith [hr.2])).trans (le_max_right _ _)
      have h1 := hbd_all r hr.1
      rw [hms_eq_Sr r hr.1] at h1
      have hSr_le : Sr r ≤ Real.exp (-lam * r) * M₀ := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * r)).le
        rw [← mul_assoc, ← Real.exp_add, show -lam * r + lam * r = 0 by ring, Real.exp_zero, one_mul] at hmul
        exact hmul
      exact hSr_le.trans (mul_le_mul_of_nonneg_right hexp hM₀0)
    have hSr_int0 : ∀ T > 0, IntervalIntegrable (fun r => Sr r ^ 2) volume 0 T := by
      intro T hT
      obtain ⟨M, hM0, hM⟩ := hSr_bdd0 T hT
      have hmeas : Measurable (fun r => Sr r ^ 2) :=
        (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (ENNReal.measurable_toReal.comp hGr_meas)).pow_const 2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      refine Integrable.mono' (integrableOn_const (C := M ^ 2) measure_Ioc_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hSr_nonneg r) (hM r hr) 2
    have hdist0_Sr : ∀ t > 0, dist u₀ (u t) ≤ ∫ r in (0 : ℝ)..t, Sr r := by
      intro t ht
      have h1 := edist_zero_le_lintegral_metricDeriv hlim hcurve ht
      have hae_t : metricDeriv u =ᵐ[volume.restrict (Ioc 0 t)] (fun r => ENNReal.ofReal (Sr r)) := by
        have hsub1 := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md
        have hsub2 := ae_restrict_of_ae_restrict_of_subset
          (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub1, hsub2] with r hr h1 h2
        rw [h1, h2, ← hSr_eq_enn r hr.1]
      rw [lintegral_congr_ae hae_t] at h1
      obtain ⟨M, hM0, hM⟩ := hSr_bdd0 t ht
      have hmeas_Sr : Measurable Sr :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
          (ENNReal.measurable_toReal.comp hGr_meas)
      have hInt_Sr : IntegrableOn Sr (Ioc 0 t) := by
        refine Integrable.mono' (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
          hmeas_Sr.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (hSr_nonneg r)]
        exact hM r hr
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_Sr (Eventually.of_forall hSr_nonneg),
        edist_dist, ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioc
          fun r _ => hSr_nonneg r)] at h1
      rwa [intervalIntegral.integral_of_le ht.le]
    have hlip0 : ∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T) := by
      intro T hT
      obtain ⟨M, hM0, hM⟩ := hSr_bdd0 T hT
      refine ⟨⟨M, hM0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      have hpair : ∀ s t, s ∈ Icc 0 T → t ∈ Icc 0 T → s ≤ t → dist (uExt s) (uExt t) ≤ M * (t - s) := by
        intro s t hs ht hst
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp
          · rw [huExt_zero, huExt_eq t ht_pos, sub_zero]
            have h1 := hdist0_Sr t ht_pos
            have hmeas_Sr : Measurable Sr :=
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
                (ENNReal.measurable_toReal.comp hGr_meas)
            have hInt_Sr : IntervalIntegrable Sr volume 0 t := by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le]
              refine Integrable.mono' (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
                hmeas_Sr.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
              rw [Real.norm_of_nonneg (hSr_nonneg r)]
              exact hM r ⟨hr.1, hr.2.trans ht.2⟩
            calc dist u₀ (u t) ≤ ∫ r in (0 : ℝ)..t, Sr r := h1
              _ ≤ ∫ _ in (0 : ℝ)..t, M := by
                  rw [intervalIntegral.integral_of_le ht_pos.le, intervalIntegral.integral_of_le ht_pos.le]
                  refine setIntegral_mono_on
                    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).1 hInt_Sr)
                    (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
                    hM r ⟨hr.1, hr.2.trans ht.2⟩
              _ = M * t := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
        · rw [huExt_eq s hs_pos, huExt_eq t (hs_pos.trans_le hst)]
          have h1 := hdist_le_Sr s t hs_pos hst
          have hmeas_Sr : Measurable Sr :=
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
              (ENNReal.measurable_toReal.comp hGr_meas)
          have hInt_Sr : IntervalIntegrable Sr volume s t := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
            refine Integrable.mono' (integrableOn_const (C := M) measure_Ioc_lt_top.ne)
              hmeas_Sr.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            rw [Real.norm_of_nonneg (hSr_nonneg r)]
            exact hM r ⟨hs_pos.trans hr.1, hr.2.trans ht.2⟩
          calc dist (u s) (u t) ≤ ∫ r in s..t, Sr r := h1
            _ ≤ ∫ _ in s..t, M := by
                rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
                refine setIntegral_mono_on
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hInt_Sr)
                  (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
                  hM r ⟨hs_pos.trans hr.1, hr.2.trans ht.2⟩
            _ = M * (t - s) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rcases le_total x y with hxy | hyx
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
        exact hpair x y hx hy hxy
      · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]
        exact hpair y x hy hx hyx
    -- Apply `right_deriv_squeeze` at `t = 0` for `uExt` with `Sr = M₀`!
    have hlimsup_d0 : Filter.limsup (fun s => ENNReal.ofReal (dist (uExt s) (uExt 0) / (s - 0))) (𝓝[>] 0) ≤
        ENNReal.ofReal (M₀ ^ ((2 : ℝ).conjExponent - 1)) := by
      rw [h2conj, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hle_eps : ∀ ε : ℝ, 0 < ε →
          Filter.limsup (fun s => ENNReal.ofReal (dist (uExt s) (uExt 0) / (s - 0))) (𝓝[>] 0) ≤
            ENNReal.ofReal (M₀ + ε) := by
        intro ε hε
        obtain ⟨b₁, hb₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
          (hSr_lim0.eventually (gt_mem_nhds (show M₀ < M₀ + ε by linarith)))
        refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [Ioo_mem_nhdsGT hb₁] with s hs
        rw [huExt_eq s hs.1, huExt_zero, sub_zero, dist_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hs.1]
        have h1 := hdist0_Sr s hs.1
        have hmeas_Sr : Measurable Sr :=
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
            (ENNReal.measurable_toReal.comp hGr_meas)
        have hInt_Sr : IntervalIntegrable Sr volume 0 s := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le]
          refine Integrable.mono' (integrableOn_const (C := M₀ + ε) measure_Ioc_lt_top.ne)
            hmeas_Sr.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (hSr_nonneg r)]
          exact (hIoo ⟨hr.1, hr.2.trans_lt hs.2⟩).le
        calc dist u₀ (u s) ≤ ∫ r in (0 : ℝ)..s, Sr r := h1
          _ ≤ ∫ _ in (0 : ℝ)..s, (M₀ + ε) := by
              rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
              refine setIntegral_mono_on
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).1 hInt_Sr)
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun r hr =>
                (hIoo ⟨hr.1, hr.2.trans_lt hs.2⟩).le
          _ = (M₀ + ε) * s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      have hcont_eps : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (M₀ + ε)) 0 :=
        ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
      have hlim_eps : Tendsto (fun ε : ℝ => ENNReal.ofReal (M₀ + ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal M₀)) := by
        simpa using hcont_eps.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto hlim_eps (Filter.eventually_of_mem self_mem_nhdsWithin hle_eps)
    have hderiv0 : HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-(M₀ ^ (2 : ℝ).conjExponent)) (Ici 0) 0 := by
      have hInt_ex : ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) (0 + δ), IntervalIntegrable (fun r => -(Sr r ^ 2)) volume 0 x := by
        refine ⟨1, zero_lt_one, fun x hx => ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact IntervalIntegrable.refl
        · exact (hSr_int0 x hx_pos).neg
      have htend_sq : Tendsto (fun r => -(Sr r ^ 2)) (𝓝[>] 0) (𝓝 (-(M₀ ^ 2))) :=
        (hSr_lim0.pow 2).neg
      have h1 := hasDerivWithinAt_integral_of_tendsto_nhdsGT hInt_ex htend_sq
      have h2 := h1.const_add (φ u₀).toReal
      rw [h2conj, Real.rpow_two]
      refine h2.congr (fun s (hs : 0 ≤ s) => ?_) (by simp [huExt_zero])
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [huExt_zero]
      · rw [huExt_eq s hs_pos, intervalIntegral.integral_neg]
        have hae_s : (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioc 0 s)]
            (fun r => ENNReal.ofReal (Sr r ^ 2)) := by
          have hsub := ae_restrict_of_ae_restrict_of_subset
            (show Ioc (0 : ℝ) s ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
          rw [hr_eq, ← hSr_eq_enn r hr.1, ENNReal.rpow_two, ENNReal.ofReal_pow (hSr_nonneg r)]
        have hEq_int : (∫⁻ r in Ioc 0 s, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)).toReal =
            ∫ r in (0 : ℝ)..s, Sr r ^ 2 := by
          rw [lintegral_congr_ae hae_s, intervalIntegral.integral_of_le hs_pos.le]
          have hInt_Ioc : IntegrableOn (fun r => Sr r ^ 2) (Ioc 0 s) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hs_pos.le).1 (hSr_int0 s hs_pos)
          rw [← ofReal_integral_eq_lintegral_ofReal hInt_Ioc (Eventually.of_forall fun r => sq_nonneg _),
            ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r _ => sq_nonneg _)]
        linarith [(hE_slope s hs_pos).2]
    have hdom_ev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), uExt s ∈ dom φ :=
      Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) => by rw [huExt_eq s hs]; exact hdom_all s hs
    have hcont_right0 : Tendsto uExt (𝓝[>] 0) (𝓝 (uExt 0)) := by
      rw [huExt_zero]
      exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) => (huExt_eq s hs).symm)
    have hms_le0 : (metricSlope φ (uExt 0)).toENNReal ≤ ENNReal.ofReal M₀ := by
      rw [huExt_zero, EReal.toENNReal_of_ne_top hms0_lt.ne]
    obtain ⟨_, _, hd0, hder0⟩ := right_deriv_squeeze hnb hp2 hM₀0 (huExt_zero ▸ hu₀)
      hdom_ev0 hcont_right0 hms_le0 hlimsup_d0 hderiv0
    rw [h2conj, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, huExt_zero] at hd0
    rw [h2conj, Real.rpow_two, huExt_zero] at hder0
    exact ⟨hbd_all, hlip0, hms_lim0, by simpa [sub_zero] using hd0, hder0⟩
  exact ⟨hlip, hms_lt_all, hanti_ms, hrcont_ms, hconvex_E, hbound_2423, hbound_2424,
    fun t ht => ⟨(hpointwise t ht).2.2.1, (hpointwise t ht).2.2.2⟩, hrem2416⟩

/-! ### Main Theorem B: `AGS-2.4.15` & Remark 2.4.17 (general `1 < p`, `λ = 0`) -/

/-- **AGS Remark 2.4.17 & Remark 2.4.16 (general `1 < p`, `λ = 0`):**
for a `d`-lsc functional `φ` satisfying Assumption 2.4.5 with `λ = 0` and a `p`-curve of maximal
slope `u` with energy identity whose slope `t ↦ |∂φ|(u(t))` agrees a.e. on `(0, ∞)` with an
antitone function `G` (supplied for discrete limits by `exists_antitone_ae_eq_of_discrete_approx_p`),
all regularity conclusions of Theorem 2.4.15 hold in the `p`-form (2.4.27)–(2.4.28), and extend
to `t = 0` when `u₀ ∈ D(|∂φ|)`. -/
theorem convex_regularity_of_monotone_slope_p {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p)
    {u : ℝ → X} {u₀ : X} (hu₀ : u₀ ∈ dom φ) (hlim : Tendsto u (𝓝[>] 0) (𝓝 u₀))
    (hcurve : IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0))
    (hE : ∀ t, 0 < t → u t ∈ dom φ ∧
      φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ p.conjExponent / ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀)
    (hmono : ∃ G : ℝ → ℝ≥0∞, AntitoneOn G (Ioi 0) ∧
      (fun t => (metricSlope φ (u t)).toENNReal) =ᵐ[volume.restrict (Ioi 0)] G) :
    let uExt : ℝ → X := fun t => if t = 0 then u₀ else u t
    let q : ℝ := p.conjExponent
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ConvexOn ℝ (Icc 0 T) (fun t => (φ (uExt t)).toReal)) ∧
    (∀ T > 0, ENNReal.ofReal (T / q * (metricSlope φ (u T)).toReal ^ q) ≤
      (φ u₀ - moreauYosidaP φ p T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ q ≤ (φ u₀).toReal - (⨅ v : X, φ v).toReal) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t)
        (𝓝 ((metricSlope φ (u t)).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ q)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T)) ∧
      Tendsto (fun s => (metricSlope φ (uExt s)).toReal) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (uExt s) u₀ / s) (𝓝[>] 0)
        (𝓝 ((metricSlope φ u₀).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-((metricSlope φ u₀).toReal ^ q)) (Ici 0) 0) := by
  intro uExt q
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  have hq_sub_pos : 0 < q - 1 := sub_pos.2 hq1
  have hqp : q * (1 / p) = q - 1 := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢; linarith
  obtain ⟨G, hG_anti, hG_ae⟩ := hmono
  set Gr : ℝ → ℝ≥0∞ := rightLimitAntitone G
  set Sr : ℝ → ℝ := fun t => (Gr t).toReal
  have hdom_all : ∀ t > 0, u t ∈ dom φ := fun t ht => (hE t ht).1
  have huExt_eq : ∀ t > 0, uExt t = u t := fun t ht => ite_eq_right ht.ne'
  have huExt_zero : uExt 0 = u₀ := ite_eq_left rfl
  have hGr_meas : Measurable Gr := (rightLimitAntitone_antitone G).measurable
  have hu_cont : ContinuousOn u (Ioi 0) := by
    intro t (ht : 0 < t)
    have hAC : IsACp 1 u (Icc (t / 2) (t + 1)) := hcurve.1 (half_pos ht) (show 0 < t + 1 by linarith)
    have hI : Icc (t / 2) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact ((hAC.continuousOn ordConnected_Icc le_rfl).continuousAt hI).continuousWithinAt
  -- `|u'|^p = |∂φ|(u)^q` and `|u'| = |∂φ|(u)^{q-1}` a.e. on `Ioi 0`
  have hae_eq_pow : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      metricDeriv u r ^ p = (metricSlope φ (u r)).toENNReal ^ q := by
    have hstrong := isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    obtain ⟨_, _, _, hae⟩ := hcurve.ae_eq isOpen_Ioi ordConnected_Ioi hp (hstrong.isWeakUpperGradient hnb)
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with r hr hr0
    exact (hr hr0).1
  have hae_eq_md : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      metricDeriv u r = (metricSlope φ (u r)).toENNReal ^ (q - 1) := by
    filter_upwards [hae_eq_pow] with r hr
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ (1 / p)) hr
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, hqp] at h1
  have hae_slope_Gr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      (metricSlope φ (u r)).toENNReal = Gr r :=
    hG_ae.trans (ae_eq_rightLimitAntitone hG_anti).symm
  -- Finiteness and energy identity in real numbers
  have hInt_fin : ∀ T > 0,
      ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) < ⊤ := by
    intro T hT
    have h := (hE T hT).2
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, EReal.coe_ennreal_top, ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
      EReal.coe_add_top] at h
    exact (mem_dom.1 hu₀).ne h.symm
  have hE_slope : ∀ t > 0,
      ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ q < ⊤ ∧
      (φ u₀).toReal - (φ (u t)).toReal =
        (∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ q).toReal := by
    intro t ht
    have hEq_Ioc : (fun r => metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) =ᵐ[volume.restrict (Ioc 0 t)]
        (fun r => (metricSlope φ (u r)).toENNReal ^ q) := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_pow
      filter_upwards [hsub] with r hr
      rw [hr, div_eq_mul_inv, div_eq_mul_inv, ← mul_add,
        ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (inv_nonneg.2 hp0.le) (inv_nonneg.2 hq0.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, mul_one]
    have hint_eq := lintegral_congr_ae hEq_Ioc
    have hfin : ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ q < ⊤ :=
      hint_eq ▸ hInt_fin t ht
    refine ⟨hfin, ?_⟩
    have h := (hE t ht).2
    rw [hint_eq, ← EReal.coe_toReal (hdom_all t ht).ne (hnb _),
      ← EReal.coe_toReal hu₀.ne (hnb _), ← EReal.coe_ennreal_toReal hfin.ne,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    linarith
  -- `Gr t < ⊤` for every `t > 0`
  have hGr_lt_top : ∀ t > 0, Gr t < ⊤ := by
    intro t ht
    have hInt_Gr : ∫⁻ r in Ioc 0 t, Gr r ^ q < ⊤ := by
      have hsub := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
      have hcongr : ∫⁻ r in Ioc 0 t, Gr r ^ q =
          ∫⁻ r in Ioc 0 t, (metricSlope φ (u r)).toENNReal ^ q :=
        lintegral_congr_ae (hsub.mono fun r hr => by dsimp only; rw [hr.symm])
      rw [hcongr]; exact (hE_slope t ht).1
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have hconst : ∫⁻ _ in Ioc (0 : ℝ) t, (⊤ : ℝ≥0∞) ≤ ∫⁻ r in Ioc 0 t, Gr r ^ q := by
      refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
      have hge : Gr t ≤ Gr r := rightLimitAntitone_antitone G hr.2
      rw [htop, top_le_iff] at hge
      rw [hge, ENNReal.top_rpow_of_pos hq0]
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
      ENNReal.top_mul (ENNReal.ofReal_pos.2 ht).ne'] at hconst
    exact hInt_Gr.ne (top_le_iff.1 hconst)
  have hSr_nonneg : ∀ t, 0 ≤ Sr t := fun _ => ENNReal.toReal_nonneg
  have hSr_eq_enn : ∀ t > 0, ENNReal.ofReal (Sr t) = Gr t := fun t ht =>
    ENNReal.ofReal_toReal (hGr_lt_top t ht).ne
  have hSr_anti : AntitoneOn Sr (Ioi 0) := fun s hs t _ hst =>
    ENNReal.toReal_mono (hGr_lt_top s hs).ne (rightLimitAntitone_antitone G hst)
  have hSr_right_cont : ∀ t > 0, Tendsto Sr (𝓝[>] t) (𝓝 (Sr t)) := fun t ht =>
    (ENNReal.tendsto_toReal (hGr_lt_top t ht).ne).comp (tendsto_rightLimitAntitone_nhdsGT G t)
  -- `|∂φ|(u t) ≤ Sr t` for all `t > 0`
  have hms_le_Sr : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤ ENNReal.ofReal (Sr t) := by
    intro t ht
    rw [hSr_eq_enn t ht]
    have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    have hcomp_lsc : ∀ s > 0, (metricSlope φ (u s)).toENNReal ≤
        Filter.liminf (fun r => (metricSlope φ (u r)).toENNReal) (𝓝[>] s) := by
      intro s hs
      have hu_right : Tendsto u (𝓝[>] s) (𝓝 (u s)) :=
        (hu_cont s hs).tendsto.mono_left (nhdsWithin_mono _ fun r hr => hs.trans hr)
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
      have hlt_ereal : ((c.toReal : ℝ) : EReal) < metricSlope φ (u s) := by
        rcases eq_or_ne (metricSlope φ (u s)) ⊤ with htop | hntop
        · rw [htop]; exact EReal.coe_lt_top _
        · rw [EReal.toENNReal_of_ne_top hntop, ← ENNReal.ofReal_toReal hc_ne] at hc
          have hms_pos : 0 < (metricSlope φ (u s)).toReal := by
            by_contra hle; push Not at hle
            rw [ENNReal.ofReal_of_nonpos hle] at hc
            exact not_lt_bot hc
          rw [ENNReal.ofReal_lt_ofReal_iff hms_pos] at hc
          have hnb_ms : metricSlope φ (u s) ≠ ⊥ :=
            ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))
          rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]
          exact hc
      have hev := hu_right.eventually (hlsc_ms (u s) _ hlt_ereal)
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev] with r hr
      have hto := EReal.toENNReal_le_toENNReal hr.le
      rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
        ENNReal.ofReal_toReal hc_ne] at hto
    exact le_rightLimitAntitone_of_ae_eq hG_ae hcomp_lsc ht
  -- Integrability and integral representations on `[a, b] ⊂ (0, ∞)`
  have hSr_int : ∀ a b, 0 < a → a ≤ b → IntervalIntegrable (fun r => Sr r ^ q) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeas : Measurable (fun r => Sr r ^ q) := (ENNReal.measurable_toReal.comp hGr_meas).pow_const q
    refine Integrable.mono' (integrableOn_const (C := Sr a ^ q) measure_Ioc_lt_top.ne)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) q)]
    exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_anti ha (ha.trans hr.1) hr.1.le) hq0.le
  have hφ_sub_integral : ∀ a b, 0 < a → a ≤ b →
      (φ (u a)).toReal - (φ (u b)).toReal = ∫ r in a..b, Sr r ^ q := by
    intro a b ha hab
    have hsub_ae : (fun r => (metricSlope φ (u r)).toENNReal ^ q) =ᵐ[volume.restrict (Ioc a b)]
        (fun r => ENNReal.ofReal (Sr r ^ q)) := by
      have h1 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc a b ⊆ Ioi 0 from fun r hr => ha.trans hr.1) hae_slope_Gr
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h1] with r hr hr_eq
      rw [hr_eq, ← hSr_eq_enn r (ha.trans hr.1), ENNReal.ofReal_rpow_of_nonneg (hSr_nonneg r) hq0.le]
    have hIoc_split : ∫⁻ r in Ioc 0 b, (metricSlope φ (u r)).toENNReal ^ q =
        (∫⁻ r in Ioc 0 a, (metricSlope φ (u r)).toENNReal ^ q) +
        ∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ q := by
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc ha.le hab]
    have hfin_a := (hE_slope a ha).1
    have hfin_b := (hE_slope b (ha.trans_le hab)).1
    have hfin_ab : ∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ q < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_left ha.le)) hfin_b
    have hreal_split : (∫⁻ r in Ioc 0 b, (metricSlope φ (u r)).toENNReal ^ q).toReal =
        (∫⁻ r in Ioc 0 a, (metricSlope φ (u r)).toENNReal ^ q).toReal +
        (∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ q).toReal := by
      rw [hIoc_split, ENNReal.toReal_add hfin_a.ne hfin_ab.ne]
    have hInt_Ioc : IntegrableOn (fun r => Sr r ^ q) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hSr_int a b ha hab)
    have hEq_int : (∫⁻ r in Ioc a b, (metricSlope φ (u r)).toENNReal ^ q).toReal =
        ∫ r in a..b, Sr r ^ q := by
      rw [lintegral_congr_ae hsub_ae, intervalIntegral.integral_of_le hab,
        ← ofReal_integral_eq_lintegral_ofReal hInt_Ioc
          (Eventually.of_forall fun r => Real.rpow_nonneg (hSr_nonneg r) q),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r _ =>
          Real.rpow_nonneg (hSr_nonneg r) q)]
    linarith [(hE_slope a ha).2, (hE_slope b (ha.trans_le hab)).2]
  have hdist_le_Sr : ∀ s t, 0 < s → s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, Sr r ^ (q - 1) := by
    intro s t hs hst
    have h1 := edist_le_lintegral_metricDeriv_of_curve hcurve hs hst
    have hsub1 := ae_restrict_of_ae_restrict_of_subset
      (show Ioc s t ⊆ Ioi 0 from fun r hr => hs.trans hr.1) hae_eq_md
    have hsub2 := ae_restrict_of_ae_restrict_of_subset
      (show Ioc s t ⊆ Ioi 0 from fun r hr => hs.trans hr.1) hae_slope_Gr
    have hae_st : metricDeriv u =ᵐ[volume.restrict (Ioc s t)] (fun r => ENNReal.ofReal (Sr r ^ (q - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub1, hsub2] with r hr hmd hgr
      rw [hmd, hgr, ← hSr_eq_enn r (hs.trans hr.1),
        ENNReal.ofReal_rpow_of_nonneg (hSr_nonneg r) hq_sub_pos.le]
    have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
      (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
    have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc s t) := by
      refine Integrable.mono' (integrableOn_const (C := Sr s ^ (q - 1)) measure_Ioc_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
      exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_anti hs (hs.trans hr.1) hr.1.le) hq_sub_pos.le
    rw [lintegral_congr_ae hae_st, ← ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun r => Real.rpow_nonneg (hSr_nonneg r) _),
      edist_dist, ← intervalIntegral.integral_of_le hst] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hst fun r _ =>
      Real.rpow_nonneg (hSr_nonneg r) _)).1 h1
  -- Local Lipschitz on `(0, ∞)`
  have hlip : ∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b) := by
    intro a b ha hab
    refine ⟨⟨Sr a ^ (q - 1), Real.rpow_nonneg (hSr_nonneg a) _⟩,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    have hx0 : 0 < x := ha.trans_le hx.1
    have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
      (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
    have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc x y) := by
      refine Integrable.mono' (integrableOn_const (C := Sr a ^ (q - 1)) measure_Ioc_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
      exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_anti ha (hx0.trans hr.1) (hx.1.trans hr.1.le)) hq_sub_pos.le
    calc dist (u x) (u y) ≤ ∫ r in x..y, Sr r ^ (q - 1) := hdist_le_Sr x y hx0 hxy
      _ ≤ ∫ _ in x..y, Sr a ^ (q - 1) := by
          rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
          exact setIntegral_mono_on hInt (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
            fun r hr => Real.rpow_le_rpow (hSr_nonneg r)
              (hSr_anti ha (hx0.trans hr.1) (hx.1.trans hr.1.le)) hq_sub_pos.le
      _ = Sr a ^ (q - 1) * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ = (⟨Sr a ^ (q - 1), Real.rpow_nonneg (hSr_nonneg a) _⟩ : ℝ≥0) * dist x y := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  -- Pointwise right-derivative squeeze at every `t > 0`
  have hpointwise : ∀ t > 0, metricSlope φ (u t) < ⊤ ∧ (metricSlope φ (u t)).toReal = Sr t ∧
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 ((metricSlope φ (u t)).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ q)) (Ici t) t := by
    intro t ht
    have hlimsup_d : Filter.limsup (fun s => ENNReal.ofReal (dist (u s) (u t) / (s - t))) (𝓝[>] t) ≤
        ENNReal.ofReal (Sr t ^ (q - 1)) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      rw [dist_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (sub_pos.2 hs)]
      have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
        (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
      have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc t s) := by
        refine Integrable.mono' (integrableOn_const (C := Sr t ^ (q - 1)) measure_Ioc_lt_top.ne)
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
        exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_anti ht (ht.trans hr.1) hr.1.le) hq_sub_pos.le
      calc dist (u t) (u s) ≤ ∫ r in t..s, Sr r ^ (q - 1) := hdist_le_Sr t s ht hs.le
        _ ≤ ∫ _ in t..s, Sr t ^ (q - 1) := by
            rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
            exact setIntegral_mono_on hInt (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
              fun r hr => Real.rpow_le_rpow (hSr_nonneg r) (hSr_anti ht (ht.trans hr.1) hr.1.le) hq_sub_pos.le
        _ = Sr t ^ (q - 1) * (s - t) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hderiv : HasDerivWithinAt (fun s => (φ (u s)).toReal) (-(Sr t ^ q)) (Ici t) t := by
      have hInt_ex : ∃ δ > 0, ∀ x ∈ Icc t (t + δ), IntervalIntegrable (fun r => -(Sr r ^ q)) volume t x :=
        ⟨1, zero_lt_one, fun x hx => (hSr_int t x ht hx.1).neg⟩
      have htend_q : Tendsto (fun r => -(Sr r ^ q)) (𝓝[>] t) (𝓝 (-(Sr t ^ q))) :=
        ((hSr_right_cont t ht).rpow_const (Or.inr hq0.le)).neg
      have h1 := hasDerivWithinAt_integral_of_tendsto_nhdsGT hInt_ex htend_q
      have h2 := h1.const_add (φ (u t)).toReal
      refine h2.congr (fun s (hs : t ≤ s) => ?_) (by simp)
      rw [intervalIntegral.integral_neg]; linarith [hφ_sub_integral t s ht hs]
    have hdom_ev : ∀ᶠ s in 𝓝[>] t, u s ∈ dom φ :=
      Eventually.mono self_mem_nhdsWithin fun s (hs : t < s) => hdom_all s (ht.trans hs)
    have hcont_right : Tendsto u (𝓝[>] t) (𝓝 (u t)) :=
      (hu_cont t ht).tendsto.mono_left (nhdsWithin_mono t fun s (hs : t < s) => ht.trans hs)
    obtain ⟨h1, h2, h3, h4⟩ := right_deriv_squeeze hnb hp (hSr_nonneg t) (hdom_all t ht) hdom_ev
      hcont_right (hms_le_Sr t ht) hlimsup_d hderiv
    exact ⟨h1, h2, h2.symm ▸ h3, h4⟩
  have hms_lt_all : ∀ t > 0, metricSlope φ (u t) < ⊤ := fun t ht => (hpointwise t ht).1
  have hms_eq_Sr : ∀ t > 0, (metricSlope φ (u t)).toReal = Sr t := fun t ht => (hpointwise t ht).2.1
  have hanti_ms : AntitoneOn (fun t => (metricSlope φ (u t)).toReal) (Ioi 0) := fun s hs t ht hst => by
    dsimp only; rw [hms_eq_Sr s hs, hms_eq_Sr t ht]; exact hSr_anti hs ht hst
  have hrcont_ms : ∀ t > 0, ContinuousWithinAt (fun s => (metricSlope φ (u s)).toReal) (Ioi t) t := by
    intro t ht
    rw [ContinuousWithinAt, hms_eq_Sr t ht]
    exact (hSr_right_cont t ht).congr'
      (Eventually.mono self_mem_nhdsWithin fun s (hs : t < s) => (hms_eq_Sr s (ht.trans hs)).symm)
  -- Convexity of `t ↦ (φ (uExt t)).toReal` on `[0, T]`
  have hSr_int0 : ∀ T > 0, IntervalIntegrable (fun r => Sr r ^ q) volume 0 T := by
    intro T hT
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
    have hae_T : (fun r => ENNReal.ofReal (Sr r ^ q)) =ᵐ[volume.restrict (Ioc 0 T)]
        (fun r => (metricSlope φ (u r)).toENNReal ^ q) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
      rw [hr_eq, ← hSr_eq_enn r hr.1, ENNReal.ofReal_rpow_of_nonneg (hSr_nonneg r) hq0.le]
    have hmeas : Measurable (fun r => Sr r ^ q) := (ENNReal.measurable_toReal.comp hGr_meas).pow_const q
    have hlt_top : ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Sr r ^ q) < ⊤ := by
      rw [lintegral_congr_ae hae_T]; exact (hE_slope T hT).1
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ r in Ioc 0 T, ‖Sr r ^ q‖ₑ = ∫⁻ r in Ioc 0 T, ENNReal.ofReal (Sr r ^ q) :=
      lintegral_congr fun r => by rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hSr_nonneg r) q)]
    rwa [heq]
  have hφ_sub0 : ∀ t > 0, (φ u₀).toReal - (φ (u t)).toReal = ∫ r in (0 : ℝ)..t, Sr r ^ q := by
    intro t ht
    have hsub := ae_restrict_of_ae_restrict_of_subset
      (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
    have hae_t : (fun r => (metricSlope φ (u r)).toENNReal ^ q) =ᵐ[volume.restrict (Ioc 0 t)]
        (fun r => ENNReal.ofReal (Sr r ^ q)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with r hr hr_eq
      rw [hr_eq, ← hSr_eq_enn r hr.1, ENNReal.ofReal_rpow_of_nonneg (hSr_nonneg r) hq0.le]
    have hInt_Ioc : IntegrableOn (fun r => Sr r ^ q) (Ioc 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 (hSr_int0 t ht)
    rw [(hE_slope t ht).2, lintegral_congr_ae hae_t, intervalIntegral.integral_of_le ht.le,
      ← ofReal_integral_eq_lintegral_ofReal hInt_Ioc
        (Eventually.of_forall fun r => Real.rpow_nonneg (hSr_nonneg r) q),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r _ =>
        Real.rpow_nonneg (hSr_nonneg r) q)]
  have hconvex_E : ∀ T > 0, ConvexOn ℝ (Icc 0 T) (fun t => (φ (uExt t)).toReal) := by
    intro T hT
    refine convexOn_Icc_of_integral_monotoneOn hT.le (hSr_int0 T hT).neg ?_ ?_
    · intro s hs t ht hst
      exact neg_le_neg (Real.rpow_le_rpow (hSr_nonneg t) (hSr_anti hs.1 ht.1 hst) hq0.le)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [huExt_zero]
      · rw [huExt_eq t ht_pos, huExt_zero]
        have hneg : ∫ r in (0 : ℝ)..t, (-fun r => Sr r ^ q) r = -(∫ r in (0 : ℝ)..t, Sr r ^ q) :=
          intervalIntegral.integral_neg
        linarith [hφ_sub0 t ht_pos]
  -- (2.4.27) part 1: `(T / q) |∂φ|^q(u T) ≤ φ(u₀) - φ_T(u₀)`
  have hbound_2427a : ∀ T > 0, ENNReal.ofReal (T / q * (metricSlope φ (u T)).toReal ^ q) ≤
      (φ u₀ - moreauYosidaP φ p T u₀).toENNReal := by
    intro T hT
    have hmeas_md : AEMeasurable (metricDeriv u) (volume.restrict (Ioc 0 T)) := by
      have hsub1 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md
      have hsub2 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
      exact (hGr_meas.pow_const (q - 1)).aemeasurable.congr
        ((hsub1.and hsub2).mono fun r ⟨h1, h2⟩ => (h1.trans (congrArg (· ^ (q - 1)) h2)).symm)
    set A : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, metricDeriv u r ^ p / ENNReal.ofReal p
    set B : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q
    have hAB_eq : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) = A + B :=
      lintegral_add_left' ((hmeas_md.pow_const p).div_const _) _
    have hA_ge : ENNReal.ofReal (dist u₀ (u T) ^ p / (p * T ^ (p - 1))) ≤ A := by
      have hdist := edist_zero_le_lintegral_metricDeriv hlim hcurve hT
      have hhold := lintegral_rpow_le_mul_lintegral hmeas_md hp
      have hpow : edist u₀ (u T) ^ p ≤ ENNReal.ofReal T ^ (p - 1) * ∫⁻ r in Ioc 0 T, metricDeriv u r ^ p :=
        (ENNReal.rpow_le_rpow hdist hp0.le).trans hhold
      have hA_eq : A = (∫⁻ r in Ioc 0 T, metricDeriv u r ^ p) / ENNReal.ofReal p := by
        dsimp only [A]; simp_rw [div_eq_mul_inv]
        exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hp0).ne')
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le,
        ENNReal.ofReal_rpow_of_nonneg hT.le (sub_pos.2 hp).le] at hpow
      rw [hA_eq]
      have hden_pos : 0 < p * T ^ (p - 1) := mul_pos hp0 (Real.rpow_pos_of_pos hT _)
      rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_mul hp0.le,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hp0).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_comm (ENNReal.ofReal p)⁻¹, ← mul_assoc,
        ← div_eq_mul_inv, ← div_eq_mul_inv]
      refine ENNReal.div_le_div_right ?_ _
      rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hT _)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact hpow
    have hB_ge : ENNReal.ofReal (T / q * (metricSlope φ (u T)).toReal ^ q) ≤ B := by
      have hmono_B : ∫⁻ _ in Ioc 0 T, ENNReal.ofReal ((metricSlope φ (u T)).toReal ^ q / q) ≤ B := by
        refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
        have hle : (metricSlope φ (u T)).toReal ≤ (metricSlope φ (u r)).toReal :=
          hanti_ms hr.1 hT hr.2
        have hnnT : 0 ≤ (metricSlope φ (u T)).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ _)
        rw [ENNReal.ofReal_div_of_pos hq0]
        refine ENNReal.div_le_div_right ?_ _
        rw [EReal.toENNReal_of_ne_top (hms_lt_all r hr.1).ne,
          ← ENNReal.ofReal_rpow_of_nonneg hnnT hq0.le]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hq0.le
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
        ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (EReal.toReal_nonneg (metricSlope_nonneg φ _)) _) hq0.le)] at hmono_B
      simpa [div_mul_eq_mul_div, mul_comm, mul_div_assoc] using hmono_B
    have hAB_fin : A + B < ⊤ := hAB_eq ▸ hInt_fin T hT
    have hA_fin : A < ⊤ := lt_of_le_of_lt le_self_add hAB_fin
    have hB_fin : B < ⊤ := lt_of_le_of_lt le_add_self hAB_fin
    have hE_R : (φ (u T)).toReal + A.toReal + B.toReal = (φ u₀).toReal := by
      have h := (hE T hT).2
      rw [hAB_eq, ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
        ← EReal.coe_toReal hu₀.ne (hnb _), ← EReal.coe_ennreal_toReal hAB_fin.ne,
        ENNReal.toReal_add hA_fin.ne hB_fin.ne, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
      linarith
    have hA_R : dist u₀ (u T) ^ p / (p * T ^ (p - 1)) ≤ A.toReal := by
      have h1 := ENNReal.toReal_mono hA_fin.ne hA_ge
      rwa [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg dist_nonneg _)
        (mul_pos hp0 (Real.rpow_pos_of_pos hT _)).le)] at h1
    have hB_R : T / q * (metricSlope φ (u T)).toReal ^ q ≤ B.toReal := by
      have h1 := ENNReal.toReal_mono hB_fin.ne hB_ge
      rwa [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hT.le hq0.le)
        (Real.rpow_nonneg (EReal.toReal_nonneg (metricSlope_nonneg φ _)) _))] at h1
    have hmy_le : moreauYosidaP φ p T u₀ ≤ mmFunctionalP φ p T u₀ (u T) := iInf_le _ (u T)
    have hdiff_E : (((T / q * (metricSlope φ (u T)).toReal ^ q : ℝ)) : EReal) ≤
        φ u₀ - moreauYosidaP φ p T u₀ := by
      refine le_trans ?_ (EReal.sub_le_sub (le_refl (φ u₀)) hmy_le)
      rw [mmFunctionalP]
      conv_rhs => rw [← EReal.coe_toReal hu₀.ne (hnb _), ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
        ← EReal.coe_add, ← EReal.coe_sub]
      rw [EReal.coe_le_coe_iff]
      linarith
    have hto := EReal.toENNReal_le_toENNReal hdiff_E
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] at hto
  -- (2.4.27) part 2: `T |∂φ|^q(u T) ≤ φ(u₀) - inf φ`
  have hbound_2427b : ∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ q ≤ (φ u₀).toReal - (⨅ v : X, φ v).toReal := by
    intro T hT hinf_bot
    have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u₀).trans_lt hu₀
    have hinf_le : (⨅ v : X, φ v).toReal ≤ (φ (u T)).toReal := by
      have h1 : ⨅ v : X, φ v ≤ φ (u T) := iInf_le φ (u T)
      rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', ← EReal.coe_toReal (hdom_all T hT).ne (hnb _),
        EReal.coe_le_coe_iff] at h1
      exact h1
    have hInt_ge : T * (metricSlope φ (u T)).toReal ^ q ≤ ∫ r in (0 : ℝ)..T, Sr r ^ q := by
      rw [intervalIntegral.integral_of_le hT.le]
      calc T * (metricSlope φ (u T)).toReal ^ q
          = ∫ _ in Ioc (0 : ℝ) T, (metricSlope φ (u T)).toReal ^ q := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT.le, sub_zero]
        _ ≤ ∫ r in Ioc (0 : ℝ) T, Sr r ^ q := by
            refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 (hSr_int0 T hT))
              measurableSet_Ioc fun r hr => ?_
            rw [← hms_eq_Sr r hr.1]
            exact Real.rpow_le_rpow (EReal.toReal_nonneg (metricSlope_nonneg φ _))
              (hanti_ms hr.1 hT hr.2) hq0.le
    linarith [hφ_sub0 T hT]
  -- Remark 2.4.16 for `1 < p`, `λ = 0`: `u₀ ∈ D(|∂φ|)` extends everything to `t = 0`
  have hrem2416 : metricSlope φ u₀ < ⊤ →
      (∀ t > 0, (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T)) ∧
      Tendsto (fun s => (metricSlope φ (uExt s)).toReal) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (uExt s) u₀ / s) (𝓝[>] 0)
        (𝓝 ((metricSlope φ u₀).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-((metricSlope φ u₀).toReal ^ q)) (Ici 0) 0 := by
    intro hms0_lt
    set M₀ : ℝ := (metricSlope φ u₀).toReal
    have hM₀0 : 0 ≤ M₀ := EReal.toReal_nonneg (metricSlope_nonneg φ u₀)
    have hbd_all : ∀ t > 0, (metricSlope φ (u t)).toReal ≤ M₀ := by
      intro t ht
      have h1 := hbound_2427a t ht
      have h2 := iSup_moreauYosidaP_eq_metricSlope_rpow_div_of_zero hnb hconv hp hu₀
      have h3 : (φ u₀ - moreauYosidaP φ p t u₀).toENNReal / ENNReal.ofReal t ≤
          (metricSlope φ u₀).toENNReal ^ q / ENNReal.ofReal q := by
        rw [← h2]
        exact le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) =>
          (φ u₀ - moreauYosidaP φ p τ u₀).toENNReal / ENNReal.ofReal τ) t ht
      have h4 : ENNReal.ofReal ((metricSlope φ (u t)).toReal ^ q / q) ≤
          (φ u₀ - moreauYosidaP φ p t u₀).toENNReal / ENNReal.ofReal t := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne') (Or.inl ENNReal.ofReal_ne_top),
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (EReal.toReal_nonneg (metricSlope_nonneg φ _)) _) hq0.le)]
        simpa [div_mul_eq_mul_div, mul_comm, mul_div_assoc] using h1
      have h5 := h4.trans h3
      rw [EReal.toENNReal_of_ne_top hms0_lt.ne, show (metricSlope φ u₀).toReal = M₀ from rfl,
        ENNReal.ofReal_rpow_of_nonneg hM₀0 hq0.le,
        ← ENNReal.ofReal_div_of_pos hq0,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg (Real.rpow_nonneg hM₀0 q) hq0.le),
        div_le_div_iff_of_pos_right hq0] at h5
      have hnn := EReal.toReal_nonneg (metricSlope_nonneg φ (u t))
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn q) h5 (one_div_nonneg.2 hq0.le)
      rwa [← Real.rpow_mul hnn, ← Real.rpow_mul hM₀0, mul_one_div_cancel hq0.ne',
        Real.rpow_one, Real.rpow_one] at hpow
    have hSr_le_M₀ : ∀ t > 0, Sr t ≤ M₀ := fun t ht => by rw [← hms_eq_Sr t ht]; exact hbd_all t ht
    have hdist0_Sr : ∀ t > 0, dist u₀ (u t) ≤ ∫ r in (0 : ℝ)..t, Sr r ^ (q - 1) := by
      intro t ht
      have h1 := edist_zero_le_lintegral_metricDeriv hlim hcurve ht
      have hsub1 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_eq_md
      have hsub2 := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) t ⊆ Ioi 0 from fun _ hr => hr.1) hae_slope_Gr
      have hae_0t : metricDeriv u =ᵐ[volume.restrict (Ioc 0 t)]
          (fun r => ENNReal.ofReal (Sr r ^ (q - 1))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub1, hsub2] with r hr hmd hgr
        rw [hmd, hgr, ← hSr_eq_enn r hr.1, ENNReal.ofReal_rpow_of_nonneg (hSr_nonneg r) hq_sub_pos.le]
      have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
        (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
      have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc 0 t) := by
        refine Integrable.mono' (integrableOn_const (C := M₀ ^ (q - 1)) measure_Ioc_lt_top.ne)
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
        exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_le_M₀ r hr.1) hq_sub_pos.le
      rw [lintegral_congr_ae hae_0t, ← ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall fun r => Real.rpow_nonneg (hSr_nonneg r) _),
        edist_dist, ← intervalIntegral.integral_of_le ht.le] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg ht.le fun r _ =>
        Real.rpow_nonneg (hSr_nonneg r) _)).1 h1
    have hlip0 : ∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K uExt (Icc 0 T) := by
      intro T _
      refine ⟨⟨M₀ ^ (q - 1), Real.rpow_nonneg hM₀0 _⟩,
        LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
      wlog hxy : x ≤ y generalizing x y
      · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · simp
      have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
        (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
      have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc x y) := by
        refine Integrable.mono' (integrableOn_const (C := M₀ ^ (q - 1)) measure_Ioc_lt_top.ne)
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
        exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_le_M₀ r (hx.1.trans_lt hr.1)) hq_sub_pos.le
      have hdist_xy : dist (uExt x) (uExt y) ≤ ∫ r in x..y, Sr r ^ (q - 1) := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · rw [huExt_zero, huExt_eq y hxy_lt]; exact hdist0_Sr y hxy_lt
        · rw [huExt_eq x hx_pos, huExt_eq y (hx_pos.trans hxy_lt)]; exact hdist_le_Sr x y hx_pos hxy
      calc dist (uExt x) (uExt y) ≤ ∫ r in x..y, Sr r ^ (q - 1) := hdist_xy
        _ ≤ ∫ _ in x..y, M₀ ^ (q - 1) := by
            rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hxy]
            exact setIntegral_mono_on hInt (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
              fun r hr => Real.rpow_le_rpow (hSr_nonneg r) (hSr_le_M₀ r (hx.1.trans_lt hr.1)) hq_sub_pos.le
        _ = M₀ ^ (q - 1) * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        _ = (⟨M₀ ^ (q - 1), Real.rpow_nonneg hM₀0 _⟩ : ℝ≥0) * dist x y := by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    have hSr_lim0 : Tendsto Sr (𝓝[>] 0) (𝓝 M₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlsc_ms : LowerSemicontinuous (metricSlope φ) :=
        lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
      have hlt : ((M₀ - ε : ℝ) : EReal) < metricSlope φ u₀ := by
        rw [← EReal.coe_toReal hms0_lt.ne (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ u₀))),
          EReal.coe_lt_coe_iff]; linarith
      filter_upwards [hlim.eventually (hlsc_ms u₀ _ hlt), self_mem_nhdsWithin] with t ht_lsc (ht : 0 < t)
      have hlow : M₀ - ε < Sr t := by
        rw [← hms_eq_Sr t ht]
        have h1 : ((M₀ - ε : ℝ) : EReal) < metricSlope φ (u t) := ht_lsc
        rw [← EReal.coe_toReal (hms_lt_all t ht).ne
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))),
          EReal.coe_lt_coe_iff] at h1
        exact h1
      have hhigh := hSr_le_M₀ t ht
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hms_lim0 : Tendsto (fun s => (metricSlope φ (uExt s)).toReal) (𝓝[>] 0) (𝓝 M₀) :=
      hSr_lim0.congr' (Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) => by
        dsimp only; rw [huExt_eq s hs, hms_eq_Sr s hs])
    have hlimsup_d0 : Filter.limsup (fun s => ENNReal.ofReal (dist (uExt s) (uExt 0) / (s - 0))) (𝓝[>] 0) ≤
        ENNReal.ofReal (M₀ ^ (q - 1)) := by
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [huExt_eq s hs, huExt_zero, sub_zero, dist_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hs]
      have hmeas : Measurable (fun r => Sr r ^ (q - 1)) :=
        (ENNReal.measurable_toReal.comp hGr_meas).pow_const (q - 1)
      have hInt : IntegrableOn (fun r => Sr r ^ (q - 1)) (Ioc 0 s) := by
        refine Integrable.mono' (integrableOn_const (C := M₀ ^ (q - 1)) measure_Ioc_lt_top.ne)
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hSr_nonneg r) _)]
        exact Real.rpow_le_rpow (hSr_nonneg r) (hSr_le_M₀ r hr.1) hq_sub_pos.le
      calc dist u₀ (u s) ≤ ∫ r in (0 : ℝ)..s, Sr r ^ (q - 1) := hdist0_Sr s hs
        _ ≤ ∫ _ in (0 : ℝ)..s, M₀ ^ (q - 1) := by
            rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
            exact setIntegral_mono_on hInt (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
              fun r hr => Real.rpow_le_rpow (hSr_nonneg r) (hSr_le_M₀ r hr.1) hq_sub_pos.le
        _ = M₀ ^ (q - 1) * s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hderiv0 : HasDerivWithinAt (fun s => (φ (uExt s)).toReal) (-(M₀ ^ q)) (Ici 0) 0 := by
      have hInt_ex : ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) (0 + δ), IntervalIntegrable (fun r => -(Sr r ^ q)) volume 0 x := by
        refine ⟨1, zero_lt_one, fun x hx => ?_⟩
        rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
        · exact IntervalIntegrable.refl
        · exact (hSr_int0 x hx_pos).neg
      have htend_q : Tendsto (fun r => -(Sr r ^ q)) (𝓝[>] 0) (𝓝 (-(M₀ ^ q))) :=
        ((hSr_lim0.rpow_const (Or.inr hq0.le))).neg
      have h1 := hasDerivWithinAt_integral_of_tendsto_nhdsGT hInt_ex htend_q
      have h2 := h1.const_add (φ u₀).toReal
      refine h2.congr (fun s (hs : 0 ≤ s) => ?_) (by simp [huExt_zero])
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [huExt_zero]
      · rw [huExt_eq s hs_pos, intervalIntegral.integral_neg]; linarith [hφ_sub0 s hs_pos]
    have hdom_ev0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), uExt s ∈ dom φ :=
      Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) => by rw [huExt_eq s hs]; exact hdom_all s hs
    have hcont_right0 : Tendsto uExt (𝓝[>] 0) (𝓝 (uExt 0)) := by
      rw [huExt_zero]
      exact hlim.congr' (Eventually.mono self_mem_nhdsWithin fun s (hs : 0 < s) => (huExt_eq s hs).symm)
    have hms_le0 : (metricSlope φ (uExt 0)).toENNReal ≤ ENNReal.ofReal M₀ := by
      rw [huExt_zero, EReal.toENNReal_of_ne_top hms0_lt.ne]
    obtain ⟨_, _, hd0, hder0⟩ := right_deriv_squeeze hnb hp hM₀0 (huExt_zero ▸ hu₀)
      hdom_ev0 hcont_right0 hms_le0 hlimsup_d0 hderiv0
    rw [huExt_zero] at hd0 hder0
    exact ⟨hbd_all, hlip0, hms_lim0, by simpa [sub_zero] using hd0, hder0⟩
  exact ⟨hlip, hms_lt_all, hanti_ms, hrcont_ms, hconvex_E, hbound_2427a, hbound_2427b,
    fun t ht => ⟨(hpointwise t ht).2.2.1, (hpointwise t ht).2.2.2⟩, hrem2416⟩

/-! ### Bridge C: Helly selection + Fatou from discrete solutions to antitone slope representative -/

private theorem measurable_partition_index (P : Partition) : Measurable P.index := by
  refine measurable_to_countable' fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · convert measurableSet_Iic (a := (0 : ℝ)) using 1
    ext s; exact P.index_eq_zero_iff
  · convert measurableSet_Ioc (a := P.t (n - 1)) (b := P.t n) using 1
    ext s; exact P.index_eq_iff hn

private theorem partition_index_mono (P : Partition) : Monotone P.index :=
  fun _ _ hst => P.index_le_of_le_t (hst.trans (P.le_t_index _))

private theorem partition_t_index_lt_add_mesh (P : Partition) {t : ℝ} (ht : 0 < t) :
    P.t (P.index t) < t + P.mesh := by
  have hpos : 0 < P.index t := by
    by_contra h0; push Not at h0
    have := P.index_eq_zero_iff.1 (Nat.le_zero.1 h0); linarith
  have hmem := (P.index_eq_iff hpos).1 rfl
  have hsucc : P.t (P.index t) = P.t (P.index t - 1) + P.step (P.index t - 1) := by
    have := P.t_succ (P.index t - 1)
    rwa [Nat.sub_add_cancel hpos] at this
  linarith [hmem.1, P.step_le_mesh (P.index t - 1)]

private theorem tendsto_lamTau_of_mesh {lam : ℝ} {P : ℕ → Partition}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k => lamTau lam (P k)) atTop (𝓝 lam) := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + lam * x) lam 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).const_add 1
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + lam * x)) lam 0 := by
    simpa [mul_zero, add_zero, div_one] using h1.log (by norm_num)
  have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2
  have hmesh_ne : Tendsto (fun k => (P k).mesh) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmesh
      (Eventually.of_forall fun k => (P k).mesh_pos.ne')
  refine (h3.comp hmesh_ne).congr fun k => ?_
  simp only [Function.comp_apply, lamTau, zero_add, mul_zero, add_zero, Real.log_one, sub_zero,
    smul_eq_mul, inv_mul_eq_div]

private theorem ae_eq_of_ae_le_of_lintegral_le {μ : Measure ℝ} {f g : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hle : ∀ᵐ r ∂μ, f r ≤ g r)
    (hint : ∫⁻ r, g r ∂μ ≤ ∫⁻ r, f r ∂μ) (hfin : ∫⁻ r, f r ∂μ < ⊤) :
    f =ᵐ[μ] g := by
  have hsub0 : ∫⁻ r, (g r - f r) ∂μ = 0 := by
    have hadd : ∫⁻ r, (g r - f r) ∂μ + ∫⁻ r, f r ∂μ = ∫⁻ r, g r ∂μ := by
      rw [← lintegral_add_right' _ hf]
      exact lintegral_congr_ae (hle.mono fun r hr => tsub_add_cancel_of_le hr)
    have hle0 : ∫⁻ r, (g r - f r) ∂μ + ∫⁻ r, f r ∂μ ≤ 0 + ∫⁻ r, f r ∂μ := by
      rw [hadd, zero_add]; exact hint
    exact le_antisymm ((ENNReal.add_le_add_iff_right hfin.ne).1 hle0) bot_le
  have hsub_ae := (lintegral_eq_zero_iff' (hg.sub hf)).1 hsub0
  filter_upwards [hle, hsub_ae] with r hr1 hr2
  exact le_antisymm hr1 (tsub_eq_zero_iff_le.1 hr2)

private theorem ennreal_liminf_le_limsup {a : ℕ → ℝ≥0∞} :
    Filter.liminf a atTop ≤ Filter.limsup a atTop :=
  Filter.liminf_le_limsup

private theorem ennreal_limsup_le_limsup {a b : ℕ → ℝ≥0∞} (h : ∀ᶠ k in atTop, a k ≤ b k) :
    Filter.limsup a atTop ≤ Filter.limsup b atTop :=
  Filter.limsup_le_limsup h

private theorem ennreal_limsup_const_mul_le {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (a : ℕ → ℝ≥0∞) :
    Filter.limsup (fun k => c * a k) atTop ≤ c * Filter.limsup a atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  have hdiv : Filter.limsup a atTop < y / c := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hctop), mul_comm]; exact hy
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt hdiv] with k hk
  have h1 := ((ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hctop)).1 hk).le
  rwa [mul_comm] at h1

private theorem liminf_le_liminf_subseq {a : ℕ → ℝ≥0∞} {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) :
    Filter.liminf a atTop ≤ Filter.liminf (fun m => a (j m)) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc =>
    Filter.le_liminf_of_le (by isBoundedDefault)
      ((hj.eventually (Filter.eventually_lt_of_lt_liminf hc)).mono fun _ h => h.le)

private theorem limsup_subseq_le_limsup {a : ℕ → ℝ≥0∞} {j : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) :
    Filter.limsup (fun m => a (j m)) atTop ≤ Filter.limsup a atTop :=
  le_of_forall_gt_imp_ge_of_dense fun c hc =>
    Filter.limsup_le_of_le (by isBoundedDefault)
      ((hj.eventually (Filter.eventually_lt_of_limsup_lt hc)).mono fun _ h => h.le)

/-- Along any `p`-discrete solution (`1 < p`) starting in `dom φ`, the interpolated slope raised to
`q = p.conjExponent` is bounded pointwise on `(0, ∞)` by the discrete speed raised to `p`
(from Lemma 3.1.3 / `metricSlope_le_of_mem_resolvent`). -/
theorem metricSlope_interp_rpow_le_speed_rpow {φ : X → EReal} (hnb : NeverBot φ)
    {p : ℝ} (hp : 1 < p) {P : Partition} {U : ℕ → X} (hU : IsDiscreteSolution φ p P U)
    (hU0 : U 0 ∈ dom φ) {t : ℝ} (ht : 0 < t) :
    (metricSlope φ (P.interp U t)).toENNReal ^ p.conjExponent ≤
      ENNReal.ofReal (P.speed U t) ^ p := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hp1_q : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one
    field_simp [hpq.pos.ne', hq0.ne'] at hinv ⊢; linarith
  have hidx_pos : 0 < P.index t := by
    by_contra h0; push Not at h0
    have := P.index_eq_zero_iff.1 (Nat.le_zero.1 h0); linarith
  set n : ℕ := P.index t - 1
  have hidx_eq : P.index t = n + 1 := (Nat.sub_add_cancel hidx_pos).symm
  have hres : U (n + 1) ∈ resolvent φ p (P.step n) (U n) := hU n
  have h1 := metricSlope_le_of_mem_resolvent hnb ⟨U 0, hU0⟩ hp (P.step_pos n) hres
  have hspeed_eq : P.speed U t = dist (U (n + 1)) (U n) / P.step n := by
    simp [Partition.speed, hidx_eq]
  have hspeed_nn : 0 ≤ P.speed U t := by
    rw [hspeed_eq]; exact div_nonneg dist_nonneg (P.step_pos n).le
  have hinterp_eq : P.interp U t = U (n + 1) := by simp [Partition.interp, hidx_eq]
  rw [hinterp_eq]
  have h2 : (metricSlope φ (U (n + 1))).toENNReal ≤ ENNReal.ofReal (P.speed U t ^ (p - 1)) := by
    rw [hspeed_eq]
    have hto := EReal.toENNReal_le_toENNReal h1
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe] at hto
  calc (metricSlope φ (U (n + 1))).toENNReal ^ q
      ≤ ENNReal.ofReal (P.speed U t ^ (p - 1)) ^ q := ENNReal.rpow_le_rpow h2 hq0.le
    _ = ENNReal.ofReal (P.speed U t) ^ ((p - 1) * q) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hspeed_nn (sub_pos.2 hp).le, ← ENNReal.rpow_mul]
    _ = ENNReal.ofReal (P.speed U t) ^ p := by rw [hp1_q]

/-- **AGS Section 3.4 Helly + Fatou bridge (`p = 2`, all `λ ∈ ℝ`):**
for a `λ`-convex functional (`HasConvexMMFunctional φ lam`) and a sequence of `2`-discrete
solutions `(P k, U k)` with `(P k).mesh → 0` satisfying pointwise slope lower semicontinuity
and the `L²_loc` slope limsup bound (supplied e.g. by AGS (2.3.7) via
`metricSlope_interp_rpow_le_speed_rpow`), there exists an antitone function `G : ℝ → ℝ≥0∞` on
`(0, ∞)` agreeing a.e. with `t ↦ e^{λ t} |∂φ|(u(t))`. -/
theorem exists_antitone_ae_eq_of_discrete_approx {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ 2 (P k) (U k)) (hU0 : ∀ k, U k 0 ∈ dom φ)
    {u : ℝ → X}
    (hslope_lsc : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤
      Filter.liminf (fun k => (metricSlope φ ((P k).interp (U k) t)).toENNReal) atTop)
    (hmeas : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal) (volume.restrict (Ioi 0)))
    (hfin : ∀ T > 0, ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤)
    (hlimsup : ∀ T > 0,
      Filter.limsup (fun k => ∫⁻ r in Ioc 0 T, (metricSlope φ ((P k).interp (U k) r)).toENNReal ^ (2 : ℝ)) atTop ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) :
    ∃ G : ℝ → ℝ≥0∞, AntitoneOn G (Ioi 0) ∧
      (fun t => ENNReal.ofReal (Real.exp (lam * t)) * (metricSlope φ (u t)).toENNReal) =ᵐ[volume.restrict (Ioi 0)] G := by
  classical
  -- Discrete rescaled slopes `Gk k t = e^{λ_k t_k^{n(t)}} |∂φ|(U_k^{n(t)})` when `1 + λ |τ_k| > 0`
  obtain ⟨Gk, hGk_def⟩ : ∃ Gk : ℕ → ℝ → ℝ≥0∞, ∀ k t, Gk k t =
      if 0 < 1 + lam * (P k).mesh then
        ENNReal.ofReal (Real.exp (lamTau lam (P k) * (P k).t ((P k).index t))) *
          (metricSlope φ ((P k).interp (U k) t)).toENNReal
      else 0 := ⟨_, fun _ _ => rfl⟩
  have hGk_anti : ∀ k, Antitone (fun x : Ioi (0 : ℝ) => Gk k x.1) := by
    intro k x y hxy
    dsimp only
    rw [hGk_def, hGk_def]
    split_ifs with hadm
    · have hdisc := antitone_exp_mul_metricSlope_discrete hnb hconv hadm (hU k) (hU0 k)
      exact hdisc (partition_index_mono (P k) hxy)
    · exact le_rfl
  obtain ⟨j, f, hj_mono, hf_anti, hf_lim⟩ :=
    helly_selection (α := Ioi (0 : ℝ)) (β := ℝ≥0∞) (fun k x => Gk k x.1) hGk_anti
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ → ℝ≥0∞, ∀ t, G t = if ht : 0 < t then f ⟨t, ht⟩ else 0 :=
    ⟨_, fun _ => rfl⟩
  have hG_anti : AntitoneOn G (Ioi 0) := by
    intro s (hs : 0 < s) t (ht : 0 < t) hst
    rw [hG_def, hG_def, dite_eq_left hs, dite_eq_left ht]
    exact hf_anti hst
  have hG_lim : ∀ t > 0, Tendsto (fun m => Gk (j m) t) atTop (𝓝 (G t)) := by
    intro t ht
    rw [hG_def, dite_eq_left ht]
    exact hf_lim ⟨t, ht⟩
  have hlam_lim : Tendsto (fun k => lamTau lam (P k)) atTop (𝓝 lam) :=
    tendsto_lamTau_of_mesh hmesh
  have hadm_ev : ∀ᶠ k in atTop, 0 < 1 + lam * (P k).mesh := by
    have h1 : Tendsto (fun k => 1 + lam * (P k).mesh) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hmesh.const_mul lam)
    exact h1.eventually (lt_mem_nhds zero_lt_one)
  -- Pointwise lower bound `e^{λ t} |∂φ|(u t) ≤ G t` for all `t > 0`
  have hle_pt : ∀ t > 0, ENNReal.ofReal (Real.exp (lam * t)) * (metricSlope φ (u t)).toENNReal ≤ G t := by
    intro t ht
    have ht_lim : Tendsto (fun k => (P k).t ((P k).index t)) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hmesh.const_add t) (Eventually.of_forall fun k => (P k).le_t_index t)
        (Eventually.of_forall fun k => (partition_t_index_lt_add_mesh (P k) ht).le)
    have hexp_lim : Tendsto (fun m => ENNReal.ofReal (Real.exp (lamTau lam (P (j m)) *
        (P (j m)).t ((P (j m)).index t)))) atTop (𝓝 (ENNReal.ofReal (Real.exp (lam * t)))) :=
      ((ENNReal.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp
        ((hlam_lim.comp hj_mono.tendsto_atTop).mul (ht_lim.comp hj_mono.tendsto_atTop))
    have hliminf_sub : (metricSlope φ (u t)).toENNReal ≤
        Filter.liminf (fun m => (metricSlope φ ((P (j m)).interp (U (j m)) t)).toENNReal) atTop :=
      (hslope_lsc t ht).trans (liminf_le_liminf_subseq hj_mono.tendsto_atTop)
    have hmul_liminf : ENNReal.ofReal (Real.exp (lam * t)) *
        Filter.liminf (fun m => (metricSlope φ ((P (j m)).interp (U (j m)) t)).toENNReal) atTop ≤
        Filter.liminf (fun m => Gk (j m) t) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
      set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * t))
      have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hdiv_lt : y / c < Filter.liminf (fun m => (metricSlope φ ((P (j m)).interp (U (j m)) t)).toENNReal) atTop := by
        rw [ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop), mul_comm]; exact hy
      obtain ⟨b', hb'_gt, hb'_lt⟩ := exists_between hdiv_lt
      have hb'0 : 0 < b' := lt_of_le_of_lt bot_le hb'_gt
      have hmul_gt : y < b' * c := (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hctop)).1 hb'_gt
      have hb'_ne_top : b' ≠ ⊤ := ne_top_of_lt (hb'_lt.trans_le le_top)
      have hdiv2 : y / b' < c := by
        rw [ENNReal.div_lt_iff (Or.inl hb'0.ne') (Or.inl hb'_ne_top), mul_comm]; exact hmul_gt
      obtain ⟨c', hc'_gt, hc'_lt⟩ := exists_between hdiv2
      have h1 : ∀ᶠ m in atTop, c' < ENNReal.ofReal (Real.exp (lamTau lam (P (j m)) *
          (P (j m)).t ((P (j m)).index t))) := hexp_lim.eventually (lt_mem_nhds hc'_lt)
      have h2 : ∀ᶠ m in atTop, b' < (metricSlope φ ((P (j m)).interp (U (j m)) t)).toENNReal :=
        Filter.eventually_lt_of_lt_liminf hb'_lt
      have h3 : ∀ᶠ m in atTop, 0 < 1 + lam * (P (j m)).mesh :=
        hj_mono.tendsto_atTop.eventually hadm_ev
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [h1, h2, h3] with m hm1 hm2 hm3
      have hy_le : y ≤ c' * b' :=
        ((ENNReal.div_lt_iff (Or.inl hb'0.ne') (Or.inl hb'_ne_top)).1 hc'_gt).le
      calc y ≤ c' * b' := hy_le
        _ ≤ Gk (j m) t := by
            rw [hGk_def, ite_eq_left hm3]
            exact mul_le_mul' hm1.le hm2.le
    calc ENNReal.ofReal (Real.exp (lam * t)) * (metricSlope φ (u t)).toENNReal
        ≤ ENNReal.ofReal (Real.exp (lam * t)) *
          Filter.liminf (fun m => (metricSlope φ ((P (j m)).interp (U (j m)) t)).toENNReal) atTop := by
          gcongr
      _ ≤ Filter.liminf (fun m => Gk (j m) t) atTop := hmul_liminf
      _ = G t := (hG_lim t ht).liminf_eq
  -- For every `T > 0`, Fatou + `hlimsup` gives `∫⁻_{(0, T]} (e^{-λ r} G r)^2 ≤ ∫⁻_{(0, T]} |∂φ|(u r)^2`
  have hae_T : ∀ T > 0, (fun r => ENNReal.ofReal (Real.exp (lam * r)) * (metricSlope φ (u r)).toENNReal) =ᵐ[volume.restrict (Ioc 0 T)] G := by
    intro T hT
    have hGk_meas : ∀ k, Measurable (Gk k) := by
      intro k
      have hfun : Gk k = fun t => if 0 < 1 + lam * (P k).mesh then
          ENNReal.ofReal (Real.exp (lamTau lam (P k) * (P k).t ((P k).index t))) *
            (metricSlope φ ((P k).interp (U k) t)).toENNReal else 0 := funext (hGk_def k)
      rw [hfun]
      split_ifs
      · have hidx := measurable_partition_index (P k)
        have h1 : Measurable (fun t => ENNReal.ofReal (Real.exp (lamTau lam (P k) * (P k).t ((P k).index t)))) :=
          (measurable_of_countable (fun n => ENNReal.ofReal (Real.exp (lamTau lam (P k) * (P k).t n)))).comp hidx
        have h2 : Measurable (fun t => (metricSlope φ ((P k).interp (U k) t)).toENNReal) :=
          (measurable_of_countable (fun n => (metricSlope φ (U k n)).toENNReal)).comp hidx
        exact h1.mul h2
      · exact measurable_const
    have hG_meas : AEMeasurable G (volume.restrict (Ioc 0 T)) := by
      have h1 : (fun r => Filter.liminf (fun m => Gk (j m) r) atTop) =ᵐ[volume.restrict (Ioc 0 T)] G := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (hG_lim r hr.1).liminf_eq
      exact (Measurable.liminf (fun m => hGk_meas (j m))).aemeasurable.congr h1
    have hInt_le : ∫⁻ r in Ioc 0 T, (ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ) ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
      have hfatou : ∫⁻ r in Ioc 0 T, (ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ) ≤
          Filter.liminf (fun m => ∫⁻ r in Ioc 0 T,
            (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ)) atTop := by
        have hEq : ∫⁻ r in Ioc 0 T, (ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ) =
            ∫⁻ r in Ioc 0 T, Filter.liminf (fun m =>
              (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ)) atTop := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
          have h1 : Tendsto (fun m => (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ))
              atTop (𝓝 ((ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ))) :=
            ((ENNReal.continuous_rpow_const (y := 2)).tendsto _).comp
              ((ENNReal.Tendsto.const_mul (hG_lim r hr.1) (Or.inr ENNReal.ofReal_ne_top)))
          exact h1.liminf_eq.symm
        rw [hEq]
        refine lintegral_liminf_le' fun m => ?_
        exact (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).measurable.mul (hGk_meas (j m))).pow_const 2).aemeasurable
      have hbound_eps : ∀ ε > 0,
          Filter.liminf (fun m => ∫⁻ r in Ioc 0 T,
            (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ)) atTop ≤
          ENNReal.ofReal (Real.exp (2 * ε)) *
            ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
        intro ε hε
        have herr_lim : Tendsto (fun k => |lamTau lam (P k) - lam| * (T + (P k).mesh) + |lam| * (P k).mesh)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun k => |lamTau lam (P k) - lam|) atTop (𝓝 0) := by
            simpa [sub_self, abs_zero] using (hlam_lim.sub_const lam).abs
          have h2 : Tendsto (fun k => T + (P k).mesh) atTop (𝓝 T) := by
            simpa using hmesh.const_add T
          have h3 : Tendsto (fun k => |lam| * (P k).mesh) atTop (𝓝 0) := by
            simpa using hmesh.const_mul |lam|
          simpa using (h1.mul h2).add h3
        have hev : ∀ᶠ k in atTop,
            ∫⁻ r in Ioc 0 T, (ENNReal.ofReal (Real.exp (-lam * r)) * Gk k r) ^ (2 : ℝ) ≤
            ENNReal.ofReal (Real.exp (2 * ε)) *
              ∫⁻ r in Ioc 0 T, (metricSlope φ ((P k).interp (U k) r)).toENNReal ^ (2 : ℝ) := by
          filter_upwards [hadm_ev, herr_lim.eventually (gt_mem_nhds hε)] with k hadm herr
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          rw [hGk_def, ite_eq_left hadm, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          gcongr
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.exp_mul]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have ht_ge : r ≤ (P k).t ((P k).index r) := (P k).le_t_index r
          have ht_le : (P k).t ((P k).index r) ≤ r + (P k).mesh :=
            (partition_t_index_lt_add_mesh (P k) hr.1).le
          have ht_nonneg : 0 ≤ (P k).t ((P k).index r) := (P k).t_nonneg _
          have hdiff : -lam * r + lamTau lam (P k) * (P k).t ((P k).index r) ≤ ε := by
            have hdecomp : -lam * r + lamTau lam (P k) * (P k).t ((P k).index r) =
                (lamTau lam (P k) - lam) * (P k).t ((P k).index r) +
                lam * ((P k).t ((P k).index r) - r) := by ring
            rw [hdecomp]
            have h1 : (lamTau lam (P k) - lam) * (P k).t ((P k).index r) ≤
                |lamTau lam (P k) - lam| * (T + (P k).mesh) := by
              calc (lamTau lam (P k) - lam) * (P k).t ((P k).index r)
                  ≤ |lamTau lam (P k) - lam| * (P k).t ((P k).index r) :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) ht_nonneg
                _ ≤ |lamTau lam (P k) - lam| * (T + (P k).mesh) :=
                    mul_le_mul_of_nonneg_left (by linarith [hr.2]) (abs_nonneg _)
            have h2 : lam * ((P k).t ((P k).index r) - r) ≤ |lam| * (P k).mesh := by
              calc lam * ((P k).t ((P k).index r) - r)
                  ≤ |lam| * ((P k).t ((P k).index r) - r) :=
                    mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.2 ht_ge)
                _ ≤ |lam| * (P k).mesh := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            linarith
          linarith
        calc Filter.liminf (fun m => ∫⁻ r in Ioc 0 T,
                (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ)) atTop
            ≤ Filter.limsup (fun m => ∫⁻ r in Ioc 0 T,
                (ENNReal.ofReal (Real.exp (-lam * r)) * Gk (j m) r) ^ (2 : ℝ)) atTop :=
              ennreal_liminf_le_limsup
          _ ≤ Filter.limsup (fun k => ∫⁻ r in Ioc 0 T,
                (ENNReal.ofReal (Real.exp (-lam * r)) * Gk k r) ^ (2 : ℝ)) atTop :=
              limsup_subseq_le_limsup
                (a := fun k => ∫⁻ r in Ioc 0 T, (ENNReal.ofReal (Real.exp (-lam * r)) * Gk k r) ^ (2 : ℝ))
                hj_mono.tendsto_atTop
          _ ≤ Filter.limsup (fun k => ENNReal.ofReal (Real.exp (2 * ε)) *
                ∫⁻ r in Ioc 0 T, (metricSlope φ ((P k).interp (U k) r)).toENNReal ^ (2 : ℝ)) atTop :=
              ennreal_limsup_le_limsup hev
          _ ≤ ENNReal.ofReal (Real.exp (2 * ε)) *
                Filter.limsup (fun k => ∫⁻ r in Ioc 0 T,
                  (metricSlope φ ((P k).interp (U k) r)).toENNReal ^ (2 : ℝ)) atTop :=
              ennreal_limsup_const_mul_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top _
          _ ≤ ENNReal.ofReal (Real.exp (2 * ε)) *
                ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
              gcongr; exact hlimsup T hT
      have hcont_eps : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε)) *
          ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) (𝓝[>] 0)
          (𝓝 (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ))) := by
        have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) 0 :=
            (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousAt
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (hfin T hT).ne)
      exact hfatou.trans (ge_of_tendsto hcont_eps
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => hbound_eps ε hε))
    -- Apply `ae_eq_of_ae_le_of_lintegral_le` to `|∂φ|(u r)^2 ≤ (e^{-λ r} G r)^2`
    have hle_sq : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)),
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) ≤
          (ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have h1 : ENNReal.ofReal (Real.exp (-lam * r)) *
          (ENNReal.ofReal (Real.exp (lam * r)) * (metricSlope φ (u r)).toENNReal) ≤
          ENNReal.ofReal (Real.exp (-lam * r)) * G r := by gcongr; exact hle_pt r hr.1
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -lam * r + lam * r = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
    have hf_m : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal ^ (2 : ℝ)) (volume.restrict (Ioc 0 T)) :=
      (hmeas.mono_set (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1)).pow_const 2
    have hg_m : AEMeasurable (fun r => (ENNReal.ofReal (Real.exp (-lam * r)) * G r) ^ (2 : ℝ))
        (volume.restrict (Ioc 0 T)) :=
      (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).measurable.aemeasurable.mul hG_meas).pow_const 2)
    have hae_sq := ae_eq_of_ae_le_of_lintegral_le hf_m hg_m hle_sq hInt_le (hfin T hT)
    filter_upwards [hae_sq] with r hr
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ ((1 / 2 : ℝ))) hr
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num),
      ENNReal.rpow_one, ENNReal.rpow_one] at h1
    have h2 := congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal (Real.exp (lam * r)) * x) h1
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show lam * r + -lam * r = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h2
  refine ⟨G, hG_anti, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hall : ∀ n : ℕ, ∀ᵐ r, r ∈ Ioc (0 : ℝ) (n + 1 : ℝ) →
      ENNReal.ofReal (Real.exp (lam * r)) * (metricSlope φ (u r)).toENNReal = G r :=
    fun n => (ae_restrict_iff' measurableSet_Ioc).1 (hae_T (n + 1) (by positivity))
  filter_upwards [ae_all_iff.2 hall] with r hr hr0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact hr n ⟨hr0, by linarith⟩

/-- **AGS Section 3.4 / Remark 2.4.17 Helly + Fatou bridge (general `1 < p`, `λ = 0`):**
for a `0`-convex functional (`HasConvexMMFunctional φ 0`) and a sequence of `p`-discrete solutions
`(P k, U k)` with `(P k).mesh → 0` satisfying pointwise slope lower semicontinuity and the
`L^q_loc` slope limsup bound (supplied e.g. by AGS (2.3.7) via
`metricSlope_interp_rpow_le_speed_rpow`), there exists an antitone function `G : ℝ → ℝ≥0∞` on
`(0, ∞)` agreeing a.e. with `t ↦ |∂φ|(u(t))`. -/
theorem exists_antitone_ae_eq_of_discrete_approx_p {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p)
    {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k)) (hU0 : ∀ k, U k 0 ∈ dom φ)
    {u : ℝ → X}
    (hslope_lsc : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤
      Filter.liminf (fun k => (metricSlope φ ((P k).interp (U k) t)).toENNReal) atTop)
    (hmeas : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal) (volume.restrict (Ioi 0)))
    (hfin : ∀ T > 0, ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ p.conjExponent < ⊤)
    (hlimsup : ∀ T > 0,
      Filter.limsup (fun k => ∫⁻ r in Ioc 0 T, (metricSlope φ ((P k).interp (U k) r)).toENNReal ^ p.conjExponent) atTop ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ p.conjExponent) :
    ∃ G : ℝ → ℝ≥0∞, AntitoneOn G (Ioi 0) ∧
      (fun t => (metricSlope φ (u t)).toENNReal) =ᵐ[volume.restrict (Ioi 0)] G := by
  set q : ℝ := p.conjExponent
  have hq0 : 0 < q := (Real.HolderConjugate.conjExponent hp).symm.pos
  obtain ⟨Gk, hGk_def⟩ : ∃ Gk : ℕ → ℝ → ℝ≥0∞, ∀ k t, Gk k t = (metricSlope φ ((P k).interp (U k) t)).toENNReal :=
    ⟨_, fun _ _ => rfl⟩
  have hGk_anti : ∀ k, Antitone (fun x : Ioi (0 : ℝ) => Gk k x.1) := fun k _ _ hxy => by
    dsimp only
    rw [hGk_def, hGk_def]
    exact antitone_metricSlope_discrete_of_zero hnb hconv hp (hU k) (hU0 k) (partition_index_mono (P k) hxy)
  obtain ⟨j, f, hj_mono, hf_anti, hf_lim⟩ :=
    helly_selection (α := Ioi (0 : ℝ)) (β := ℝ≥0∞) (fun k x => Gk k x.1) hGk_anti
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ → ℝ≥0∞, ∀ t, G t = if ht : 0 < t then f ⟨t, ht⟩ else 0 :=
    ⟨_, fun _ => rfl⟩
  have hG_anti : AntitoneOn G (Ioi 0) := by
    intro s (hs : 0 < s) t (ht : 0 < t) hst
    rw [hG_def, hG_def, dite_eq_left hs, dite_eq_left ht]
    exact hf_anti hst
  have hG_lim : ∀ t > 0, Tendsto (fun m => Gk (j m) t) atTop (𝓝 (G t)) := by
    intro t ht
    rw [hG_def, dite_eq_left ht]
    exact hf_lim ⟨t, ht⟩
  have hle_pt : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤ G t := fun t ht => by
    calc (metricSlope φ (u t)).toENNReal
        ≤ Filter.liminf (fun m => Gk (j m) t) atTop := by
          simp_rw [hGk_def]
          exact (hslope_lsc t ht).trans (liminf_le_liminf_subseq hj_mono.tendsto_atTop)
      _ = G t := (hG_lim t ht).liminf_eq
  have hae_T : ∀ T > 0, (fun r => (metricSlope φ (u r)).toENNReal) =ᵐ[volume.restrict (Ioc 0 T)] G := by
    intro T hT
    have hGk_meas : ∀ k, Measurable (Gk k) := fun k => by
      rw [show Gk k = fun t => (metricSlope φ ((P k).interp (U k) t)).toENNReal from funext (hGk_def k)]
      exact (measurable_of_countable (fun n => (metricSlope φ (U k n)).toENNReal)).comp
        (measurable_partition_index (P k))
    have hG_meas : AEMeasurable G (volume.restrict (Ioc 0 T)) := by
      have h1 : (fun r => Filter.liminf (fun m => Gk (j m) r) atTop) =ᵐ[volume.restrict (Ioc 0 T)] G := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact (hG_lim r hr.1).liminf_eq
      exact (Measurable.liminf (fun m => hGk_meas (j m))).aemeasurable.congr h1
    have hInt_le : ∫⁻ r in Ioc 0 T, G r ^ q ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q := by
      have hEq : ∫⁻ r in Ioc 0 T, G r ^ q =
          ∫⁻ r in Ioc 0 T, Filter.liminf (fun m => Gk (j m) r ^ q) atTop := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
        have h1 : Tendsto (fun m => Gk (j m) r ^ q) atTop (𝓝 (G r ^ q)) :=
          ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp (hG_lim r hr.1)
        exact h1.liminf_eq.symm
      rw [hEq]
      calc ∫⁻ r in Ioc 0 T, Filter.liminf (fun m => Gk (j m) r ^ q) atTop
          ≤ Filter.liminf (fun m => ∫⁻ r in Ioc 0 T, Gk (j m) r ^ q) atTop :=
            lintegral_liminf_le' fun m => ((hGk_meas (j m)).pow_const q).aemeasurable
        _ ≤ Filter.limsup (fun m => ∫⁻ r in Ioc 0 T, Gk (j m) r ^ q) atTop :=
            ennreal_liminf_le_limsup
        _ ≤ Filter.limsup (fun k => ∫⁻ r in Ioc 0 T, Gk k r ^ q) atTop :=
            limsup_subseq_le_limsup (a := fun k => ∫⁻ r in Ioc 0 T, Gk k r ^ q) hj_mono.tendsto_atTop
        _ ≤ ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q := by
            simp_rw [hGk_def]; exact hlimsup T hT
    have hle_q : ∀ᵐ r ∂(volume.restrict (Ioc 0 T)),
        (metricSlope φ (u r)).toENNReal ^ q ≤ G r ^ q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ENNReal.rpow_le_rpow (hle_pt r hr.1) hq0.le
    have hf_m : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal ^ q) (volume.restrict (Ioc 0 T)) :=
      (hmeas.mono_set (show Ioc (0 : ℝ) T ⊆ Ioi 0 from fun _ hr => hr.1)).pow_const q
    have hae_q := ae_eq_of_ae_le_of_lintegral_le hf_m (hG_meas.pow_const q) hle_q hInt_le (hfin T hT)
    filter_upwards [hae_q] with r hr
    have h1 := congrArg (fun x : ℝ≥0∞ => x ^ (1 / q)) hr
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at h1
  refine ⟨G, hG_anti, ?_⟩
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hall : ∀ n : ℕ, ∀ᵐ r, r ∈ Ioc (0 : ℝ) (n + 1 : ℝ) → (metricSlope φ (u r)).toENNReal = G r :=
    fun n => (ae_restrict_iff' measurableSet_Ioc).1 (hae_T (n + 1) (by positivity))
  filter_upwards [ae_all_iff.2 hall] with r hr hr0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact hr n ⟨hr0, by linarith⟩

end GradientFlows
