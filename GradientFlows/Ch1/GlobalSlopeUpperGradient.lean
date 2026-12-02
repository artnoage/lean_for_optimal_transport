module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.SlopeUpperGradient
public import GradientFlows.Ch1.Hajlasz
public import GradientFlows.Ch1.ChangeOfVariables

/-!
# AGS Theorem 1.2.5, second part: the global slope is a strong upper gradient

* `sub_le_lintegral_globalSlope_of_lipschitz` : the core of the proof on p. 28: for a lower
  semicontinuous `φ > -∞` and a `1`-Lipschitz curve `w` on `[0, L]` with
  `∫_0^L l_φ(w) < ∞`, `φ(w L) - φ(w 0) ≤ ∫_0^L l_φ(w)`.

## Proof (following the book)

`ϕ = φ ∘ w` and `g = l_φ ∘ w` satisfy `ϕ(x) - ϕ(y) ≤ g(x) |x - y|`. Lemma 1.2.6 (codex's
`exists_ac_rep_of_hajlasz`) gives an absolutely continuous `u` equal to `ϕ` a.e. on `(0, L)`.
Lower semicontinuity gives `ϕ ≤ u`, and the one-sided bound at points where `g(x)|x - y|` is small
gives `u ≤ ϕ`, so `ϕ = u` on `(0, L)`. Part 1 (`isWeakUpperGradient_metricSlope`) with
`|∂φ| ≤ l_φ` gives `|u'| ≤ g` a.e., hence `u(b) - u(a) ≤ ∫_a^b g`. The endpoints are handled by
lower semicontinuity at `L` and by the one-sided bound at `0`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-- If `g` is integrable on `(r, b)` and `P` holds a.e. there, then for every `ε > 0` there are
points `x > r` arbitrarily close to `r` with `P x` and `g x * (x - r) < ε`. -/
theorem frequently_mul_sub_lt {g : ℝ → ℝ} {r b : ℝ} (hrb : r < b) (hg : IntegrableOn g (Ioo r b))
    {P : ℝ → Prop} (hP : ∀ᵐ x, x ∈ Ioo r b → P x) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ x in 𝓝[>] r, P x ∧ g x * (x - r) < ε := by
  intro hev
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  set g' := (Ioo r b).indicator g with hg'
  have hg'i : Integrable g' := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have hsmall : ∀ᶠ y in 𝓝[>] r, ∫ x in r..y, g' x < ε := by
    have h := (intervalIntegral.continuous_primitive (fun _ _ => hg'i.intervalIntegrable) r).tendsto
      r
    simp only [intervalIntegral.integral_same] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  obtain ⟨y, hy1, hy2⟩ := (hsmall.and (Ioo_mem_nhdsGT (lt_min hc hrb))).exists
  have hry : r < y := hy2.1
  have hyc : y < c := lt_of_lt_of_le hy2.2 (min_le_left _ _)
  have hyb : y < b := lt_of_lt_of_le hy2.2 (min_le_right _ _)
  have hae : (fun _ => ε) ≤ᵐ[volume.restrict (Icc r y)] fun x => g' x * (y - r) := by
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hr : ∀ᵐ x : ℝ, x ≠ r := by simp [ae_iff, measure_singleton]
    have hy : ∀ᵐ x : ℝ, x ≠ y := by simp [ae_iff, measure_singleton]
    filter_upwards [hP, hr, hy] with x hPx hxr hxy hx
    have hx' : x ∈ Ioo r y := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxr), lt_of_le_of_ne hx.2 hxy⟩
    have hxb : x ∈ Ioo r b := ⟨hx'.1, hx'.2.trans hyb⟩
    have hnot := hsub ⟨hx'.1, hx'.2.trans hyc⟩
    simp only [mem_ofPred_eq, not_and, not_lt] at hnot
    have h1 := hnot (hPx hxb)
    rw [hg', indicator_of_mem hxb]
    have hpos : 0 < g x := by
      by_contra h; push Not at h
      have : g x * (x - r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by linarith [hx'.1])
      linarith
    nlinarith [hx'.2]
  have hint := intervalIntegral.integral_mono_ae_restrict hry.le intervalIntegrable_const
    (hg'i.intervalIntegrable.mul_const (y - r)) hae
  rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const, smul_eq_mul] at hint
  have : ε ≤ ∫ x in r..y, g' x := by
    have hpos : 0 < y - r := sub_pos.2 hry
    nlinarith
  linarith

variable {X : Type*} [MetricSpace X]

/-- **The core of AGS Theorem 1.2.5, second part (p. 28).** For a lower semicontinuous
`φ : X → (-∞, +∞]`, a continuous curve `w` that is `1`-Lipschitz on `[0, L]`, and
`∫_0^L l_φ(w) < ∞`: `φ(w L) - φ(w 0) ≤ ∫_0^L l_φ(w)`. -/
theorem sub_le_lintegral_globalSlope_of_lipschitz {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {w : ℝ → X} (hw : Continuous w) {L : ℝ} (hL : 0 < L)
    (hLip : LipschitzOnWith 1 w (Icc 0 L))
    (hint : ∫⁻ r in Ioc 0 L, (globalSlope φ (w r)).toENNReal < ⊤) :
    φ (w L) - φ (w 0) ≤ ((∫⁻ r in Ioc 0 L, (globalSlope φ (w r)).toENNReal : ℝ≥0∞) : EReal) := by
  set G : ℝ → ℝ≥0∞ := fun r => (globalSlope φ (w r)).toENNReal with hG
  set gr : ℝ → ℝ := fun r => (G r).toReal with hgr
  set f : ℝ → ℝ := fun r => (φ (w r)).toReal with hf
  -- measurability
  have hϕlsc : LowerSemicontinuous fun r => φ (w r) := hlsc.comp hw
  have hGm : Measurable G :=
    ((EReal.continuous_toENNReal.comp_lowerSemicontinuous (lowerSemicontinuous_globalSlope hlsc hnb)
      fun _ _ h => EReal.toENNReal_le_toENNReal h).comp hw).measurable
  have hfm : Measurable f := hϕlsc.measurable.ereal_toReal
  -- integrability of `g`
  have hintIoo : ∫⁻ r in Ioo 0 L, G r ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioc_self) hint).ne
  have hGfin : ∀ᵐ r ∂volume.restrict (Ioo 0 L), G r < ⊤ := ae_lt_top hGm hintIoo
  have hgri : IntegrableOn gr (Ioo 0 L) :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hintIoo
  have hgr0 : ∀ r, 0 ≤ gr r := fun r => ENNReal.toReal_nonneg
  -- points where `l_φ(w r) < ∞`
  have hgood : ∀ r, G r < ⊤ → globalSlope φ (w r) < ⊤ := fun r hr => by
    by_contra h
    rw [not_lt, top_le_iff] at h
    simp [hG, h] at hr
  have hgr_eq : ∀ r, gr r = (globalSlope φ (w r)).toReal := fun r =>
    EReal.toReal_toENNReal (globalSlope_nonneg φ (w r))
  have hφeq : ∀ r, w r ∈ dom φ → φ (w r) = (f r : EReal) := fun r hr =>
    (EReal.coe_toReal hr.ne (hnb _)).symm
  -- the one-sided bound `ϕ(x) - g(x) |x - y| ≤ ϕ(y)`
  have hone : ∀ x ∈ Icc 0 L, G x < ⊤ → ∀ y ∈ Icc 0 L,
      ((f x - gr x * |x - y| : ℝ) : EReal) ≤ φ (w y) := by
    intro x hx hGx y hy
    refine le_trans ?_ (sub_globalSlope_mul_dist_le hnb (hgood x hGx) (w y))
    refine EReal.coe_le_coe_iff.2 ?_
    have hd : dist (w x) (w y) ≤ |x - y| := by
      simpa [Real.dist_eq] using hLip.dist_le_mul x hx y hy
    rw [← hgr_eq x]
    have := mul_le_mul_of_nonneg_left hd (hgr0 x)
    simp only [hf]
    linarith
  -- the Hajłasz condition on `S = {r ∈ (0, L) | l_φ(w r) < ∞}`
  set S : Set ℝ := {r | r ∈ Ioo 0 L ∧ G r < ⊤} with hS
  have hSsub : S ⊆ Ioo 0 L := fun r hr => hr.1
  have hSae : ∀ᵐ r ∂volume.restrict (Ioo 0 L), r ∈ S := by
    filter_upwards [hGfin, ae_restrict_mem measurableSet_Ioo] with r h1 h2 using ⟨h2, h1⟩
  have hdomS : ∀ r ∈ S, w r ∈ dom φ := fun r hr => mem_dom_of_globalSlope_lt_top (hgood r hr.2)
  have hpair : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ (gr x + gr y) * |x - y| := by
    intro x hx y hy
    have hxI : x ∈ Icc 0 L := Ioo_subset_Icc_self hx.1
    have hyI : y ∈ Icc 0 L := Ioo_subset_Icc_self hy.1
    have h1 := hone x hxI hx.2 y hyI
    have h2 := hone y hyI hy.2 x hxI
    rw [hφeq y (hdomS y hy), EReal.coe_le_coe_iff] at h1
    rw [hφeq x (hdomS x hx), EReal.coe_le_coe_iff] at h2
    rw [abs_sub_comm y x] at h2
    have := hgr0 x
    have := hgr0 y
    have : 0 ≤ |x - y| := abs_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  -- integrability of `f`
  have hmeas : volume (Ioo (0 : ℝ) L) ≠ 0 := by rw [Real.volume_Ioo]; simpa using hL
  have : (ae (volume.restrict (Ioo (0 : ℝ) L))).NeBot := ae_restrict_neBot.2 hmeas
  obtain ⟨r₀, hr₀⟩ := hSae.exists
  have hfi : IntegrableOn f (Ioo 0 L) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine Integrable.mono' ((integrable_const (|f r₀| + gr r₀ * L)).add (hgri.mul_const L))
      hfm.aestronglyMeasurable ?_
    filter_upwards [hSae] with x hx
    have h := hpair x hx r₀ hr₀
    have hxr : |x - r₀| ≤ L := by
      rw [abs_le]; constructor <;> linarith [hx.1.1, hx.1.2, hr₀.1.1, hr₀.1.2]
    have := hgr0 x
    have := hgr0 r₀
    have h3 : (gr x + gr r₀) * |x - r₀| ≤ (gr x + gr r₀) * L :=
      mul_le_mul_of_nonneg_left hxr (by linarith)
    rw [Real.norm_eq_abs]
    have := abs_sub_abs_le_abs_sub (f x) (f r₀)
    simp only [Pi.add_apply]
    nlinarith
  obtain ⟨u, hu_ae, -, hu_ac, -⟩ := exists_ac_rep_of_hajlasz isOpen_Ioo ordConnected_Ioo hfi hgri
    (Eventually.of_forall fun r => hgr0 r) hSsub hSae hpair
  -- `u` is continuous on `(0, L)`
  have hucont : ∀ r ∈ Ioo 0 L, ContinuousAt u r := by
    intro r hr
    have ha : r / 2 ∈ Ioo 0 L := ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩
    have hb : (r + L) / 2 ∈ Ioo 0 L := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hc := (hu_ac _ ha _ hb).continuousOn
    rw [uIcc_of_le (by linarith [hr.1, hr.2])] at hc
    exact hc.continuousAt (Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2]))
  -- a.e. good points: `l_φ(w x) < ∞` and `f x = u x`
  have hP : ∀ᵐ x, x ∈ Ioo 0 L → (G x < ⊤ ∧ f x = u x) := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hGfin, hu_ae] with x h1 h2 using ⟨h1, h2.symm⟩
  -- lower semicontinuity: `ϕ ≤ u` on `(0, L)`
  have hle1 : ∀ r ∈ Ioo 0 L, φ (w r) ≤ (u r : EReal) := by
    intro r hr
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hT : Tendsto u (𝓝[>] r) (𝓝 (u r)) := (hucont r hr).tendsto.mono_left nhdsWithin_le_nhds
    have hfreq : ∃ᶠ x in 𝓝[>] r, c ≤ (u x : EReal) := by
      refine ((frequently_nhdsGT_of_ae hP r).and_eventually ((nhdsWithin_le_nhds
        ((hϕlsc r c hc).and (isOpen_Ioo.mem_nhds hr))))).mono ?_
      rintro x ⟨hx, hcx, hxI⟩
      rw [← (hx hxI).2, ← hφeq x (hdomS x ⟨hxI, (hx hxI).1⟩)]
      exact hcx.le
    exact (isClosed_le continuous_const continuous_coe_real_ereal).mem_of_frequently_of_tendsto
      hfreq hT
  -- the one-sided bound: `u ≤ ϕ` on `(0, L)`
  have hle2 : ∀ r ∈ Ioo 0 L, ((u r : ℝ) : EReal) ≤ φ (w r) := by
    intro r hr
    have hε : ∀ ε > 0, ((u r - ε : ℝ) : EReal) ≤ φ (w r) := by
      intro ε hε
      have hT : Tendsto u (𝓝[>] r) (𝓝 (u r)) :=
        (hucont r hr).tendsto.mono_left nhdsWithin_le_nhds
      have hfreq : ∃ᶠ x in 𝓝[>] r, ((u x - ε : ℝ) : EReal) ≤ φ (w r) := by
        have hP' : ∀ᵐ x, x ∈ Ioo r L → (G x < ⊤ ∧ f x = u x) := by
          filter_upwards [hP] with x hx hxr using hx ⟨hr.1.trans hxr.1, hxr.2⟩
        refine (frequently_mul_sub_lt hr.2 (hgri.mono_set (Ioo_subset_Ioo_left hr.1.le)) hP' hε
          |>.and_eventually (Ioo_mem_nhdsGT hr.2)).mono ?_
        rintro x ⟨⟨⟨hGx, hfx⟩, hsmall⟩, hxI⟩
        have hxI' : x ∈ Icc 0 L := ⟨(hr.1.trans hxI.1).le, hxI.2.le⟩
        have h := hone x hxI' hGx r (Ioo_subset_Icc_self hr)
        rw [abs_of_pos (sub_pos.2 hxI.1), hfx] at h
        exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) h
      exact (isClosed_le (continuous_coe_real_ereal.comp (continuous_id.sub continuous_const))
        continuous_const).mem_of_frequently_of_tendsto hfreq hT
    rcases eq_or_ne (φ (w r)) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · have heq : φ (w r) = ((φ (w r)).toReal : EReal) := (EReal.coe_toReal htop (hnb _)).symm
      rw [heq, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε' => ?_
      have := hε ε hε'
      rw [heq, EReal.coe_le_coe_iff] at this
      linarith
  have hϕu : ∀ r ∈ Ioo 0 L, φ (w r) = (u r : EReal) := fun r hr =>
    le_antisymm (hle1 r hr) (hle2 r hr)
  -- `|w'| ≤ 1` a.e.
  have hwdist : ∀ ⦃x⦄, x ∈ Icc 0 L → ∀ ⦃y⦄, y ∈ Icc 0 L → x ≤ y →
      dist (w x) (w y) ≤ ∫ _ in x..y, (1 : ℝ) := by
    intro x hx y hy hxy
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hxy)] using hLip.dist_le_mul x hx y hy
  have hw1 := metricDeriv_le_of_dist_le_integral ordConnected_Icc (locallyIntegrable_const (1 : ℝ))
    hwdist
  -- the integrals of `g`
  have hGfinIoc : ∀ᵐ r ∂volume.restrict (Ioc 0 L), G r < ⊤ := ae_lt_top hGm hint.ne
  have hEr : ∫ r in (0 : ℝ)..L, gr r = (∫⁻ r in Ioc 0 L, G r).toReal := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact integral_toReal hGm.aemeasurable hGfinIoc
  have hgrL : IntervalIntegrable gr volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    exact integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hint.ne
  -- **the increments of `u`**: `u b - u a ≤ ∫_a^b g` (part 1 and `|∂φ| ≤ l_φ`)
  have hincr : ∀ a ∈ Ioo 0 L, ∀ b ∈ Ioo 0 L, a ≤ b →
      u b - u a ≤ (∫⁻ r in Ioc 0 L, G r).toReal := by
    intro a ha b hb hab
    have hsubab : Icc a b ⊆ Icc 0 L := Icc_subset_Icc ha.1.le hb.2.le
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hwAC : IsACp 1 w (Ioo a b) := ⟨fun _ => 1, memLp_const 1, fun x hx y hy hxy =>
      hwdist (hsubab (Ioo_subset_Icc_self hx)) (hsubab (Ioo_subset_Icc_self hy)) hxy⟩
    have hintJ : ∫⁻ r in Ioo a b, (metricSlope φ (w r)).toENNReal * metricDeriv w r < ⊤ := by
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (lintegral_mono_set
        (Ioo_subset_Ioo ha.1.le hb.2.le |>.trans Ioo_subset_Ioc_self)) hint)
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hw1] with r hr hrJ
      have h1 := hr (hsubab (Ioo_subset_Icc_self hrJ))
      rw [ENNReal.ofReal_one] at h1
      calc (metricSlope φ (w r)).toENNReal * metricDeriv w r ≤ G r * 1 :=
            mul_le_mul' (EReal.toENNReal_le_toENNReal (metricSlope_le_globalSlope φ (w r))) h1
        _ = G r := mul_one _
    have hBV : BoundedVariationOn u (Ioo a b) := by
      have := (hu_ac a ha b hb).boundedVariationOn
      rw [uIcc_of_le hab] at this
      exact this.mono Ioo_subset_Icc_self
    have hϕJ : ∀ᵐ t, t ∈ Ioo a b → φ (w t) = (u t : EReal) := Eventually.of_forall fun t ht =>
      hϕu t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have hpart1 := isWeakUpperGradient_metricSlope φ isOpen_Ioo ordConnected_Ioo hwAC hintJ hBV hϕJ
    have hderiv : ∀ᵐ t, t ∈ Icc a b → deriv u t ≤ gr t := by
      have ha' : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
      have hb' : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [hpart1, hP, hw1, ha', hb'] with t h1 h2 h3 hta htb ht
      have htJ : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
      have htI : t ∈ Ioo 0 L := ⟨ha.1.trans htJ.1, htJ.2.trans hb.2⟩
      have hGt := (h2 htI).1
      have hslope : (metricSlope φ (w t)).toENNReal < ⊤ :=
        lt_of_le_of_lt (EReal.toENNReal_le_toENNReal (metricSlope_le_globalSlope φ (w t))) hGt
      have h4 := h1 htJ hslope
      have h5 := h3 (Ioo_subset_Icc_self htI)
      rw [ENNReal.ofReal_one] at h5
      have h6 : ENNReal.ofReal |deriv u t| ≤ G t := h4.trans (by
        calc (metricSlope φ (w t)).toENNReal * metricDeriv w t ≤ G t * 1 :=
              mul_le_mul' (EReal.toENNReal_le_toENNReal (metricSlope_le_globalSlope φ (w t))) h5
          _ = G t := mul_one _)
      exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hGt.ne).1 h6)
    have hgrab : IntervalIntegrable gr volume a b :=
      hgrL.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hL.le]; exact hsubab)
    calc u b - u a = ∫ t in a..b, deriv u t := ((hu_ac a ha b hb).integral_deriv_eq_sub).symm
      _ ≤ ∫ t in a..b, gr t := intervalIntegral.integral_mono_ae_restrict hab
          (hu_ac a ha b hb).intervalIntegrable_deriv hgrab
          (by rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]; exact hderiv)
      _ ≤ ∫ t in (0 : ℝ)..L, gr t := intervalIntegral.integral_mono_interval ha.1.le hab hb.2.le
          (Eventually.of_forall fun r => hgr0 r) hgrL
      _ = _ := hEr
  set Er := (∫⁻ r in Ioc 0 L, G r).toReal with hErdef
  -- at `0`: points `a` near `0` with `u a - ε ≤ ϕ(0)`
  have hat0 : ∀ ε > 0, ∃ a ∈ Ioo 0 L, ((u a - ε : ℝ) : EReal) ≤ φ (w 0) := by
    intro ε hε
    obtain ⟨x, ⟨⟨hx, hsmall⟩, hxI⟩⟩ := ((frequently_mul_sub_lt hL hgri hP hε).and_eventually
      (Ioo_mem_nhdsGT hL)).exists
    obtain ⟨hGx, hfx⟩ := hx
    refine ⟨x, hxI, le_trans ?_ (hone x (Ioo_subset_Icc_self hxI) hGx 0 (left_mem_Icc.2 hL.le))⟩
    rw [sub_zero, abs_of_pos hxI.1, hfx]
    rw [sub_zero] at hsmall
    exact EReal.coe_le_coe_iff.2 (by linarith)
  -- at `L`: lower semicontinuity
  have hatL : ∀ c < φ (w L), ∀ a ∈ Ioo 0 L, ∃ b ∈ Ioo 0 L, a ≤ b ∧ c < (u b : EReal) := by
    intro c hc a ha
    obtain ⟨b, hb1, hb2⟩ := (((hϕlsc L c hc).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT ha.2)).exists
    have hbI : b ∈ Ioo 0 L := ⟨ha.1.trans hb2.1, hb2.2⟩
    exact ⟨b, hbI, hb2.1.le, by rw [← hϕu b hbI]; exact hb1⟩
  -- assembly
  rcases eq_or_ne (φ (w 0)) ⊤ with h0 | h0
  · rw [h0, EReal.sub_top]; exact bot_le
  set c0 := (φ (w 0)).toReal with hc0
  have h0eq : φ (w 0) = (c0 : EReal) := (EReal.coe_toReal h0 (hnb _)).symm
  have hLle : φ (w L) ≤ ((c0 + Er : ℝ) : EReal) := by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hcε : ∀ ε > 0, c ≤ ((c0 + Er + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨a, ha, hua⟩ := hat0 ε hε
      obtain ⟨b, hb, hab, hcb⟩ := hatL c hc a ha
      rw [h0eq, EReal.coe_le_coe_iff] at hua
      have := hincr a ha b hb hab
      exact hcb.le.trans (EReal.coe_le_coe_iff.2 (by linarith))
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc (not_lt.2 le_top)
    | coe c =>
      refine EReal.coe_le_coe_iff.2 (le_of_forall_pos_le_add fun ε hε => ?_)
      have := hcε ε hε
      rw [EReal.coe_le_coe_iff] at this
      linarith
  have hLtop : φ (w L) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hLle
  have hLeq : φ (w L) = ((φ (w L)).toReal : EReal) := (EReal.coe_toReal hLtop (hnb _)).symm
  rw [hLeq, h0eq, ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hint.ne, ← hErdef,
    EReal.coe_le_coe_iff]
  rw [hLeq, EReal.coe_le_coe_iff] at hLle
  linarith

/-- **AGS Theorem 1.2.5, second part.** On a metric space, if `φ : X → (-∞, +∞]` is lower
semicontinuous, its global slope `l_φ` is a strong upper gradient of `φ`. -/
theorem isStrongUpperGradient_globalSlope {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) : IsStrongUpperGradient φ (fun x => (globalSlope φ x).toENNReal) := by
  set G : X → ℝ≥0∞ := fun x => (globalSlope φ x).toENNReal with hG
  have hGlsc : LowerSemicontinuous G :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous (lowerSemicontinuous_globalSlope hlsc hnb)
      fun _ _ h => EReal.toENNReal_le_toENNReal h
  intro I hIo hI v hv
  have hvc : ContinuousOn v I := hv.continuousOn hI le_rfl
  refine ⟨?_, ?_⟩
  · -- `l_φ ∘ v` is Borel on `I`
    exact (hGlsc.comp (continuousOn_iff_continuous_domRestrict.1 hvc)).measurable
  intro s hs t ht hst
  set E := ∫⁻ r in Ioc s t, G (v r) * metricDeriv v r with hE
  rcases eq_or_ne E ⊤ with hEtop | hEtop
  · rw [hEtop]; exact le_top
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact EReal.sub_self_le_zero.trans (EReal.coe_ennreal_nonneg _)
  -- arc-length reparametrisation on `[s, t]`
  obtain ⟨ŵ, hLip, hvŵ, -⟩ := hv.exists_arcLength_reparam hI le_rfl hs ht hst
  set m : ℝ → ℝ := fun r => (metricDeriv v r).toReal with hm
  set σ : ℝ → ℝ := fun τ => ∫ r in s..τ, m r with hσ
  set L := σ t with hL
  have hσs : σ s = 0 := by simp [hσ]
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have hmi : IntervalIntegrable m volume s t := hv.intervalIntegrable_metricDeriv hI le_rfl hs ht
  have hσmono : MonotoneOn σ (Icc s t) := fun x hx y hy hxy => by
    have := intervalIntegral.integral_interval_sub_left
      (hv.intervalIntegrable_metricDeriv hI le_rfl hs (hsub hy))
      (hv.intervalIntegrable_metricDeriv hI le_rfl hs (hsub hx))
    have : 0 ≤ ∫ r in x..y, m r :=
      intervalIntegral.integral_nonneg hxy fun _ _ => ENNReal.toReal_nonneg
    simp only [hσ]; linarith
  have hσac : AbsolutelyContinuousOnInterval σ s t :=
    hmi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hL0 : 0 ≤ L := hσs ▸ hσmono (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  have hvs : v s = ŵ 0 := by rw [hvŵ s (left_mem_Icc.2 hst)]; simp
  have hvt : v t = ŵ L := hvŵ t (right_mem_Icc.2 hst)
  rcases eq_or_lt_of_le hL0 with hLz | hLpos
  · -- zero length: `v s = v t`
    rw [hvs, hvt, ← hLz]
    exact EReal.sub_self_le_zero.trans (EReal.coe_ennreal_nonneg _)
  -- clamp `ŵ` to a continuous curve on `ℝ`
  set w : ℝ → X := fun r => ŵ (max 0 (min L r)) with hw
  have hclamp : ∀ r, max 0 (min L r) ∈ Icc 0 L := fun r =>
    ⟨le_max_left _ _, max_le hL0 (min_le_left _ _)⟩
  have hwcont : Continuous w :=
    hLip.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      hclamp
  have hclampid : ∀ r ∈ Icc 0 L, max 0 (min L r) = r := fun r hr => by
    rw [min_eq_right hr.2, max_eq_right hr.1]
  have hwLip : LipschitzOnWith 1 w (Icc 0 L) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [hw, hclampid x hx, hclampid y hy]
    exact hLip.dist_le_mul x hx y hy
  have hw0 : w 0 = ŵ 0 := by
    show ŵ (max 0 (min L 0)) = ŵ 0; rw [hclampid 0 (left_mem_Icc.2 hL0)]
  have hwL : w L = ŵ L := by
    show ŵ (max 0 (min L L)) = ŵ L; rw [hclampid L (right_mem_Icc.2 hL0)]
  -- change of variables (1.2.8)
  have hcov := lintegral_comp_monotone_ac hst hσmono hσac
    (hGlsc.comp hwcont).measurable
  rw [hσs] at hcov
  change ∫⁻ r in Ioc 0 L, G (w r) =
    ∫⁻ τ in Ioc s t, G (w (σ τ)) * ENNReal.ofReal (deriv σ τ) at hcov
  have hint_eq : ∫⁻ r in Ioc 0 L, G (w r) = E := by
    rw [hcov, hE]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    have hD := hmi.ae_hasDerivAt_integral
    filter_upwards [hD, hv.ae_tendsto_metricDeriv hI le_rfl] with τ hτD hτfin hτ
    have hτI : τ ∈ Icc s t := Ioc_subset_Icc_self hτ
    have hderiv : deriv σ τ = m τ :=
      (hτD (by rwa [uIcc_of_le hst]) s left_mem_uIcc).deriv
    have hστ : σ τ ∈ Icc 0 L := ⟨hσs ▸ hσmono (left_mem_Icc.2 hst) hτI hτI.1,
      hσmono hτI (right_mem_Icc.2 hst) hτI.2⟩
    simp only [hw, hclampid _ hστ, hderiv, hm,
      ENNReal.ofReal_toReal (hτfin (hsub hτI)).1.ne]
    rw [← hvŵ τ hτI]
  have hcore := sub_le_lintegral_globalSlope_of_lipschitz hlsc hnb hwcont hLpos hwLip
    (by rw [hint_eq]; exact lt_top_iff_ne_top.2 hEtop)
  rw [hint_eq, hwL, hw0] at hcore
  rw [hvt, hvs]
  exact hcore

end GradientFlows
