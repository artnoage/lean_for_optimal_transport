module

public import MetricFlows.LocalUpToGlobal
public import EVIPaper.Sec2.MS.RealTools

/-!
# Passing a local EVI to a limit of initial points

The contraction and Fatou argument from the local-to-global construction applies to any
sequence of solutions on a common time interval with initial energy below that of the limit.
The proof is due to antigravity. Extracted in this form by codex.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology MeasureTheory EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped Interval

/-- Extend local existence from approximating initial points to their limit at finite energy.
The same time horizon is preserved. -/
theorem solutionUpTo_of_initial_approximation {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → EReal} {lam TStar : ℝ} {xStar : X} {ys : ℕ → X} {us : ℕ → ℝ → X}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hxStar : xStar ∈ dom φ) (hT0 : 0 < TStar) (hys_tend : Tendsto ys atTop (𝓝 xStar))
    (hysE : ∀ i, φ (ys i) ≤ φ xStar) (hus0 : ∀ i, us i 0 = ys i)
    (hus : ∀ i, IsEVISolutionUpTo φ lam TStar (us i)) :
    ∃ u, u 0 = xStar ∧ IsEVISolutionUpTo φ lam TStar u := by
  have : Nonempty X := ⟨xStar⟩
  let E₀ := (φ xStar).toReal
  obtain ⟨A, B, _, hB, _, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hxStar
  set Cexp : ℝ := Real.exp (|lam| * TStar)
  have hCexp : 0 < Cexp := Real.exp_pos _
  have hcontr : ∀ i j : ℕ, ∀ t ∈ Icc 0 TStar,
      dist (us i t) (us j t) ≤ Cexp * dist (ys i) (ys j) := by
    intro i j t ht
    have h1 := isEVISolutionUpTo_contraction hbot (hus i) (hus j) le_rfl ht.1 ht.2
    rw [sub_zero, hus0 i, hus0 j] at h1
    have h2 : Real.exp (-lam * t) ≤ Cexp := Real.exp_le_exp.2 (by
      have a1 := mul_le_mul_of_nonneg_right (neg_le_abs lam) ht.1
      have a2 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg lam)
      linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
  have hUC : UniformCauchySeqOn us atTop (Icc 0 TStar) := by
    intro V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hys_tend.cauchySeq (ε / Cexp) (div_pos hε hCexp)
    rw [Filter.eventually_prod_iff]
    refine ⟨fun i => N ≤ i, eventually_ge_atTop N, fun j => N ≤ j, eventually_ge_atTop N,
      fun {i} hi {j} hj t ht => hεV ?_⟩
    have h1 := hcontr i j t ht
    have h2 := hN i hi j hj
    rw [lt_div_iff₀ hCexp] at h2
    linarith
  have hex : ∀ t ∈ Icc 0 TStar, ∃ y, Tendsto (fun i => us i t) atTop (𝓝 y) :=
    fun t ht => cauchySeq_tendsto_of_complete (hUC.cauchySeq ht)
  set u : ℝ → X := fun t => limUnder atTop (fun i => us i t)
  have hlim : ∀ t ∈ Icc 0 TStar, Tendsto (fun i => us i t) atTop (𝓝 (u t)) :=
    fun t ht => tendsto_nhds_limUnder (hex t ht)
  have hu0 : u 0 = xStar := by
    refine tendsto_nhds_unique (hlim 0 ⟨le_rfl, hT0.le⟩) ?_
    simpa only [hus0] using hys_tend
  have hconv_u : TendstoUniformlyOn us u atTop (Icc 0 TStar) :=
    hUC.tendstoUniformlyOn_of_tendsto hlim
  have hcont : ContinuousOn u (Icc 0 TStar) :=
    hconv_u.continuousOn (Eventually.of_forall fun i => (hus i).continuousOn).frequently
  -- Uniform distance bound on `us i` and `u` for dominated convergence and Fatou.
  have henergy : ∀ t ∈ Icc 0 TStar, φ (u t) ≤ φ xStar := by
    intro t ht
    by_contra hcon
    have hlt : φ xStar < φ (u t) := not_le.1 hcon
    obtain ⟨i, hi⟩ := ((hlim t ht).eventually (hlsc (u t) _ hlt)).exists
    have hle : φ (us i t) ≤ φ xStar :=
      ((hus i).energy_anti 0 t le_rfl ht.1 ht.2).trans (hus0 i ▸ hysE i)
    exact (not_lt.2 hle) hi
  have hdom : ∀ t ∈ Icc 0 TStar, u t ∈ dom φ := fun t ht => lt_of_le_of_lt (henergy t ht) hxStar
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_dist hcont (continuousOn_const : ContinuousOn (fun _ : ℝ => xStar) (Icc 0 TStar)))
  have hclose : ∀ᶠ i in atTop, ∀ t ∈ Icc 0 TStar, dist (u t) (us i t) < 1 :=
    Metric.tendstoUniformlyOn_iff.1 hconv_u 1 one_pos
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hclose
  have hR0 : 0 ≤ R := by
    have := hR 0 ⟨le_rfl, hT0.le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at this
    exact dist_nonneg.trans this
  set M_low : ℝ := -A - B * (R + 1) ^ 2
  have hlow_u : ∀ t ∈ Icc 0 TStar, M_low ≤ (φ (u t)).toReal := by
    intro t ht
    have h1 := hq (u t)
    rw [← coe_toReal_of_mem_dom hbot (hdom t ht)] at h1
    have h2 := EReal.coe_le_coe_iff.1 h1
    have h3 := hR t ht
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h3
    have h4 : B * dist (u t) xStar ^ 2 ≤ B * (R + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (by linarith) 2) hB
    linarith
  have hlow_us : ∀ i ≥ i₀, ∀ t ∈ Icc 0 TStar, M_low ≤ (φ (us i t)).toReal := by
    intro i hi t ht
    have h1 := hq (us i t)
    rw [← coe_toReal_of_mem_dom hbot ((hus i).mem_dom t ht)] at h1
    have h2 := EReal.coe_le_coe_iff.1 h1
    have h3 := hR t ht
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h3
    have h4 := hi₀ i hi t ht
    have h5 : dist (us i t) xStar ≤ R + 1 := by
      have := dist_triangle (us i t) (u t) xStar; rw [dist_comm (us i t) (u t)] at this; linarith
    have h6 : B * dist (us i t) xStar ^ 2 ≤ B * (R + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h5 2) hB
    linarith
  have hint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ TStar →
      IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t := by
    intro s t hs hst htT
    have hvc : Continuous (fun r => u (max 0 (min TStar r))) :=
      hcont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        fun r => ⟨le_max_left _ _, max_le hT0.le (min_le_left _ _)⟩
    have hmeas : Measurable (fun r => (φ (u (max 0 (min TStar r)))).toReal) :=
      (hlsc.comp hvc).measurable.ereal_toReal
    have hsub : ∀ r ∈ Ι s t, r ∈ Icc 0 TStar := fun r hr => by
      rw [Set.uIoc_of_le hst] at hr; exact ⟨by linarith [hr.1], hr.2.trans htT⟩
    refine IntervalIntegrable.mono_fun' (g := fun _ => |M_low| + |E₀|)
      intervalIntegrable_const (hmeas.aestronglyMeasurable.congr ?_) ?_
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      have h := hsub r hr; simp only [min_eq_right h.2, max_eq_right h.1]
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun r hr => ?_
      have h := hsub r hr
      have hlo := hlow_u r h
      have hhi : (φ (u r)).toReal ≤ E₀ :=
        EReal.toReal_le_toReal (henergy r h) (hbot _) (mem_dom.1 hxStar).ne
      dsimp only
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le M_low, abs_nonneg E₀],
        by linarith [le_abs_self E₀, abs_nonneg M_low]⟩
  -- Pass to the limit in `EVIInequality φ lam` via Fatou and dominated convergence.
  have hevi : ∀ w ∈ dom φ, ∀ s t : ℝ, 0 < s → s < t → t ≤ TStar → EVIInequality φ lam u w s t := by
    intro w hw' s t hs hst htT
    have hsub : uIcc s t ⊆ Icc 0 TStar := by rw [uIcc_of_le hst.le]; exact Icc_subset_Icc hs.le htT
    have hIoc : ∀ r ∈ Ι s t, r ∈ Icc 0 TStar := fun r hr => hsub (Set.uIoc_subset_uIcc hr)
    have hdc : ContinuousOn (fun r => dist (u r) w) (Icc 0 TStar) :=
      continuous_dist.comp_continuousOn (hcont.prodMk continuousOn_const)
    have hdu : IntervalIntegrable (fun r => dist (u r) w ^ 2) volume s t :=
      ((hdc.pow 2).mono hsub).intervalIntegrable
    obtain ⟨Dw, hDw⟩ := isCompact_Icc.exists_bound_of_continuousOn hdc
    have hT1_dist : Tendsto (fun i => ∫ r in s..t, dist (us (i + i₀) r) w ^ 2) atTop
        (𝓝 (∫ r in s..t, dist (u r) w ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (Dw + 1) ^ 2)
        (Eventually.of_forall fun i =>
          (((continuousOn_dist ((hus (i + i₀)).continuousOn.mono hsub)
            continuousOn_const).pow 2).aestronglyMeasurable measurableSet_uIcc).mono_set
            Set.uIoc_subset_uIcc)
        ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun i => Eventually.of_forall fun r hr => ?_
        have h1 := hi₀ (i + i₀) (by omega) r (hIoc r hr)
        have h2 := hDw r (hIoc r hr)
        rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] at h2
        have h3 := dist_triangle (us (i + i₀) r) (u r) w
        rw [dist_comm] at h1
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
      · exact Eventually.of_forall fun r hr =>
          (((hlim r (hIoc r hr)).comp (tendsto_add_atTop_nat i₀)).dist tendsto_const_nhds).pow 2
    have hlim_sh : ∀ r ∈ Icc 0 TStar, Tendsto (fun i => us (i + i₀) r) atTop (𝓝 (u r)) :=
      fun r hr => (hlim r hr).comp (tendsto_add_atTop_nat i₀)
    have hR_lim : Tendsto (fun i => (t - s) * (φ w).toReal
        - lam / 2 * (∫ r in s..t, dist (us (i + i₀) r) w ^ 2)
        - 1 / 2 * dist (us (i + i₀) t) w ^ 2 + 1 / 2 * dist (us (i + i₀) s) w ^ 2) atTop
        (𝓝 ((t - s) * (φ w).toReal - lam / 2 * (∫ r in s..t, dist (u r) w ^ 2)
          - 1 / 2 * dist (u t) w ^ 2 + 1 / 2 * dist (u s) w ^ 2)) := by
      have ht' := ((hlim_sh t ⟨hs.le.trans hst.le, htT⟩).dist (tendsto_const_nhds (x := w))).pow 2
      have hs' := ((hlim_sh s ⟨hs.le, hst.le.trans htT⟩).dist (tendsto_const_nhds (x := w))).pow 2
      exact (((tendsto_const_nhds.sub (hT1_dist.const_mul (lam / 2))).sub
        (ht'.const_mul (1 / 2))).add (hs'.const_mul (1 / 2)))
    have hfatou := fatou_intervalIntegral (f := fun i r => (φ (us (i + i₀) r)).toReal)
      (g := fun r => (φ (u r)).toReal) (c₀ := -M_low) hst.le
      (fun i => (hus (i + i₀)).intervalIntegrable_energy hbot hs.le hst.le htT)
      (hint s t hs.le hst.le htT)
      (fun i r hr => by
        rw [neg_neg]
        exact hlow_us (i + i₀) (by omega) r ⟨by linarith [hr.1], hr.2.trans htT⟩)
      (fun r hr => by rw [neg_neg]; exact hlow_u r ⟨by linarith [hr.1], hr.2.trans htT⟩)
      (fun r hr y hy => by
        have hrI : r ∈ Icc 0 TStar := ⟨by linarith [hr.1], hr.2.trans htT⟩
        have hy' : (y : EReal) < φ (u r) := by
          rw [← coe_toReal_of_mem_dom hbot (hdom r hrI)]; exact EReal.coe_lt_coe_iff.2 hy
        filter_upwards [(hlim_sh r hrI).eventually (hlsc (u r) y hy')] with i hi
        rw [← coe_toReal_of_mem_dom hbot ((hus (i + i₀)).mem_dom r hrI)] at hi
        exact EReal.coe_lt_coe_iff.1 hi)
      hR_lim (Eventually.of_forall fun i => by
        have he1 := (hus (i + i₀)).evi w hw' s t hs.le hst htT
        unfold EVIInequality at he1
        have hi_d : IntervalIntegrable (fun r => dist (us (i + i₀) r) w ^ 2) volume s t :=
          ((continuousOn_dist ((hus (i + i₀)).continuousOn.mono hsub)
            continuousOn_const).pow 2).intervalIntegrable
        rw [intervalIntegral.integral_add
          ((hus (i + i₀)).intervalIntegrable_energy hbot hs.le hst.le htT)
          (hi_d.const_mul (lam / 2)), intervalIntegral.integral_const_mul] at he1
        linarith)
    unfold EVIInequality
    rw [intervalIntegral.integral_add (hint s t hs.le hst.le htT) (hdu.const_mul (lam / 2)),
      intervalIntegral.integral_const_mul]
    linarith
  have hweak : WeakEVISolUpTo φ lam TStar u := ⟨hdom, hcont, hint, hevi⟩
  exact ⟨u, hu0,
    hweak.toIsEVISolutionUpTo hbot hlsc hT0 (fun t ht => hu0 ▸ henergy t ht)⟩

end CurvatureSign
