module

public import CurvatureSign.Metric.RelaxedGrid
public import EVIPaper.Sec2.MS.FiniteEnergyConstant
public import EVIPaper.Sec5.Compact

/-!
# Comparison of bounded-relaxation grids with an EVI flow

The effective step `τ / (1 + ρ τ / 2)` absorbs the relaxed slope error. At modulus
`-(ℓ + 2ρ)`, the slope, energy and successive-length estimates are precisely the inputs to
Muratori and Savaré, Theorems 5.5 and 5.9. Rescaling the observation time by the same
factor keeps the index of the piecewise-constant interpolation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ ρ ℓ : ℝ} {U : ℕ → X}

/-- The smaller step for which the new slope is bounded by the discrete speed. -/
noncomputable def relaxedComparisonStep (ρ τ : ℝ) : ℝ := τ / (1 + ρ * τ / 2)

private theorem compare_scale {t : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) :
    0 < relaxedComparisonStep ρ τ ∧ relaxedComparisonStep ρ τ ≤ τ ∧
      0 ≤ t / (1 + ρ * τ / 2) ∧ t / (1 + ρ * τ / 2) ≤ t ∧
      t - t / (1 + ρ * τ / 2) ≤ (t * ρ / 2) * τ ∧
      (t / (1 + ρ * τ / 2)) / relaxedComparisonStep ρ τ = t / τ := by
  have hq : 1 ≤ 1 + ρ * τ / 2 := by linarith [mul_nonneg hρ hτ.le]
  have hq' := zero_lt_one.trans_le hq
  let s := t / (1 + ρ * τ / 2)
  have hst : s ≤ t := div_le_self ht hq
  have he : s * (1 + ρ * τ / 2) = t := div_mul_cancel₀ _ hq'.ne'
  refine ⟨div_pos hτ hq', div_le_self hτ.le hq, div_nonneg ht hq'.le, hst, ?_, ?_⟩
  · change t - s ≤ _
    nlinarith only [he, mul_le_mul_of_nonneg_right hst (mul_nonneg hρ hτ.le)]
  · unfold relaxedComparisonStep
    field_simp

/-- The three estimates used in the comparison with the EVI flow at the effective step. -/
theorem IsRelaxedMMScheme.comparison_estimates (h : IsRelaxedMMScheme φ τ ρ U)
    (hbot : NeverBot φ) (hw : MSConvex φ (-ℓ)) (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (hsmall : (ℓ + ρ) * τ ≤ 1) :
    let σ := relaxedComparisonStep ρ τ
    let l := -(ℓ + 2 * ρ)
    (∀ n, metricSlope φ (U (n + 1)) ≤ ((dist (U n) (U (n + 1)) / σ : ℝ) : EReal)) ∧
    (∀ n, (1 + l * σ / 2) * (dist (U n) (U (n + 1)) ^ 2 / σ) ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal) ∧
    ∀ n, (1 + l * σ) * dist (U (n + 1)) (U (n + 2)) ≤ dist (U n) (U (n + 1)) := by
  let q := 1 + ρ * τ / 2
  have hq : 0 < q := by dsimp [q]; positivity
  let d := fun n ↦ dist (U n) (U (n + 1))
  have hsl (n : ℕ) := (h.step n).slope_le hbot hτ hρ (h.mem_dom hτ n)
  refine ⟨fun n ↦ (hsl n).trans_eq ?_, ?_, ?_⟩
  · congr 1
    change d n / τ + ρ / 2 * d n = d n / (τ / q)
    dsimp [q]
    field_simp
  · intro n
    obtain ⟨γ, hg, hc⟩ := hw _ (h.mem_dom hτ (n + 1)) _ (h.mem_dom hτ n)
    apply le_trans _ ((h.step n).strong_descent hbot hτ (h.mem_dom hτ n) hg hc)
    apply le_of_eq
    change (1 + -(ℓ + 2 * ρ) * (τ / q) / 2) * (d n ^ 2 / (τ / q)) =
      (1 / τ - (ℓ + ρ) / 2) * d n ^ 2
    field_simp [hτ.ne', hq.ne']
    dsimp [q]
    ring
  · intro n
    obtain ⟨γ, hg, hc⟩ := hw _ (h.mem_dom hτ (n + 1)) _ (h.mem_dom hτ (n + 2))
    have hs := (h.step (n + 1)).speed_slope hbot hτ hℓ hρ hsmall (h.mem_dom hτ (n + 1))
      ((hsl n).trans_lt (EReal.coe_lt_top _)) hg hc
    have h₁ := ((mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hsmall)).trans
      hs).trans (metricSlope_toReal_le (hsl n))
    change (1 - (ℓ + ρ) * τ) * (d (n + 1) / τ) ≤ d n / τ + ρ / 2 * d n at h₁
    change (1 + -(ℓ + 2 * ρ) * (τ / q)) * d (n + 1) ≤ d n
    field_simp [hτ.ne'] at h₁
    field_simp [hq.ne']
    dsimp [q]
    nlinarith only [h₁, mul_nonneg (mul_nonneg hρ hτ.le) (show 0 ≤ d (n + 1) from dist_nonneg)]

private theorem compare_mesh_small (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ) (hτ : 0 < τ)
    (hsmall : 12 * (ℓ + 2 * ρ) * τ ≤ 1) :
    (ℓ + ρ) * τ ≤ 1 ∧ -12 * -(ℓ + 2 * ρ) * relaxedComparisonStep ρ τ ≤ 1 := by
  have hσ := (compare_scale hτ hρ (le_rfl : (0 : ℝ) ≤ 0)).2.1
  constructor
  · nlinarith only [hsmall, mul_nonneg hℓ hτ.le, mul_nonneg hρ hτ.le]
  · linarith only [mul_le_mul_of_nonneg_left hσ (show 0 ≤ 12 * (ℓ + 2 * ρ) by positivity), hsmall]

/-- Every relaxed selection from the same finite-energy datum converges uniformly on the
closed horizon. The mesh threshold is common to all selections with the given bound. -/
theorem relaxedSchemes_uniform (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S)
    {x : X} (hx : x ∈ dom φ) (hρ : 0 ≤ ρ) {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ U : ℕ → X, U 0 = x → IsRelaxedMMScheme φ τ ρ U →
      ∀ t ∈ Icc 0 T, dist (pcInterp τ U t) (S t x) < ε := by
  let ℓ := ell lam
  let b := ℓ + 2 * ρ
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hflow := isEVIFlow_mono_lam hS (show -b ≤ lam by
    dsimp [b]; linarith only [neg_ell_le lam, hρ])
  have hxD := subset_closure hx
  have hstart : StartsAt (fun t ↦ S t x) (S 0 x) := by
    simpa only [hS.map_zero x hxD] using hS.startsAt x hxD
  have hc : ContinuousOn (fun t ↦ S t x) (Icc 0 T) :=
    ((hS.solution x hxD).continuousOn_Ici hstart).mono Icc_subset_Ici_self
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  have henv := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_mmGridError hbot hlsc (neg_nonpos.2 hb) hflow subset_closure hx hT)
    (ε / 2) (half_pos hε)
  have hτ0 : Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hσ0 : Tendsto (relaxedComparisonStep ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨squeeze_zero' ?_ ?_ hτ0, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using (compare_scale hτ hρ hT).1.le
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using (compare_scale hτ hρ hT).2.1
    · filter_upwards [self_mem_nhdsWithin] with τ hτ using (compare_scale hτ hρ hT).1
  have small : Tendsto (fun τ : ℝ ↦ 12 * b * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hτ0.const_mul (12 * b)
  have gap : Tendsto (fun τ : ℝ ↦ (T * ρ / 2) * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using hτ0.const_mul (T * ρ / 2)
  filter_upwards [self_mem_nhdsWithin, hσ0.eventually henv,
    small.eventually (Iio_mem_nhds zero_lt_one), gap.eventually (Iio_mem_nhds hδ)]
    with τ hτ he hs hg U hU0 hU t ht
  have ⟨hσ, _, hs0, hst, hdiff, hindex⟩ := compare_scale hτ hρ ht.1
  let s := t / (1 + ρ * τ / 2)
  have hsT : s ∈ Icc 0 T := ⟨hs0, hst.trans ht.2⟩
  have ⟨hstep, hσsmall⟩ := compare_mesh_small hℓ hρ hτ (le_of_lt hs)
  obtain ⟨hsl, hdrop, hnext⟩ := hU.comparison_estimates hbot
    (msConvex_mono hw (neg_ell_le lam)) hℓ hρ hτ hstep
  have hcmp := ms_error_estimate hbot hlsc (neg_nonpos.2 hb) hflow hσ hσsmall
    (fun n ↦ subset_closure (hU.mem_dom hτ n)) (hU.mem_dom hτ) hsl hdrop hnext hxD hs0
  have hnode : piecewiseConstant (relaxedComparisonStep ρ τ) U s = pcInterp τ U t :=
    congrArg (fun z : ℝ ↦ U ⌈z⌉₊) hindex
  change dist (S s x) (piecewiseConstant _ U s) ≤ _ + mmGridError φ (U 0) (-b) _ s at hcmp
  rw [hU0, dist_self, mul_zero, zero_add, hnode] at hcmp
  have henv' := he s hsT
  rw [Real.dist_eq, zero_sub, abs_neg] at henv'
  have htime : dist t s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst)]
    have hbound := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hρ) (by norm_num : (0 : ℝ) ≤ 2))
      (le_of_lt (show 0 < τ from hτ))
    exact (hdiff.trans hbound).trans_lt hg
  rw [dist_comm]
  calc
    _ ≤ _ := dist_triangle (S t x) (S s x) (pcInterp τ U t)
    _ < ε / 2 + ε / 2 := add_lt_add (hcont t ht s hsT htime)
      ((hcmp.trans (le_abs_self _)).trans_lt henv')
    _ = ε := by ring

/-- Finite initial slope gives a square-root distance bound, uniform over every selection of
relaxed steps and all observation times in the closed interval. -/
theorem relaxedSchemes_rate (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S)
    {x : X} (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤) (hρ : 0 ≤ ρ)
    {T t : ℝ} (ht : t ∈ Icc 0 T) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * (ell lam + 2 * ρ) * τ ≤ 1) (hU : IsRelaxedMMScheme φ τ ρ U) (hu0 : U 0 = x) :
    dist (pcInterp τ U t) (S t x) ≤ ((Real.sqrt (T + 1) + 1 + T * ρ / 2) *
      Real.exp (3 * (ell lam + 2 * ρ) * (T + 1)) * slopeR φ x) * Real.sqrt τ := by
  let ℓ := ell lam
  let b := ℓ + 2 * ρ
  let σ := relaxedComparisonStep ρ τ
  let s := t / (1 + ρ * τ / 2)
  let k := (⌈s / σ⌉₊ : ℝ) * σ
  let E := Real.exp (3 * b * (T + 1))
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hT := ht.1.trans ht.2
  have hflow := isEVIFlow_mono_lam hS (show -b ≤ lam by
    dsimp [b, ℓ]; linarith only [neg_ell_le lam, hρ])
  have hxD := subset_closure hx
  have hslope := le_of_eq (coe_slopeR hfin).symm
  have ⟨hσ, hστ, hs0, hst, hdiff, hindex⟩ := compare_scale hτ hρ ht.1
  have ⟨hstep, hσsmall⟩ := compare_mesh_small hℓ hρ hτ hsmall
  obtain ⟨hsl, hdrop, _⟩ := hU.comparison_estimates hbot
    (msConvex_mono hw (neg_ell_le lam)) hℓ hρ hτ hstep
  have hcmp := prelim_MS_regular hbot hlsc (neg_nonpos.2 hb) hflow hσ hσsmall
    (fun n ↦ subset_closure (hU.mem_dom hτ n)) (hU.mem_dom hτ)
    (hU.slope_fin hbot hτ hρ (hu0 ▸ hfin)) (fun n ↦ tau_mul_metricSlope_sq_le hσ (hsl n))
    hdrop hxD hs0
  have hnode : piecewiseConstant σ U s = pcInterp τ U t :=
    congrArg (fun z : ℝ ↦ U ⌈z⌉₊) hindex
  change dist (S s x) (piecewiseConstant σ U s) ≤ _ + (Real.sqrt (σ * k) + (k - s)) *
    Real.exp (-3 * -b * k) * slopeR φ (U 0) at hcmp
  rw [hnode, hu0, dist_self, mul_zero, zero_add, show -3 * -b = 3 * b by ring] at hcmp
  have hstart : StartsAt (fun t ↦ S t x) (S 0 x) := by
    simpa only [hS.map_zero x hxD] using hS.startsAt x hxD
  have hx0 : S 0 x ∈ dom φ := by rwa [hS.map_zero x hxD]
  have hs0x : metricSlope φ (S 0 x) ≤ (slopeR φ x : EReal) := by
    rwa [hS.map_zero x hxD]
  have htime := IsEVISolutionOn.dist_le_of_slope hbot (neg_nonpos.2 hb) (hflow.solution x hxD)
    hstart hx0 hs0x hs0 hst
  change dist (S t x) (S s x) ≤ (t - s) * Real.exp (- -b * t) * slopeR φ x at htime
  rw [neg_neg] at htime
  have hk : k ≤ s + σ := mm_grid_time_le hσ hs0
  have hkT : k ≤ T + 1 := hk.trans (add_le_add (hst.trans ht.2) (hστ.trans hτ1))
  have hk₀ : 0 ≤ k := by dsimp [k]; exact mul_nonneg (Nat.cast_nonneg _) hσ.le
  have hτsqrt : τ ≤ Real.sqrt τ := by
    calc
      τ = Real.sqrt (τ * τ) := (Real.sqrt_mul_self hτ.le).symm
      _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt (mul_le_of_le_one_right hτ.le hτ1)
  have hfac : Real.sqrt (σ * k) + (k - s) ≤
      Real.sqrt τ * (Real.sqrt (T + 1) + 1) := by
    rw [mul_add, mul_one, Real.sqrt_mul hσ.le]
    have h := mul_le_mul (Real.sqrt_le_sqrt hστ) (Real.sqrt_le_sqrt hkT)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith only [h, hk, hστ, hτsqrt]
  have hE : Real.exp (3 * b * k) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT (by positivity))
  have hEt : Real.exp (b * t) ≤ E := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ht.2 hb, mul_nonneg hb hT, hb]
  have hgap : t - s ≤ T * ρ / 2 * Real.sqrt τ := by
    apply hdiff.trans
    exact mul_le_mul (by gcongr; exact ht.2) hτsqrt hτ.le (by positivity)
  have h₁ := hcmp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hfac hE (Real.exp_pos _).le (by positivity)) (slopeR_nonneg _ _))
  have h₂ := htime.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hgap hEt (Real.exp_pos _).le (by positivity)) (slopeR_nonneg _ _))
  rw [dist_comm]
  calc
    _ ≤ _ := dist_triangle (S t x) (S s x) (pcInterp τ U t)
    _ ≤ _ := add_le_add h₂ h₁
    _ = _ := by dsimp only [E, b, ℓ]; ring

end CurvatureSign
