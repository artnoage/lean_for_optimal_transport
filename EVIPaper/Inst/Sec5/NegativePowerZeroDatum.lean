module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.E.TransportGrowth
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.M.HKLebesgueParts
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The HK negative-power trajectory from the zero measure

For a finite reference and $0<q≤1/2$, the explicit radial solution satisfies the integral
EVI against every finite measure. Uniqueness identifies every EVI trajectory from zero.
The diagonal transport plan also bounds squared HK distance by squared Hellinger distance.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec4
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- Pointwise concavity inequality for `u ↦ u ^ (2 * q)` (`0 < q ≤ 1 / 2`):
for all `r > 0` and `a ≥ 0`,
`(2 * q - 1) * r ^ (2 * q) - 2 * q * r ^ (2 * q - 1) * a ≤ -(a ^ (2 * q))`. -/
private theorem rpow_two_mul_tangent_le {q r a : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2)
    (hr : 0 < r) (ha : 0 ≤ a) :
    (2 * q - 1) * r ^ (2 * q) - 2 * q * r ^ (2 * q - 1) * a ≤ -(a ^ (2 * q)) := by
  rcases hqhi.eq_or_lt with rfl | hqlt
  · norm_num
  · have hα : 0 ≤ 2 * q := by linarith
    have hβ : 0 ≤ 1 - 2 * q := by linarith
    have hgm := Real.geom_mean_le_arith_mean2_weighted hα hβ (div_nonneg ha hr.le) zero_le_one
      (by ring)
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow ha hr.le] at hgm
    have hrα : 0 < r ^ (2 * q) := Real.rpow_pos_of_pos hr (2 * q)
    have hmul := mul_le_mul_of_nonneg_right hgm hrα.le
    rw [div_mul_cancel₀ _ hrα.ne'] at hmul
    have hdiv : (a / r) * r ^ (2 * q) = r ^ (2 * q - 1) * a := by
      rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hr.ne', mul_comm]
    have hrhs : (2 * q * (a / r) + (1 - 2 * q)) * r ^ (2 * q) =
        2 * q * r ^ (2 * q - 1) * a + (1 - 2 * q) * r ^ (2 * q) := by
      rw [add_mul, mul_assoc, hdiv, ← mul_assoc]
    rw [hrhs] at hmul
    linarith

omit [CompleteSpace X] in
/-- Diagonal Hellinger upper bound on `hkDistance γ w ^ 2` for an arbitrary finite Borel reference
measure `γ` and arbitrary `w : HKMeasure X` (including singular `w`). -/
theorem hkDistance_sq_ref_le_hellinger (γ : Measure X) [IsFiniteMeasure γ]
    (w : HKMeasure X) :
    let γ_hk : HKMeasure X := ⟨⟨γ, inferInstance⟩⟩
    hkDistance γ_hk w ^ 2 ≤
      (γ univ).toReal + ((w.toFiniteMeasure : Measure X) univ).toReal -
        2 * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ := by
  intro γ_hk
  let γ_fin : FiniteMeasure X := ⟨γ, inferInstance⟩
  let q₀ : X → ℝ≥0 := fun _ ↦ 1
  let q₁ : X → ℝ≥0 := fun x ↦ ⟨Real.sqrt (measureDensity w γ x), Real.sqrt_nonneg _⟩
  have hq₀_meas : Measurable q₀ := measurable_const
  have hq₁_meas : Measurable q₁ := ((measureDensity_measurable w γ).sqrt).subtype_mk
  have hs₀ : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2) γ_fin.toMeasure := by
    change Integrable (fun _ : X ↦ (1 : ℝ) ^ 2) γ
    exact integrable_const _
  have hs₁ : Integrable (fun x : X ↦ (q₁ x : ℝ) ^ 2) γ_fin.toMeasure := by
    have heq : (fun x : X ↦ (q₁ x : ℝ) ^ 2) = measureDensity w γ := by
      ext x; exact Real.sq_sqrt (measureDensity_nonneg w γ x)
    rw [heq]
    exact Measure.integrable_toReal_rnDeriv
  have htg_ref : transportGrowth γ_fin id q₀ hs₀ = γ_fin := by
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure γ id q₀ = γ
    unfold transportGrowthMeasure
    rw [Measure.map_id]
    simp [q₀]
  have htg_ac : transportGrowth γ_fin id q₁ hs₁ = (w.acPart γ).toFiniteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure γ id q₁ = γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ)
    unfold transportGrowthMeasure
    rw [Measure.map_id]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top w.toFiniteMeasure.toMeasure γ] with x hlt
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    change ENNReal.ofReal (Real.sqrt (measureDensity w γ x) ^ 2) = _
    rw [Real.sq_sqrt (measureDensity_nonneg w γ x)]
    exact ENNReal.ofReal_toReal hlt.ne
  have htg_raw := hkDistance_sq_le_transportGrowth γ_fin measurable_id measurable_id
    hq₀_meas hq₁_meas hs₀ hs₁
  rw [htg_ref, htg_ac] at htg_raw
  have htg : hkDistance γ_hk (w.acPart γ) ^ 2 ≤
      ∫ y : X, ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) ∂γ :=
    htg_raw
  have hadd := hkDistance_sq_add_le γ_hk (w.acPart γ) ⟨0⟩ (w.singularPart γ)
  have hw_decomp : (⟨(w.acPart γ).toFiniteMeasure + (w.singularPart γ).toFiniteMeasure⟩ : HKMeasure X) = w := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ) +
      w.toFiniteMeasure.toMeasure.singularPart γ = _
    exact Measure.rnDeriv_add_singularPart _ γ
  have hγ_add : (⟨γ_fin + 0⟩ : HKMeasure X) = γ_hk := congrArg HKMeasure.mk (add_zero γ_fin)
  rw [hw_decomp, hγ_add, hkDistance_zero_left_sq] at hadd
  have hmass_split :
      ((w.acPart γ).toFiniteMeasure : Measure X).real univ +
      ((w.singularPart γ).toFiniteMeasure : Measure X).real univ =
        ((w.toFiniteMeasure : Measure X) univ).toReal := by
    have h1 := congrArg (fun z : HKMeasure X ↦ ((z.toFiniteMeasure : Measure X) univ).toReal) hw_decomp
    change (((w.acPart γ).toFiniteMeasure : Measure X) univ +
      ((w.singularPart γ).toFiniteMeasure : Measure X) univ).toReal = _ at h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1
    exact h1
  have hI_ref : ∫ x : X, (q₀ x : ℝ) ^ 2 ∂γ = (γ univ).toReal := by
    change ∫ _ : X, (1 : ℝ) ^ 2 ∂γ = (γ univ).toReal
    rw [integral_const, one_pow, smul_eq_mul, mul_one]; rfl
  have hI_ac : ∫ x : X, (q₁ x : ℝ) ^ 2 ∂γ =
      ((w.acPart γ).toFiniteMeasure : Measure X).real univ := by
    have heq : (fun x : X ↦ (q₁ x : ℝ) ^ 2) = measureDensity w γ := by
      ext x; exact Real.sq_sqrt (measureDensity_nonneg w γ x)
    rw [heq, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (measureDensity_nonneg w γ))
      (measureDensity_measurable w γ).aestronglyMeasurable]
    change (∫⁻ x, ENNReal.ofReal (measureDensity w γ x) ∂γ).toReal =
      ((γ.withDensity (w.toFiniteMeasure.toMeasure.rnDeriv γ)) univ).toReal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top w.toFiniteMeasure.toMeasure γ] with x hlt
    exact ENNReal.ofReal_toReal hlt.ne
  have hs₀' : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2) γ := hs₀
  have hs₁' : Integrable (fun x : X ↦ (q₁ x : ℝ) ^ 2) γ := hs₁
  have hs01 : Integrable (fun x : X ↦ (q₀ x : ℝ) ^ 2 + (q₁ x : ℝ) ^ 2) γ := hs₀'.add hs₁'
  have hI_cross : Integrable (fun x : X ↦ 2 * Real.sqrt (measureDensity w γ x)) γ := by
    refine hs01.mono'
      (((measureDensity_measurable w γ).sqrt).const_mul 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ 2 * Real.sqrt (measureDensity w γ x) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hq0 : (q₀ x : ℝ) = 1 := rfl
    have hq1 : (q₁ x : ℝ) = Real.sqrt (measureDensity w γ x) := rfl
    change 2 * (q₁ x : ℝ) ≤ (q₀ x : ℝ) ^ 2 + (q₁ x : ℝ) ^ 2
    rw [hq0]
    nlinarith [sq_nonneg ((1 : ℝ) - (q₁ x : ℝ))]
  have htg_eval : ∫ y : X, ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
      2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) ∂γ =
      (γ univ).toReal + ((w.acPart γ).toFiniteMeasure : Measure X).real univ -
        2 * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ := by
    have hcongr : (fun y : X ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (id y) (id y)) (Real.pi / 2))) =
        fun y : X ↦ ((q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2) -
          2 * Real.sqrt (measureDensity w γ y) := by
      ext y
      simp only [id_eq, dist_self, min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        Real.cos_zero, mul_one]
      change _ = _ - 2 * (q₁ y : ℝ)
      have hq0 : (q₀ y : ℝ) = 1 := rfl
      rw [hq0]; ring
    rw [hcongr, integral_sub hs01 hI_cross, integral_add hs₀' hs₁', hI_ref, hI_ac,
      integral_const_mul]
  rw [htg_eval] at htg
  simp only [Measure.real] at htg hmass_split
  linarith

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
/-- Energy of a nonnegative scalar multiple `r ^ 2 • γ` under `negPowerEnergy γ q`. -/
private theorem negPowerEnergy_scaleRadius_ref (γ : Measure X) [IsFiniteMeasure γ]
    {q : ℝ} (r : ℝ≥0) :
    let γ_hk : HKMeasure X := ⟨⟨γ, inferInstance⟩⟩
    negPowerEnergy γ q (γ_hk.scaleRadius r) = -((r : ℝ) ^ (2 * q) * (γ univ).toReal) := by
  intro γ_hk
  have hdens : ∀ᵐ x ∂γ, measureDensity (γ_hk.scaleRadius r) γ x = (r : ℝ) ^ 2 := by
    have hsmul := Measure.rnDeriv_smul_left γ γ (r ^ 2)
    have hself := Measure.rnDeriv_self (μ := γ)
    filter_upwards [hsmul, hself] with x hx h1
    change (((((r ^ 2 : ℝ≥0) • γ).rnDeriv γ) x).toReal) = (r : ℝ) ^ 2
    rw [hx, Pi.smul_apply, h1, ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_toReal,
      NNReal.coe_pow]
  have heq : (fun x : X ↦ measureDensity (γ_hk.scaleRadius r) γ x ^ q) =ᵐ[γ]
      fun _ : X ↦ (r : ℝ) ^ (2 * q) := by
    filter_upwards [hdens] with x hx
    rw [hx, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_mul r.coe_nonneg]
    norm_num
  unfold negPowerEnergy
  rw [integral_congr_ae heq, integral_const, smul_eq_mul, mul_comm]
  rfl

/-- `[on actual measures]` **Explicit zero-initial-data `EVI_0` solution for `negPowerEnergy γ q`:**
on any Polish space `X`, for any finite Borel reference `γ : Measure X` and any `q ∈ (0, 1/2]`,
the radial curve `u(t) = (4 * q * (1 - q) * max t 0) ^ (1 / (1 - q)) • γ` is an exact `EVI_0`
solution of `negPowerEnergy γ q` on `(HKMeasure X, HK)` starting at `0`. -/
theorem hk_negPower_zeroDatum_isEVISolution (γ : Measure X) [IsFiniteMeasure γ]
    {q : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) :
    let γ_hk : HKMeasure X := ⟨⟨γ, inferInstance⟩⟩
    let r : ℝ → ℝ := fun t ↦ (4 * q * (1 - q) * max t 0) ^ (1 / (2 * (1 - q)))
    let u : ℝ → HKMeasure X := fun t ↦ γ_hk.scaleRadius (Real.toNNReal (r t))
    IsEVISolution (fun μ : HKMeasure X ↦ (negPowerEnergy γ q μ : EReal)) 0 u ∧
    StartsAt u ⟨0⟩ ∧
    ∀ {t : ℝ}, 0 ≤ t →
      (u t).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ := by
  intro γ_hk r u
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  let c : ℝ := 4 * q * (1 - q)
  have hc_pos : 0 < c := by positivity
  let p : ℝ := 1 / (2 * (1 - q))
  have hp_pos : 0 < p := by positivity
  let G : ℝ := (γ univ).toReal
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  have hr_nn (t : ℝ) : 0 ≤ r t := Real.rpow_nonneg (mul_nonneg hc_pos.le (le_max_right t 0)) p
  have hr_coe (t : ℝ) : (Real.toNNReal (r t) : ℝ) = r t := Real.coe_toNNReal (r t) (hr_nn t)
  have hr_pos {t : ℝ} (ht : 0 < t) : 0 < r t := by
    dsimp only [r]
    rw [max_eq_left ht.le]
    exact Real.rpow_pos_of_pos (mul_pos hc_pos ht) p
  have hr_cont : Continuous r := by
    have hlin : Continuous (fun t : ℝ ↦ c * max t 0) :=
      continuous_const.mul (continuous_id.max continuous_const)
    exact hlin.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hu_dist (t₁ t₂ : ℝ) : dist (u t₁) (u t₂) = |r t₁ - r t₂| * Real.sqrt G := by
    rw [HKMeasure.dist_eq_hkDistance]
    exact (hkDistance_scaleRadius_same γ_hk (Real.toNNReal (r t₁)) (Real.toNNReal (r t₂))).trans
      (by rw [hr_coe, hr_coe]; rfl)
  have hu_cont : Continuous u := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    rcases hG_nn.eq_or_lt with hG0 | hG_pos
    · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
      rw [hu_dist, ← hG0, Real.sqrt_zero, mul_zero]; exact hε
    · have hrtG : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG_pos
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hr_cont t₀ (ε / Real.sqrt G) (div_pos hε hrtG)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [hu_dist]
      have h1 := hball t ht
      rw [Real.dist_eq] at h1
      exact (lt_div_iff₀ hrtG).mp h1
  have hu0 : u 0 = ⟨0⟩ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    have hr0 : r 0 = 0 := by
      dsimp only [r]; rw [max_self, mul_zero, Real.zero_rpow hp_pos.ne']
    change ((Real.toNNReal (r 0) ^ 2 : ℝ≥0) • γ) = 0
    rw [hr0, Real.toNNReal_zero, zero_pow two_ne_zero, zero_smul]
  have hstarts : StartsAt u ⟨0⟩ := by
    rw [StartsAt, ← hu0]
    exact (hu_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmeas_eq : ∀ {t : ℝ}, 0 ≤ t →
      (u t).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ := by
    intro t ht
    change ((Real.toNNReal (r t) ^ 2 : ℝ≥0) : ℝ≥0∞) • γ = _
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hr_coe]
    congr 1
    dsimp only [r]
    rw [max_eq_left ht, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (mul_nonneg hc_pos.le ht)]
    congr 1
    push_cast
    field_simp [h1q.ne']
  have hE_u (τ : ℝ) : negPowerEnergy γ q (u τ) = -((r τ) ^ (2 * q) * G) := by
    simpa only [u, hr_coe, G] using negPowerEnergy_scaleRadius_ref γ (q := q) (Real.toNNReal (r τ))
  have hr_deriv : ∀ {τ : ℝ}, 0 < τ → HasDerivAt r (2 * q * r τ ^ (2 * q - 1)) τ := by
    intro τ hτ
    have hct_pos : 0 < c * τ := mul_pos hc_pos hτ
    have h1 : HasDerivAt (fun x : ℝ ↦ (c * x) ^ p) (c * p * (c * τ) ^ (p - 1)) τ := by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * x) c τ := by
        simpa using (hasDerivAt_id' τ).const_mul c
      exact hlin.rpow_const (Or.inl hct_pos.ne')
    have hloc : r =ᶠ[𝓝 τ] fun x : ℝ ↦ (c * x) ^ p := by
      filter_upwards [lt_mem_nhds hτ] with x hx
      dsimp only [r, c, p]
      rw [max_eq_left hx.le]
    have h2 : HasDerivAt r (c * p * (c * τ) ^ (p - 1)) τ := h1.congr_of_eventuallyEq hloc
    refine h2.congr_deriv ?_
    have hpc : p * c = 2 * q := by dsimp only [p, c]; field_simp [h1q.ne']; ring
    have hexp : p - 1 = p * (2 * q - 1) := by dsimp only [p]; field_simp [h1q.ne']; ring
    have hpow : (c * τ) ^ (p - 1) = r τ ^ (2 * q - 1) := by
      rw [hexp, Real.rpow_mul hct_pos.le]
      dsimp only [r, c, p]
      rw [max_eq_left hτ.le]
    calc c * p * (c * τ) ^ (p - 1) = (p * c) * (c * τ) ^ (p - 1) := by ring
      _ = 2 * q * r τ ^ (2 * q - 1) := by rw [hpc, hpow]
  have hr_sq_deriv : ∀ {τ : ℝ}, 0 < τ →
      HasDerivAt (fun x : ℝ ↦ 1 / 2 * r x ^ 2) (2 * q * r τ ^ (2 * q)) τ := by
    intro τ hτ
    have h1 := ((hr_deriv hτ).pow 2).const_mul (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    have hrp := hr_pos hτ
    have hpow : r τ * r τ ^ (2 * q - 1) = r τ ^ (2 * q) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (r τ)]
      rw [← Real.rpow_add hrp]
      congr 1; ring
    calc 1 / 2 * (2 * r τ ^ (2 - 1) * (2 * q * r τ ^ (2 * q - 1)))
        = 2 * q * (r τ * r τ ^ (2 * q - 1)) := by norm_num; ring
      _ = 2 * q * r τ ^ (2 * q) := by rw [hpow]
  have hsol : IsEVISolution (fun μ : HKMeasure X ↦ (negPowerEnergy γ q μ : EReal)) 0 u := by
    refine ⟨?_, hu_cont.continuousOn, ?_, ?_, subset_rfl⟩
    · intro t _
      exact EReal.coe_lt_top _
    · intro s t hs hst
      have hcont : Continuous (fun τ : ℝ ↦ ((negPowerEnergy γ q (u τ) : EReal)).toReal) := by
        simp only [EReal.toReal_coe, hE_u]
        exact ((hr_cont.rpow_const fun _ ↦ Or.inr (by linarith)).mul continuous_const).neg
      exact hcont.intervalIntegrable s t
    · intro w _ s t hs hst
      unfold EVIInequality
      simp only [EReal.toReal_coe, zero_div, zero_mul, add_zero]
      -- Express `dist (u t) w ^ 2 - dist (u s) w ^ 2` via exact two-radius scaling
      let M_w : ℝ := ((w.toFiniteMeasure : Measure X) univ).toReal
      let I_w : ℝ := (G + M_w - hkDistance γ_hk w ^ 2) / 2
      have hscale (τ : ℝ) :
          1 / 2 * dist (u τ) w ^ 2 = 1 / 2 * r τ ^ 2 * G + 1 / 2 * M_w - r τ * I_w := by
        rw [HKMeasure.dist_eq_hkDistance]
        have hw1 : w.scaleRadius 1 = w := by
          apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
          change ((1 ^ 2 : ℝ≥0) • w.toFiniteMeasure.toMeasure) = w.toFiniteMeasure.toMeasure
          simp
        have hs := hkDistance_sq_scaleRadius γ_hk w (Real.toNNReal (r τ)) 1
        rw [hw1, hr_coe τ, NNReal.coe_one] at hs
        change hkDistance (u τ) w ^ 2 =
          r τ * 1 * hkDistance γ_hk w ^ 2 + (r τ ^ 2 - r τ * 1) * G + (1 ^ 2 - r τ * 1) * M_w at hs
        dsimp only [I_w]; linarith
      have hdiff_dist :
          1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2 =
            (1 / 2 * r t ^ 2 - 1 / 2 * r s ^ 2) * G - (r t - r s) * I_w := by
        rw [hscale t, hscale s]; ring
      have hI_ge : ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ ≤ I_w := by
        have hhell := hkDistance_sq_ref_le_hellinger γ w
        dsimp only [I_w, G, M_w] at hhell ⊢
        linarith
      have hr_lt : r s < r t := by
        dsimp only [r]
        rw [max_eq_left hs.le, max_eq_left (hs.trans hst).le]
        exact Real.rpow_lt_rpow (mul_pos hc_pos hs).le (mul_lt_mul_of_pos_left hst hc_pos) hp_pos
      have hdist_le :
          1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2 ≤
            (1 / 2 * r t ^ 2 - 1 / 2 * r s ^ 2) * G -
              (r t - r s) * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ := by
        rw [hdiff_dist]
        nlinarith [sub_pos.mpr hr_lt]
      -- Rewrite `(1/2 r²)_s^t` and `r_s^t` as interval integrals via FTC
      have hpos_uIcc : ∀ τ ∈ uIcc s t, 0 < τ := fun τ hτ ↦ by
        rw [uIcc_of_le hst.le] at hτ
        exact lt_of_lt_of_le hs hτ.1
      have hcont_dr : ContinuousOn (fun τ : ℝ ↦ 2 * q * r τ ^ (2 * q - 1)) (uIcc s t) := by
        refine continuousOn_const.mul (hr_cont.continuousOn.rpow_const fun τ hτ ↦ ?_)
        exact Or.inl (hr_pos (hpos_uIcc τ hτ)).ne'
      have hcont_dr2 : ContinuousOn (fun τ : ℝ ↦ 2 * q * r τ ^ (2 * q)) (uIcc s t) :=
        continuousOn_const.mul (hr_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith))
      have hcont_E : ContinuousOn (fun τ : ℝ ↦ negPowerEnergy γ q (u τ)) (uIcc s t) := by
        simp only [hE_u]
        exact ((hr_cont.continuousOn.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul continuousOn_const).neg
      have hFTC_r : ∫ τ in s..t, 2 * q * r τ ^ (2 * q - 1) = r t - r s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hr_deriv (hpos_uIcc τ hτ))
          (hcont_dr.intervalIntegrable)
      have hFTC_r2 : ∫ τ in s..t, 2 * q * r τ ^ (2 * q) = 1 / 2 * r t ^ 2 - 1 / 2 * r s ^ 2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ hr_sq_deriv (hpos_uIcc τ hτ))
          (hcont_dr2.intervalIntegrable)
      have hint_sqrt : Integrable (fun x : X ↦ Real.sqrt (measureDensity w γ x)) γ := by
        refine ((integrable_const (1 : ℝ)).add
            (Measure.integrable_toReal_rnDeriv (μ := w.toFiniteMeasure.toMeasure) (ν := γ))).mono'
          ((measureDensity_measurable w γ).sqrt).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq := Real.sq_sqrt (measureDensity_nonneg w γ x)
        change Real.sqrt (measureDensity w γ x) ≤ 1 + measureDensity w γ x
        nlinarith [sq_nonneg (Real.sqrt (measureDensity w γ x) - 1)]
      -- Pointwise integrand comparison at each `τ ∈ [s, t]`
      have hpt_τ : ∀ τ ∈ Icc s t,
          (2 * q * r τ ^ (2 * q) * G -
            2 * q * r τ ^ (2 * q - 1) * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ) +
              negPowerEnergy γ q (u τ) ≤ negPowerEnergy γ q w := by
        intro τ hτ
        have hτ_pos : 0 < τ := lt_of_lt_of_le hs hτ.1
        rw [hE_u τ]
        have hrew : (2 * q * r τ ^ (2 * q) * G -
              2 * q * r τ ^ (2 * q - 1) * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ) +
              -(r τ ^ (2 * q) * G) =
            ∫ x : X, ((2 * q - 1) * r τ ^ (2 * q) -
              2 * q * r τ ^ (2 * q - 1) * Real.sqrt (measureDensity w γ x)) ∂γ := by
          rw [integral_sub (integrable_const _) (hint_sqrt.const_mul _),
            integral_const, integral_const_mul, smul_eq_mul]
          change _ = G * ((2 * q - 1) * r τ ^ (2 * q)) - _
          ring
        rw [hrew]
        have hEw : negPowerEnergy γ q w = ∫ x : X, -(measureDensity w γ x ^ q) ∂γ := by
          unfold negPowerEnergy; rw [integral_neg]
        rw [hEw]
        refine integral_mono
          ((integrable_const _).sub (hint_sqrt.const_mul _))
          (integrable_negPowerMoment γ hq0 hq1 w).neg fun x ↦ ?_
        have htan := rpow_two_mul_tangent_le hq0 hqhi (hr_pos hτ_pos) (Real.sqrt_nonneg (measureDensity w γ x))
        have hsq_pow : Real.sqrt (measureDensity w γ x) ^ (2 * q) = measureDensity w γ x ^ q := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (measureDensity_nonneg w γ x)]
          congr 1; ring
        rwa [hsq_pow] at htan
      have hcomb_eq :
          ((1 / 2 * r t ^ 2 - 1 / 2 * r s ^ 2) * G -
              (r t - r s) * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ) +
            ∫ τ in s..t, negPowerEnergy γ q (u τ) =
          ∫ τ in s..t, ((2 * q * r τ ^ (2 * q) * G -
            2 * q * r τ ^ (2 * q - 1) * ∫ x : X, Real.sqrt (measureDensity w γ x) ∂γ) +
              negPowerEnergy γ q (u τ)) := by
        rw [← hFTC_r2, ← hFTC_r, ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_mul_const,
          ← intervalIntegral.integral_sub (hcont_dr2.intervalIntegrable.mul_const G)
            (hcont_dr.intervalIntegrable.mul_const _),
          ← intervalIntegral.integral_add
            ((hcont_dr2.intervalIntegrable.mul_const G).sub (hcont_dr.intervalIntegrable.mul_const _))
            hcont_E.intervalIntegrable]
      have hint_mono := intervalIntegral.integral_mono_on hst.le
        (((hcont_dr2.intervalIntegrable.mul_const G).sub (hcont_dr.intervalIntegrable.mul_const _)).add
          hcont_E.intervalIntegrable)
        (intervalIntegrable_const (μ := volume)) hpt_τ
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
      linarith
  exact ⟨hsol, hstarts, hmeas_eq⟩

/-- `[on actual measures]` **Uniqueness identification of the zero-initial-data `HK` trajectory:**
on any Polish space `X`, for any finite Borel reference `γ : Measure X` and any `q ∈ (0, 1/2]`:
1. Every `EVI_0` solution `u` of `negPowerEnergy γ q` starting at `0` satisfies
   `(u t).toFiniteMeasure.toMeasure = ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ`
   for every `t > 0`.
2. Every `EVI_0` flow `S` of `negPowerEnergy γ q` on `Set.univ` satisfies
   `(S t ⟨0⟩).toFiniteMeasure.toMeasure = ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ`
   for every `t ≥ 0`. -/
theorem hk_negPower_zeroDatum_eq (γ : Measure X) [IsFiniteMeasure γ]
    {q : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) :
    (∀ (u : ℝ → HKMeasure X),
      IsEVISolution (fun μ : HKMeasure X ↦ (negPowerEnergy γ q μ : EReal)) 0 u →
      StartsAt u ⟨0⟩ → ∀ {t : ℝ}, 0 < t →
      (u t).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ) ∧
    (∀ (S : ℝ → HKMeasure X → HKMeasure X),
      IsEVIFlow (fun μ : HKMeasure X ↦ (negPowerEnergy γ q μ : EReal)) 0 Set.univ S →
      ∀ {t : ℝ}, 0 ≤ t →
      (S t ⟨0⟩).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ) := by
  obtain ⟨hsol₀, hstarts₀, hmeas₀⟩ := hk_negPower_zeroDatum_isEVISolution γ hq0 hqhi
  have h1 : ∀ (u : ℝ → HKMeasure X),
      IsEVISolution (fun μ : HKMeasure X ↦ (negPowerEnergy γ q μ : EReal)) 0 u →
      StartsAt u ⟨0⟩ → ∀ {t : ℝ}, 0 < t →
      (u t).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • γ := by
    intro u hu hstarts t ht
    rw [evi_unique hu hsol₀ hstarts hstarts₀ ht]
    exact hmeas₀ ht.le
  refine ⟨h1, fun S hS {t} ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h1q : 0 < 1 - q := by linarith
    rw [hS.map_zero ⟨0⟩ (mem_univ _), mul_zero,
      Real.zero_rpow (one_div_ne_zero h1q.ne'), ENNReal.ofReal_zero, zero_smul]
    rfl
  · exact h1 (fun r ↦ S r ⟨0⟩) (hS.solution ⟨0⟩ (mem_univ _)) (hS.startsAt ⟨0⟩ (mem_univ _)) ht_pos

/-- `[on actual measures]` **`q = 1 / 2` zero-initial-data `HK` trajectory identification:**
on any Polish space `X` with finite Borel reference `γ : Measure X`, along any `EVI_0` flow `S` of
`negPowerEnergy γ (1 / 2)` on `(HKMeasure X, HK)` and for every `t ≥ 0`,
`(S t ⟨0⟩).toFiniteMeasure.toMeasure = ENNReal.ofReal (t ^ 2) • γ`. -/
theorem hk_negPower_half_zeroDatum_eq (γ : Measure X) [IsFiniteMeasure γ]
    {S : ℝ → HKMeasure X → HKMeasure X}
    (hS : IsEVIFlow (fun μ : HKMeasure X ↦ (negPowerEnergy γ (1 / 2) μ : EReal)) 0 Set.univ S)
    {t : ℝ} (ht : 0 ≤ t) :
    (S t ⟨0⟩).toFiniteMeasure.toMeasure = ENNReal.ofReal (t ^ 2) • γ := by
  have h := (hk_negPower_zeroDatum_eq γ (q := 1 / 2) (by norm_num) le_rfl).2 S hS ht
  have hpow : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) * t) ^ (1 / (1 - (1 / 2 : ℝ))) = t ^ 2 := by
    norm_num
  rwa [hpow] at h

end EVIPaper.E6
