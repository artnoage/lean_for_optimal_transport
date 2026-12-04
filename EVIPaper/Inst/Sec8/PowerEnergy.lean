module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec7.SHKSchemeTightness
public import EVIPaper.Inst.Sec7.PlanGrowthNormalization
public import EVIPaper.Inst.Sec7.SharpFarCut
public import EVIPaper.Inst.Sec6.ProperMinimiser
public import EVIPaper.Sec6.DirectMinimiser
public import EVIPaper.Sec5.CompactMeasureRegularity
import EVIPaper.Found.R.EnergyDomination
import EVIPaper.Found.R.PositiveDensityMix
public import EVIPaper.Sec8.IsometricSublevel
public import EVIPaper.Inst.Sec2.HKMeasure
public import EVIPaper.Inst.Sec2.LMSSufficiency
public import EVIPaper.Sec4.PositivePowers
public import EVIPaper.Sec8.Main
public import EVIPaper.Sec8.LinearSublevelExtension
public import EVIPaper.Sec8.SublevelComparisonBound
public import EVIPaper.Sec2.ZeroDimensionalConvexity
public import EVIPaper.Sec8.SublevelSchemeNodeLimit
public import EVIPaper.Sec8.ConvexBodySobolev
public import EVIPaper.Sec8.PowerSmoothingBounds
public import EVIPaper.Sec8.PowerDissipationSharp
public import EVIPaper.Sec8.PressureSobolev
public import EVIPaper.Sec8.PressureL2
public import EVIPaper.Sec8.PowerEquilibrium
public import EVIPaper.Sec8.PowerEquilibriumRate
public import EVIPaper.Sec8.PressureTimeMeasurability
public import EVIPaper.Sec8.PressureGradientBochner
public import EVIPaper.Sec8.PressureGradientBochnerUnbounded
public import EVIPaper.Sec8.PowerStepAngles
public import EVIPaper.Sec8.PowerDensityBarrier
public import EVIPaper.Sec8.SHKMeasureDomination
import EVIPaper.Sec5.HKDensityStep
import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec8.SublevelSlopeSpeed
public import EVIPaper.Found.M.RadialTailCutoff
public import EVIPaper.Sec5.CompactSHKInterface
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Inst.Sec6.ConvexHKTightFlow
public import EVIPaper.Sec7.SHKMeasureExhaustion
public import EVIPaper.Sec7.NestedSHKDomains
public import EVIPaper.Sec8.RegularityApplications
import Mathlib.Tactic

/-! The positive-power energy on actual finite measures and probabilities, its sublevel flows,
and quantitative convergence on closed convex Euclidean domains.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec3
open scoped NNReal ENNReal BigOperators

variable {ι : Type*} [Fintype ι] {α p : ι → ℝ}

/-- Nonnegative finite mixtures of powers of exponent at least one are energy densities. -/
theorem isEnergyDensity_powerE (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) :
    IsEnergyDensity (powerE α p) := by
  refine ⟨⟨convex_Ici _, ?_⟩, powerE_zero hp, ?_⟩
  · intro x hx y hy a b ha hb hab
    simp only [powerE, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left ((convexOn_rpow (hp i)).2 hx hy ha hb hab) (hα i)
    simpa only [smul_eq_mul] using h.trans_eq (by ring)
  · exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (Real.continuous_rpow_const (zero_le_one.trans (hp i)))).continuousWithinAt

/-- For strictly superlinear powers the slope at zero is zero, including for a zero sum. -/
theorem slopeZero_powerE (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) :
    slopeZero (powerE α p) = 0 := by
  have hterm (i : ι) : Tendsto (fun c : ℝ ↦ α i * c ^ (p i - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := sub_pos.mpr (hp i)
    simpa only [Real.zero_rpow h.ne', mul_zero] using
      (((Real.continuous_rpow_const h.le).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (α i)
  have H : Tendsto (fun c : ℝ ↦ powerE α p c / c) (𝓝[>] 0) (𝓝 0) := by
    apply (show Tendsto (fun c : ℝ ↦ ∑ i, α i * c ^ (p i - 1)) (𝓝[>] 0) (𝓝 0) by
      simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hterm i)).congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [powerE, Finset.sum_div, Real.rpow_sub_one hc.ne', mul_div_assoc]
  simpa using tendsto_nhds_unique (isEnergyDensity_powerE hα (fun i ↦ (hp i).le)).tendsto_quotient_zero
    ((continuous_coe_real_ereal.tendsto _).comp H)

/-- One active superlinear term forces infinite recession slope. -/
theorem slopeInf_powerE (hα : ∀ i, 0 ≤ α i) (hactive : ∃ i, 0 < α i ∧ 1 < p i) :
    slopeInf (powerE α p) = ⊤ := by
  obtain ⟨i, hi, hpi⟩ := hactive
  apply top_unique
  have ht : Tendsto (fun c : ℝ ↦ α i * c ^ (p i - 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hi (tendsto_rpow_atTop (sub_pos.mpr hpi))
  apply le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.mpr ht)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  apply le_trans _ (quotient_le_slopeInf (powerE α p) hc)
  apply EReal.coe_le_coe_iff.mpr
  rw [Real.rpow_sub_one hc.ne', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hα j) (Real.rpow_nonneg hc.le (p j))) (Finset.mem_univ i)) hc.le

variable {X : Type*} [MeasurableSpace X] (reference : Measure X) [SigmaFinite reference]

/-- The weighted power contribution; the weight is inside the integral, so a zero weight
contributes zero even when the unweighted moment diverges. -/
noncomputable def powerMoment (a q : ℝ) (μ : HKMeasure X) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (a * (measureDensity μ reference x) ^ q) ∂reference

/-- A nonnegative weight can be pulled outside the extended integral, including weight zero. -/
theorem powerMoment_eq_mul (a q : ℝ) (ha : 0 ≤ a) (μ : HKMeasure X) :
    powerMoment reference a q μ = ENNReal.ofReal a *
      ∫⁻ x, ENNReal.ofReal ((measureDensity μ reference x) ^ q) ∂reference := by
  simp only [powerMoment, ENNReal.ofReal_mul ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem energyPositive_powerE (hα : ∀ i, 0 ≤ α i) (μ : HKMeasure X) :
    energyPositive (powerE α p) reference μ = ∑ i, powerMoment reference (α i) (p i) μ := by
  unfold energyPositive powerE powerMoment
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hα i)
    (Real.rpow_nonneg (measureDensity_nonneg μ reference _) (p i)))]
  exact lintegral_finsetSum _ fun i _ ↦
    (measurable_const.mul ((measureDensity_measurable μ reference).pow_const (p i))).ennreal_ofReal

theorem energyNegative_powerE (hα : ∀ i, 0 ≤ α i) (μ : HKMeasure X) :
    energyNegative (powerE α p) reference μ = 0 := by
  simp [energyNegative, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr
    (powerE_nonneg (p := p) hα (measureDensity_nonneg μ reference _)))]

/-- The guarded relaxed energy with its negative-integral guard discharged. -/
noncomputable def powerRelaxedEnergy (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (μ : HKMeasure X) : EReal :=
  relaxedEnergy (powerE α p) (isEnergyDensity_powerE hα hp) reference μ
    (by rw [energyNegative_powerE reference hα]; exact ENNReal.zero_ne_top)

/-- Nonnegativity of the guarded energy, including zero and all-linear sums. -/
theorem powerRelaxedEnergy_nonneg (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) (μ : HKMeasure X) :
    0 ≤ powerRelaxedEnergy reference hα hp μ := by
  have hs : 0 ≤ slopeInf (powerE α p) := by
    have h := quotient_le_slopeInf (powerE α p) one_pos
    rw [div_one] at h
    exact (EReal.coe_nonneg.mpr (powerE_nonneg hα zero_le_one)).trans h
  simpa only [powerRelaxedEnergy, relaxedEnergy, energyNegative_powerE reference hα,
    EReal.coe_ennreal_zero, sub_zero] using
      add_nonneg (EReal.coe_ennreal_nonneg (energyPositive (powerE α p) reference μ))
        (mul_nonneg hs (EReal.coe_ennreal_nonneg (singularMass reference μ)))

/-- The paper's energy for a mixture with an active superlinear term. -/
theorem powerRelaxedEnergy_eq (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) (μ : HKMeasure X) :
    powerRelaxedEnergy reference hα hp μ =
      if singularMass reference μ = 0 then (↑(∑ i, powerMoment reference (α i) (p i) μ) : EReal)
      else ⊤ := by
  rw [powerRelaxedEnergy, relaxedEnergy, energyNegative_powerE reference hα,
    energyPositive_powerE reference hα, slopeInf_powerE hα hactive]
  by_cases hs : singularMass reference μ = 0
  · simp [hs]
  · simp [hs, EReal.top_mul_of_pos (EReal.coe_ennreal_pos_iff_ne_zero.mpr hs)]

/-- Scaling the actual measure scales each weighted moment at its own exponent. -/
theorem powerMoment_smul (a q : ℝ) (μ : HKMeasure X) (m : ℝ≥0) :
    powerMoment reference a q ⟨m • μ.toFiniteMeasure⟩ =
      ENNReal.ofReal ((m : ℝ) ^ q) * powerMoment reference a q μ := by
  unfold powerMoment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_smul_left (μ.toFiniteMeasure : Measure X) reference m] with x hx
  have hd : measureDensity ⟨m • μ.toFiniteMeasure⟩ reference x =
      (m : ℝ) * measureDensity μ reference x := by
    simpa only [measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx
  rw [hd, Real.mul_rpow m.coe_nonneg (measureDensity_nonneg μ reference x),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg m.coe_nonneg q)]
  congr 1
  ring

/-- At a finite-energy measure every moment is finite and the singular component vanishes. -/
theorem powerRelaxedEnergy_mem_dom_iff (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) (μ : HKMeasure X) :
    μ ∈ dom (powerRelaxedEnergy reference hα hp) ↔
      singularMass reference μ = 0 ∧ ∀ i, powerMoment reference (α i) (p i) μ ≠ ⊤ := by
  rw [mem_dom, powerRelaxedEnergy_eq reference hα hp hactive]
  by_cases hs : singularMass reference μ = 0
  · simp [hs, lt_top_iff_ne_top]
  · simp [hs]

/-- Exact dilation on the finite-energy domain, valid even at scale zero. -/
theorem powerRelaxedEnergy_smul_eq (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {μ : HKMeasure X}
    (hfin : μ ∈ dom (powerRelaxedEnergy reference hα hp)) (m : ℝ≥0) :
    powerRelaxedEnergy reference hα hp ⟨m • μ.toFiniteMeasure⟩ =
      ((∑ i, (m : ℝ) ^ p i * (powerMoment reference (α i) (p i) μ).toReal : ℝ) : EReal) := by
  obtain ⟨hs, hm⟩ := (powerRelaxedEnergy_mem_dom_iff reference hα hp hactive μ).mp hfin
  have hs' : singularMass reference ⟨m • μ.toFiniteMeasure⟩ = 0 := by
    change ((m • (μ.toFiniteMeasure : Measure X)).singularPart reference) univ = 0
    rw [Measure.singularPart_smul, Measure.smul_apply]
    change (m : ℝ≥0∞) * singularMass reference μ = 0
    rw [hs, mul_zero]
  rw [powerRelaxedEnergy_eq reference hα hp hactive, ite_eq_left hs']
  simp_rw [powerMoment_smul]
  have hterms (i : ι) : ENNReal.ofReal ((m : ℝ) ^ p i) *
      powerMoment reference (α i) (p i) μ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hm i)
  rw [← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.mpr (fun i _ ↦ hterms i)),
    ENNReal.toReal_sum (fun i _ ↦ hterms i)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg m.coe_nonneg _)]


/-- The singular mass vanishes exactly on absolutely continuous measures. -/
theorem singularMass_zero_iff_ac (μ : HKMeasure X) :
    singularMass reference μ = 0 ↔ (μ.toFiniteMeasure : Measure X) ≪ reference := by
  exact (Measure.measure_univ_eq_zero).trans (Measure.singularPart_eq_zero _ _)

open scoped Classical in
/-- Identification with the manuscript's integral on absolutely continuous measures and
the value positive infinity otherwise. The integral itself may also be infinite. -/
theorem powerRelaxedEnergy_eq_integral (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) (μ : HKMeasure X) :
    powerRelaxedEnergy reference hα hp μ =
      if (μ.toFiniteMeasure : Measure X) ≪ reference then
        (↑(∫⁻ x, ENNReal.ofReal (powerE α p (measureDensity μ reference x)) ∂reference) : EReal)
      else ⊤ := by
  simp only [powerRelaxedEnergy_eq reference hα hp hactive, ← energyPositive_powerE reference hα,
    singularMass_zero_iff_ac, energyPositive]

/-- The extended dilation inequality includes all infinite-energy endpoints. -/
theorem powerRelaxedEnergy_smul_le (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P) (μ : HKMeasure X)
    (m : ℝ≥0) (hm : 1 ≤ (m : ℝ)) :
    powerRelaxedEnergy reference hα hp ⟨m • μ.toFiniteMeasure⟩ ≤
      (((m : ℝ) ^ P : ℝ) : EReal) * powerRelaxedEnergy reference hα hp μ := by
  by_cases hfin : μ ∈ dom (powerRelaxedEnergy reference hα hp)
  · have hval := powerRelaxedEnergy_smul_eq reference hα hp hactive hfin 1
    simp only [one_smul, NNReal.coe_one, Real.one_rpow, one_mul] at hval
    rw [powerRelaxedEnergy_smul_eq reference hα hp hactive hfin, hval, ← EReal.coe_mul]
    apply EReal.coe_le_coe_iff.mpr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hm (hP i)) ENNReal.toReal_nonneg
  · have htop : powerRelaxedEnergy reference hα hp μ = ⊤ := top_unique (le_of_not_gt hfin)
    rw [htop, EReal.mul_top_of_pos (EReal.coe_pos.mpr (Real.rpow_pos_of_pos (by linarith) _))]
    exact le_top

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The extended difference quotient on the actual probability ray has a right limit.
The finite-energy hypothesis justifies taking each moment as a real coefficient. -/
theorem tendsto_radialQuot_powerRelaxedEnergy (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) (ν : SHKMeasure X)
    (hfin : ν.toHKMeasure ∈ dom (powerRelaxedEnergy reference hα hp)) :
    Tendsto (radialQuot (fun r ↦ powerRelaxedEnergy reference hα hp (SHKMeasure.metricCone.scale r ν)))
      (𝓝[>] 0) (𝓝 ((2 * ∑ i, p i * (powerMoment reference (α i) (p i) ν.toHKMeasure).toReal : ℝ) : EReal)) := by
  let M (i : ι) := (powerMoment reference (α i) (p i) ν.toHKMeasure).toReal
  let f (r : ℝ) := ∑ i, r ^ (2 * p i) * M i
  have hprofile (r : ℝ) (hr : 0 < r) :
      powerRelaxedEnergy reference hα hp (SHKMeasure.metricCone.scale r ν) = (f r : EReal) := by
    rw [SHKMeasure.metricCone_scale, powerRelaxedEnergy_smul_eq reference hα hp hactive hfin]
    simp only [Real.coe_toNNReal _ (sq_nonneg _), f, M, ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat]
  have hdiff : HasDerivAt f (2 * ∑ i, p i * M i) 1 := by
    have hi (i : ι) : HasDerivAt (fun r : ℝ ↦ r ^ (2 * p i) * M i) (2 * (p i * M i)) 1 := by
      simpa [mul_assoc] using
        (Real.hasDerivAt_rpow_const (p := 2 * p i) (Or.inl one_ne_zero)).mul_const (M i)
    simpa only [f, Finset.mul_sum] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)
  have hlim := (continuous_coe_real_ereal.tendsto _).comp hdiff.tendsto_slope_zero_right
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [radialQuot, hprofile (1 + h) (by linarith), hprofile 1 one_pos,
    ← EReal.coe_sub, ← EReal.coe_mul, smul_eq_mul, Function.comp_apply]

/-- The right liminf in the cone API equals the exact derivative in Theorem `tr:powers`. -/
theorem radialDeriv_powerRelaxedEnergy (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) (ν : SHKMeasure X)
    (hfin : ν.toHKMeasure ∈ dom (powerRelaxedEnergy reference hα hp)) :
    radialDeriv SHKMeasure.metricCone (powerRelaxedEnergy reference hα hp) ν =
      ((2 * ∑ i, p i * (powerMoment reference (α i) (p i) ν.toHKMeasure).toReal : ℝ) : EReal) :=
  (tendsto_radialQuot_powerRelaxedEnergy reference hα hp hactive ν hfin).liminf_eq

/-- The radial bound at finite energy is independent of lower semicontinuity and HK convexity. -/
theorem radialDeriv_powerRelaxedEnergy_le (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P) (ν : SHKMeasure X)
    (hfin : ν.toHKMeasure ∈ dom (powerRelaxedEnergy reference hα hp)) :
    radialDeriv SHKMeasure.metricCone (powerRelaxedEnergy reference hα hp) ν ≤
      ((2 * P * (powerRelaxedEnergy reference hα hp ν.toHKMeasure).toReal : ℝ) : EReal) := by
  have hval := powerRelaxedEnergy_smul_eq reference hα hp hactive hfin 1
  simp only [one_smul, NNReal.coe_one, Real.one_rpow, one_mul] at hval
  rw [radialDeriv_powerRelaxedEnergy reference hα hp hactive ν hfin, hval, EReal.toReal_coe,
    mul_assoc, Finset.mul_sum (a := P)]
  exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hP j) ENNReal.toReal_nonneg) (by norm_num))

/-- The concrete sphere instance for power sums, with precisely lower semicontinuity and
the measure-level LMS sufficiency theorem supplied by the caller. -/
theorem powerSphere_of_lsc_lms {d : ℕ} (hd : 1 ≤ d) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    (hlsc : LowerSemicontinuous (powerRelaxedEnergy reference hα hp))
    (hlms : LMSSufficiency d (powerE α p) (powerRelaxedEnergy reference hα hp)) :
    PowerSphere SHKMeasure.sphere (powerRelaxedEnergy reference hα hp) P := by
  have hP0 : 0 ≤ P := by
    obtain ⟨i, _, hi⟩ := hactive
    linarith [hP i]
  refine ⟨hP0, hlsc, ?_, ?_, ?_, ?_⟩
  · exact powerRelaxedEnergy_nonneg reference hα hp
  · exact hlms 0 (isEnergyDensity_powerE hα hp) hd (Sec4.lmsCondition_positivePower_sum
      Finset.univ hd (fun j _ ↦ hα j) (fun j _ ↦ hp j))
  · intro ν ρ m hρ hm hfin
    let μ := SHKMeasure.metricCone.scale ρ ν
    have hmeasure : SHKMeasure.metricCone.scale (√m * ρ) ν =
        ⟨m.toNNReal • μ.toFiniteMeasure⟩ := by
      apply HKMeasure.equiv.injective
      change ((√m * ρ) ^ 2).toNNReal • ν.toHKMeasure.toFiniteMeasure =
        m.toNNReal • (ρ ^ 2).toNNReal • ν.toHKMeasure.toFiniteMeasure
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.toNNReal_mul (by linarith), mul_smul]
    have hval := powerRelaxedEnergy_smul_le reference hα hp hactive hP μ m.toNNReal
      (by simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ m)] using hm)
    change μ ∈ dom (powerRelaxedEnergy reference hα hp) at hfin
    have hbase : powerRelaxedEnergy reference hα hp μ ≠ ⊥ :=
      relaxedEnergy_ne_bot _ _ _ _ _
    have hreal := EReal.coe_toReal (ne_of_lt hfin) hbase
    change powerRelaxedEnergy reference hα hp (SHKMeasure.metricCone.scale (√m * ρ) ν) ≤
      ((m ^ P * (powerRelaxedEnergy reference hα hp μ).toReal : ℝ) : EReal)
    rw [hmeasure, EReal.coe_mul, hreal]
    simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ m)] using hval
  · intro ν hfin
    have hunit : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by simp
    change SHKMeasure.metricCone.scale 1 ν ∈ dom _ at hfin
    rw [hunit] at hfin
    change radialDeriv SHKMeasure.metricCone _ ν ≤
      ((2 * P * (powerRelaxedEnergy reference hα hp (SHKMeasure.metricCone.scale 1 ν)).toReal : ℝ) : EReal)
    rw [hunit]
    exact radialDeriv_powerRelaxedEnergy_le reference hα hp hactive hP ν hfin

/-- Both printed conclusions of Theorem 3.8 for every given SHK geodesic, conditional on
lower semicontinuity and the measure-level LMS implication. Any common upper bound on
the two endpoint energies can be used as the level. -/
theorem tr_powers_on_measures {d : ℕ} (hd : 1 ≤ d) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    (hlsc : LowerSemicontinuous (powerRelaxedEnergy reference hα hp))
    (hlms : LMSSufficiency d (powerE α p) (powerRelaxedEnergy reference hα hp))
    {γ : ℝ → SHKMeasure X} (hγ : IsGeodesic γ) {c : ℝ}
    (h0 : powerRelaxedEnergy reference hα hp (γ 0).toHKMeasure ≤ (c : EReal))
    (h1 : powerRelaxedEnergy reference hα hp (γ 1).toHKMeasure ≤ (c : EReal)) :
    (∀ t ∈ Icc (0 : ℝ) 1, powerRelaxedEnergy reference hα hp (γ t).toHKMeasure ≤
      ((2 ^ P * c : ℝ) : EReal)) ∧ IsLamConvexAlong
        (fun ν : SHKMeasure X ↦ powerRelaxedEnergy reference hα hp ν.toHKMeasure)
        (-(P * 2 ^ (P + 1) * c)) γ := by
  have sph := powerSphere_of_lsc_lms reference hd hα hp hactive hP hlsc hlms
  have hsl : SL (fun ν : SHKMeasure X ↦ powerRelaxedEnergy reference hα hp ν.toHKMeasure)
      (powerLam P) (powerG P) := sph.sl
  have hc : 0 ≤ c := EReal.coe_nonneg.mp ((sph.nonneg _).trans h0)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have h := hsl.energy_le c γ hγ h0 h1 t ht
    simpa only [mem_sublevel, powerG_of_nonneg sph.p_nonneg hc] using h
  · simpa only [powerLam_of_nonneg P hc] using hsl.convex c γ hγ h0 h1

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set EVIPaper.Sec2 EVIPaper.Sec3

variable {X ι : Type*} [Fintype ι] [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] (reference : Measure X) {α p : ι → ℝ}

/-- Lower semicontinuity for powers on a reference finite on closed balls.
The zero lower bound on the initial slope includes linear and inactive terms. -/
theorem lowerSemicontinuous_powerRelaxedEnergy_ball [SigmaFinite reference]
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) :
    LowerSemicontinuous (powerRelaxedEnergy reference hα hp) := by
  have he : ((0 : ℝ) : EReal) ≤ slopeZero (powerE α p) :=
    le_iInf fun c ↦ EReal.coe_nonneg.mpr (div_nonneg (powerE_nonneg hα c.2.le) c.2.le)
  exact (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_ball reference hball
    (isEnergyDensity_powerE hα hp) he).1

/-- Lower semicontinuity for powers on a finite reference measure. -/
theorem lowerSemicontinuous_powerRelaxedEnergy [IsFiniteMeasure reference]
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) :
    LowerSemicontinuous (powerRelaxedEnergy reference hα hp) :=
  LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference (isEnergyDensity_powerE hα hp)

/-- The sphere interface on an inhabited base for the applications of Section 8. -/
theorem powerSphere_of_lms_ball [Nonempty X] [SigmaFinite reference]
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    {d : ℕ} (hd : 1 ≤ d) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    (hlms : LMSSufficiency d (powerE α p) (powerRelaxedEnergy reference hα hp)) :
    PowerSphere SHKMeasure.sphere (powerRelaxedEnergy reference hα hp) P :=
  powerSphere_of_lsc_lms reference hd hα hp hactive hP
    (lowerSemicontinuous_powerRelaxedEnergy_ball reference hball hα hp) hlms

/-- Theorem 3.8 for a ball-finite reference, relative to measure-level LMS sufficiency. -/
theorem tr_powers_on_measures_of_lms_ball [SigmaFinite reference]
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    {d : ℕ} (hd : 1 ≤ d) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    (hlms : LMSSufficiency d (powerE α p) (powerRelaxedEnergy reference hα hp))
    {γ : ℝ → SHKMeasure X} (hγ : IsGeodesic γ) {c : ℝ}
    (h0 : powerRelaxedEnergy reference hα hp (γ 0).toHKMeasure ≤ (c : EReal))
    (h1 : powerRelaxedEnergy reference hα hp (γ 1).toHKMeasure ≤ (c : EReal)) :
    (∀ t ∈ Icc (0 : ℝ) 1, powerRelaxedEnergy reference hα hp (γ t).toHKMeasure ≤
      ((2 ^ P * c : ℝ) : EReal)) ∧ IsLamConvexAlong
        (fun ν : SHKMeasure X ↦ powerRelaxedEnergy reference hα hp ν.toHKMeasure)
        (-(P * 2 ^ (P + 1) * c)) γ := by
  have : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨γ 0⟩
  exact tr_powers_on_measures reference hd hα hp hactive hP
    (lowerSemicontinuous_powerRelaxedEnergy_ball reference hball hα hp) hlms hγ h0 h1

/-- Theorem 3.8 for a finite reference, relative to measure-level LMS sufficiency. -/
theorem tr_powers_on_measures_of_lms [IsFiniteMeasure reference]
    {d : ℕ} (hd : 1 ≤ d) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    (hlms : LMSSufficiency d (powerE α p) (powerRelaxedEnergy reference hα hp))
    {γ : ℝ → SHKMeasure X} (hγ : IsGeodesic γ) {c : ℝ}
    (h0 : powerRelaxedEnergy reference hα hp (γ 0).toHKMeasure ≤ (c : EReal))
    (h1 : powerRelaxedEnergy reference hα hp (γ 1).toHKMeasure ≤ (c : EReal)) :
    (∀ t ∈ Icc (0 : ℝ) 1, powerRelaxedEnergy reference hα hp (γ t).toHKMeasure ≤
      ((2 ^ P * c : ℝ) : EReal)) ∧ IsLamConvexAlong
        (fun ν : SHKMeasure X ↦ powerRelaxedEnergy reference hα hp ν.toHKMeasure)
        (-(P * 2 ^ (P + 1) * c)) γ :=
  tr_powers_on_measures_of_lms_ball reference (fun _ _ ↦ measure_ne_top _ _)
    hd hα hp hactive hP hlms hγ h0 h1

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set EVIPaper.Sec2

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} (m : Measure V)
    [m.IsAddHaarMeasure] (hΩ : IsClosed Ω) {α p : ι → ℝ}

/-- Measure-level LMS sufficiency for nonnegative sums of powers on closed Euclidean
subdomains. Nonnegativity of the density bounds its initial slope below by zero. -/
theorem lmsSufficiency_powerRelaxedEnergy_subdomain (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    LMSSufficiency (Module.finrank ℝ V) (powerE α p)
      (powerRelaxedEnergy (m.comap (Subtype.val : Ω → V)) hα hp) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hslope : ((0 : ℝ) : EReal) ≤ slopeZero (powerE α p) :=
    coe_le_slopeZero_iff.mpr fun c hc ↦ by simpa only [zero_mul] using powerE_nonneg hα (p := p) hc.le
  exact lmsSufficiency_relaxedEnergy_subdomain m hΩ (isEnergyDensity_powerE hα hp)
    (Or.inr ((EReal.bot_lt_coe (0 : ℝ)).trans_le hslope).ne')

/-- The concrete power-energy hypotheses for the sphere over an inhabited closed subdomain. -/
theorem powerSphere_subdomain [Nonempty Ω] (hd : 1 ≤ Module.finrank ℝ V)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) (hactive : ∃ i, 0 < α i ∧ 1 < p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    PowerSphere SHKMeasure.sphere (powerRelaxedEnergy (m.comap (Subtype.val : Ω → V)) hα hp) P := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact powerSphere_of_lms_ball _ (subdomainReference_closedBall_ne_top m hΩ) hd hα hp hactive hP
    (lmsSufficiency_powerRelaxedEnergy_subdomain m hΩ hα hp)

/-- The positive-dimensional case of Theorem 3.8. Taking `P` to be the largest exponent
and `c` the largest endpoint energy gives the constants in the manuscript.
`tr_powers_subdomain_all_dims` also includes dimension zero. (codex) -/
theorem tr_powers_subdomain (hd : 1 ≤ Module.finrank ℝ V)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) (hactive : ∃ i, 0 < α i ∧ 1 < p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let energy := powerRelaxedEnergy (m.comap (Subtype.val : Ω → V)) hα hp
    ∀ {γ : ℝ → SHKMeasure Ω}, IsGeodesic γ → ∀ {c : ℝ},
      energy (γ 0).toHKMeasure ≤ (c : EReal) → energy (γ 1).toHKMeasure ≤ (c : EReal) →
      (∀ t ∈ Icc (0 : ℝ) 1, energy (γ t).toHKMeasure ≤ ((2 ^ P * c : ℝ) : EReal)) ∧
      IsLamConvexAlong (fun ν : SHKMeasure Ω ↦ energy ν.toHKMeasure) (-(P * 2 ^ (P + 1) * c)) γ := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro energy γ hγ c h₀ h₁
  exact tr_powers_on_measures_of_lms_ball _ (subdomainReference_closedBall_ne_top m hΩ)
    hd hα hp hactive hP (lmsSufficiency_powerRelaxedEnergy_subdomain m hΩ hα hp) hγ h₀ h₁

/-- Theorem `tr:powers` in every ambient dimension. The endpoint bound controls the
energy everywhere on the geodesic and gives the printed convexity rate. (codex) -/
theorem tr_powers_subdomain_all_dims
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) (hactive : ∃ i, 0 < α i ∧ 1 < p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let energy := powerRelaxedEnergy (m.comap (Subtype.val : Ω → V)) hα hp
    ∀ {γ : ℝ → SHKMeasure Ω}, IsGeodesic γ → ∀ {c : ℝ},
      energy (γ 0).toHKMeasure ≤ (c : EReal) → energy (γ 1).toHKMeasure ≤ (c : EReal) →
      (∀ t ∈ Icc (0 : ℝ) 1, energy (γ t).toHKMeasure ≤ ((2 ^ P * c : ℝ) : EReal)) ∧
      IsLamConvexAlong (fun ν : SHKMeasure Ω ↦ energy ν.toHKMeasure) (-(P * 2 ^ (P + 1) * c)) γ := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro energy γ hγ c h₀ h₁
  by_cases hd : 1 ≤ Module.finrank ℝ V
  · exact tr_powers_subdomain m hΩ hd hα hp hactive hP hγ h₀ h₁
  let : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
  let : Subsingleton (SHKMeasure Ω) := subsingleton_shkMeasure
  have hP₀ : 0 ≤ P := zero_le_one.trans ((hp hactive.choose).trans (hP hactive.choose))
  have hc : 0 ≤ c := EReal.coe_le_coe_iff.mp
    ((powerRelaxedEnergy_nonneg _ hα hp (γ 0).toHKMeasure).trans h₀)
  refine ⟨fun t _ ↦ ?_, stronglyGeodesicallyConvex_of_subsingleton _ _ γ hγ
    (h₀.trans_lt (EReal.coe_lt_top c)) (h₁.trans_lt (EReal.coe_lt_top c))⟩
  rw [Subsingleton.elim (γ t) (γ 0)]
  exact h₀.trans (EReal.coe_le_coe_iff.mpr
    (le_mul_of_one_le_left hc (Real.one_le_rpow (by norm_num) hP₀)))

end EVIPaper.Sec8

/-! ### Energy variation for bounded densities (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
variable {α p : ι → ℝ}

/-- The actual spherical power energy in §132.4. The finite sum may have zero coefficients. -/
noncomputable abbrev powerGrowthEnergy (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (μ : SHKMeasure X) : EReal :=
  powerRelaxedEnergy m hα (fun i ↦ (hp i).le) μ.toHKMeasure

private theorem probability_density_integral (m : Measure X) [SigmaFinite m] {μ : SHKMeasure X}
    (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m) :
    ∫ x, measureDensity μ.toHKMeasure m x ∂m = 1 := by
  rw [show (∫ x, measureDensity μ.toHKMeasure m x ∂m) =
    μ.toHKMeasure.toFiniteMeasure.toMeasure.real univ from Measure.integral_toReal_rnDeriv hμ]
  change μ.toProbabilityMeasure.toMeasure.real univ = 1
  simp

/-- On a bounded absolutely continuous probability density, the power energy is the finite
real integral, also for an empty or identically zero sum. -/
theorem powerGrowth_energy_eq_integral (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {μ : SHKMeasure X} (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m) {M : ℝ}
    (hM : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) :
    powerGrowthEnergy m hα hp μ =
      ((∫ x, powerE α p (measureDensity μ.toHKMeasure m x) ∂m : ℝ) : EReal) := by
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  exact relaxedEnergy_ac_eq_integral hE m μ.toHKMeasure hμ
    (energyDensity_integrable_of_bounded_density hE m μ.toHKMeasure hM)

/-- (G1) on a bounded input density, with an arbitrary spherical output measure. -/
theorem powerGrowth_G1 (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {μ : SHKMeasure X} (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m) {M : ℝ}
    (hM : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) (ν : SHKMeasure X) :
    μ ∈ dom (powerGrowthEnergy m hα hp) ∧
    (powerGrowthEnergy m hα hp μ).toReal - (powerGrowthEnergy m hα hp ν).toReal ≤ powerE' α p M := by
  rw [mem_dom, powerGrowth_energy_eq_integral m hα hp hμ hM, EReal.toReal_coe]
  refine ⟨EReal.coe_lt_top _, sub_G1 ?_ (EReal.toReal_nonneg
    (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) ν.toHKMeasure))⟩
  exact sub_eq_Mbound hα (fun i ↦ (hp i).le)
    (ae_of_all _ (measureDensity_nonneg μ.toHKMeasure m)) hM Measure.integrable_toReal_rnDeriv
    (probability_density_integral m hμ)

/-- Scalar measure domination gives the same comparison of real densities a.e. -/
private theorem density_le_smul {ν η : SHKMeasure X} {k : ℝ} (hk : 0 ≤ k)
    (hle : η.toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal k • ν.toHKMeasure.toFiniteMeasure.toMeasure) :
    ∀ᵐ x ∂m, measureDensity η.toHKMeasure m x ≤ k * measureDensity ν.toHKMeasure m x := by
  let c : ℝ≥0 := ⟨k, hk⟩
  let large : HKMeasure X := ⟨c • ν.toHKMeasure.toFiniteMeasure⟩
  have hdom : η.toHKMeasure.toFiniteMeasure.toMeasure ≤ large.toFiniteMeasure.toMeasure := by
    change _ ≤ c • ν.toHKMeasure.toFiniteMeasure.toMeasure
    have hco : ENNReal.ofReal k = (c : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := c)
    rw [hco] at hle
    exact hle
  have heq : ∀ᵐ x ∂m, measureDensity large m x = k * measureDensity ν.toHKMeasure m x := by
    filter_upwards [Measure.rnDeriv_smul_left ν.toHKMeasure.toFiniteMeasure.toMeasure m c] with x hx
    change measureDensity large m x = (c : ℝ) * measureDensity ν.toHKMeasure m x
    simpa only [large, measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx
  filter_upwards [measureDensity_mono_ae m hdom, heq] with x hx h
  exact hx.trans_eq h

/-- If a probability competitor is dominated by k times the original bounded-density
probability, its energy increment is at most E'(kM)(k−1). -/
theorem powerGrowth_gap_of_le_smul (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {ν η : SHKMeasure X} (hν : ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m) {M : ℝ}
    (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M) {k : ℝ} (hk : 1 ≤ k)
    (hle : η.toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal k • ν.toHKMeasure.toFiniteMeasure.toMeasure) :
    η ∈ dom (powerGrowthEnergy m hα hp) ∧
    (powerGrowthEnergy m hα hp η).toReal - (powerGrowthEnergy m hα hp ν).toReal ≤
      powerE' α p (k * M) * (k - 1) := by
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hk₀ := zero_le_one.trans hk
  have hη := (Measure.absolutelyContinuous_of_le_smul hle).trans hν
  have hρ := density_le_smul m hk₀ hle
  have hB : ∀ᵐ x ∂m, measureDensity η.toHKMeasure m x ≤ k * M :=
    hρ.mp (hM.mono fun _ hx h ↦ h.trans (mul_le_mul_of_nonneg_left hx hk₀))
  rw [mem_dom, powerGrowth_energy_eq_integral m hα hp hη hB,
    powerGrowth_energy_eq_integral m hα hp hν hM, EReal.toReal_coe, EReal.toReal_coe]
  refine ⟨EReal.coe_lt_top _, ?_⟩
  let D := powerE' α p (k * M)
  have hρint : Integrable (measureDensity ν.toHKMeasure m) m := Measure.integrable_toReal_rnDeriv
  have hηint := energyDensity_integrable_of_bounded_density hE m η.toHKMeasure hB
  have hνint := energyDensity_integrable_of_bounded_density hE m ν.toHKMeasure hM
  rw [← integral_sub hηint hνint]
  calc
    _ ≤ ∫ x, (D * (k-1)) * measureDensity ν.toHKMeasure m x ∂m := by
      apply integral_mono_ae (hηint.sub hνint) (hρint.const_mul _)
      filter_upwards [hρ, hB] with x hx hBx
      have hxν := measureDensity_nonneg ν.toHKMeasure m x
      have hxη := measureDensity_nonneg η.toHKMeasure m x
      have hD : 0 ≤ D := powerE'_nonneg hα (fun i ↦ (hp i).le) (hxη.trans hBx)
      have hpos : max (measureDensity η.toHKMeasure m x - measureDensity ν.toHKMeasure m x) 0 ≤
          (k - 1) * measureDensity ν.toHKMeasure m x := by
        refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hk) hxν)
        linarith only [hx]
      exact (powerE_increment_le hα hp hxν hxη hBx).trans
        ((mul_le_mul_of_nonneg_left hpos hD).trans_eq (mul_assoc _ _ _).symm)
    _ = _ := by rw [integral_const_mul, probability_density_integral m hν, mul_one]

/-- (G2) with the exact printed coefficient for any family of normalized competitors
obeying the measure comparison eventually from the left at one. -/
theorem powerGrowth_G2 (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {ν : SHKMeasure X} (hν : ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m) {M : ℝ}
    (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M) (w : ℝ → SHKMeasure X)
    {n : ℝ} (hn : 0 < n) (hn1 : n ≤ 1) (hdom : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤ ENNReal.ofReal ((1 - (1 - t^2) * n)⁻¹) •
        ν.toHKMeasure.toFiniteMeasure.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ dom (powerGrowthEnergy m hα hp) ∧
      (powerGrowthEnergy m hα hp (w t)).toReal - (powerGrowthEnergy m hα hp ν).toReal ≤
        (2 * powerE' α p M * n + ε) * (1-t) := by
  let es t := (powerGrowthEnergy m hα hp (w t)).toReal - (powerGrowthEnergy m hα hp ν).toReal
  have hpair : ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ dom (powerGrowthEnergy m hα hp) ∧
      es t ≤ powerE' α p (M / (1 - (1 - t^2)*n)) * (1 - t^2) * n / (1 - (1 - t^2)*n) := by
    filter_upwards [hdom, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht (ht1 : t < 1) (ht0 : 0 < t)
    have hs : 0 ≤ 1 - t^2 := by nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith)]
    have hd : 0 < 1 - (1-t^2)*n := by
      nlinarith only [mul_le_mul_of_nonneg_left hn1 hs, sq_pos_of_pos ht0]
    have hk : 1 ≤ (1 - (1-t^2)*n)⁻¹ := by
      rw [← one_div, le_div_iff₀ hd, one_mul]
      linarith only [mul_nonneg hs hn.le]
    obtain ⟨hfin, hgap⟩ := powerGrowth_gap_of_le_smul m hα hp hν hM hk ht
    refine ⟨hfin, hgap.trans_eq ?_⟩
    rw [mul_comm _ M, ← div_eq_mul_inv]
    field_simp
    ring
  exact (hpair.mono fun _ h ↦ h.1).and (sub_G2 (fun i ↦ (hp i).le) (hpair.mono fun _ h ↦ h.2) hε)

/-- The exact density band propagates through each given SHK minimizing step. -/
theorem powerGrowth_density_step [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [CompleteSpace X] (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X} (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν) {ℓ M : ℝ} (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M) :
    ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ M :=
  Sec5.cp_density_shk m (isEnergyDensity_powerE hα (fun i ↦ (hp i).le)) hτ
    (μ := μ) (ν := ν) hμ hstep hℓ hℓM hband

end EVIPaper.Sec8

/-! ### One-step growth for power energies (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2 PhysicalCone ConeCoordinates LogEntropyTransport
open scoped ENNReal NNReal

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
variable {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)

/-- Every plan has the required first variation at a bounded, absolutely continuous target. -/
theorem powerGrowth_plan_variation {ν : SHKMeasure X} (hν : ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    {M : ℝ} (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M)
    (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    Sec7.HasPlanGrowthVariation (powerGrowthEnergy m hα hp) ν P (powerE' α p M) :=
  Sec7.hasPlanGrowthVariation_of_domination fun w _ hn hn1 hdom _ hε ↦
    powerGrowth_G2 m hα hp hν hM w hn hn1 hdom hε

private theorem powerGrowth_neverBot : NeverBot (powerGrowthEnergy m hα hp) :=
  fun v ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) v.toHKMeasure)).ne'

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
variable {μ ν : SHKMeasure X} {τ ℓ M : ℝ}

/-- The power-minimizing step preserves its density band and every optimal half-angle plan
obeys the pointwise sharp bound, followed by the uniform bound in `sub:eq-growth`.
Positive target radius forces positive source radius and distance strictly below π/2. (codex) -/
theorem sub_growth_optimal_plan (hτ : 0 < τ) (h3 : 3 * τ * powerE' α p M < 1)
    (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    let ω := powerE' α p M
    let I := Real.cos (dist μ ν)
    ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m ∧
      (∀ᵐ x ∂m, ℓ ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ M) ∧
      1 - τ * ω ≤ I ∧ 1 - 3 * τ * ω ≤ I - 2 * τ * ω ∧
      ∀ᵐ z ∂P.toMeasure,
        (0 < radius z.2 → 0 < radius z.1 ∧ z ∈ ConePair.shortPairs X ∧ ∀ o : X,
          dist (baseWithDefault o z.1) (baseWithDefault o z.2) < Real.pi / 2) ∧
        radius z.2 ≤ (1 - 3 * τ * ω)⁻¹ * radius z.1 ∧ ∀ o : X,
          let sharp := (I - 2 * τ * ω)⁻¹ * (radius z.1 *
            hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))
          radius z.2 ≤ sharp ∧ sharp ≤ (1 - 3 * τ * ω)⁻¹ * radius z.1 := by
  have hω := powerE'_nonneg hα (fun i ↦ (hp i).le) (hℓ.le.trans hℓM)
  obtain ⟨hac, hB⟩ := powerGrowth_density_step m hα hp hτ (μ := μ) (ν := ν) hμ hstep hℓ hℓM hband
  obtain ⟨hin, hG1⟩ := powerGrowth_G1 m hα hp hμ (hband.mono fun _ hx ↦ hx.2) ν
  obtain ⟨hI, hκ, hbound⟩ := Sec7.shk_growth_optimal_plan hstep hτ hω h3
    (powerGrowth_neverBot m hα hp) hin hG1
    (powerGrowth_plan_variation m hα hp hac (hB.mono fun _ hx ↦ hx.2) P) hP hopt
  have hpos := sub_pos.mpr h3
  have hden := hpos.trans_le hκ
  refine ⟨hac, hB, hI, hκ, hbound.mono fun z hz ↦ ?_⟩
  refine ⟨?_, hz.2, fun o ↦ ⟨hz.1.2.2 o, ?_⟩⟩
  · intro hr
    refine ⟨?_, hz.1.2.1 hr, ?_⟩
    · by_contra! hzero
      have h := hz.1.1
      rw [le_antisymm hzero (radius_nonneg _), mul_zero] at h
      exact hr.not_ge h
    · intro o
      by_contra! hfar
      have h := hz.1.2.2 o
      rw [hopfLaxCos_of_far hfar, mul_zero, mul_zero] at h
      exact hr.not_ge h
  · exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (radius_nonneg z.1) (hopfLaxCos_le_one _))
      (inv_nonneg.mpr hden.le)).trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hκ) (radius_nonneg z.1))

/-- Lemma 8.10 in the manuscript's transport–growth variables for each supplied optimal pair. -/
theorem sub_growth_monge_step (hτ : 0 < τ) (h3 : 3 * τ * powerE' α p M < 1)
    (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M)
    {T : X → X} {q : X → ℝ≥0}
    (hpair : IsOptimalMongePair μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q) :
    let ω := powerE' α p M
    ∀ᵐ x ∂μ.toHKMeasure.toFiniteMeasure.toMeasure,
      (q x : ℝ) ≤ (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ∧
      (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * hopfLaxCos (dist x (T x)) ≤ (1 - 3 * τ * ω)⁻¹ ∧
      (0 < q x → dist x (T x) < Real.pi / 2) := by
  have hω := powerE'_nonneg hα (fun i ↦ (hp i).le) (hℓ.le.trans hℓM)
  obtain ⟨hac, hB⟩ := powerGrowth_density_step m hα hp hτ (μ := μ) (ν := ν) hμ hstep hℓ hℓM hband
  obtain ⟨hin, hG1⟩ := powerGrowth_G1 m hα hp hμ (hband.mono fun _ hx ↦ hx.2) ν
  exact Sec7.shk_growth_monge_step hstep hτ hω h3 (powerGrowth_neverBot m hα hp) hin hG1 hpair
    (powerGrowth_plan_variation m hα hp hac (hB.mono fun _ hx ↦ hx.2) _)

end EVIPaper.Sec8

/-! ### Finite power moments and normalized restrictions (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2
open scoped ENNReal NNReal

/-- On a sigma-finite reference the domain is exactly absolute continuity and
membership of the density in Lᴾ when P>1 is an attained active top exponent.
The density is already in L¹ because the measure is finite. -/
theorem powerRelaxedEnergy_mem_dom_iff_memLp {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (m : Measure X) [SigmaFinite m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 ≤ p i) {P : ℝ} (hP : 1 < P) (hmax : ∀ i, p i ≤ P)
    (hatt : ∃ j, 0 < α j ∧ p j = P) (μ : HKMeasure X) :
    μ ∈ dom (powerRelaxedEnergy m hα hp) ↔
      (μ.toFiniteMeasure : Measure X) ≪ m ∧ MemLp (measureDensity μ m) (ENNReal.ofReal P) m := by
  obtain ⟨j, hj, hjP⟩ := hatt
  have ha : ∃ i, 0 < α i ∧ 1 < p i := ⟨j, hj, hjP.symm ▸ hP⟩
  rw [powerRelaxedEnergy_mem_dom_iff m hα hp ha, singularMass_zero_iff_ac]
  apply and_congr_right
  intro _
  let ρ := measureDensity μ m
  have hρ : Measurable ρ := measureDensity_measurable μ m
  have hpos (x) : 0 ≤ ρ x := measureDensity_nonneg μ m x
  have hPpos : 0 < P := zero_lt_one.trans hP
  have hLp : Integrable (fun x ↦ ρ x ^ P) m ↔ MemLp ρ (ENNReal.ofReal P) m := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _), ENNReal.toReal_ofReal hPpos.le] using
      (integrable_norm_rpow_iff hρ.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hPpos) ENNReal.ofReal_ne_top)
  have hpow (q : ℝ) : (∫⁻ x, ENNReal.ofReal (ρ x ^ q) ∂m) ≠ ⊤ ↔ Integrable (fun x ↦ ρ x ^ q) m :=
    lintegral_ofReal_ne_top_iff_integrable (hρ.pow_const q).aestronglyMeasurable
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (hpos x) q)
  constructor
  · intro hmom
    apply hLp.mp ((hpow P).mp ?_)
    have hm := hmom j
    rw [powerMoment_eq_mul m _ _ hj.le, hjP] at hm
    intro htop
    unfold ρ at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hj)] at hm
    exact hm rfl
  · intro hmem i
    have hr : Integrable ρ m := Measure.integrable_toReal_rnDeriv
    have hs := hr.add (hLp.mpr hmem)
    have hi : Integrable (fun x ↦ ρ x ^ p i) m := hs.mono'
      (hρ.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos x) _)]
        exact rpow_le_add (hpos x) (hp i) (hmax i))
    rw [powerMoment_eq_mul m _ _ (hα i)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hpow (p i)).mpr hi)

/-- For an absolutely continuous probability the normalized restriction has the
original density divided by the retained mass on the retained set. Its power
energy is the integral of the rescaled density's energy over that set. -/
theorem powerEnergy_normalizedRestrict_eq_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (m : Measure X) [SigmaFinite m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 ≤ p i) (hactive : ∃ i, 0 < α i ∧ 1 < p i)
    (ν : SHKMeasure X) (hν : (ν.toProbabilityMeasure : Measure X) ≪ m) {s : Set X}
    (hs : MeasurableSet s) (ht : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    let η := (ν.normalizedRestrict hs ht).toHKMeasure
    let b := ((ν.toProbabilityMeasure : Measure X) s).toReal
    (η.toFiniteMeasure : Measure X) ≪ m ∧
      measureDensity η m =ᵐ[m] s.indicator (fun x ↦ measureDensity ν.toHKMeasure m x / b) ∧
      powerRelaxedEnergy m hα hp η =
        (↑(∫⁻ x in s, ENNReal.ofReal (powerE α p (measureDensity ν.toHKMeasure m x / b)) ∂m) : EReal) := by
  intro η b
  let V : Measure X := ν.toProbabilityMeasure
  let c := (ν.toHKMeasure.toFiniteMeasure.restrict s).mass⁻¹
  have hc : (c : ℝ) = b⁻¹ := by
    rw [show (c : ℝ) = (((ν.toHKMeasure.toFiniteMeasure.restrict s).mass : ℝ))⁻¹ from NNReal.coe_inv _]
    congr 1
    change ((V.restrict s) univ).toReal = (V s).toReal
    rw [Measure.restrict_apply_univ]
  have hm : (η.toFiniteMeasure : Measure X) = c • V.restrict s := by
    exact congrArg FiniteMeasure.toMeasure (ν.normalizedRestrict_toFiniteMeasure hs ht)
  have hac : (η.toFiniteMeasure : Measure X) ≪ m := by
    rw [hm]; exact (Measure.restrict_le_self.absolutelyContinuous.trans hν).smul_left c
  have hd : measureDensity η m =ᵐ[m] s.indicator (fun x ↦ measureDensity ν.toHKMeasure m x / b) := by
    filter_upwards [Measure.rnDeriv_smul_left (V.restrict s) m c, Measure.rnDeriv_restrict V m hs] with x hx hy
    change (((η.toFiniteMeasure : Measure X).rnDeriv m x).toReal) = _
    rw [hm, hx, Pi.smul_apply, hy]
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, hc]
      change _ = (V.rnDeriv m x).toReal / b
      rw [div_eq_inv_mul]
    · simp [hxs]
  refine ⟨hac, hd, ?_⟩
  rw [powerRelaxedEnergy_eq_integral m hα hp hactive, ite_eq_left hac, ← lintegral_indicator hs]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hd] with x hx
  by_cases hxs : x ∈ s <;> simp [hx, hxs, powerE_zero hp]

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
  (m : Measure X) [SigmaFinite m] {α p : ι → ℝ}
  (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
  (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)

include hactive hmax

/-- Conditioning on a measurable set of positive mass multiplies the relaxed
power energy by at most the inverse retained mass raised to any common upper bound
P on the exponents. The inequality includes infinite input energy. -/
theorem powerEnergy_normalizedRestrict_le (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (ht : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    let a := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
    powerRelaxedEnergy m hα hp (ν.normalizedRestrict hs ht).toHKMeasure ≤
      (((1 - a) ^ (-P) : ℝ) : EReal) * powerRelaxedEnergy m hα hp ν.toHKMeasure := by
  intro a
  let raw := ν.toHKMeasure.toFiniteMeasure.restrict s
  have hm : (raw.mass : ℝ) = 1 - a := by
    change (((ν.toProbabilityMeasure : Measure X).restrict s) univ).toReal = 1 - _
    rw [Measure.restrict_apply_univ, ← compl_compl s, prob_compl_eq_one_sub hs.compl,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  have ha : a < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr ht
  have hpos : 0 < 1 - a := sub_pos.mpr ha
  have hscale : 1 ≤ ((raw.mass⁻¹ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_inv, hm]
    apply (le_inv_comm₀ zero_lt_one hpos).mpr
    rw [inv_one]
    exact sub_le_self 1 ENNReal.toReal_nonneg
  have hn : (ν.normalizedRestrict hs ht).toHKMeasure = ⟨raw.mass⁻¹ • raw⟩ :=
    HKMeasure.equiv.injective (ν.normalizedRestrict_toFiniteMeasure hs ht)
  have hbound := powerRelaxedEnergy_smul_le m hα hp hactive hmax (⟨raw⟩ : HKMeasure X) raw.mass⁻¹ hscale
  rw [NNReal.coe_inv, hm, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le] at hbound
  have hslope : ((0 : ℝ) : EReal) ≤ slopeZero (powerE α p) :=
    le_iInf fun c ↦ EReal.coe_nonneg.mpr (div_nonneg (powerE_nonneg hα c.2.le) c.2.le)
  have hcut : powerRelaxedEnergy m hα hp ⟨raw⟩ ≤ powerRelaxedEnergy m hα hp ν.toHKMeasure := by
    simpa only [powerRelaxedEnergy, neg_zero, max_self, zero_mul, EReal.coe_zero, add_zero] using
      relaxedEnergy_restrict_le (isEnergyDensity_powerE hα hp) m ν.toHKMeasure hs hslope
  rw [hn]
  exact hbound.trans (mul_le_mul_of_nonneg_left hcut
    (EReal.coe_nonneg.mpr (Real.rpow_nonneg hpos.le _)))

/-- The printed truncation chain and increment bound for a finite-energy
probability when the discarded mass is at most one half. -/
theorem sub_eq_cut_measure (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (hhalf : ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal ≤ 1 / 2)
    (hν : ν.toHKMeasure ∈ dom (powerRelaxedEnergy m hα hp)) :
    let a := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
    let ht : (ν.toProbabilityMeasure : Measure X) sᶜ < 1 :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp
        (by rw [ENNReal.toReal_one]; linarith only [hhalf])
    let η := (ν.normalizedRestrict hs ht).toHKMeasure
    let E := (powerRelaxedEnergy m hα hp ν.toHKMeasure).toReal
    let E' := (powerRelaxedEnergy m hα hp η).toReal
    η ∈ dom (powerRelaxedEnergy m hα hp) ∧
      E' ≤ (1 - a) ^ (-P) * E ∧
      (1 - a) ^ (-P) * E ≤ (1 + 2 * (2 ^ P - 1) * a) * E ∧
      (1 + 2 * (2 ^ P - 1) * a) * E ≤ 2 ^ P * E ∧ E' - E ≤ 2 ^ (P + 1) * a * E := by
  intro a ht η E E'
  have hin := powerRelaxedEnergy_nonneg m hα hp ν.toHKMeasure
  have hval : powerRelaxedEnergy m hα hp ν.toHKMeasure = (E : EReal) :=
    (EReal.coe_toReal hν.ne ((by simp : (⊥ : EReal) < 0).trans_le hin).ne').symm
  have he := powerEnergy_normalizedRestrict_le m hα hp hactive hmax ν hs ht
  change powerRelaxedEnergy m hα hp η ≤ _ at he
  rw [hval, ← EReal.coe_mul] at he
  have hη : η ∈ dom (powerRelaxedEnergy m hα hp) := he.trans_lt (EReal.coe_lt_top _)
  have hnη := powerRelaxedEnergy_nonneg m hα hp η
  have hreal : E' ≤ (1 - a) ^ (-P) * E := by
    have hvalue : powerRelaxedEnergy m hα hp η = (E' : EReal) :=
      (EReal.coe_toReal hη.ne ((by simp : (⊥ : EReal) < 0).trans_le hnη).ne').symm
    rw [hvalue] at he
    exact EReal.coe_le_coe_iff.mp he
  obtain ⟨i, _, hi⟩ := hactive
  have hP := hi.le.trans (hmax i)
  have hE : 0 ≤ E := EReal.toReal_nonneg hin
  have hrest := sub_eq_cut hP ENNReal.toReal_nonneg hhalf hE hreal
  exact ⟨hη, hreal, mul_le_mul_of_nonneg_right (cut_factor_le hP ENNReal.toReal_nonneg hhalf) hE,
    hrest.2.1, hrest.2.2⟩

end EVIPaper.Sec8

/-! ### Exact power-energy minimisers on unbounded spaces (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2
open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] (m : Measure X) [SigmaFinite m]
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
  (hactive : ∃ i, 0 < α i ∧ 1 < p i)

local notation "ℰ" => (powerRelaxedEnergy m hα hp ∘ SHKMeasure.toHKMeasure (X := X))

include hactive

/-- A finite-energy probability has strictly positive power energy when a superlinear
term has positive coefficient. Its density has integral one on the reference. -/
theorem powerRelaxedEnergy_pos_probability (ν : SHKMeasure X) (hν : ν ∈ dom ℰ) :
    0 < (ℰ ν).toReal := by
  obtain ⟨hs, hfin⟩ := (powerRelaxedEnergy_mem_dom_iff m hα hp hactive ν.toHKMeasure).mp hν
  obtain ⟨i, hi, hpi⟩ := hactive
  have hac := (singularMass_zero_iff_ac m ν.toHKMeasure).mp hs
  have hmass : ∫ x, measureDensity ν.toHKMeasure m x ∂m = 1 := by
    rw [show (∫ x, measureDensity ν.toHKMeasure m x ∂m) =
      ν.toHKMeasure.toFiniteMeasure.toMeasure.real univ from Measure.integral_toReal_rnDeriv hac]
    change (ν.toProbabilityMeasure : Measure X).real univ = 1
    simp
  have hi_pos : 0 < powerMoment m (α i) (p i) ν.toHKMeasure := by
    rw [powerMoment_eq_mul m _ _ hi.le]
    apply ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hi)
    intro hzero
    have hae := (lintegral_eq_zero_iff
      (((measureDensity_measurable ν.toHKMeasure m).pow_const (p i)).ennreal_ofReal)).mp hzero
    have hρ : measureDensity ν.toHKMeasure m =ᵐ[m] 0 := by
      filter_upwards [hae] with x hx
      apply le_antisymm _ (measureDensity_nonneg ν.toHKMeasure m x)
      apply le_of_not_gt
      intro hxpos
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxpos (p i))).ne' hx
    rw [integral_congr_ae hρ] at hmass
    simp only [Pi.zero_apply, integral_zero] at hmass
    exact zero_ne_one hmass
  have hsum := hi_pos.trans_le (Finset.single_le_sum (f := fun j ↦
    powerMoment m (α j) (p j) ν.toHKMeasure) (fun _ _ ↦ bot_le) (Finset.mem_univ i))
  change 0 < (powerRelaxedEnergy m hα hp ν.toHKMeasure).toReal
  rw [powerRelaxedEnergy_eq m hα hp ⟨i, hi, hpi⟩, ite_eq_left hs, EReal.toReal_coe_ennreal]
  exact ENNReal.toReal_pos hsum.ne' (ENNReal.sum_ne_top.mpr fun j _ ↦ hfin j)

variable [MetricSpace X] [BorelSpace X] [ProperSpace X] [SecondCountableTopology X]
  {P : ℝ} (hmax : ∀ i, p i ≤ P)

include hmax

/-- The ball tail of a finite-energy approximate minimiser is controlled by the source
tail and the error in minimality, including equality in the step restriction. -/
private theorem sub_resolvent_ballTail (o : X) (r : ℝ) (μ ν : SHKMeasure X)
    (hμ : μ ∈ dom ℰ) (hν : ν ∈ dom ℰ) {τ δ : ℝ} (hτ : 0 < τ)
    (hstep : 2 ^ (P + 6) * τ * (ℰ μ).toReal ≤ 1) (hδ : 0 ≤ δ) (hδc : δ ≤ (ℰ μ).toReal)
    (hnear : ∀ w ∈ dom ℰ, dist μ ν ^ 2 / (2 * τ) + (ℰ ν).toReal ≤
      dist μ w ^ 2 / (2 * τ) + (ℰ w).toReal + δ)
    (hε : HKMeasure.ballTail o r μ.toHKMeasure ≤ 1 / 256) :
    HKMeasure.ballTail o (r + Real.pi / 2) ν.toHKMeasure ≤
      16 * HKMeasure.ballTail o r μ.toHKMeasure + 16 / 3 * (τ * δ) := by
  let K := Metric.ball o (r + Real.pi / 2)
  let a := HKMeasure.ballTail o (r + Real.pi / 2) ν.toHKMeasure
  let ε := HKMeasure.ballTail o r μ.toHKMeasure
  let I := Real.cos (dist μ ν)
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hε₀ : 0 ≤ ε := ENNReal.toReal_nonneg
  have hP : 1 ≤ P := (hp hactive.choose).trans (hmax _)
  have hc : 0 ≤ (ℰ μ).toReal := EReal.toReal_nonneg (powerRelaxedEnergy_nonneg m hα hp _)
  have hE : 0 ≤ (ℰ ν).toReal := EReal.toReal_nonneg (powerRelaxedEnergy_nonneg m hα hp _)
  obtain ⟨hτc, hτβ⟩ := sub_resolvent_step hP hτ hc hstep
  obtain ⟨hE₂, hd⟩ := sub_resolvent_bounds hτ (sq_nonneg (dist μ ν)) hE hδc
    (by simpa using hnear μ hμ)
  have hI : 7 / 8 ≤ I := sub_resolvent_I hd hτc
  by_cases hcase : a * I < 2 * Real.sqrt (a * ε)
  · exact sub_resolvent_tight hτ hε₀ hδ (Or.inr (Or.inl (sub_resolvent_caseA ha hε₀ hI hcase)))
  have ht : (ν.toProbabilityMeasure : Measure X) Kᶜ < 1 :=
    Sec7.SharpFarCut.ballTail_lt_one_of_dist_sq_lt o r μ ν (hε.trans_lt (by norm_num))
      (hd.trans_lt (by rw [mul_assoc]; linarith only [hτc]))
  have ha₁ : a < 1 := by
    change ((ν.toProbabilityMeasure : Measure X) Kᶜ).toReal < 1
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr ht
  let ν' := ν.normalizedRestrict (s := K) measurableSet_ball ht
  have hfar := Sec7.SharpFarCut.shk_farcut_preimage_ball LipschitzWith.id o r μ ν ht
  have hhalf : a ≤ 1 / 2 :=
    (sub_resolvent_a_le hI ha ha₁ hε hfar.1 (Real.cos_le_one _)).2.trans (by norm_num)
  have hcut := sub_eq_cut_measure m hα hp hactive hmax ν (s := K) measurableSet_ball hhalf hν
  have hcost := sub_resolvent_beta hP ha hhalf hE hE₂ hcut.2.1
  have hgain : dist μ ν' ^ 2 / 2 ≤ dist μ ν ^ 2 / 2 - (a * I / 2 - Real.sqrt (a * ε)) :=
    (hfar.2 (le_of_not_gt hcase)).1
  exact (sub_resolvent_caseB hτ ha hε₀ hI hτβ (by linarith only [hgain]) hcost
    (hnear ν' hcut.1)).2.2

variable (hball : ∀ (x : X) (R : ℝ), m (Metric.closedBall x R) ≠ ⊤)

include hball

/-- Attainment in Theorem 8.9 (`sub:resolvent`) for probability measures on a proper
base and a sigma-finite reference finite on closed balls. -/
theorem sub_resolvent_minimiser_measure (μ : SHKMeasure X) (hμ : μ ∈ dom ℰ) {τ : ℝ}
    (hτ : 0 < τ) (hstep : 2 ^ (P + 6) * τ * (ℰ μ).toReal ≤ 1) :
    ∃ ν, IsMMStep ℰ τ μ ν := by
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  let c := (ℰ μ).toReal
  have hc : 0 < c := powerRelaxedEnergy_pos_probability m hα hp hactive μ hμ
  let δ (j : ℕ) := min c (1 / ((j : ℝ) + 1))
  have hδ (j : ℕ) : 0 < δ j := lt_min hc (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hδ j).le) (fun j ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlsc : LowerSemicontinuous ℰ :=
    (lowerSemicontinuous_powerRelaxedEnergy_ball m hball hα hp).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  refine Sec6.exists_mmStep_of_precompact_approx hτ hlsc hμ 0
    (fun ν ↦ powerRelaxedEnergy_nonneg m hα hp ν.toHKMeasure) hδ hδlim ?_
  intro v hv hnear
  apply SHKMeasure.exists_subseq_of_ballTail o v
  intro η hη
  have hsmall : 0 < min (1 / 256 : ℝ) (η / 32) := lt_min (by norm_num) (by positivity)
  obtain ⟨r, hr⟩ := ((HKMeasure.tendsto_ballTail o μ.toHKMeasure).eventually
    (gt_mem_nhds hsmall)).exists
  obtain ⟨hε, hεη⟩ := le_min_iff.mp hr.le
  refine ⟨r + Real.pi / 2, ?_⟩
  have herr : Tendsto (fun j ↦ 16 / 3 * (τ * δ j)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hδlim.const_mul τ).const_mul (16 / 3 : ℝ)
  filter_upwards [herr.eventually (gt_mem_nhds (half_pos hη))] with j hj
  have htail := sub_resolvent_ballTail m hα hp hactive hmax o r μ (v j) hμ (hv j) hτ hstep
    (hδ j).le (min_le_left _ _) (hnear j) hε
  linarith only [htail, hεη, hj]

/-- Every point of a sublevel satisfying the printed step bound admits an infinite
exact scheme. In particular any previously chosen minimisers can be continued. -/
theorem sub_resolvent_scheme_measure {c τ : ℝ} (hτ : 0 < τ)
    (hstep : 2 ^ (P + 6) * τ * c ≤ 1) {μ : SHKMeasure X} (hμ : μ ∈ sublevel ℰ c) :
    ∃ U : ℕ → SHKMeasure X, U 0 = μ ∧ IsMMScheme ℰ τ U := by
  have hbot : NeverBot ℰ := fun ν ↦
    ((by simp : (⊥ : EReal) < 0).trans_le (powerRelaxedEnergy_nonneg m hα hp ν.toHKMeasure)).ne'
  refine sub_exists_scheme hτ (fun y hy ↦ ?_) hμ
  apply sub_resolvent_minimiser_measure m hα hp hactive hmax hball y (sublevel_subset_dom ℰ c hy) hτ
  exact (mul_le_mul_of_nonneg_left (Sec6.toReal_le_of_le_coe (φ := ℰ) hbot hy)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hτ.le)).trans hstep

/-- Every finite sequence of previously chosen exact minimisers extends to an infinite
scheme with the same nodes through the last prescribed index. -/
theorem sub_resolvent_extend_measure {c τ : ℝ} (hτ : 0 < τ)
    (hstep : 2 ^ (P + 6) * τ * c ≤ 1) (N : ℕ) (v : ℕ → SHKMeasure X)
    (h₀ : v 0 ∈ sublevel ℰ c) (hv : ∀ n < N, IsMMStep ℰ τ (v n) (v (n + 1))) :
    ∃ U : ℕ → SHKMeasure X, (∀ n ≤ N, U n = v n) ∧ IsMMScheme ℰ τ U := by
  have hsub (n : ℕ) (hn : n ≤ N) : v n ∈ sublevel ℰ c := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact ((hv n hn).energy_le hτ).trans (ih (Nat.le_of_succ_le hn))
  obtain ⟨tail, hjoin, htail⟩ := sub_resolvent_scheme_measure m hα hp hactive hmax hball hτ
    hstep (hsub N le_rfl)
  let U (n : ℕ) := if n ≤ N then v n else tail (n - N)
  have hbefore (n : ℕ) (hn : n ≤ N) : U n = v n := by simp [U, hn]
  have hafter (n : ℕ) (hn : N ≤ n) : U n = tail (n - N) := by
    rcases hn.eq_or_lt with rfl | h
    · simpa [U] using hjoin.symm
    · simp [U, h.not_ge]
  refine ⟨U, hbefore, ⟨?_, ?_⟩⟩
  · rw [hbefore 0 (Nat.zero_le _)]
    exact sublevel_subset_dom ℰ c h₀
  · intro n
    by_cases hn : n < N
    · rw [hbefore n hn.le, hbefore (n + 1) hn]
      exact hv n hn
    · have hN := le_of_not_gt hn
      rw [hafter n hN, hafter (n + 1) (hN.trans (Nat.le_succ n)),
        show n + 1 - N = n - N + 1 by omega]
      exact htail.step _

/-- Theorem 8.9 (`sub:resolvent`) for the actual spherical power energy. It is positive at
each finite-energy probability. The step functional attains its minimum under the weak
step-size bound, every minimiser decreases the energy, and an exact scheme exists. -/
theorem sub_resolvent_measure (μ : SHKMeasure X) (hμ : μ ∈ dom ℰ) {τ : ℝ} (hτ : 0 < τ)
    (hstep : 2 ^ (P + 6) * τ * (ℰ μ).toReal ≤ 1) :
    0 < (ℰ μ).toReal ∧ (∃ ν, IsMMStep ℰ τ μ ν) ∧
      (∀ ν, IsMMStep ℰ τ μ ν → ℰ ν ≤ ((ℰ μ).toReal : EReal)) ∧
      ∃ U : ℕ → SHKMeasure X, U 0 = μ ∧ IsMMScheme ℰ τ U := by
  have hval := EReal.coe_toReal (show ℰ μ ≠ ⊤ from hμ.ne)
    ((by simp : (⊥ : EReal) < 0).trans_le (powerRelaxedEnergy_nonneg m hα hp μ.toHKMeasure)).ne'
  exact ⟨powerRelaxedEnergy_pos_probability m hα hp hactive μ hμ,
    sub_resolvent_minimiser_measure m hα hp hactive hmax hball μ hμ hτ hstep,
    fun _ hν ↦ (hν.energy_le hτ).trans hval.ge,
    sub_resolvent_scheme_measure m hα hp hactive hmax hball hτ hstep hval.ge⟩

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2

/-- Theorem 8.9 on a closed Euclidean subdomain with its induced Lebesgue reference.
Closedness suffices for this attainment and continuation result. -/
theorem sub_resolvent_measure_subdomain {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} (hΩ : IsClosed Ω)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    (hactive : ∃ i, 0 < α i ∧ 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (μ : SHKMeasure Ω) {τ : ℝ} (hτ : 0 < τ) :
    letI := ProperSpace.of_isClosed hΩ
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ : SHKMeasure Ω → EReal := powerRelaxedEnergy (m.comap Subtype.val) hα hp ∘
      SHKMeasure.toHKMeasure
    μ ∈ dom φ → 2 ^ (P + 6) * τ * (φ μ).toReal ≤ 1 →
      0 < (φ μ).toReal ∧ (∃ ν, IsMMStep φ τ μ ν) ∧
        (∀ ν, IsMMStep φ τ μ ν → φ ν ≤ ((φ μ).toReal : EReal)) ∧
        ∃ U : ℕ → SHKMeasure Ω, U 0 = μ ∧ IsMMScheme φ τ U := by
  let _ := ProperSpace.of_isClosed hΩ
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro φ hμ hstep
  exact sub_resolvent_measure _ hα hp hactive hmax (subdomainReference_closedBall_ne_top m hΩ)
    μ hμ hτ hstep

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2 Sec6

/-- codex. The power-energy trajectories on a closed subdomain give the ambient sublevel
flow field on probabilities carried by it, including the initial value at time zero. -/
theorem prelim_normalise_power_sublevel_flow {X ι : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Fintype ι]
    (m : Measure X) [SigmaFinite m] {s : Set X} [hs : IsClosed s] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) (lamc : ℝ → ℝ) (S : ℝ → SHKMeasure s → SHKMeasure s) :
    letI := sigmaFinite_subdomainReference hs.measurableSet m
    let φ := fun ν : SHKMeasure X ↦ powerRelaxedEnergy m hα hp ν.toHKMeasure
    let ψ := fun ν : SHKMeasure s ↦ powerRelaxedEnergy (m.comap Subtype.val) hα hp ν.toHKMeasure
    let A := {ν : SHKMeasure X | (ν.toProbabilityMeasure : Measure X) sᶜ = 0}
    (∀ ν ∈ dom ψ, S 0 ν = ν ∧ IsSublevelSolution ψ lamc (fun t ↦ S t ν)) →
      ∀ ν ∈ A ∩ dom φ, extendFlow SHKMeasure.extend S 0 ν = ν ∧
        IsSublevelSolution (restrictTo φ A) lamc (fun t ↦ extendFlow SHKMeasure.extend S t ν) := by
  let _ := sigmaFinite_subdomainReference hs.measurableSet m
  intro φ ψ A h
  have he : ψ = φ ∘ SHKMeasure.extend := funext fun ν ↦
    (relaxedEnergy_extend m (isEnergyDensity_powerE hα hp) hs.measurableSet ν.toHKMeasure
      (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top)).symm
  have hA : A = range (SHKMeasure.extend (s := s)) := (SHKMeasure.range_extend hs.measurableSet).symm
  rw [hA]
  exact sublevelFlow_extendFlow (SHKMeasure.isometry_extend hs.measurableSet) (he ▸ h)

end EVIPaper.Sec8

/-! codex. Discrete form of the cutoff estimate used in sub:eq-tight. -/
namespace EVIPaper.Sec8

open MeasureTheory Set PhysicalCone LogEntropyTransport EVIPaper.Sec2
open scoped NNReal ENNReal

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] (m : Measure X) [IsFiniteMeasure m]
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)

/-- The probability cutoff iteration for a power scheme started in a positive density band,
with ω given by the derivative of the power density at the upper bound. -/
theorem sub_scheme_cutoff_le {U : ℕ → SHKMeasure X} {τ T ℓ M : ℝ} {n : ℕ}
    (hU : IsMMScheme (powerGrowthEnergy m hα hp) τ U) (hτ : 0 < τ)
    (hsmall : 21 * τ * powerE' α p M ≤ 1) (hn : (n : ℝ) * τ ≤ T)
    (h₀ : (U 0).toHKMeasure.toFiniteMeasure.toMeasure ≪ m) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity (U 0).toHKMeasure m x ∧
      measureDensity (U 0).toHKMeasure m x ≤ M)
    {f : X → ℝ} {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1) :
    let ω := powerE' α p M
    (∫ x, f x ∂((U n).toProbabilityMeasure : Measure X)) ≤
      Sec7.shkTightK ω T * (∫ x, f x ∂((U 0).toProbabilityMeasure : Measure X)) +
        Real.pi / 2 * A * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) := by
  intro ω
  have hω : 0 ≤ ω := powerE'_nonneg hα (fun i ↦ (hp i).le) (hℓ.le.trans hℓM)
  have h3 : 3 * τ * ω < 1 := by dsimp only [ω]; linarith
  have hnodes (j : ℕ) : (U j).toHKMeasure.toFiniteMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity (U j).toHKMeasure m x ∧
        measureDensity (U j).toHKMeasure m x ≤ M := by
    induction j with
    | zero => exact ⟨h₀, hband⟩
    | succ j ih => exact powerGrowth_density_step m hα hp hτ ih.1 (hU.step j) hℓ hℓM ih.2
  apply Sec7.shk_scheme_cutoff_of_onestep hτ hω hsmall hn (fun x ↦ (hf x).1)
  · intro j _
    obtain ⟨P, hP, ho⟩ :=
      exists_sphericalPlan_attaining_hkCostInf (U j).toHKMeasure (U (j + 1)).toHKMeasure
    have hopt := hP.1.halfCost_eq_of_optimal ho
    obtain ⟨_, _, _, _, hg⟩ := sub_growth_optimal_plan m hα hp hτ h3 (hnodes j).1 (hU.step j)
      hℓ hℓM (hnodes j).2 hP.1 hopt
    exact Sec6.shk_eq_onestep_plan hP.1 hopt (inv_pos.mpr (sub_pos.mpr h3)).le
      (hg.mono fun z hz ↦ ⟨hz.2.1, fun hr ↦ (hz.1 hr).2.1⟩) hA hf
  · have hbot : NeverBot (powerGrowthEnergy m hα hp) :=
      fun μ ↦ (EReal.bot_lt_zero.trans_le
        (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) μ.toHKMeasure)).ne'
    have hgap := (powerGrowth_G1 m hα hp h₀ (hband.mono fun _ hx ↦ hx.2) (U n)).2
    exact (hU.sum_dist_sq_le hτ hbot n).trans (mul_le_mul_of_nonneg_left hgap (by positivity))

end EVIPaper.Sec8

/-!
# Compact power flows and the tail estimate (sub:eq-tight)

The density-capped recovery sequence stays at the common energy level `E′(M)`.
Contraction on that sublevel preserves the cutoff estimate in the limit.

Author: codex
-/


namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2 Sec5
open scoped NNReal ENNReal BoundedContinuousFunction

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]
  (m : Measure X) [IsFiniteMeasure m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)

/-- The uniform energy level of every probability with the given density cap in (sub:eq-Mbound). -/
theorem powerGrowth_energy_le_of_cap {ν : SHKMeasure X} {M : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m)
    (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M) :
    powerGrowthEnergy m hα hp ν ≤ (powerE' α p M : EReal) := by
  rw [powerGrowth_energy_eq_integral m hα hp hac hM]
  apply EReal.coe_le_coe_iff.mpr
  apply sub_eq_Mbound hα (fun i ↦ (hp i).le) (ae_of_all _ (measureDensity_nonneg ν.toHKMeasure m))
    hM Measure.integrable_toReal_rnDeriv
  exact probability_density_integral m hac

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompactSpace X]
  [GeodesicSpace (SHKMeasure X)] {lamc g : ℝ → ℝ} {S : ℝ → SHKMeasure X → SHKMeasure X}
  (hSL : SL (powerGrowthEnergy m hα hp) lamc g)
  (hS : ∀ x ∈ dom (powerGrowthEnergy m hα hp), S 0 x = x ∧
    IsSublevelSolution (powerGrowthEnergy m hα hp) lamc (fun t ↦ S t x))
  (hsemi : ∀ x ∈ dom (powerGrowthEnergy m hα hp), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    S (t + s) x = S t (S s x))

include hSL hS hsemi

/-- Cutoff integrals along the compact sublevel flow from a positive bounded density. -/
theorem sub_flow_cutoff_of_density_band {ν : SHKMeasure X} {ℓ M T t : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ M)
    (f : X →ᵇ ℝ) {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1)
    (ht : t ∈ Icc 0 T) :
    let ω := powerE' α p M
    (∫ x, f x ∂(S t ν).toProbabilityMeasure) ≤
      Sec7.shkTightK ω T * (∫ x, f x ∂ν.toProbabilityMeasure) +
        Real.pi / 2 * A * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) := by
  intro ω
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hν := (powerGrowth_G1 m hα hp hac (hband.mono fun _ hx ↦ hx.2) ν).1
  have hω : 0 ≤ ω := powerE'_nonneg hα (fun i ↦ (hp i).le) (hℓ.le.trans hℓM)
  have hden : 0 < 21 * ω + 1 := by positivity
  let J (μ : SHKMeasure X) := ∫ x, f x ∂μ.toProbabilityMeasure
  have hJ : Continuous J := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    SHKMeasure.continuous_toProbabilityMeasure
  apply sublevel_mem_closed_of_scheme_nodes (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE)
    hSL (fun μ ↦ powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) μ.toHKMeasure) hS hsemi hν
    (fun τ hτ ↦ cp_scheme_shk m hE hτ ν hν) (one_div_pos.mpr hden)
    (C := {μ | J μ ≤ _}) (isClosed_le hJ continuous_const) _ ht
  intro τ hτ hc U hU₀ hU n hn
  have hsmall : 21 * τ * ω ≤ 1 := by nlinarith only [(le_div_iff₀ hden).mp hc, hτ.le]
  have h := sub_scheme_cutoff_le m hα hp hU hτ hsmall hn (by rw [hU₀]; exact hac)
    hℓ hℓM (by simpa only [hU₀] using hband) hA hf
  rw [hU₀] at h
  exact h

/-- Capped recovery and contraction on its common energy level extend the same cutoff
bound to initial probability densities bounded above by `M`. -/
theorem sub_flow_cutoff_le [m.IsOpenPosMeasure] {ν : SHKMeasure X} {M T t : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m) (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M)
    (f : X →ᵇ ℝ) {A : ℝ≥0} (hA : LipschitzWith A f) (hf : ∀ x, f x ∈ Icc 0 1)
    (ht : t ∈ Icc 0 T) :
    let ω := powerE' α p M
    (∫ x, f x ∂(S t ν).toProbabilityMeasure) ≤
      Sec7.shkTightK ω T * (∫ x, f x ∂ν.toProbabilityMeasure) +
        Real.pi / 2 * A * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) := by
  intro ω
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  let φ := powerGrowthEnergy m hα hp
  let : Nonempty X := nonempty_of_isProbabilityMeasure (ν.toProbabilityMeasure : Measure X)
  have hm : m univ ≠ 0 := isOpen_univ.measure_ne_zero m univ_nonempty
  have hMpos : 0 < M := (show 0 < (referenceProbabilityDensity m : ℝ) from
    referenceProbabilityDensity_pos m hm).trans_le
    (referenceProbabilityDensity_le_of_density_bound m ν hac hM)
  obtain ⟨z, hz, hlim, _⟩ := cp_recovery_shk_density_cap m hE ν hac hM
  have hband (n : ℕ) : (z n).toProbabilityMeasure.toMeasure ≪ m ∧ ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ M ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity (z n).toHKMeasure m x ∧ measureDensity (z n).toHKMeasure m x ≤ M := by
    obtain ⟨j, hj⟩ := (hz n).1
    refine ⟨hj.1, min (1 / ((j : ℝ) + 2)) M, lt_min (by positivity) hMpos, min_le_right _ _, ?_⟩
    exact (hj.2.and (hz n).2.2).mono fun _ hx ↦ ⟨(min_le_left _ _).trans hx.1.1, hx.2⟩
  have hlev := powerGrowth_energy_le_of_cap m hα hp hac hM
  have hlevz (n : ℕ) := powerGrowth_energy_le_of_cap m hα hp (hband n).1 (hz n).2.2
  have hν := hS ν (sublevel_subset_dom φ ω hlev)
  have hzn (n : ℕ) := hS (z n) (sublevel_subset_dom φ ω (hlevz n))
  have hbot : NeverBot φ := fun μ ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) μ.toHKMeasure)).ne'
  have hdist (n : ℕ) : dist (S t (z n)) (S t ν) ≤ Real.exp (-lamc ω * t) * dist (z n) ν := by
    have hd := IsSublevelSolution.dist_le hbot (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE)
      (hzn n).2 hν.2 (c := ω) (by simpa only [(hzn n).1] using hlevz n)
      (by simpa only [hν.1] using hlev) (le_refl 0) ht.1
    simpa only [sub_zero, (hzn n).1, hν.1] using hd
  have hSlim : Tendsto (fun n ↦ S t (z n)) atTop (𝓝 (S t ν)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg) hdist
    simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hlim).const_mul (Real.exp (-lamc ω * t))
  let J (μ : SHKMeasure X) := ∫ x, f x ∂μ.toProbabilityMeasure
  have hJ : Continuous J := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    SHKMeasure.continuous_toProbabilityMeasure
  apply le_of_tendsto_of_tendsto' ((hJ.tendsto _).comp hSlim)
    ((((hJ.tendsto _).comp hlim).const_mul (Sec7.shkTightK ω T)).add_const _)
  intro n
  obtain ⟨hacn, ℓ, hℓ, hℓM, hb⟩ := hband n
  exact sub_flow_cutoff_of_density_band m hα hp hSL hS hsemi hacn hℓ hℓM hb f hA hf ht

/-- The uniform in time tail (sub:eq-tight) for any 1-Lipschitz height on the compact base.
The height may be distance to an external ambient center. -/
theorem sub_eq_tight [m.IsOpenPosMeasure] {ν : SHKMeasure X} {M T t R₀ ρ : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m) (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M)
    {height : X → ℝ} (hh : LipschitzWith 1 height) (hρ : 0 < ρ) (hR : 2 * R₀ ≤ ρ)
    (hinner : ∀ᵐ x ∂ν.toProbabilityMeasure.toMeasure, height x ≤ R₀) (ht : t ∈ Icc 0 T) :
    let ω := powerE' α p M
    (S t ν).toProbabilityMeasure.toMeasure.real {x | ρ ≤ height x} ≤
      Real.pi * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ := by
  intro ω
  have H := sub_flow_cutoff_le m hα hp hSL hS hsemi hac hM (radialTailCutoffBCF hρ hh)
    (radialTailCutoff_lipschitzWith hρ hh) (fun x ↦ ⟨radialTailCutoff_nonneg _ _ x,
      radialTailCutoff_le_one _ _ x⟩) ht
  simp only [radialTailCutoffBCF_apply, Real.coe_toNNReal (2 / ρ) (by positivity),
    integral_radialTailCutoff_eq_zero_of_ae ν.toProbabilityMeasure.toMeasure hρ
      (hinner.mono fun _ hx ↦ hx.trans (by linarith)), mul_zero, zero_add] at H
  apply (real_outerMass_le_integral_radialTailCutoff (S t ν).toProbabilityMeasure.toMeasure hρ hh).trans
  apply H.trans
  change Real.pi / 2 * (2 / ρ) * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) ≤ _
  exact le_of_eq (by ring)

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Sec2 Sec5

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {α p : ι → ℝ} {P : ℝ}

/-- The compact power sublevel semigroup, its identification by uniqueness, and the printed
supremum bound for the complement of an open ambient ball. -/
structure CompactPowerTightFlow (K : Set V) [CompactSpace K] (m : Measure K) [IsFiniteMeasure m]
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (P : ℝ) (S : ℝ → SHKMeasure K → SHKMeasure K) : Prop where
  solution : ∀ x ∈ dom (powerGrowthEnergy m hα hp), S 0 x = x ∧
    IsSublevelSolution (powerGrowthEnergy m hα hp) (powerLam P) (fun t ↦ S t x)
  contraction : ∀ c : ℝ, ∀ x ∈ sublevel (powerGrowthEnergy m hα hp) c,
    ∀ y ∈ sublevel (powerGrowthEnergy m hα hp) c, ∀ t : ℝ, 0 ≤ t →
      dist (S t x) (S t y) ≤ Real.exp (-powerLam P c * t) * dist x y
  semigroup : ∀ x ∈ dom (powerGrowthEnergy m hα hp), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    S (t + s) x = S t (S s x)
  unique : ∀ S' : ℝ → SHKMeasure K → SHKMeasure K,
    (∀ x ∈ dom (powerGrowthEnergy m hα hp), S' 0 x = x ∧
      IsSublevelSolution (powerGrowthEnergy m hα hp) (powerLam P) (fun t ↦ S' t x)) →
    ∀ x ∈ dom (powerGrowthEnergy m hα hp), ∀ t : ℝ, 0 ≤ t → S' t x = S t x
  tail : ∀ (ν : SHKMeasure K) (M : ℝ), ν.toProbabilityMeasure.toMeasure ≪ m →
    (∀ᵐ z ∂m, measureDensity ν.toHKMeasure m z ≤ M) → ∀ R₀ : ℝ,
    ν.toProbabilityMeasure.toMeasure.support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀ →
    ∀ T : ℝ, 0 ≤ T → ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
      let ω := powerE' α p M
      sSup ((fun t ↦ (S t ν).toProbabilityMeasure.toMeasure.real ((Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ)) ''
        Icc 0 T) ≤ Real.pi * Sec7.shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ

private theorem powerSL_of_subsingleton {Y : Type*} [MetricSpace Y] [Subsingleton Y]
    {φ : Y → EReal} (hb : NeverBot φ) {P : ℝ} (hP : 0 ≤ P) :
    SL φ (powerLam P) (powerG P) := by
  have hp2 : 0 ≤ P * 2 ^ (P + 1) := by positivity
  refine ⟨fun c ↦ neg_nonpos.mpr (mul_nonneg hp2 (le_max_right _ _)),
    fun a b hab ↦ neg_le_neg (mul_le_mul_of_nonneg_left (max_le_max hab (le_refl (0 : ℝ))) hp2),
    fun a b hab ↦ max_le_max (mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg (by norm_num) _)) hab,
    fun c ↦ le_max_right _ _, ?_, ?_⟩
  · intro c γ _ h₀ _ t _
    rw [Subsingleton.elim (γ t) (γ 0)]
    exact sublevel_mono φ (le_max_right _ _) h₀
  · intro c γ _ _ _ s _ t _ hs _ θ _
    have hsame (r : ℝ) : γ r = γ s := Subsingleton.elim _ _
    rw [hsame ((1 - θ) * s + θ * t), hsame t, hsame 0, hsame 1, dist_self]
    rw [show (1 - θ) * (φ (γ s)).toReal + θ * (φ (γ s)).toReal -
      powerLam P c / 2 * θ * (1 - θ) * (t - s) ^ 2 * 0 ^ 2 = (φ (γ s)).toReal by ring,
      coe_toReal_of_mem_dom hb hs]

/-- The power sublevel hypothesis on every inhabited closed Euclidean subdomain includes
zero-dimensional ambient spaces, whose probability space is a singleton. -/
theorem sub_powerSL_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} [Nonempty Ω]
    (hΩ : IsClosed Ω) (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hactive : ∃ i, 0 < α i) (hP : ∀ i, p i ≤ P) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    SL (fun ν : SHKMeasure Ω ↦ powerRelaxedEnergy (m.comap Subtype.val) hα (fun i ↦ (hp i).le)
      ν.toHKMeasure) (powerLam P) (powerG P) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  by_cases hd : 1 ≤ Module.finrank ℝ V
  · exact (powerSphere_subdomain m hΩ hd hα (fun i ↦ (hp i).le)
      (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) hP).sl
  · let : Subsingleton V := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    let : Subsingleton (SHKMeasure Ω) := subsingleton_shkMeasure
    apply powerSL_of_subsingleton (Y := SHKMeasure Ω) _
      (zero_le_one.trans ((hp hactive.choose).le.trans (hP hactive.choose)))
    intro ν
    exact (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg
      (m.comap (Subtype.val : Ω → V)) hα (fun i ↦ (hp i).le) ν.toHKMeasure)).ne'

/-- A compact convex Euclidean body with its restricted Haar reference has a unique power
sublevel flow satisfying (sub:eq-tight), uniformly over the full time interval. -/
theorem sub_powers_compact_tight (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hactive : ∃ i, 0 < α i) (hP : ∀ i, p i ≤ P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ∃ S, CompactPowerTightFlow K ref hα hp P S := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ref := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
  let : ref.IsOpenPosMeasure := Sec6.isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hSL := sub_powerSL_subdomain m hK.isClosed hα hp hactive hP
  obtain ⟨S, hS, hcon, hsemi, _, _, _, hu⟩ := sub_powers_compact (compactSHKMeasureInterface ref hE)
    hSL (fun ν ↦ powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure)
    (fun _ hτ y _ ↦ (cp_exist_shk ref hE hτ y).1)
  refine ⟨S, hS, hcon, hsemi, hu, ?_⟩
  intro ν M hac hM R₀ hs T hT ρ hρ hR ω
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t, ht, rfl⟩
  rw [← Sec6.hk_subdomain_norm_outer_eq]
  apply sub_eq_tight ref hα hp hSL hS hsemi hac hM (Sec6.hk_subdomain_norm_lipschitz K) hρ hR _ ht
  filter_upwards [ν.toProbabilityMeasure.toMeasure.support_mem_ae] with z hz
  simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hs hz

/-- Equation (sub:eq-tight) for each compact truncation `Ω ∩ closedBall 0 R`, with the
same printed constant for every admissible exhaustion radius. -/
theorem sub_powers_ball_tight (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hactive : ∃ i, 0 < α i) (hP : ∀ i, p i ≤ P) :
    let K := Ω ∩ closedBall 0 R
    let hK : IsCompact K := (Sec6.hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    ∃ S, CompactPowerTightFlow K ref hα hp P S := by
  obtain ⟨hK, hcv, hinterior⟩ := Sec6.hk_ball_subdomain_geometry hΩ hc hi hR
  exact sub_powers_compact_tight m hK hcv hinterior hα hp hactive hP

end EVIPaper.Sec8

/-!
# Recovery by compactly supported bounded probability densities

Normalized height truncations recover the full power energy. On each compact truncation,
spherical recovery by regular densities and extension by zero approximate both coordinates
of the graph of the energy. Closedness of the graph closure gives a single recovery sequence,
including at infinite energy.

Author: codex
-/

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2 Sec5 Sec6 Sec7
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]

/-- Extension by zero preserves absolute continuity in both directions. -/
theorem power_extend_ac_iff {s : Set X} (hs : MeasurableSet s)
    [SigmaFinite (m.comap (Subtype.val : s → X))] (ν : SHKMeasure s) :
    ν.extend.toProbabilityMeasure.toMeasure ≪ m ↔
      ν.toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val := by
  change ν.toHKMeasure.extend.toFiniteMeasure.toMeasure ≪ m ↔
    ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ _
  rw [← singularMass_zero_iff_ac, ← singularMass_zero_iff_ac, singularMass_extend m hs]

/-- A nonnegative density cap holds on the subtype exactly when it holds after extension. -/
theorem power_extend_density_cap_iff {s : Set X} (hs : MeasurableSet s)
    [SigmaFinite (m.comap (Subtype.val : s → X))] (ν : SHKMeasure s) {M : ℝ} (hM : 0 ≤ M) :
    (∀ᵐ x ∂m, measureDensity ν.extend.toHKMeasure m x ≤ M) ↔
      ∀ᵐ x ∂(m.comap Subtype.val), measureDensity ν.toHKMeasure (m.comap Subtype.val) x ≤ M := by
  have h := measureDensity_extend_inside m hs ν.toHKMeasure
  constructor
  · intro ha
    have hin := (ae_restrict_iff_subtype hs).mp (ae_restrict_of_ae (s := s) ha)
    exact (h.and hin).mono fun _ hx ↦ hx.1 ▸ hx.2
  · intro ha
    have hin : ∀ᵐ x ∂m.restrict s, measureDensity ν.extend.toHKMeasure m x ≤ M := by
      apply (ae_restrict_iff_subtype hs).mpr
      exact (h.and ha).mono fun _ hx ↦ hx.1.trans_le hx.2
    have hout : ∀ᵐ x ∂m.restrict sᶜ, measureDensity ν.extend.toHKMeasure m x ≤ M :=
      (measureDensity_extend_outside m hs ν.toHKMeasure).mono fun _ hx ↦ hx.trans_le hM
    exact (ae_restrict_iff' hs).mp hin |>.and ((ae_restrict_iff' hs.compl).mp hout) |>.mono
      fun x h ↦ by classical exact (em (x ∈ s)).elim h.1 h.2

/-- The concrete core consists of compactly carried probabilities with bounded density. -/
def boundedPowerCore (height : X → ℝ) (Rmin : ℝ) : Set (SHKMeasure X) :=
  {ν | (∃ R : ℝ, Rmin ≤ R ∧ ν ∈ shkExhaustionXR height R) ∧
    ν.toProbabilityMeasure.toMeasure ≪ m ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M}

variable {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)

/-- The spherical power energy for a possibly infinite sigma-finite reference. -/
noncomputable abbrev powerSHKEnergy (ν : SHKMeasure X) : EReal :=
  powerRelaxedEnergy m hα (fun i ↦ (hp i).le) ν.toHKMeasure

private theorem extend_powerEnergy_eq {s : Set X} (hs : MeasurableSet s)
    [SigmaFinite (m.comap (Subtype.val : s → X))] (ν : SHKMeasure s) :
    powerRelaxedEnergy m hα (fun i ↦ (hp i).le) ν.extend.toHKMeasure =
      powerRelaxedEnergy (m.comap Subtype.val) hα (fun i ↦ (hp i).le) ν.toHKMeasure :=
  relaxedEnergy_extend m (isEnergyDensity_powerE hα (fun i ↦ (hp i).le)) hs ν.toHKMeasure
    (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top)

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  {height : X → ℝ} (hg : Continuous height) {Rmin : ℝ}
  (hfin : ∀ R, Rmin ≤ R → IsFiniteMeasure (m.comap (Subtype.val : hkExhaustionSet height R → X)))

local notation "φ" => powerSHKEnergy m hα hp

include hg hfin

omit [CompleteSpace X] in
/-- The power energy of a supported probability is at most `E′(M)` on any ambient reference
whose restriction to its height sublevel is finite. -/
theorem powerSHKEnergy_le_of_supported_cap {R M : ℝ} (hR : Rmin ≤ R) {ν : SHKMeasure X}
    (hν : ν ∈ shkExhaustionXR height R) (hac : ν.toProbabilityMeasure.toMeasure ≪ m) (hM : 0 ≤ M)
    (hcap : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M) : φ ν ≤ (powerE' α p M : EReal) := by
  have hs := (isClosed_hkExhaustionSet hg R).measurableSet
  let _ := hfin R hR
  obtain ⟨η, rfl⟩ : ν ∈ range (SHKMeasure.extend (s := hkExhaustionSet height R)) := by
    rw [SHKMeasure.range_extend hs]; exact hν
  change powerRelaxedEnergy m hα (fun i ↦ (hp i).le) η.extend.toHKMeasure ≤ _
  rw [extend_powerEnergy_eq m hα hp hs]
  exact powerGrowth_energy_le_of_cap (m.comap Subtype.val) hα hp ((power_extend_ac_iff m hs η).mp hac)
    ((power_extend_density_cap_iff m hs η hM).mp hcap)

omit [CompleteSpace X] in
/-- A supported density with a finite upper bound has finite power energy even when the
whole ambient reference is infinite. -/
theorem boundedPowerCore_subset_dom : boundedPowerCore m height Rmin ⊆ dom φ := by
  rintro ν ⟨⟨R, hR, hν⟩, hac, M, hM, hcap⟩
  exact (powerSHKEnergy_le_of_supported_cap m hα hp hg hfin hR hν hac hM hcap).trans_lt (EReal.coe_lt_top _)

omit hfin in
/-- Normalized height truncations converge in distance and power energy, also at infinite energy. -/
theorem normalized_power_trunc_recovery (hball : ∀ (x : X) (R : ℝ), m (Metric.closedBall x R) ≠ ⊤)
    (hactive : ∃ j, 0 < α j) {P : ℝ} (hmax : ∀ j, p j ≤ P) (o : X) (ν : SHKMeasure X) :
    Tendsto (fun R : ℝ ↦ shkExhaustionTrunc hg.measurable o R ν) atTop (𝓝 ν) ∧
    Tendsto (fun R : ℝ ↦ φ (shkExhaustionTrunc hg.measurable o R ν)) atTop (𝓝 (φ ν)) := by
  let a (R : ℝ) := shkExhaustionTail height R ν
  let v (R : ℝ) := shkExhaustionTrunc hg.measurable o R ν
  have ht : Tendsto a atTop (𝓝 0) := tendsto_hkExhaustionTail hg.measurable ν.toHKMeasure
  have hgood := ht.eventually_lt_const zero_lt_one
  have hd : Tendsto v atTop (𝓝 ν) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hgood.mono fun R hR ↦ ?_)
    · simpa only [Function.comp_def, Real.sqrt_zero, Real.arcsin_zero] using
        (Real.continuous_arcsin.tendsto (Real.sqrt 0)).comp ht.sqrt
    · rw [dist_comm, show v R = _ from shkExhaustionTrunc_of_tail_lt_one hg.measurable o R ν hR]
      exact (prelim_eq_truncSHK ν _ _).1
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball m hball hα
    (fun i ↦ (hp i).le)).comp SHKMeasure.lipschitzWith_toHKMeasure.continuous
  refine ⟨hd, tendsto_order.mpr ⟨fun b hb ↦ hd.eventually (hlsc ν b hb), ?_⟩⟩
  intro b hb
  let c := (φ ν).toReal
  have hc : (c : EReal) = φ ν := EReal.coe_toReal (hb.trans_le le_top).ne
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) ν.toHKMeasure)).ne'
  have hret : Tendsto (fun R ↦ 1 - a R) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  have hu : Tendsto (fun R ↦ (1 - a R) ^ (-P) * c) atTop (𝓝 c) := by
    simpa only [Real.one_rpow, one_mul] using (hret.rpow_const (p := -P) (.inl one_ne_zero)).mul_const c
  filter_upwards [hgood, (tendsto_order.mp ((continuous_coe_real_ereal.tendsto c).comp hu)).2 b
    (hc.trans_lt hb)] with R hR hupper
  apply lt_of_le_of_lt _ hupper
  change φ (v R) ≤ (((1 - a R) ^ (-P) * c : ℝ) : EReal)
  rw [show v R = _ from shkExhaustionTrunc_of_tail_lt_one hg.measurable o R ν hR, EReal.coe_mul, hc]
  exact powerEnergy_normalizedRestrict_le m hα (fun i ↦ (hp i).le)
    (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) hmax ν _ _

variable (hcompact : ∀ R, Rmin ≤ R → CompactSpace (hkExhaustionSet height R))
  (hopen : ∀ R, Rmin ≤ R → (m.comap (Subtype.val : hkExhaustionSet height R → X)).IsOpenPosMeasure)

/-- A regular approximant is the zero extension of a finite-slope probability on one
compact height sublevel, with its density in a Section 5 reciprocal interval. -/
def locallyRegularPowerCore : Set (SHKMeasure X) :=
  {z | ∃ R : ℝ, Rmin ≤ R ∧
    let A := hkExhaustionSet height R
    letI := (isClosed_hkExhaustionSet hg R).completeSpace_coe
    let ref := m.comap (Subtype.val : A → X)
    letI := sigmaFinite_subdomainReference (isClosed_hkExhaustionSet hg R).measurableSet m
    ∃ η : SHKMeasure A, η.extend = z ∧ (∃ j, recoveryDensityClass ref j η.toHKMeasure) ∧
      metricSlope (powerSHKEnergy ref hα hp) η < ⊤}

include hcompact hopen

/-- Compactly supported bounded densities recover every probability and its extended power energy.
At each intermediate truncation the compact recovery uses the actual Section 5 finite-slope sequence. -/
theorem boundedPowerCore_regular_recovery (hball : ∀ (x : X) (R : ℝ), m (Metric.closedBall x R) ≠ ⊤)
    (hactive : ∃ j, 0 < α j) {P : ℝ} (hmax : ∀ j, p j ≤ P) (o : X) (ho : height o ≤ Rmin)
    (ν : SHKMeasure X) : ∃ y : ℕ → SHKMeasure X, (∀ n, y n ∈ boundedPowerCore m height Rmin ∩
      locallyRegularPowerCore m hα hp hg (Rmin := Rmin)) ∧
      Tendsto y atTop (𝓝 ν) ∧ Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ ν)) := by
  let graph := (fun z : SHKMeasure X ↦ (z, φ z)) '' (boundedPowerCore m height Rmin ∩
    locallyRegularPowerCore m hα hp hg (Rmin := Rmin))
  have hgraph (R : ℝ) (hR : Rmin ≤ R) (z : SHKMeasure X) (hz : z ∈ shkExhaustionXR height R) :
      (z, φ z) ∈ closure graph := by
    let A := hkExhaustionSet height R
    have hs : MeasurableSet A := (isClosed_hkExhaustionSet hg R).measurableSet
    let : CompactSpace A := hcompact R hR
    let ref := m.comap (Subtype.val : A → X)
    let : IsFiniteMeasure ref := hfin R hR
    let : ref.IsOpenPosMeasure := hopen R hR
    obtain ⟨η, rfl⟩ : z ∈ range (SHKMeasure.extend (s := A)) := by
      rw [SHKMeasure.range_extend hs]; exact hz
    let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
    obtain ⟨v, hv, hlim, hval⟩ := cp_recovery_shk ref hE η
    have he (y : SHKMeasure A) := extend_powerEnergy_eq m hα hp hs y
    refine mem_closure_of_tendsto (f := fun n ↦ ((v n).extend, φ (v n).extend))
      (((SHKMeasure.isometry_extend hs).continuous.continuousAt.tendsto.comp hlim).prodMk_nhds ?_) ?_
    · simp only [he]
      exact hval
    · apply Eventually.of_forall; intro n
      obtain ⟨j, hj⟩ := (hv n).1
      refine ⟨(v n).extend, ⟨⟨⟨R, hR, ?_⟩, (power_extend_ac_iff m hs _).mpr hj.1,
        (j : ℝ) + 2, by positivity, (power_extend_density_cap_iff m hs _ (by positivity)).mpr
          (hj.2.mono fun _ hx ↦ hx.2)⟩, ⟨R, hR, v n, rfl, (hv n).1, (hv n).2⟩⟩, rfl⟩
      change (v n).extend ∈ {z : SHKMeasure X | z.toProbabilityMeasure.toMeasure Aᶜ = 0}
      rw [← SHKMeasure.range_extend hs]
      exact mem_range_self (v n)
  obtain ⟨hv, he⟩ := normalized_power_trunc_recovery m hα hp hg hball hactive hmax o ν
  have hmem : (ν, φ ν) ∈ closure graph := isClosed_closure.mem_of_tendsto (hv.prodMk_nhds he)
    ((eventually_ge_atTop Rmin).mono fun R hR ↦ hgraph R hR _
      (shkExhaustionTrunc_mem hg.measurable o (ho.trans hR) ν))
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose y hy hxy using hv
  have hyconv : Tendsto (fun n ↦ (y n, φ (y n))) atTop (𝓝 (ν, φ ν)) :=
    hlim.congr' (Eventually.of_forall fun n ↦ (hxy n).symm)
  exact ⟨y, hy, hyconv.fst_nhds, hyconv.snd_nhds⟩

/-- The bounded-core recovery field, extracted from recovery by locally regular data. -/
theorem boundedPowerCore_recovery (hball : ∀ (x : X) (R : ℝ), m (Metric.closedBall x R) ≠ ⊤)
    (hactive : ∃ j, 0 < α j) {P : ℝ} (hmax : ∀ j, p j ≤ P) (o : X) (ho : height o ≤ Rmin)
    (ν : SHKMeasure X) : ∃ y : ℕ → SHKMeasure X, (∀ n, y n ∈ boundedPowerCore m height Rmin) ∧
      Tendsto y atTop (𝓝 ν) ∧ Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ ν)) := by
  obtain ⟨y, hy, hlim, henergy⟩ := boundedPowerCore_regular_recovery m hα hp hg hfin hcompact hopen
    hball hactive hmax o ho ν
  exact ⟨y, fun n ↦ (hy n).1, hlim, henergy⟩

end EVIPaper.Sec8

/-!
# The compact power flow on an intrinsic norm sublevel

The two pullbacks of the ambient reference agree under the measurable equivalence
of the base spaces. The density cap, energy, pointwise EVI and closed outer-tail
estimate therefore hold for the same probability flow.

Author: codex.
-/


namespace EVIPaper.Sec8

open MeasureTheory Set Metric Sec2 Sec6 Sec7

variable {V : Type*} [NormedAddCommGroup V] (Ω : Set V) (R : ℝ)

local notation "K" => (Ω ∩ closedBall (0 : V) R : Set V)
local notation "A" => hkExhaustionSet (fun z : Ω ↦ ‖(z : V)‖) R
local notation "j" => hkNestedBaseEquiv Ω R

/-- Compactness of the norm sublevel inside the original domain. -/
theorem shkNested_compactSpace (hK : IsCompact K) : CompactSpace A := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (j).surjective.compactSpace (hkNestedBaseEquiv_isometry Ω R).continuous

variable [MeasurableSpace V] [BorelSpace V]

local notation "I" => shkNestedMap Ω R

/-- The two-stage pullback of the reference is finite on an intrinsic compact sublevel. -/
theorem shkNested_finiteMeasure (hΩ : IsClosed Ω) (m : Measure V) [IsFiniteMeasureOnCompacts m]
    (hK : IsCompact K) :
    IsFiniteMeasure ((m.comap (Subtype.val : Ω → V)).comap (Subtype.val : A → Ω)) := by
  let mK := m.comap (Subtype.val : K → V)
  let : IsFiniteMeasure mK := finiteMeasure_comap_compact m hK
  rw [← shkNestedReference_map Ω R hΩ m]
  exact mK.isFiniteMeasure_map j

variable [InnerProductSpace ℝ V]

/-- The two-stage pullback has full support on an intrinsic convex truncation. -/
theorem shkNested_isOpenPosMeasure (hΩ : IsClosed Ω) (m : Measure V) [m.IsOpenPosMeasure]
    (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    ((m.comap (Subtype.val : Ω → V)).comap (Subtype.val : A → Ω)).IsOpenPosMeasure := by
  let mK := m.comap (Subtype.val : K → V)
  let : mK.IsOpenPosMeasure := isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  rw [← shkNestedReference_map Ω R hΩ m]
  exact (hkNestedBaseEquiv_isometry Ω R).continuous.isOpenPosMeasure_map (μ := mK) (j).surjective

variable {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}

omit [InnerProductSpace ℝ V] in
/-- Equality of the spherical power energies intrinsic to the two presentations of
the same truncation. The singular contribution is included. -/
theorem shkNestedMap_powerEnergy (hΩ : IsClosed Ω) (m : Measure V) [SigmaFinite m]
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (ν : SHKMeasure K) :
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mA := mΩ.comap (Subtype.val : A → Ω)
    let mK := m.comap (Subtype.val : K → V)
    let : SigmaFinite mΩ := sigmaFinite_subdomainReference hΩ.measurableSet m
    let : SigmaFinite mA :=
      sigmaFinite_subdomainReference (hkNestedSet_isClosed Ω R).measurableSet mΩ
    let : SigmaFinite mK :=
      sigmaFinite_subdomainReference (hΩ.inter isClosed_closedBall).measurableSet m
    powerRelaxedEnergy mA hα (fun i ↦ (hp i).le) (I ν).toHKMeasure =
      powerRelaxedEnergy mK hα (fun i ↦ (hp i).le) ν.toHKMeasure := by
  intro mΩ mA mK _ _ _
  let : IsClosed Ω := hΩ
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have he : ((0 : ℝ) : EReal) ≤ slopeZero (powerE α p) := by
    rw [slopeZero_powerE hα hp]
    rfl
  have hA := relaxedEnergy_extend mΩ hE (hkNestedSet_isClosed Ω R).measurableSet (I ν).toHKMeasure
    (energyNegative_ne_top_of_le_slopeZero _ hE.map_zero _ _ he)
  exact hA.symm.trans (shkNestedMap_energy Ω R m hE he ν)

variable [FiniteDimensional ℝ V]

/-- The compact power sublevel flow and its closed outer-ball bound in the intrinsic
norm sublevel of the original domain. The common cap and radius control every time in
the closed time interval, including zero. -/
theorem sub_powers_nested_tight (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) {Rmin R : ℝ}
    (hi : (interior (Ω ∩ closedBall 0 Rmin)).Nonempty) (hR : Rmin ≤ R)
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hactive : ∃ i, 0 < α i) (hP : ∀ i, p i ≤ P) :
    let K₀ := Ω ∩ closedBall 0 R
    let A₀ := hkExhaustionSet (fun z : Ω ↦ ‖(z : V)‖) R
    let hK : IsCompact K₀ := (hk_ball_subdomain_geometry hΩ hc hi hR).1
    let : CompactSpace A₀ := shkNested_compactSpace Ω R hK
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mA := mΩ.comap (Subtype.val : A₀ → Ω)
    let : IsFiniteMeasure mA := shkNested_finiteMeasure Ω R hΩ m hK
    let φ := powerGrowthEnergy mA hα hp
    ∃ F : ℝ → SHKMeasure A₀ → SHKMeasure A₀,
      (∀ y ∈ dom φ, F 0 y = y ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ F t y)) ∧
      ∀ (ν : SHKMeasure A₀) (M : ℝ), ν.toProbabilityMeasure.toMeasure ≪ mA →
        (∀ᵐ z ∂mA, measureDensity ν.toHKMeasure mA z ≤ M) → ∀ T t : ℝ, t ∈ Icc 0 T →
        ∀ R₀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
        (∀ᵐ z : A₀ ∂ν.toProbabilityMeasure.toMeasure, ‖((z : Ω) : V)‖ ≤ R₀) →
        let ω := powerE' α p M
        (F t ν).toProbabilityMeasure.toMeasure.real {z | ρ ≤ ‖((z : Ω) : V)‖} ≤
          Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ := by
  intro K₀ A₀ hK spaceA mΩ mA finA φ
  let : IsClosed Ω := hΩ
  let : IsClosed K₀ := hK.isClosed
  let : IsClosed A₀ := hkNestedSet_isClosed Ω R
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK
  let mK := m.comap (Subtype.val : K₀ → V)
  let : IsFiniteMeasure mK := finiteMeasure_comap_compact m hK
  let i := shkNestedMap Ω R
  let jR := hkNestedBaseEquiv Ω R
  have hb : MeasurableEmbedding (jR : K₀ → A₀) := shkNestedBase_measurableEmbedding Ω R
  have hI : Isometry i := shkNestedMap_isometry Ω R
  have hsur : Function.Surjective i := shkNestedMap_surjective Ω R
  have hm : mK.map jR = mA := shkNestedReference_map Ω R hΩ m
  have heq : powerGrowthEnergy mK hα hp = φ ∘ i := funext fun ν ↦
    (shkNestedMap_powerEnergy Ω R hΩ m hα hp ν).symm
  obtain ⟨S, hS⟩ := sub_powers_ball_tight m hΩ hc hi hR hα hp hactive hP
  refine ⟨extendFlow i S, ?_, ?_⟩
  · have hsol := hS.solution
    rw [heq] at hsol
    have h := sublevelFlow_extendFlow hI hsol
    have hφ : restrictTo φ univ = φ := funext fun y ↦ restrictTo_of_mem (mem_univ y)
    simpa only [hsur.range_eq, univ_inter, hφ] using h
  · intro y M hac hM T t ht R₀ ρ hρ hlarge hinn ω
    obtain ⟨x, rfl⟩ := hsur y
    have hacK := (shkNestedMap_ac_iff Ω R x mK).mp (hm ▸ hac)
    have hMK := (shkNestedMap_densityBound_iff Ω R x mK mA hm M).mp hM
    have hinner : ∀ᵐ z : K₀ ∂x.toProbabilityMeasure.toMeasure, ‖(z : V)‖ ≤ R₀ :=
      hb.ae_map_iff.mp hinn
    have hs : x.toProbabilityMeasure.toMeasure.support ⊆
        (Subtype.val : K₀ → V) ⁻¹' closedBall 0 R₀ := by
      apply Measure.support_subset_of_isClosed (isClosed_closedBall.preimage continuous_subtype_val)
      change ∀ᵐ z : K₀ ∂x.toProbabilityMeasure.toMeasure, (z : V) ∈ closedBall 0 R₀
      simpa only [mem_closedBall, dist_zero_right] using hinner
    have hout := hS.tail x M hacK hMK R₀ hs T (ht.1.trans ht.2) ρ hρ hlarge
    rw [extendFlow_apply_image hI.injective]
    change ((S t x).toProbabilityMeasure.toMeasure.map jR).real {z | ρ ≤ ‖((z : Ω) : V)‖} ≤ _
    rw [measureReal_def, hb.map_apply]
    change (S t x).toProbabilityMeasure.toMeasure.real {z | ρ ≤ ‖(z : V)‖} ≤ _
    rw [hk_subdomain_norm_outer_eq]
    let tail := fun s : ℝ ↦ (S s x).toProbabilityMeasure.toMeasure.real
      ((Subtype.val : K₀ → V) ⁻¹' (ball 0 ρ)ᶜ)
    have hmem : tail t ∈ tail '' Icc 0 T := mem_image_of_mem tail ht
    have hsup : tail t ≤ sSup (tail '' Icc 0 T) := by
      apply le_csSup _ hmem
      refine ⟨1, ?_⟩
      rintro _ ⟨s, _, rfl⟩
      exact measureReal_le_one
    exact hsup.trans hout

end EVIPaper.Sec8

/-! codex. Concrete sublevel exhaustion, normalized truncations, and finite-radius flow bounds for powers. -/

namespace EVIPaper.Sec8

open MeasureTheory Set Filter Topology Sec2 Sec5 Sec6 Sec7
open scoped ENNReal NNReal

variable {X ι : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [Fintype ι] (m : Measure X) [SigmaFinite m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hactive : ∃ i, 0 < α i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    {height : X → ℝ} (hg : LipschitzWith 1 height) {Rmin : ℝ}

local notation "φ" => powerSHKEnergy m hα hp

/-- The two intrinsic properties needed on a compact truncation: the constrained power flow
and the cutoff estimate at the cap of the particular initial density. -/
def IntrinsicPowerTightFlow (R : ℝ) (F : ℝ → SHKMeasure (hkExhaustionSet height R) →
    SHKMeasure (hkExhaustionSet height R)) : Prop :=
  let A := hkExhaustionSet height R
  letI := (isClosed_hkExhaustionSet hg.continuous R).completeSpace_coe
  let ref := m.comap (Subtype.val : A → X)
  letI := sigmaFinite_subdomainReference (isClosed_hkExhaustionSet hg.continuous R).measurableSet m
  (∀ x ∈ dom (powerSHKEnergy ref hα hp), F 0 x = x ∧
    IsSublevelSolution (powerSHKEnergy ref hα hp) (powerLam P) (fun t ↦ F t x)) ∧
  ∀ (ν : SHKMeasure A) (M : ℝ), ν.toProbabilityMeasure.toMeasure ≪ ref →
    (∀ᵐ z ∂ref, measureDensity ν.toHKMeasure ref z ≤ M) → ∀ T t : ℝ, t ∈ Icc 0 T →
    ∀ R₀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ → (∀ᵐ (z : A) ∂ν.toProbabilityMeasure.toMeasure, height (z : X) ≤ R₀) →
      let ω := powerE' α p M
      (F t ν).toProbabilityMeasure.toMeasure.real {z : A | ρ ≤ height (z : X)} ≤
        Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ

/-- An intrinsic flow bound controls the tail of its ambient extension with the same cap and coefficient. -/
theorem IntrinsicPowerTightFlow.tail_extend {R' R₀ ρ T t M : ℝ} {F : ℝ → SHKMeasure (hkExhaustionSet height R') →
    SHKMeasure (hkExhaustionSet height R')} (hF : IntrinsicPowerTightFlow m hα hp hg (P := P) R' F)
    {x : SHKMeasure X} (hinner : x ∈ shkExhaustionXR height R₀) (hRR' : R₀ ≤ R')
    (hac : x.toProbabilityMeasure.toMeasure ≪ m) (hM : 0 ≤ M) (hcap : ∀ᵐ z ∂m, measureDensity x.toHKMeasure m z ≤ M)
    (hρ : 0 < ρ) (h2 : 2 * R₀ ≤ ρ) (ht : t ∈ Icc 0 T) :
    let ω := powerE' α p M
    shkExhaustionTail height ρ (extendFlow SHKMeasure.extend F t x) ≤
      Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ := by
  intro ω
  let A := hkExhaustionSet height R'
  have hc : IsClosed A := isClosed_hkExhaustionSet hg.continuous R'
  let : IsClosed A := hc
  let _ := sigmaFinite_subdomainReference hc.measurableSet m
  obtain ⟨η, rfl⟩ : x ∈ range (SHKMeasure.extend (s := A)) := by
    rw [SHKMeasure.range_extend hc.measurableSet]; exact shkExhaustionXR_mono height hRR' hinner
  have hh := hkExhaustion_ae_of_extend_mem hg.continuous.measurable (μ := η.toHKMeasure) hinner
  have htail := hF.2 η M ((power_extend_ac_iff m hc.measurableSet η).mp hac)
    ((power_extend_density_cap_iff m hc.measurableSet η hM).mp hcap) T t ht R₀ ρ hρ h2 hh
  rw [extendFlow_apply_image (SHKMeasure.isometry_extend hc.measurableSet).injective]
  exact (hkExhaustionTail_extend_le hg.continuous.measurable ρ (F t η).toHKMeasure).trans htail

section Truncation

/-- The distance cost for the normalized truncation, including its Dirac fallback. -/
theorem dist_sq_shkExhaustionTrunc (o : X) (R : ℝ) (ν : SHKMeasure X) :
    dist (shkExhaustionTrunc hg.continuous.measurable o R ν) ν ^ 2 ≤
      (Real.pi / 2) ^ 2 * shkExhaustionTail height R ν := by
  rcases lt_or_ge (shkExhaustionTail height R ν) 1 with hlt | hge
  · rw [shkExhaustionTrunc_of_tail_lt_one hg.continuous.measurable o R ν hlt, dist_comm]
    have h := prelim_eq_truncSHK ν (isClosed_hkExhaustionSet hg.continuous R).measurableSet ((shkExhaustionTail_lt_one_iff height R ν).mp hlt)
    have hd := pow_le_pow_left₀ dist_nonneg (h.1.trans h.2) 2
    rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hd
  · exact (pow_le_pow_left₀ dist_nonneg (SHKMeasure.sphere.dist_le_pi_div_two _ _) 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) hge)

include hactive hmax in
omit [CompleteSpace X] [SecondCountableTopology X] in
/-- With at most half the mass lost, the shift on the energy sublevel is the printed
`2(2^P-1)` times the tail. -/
theorem power_shkExhaustionTrunc_energy_le (o : X) (R : ℝ) (ν : SHKMeasure X) (hν : ν ∈ dom φ)
    (hh : shkExhaustionTail height R ν ≤ 1 / 2) :
    φ (shkExhaustionTrunc hg.continuous.measurable o R ν) ≤
      (((1 + 2 * (2 ^ P - 1) * shkExhaustionTail height R ν) * (φ ν).toReal : ℝ) : EReal) := by
  rw [shkExhaustionTrunc_of_tail_lt_one hg.continuous.measurable o R ν (hh.trans_lt (by norm_num))]
  have h := sub_eq_cut_measure m hα (fun i ↦ (hp i).le) (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) hmax ν
    (isClosed_hkExhaustionSet hg.continuous R).measurableSet hh hν
  have hb : NeverBot φ := fun y ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) y.toHKMeasure)).ne'
  exact (coe_toReal_of_mem_dom hb h.1).symm.le.trans (EReal.coe_le_coe_iff.mpr (h.2.1.trans h.2.2.1))

end Truncation

variable (hball : ∀ (x : X) (r : ℝ), m (Metric.closedBall x r) ≠ ⊤)
  (hfin : ∀ R, Rmin ≤ R → IsFiniteMeasure (m.comap (Subtype.val : hkExhaustionSet height R → X)))
  (hcompact : ∀ R, Rmin ≤ R → CompactSpace (hkExhaustionSet height R))
  (hopen : ∀ R, Rmin ≤ R → (m.comap (Subtype.val : hkExhaustionSet height R → X)).IsOpenPosMeasure)
  (o : X) (ho : height o ≤ Rmin)
  (F : (R : ℝ) → ℝ → SHKMeasure (hkExhaustionSet height R) → SHKMeasure (hkExhaustionSet height R))
  (hF : ∀ R : ℝ, Rmin ≤ R → IntrinsicPowerTightFlow m hα hp hg (P := P) R (F R))

/-- The actual power-energy exhaustion on an ambient metric base. Its core is exactly the
bounded densities carried by some height sublevel and its projection is the normalized restriction. -/
noncomputable def powerMeasureExhaustion : SubExhaustion φ (powerLam P) where
  XR := shkExhaustionXR height
  S R := extendFlow SHKMeasure.extend (F R)
  P := shkExhaustionTrunc hg.continuous.measurable o
  tail := shkExhaustionTail height
  core := boundedPowerCore m height Rmin
  Rmin := Rmin
  δ := Real.pi / 2
  Kt := 2 * (2 ^ P - 1)
  Kt_nonneg := by
    have hP : 0 ≤ P := zero_le_one.trans ((hp hactive.choose).le.trans (hmax hactive.choose))
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hP))
  nonneg ν := powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) ν.toHKMeasure
  closed R := (isClosed_hkExhaustionXR hg.continuous R).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous
  mono _ _ h := shkExhaustionXR_mono height h
  flow R hR := by
    let : IsClosed (hkExhaustionSet height R) := isClosed_hkExhaustionSet hg.continuous R
    exact prelim_normalise_power_sublevel_flow m hα (fun i ↦ (hp i).le) (powerLam P) (F R) (hF R hR).1
  P_mem _ hR := shkExhaustionTrunc_mem hg.continuous.measurable o (ho.trans hR)
  tail_nonneg R ν := hkExhaustionTail_nonneg height R ν.toHKMeasure
  tail_tendsto ν := tendsto_hkExhaustionTail hg.continuous.measurable ν.toHKMeasure
  trunc_dist R _ := dist_sq_shkExhaustionTrunc hg o R
  trunc_energy R _ := power_shkExhaustionTrunc_energy_le m hα hp hactive hmax hg o R
  core_dom := boundedPowerCore_subset_dom m hα hp hg.continuous hfin
  core_supp := fun _ hx ↦ hx.1
  tight := by
    intro R₀ hR₀ x hx T _
    obtain ⟨M, hM, hcap⟩ := hx.1.2.2
    let ω := powerE' α p M
    let R₁ := max (max R₀ 1) (2 * R₀)
    have hR₁ : R₀ ≤ R₁ := (le_max_left R₀ 1).trans (le_max_left _ _)
    have h₁ : 1 ≤ R₁ := (le_max_right R₀ 1).trans (le_max_left _ _)
    refine ⟨Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω), R₁, by positivity, hR₁, h₁, ?_⟩
    intro R R' hR hRR t ht
    have hRR' := hR₁.trans (hR.trans hRR)
    exact (hF R' (hR₀.trans hRR')).tail_extend m hα hp hg hx.2 hRR' hx.1.2.1 hM hcap
      (zero_lt_one.trans_le (h₁.trans hR)) ((le_max_right _ _).trans hR) ht
  core_recovery x _ := boundedPowerCore_recovery m hα hp hg.continuous hfin hcompact hopen
    hball hactive hmax o ho x

end EVIPaper.Sec8

/-!
# The spherical power-energy flow on a closed convex Euclidean domain

The compact flows on the norm sublevels, normalized truncations and recovery by bounded
compactly supported data construct the exhaustion used for the unbounded-domain theorem.

Author: codex
-/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology Sec2 Sec5 Sec6 Sec7

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (hactive : ∃ i, 0 < α i)
  {P : ℝ} (hmax : ∀ i, p i ≤ P)

local notation "height" => (fun x : Ω ↦ ‖(x : V)‖)

/-- The relaxed power energy on actual probabilities with the induced Haar reference. -/
noncomputable abbrev powerEuclideanEnergy (ν : SHKMeasure Ω) : EReal :=
  letI := sigmaFinite_subdomainReference hΩ.measurableSet m
  powerSHKEnergy (m.comap (Subtype.val : Ω → V)) hα hp ν

local notation "φ" => powerEuclideanEnergy (Ω := Ω) m hα hp

/-- At an attained active top exponent the concrete spherical domain is exactly `Lᴾ`
probability densities relative to the induced Haar measure. -/
theorem powerEuclideanEnergy_mem_dom_iff_memLp (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    (ν : SHKMeasure Ω) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ν ∈ dom φ ↔ ν.toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
      MemLp (measureDensity ν.toHKMeasure (m.comap Subtype.val)) (ENNReal.ofReal P) (m.comap Subtype.val) := by
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact powerRelaxedEnergy_mem_dom_iff_memLp (m.comap (Subtype.val : Ω → V)) hα (fun i ↦ (hp i).le)
    (hatt.choose_spec.2 ▸ hp hatt.choose) hmax hatt ν.toHKMeasure


include hc hactive hmax

/-- The intrinsic compact-ball flows used in the Euclidean power exhaustion. -/
theorem sub_powers_intrinsic_ball_family :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ F : (R : ℝ) → ℝ → SHKMeasure (hkExhaustionSet height R) → SHKMeasure (hkExhaustionSet height R),
      ∀ R : ℝ, hkEuclideanRmin hi ≤ R → IntrinsicPowerTightFlow (m.comap Subtype.val) hα hp
        (hk_subdomain_norm_lipschitz Ω) (P := P) R (F R) := by
  classical
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hex (R : ℝ) : ∃ F : ℝ → SHKMeasure (hkExhaustionSet height R) → SHKMeasure (hkExhaustionSet height R),
      hkEuclideanRmin hi ≤ R → IntrinsicPowerTightFlow (m.comap Subtype.val) hα hp
        (hk_subdomain_norm_lipschitz Ω) (P := P) R F := by
    by_cases hR : hkEuclideanRmin hi ≤ R
    · obtain ⟨F, hF⟩ := sub_powers_nested_tight m hΩ hc (hkEuclideanRmin_spec hi).2 hR hα hp hactive hmax
      exact ⟨F, fun _ ↦ hF⟩
    · exact ⟨fun _ x ↦ x, fun h ↦ (hR h).elim⟩
  exact ⟨fun R ↦ (hex R).choose, fun R ↦ (hex R).choose_spec⟩

/-- Construction of every field of the power sublevel exhaustion from a closed convex domain
with interior and a finite sum containing an active superlinear term. -/
noncomputable def powerEuclideanExhaustion : SubExhaustion φ (powerLam P) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  let Rmin := hkEuclideanRmin hi
  have hinter := (hkEuclideanRmin_spec hi).2
  let x₀ : Ω := ⟨hinter.choose, (interior_subset hinter.choose_spec).1⟩
  have h₀ : height x₀ ≤ Rmin := by
    simpa only [mem_closedBall, dist_zero_right] using (interior_subset hinter.choose_spec).2
  let hh := sub_powers_intrinsic_ball_family m hc hi hα hp hactive hmax
  refine powerMeasureExhaustion ref hα hp hactive hmax (hk_subdomain_norm_lipschitz Ω)
    (subdomainReference_closedBall_ne_top m hΩ) (Rmin := Rmin) ?_ ?_ ?_ x₀ h₀ hh.choose hh.choose_spec
  · exact fun R hR ↦ shkNested_finiteMeasure Ω R hΩ m (hk_ball_subdomain_geometry hΩ hc hinter hR).1
  · exact fun R hR ↦ shkNested_compactSpace Ω R (hk_ball_subdomain_geometry hΩ hc hinter hR).1
  · intro R hR
    obtain ⟨hK, hcv, hiK⟩ := hk_ball_subdomain_geometry hΩ hc hinter hR
    exact shkNested_isOpenPosMeasure Ω R hΩ m hK hcv hiK

local notation "J" => powerEuclideanExhaustion m hc hi hα hp hactive hmax

/-- The sets, tail, core, first radius and projection constants of the constructed exhaustion. -/
theorem powerEuclideanExhaustion_parameters :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    (J).XR = shkExhaustionXR height ∧ (J).tail = shkExhaustionTail height ∧ (J).Rmin = hkEuclideanRmin hi ∧
      (J).core = boundedPowerCore (m.comap Subtype.val) height (hkEuclideanRmin hi) ∧
      (J).δ = Real.pi / 2 ∧ (J).Kt = 2 * (2 ^ P - 1) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Recovery by the actual bounded compactly supported core, including at a singular or
infinite-energy probability. -/
theorem sub_powers_core_recovery (ν : SHKMeasure Ω) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ x : ℕ → SHKMeasure Ω, (∀ n, x n ∈ boundedPowerCore (m.comap Subtype.val) height (hkEuclideanRmin hi) ∩
      locallyRegularPowerCore (m.comap Subtype.val) hα hp (hk_subdomain_norm_lipschitz Ω).continuous
        (Rmin := hkEuclideanRmin hi)) ∧ Tendsto x atTop (𝓝 ν) ∧ Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (φ ν)) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hinter := (hkEuclideanRmin_spec hi).2
  let x₀ : Ω := ⟨hinter.choose, (interior_subset hinter.choose_spec).1⟩
  apply boundedPowerCore_regular_recovery ref hα hp (hk_subdomain_norm_lipschitz Ω).continuous _ _ _
    (subdomainReference_closedBall_ne_top m hΩ) hactive hmax x₀ _ ν
  · exact fun R hR ↦ shkNested_finiteMeasure Ω R hΩ m (hk_ball_subdomain_geometry hΩ hc hinter hR).1
  · exact fun R hR ↦ shkNested_compactSpace Ω R (hk_ball_subdomain_geometry hΩ hc hinter hR).1
  · intro R hR
    obtain ⟨hK, hcv, hiK⟩ := hk_ball_subdomain_geometry hΩ hc hinter hR
    exact shkNested_isOpenPosMeasure Ω R hΩ m hK hcv hiK
  · simpa only [mem_closedBall, dist_zero_right] using (interior_subset hinter.choose_spec).2

/-- Theorem `sub:powers-unbdd` on actual probabilities. The exhaustion and finite-energy
minimisers are constructed. The last estimate uses topological support and a density cap. -/
theorem sub_powers_unbdd_euclidean :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ S : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ x ∈ sublevel φ c, ∀ y ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-powerLam P c * t) * dist x y) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ ν ∈ dom φ, LocallyLipschitzOn (Ioi 0) (fun t ↦ S t ν) ∧ ∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ S t ν) 0 T ∧
        MemLp (metricSpeed (fun t ↦ S t ν)) 2 (volume.restrict (Ioc 0 T)) ∧
        (∫ r in (0 : ℝ)..T, metricSpeed (fun t ↦ S t ν) r ^ 2) ≤ (φ ν).toReal - (φ (S T ν)).toReal) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure Ω, IsBaseSolution φ c (powerLam P c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν ∈ dom φ, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 12 * (-powerLam P (φ ν).toReal) * τ ≤ 1 →
        2 ^ (P + 6) * τ * (φ ν).toReal ≤ 1 → (∃ U : ℕ → SHKMeasure Ω, U 0 = ν ∧ IsMMScheme φ τ U) ∧
        ∀ U : ℕ → SHKMeasure Ω, IsMMScheme φ τ U → U 0 = ν → ∀ T t : ℝ, t ∈ Icc (0 : ℝ) T →
          dist (S t ν) (piecewiseConstant τ U t) ≤ rateConst T (-powerLam P (φ ν).toReal) *
            Real.sqrt (φ ν).toReal * τ ^ ((1 : ℝ) / 4) ∧
          ∀ w : ℝ → SHKMeasure Ω, IsGeodesicInterpolant τ U w → dist (S t ν) (w t) ≤
            rateConst T (-powerLam P (φ ν).toReal) * Real.sqrt (φ ν).toReal * τ ^ ((1 : ℝ) / 4) +
              Real.sqrt (2 * τ * (φ ν).toReal)) ∧
      (∀ S' : ℝ → SHKMeasure Ω → SHKMeasure Ω,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      ∀ (ν : SHKMeasure Ω) (M R₀ : ℝ), ν.toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val →
        (∀ᵐ x ∂(m.comap Subtype.val), measureDensity ν.toHKMeasure (m.comap Subtype.val) x ≤ M) →
        ν.toProbabilityMeasure.toMeasure.support ⊆ hkExhaustionSet height R₀ →
        ∀ T : ℝ, 0 < T → ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
          ∀ t ∈ Icc (0 : ℝ) T, dist ((J).S R t ν) (S t ν) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : Nonempty Ω := (hi.mono interior_subset).to_subtype
  let : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hSL := sub_powerSL_subdomain m hΩ hα hp hactive hmax
  obtain ⟨S, hS, hcon, hsemi, hdecr, hbase, hscheme, hu, hrate⟩ := sub_powers_unbdd J hlsc hSL
  refine ⟨S, hS, hcon, hsemi, hdecr, sub_abstract_regularity (J).neverBot hlsc hS, hbase, ?_, hu, ?_⟩
  · intro ν hν τ hτ hτ₁ hsmall hpow
    have he := (sub_resolvent_measure_subdomain m hΩ hα (fun i ↦ (hp i).le)
      (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) hmax ν hτ hν hpow).2.2.2
    exact ⟨he, (hscheme ν hν τ hτ hτ₁ hsmall).2⟩
  · intro ν M R₀ hac hM hs T hT
    let R' := max R₀ (hkEuclideanRmin hi)
    have hxr : ν ∈ shkExhaustionXR height R₀ :=
      (hkExhaustionXR_iff_support (μ := ν.toHKMeasure) (hk_subdomain_norm_lipschitz Ω).continuous).mpr hs
    have hxr' : ν ∈ shkExhaustionXR height R' := shkExhaustionXR_mono height (le_max_left _ _) hxr
    obtain ⟨hXR, _, hmin, hcore, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
    have hcore' : ν ∈ (J).core := hcore ▸ ⟨⟨R', le_max_right _ _, hxr'⟩, hac,
      max M 0, le_max_right _ _, hM.mono fun _ hx ↦ hx.trans (le_max_left _ _)⟩
    obtain ⟨C₂, R₁, hC₂, hR₁, h₁, hh⟩ := hrate R' (hmin ▸ le_max_right _ _) ν
      ⟨hcore', hXR ▸ hxr'⟩ T hT
    exact ⟨C₂, R₁, hC₂, (le_max_left _ _).trans hR₁, h₁, hh⟩

include hi

/-- The flow of `sub:powers-unbdd` extends to every probability on a closed convex Euclidean
domain with nonempty interior. At every positive time it has finite power energy, with
the explicit estimate on each finite-energy observer's ball. Author: codex. -/
theorem sub_powers_unbdd_regularizing_extension :
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : Nonempty Ω := (hi.mono interior_subset).to_subtype
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hn (ν : SHKMeasure Ω) : 0 ≤ φ ν := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  obtain ⟨_, _, _, hcore, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hdense : Dense (dom φ) := by
    intro ν
    obtain ⟨u, hu, hlim, _⟩ := sub_powers_core_recovery m hc hi hα hp hactive hmax ν
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ (J).core_dom (hcore ▸ (hu n).1))
  obtain ⟨S, hS, _, hsemi, _⟩ := sub_powers_unbdd_euclidean m hc hi hα hp hactive hmax
  obtain ⟨F, hF, hunique⟩ := linear_sublevel_extension_of_powerLam
    ((zero_lt_one.trans (hp hactive.choose)).trans_le (hmax hactive.choose)) hlsc hn hdense hS hsemi
  exact ⟨S, F, hS, hF, hunique⟩

end EVIPaper.Sec8

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2

/-- Corollary 8.13 (`sub:powers-measure-data`). On every closed convex Euclidean
domain with nonempty interior, the finite-energy power flow extends uniquely by
continuity to all probabilities. At positive times its density lies in `Lᴾ` for
the largest exponent `P`, it satisfies the local energy bound, and every shift
satisfies the integrated EVI at each admissible level. — codex -/
theorem sub_powers_measure_data {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι] [Nonempty ι]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    let P := Finset.univ.sup' Finset.univ_nonempty p
    let A := P * 2 ^ (P + 1)
    let ref := (volume : Measure V).comap (Subtype.val : Ω → V)
    letI : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet volume
    let φ := powerEuclideanEnergy (Ω := Ω) volume (fun i ↦ (hα i).le) hp
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 A 0 ∧
      (∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t) ∧
      (∀ ν t, 0 < t → (F t ν).toProbabilityMeasure.toMeasure ≪ ref ∧
        MemLp (measureDensity (F t ν).toHKMeasure ref) (ENNReal.ofReal P) ref) ∧
      (∀ ν, ∀ w ∈ dom φ, dist ν w ^ 2 < 1 / A → ∀ t > 0,
        φ (F t ν) ≤ ((3 * (φ w).toReal + dist ν w ^ 2 / t : ℝ) : EReal)) ∧
      (∀ ν s, 0 < s → ∀ c : ℝ, φ (F s ν) ≤ (c : EReal) → ∀ w ∈ sublevel φ c,
        ∀ a b : ℝ, 0 ≤ a → a < b → EVIInequality φ (-(A * c)) (fun h ↦ F (s + h) ν) w a b) := by
  intro P A ref φ
  let _ : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet volume
  have hmax (i : ι) : p i ≤ P := Finset.le_sup' p (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
  have hP : 0 < P := (zero_lt_one.trans (hp j)).trans_le (hmax j)
  obtain ⟨S, F, hS, hF, hunique⟩ := sub_powers_unbdd_regularizing_extension volume hc hi
    (fun i ↦ (hα i).le) hp ⟨j, hα j⟩ hmax
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top volume hΩ) (fun i ↦ (hα i).le) (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hn (ν : SHKMeasure Ω) : 0 ≤ φ ν :=
    powerRelaxedEnergy_nonneg ref (fun i ↦ (hα i).le) (fun i ↦ (hp i).le) ν.toHKMeasure
  refine ⟨S, F, hS, hF, hunique, ?_, ?_, ?_⟩
  · intro ν t ht
    exact (powerEuclideanEnergy_mem_dom_iff_memLp volume (fun i ↦ (hα i).le) hp
      hmax ⟨j, hα j, hj.symm⟩ (F t ν)).mp (hF.enters ν (mem_univ ν) t ht)
  · intro ν w hw hdist t ht
    exact hF.power_energy_all_time hP hlsc hn (fun z hz ↦ (hS z hz).2) hw hdist ht
  · intro ν s hs c hlevel
    have hshift := hF.shift_solution (fun z hz ↦ (hS z hz).2) (mem_univ ν) hs
    have hc₀ : 0 ≤ c := EReal.coe_nonneg.mp ((hn _).trans hlevel)
    simpa only [powerLam_of_nonneg P hc₀, A] using
      hshift.evi c (by simpa only [add_zero] using hlevel)

end EVIPaper.Sec8

/-! ### Uniform dependence in (sub:eq-cauchy) and Theorem `sub:powers-unbdd`(v) (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology Sec2 Sec5 Sec6 Sec7

/-- The coefficient in the uniform probability tail (sub:eq-tight). -/
noncomputable def powerTailConstant (ω T : ℝ) : ℝ :=
  Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω)

/-- A common starting radius for all compactly supported probabilities with upper density
cap `M` and support radius `R₀`, where `ω = E′(M)`. -/
noncomputable def powerFlowRateRadius (ω T R₀ : ℝ) : ℝ :=
  max (max (R₀ + 1) (2 * R₀)) (2 * powerTailConstant ω T)

/-- A radius comparison coefficient depending only on the time, exponent bound and `E′(M)`. -/
noncomputable def powerFlowRateConstant (P ω T : ℝ) : ℝ :=
  let Kt := 2 * (2 ^ P - 1)
  Real.sqrt (compConst T (powerLam P ((1 + Kt / 2) * ω)) (Real.pi / 2) (Kt * ω) *
    (5 * powerTailConstant ω T + ω))

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (hactive : ∃ i, 0 < α i)
  {P : ℝ} (hmax : ∀ i, p i ≤ P)

local notation "height" => (fun x : Ω ↦ ‖(x : V)‖)
local notation "φ" => powerEuclideanEnergy (Ω := Ω) m hα hp
local notation "J" => powerEuclideanExhaustion m hc hi hα hp hactive hmax

/-- The common, explicit (sub:eq-cauchy) bound for every density at most `M` supported in
the initial ambient ball. The bounds remain valid when the larger radius equals the smaller one. -/
theorem sub_powers_cauchy_euclidean {ν : SHKMeasure Ω} {M R₀ T t R R' : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val) (hM : 0 ≤ M)
    (hcap : letI := sigmaFinite_subdomainReference hΩ.measurableSet m
      ∀ᵐ x ∂(m.comap Subtype.val), measureDensity ν.toHKMeasure (m.comap Subtype.val) x ≤ M)
    (hs : ν.toProbabilityMeasure.toMeasure.support ⊆ hkExhaustionSet height R₀)
    (hR : powerFlowRateRadius (powerE' α p M) T R₀ ≤ R)
    (hRR : R ≤ R') (ht : t ∈ Icc 0 T) :
    dist ((J).S R t ν) ((J).S R' t ν) ≤ powerFlowRateConstant P (powerE' α p M) T * R ^ (-(1 / 6) : ℝ) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ω := powerE' α p M
  let C₁ := powerTailConstant ω T
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁, powerTailConstant]; positivity
  have hω : 0 ≤ ω := powerE'_nonneg hα (fun i ↦ (hp i).le) hM
  obtain ⟨⟨hbody, htwo⟩, htailR⟩ := (by simpa only [powerFlowRateRadius, max_le_iff] using hR)
  obtain ⟨z, hz⟩ := (Measure.nonempty_support (μ := ν.toProbabilityMeasure.toMeasure)
    (NeZero.ne _)).mono hs
  have hnorm : ‖(z : V)‖ ≤ R₀ := hz
  have hmin := (hkEuclideanRmin_le_of_nonempty_ball hc hi ⟨z, z.property, hnorm⟩).trans hbody
  have hinner : R₀ ≤ R := by linarith
  have h₁ : 1 ≤ R := by linarith [norm_nonneg (z : V)]
  have hRpos := zero_lt_one.trans_le h₁
  have hxr : ν ∈ shkExhaustionXR height R₀ :=
    (hkExhaustionXR_iff_support (μ := ν.toHKMeasure) (hk_subdomain_norm_lipschitz Ω).continuous).mpr hs
  have hmem := shkExhaustionXR_mono height hinner hxr
  have hlevel : φ ν ≤ (ω : EReal) := powerSHKEnergy_le_of_supported_cap ref hα hp
    (hk_subdomain_norm_lipschitz Ω).continuous (fun r hr ↦ shkNested_finiteMeasure Ω r hΩ m
      (hk_ball_subdomain_geometry hΩ hc (hkEuclideanRmin_spec hi).2 hr).1) hmin hmem hac hM hcap
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp SHKMeasure.lipschitzWith_toHKMeasure.continuous
  obtain ⟨hXR, _, hminEq, _, hδ, hKt⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hh : C₁ / R ≤ 1 / 2 := (div_le_iff₀ hRpos).mpr (by change 2 * C₁ ≤ R at htailR; linarith)
  have htail (s : ℝ) (h : s ∈ Icc 0 T) : (J).tail R ((J).S R' s ν) ≤ C₁ / R := by
    let hfamily := sub_powers_intrinsic_ball_family m hc hi hα hp hactive hmax
    exact (hfamily.choose_spec R' (hmin.trans hRR)).tail_extend ref hα hp (hk_subdomain_norm_lipschitz Ω)
      hxr (hinner.trans hRR) hac hM hcap hRpos htwo h
  have he := (J).compare_at_level hlsc (hminEq ▸ hmin) hRR h₁ (hXR ▸ hmem) hω hlevel hC₁ hh htail ht
  rw [hδ, hKt, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)] at he
  exact he

/-- The `R^(-1/6)` rate from each compact power flow to the unique ambient flow. All
initial densities with the same cap and support radius share the coefficient and threshold. -/
theorem sub_powers_unbdd_rate_euclidean {S : ℝ → SHKMeasure Ω → SHKMeasure Ω}
    (hS : ∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν))
    {ν : SHKMeasure Ω} {M R₀ T t R : ℝ}
    (hac : ν.toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val) (hM : 0 ≤ M)
    (hcap : letI := sigmaFinite_subdomainReference hΩ.measurableSet m
      ∀ᵐ x ∂(m.comap Subtype.val), measureDensity ν.toHKMeasure (m.comap Subtype.val) x ≤ M)
    (hs : ν.toProbabilityMeasure.toMeasure.support ⊆ hkExhaustionSet height R₀)
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hR : powerFlowRateRadius (powerE' α p M) T R₀ ≤ R) :
    dist ((J).S R t ν) (S t ν) ≤ powerFlowRateConstant P (powerE' α p M) T * R ^ (-(1 / 6) : ℝ) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  obtain ⟨G, _, _, _, _, _, _, _, hu, hrate⟩ := sub_powers_unbdd_euclidean m hc hi hα hp hactive hmax
  obtain ⟨C, q, _, _, _, hq⟩ := hrate ν M R₀ hac hcap hs T hT
  have hconv : Tendsto (fun Q : ℝ ↦ (J).S Q t ν) atTop (𝓝 (G t ν)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ((eventually_ge_atTop q).mono fun Q hQ ↦ hq Q hQ t ht)
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C
  have hxR : ν ∈ shkExhaustionXR height R₀ :=
    (hkExhaustionXR_iff_support (μ := ν.toHKMeasure) (hk_subdomain_norm_lipschitz Ω).continuous).mpr hs
  obtain ⟨_, _, _, hcor, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hxd : ν ∈ dom φ := (J).core_dom (hcor ▸ ⟨⟨max R₀ (hkEuclideanRmin hi), le_max_right _ _,
    shkExhaustionXR_mono height (le_max_left _ _) hxR⟩, hac, M, hM, hcap⟩)
  rw [hu S hS ν hxd t ht.1]
  apply le_of_tendsto (tendsto_const_nhds.dist hconv)
  exact (eventually_ge_atTop R).mono fun Q hQ ↦ sub_powers_cauchy_euclidean m hc hi hα hp hactive hmax
    hac hM hcap hs hR hQ ht

end EVIPaper.Sec8

/-! ### Full bounded-domain power theorem (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Sec2 Sec5

/-- Theorem `sub:powers-compact` (i)–(iv) on actual probabilities, together with the tail
bound for the same compact flow. The rate is uniform on `[0,T]` for the piecewise constant
curve and every geodesic interpolant, including at `T = 0`. -/
theorem sub_powers_compact_euclidean {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (hactive : ∃ i, 0 < α i) {P : ℝ} (hmax : ∀ i, p i ≤ P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∃ S : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ c : ℝ, ∀ ν ∈ sublevel φ c, ∀ η ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν) (S t η) ≤ Real.exp (-powerLam P c * t) * dist ν η) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, LocallyLipschitzOn (Ioi 0) (fun t ↦ S t ν) ∧ ∀ T : ℝ, 0 ≤ T →
        AbsolutelyContinuousOnInterval (fun t ↦ S t ν) 0 T ∧
        MemLp (metricSpeed (fun t ↦ S t ν)) 2 (volume.restrict (Ioc 0 T)) ∧
        (∫ r in (0 : ℝ)..T, metricSpeed (fun t ↦ S t ν) r ^ 2) ≤ (φ ν).toReal - (φ (S T ν)).toReal) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure K, IsBaseSolution φ c (powerLam P c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν ∈ dom φ, let c := (φ ν).toReal
        let ℓ := P * 2 ^ (P + 1) * c
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 → 12 * ℓ * τ ≤ 1 →
          (∃ U : ℕ → SHKMeasure K, U 0 = ν ∧ IsMMScheme φ τ U) ∧
          ∀ U : ℕ → SHKMeasure K, IsMMScheme φ τ U → U 0 = ν → ∀ T : ℝ, 0 ≤ T →
            let d := rateConst T ℓ * Real.sqrt c * τ ^ ((1 : ℝ) / 4)
            sSup ((fun t ↦ dist (S t ν) (piecewiseConstant τ U t)) '' Icc 0 T) ≤ d ∧
            ∀ w : ℝ → SHKMeasure K, IsGeodesicInterpolant τ U w →
              sSup ((fun t ↦ dist (S t ν) (w t)) '' Icc 0 T) ≤ d + Real.sqrt (2 * τ * c)) ∧
      (∀ S' : ℝ → SHKMeasure K → SHKMeasure K,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      ∀ (ν : SHKMeasure K) (M : ℝ), ν.toProbabilityMeasure.toMeasure ≪ ref →
        (∀ᵐ z ∂ref, measureDensity ν.toHKMeasure ref z ≤ M) → ∀ R₀ : ℝ,
        ν.toProbabilityMeasure.toMeasure.support ⊆ (Subtype.val : K → V) ⁻¹' closedBall 0 R₀ →
        ∀ T : ℝ, 0 ≤ T → ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ →
          sSup ((fun t ↦ (S t ν).toProbabilityMeasure.toMeasure.real ((Subtype.val : K → V) ⁻¹' (ball 0 ρ)ᶜ)) ''
            Icc 0 T) ≤ powerTailConstant (powerE' α p M) T / ρ := by
  intro hspace ref hfin φ
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  have hnonneg (ν : SHKMeasure K) : 0 ≤ φ ν := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hbot : NeverBot φ := fun ν ↦ (EReal.bot_lt_zero.trans_le (hnonneg ν)).ne'
  have hSL := sub_powerSL_subdomain m hK.isClosed hα hp hactive hmax
  obtain ⟨S, hs⟩ := sub_powers_compact_tight m hK hc hi hα hp hactive hmax
  refine ⟨S, hs.solution, fun ν hν _ _ ha hab ↦ (hs.solution ν hν).2.energy_antitone hbot hlsc ha hab,
    hs.contraction, hs.semigroup, sub_abstract_regularity hbot hlsc hs.solution, ?_, ?_, hs.unique, hs.tail⟩
  · intro c u hu t ht
    obtain ⟨h₀, hsol⟩ := hs.solution (u 0) (sublevel_subset_dom φ c (hu.mem 0 le_rfl))
    have hbase := hsol.isBaseSolution (c := c) (by rw [h₀]; exact hu.mem 0 le_rfl)
    exact hu.eq_of_init hbot hlsc hbase h₀.symm ht
  · intro ν hν c ℓ τ hτ hτ₁ hsmall
    have hℓ : -powerLam P (φ ν).toReal = ℓ := by rw [powerLam_of_nonneg P (EReal.toReal_nonneg (hnonneg ν)), neg_neg]
    refine ⟨cp_scheme_shk ref hE hτ ν hν, ?_⟩
    intro U hU hU₀ T hT d
    have hdist (t : ℝ) (ht : t ∈ Icc 0 T) := sub_mm_flow hlsc hSL hnonneg hs.solution hs.semigroup
      hν hτ hτ₁ (hℓ ▸ hsmall) hU hU₀ ht
    constructor
    · apply csSup_le ((nonempty_Icc.mpr hT).image _)
      rintro _ ⟨t, ht, rfl⟩
      simpa only [hℓ] using (hdist t ht).1
    · intro w hw
      apply csSup_le ((nonempty_Icc.mpr hT).image _)
      rintro _ ⟨t, ht, rfl⟩
      simpa only [hℓ] using (hdist t ht).2 w hw

/-- Finite power energy on a sigma-finite reference reconstructs the probability
from its density and gives all the moments used by the pressure. — codex -/
theorem powerSHKEnergy_finite_density_data {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (ref : Measure X) [SigmaFinite ref] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    (μ : SHKMeasure X) (hμ : μ ∈ dom (powerSHKEnergy ref hα hp)) :
    let ρ := measureDensity μ.toHKMeasure ref
    μ.toProbabilityMeasure.toMeasure ≪ ref ∧
      μ.toProbabilityMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ref ∧ (∫ x, ρ x ∂ref) = 1 ∧
      (∀ i, Integrable (fun x ↦ ρ x ^ p i) ref) ∧
      (powerSHKEnergy ref hα hp μ).toReal = ∫ x, powerE α p (ρ x) ∂ref := by
  intro ρ
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hP0 : 0 < P := zero_lt_one.trans hP
  obtain ⟨hac, hlp⟩ := (powerRelaxedEnergy_mem_dom_iff_memLp ref hα (fun i ↦ (hp i).le)
    hP hmax ⟨j, hj, hjP⟩ μ.toHKMeasure).mp hμ
  have hwith : μ.toProbabilityMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    change (μ.toHKMeasure.toFiniteMeasure : Measure X) = _
    rw [withDensity_congr_ae (measureDensity_ae μ.toHKMeasure ref), Measure.withDensity_rnDeriv_eq _ _ hac]
  have hm : Measurable ρ := measureDensity_measurable μ.toHKMeasure ref
  have hr (x : X) : 0 ≤ ρ x := measureDensity_nonneg μ.toHKMeasure ref x
  have hi : Integrable ρ ref := Measure.integrable_toReal_rnDeriv
  have hiP : Integrable (fun x ↦ ρ x ^ P) ref := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hr _), ENNReal.toReal_ofReal hP0.le] using
      (integrable_norm_rpow_iff hm.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hP0)
        ENNReal.ofReal_ne_top).mpr hlp
  have hq (i : ι) : Integrable (fun x ↦ ρ x ^ p i) ref :=
    (hi.add hiP).mono' (hm.pow_const _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr x) _)]
      exact rpow_le_add (hr x) (hp i).le (hmax i))
  refine ⟨hac, hwith, hm, hr, hi, probability_density_integral ref hac, hq, ?_⟩
  have h := relaxedEnergy_ac_eq_integral_of_guard (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
    ref μ.toHKMeasure (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top)
    hac (integrable_finsetSum _ fun i _ ↦ (hq i).const_mul (α i))
  exact congrArg EReal.toReal h

/-- Finite spherical power energy gives a probability density, all its power moments,
and the ordinary integral formula. No upper density bound is imposed. -/
theorem powerGrowth_finite_density_data {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (m : Measure X) [IsFiniteMeasure m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j)
    (hjP : p j = P) (μ : SHKMeasure X) (hμ : μ ∈ dom (powerGrowthEnergy m hα hp)) :
    let ρ := measureDensity μ.toHKMeasure m
    Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ m ∧ (∫ x, ρ x ∂m) = 1 ∧
      (∀ i, Integrable (fun x ↦ ρ x ^ p i) m) ∧
      (powerGrowthEnergy m hα hp μ).toReal = ∫ x, powerE α p (ρ x) ∂m := by
  exact (powerSHKEnergy_finite_density_data m hα hp hmax ⟨j, hj, hjP⟩ μ hμ).2.2

/-- On the finite-energy domain the Radon–Nikodym density reconstructs the whole probability. -/
theorem powerGrowth_measure_eq_density {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (m : Measure X) [IsFiniteMeasure m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j)
    (hjP : p j = P) (μ : SHKMeasure X) (hμ : μ ∈ dom (powerGrowthEnergy m hα hp)) :
    μ.toProbabilityMeasure.toMeasure = m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity μ.toHKMeasure m x)) := by
  exact (powerSHKEnergy_finite_density_data m hα hp hmax ⟨j, hj, hjP⟩ μ hμ).2.1

set_option maxHeartbeats 1100000 in
open Filter Topology in
/-- Formula (4.3) for the relaxed energy itself. Each perturbation is an actual
probability pushforward and its energy is computed at every finite-energy density. -/
theorem powerGrowth_pressure_first_variation {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    HasPressureFirstVariation ref (powerGrowthEnergy ref hα hp)
      (fun μ x ↦ powerPressure α p (measureDensity μ.toHKMeasure ref x)) := by
  classical
  intro hspace ref hfin μ hμ ξ hξ
  let r := measureDensity μ.toHKMeasure ref
  let φ := powerGrowthEnergy ref hα hp
  let T (t : ℝ) (x : V) := x + t • ξ x
  let A (t : ℝ) (x : V) := (1 : V →L[ℝ] V) + t • fderiv ℝ ξ x
  let F (t : ℝ) := if h : MapsTo (T t) K K then h.restrict (T t) K K else id
  let G (t : ℝ) := ∑ i, α i * ∫ x : K, r x ^ p i * pressureJac ξ t x ^ (1 - p i) ∂ref
  let ν (t : ℝ) := SHKMeasure.mk (μ.toProbabilityMeasure.map (F t))
  obtain ⟨hm, hr, _, _, hi, he⟩ := powerGrowth_finite_density_data ref hα hp hmax j hj hjP μ hμ
  have hdata : μ.toHKMeasure.toFiniteMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (r x)) :=
    powerGrowth_measure_eq_density ref hα hp hmax j hj hjP μ hμ
  have hder (t : ℝ) (x : V) : HasFDerivAt (T t) (A t x) x := by
    exact (hasFDerivAt_id x).fun_add ((hξ.1.differentiable (by norm_num) x).hasFDerivAt.const_smul t)
  have hAcont (t : ℝ) : Continuous (A t) :=
    (continuous_const (y := (1 : V →L[ℝ] V))).add ((hξ.1.continuous_fderiv (by norm_num)).const_smul t)
  have hJ (t : ℝ) : ContinuousOn (fun x ↦ (A t x).det) K :=
    ((contDiff_det_endomorphism V (n := 1)).continuous.comp (hAcont t)).continuousOn
  have hmove : ∀ᶠ t in 𝓝 (0 : ℝ), Measurable (F t) ∧
      (∀ x : K, (F t x : V) = T t x) ∧ φ (ν t) = (G t : EReal) := by
    filter_upwards [eventually_pressure_deformation hK hc hξ] with t ht
    obtain ⟨hmap, hinj, hbound⟩ := ht
    have hF : F t = hmap.restrict (T t) K K := dite_eq_left hmap
    have hT : ContinuousOn (T t) K := fun x _ ↦ (hder t x).continuousAt.continuousWithinAt
    have hfm : Measurable (F t) := hF ▸ (hT.domRestrict.subtype_mk _).measurable
    have hpos (x : V) (hx : x ∈ K) : 0 < (A t x).det := (by norm_num : (0 : ℝ) < 1/2).trans (hbound x hx)
    obtain ⟨w, hw, hw0, hout, hmoment⟩ := pressure_pushforward_moments m hK
      (fun x _ ↦ (hder t x).hasFDerivWithinAt) hinj hmap hpos (hJ t) hm hr
    have hν : (ν t).toHKMeasure.toFiniteMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
      change μ.toProbabilityMeasure.toMeasure.map (F t) = _
      change μ.toHKMeasure.toFiniteMeasure.toMeasure.map (F t) = _
      rw [hdata, hF]
      exact hout
    have heqw : measureDensity (ν t).toHKMeasure ref =ᵐ[ref] w := by
      filter_upwards [Measure.rnDeriv_withDensity ref hw.ennreal_ofReal] with x hx
      change ((ν t).toHKMeasure.toFiniteMeasure.toMeasure.rnDeriv ref x).toReal = w x
      rw [hν, hx, ENNReal.toReal_ofReal (hw0 x)]
    have hq (i : ι) := hmoment (p i) (zero_lt_one.trans (hp i))
      (integrable_mul_pressureJac (hi i) hξ.1 hpos (1 - p i))
    have heq : (fun x ↦ powerE α p (measureDensity (ν t).toHKMeasure ref x)) =ᵐ[ref]
        (fun x ↦ powerE α p (w x)) := heqw.mono fun x hx ↦ congrArg (powerE α p) hx
    have hint : Integrable (fun x ↦ powerE α p (w x)) ref :=
      integrable_finsetSum _ fun i _ ↦ (hq i).1.const_mul (α i)
    refine ⟨hfm, fun x ↦ by rw [hF]; rfl, ?_⟩
    have hv := relaxedEnergy_ac_eq_integral (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
      ref (ν t).toHKMeasure (hν ▸ withDensity_absolutelyContinuous _ _) (hint.congr heq.symm)
    change φ (ν t) = _ at hv
    rw [hv, integral_congr_ae heq]
    congr 1
    change (∫ x, ∑ i, α i * w x ^ p i ∂ref) = _
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (hq i).1.const_mul (α i))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, (hq i).2]; rfl
  have hzero : (φ μ).toReal = G 0 := by
    rw [he]
    unfold G
    simp only [pressureJac, zero_smul, add_zero, show (1 : V →L[ℝ] V).det = 1 from LinearMap.det_id,
      Real.one_rpow, mul_one]
    exact integral_finsetSum Finset.univ (fun i _ ↦ (hi i).const_mul (α i)) |>.trans
      (Finset.sum_congr rfl fun i _ ↦ integral_const_mul ..)
  have hd := (power_pressure_jacobian_derivative α p hi hξ.1).neg
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  simp only [neg_neg] at hlim
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [hmove.filter_mono nhdsWithin_le_nhds] with t ht
    exact ⟨ht.1.aemeasurable, ae_of_all _ ht.2.1, (show φ (ν t) < ⊤ by rw [ht.2.2]; exact EReal.coe_lt_top _)⟩
  · apply hlim.congr'
    filter_upwards [hmove.filter_mono nhdsWithin_le_nhds] with t ht
    change slope (-G) 0 t = ((φ μ).toReal - (φ (ν t)).toReal) / t
    rw [ht.2.2, EReal.toReal_coe, hzero, slope_fun_def_field]
    simp only [Pi.neg_apply, sub_zero]
    ring

open scoped RealInnerProductSpace in
/-- Lemma 4.1 for the concrete power energy. The pressure has an integrable distributional
gradient on the interior, represented by the density times an L² field for the probability. -/
theorem powerGrowth_pressure_weak_gradient {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ μ ∈ dom φ, metricSlope φ μ < ⊤ →
      let r := measureDensity μ.toHKMeasure ref
      let w := fun x ↦ powerPressure α p (r x)
      Integrable w ref ∧ ∃ v : Lp V 2 μ.toProbabilityMeasure.toMeasure,
        ‖v‖ ≤ (metricSlope φ μ).toReal ∧ Integrable (fun x ↦ r x • v x) ref ∧
        (∫ x, ‖r x • v x‖ ∂ref) ≤ (metricSlope φ μ).toReal ∧
        ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref w ξ = ∫ x : K, ⟪r x • v x, ξ x⟫ ∂ref := by
  intro hspace ref hfin φ μ hμ hs r w
  obtain ⟨hm, hr, _, _, hi, _⟩ := powerGrowth_finite_density_data ref hα hp hmax j hj hjP μ hμ
  have hw : Integrable w ref := integrable_finsetSum _ fun i _ ↦ (hi i).const_mul (α i * (p i - 1))
  exact ⟨hw, pressure_weak_gradient_le_shk_slope (powerGrowth_pressure_first_variation m hK hc hα hp hmax j hj hjP)
    (powerGrowth_neverBot ref hα hp) hμ hs hw hm hr (powerGrowth_measure_eq_density ref hα hp hmax j hj hjP μ hμ)⟩

/-- D2–D3 Theorem 4.1, on all spherical probabilities of a compact convex Euclidean domain.
The remaining spatial analysis input is the domain Sobolev inequality. The flow, its dense domain, the dissipation exponent,
the time-integrable smoothing and the unique extension are derived. Author: codex. -/
theorem sub_powers_compact_regularizing_extension {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ}
    (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) {CS κ : ℝ}
    (hCS : 0 < CS) (hκ : 0 ≤ κ) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    let k := 1 + 2 / ((Module.finrank ℝ V : ℝ) * (P - 1))
    HasDomainSobolev ref (Module.finrank ℝ V) CS κ →
    ∃ (A C : ℝ) (S F : ℝ → SHKMeasure K → SHKMeasure K),
      0 ≤ A ∧ 0 < C ∧ HasPowerDissipation φ A C k ∧
      (∀ μ ∈ dom φ, S 0 μ = μ ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t μ)) ∧
      IsRegularizingExtension φ S F (fun t ↦ max A ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) A ((4 / C) ^ (1 / k)) (1 / k)) ∧
      ∀ t ≥ 0, ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ μ ∈ dom φ, G μ = S t μ) → G = F t := by
  intro hspace ref hfin φ k hsob
  let ρ := fun μ : SHKMeasure K ↦ measureDensity μ.toHKMeasure ref
  have hvar := powerGrowth_pressure_first_variation m hK hc hα hp hmax j hj hjP
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  let : ref.IsOpenPosMeasure := Sec6.isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  have hn (ν : SHKMeasure K) : 0 ≤ φ ν := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hbot : NeverBot φ := fun ν ↦ (EReal.bot_lt_zero.trans_le (hn ν)).ne'
  have hdense : Dense (dom φ) := dense_iff_closure_eq.mpr (cp_recovery_shk_domain_closure ref hE)
  have hSL := sub_powerSL_subdomain m hK.isClosed hα hp ⟨j, hj⟩ hmax
  obtain ⟨A, C, hA, hC, hpow⟩ := power_dissipation_of_pressure hd hα hp hmax j hj hjP hbot ρ
    (powerGrowth_finite_density_data ref hα hp hmax j hj hjP)
    (powerGrowth_measure_eq_density ref hα hp hmax j hj hjP) hvar hCS hκ hsob
  obtain ⟨S, hS, _, hcon, hsemi, _⟩ := sub_powers_compact_euclidean m hK hc hi hα hp ⟨j, hj⟩ hmax
  have hP : 1 < P := hjP ▸ hp j
  have hd0 : (0 : ℝ) < Module.finrank ℝ V := Nat.cast_pos.mpr hd
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hL : 0 ≤ P * 2 ^ (P + 1) := by positivity
  obtain ⟨F, hF⟩ := sublevel_extension_of_power_dissipation hlsc hSL hn hdense hA hC hk hL hpow
    hS hsemi (fun x hx ↦ ⟨1, zero_lt_one, fun _ hτ _ ↦ cp_scheme_shk ref hE hτ x hx⟩)
    (fun c hc' x hx y hy t ht ↦ by simpa only [powerLam_of_nonneg P hc', neg_neg] using hcon c x hx y hy t ht)
  exact ⟨A, C, S, F, hA, hC, hpow, hS, hF, fun _ ht _ hG hagree ↦ hF.unique_map hdense ht hG hagree⟩

/-- The compact power flow extends uniquely to all probabilities from its sublevel curvature
bound. The resulting energy estimate is local in the initial data. Author: codex. -/
theorem sub_powers_compact_regularizing_extension_of_linear_sublevels {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 < p i) (hactive : ∃ i, 0 < α i) {P : ℝ} (hmax : ∀ i, p i ≤ P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t := by
  intro hspace ref hfin φ
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : ref.IsOpenPosMeasure := Sec6.isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  have hn (ν : SHKMeasure K) : 0 ≤ φ ν := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hdense : Dense (dom φ) := dense_iff_closure_eq.mpr (cp_recovery_shk_domain_closure ref hE)
  obtain ⟨S, hS, _, _, hsemi, _⟩ := sub_powers_compact_euclidean m hK hc hi hα hp hactive hmax
  obtain ⟨F, hF, hunique⟩ := linear_sublevel_extension_of_powerLam
    ((zero_lt_one.trans (hp hactive.choose)).trans_le (hmax hactive.choose)) hlsc hn hdense hS hsemi
  exact ⟨S, F, hS, hF, hunique⟩

end EVIPaper.Sec8

/-! ### D2–D3, Theorem 4.1(3). Spatial, discrete and positive-time pressure estimates (codex). -/

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2
open scoped ENNReal NNReal RealInnerProductSpace

private theorem shk_isClosed_dominated {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] (η : Measure X) [IsFiniteMeasure η] :
    IsClosed {μ : SHKMeasure X | μ.toProbabilityMeasure.toMeasure ≤ η} := by
  simpa only [one_smul] using
    shk_isClosed_dominated_of_closedBall η (fun _ _ ↦ measure_ne_top η _) 1

/-- D2–D3, spatial part of Theorem 4.1(3). At a bounded finite-energy density of finite
SHK slope, the pressure lies in L∞ and H¹, with the squared gradient bounded by the density
cap times the squared slope. The integral identity specifies the interior weak gradient. -/
theorem powerGrowth_pressure_H1_of_density_bound {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ μ ∈ dom φ, metricSlope φ μ < ⊤ → ∀ M : ℝ, 0 ≤ M →
      let r := measureDensity μ.toHKMeasure ref
      let w := fun x ↦ powerPressure α p (r x)
      (∀ᵐ x ∂ref, r x ≤ M) →
        MemLp w ⊤ ref ∧ MemLp w 2 ref ∧ ∃ g : K → V, MemLp g 2 ref ∧
          (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * (metricSlope φ μ).toReal ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref w ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref := by
  intro hspace ref hfin φ μ hμ hs M hM r w hcap
  obtain ⟨hw, v, hv, hg, _, hid⟩ :=
    powerGrowth_pressure_weak_gradient m hK hc hα hp hmax j hj hjP μ hμ hs
  have hr0 := measureDensity_nonneg μ.toHKMeasure ref
  have hcoef (i : ι) := mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)
  have hwb : ∀ᵐ x ∂ref, ‖w x‖ ≤ powerPressure α p M := by
    filter_upwards [hcap] with x hx
    have hwpos : 0 ≤ w x := powerE_nonneg (p := p) hcoef (hr0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg hwpos]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr0 x) hx (zero_lt_one.trans (hp i)).le) (hcoef i)
  obtain ⟨hmem, hnorm⟩ := density_smul_l2 ref μ.toProbabilityMeasure.toMeasure
    (measureDensity_measurable μ.toHKMeasure ref) hr0
    (powerGrowth_measure_eq_density ref hα hp hmax j hj hjP μ hμ) hcap v hg.aestronglyMeasurable
  exact ⟨memLp_top_of_bound hw.aestronglyMeasurable _ hwb,
    MemLp.of_bound hw.aestronglyMeasurable _ hwb, _, hmem,
    hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hM), hid⟩

section Steps

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]
  (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K)
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
  (j : ι) (hj : 0 < α j) (hjP : p j = P)

include hc hmax j hj hjP

/-- After an exact SHK step from a bounded density, the pressure has an interior L²
gradient controlled by the squared displacement divided by the squared time step.
There is no positive lower bound on the initial density. -/
theorem powerGrowth_pressure_H1_step :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {τ M : ℝ}, 0 < τ → 0 ≤ M → ∀ {μ ν : SHKMeasure K},
      μ.toProbabilityMeasure.toMeasure ≪ ref →
      (∀ᵐ x ∂ref, measureDensity μ.toHKMeasure ref x ≤ M) → IsMMStep φ τ μ ν →
      let r := measureDensity ν.toHKMeasure ref
      let w := fun x ↦ powerPressure α p (r x)
      ν.toProbabilityMeasure.toMeasure ≪ ref ∧ (∀ᵐ x ∂ref, r x ≤ M) ∧
        MemLp w ⊤ ref ∧ MemLp w 2 ref ∧ ∃ g : K → V, MemLp g 2 ref ∧
          (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * (dist μ ν / τ) ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref w ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref := by
  intro hspace ref hfin φ τ M hτ hM μ ν hac hcap hstep r w
  obtain ⟨hνac, hband⟩ := Sec5.cp_density_shk_of_nonneg_cap ref
    (isEnergyDensity_powerE hα (fun i ↦ (hp i).le)) hτ hac hstep hM
    (hcap.mono fun x hx ↦ ⟨measureDensity_nonneg μ.toHKMeasure ref x, hx⟩)
  have hνcap := hband.mono fun _ hx ↦ hx.2
  have hdom : μ ∈ dom φ := (powerGrowth_energy_le_of_cap ref hα hp hac hcap).trans_lt
    (EReal.coe_lt_top _)
  have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hs := Sec5.cp_euler_slope_step hb hτ hstep hdom
  obtain ⟨hw, hw₂, g, hg, hbound, hid⟩ := powerGrowth_pressure_H1_of_density_bound m hK hc
    hα hp hmax j hj hjP ν (hstep.mem_dom hτ hdom) (hs.trans_lt (EReal.coe_lt_top _)) M hM hνcap
  have hs₀ := EReal.toReal_nonneg (metricSlope_nonneg φ ν)
  exact ⟨hνac, hνcap, hw, hw₂, g, hg, hbound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs₀ (metricSlope_toReal_le hs) 2) hM), hid⟩

/-- The discrete time integral of the squared pressure gradient is bounded by twice the
initial density cap times the exact energy drop, uniformly in the step size and horizon. -/
theorem powerGrowth_pressure_scheme_action :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {τ M : ℝ}, 0 < τ → 0 ≤ M → ∀ {U : ℕ → SHKMeasure K}, IsMMScheme φ τ U →
      (U 0).toProbabilityMeasure.toMeasure ≪ ref →
      (∀ᵐ x ∂ref, measureDensity (U 0).toHKMeasure ref x ≤ M) →
      let w := fun n x ↦ powerPressure α p (measureDensity (U (n + 1)).toHKMeasure ref x)
      ∃ g : ℕ → K → V,
        (∀ n, MemLp (w n) ⊤ ref ∧ MemLp (w n) 2 ref ∧ MemLp (g n) 2 ref ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w n) ξ = ∫ x : K, ⟪g n x, ξ x⟫ ∂ref) ∧
        ∀ N, τ * ∑ n ∈ Finset.range N, (∫ x, ‖g n x‖ ^ 2 ∂ref) ≤
          2 * M * ((φ (U 0)).toReal - (φ (U N)).toReal) := by
  intro hspace ref hfin φ τ M hτ hM U hU hac hcap w
  have nodes (n : ℕ) : (U n).toProbabilityMeasure.toMeasure ≪ ref ∧
      ∀ᵐ x ∂ref, measureDensity (U n).toHKMeasure ref x ≤ M := by
    induction n with
    | zero => exact ⟨hac, hcap⟩
    | succ n ih =>
      obtain ⟨ha, hb, _⟩ := powerGrowth_pressure_H1_step m hK hc hα hp hmax j hj hjP hτ hM
        ih.1 ih.2 (hU.step n)
      exact ⟨ha, hb⟩
  have atStep (n : ℕ) := powerGrowth_pressure_H1_step m hK hc hα hp hmax j hj hjP hτ hM
    (nodes n).1 (nodes n).2 (hU.step n)
  choose g hg hbound hid using fun n ↦ (atStep n).2.2.2.2
  refine ⟨g, fun n ↦ ⟨(atStep n).2.2.1, (atStep n).2.2.2.1, hg n, hid n⟩, ?_⟩
  intro N
  have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  calc
    τ * ∑ n ∈ Finset.range N, (∫ x, ‖g n x‖ ^ 2 ∂ref)
        ≤ ∑ n ∈ Finset.range N, (M / τ) * dist (U n) (U (n + 1)) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro n _
          calc _ ≤ τ * (M * (dist (U n) (U (n + 1)) / τ) ^ 2) :=
                 mul_le_mul_of_nonneg_left (hbound n) hτ.le
               _ = _ := by field_simp
    _ ≤ (M / τ) * (2 * τ * ((φ (U 0)).toReal - (φ (U N)).toReal)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hU.sum_dist_sq_le hτ hb N) (div_nonneg hM hτ.le)
    _ = _ := by field_simp

/-- Any bound on the density at one time of a compact power flow persists at all later
times, including when the bounded density vanishes on part of the domain. -/
theorem powerGrowth_density_cap_flow (hi : (interior K).Nonempty) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {s t M : ℝ}, 0 ≤ s → s ≤ t → 0 ≤ M →
      (∀ᵐ x ∂ref, measureDensity (u s).toHKMeasure ref x ≤ M) →
      ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M := by
  intro hspace ref hfin φ u hu s t M hs hst hM hcap
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  let c : ℝ≥0 := ⟨M, hM⟩
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hn (z : SHKMeasure K) : 0 ≤ φ z := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) _
  have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (hn z)).ne'
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  have hdom := hu.mem_dom hs
  have hac : (u s).toProbabilityMeasure.toMeasure ≪ ref := by
    rw [powerGrowth_measure_eq_density ref hα hp hmax j hj hjP (u s) hdom]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨S, hS⟩ := sub_powers_compact_tight m hK hc hi hα hp ⟨j, hj⟩ hmax
  obtain ⟨hz, hsol⟩ := hS.solution (u s) hdom
  have hbase := hu.isBaseSolution_initial hb
  have hr := hsol.isBaseSolution (c := (φ (u 0)).toReal) (by rw [hz]; exact hbase.mem s hs)
  have heq := (hbase.shift hb hlsc hs).eq_of_init hb hlsc hr (by simpa using hz.symm)
    (sub_nonneg.mpr hst)
  have hgen : u t = S (t - s) (u s) := by simpa only [sub_add_cancel] using heq
  have hbound : (u t).toProbabilityMeasure.toMeasure ≤ c • ref := by
    rw [hgen]
    apply sublevel_mem_closed_of_scheme_nodes hlsc (sub_powerSL_subdomain m hK.isClosed hα hp
      ⟨j, hj⟩ hmax) hn hS.solution hS.semigroup hdom
      (fun τ hτ ↦ Sec5.cp_scheme_shk ref hE hτ _ hdom) zero_lt_one
      (C := {ν : SHKMeasure K | ν.toProbabilityMeasure.toMeasure ≤ c • ref})
      (shk_isClosed_dominated (c • ref)) _ ⟨sub_nonneg.mpr hst, (le_rfl : t - s ≤ t - s)⟩
    intro τ hτ _ U h₀ hU n _
    have node (i : ℕ) : (U i).toProbabilityMeasure.toMeasure ≪ ref ∧
        ∀ᵐ x ∂ref, measureDensity (U i).toHKMeasure ref x ≤ M := by
      induction i with
      | zero => simpa only [h₀] using And.intro hac hcap
      | succ i ih =>
        obtain ⟨ha, hd⟩ := Sec5.cp_density_shk_of_nonneg_cap ref hE hτ ih.1 (hU.step i) hM
          (ih.2.mono fun x hx ↦ ⟨measureDensity_nonneg (U i).toHKMeasure ref x, hx⟩)
        exact ⟨ha, hd.mono fun _ hx ↦ hx.2⟩
    exact (Sec5.density_comparison ref (U n).toHKMeasure (node n).1 c).2 (node n).2
  change (u t).toHKMeasure.toFiniteMeasure.toMeasure ≤ c • ref at hbound
  have hrn := toReal_rnDeriv_le_smul_restrict ref (u t).toHKMeasure.toFiniteMeasure.toMeasure ref c
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hbound)
  filter_upwards [hrn, Measure.rnDeriv_self ref] with x hx hself
  change (((u t).toHKMeasure.toFiniteMeasure.toMeasure).rnDeriv ref x).toReal ≤ (c : ℝ)
  simpa [hself] using hx

/-- On a positive-time interval whose initial density is bounded by M, the pressure of the power
flow belongs to H¹ at every time. Its squared gradient norm has the integrable majorant
`M * metricSpeed²`, whose time integral is bounded by the cap times the energy drop. -/
theorem powerGrowth_pressure_H1_flow (hi : (interior K).Nonempty) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b M : ℝ}, 0 < a → a ≤ b → 0 ≤ M →
      (∀ᵐ x ∂ref, measureDensity (u a).toHKMeasure ref x ≤ M) →
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∀ t ∈ Icc a b, MemLp (w t) ⊤ ref ∧ MemLp (w t) 2 ref ∧
        ∃ g : K → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref) ∧
      IntegrableOn (fun t ↦ M * metricSpeed u t ^ 2) (Ioc a b) ∧
      (∫ t in a..b, M * metricSpeed u t ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro hspace ref hfin φ u hu a b M ha hab hM hcap w
  have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref
    (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
  obtain ⟨hs₂, haction⟩ := hu.action_le_energyDrop hb hlsc ha.le hab
  refine ⟨?_, hs₂.integrable_sq.const_mul M, ?_⟩
  · intro t ht
    have ht₀ := ha.trans_le ht.1
    have hs := (hu.isBaseSolution_initial hb).metricSlope_le_metricSpeed hb hlsc ht₀
    obtain ⟨hTop, h₂, g, hg, hnorm, htest⟩ := powerGrowth_pressure_H1_of_density_bound m hK hc
      hα hp hmax j hj hjP (u t) (hu.mem_dom ht₀.le) (hs.trans_lt (EReal.coe_lt_top _)) M hM
      (powerGrowth_density_cap_flow m hK hc hα hp hmax j hj hjP hi hu ha.le ht.1 hM hcap)
    exact ⟨hTop, h₂, g, hg, hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (EReal.toReal_nonneg (metricSlope_nonneg φ _)) (metricSlope_toReal_le hs) 2) hM), htest⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left haction hM

end Steps

end EVIPaper.Sec8

/-! D2–D3 Theorem 3.3. Density after a positive-power spherical minimising step
and its propagation along an exact scheme. Proofs by antigravity, integrated by codex. -/

namespace EVIPaper.Sec8

open MeasureTheory Filter Set PhysicalCone EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped ENNReal NNReal Topology Classical

/-- Derivative quotient limit `((1 - s)^(-P) - 1) / s → P` as `s → 0`, `s ≠ 0`. -/
private theorem tendsto_rpow_neg_sub_one_div (P : ℝ) :
    Tendsto (fun s : ℝ ↦ ((1 - s) ^ (-P) - 1) / s) (𝓝[≠] (0 : ℝ)) (𝓝 P) := by
  have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-P)) P 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' (0 : ℝ))
      simpa using h
    have h2 := h1.rpow_const (p := -P) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
    convert h2 using 1
    norm_num
  have hslope := hd.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [div_eq_inv_mul]

/-- Pure-real algebra for the normalised cosine difference along target shrinking. -/
private theorem cos_sub_normalize_le {cθ t bm am hkν hkη : ℝ}
    (hbm : 0 < bm) (ht1 : t < 1) (hs1 : (1 - t ^ 2) * bm < 1)
    (hhkν : hkν ^ 2 = 2 - 2 * cθ)
    (hgain : (1 - t ^ 2) * bm - 2 * (1 - t) * Real.sqrt (am * bm) ≤ hkν ^ 2 - hkη ^ 2) :
    let s := (1 - t ^ 2) * bm
    cθ - (1 + (1 - s) - hkη ^ 2) / (2 * Real.sqrt (1 - s)) ≤
      ((1 - t) * bm) * (Real.sqrt (1 - s))⁻¹ *
        (Real.sqrt (am * bm) / bm - cθ * ((1 + t) / (1 + Real.sqrt (1 - s)))) := by
  intro s
  have hMpos : 0 < 1 - s := sub_pos.mpr hs1
  have hsqrt_pos : 0 < Real.sqrt (1 - s) := Real.sqrt_pos.mpr hMpos
  have h1p_pos : 0 < 1 + Real.sqrt (1 - s) := by linarith
  have hsqrt_sub : Real.sqrt (1 - s) - 1 = -s / (1 + Real.sqrt (1 - s)) := by
    have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt hMpos.le
    field_simp [h1p_pos.ne']
    nlinarith
  have hnum_le : 2 * cθ * (Real.sqrt (1 - s) - 1) + (s - (hkν ^ 2 - hkη ^ 2)) ≤
      2 * cθ * (Real.sqrt (1 - s) - 1) + 2 * (1 - t) * Real.sqrt (am * bm) := by
    dsimp [s] at *
    linarith only [hgain]
  have hexact : cθ - (1 + (1 - s) - hkη ^ 2) / (2 * Real.sqrt (1 - s)) =
      (2 * cθ * (Real.sqrt (1 - s) - 1) + (s - (hkν ^ 2 - hkη ^ 2))) /
        (2 * Real.sqrt (1 - s)) := by
    rw [hhkν]
    field_simp [hsqrt_pos.ne']
    ring
  rw [hexact]
  refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
  rw [hsqrt_sub]
  dsimp [s]
  have _ : 0 < 1 - t := sub_pos.mpr ht1
  field_simp [hsqrt_pos.ne', h1p_pos.ne', hbm.ne']
  ring

/-- Pure-real algebra for the normalised power energy difference quotient. -/
private theorem energy_diff_quot_le {P t bm Eν Eνt e : ℝ}
    (hbm : 0 < bm) (ht1 : t < 1) (hs0 : 0 < (1 - t ^ 2) * bm)
    (h1 : Eνt ≤ (1 - (1 - t ^ 2) * bm) ^ (-P) * (Eν - e * ((1 - t ^ 2) * bm))) :
    let s := (1 - t ^ 2) * bm
    (Eνt - Eν) / ((1 - t) * bm) ≤
      (1 + t) * (Eν * (((1 - s) ^ (-P) - 1) / s) - e * (1 - s) ^ (-P)) := by
  intro s
  have hden_pos : 0 < (1 - t) * bm := mul_pos (sub_pos.mpr ht1) hbm
  have hsne : s ≠ 0 := hs0.ne'
  let A := Eν * (((1 - s) ^ (-P) - 1) / s) - e * (1 - s) ^ (-P)
  have hA : s * A = (1 - s) ^ (-P) * (Eν - e * s) - Eν := by
    dsimp [A]
    have hmul : s * (((1 - s) ^ (-P) - 1) / s) = (1 - s) ^ (-P) - 1 := mul_div_cancel₀ _ hsne
    calc
      s * (Eν * (((1 - s) ^ (-P) - 1) / s) - e * (1 - s) ^ (-P))
        = Eν * (s * (((1 - s) ^ (-P) - 1) / s)) - e * s * (1 - s) ^ (-P) := by ring
      _ = Eν * ((1 - s) ^ (-P) - 1) - e * s * (1 - s) ^ (-P) := by rw [hmul]
      _ = (1 - s) ^ (-P) * (Eν - e * s) - Eν := by ring
  have hs_fact : s = (1 + t) * ((1 - t) * bm) := by dsimp [s]; ring
  rw [div_le_iff₀ hden_pos]
  calc
    Eνt - Eν ≤ (1 - s) ^ (-P) * (Eν - e * s) - Eν := by linarith only [h1]
    _ = s * A := hA.symm
    _ = ((1 + t) * ((1 - t) * bm)) * A := by rw [hs_fact]
    _ = (1 + t) * A * ((1 - t) * bm) := by ring

section PowerHelpers

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]

/-- `powerE' α p a` is a supporting slope of `powerE α p` at every `a ≥ 0`. -/
theorem isEnergySubgradient_powerE {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {a : ℝ} (ha : 0 ≤ a) :
    IsEnergySubgradient (powerE α p) a (powerE' α p a) := by
  intro r hr
  unfold powerE powerE'
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have ht := rpow_tangent (hp i) hr ha
  have hmul := mul_le_mul_of_nonneg_left ht (hα i)
  linarith

/-- Dilation upper bound on an absolutely continuous finite-energy measure for any exponent cap `P`,
without requiring an active superlinear term. -/
theorem powerRelaxedEnergy_smul_le_of_ac (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) {η : HKMeasure X}
    (hη : η.toFiniteMeasure.toMeasure ≪ m)
    (hfin : powerRelaxedEnergy m hα hp η < ⊤)
    (c : ℝ≥0) (hc : 1 ≤ (c : ℝ)) :
    powerRelaxedEnergy m hα hp ⟨c • η.toFiniteMeasure⟩ < ⊤ ∧
      (powerRelaxedEnergy m hα hp ⟨c • η.toFiniteMeasure⟩).toReal ≤
        (c : ℝ) ^ P * (powerRelaxedEnergy m hα hp η).toReal := by
  let hE := isEnergyDensity_powerE hα hp
  let ηc : HKMeasure X := ⟨c • η.toFiniteMeasure⟩
  have hηc : ηc.toFiniteMeasure.toMeasure ≪ m := by
    change (c • η.toFiniteMeasure.toMeasure) ≪ m
    exact hη.smul_left c
  have hpos_ne_top : energyPositive (powerE α p) m η ≠ ⊤ := by
    intro htop
    have hs : singularMass m η = 0 := by
      simp [singularMass, Measure.singularPart_eq_zero_of_ac hη]
    have hrew : powerRelaxedEnergy m hα hp η = ⊤ := by
      change relaxedEnergy (powerE α p) hE m η _ = ⊤
      rw [relaxedEnergy_of_singularMass_zero _ _ _ _ _ hs, htop,
        energyNegative_powerE m hα η, EReal.coe_ennreal_top, EReal.coe_ennreal_zero, sub_zero]
    exact hfin.ne hrew
  have hmη := energyDensity_measurable hE η m
  have hiη : Integrable (fun x ↦ powerE α p (measureDensity η m x)) m := by
    have h1 := integrable_toReal_of_lintegral_ne_top hmη.ennreal_ofReal.aemeasurable hpos_ne_top
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    exact ENNReal.toReal_ofReal (powerE_nonneg hα (measureDensity_nonneg η m x))
  have hdens : ∀ᵐ x ∂m, measureDensity ηc m x = (c : ℝ) * measureDensity η m x := by
    filter_upwards [Measure.rnDeriv_smul_left η.toFiniteMeasure.toMeasure m c] with x hx
    simpa only [ηc, measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx
  have hpt : ∀ᵐ x ∂m, powerE α p (measureDensity ηc m x) ≤
      (c : ℝ) ^ P * powerE α p (measureDensity η m x) := by
    filter_upwards [hdens] with x hx
    rw [hx]
    exact powerE_scale hα hP hc (measureDensity_nonneg η m x)
  have hiηc : Integrable (fun x ↦ powerE α p (measureDensity ηc m x)) m := by
    refine (hiη.const_mul ((c : ℝ) ^ P)).mono' (energyDensity_measurable hE ηc m).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (powerE_nonneg hα (measureDensity_nonneg ηc m x))]
    exact hx
  have heqη : powerRelaxedEnergy m hα hp η =
      ((∫ x, powerE α p (measureDensity η m x) ∂m : ℝ) : EReal) :=
    relaxedEnergy_ac_eq_integral hE m η hη hiη
  have heqηc : powerRelaxedEnergy m hα hp ηc =
      ((∫ x, powerE α p (measureDensity ηc m x) ∂m : ℝ) : EReal) :=
    relaxedEnergy_ac_eq_integral hE m ηc hηc hiηc
  rw [heqη, heqηc, EReal.toReal_coe, EReal.toReal_coe]
  refine ⟨EReal.coe_lt_top _, ?_⟩
  calc
    ∫ x, powerE α p (measureDensity ηc m x) ∂m
      ≤ ∫ x, (c : ℝ) ^ P * powerE α p (measureDensity η m x) ∂m :=
        integral_mono_ae hiηc (hiη.const_mul _) hpt
    _ = (c : ℝ) ^ P * ∫ x, powerE α p (measureDensity η m x) ∂m := integral_const_mul _ _

end PowerHelpers

/-! ### Part 3: One-step SHK upper density estimate (3.9) -/

section MassHelpers

variable {X : Type*} [MeasurableSpace X]

private theorem shk_mass_eq_one (ν : SHKMeasure X) :
    (ν.toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
  change (((ν.toProbabilityMeasure : Measure X) univ).toNNReal : ℝ) = 1
  simp

private theorem real_mass_toReal (μ : FiniteMeasure X) :
    (((μ : Measure X) univ).toReal) = (μ.mass : ℝ) := by
  change ((μ : Measure X) univ).toReal = ((((μ : Measure X) univ).toNNReal) : ℝ)
  rfl

private theorem real_mass_add (a b : FiniteMeasure X) :
    ((a + b).mass : ℝ) = (a.mass : ℝ) + (b.mass : ℝ) := by
  change (((a + b) univ : ℝ≥0) : ℝ) = ((a univ : ℝ≥0) : ℝ) + ((b univ : ℝ≥0) : ℝ)
  rw [FiniteMeasure.coeFn_add, Pi.add_apply, NNReal.coe_add]

private theorem real_mass_smul (c : ℝ≥0) (a : FiniteMeasure X) :
    ((c • a).mass : ℝ) = (c : ℝ) * (a.mass : ℝ) := by
  change (((c • a) univ : ℝ≥0) : ℝ) = (c : ℝ) * ((a univ : ℝ≥0) : ℝ)
  rw [FiniteMeasure.smul_apply, smul_eq_mul, NNReal.coe_mul]

private theorem real_mass_zero : ((0 : FiniteMeasure X).mass : ℝ) = 0 := by
  change (((0 : FiniteMeasure X) univ : ℝ≥0) : ℝ) = 0
  simp

end MassHelpers

section OneStepSHK

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

private theorem hkDistance_sq_of_shk_cos (μ ν : SHKMeasure X) :
    hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 = 2 - 2 * Real.cos (dist μ ν) := by
  have hle : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
    have h := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
    have hm1 : ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
      change (μ.toProbabilityMeasure : Measure X).real univ = 1; simp
    have hm2 : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
      change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
    linarith
  have hcos : Real.cos (dist μ ν) = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by
    rw [SHKMeasure.dist_eq_arccos, Real.cos_arccos]
    · linarith
    · linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)]
  linarith

private theorem sqrt_lt_of_mass_ratio' {u v k : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (hratio : v < k ^ 2 * u) : Real.sqrt (u * v) < k * u := by
  have h := Real.sqrt_lt_sqrt (mul_nonneg hu.le hv) (mul_lt_mul_of_pos_left hratio hu)
  rwa [show u * (k ^ 2 * u) = (k * u) ^ 2 by ring, Real.sqrt_sq (mul_nonneg hk hu.le)] at h

/-- Core upper-band contradiction for an exact SHK minimising step of `powerGrowthEnergy`. -/
private theorem shk_power_upper_cut_null (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X} (hνac : ν.toProbabilityMeasure.toMeasure ≪ m)
    (hfin : powerGrowthEnergy m hα hp ν < ⊤)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν)
    {Pplan : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hPlan : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure Pplan)
    (hopt : halfConePlanCost Pplan = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    (o : X)
    (hdown : ∀ᵐ z ∂Pplan.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      measureDensity ν.toHKMeasure m (baseWithDefault o z.2) ≤
        measureDensity ν.toHKMeasure m (baseWithDefault o z.1))
    {c k ξ : ℝ≥0} {a e : ℝ}
    (hμc : μ.toHKMeasure.toFiniteMeasure.toMeasure ≤ c • m)
    (hξ : k ^ 2 * c < ξ) (ha : 0 ≤ a) (haξ : a < (ξ : ℝ))
    (he : IsEnergySubgradient (powerE α p) a e) (hkpos : 0 < (k : ℝ))
    (hk : (k : ℝ)⁻¹ ≤
      Real.cos (dist μ ν) +
        2 * τ * shkSinc (dist μ ν) * (e - P * (powerGrowthEnergy m hα hp ν).toReal)) :
    m {x | (ξ : ℝ) ≤ measureDensity ν.toHKMeasure m x} = 0 := by
  let _ : Nonempty X := ⟨o⟩
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  let φ := powerGrowthEnergy m hα hp
  have hνac' : ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m := hνac
  have hbot : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  by_contra hpos
  obtain ⟨S, hS, hn, hratio, hβ⟩ := hPlan.exists_upper_density_cut m hνac' o hdown hμc hξ hpos
  obtain ⟨αm, βm, αR, βR, hsrc, htgt, hcut, _, _, _, _, _, hsplit⟩ :=
    hPlan.split_halfOptimal hopt hS
  rw [hcut.2] at hn hratio hβ
  rw [hcut.1] at hratio
  change 0 < (βm.mass : ℝ) at hn
  change (k : ℝ) ^ 2 * αm.mass < βm.mass at hratio
  have htgt' : βR + βm = ν.toHKMeasure.toFiniteMeasure := htgt
  have hβle1 : (βm.mass : ℝ) ≤ 1 := by
    have hsum := congrArg (fun z : FiniteMeasure X ↦ (z.mass : ℝ)) htgt'
    rw [real_mass_add, shk_mass_eq_one ν] at hsum
    linarith [βR.mass.coe_nonneg]
  have hr := mul_lt_mul_of_pos_left hratio (sq_pos_of_pos (inv_pos.mpr hkpos))
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hkpos.ne', one_pow, one_mul] at hr
  have hroot : Real.sqrt ((αm.mass : ℝ) * βm.mass) < (k : ℝ)⁻¹ * βm.mass := by
    have h := sqrt_lt_of_mass_ratio' hn αm.mass.coe_nonneg (inv_nonneg.mpr hkpos.le) hr
    rwa [mul_comm (βm.mass : ℝ)] at h
  -- Strict inequality on the first-order limit at t ↑ 1.
  let θ := dist μ ν
  let Eν := (φ ν).toReal
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ ν
  have hsinc_pos : 0 < shkSinc θ := shkSinc_pos hθ0 hθpi
  let qratio := Real.sqrt ((αm.mass : ℝ) * βm.mass) / (βm.mass : ℝ)
  have hq_lt : qratio < (k : ℝ)⁻¹ := (div_lt_iff₀ hn).mpr hroot
  let Llim : ℝ := (τ * shkSinc θ)⁻¹ * (qratio - Real.cos θ) + 2 * (P * Eν - e)
  have hLlim_neg : Llim < 0 := by
    have h1 : qratio - Real.cos θ < 2 * τ * shkSinc θ * (e - P * Eν) := by
      linarith only [hq_lt, hk]
    have h2 : (τ * shkSinc θ)⁻¹ * (qratio - Real.cos θ) <
        (τ * shkSinc θ)⁻¹ * (2 * τ * shkSinc θ * (e - P * Eν)) :=
      mul_lt_mul_of_pos_left h1 (inv_pos.mpr (mul_pos hτ hsinc_pos))
    have h3 : (τ * shkSinc θ)⁻¹ * (2 * τ * shkSinc θ * (e - P * Eν)) = 2 * (e - P * Eν) := by
      have hne : τ * shkSinc θ ≠ 0 := (mul_pos hτ hsinc_pos).ne'
      field_simp [hne]
    dsimp [Llim]
    linarith only [h2, h3]
  -- Define the shrinking family η t = βR + t² • βm and its normalization νt t.
  let η (t : ℝ≥0) : HKMeasure X := ⟨βR + t ^ 2 • βm⟩
  let s (t : ℝ≥0) : ℝ := (1 - (t : ℝ) ^ 2) * βm.mass
  have hη_sum : ∀ t : ℝ≥0, t ≤ 1 →
      (η t).toFiniteMeasure + (1 - t ^ 2) • βm = ν.toHKMeasure.toFiniteMeasure := by
    intro t ht
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht
    change βR + t ^ 2 • βm + (1 - t ^ 2) • βm = ν.toHKMeasure.toFiniteMeasure
    rw [add_assoc, ← add_smul, add_comm (t ^ 2), tsub_add_cancel_of_le ht₂, one_smul, htgt']
  have hη_mass : ∀ t : ℝ≥0, t ≤ 1 → ((η t).toFiniteMeasure.mass : ℝ) = 1 - s t := by
    intro t ht
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht
    have hm := congrArg (fun z : FiniteMeasure X ↦ (z.mass : ℝ)) (hη_sum t ht)
    rw [real_mass_add, real_mass_smul, shk_mass_eq_one ν, NNReal.coe_sub ht₂, NNReal.coe_one,
      NNReal.coe_pow] at hm
    dsimp [s]
    linarith only [hm]
  have hs_pos : ∀ t : ℝ≥0, t < 1 → 0 < s t := by
    intro t ht
    have h1 : 0 < 1 - (t : ℝ) ^ 2 := by nlinarith [t.coe_nonneg, show (t : ℝ) < 1 from ht]
    exact mul_pos h1 hn
  have hs_lt_one : ∀ t : ℝ≥0, 0 < t → t < 1 → s t < 1 := by
    intro t ht0 ht1
    have h1 : 1 - (t : ℝ) ^ 2 < 1 := by nlinarith [show (0 : ℝ) < t from ht0]
    have h2 : 0 < 1 - (t : ℝ) ^ 2 := by nlinarith [t.coe_nonneg, show (t : ℝ) < 1 from ht1]
    nlinarith [hβle1, hn]
  have hη_ne : ∀ t : ℝ≥0, 0 < t → t < 1 → (η t).toFiniteMeasure ≠ 0 := by
    intro t ht0 ht1 hzero
    have hm := hη_mass t ht1.le
    rw [hzero, real_mass_zero] at hm
    linarith [hs_lt_one t ht0 ht1]
  let νt (t : ℝ≥0) : SHKMeasure X :=
    if h : (η t).toFiniteMeasure ≠ 0 then ⟨(η t).toFiniteMeasure.normalize⟩ else ν
  -- Convergence dist μ (νt t) → θ as t ↑ 1.
  have hdist_η_ν : ∀ t : ℝ≥0, t ≤ 1 →
      hkDistance (η t) ν.toHKMeasure ≤ (1 - (t : ℝ)) * Real.sqrt (βm.mass : ℝ) := by
    intro t ht
    have htR : (t : ℝ) ≤ 1 := ht
    have hsq : hkDistance (η t) ν.toHKMeasure ^ 2 ≤
        ((1 - (t : ℝ)) * Real.sqrt (βm.mass : ℝ)) ^ 2 := by
      have h1 := hkDistance_sq_add_le ⟨βR⟩ ⟨βR⟩ ⟨t ^ 2 • βm⟩ ⟨βm⟩
      dsimp only at h1
      rw [htgt', hkDistance_self, zero_pow two_ne_zero, zero_add] at h1
      have hray := hkDistance_scaleRadius_same ⟨βm⟩ 1 t
      simp only [HKMeasure.scaleRadius_one, NNReal.coe_one] at hray
      change hkDistance ⟨βm⟩ ⟨t ^ 2 • βm⟩ = |1 - (t : ℝ)| * Real.sqrt (βm.mass : ℝ) at hray
      rw [hkDistance_comm ⟨t ^ 2 • βm⟩ ⟨βm⟩, hray, abs_of_nonneg (sub_nonneg.mpr htR)] at h1
      exact h1
    have hrhs : 0 ≤ (1 - (t : ℝ)) * Real.sqrt (βm.mass : ℝ) :=
      mul_nonneg (sub_nonneg.mpr htR) (Real.sqrt_nonneg _)
    nlinarith [hkDistance_nonneg (η t) ν.toHKMeasure]
  have hcoe_tendsto : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) :=
    (NNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds
  have hhk_tendsto : Tendsto (fun t : ℝ≥0 ↦ hkDistance μ.toHKMeasure (η t))
      (𝓝[<] (1 : ℝ≥0)) (𝓝 (hkDistance μ.toHKMeasure ν.toHKMeasure)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd : Tendsto (fun t : ℝ≥0 ↦ (1 - (t : ℝ)) * Real.sqrt (βm.mass : ℝ))
        (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcoe_tendsto).mul_const
        (Real.sqrt (βm.mass : ℝ))
      simpa using h
    filter_upwards [self_mem_nhdsWithin, hbd.eventually (gt_mem_nhds hε)] with t ht hlt
    have htri1 : hkDistance μ.toHKMeasure (η t) ≤
        hkDistance μ.toHKMeasure ν.toHKMeasure + hkDistance ν.toHKMeasure (η t) :=
      hkDistance_triangle _ _ _
    have htri2 : hkDistance μ.toHKMeasure ν.toHKMeasure ≤
        hkDistance μ.toHKMeasure (η t) + hkDistance (η t) ν.toHKMeasure :=
      hkDistance_triangle _ _ _
    rw [hkDistance_comm ν.toHKMeasure (η t)] at htri1
    rw [Real.dist_eq, abs_lt]
    have hd := hdist_η_ν t ht.le
    constructor <;> linarith
  have hs_tendsto : Tendsto s (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hcoe_tendsto.pow 2)).mul_const
      (βm.mass : ℝ)
    simpa [s] using h
  have hIoo : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), 0 < t ∧ t < 1 := by
    have hpos_ev : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), (0 : ℝ≥0) < t :=
      (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    exact hpos_ev.and self_mem_nhdsWithin
  have hcos_tendsto : Tendsto (fun t : ℝ≥0 ↦ Real.cos (dist μ (νt t)))
      (𝓝[<] (1 : ℝ≥0)) (𝓝 (Real.cos θ)) := by
    have hrhs_tendsto : Tendsto
        (fun t : ℝ≥0 ↦ (1 + (1 - s t) - hkDistance μ.toHKMeasure (η t) ^ 2) /
          (2 * Real.sqrt (1 - s t)))
        (𝓝[<] (1 : ℝ≥0)) (𝓝 (Real.cos θ)) := by
      have h1ms := (tendsto_const_nhds (x := (1 : ℝ))).sub hs_tendsto
      have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add h1ms).sub (hhk_tendsto.pow 2)
      have hden := (tendsto_const_nhds (x := (2 : ℝ))).mul h1ms.sqrt
      have hdiv := hnum.div hden (by norm_num)
      have hval : (1 + (1 - (0 : ℝ)) - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2) /
          (2 * Real.sqrt (1 - 0)) = Real.cos θ := by
        rw [hkDistance_sq_of_shk_cos μ ν]
        norm_num
        ring
      rwa [hval] at hdiv
    refine hrhs_tendsto.congr' ?_
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have hne := hη_ne t ht0 ht1
    have hνt_t : νt t = ⟨(η t).toFiniteMeasure.normalize⟩ := dite_eq_left hne
    rw [hνt_t]
    have hnorm := SHKMeasure.cos_dist_normalize μ (η t) hne
    have hm : (((η t).toFiniteMeasure : Measure X) univ).toReal = 1 - s t := by
      rw [real_mass_toReal, hη_mass t ht1.le]
    rw [hm] at hnorm
    exact hnorm.symm
  have hφ_tendsto : Tendsto (fun t : ℝ≥0 ↦ dist μ (νt t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 θ) := by
    have h1 := (Real.continuous_arccos.tendsto (Real.cos θ)).comp hcos_tendsto
    have h2 : Real.arccos (Real.cos θ) = θ :=
      Real.arccos_cos hθ0 (hθpi.trans (by linarith [Real.pi_pos]))
    rw [h2] at h1
    refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
    exact Real.arccos_cos dist_nonneg
      ((SHKMeasure.sphere.dist_le_pi_div_two μ (νt t)).trans (by linarith [Real.pi_pos]))
  -- Limit of the upper-bounding function F1 t + F2 t → Llim < 0 as t ↑ 1.
  let F1 (t : ℝ≥0) : ℝ :=
    (τ * shkSinc (dist μ (νt t)))⁻¹ * (Real.sqrt (1 - s t))⁻¹ *
      (qratio - Real.cos θ * ((1 + (t : ℝ)) / (1 + Real.sqrt (1 - s t))))
  let F2 (t : ℝ≥0) : ℝ :=
    (1 + (t : ℝ)) * (Eν * (((1 - s t) ^ (-P) - 1) / s t) - e * (1 - s t) ^ (-P))
  have hF1_tendsto : Tendsto F1 (𝓝[<] (1 : ℝ≥0)) (𝓝 ((τ * shkSinc θ)⁻¹ * (qratio - Real.cos θ))) := by
    have hsinc_t : Tendsto (fun t : ℝ≥0 ↦ shkSinc (dist μ (νt t))) (𝓝[<] (1 : ℝ≥0)) (𝓝 (shkSinc θ)) :=
      (continuousAt_shkSinc θ).tendsto.comp hφ_tendsto
    have hinv1 : Tendsto (fun t : ℝ≥0 ↦ (τ * shkSinc (dist μ (νt t)))⁻¹)
        (𝓝[<] (1 : ℝ≥0)) (𝓝 ((τ * shkSinc θ)⁻¹)) :=
      ((tendsto_const_nhds (x := τ)).mul hsinc_t).inv₀ (mul_pos hτ hsinc_pos).ne'
    have hsqrt : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (1 - s t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_tendsto).sqrt
      simpa using h
    have hinv2 : Tendsto (fun t : ℝ≥0 ↦ (Real.sqrt (1 - s t))⁻¹) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) := by
      simpa using hsqrt.inv₀ one_ne_zero
    have hfrac : Tendsto (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) / (1 + Real.sqrt (1 - s t)))
        (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hcoe_tendsto).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt) (by norm_num)
      have hv : ((1 : ℝ) + 1) / (1 + 1) = 1 := by norm_num
      rwa [hv] at h
    have hprod := (hinv1.mul hinv2).mul
      ((tendsto_const_nhds (x := qratio)).sub ((tendsto_const_nhds (x := Real.cos θ)).mul hfrac))
    simpa [F1] using hprod
  have hs_nhdsNE : Tendsto s (𝓝[<] (1 : ℝ≥0)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hs_tendsto, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hs_pos t ht).ne'
  have hF2_tendsto : Tendsto F2 (𝓝[<] (1 : ℝ≥0)) (𝓝 (2 * (P * Eν - e))) := by
    have hq_t : Tendsto (fun t : ℝ≥0 ↦ ((1 - s t) ^ (-P) - 1) / s t)
        (𝓝[<] (1 : ℝ≥0)) (𝓝 P) :=
      (tendsto_rpow_neg_sub_one_div P).comp hs_nhdsNE
    have hrpow_t : Tendsto (fun t : ℝ≥0 ↦ (1 - s t) ^ (-P)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_tendsto).rpow_const
        (p := -P) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0)))
      simpa using h
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hcoe_tendsto).mul
      (((tendsto_const_nhds (x := Eν)).mul hq_t).sub ((tendsto_const_nhds (x := e)).mul hrpow_t))
    have hv : ((1 : ℝ) + 1) * (Eν * P - e * 1) = 2 * (P * Eν - e) := by ring
    rwa [hv] at h1
  have hF_neg : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), F1 t + F2 t < 0 :=
    (hF1_tendsto.add hF2_tendsto).eventually (gt_mem_nhds hLlim_neg)
  -- Energy removal condition `a < t² * ξ` eventually near 1.
  have hcont_t2 : Continuous (fun t : ℝ≥0 ↦ (t : ℝ) ^ 2 * (ξ : ℝ)) := by fun_prop
  have hsmall : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), a < (t : ℝ) ^ 2 * (ξ : ℝ) :=
    ((hcont_t2.tendsto 1).eventually_const_lt (show a < _ by simpa using haξ)).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ≥0)))
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hFt_neg, hsm⟩ := (hIoo.and (hF_neg.and hsmall)).exists
  -- Pointwise contradiction at this t ∈ (0, 1).
  have hne := hη_ne t ht0 ht1
  have hνt_eq : νt t = ⟨(η t).toFiniteMeasure.normalize⟩ := dite_eq_left hne
  have hs0 : 0 < s t := hs_pos t ht1
  have hs1 : s t < 1 := hs_lt_one t ht0 ht1
  have hMpos : 0 < 1 - s t := sub_pos.mpr hs1
  have hden_pos : 0 < (1 - (t : ℝ)) * βm.mass := mul_pos (sub_pos.mpr ht1) hn
  -- Energy bound on η t and νt t.
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht1.le
  let snn : ℝ≥0 := 1 - t ^ 2
  have hsnn : (snn : ℝ) = 1 - (t : ℝ) ^ 2 := by
    simp only [snn, NNReal.coe_sub ht₂, NNReal.coe_one, NNReal.coe_pow]
  have hηsum : (η t).toFiniteMeasure + snn • βm = ν.toHKMeasure.toFiniteMeasure := hη_sum t ht1.le
  have hηac : (η t).toFiniteMeasure.toMeasure ≪ m := by
    have hadd : (η t).toFiniteMeasure.toMeasure + snn • βm.toMeasure =
        ν.toHKMeasure.toFiniteMeasure.toMeasure := congrArg FiniteMeasure.toMeasure hηsum
    exact (Measure.AbsolutelyContinuous.add_left_iff.mp (hadd.symm ▸ hνac')).1
  obtain ⟨hηfin, hdE⟩ := relaxedEnergy_remove_high_density_le (η := η t) hE m hνac' hfin βm snn he
    ha hβ tsub_le_self (by rw [hsnn, sub_sub_cancel]; exact hsm.le) hηsum
  have hη_toReal : (powerRelaxedEnergy m hα (fun i ↦ (hp i).le) (η t)).toReal ≤ Eν - e * s t := by
    have hs_eq : e * (snn : ℝ) * βm.mass = e * s t := by rw [hsnn]; dsimp [s]; ring
    have hdE' : e * (snn : ℝ) * βm.mass ≤
        Eν - (powerRelaxedEnergy m hα (fun i ↦ (hp i).le) (η t)).toReal := hdE
    linarith only [hdE', hs_eq]
  have hnorm_smul : (νt t).toHKMeasure = ⟨((η t).toFiniteMeasure.mass)⁻¹ • (η t).toFiniteMeasure⟩ := by
    rw [hνt_eq]
    exact HKMeasure.equiv.injective ((η t).toFiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero hne)
  have hmass_eq : ((η t).toFiniteMeasure.mass : ℝ) = 1 - s t := hη_mass t ht1.le
  have hinv_ge : 1 ≤ ((((η t).toFiniteMeasure.mass)⁻¹ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_inv, hmass_eq, one_le_inv₀ hMpos]
    linarith
  obtain ⟨hνt_fin_aux, hνt_scale⟩ := powerRelaxedEnergy_smul_le_of_ac m hα (fun i ↦ (hp i).le) hP
    hηac hηfin ((η t).toFiniteMeasure.mass)⁻¹ hinv_ge
  have hνt_fin : νt t ∈ dom φ := by
    change powerRelaxedEnergy m hα (fun i ↦ (hp i).le) (νt t).toHKMeasure < ⊤
    rw [hnorm_smul]
    exact hνt_fin_aux
  have hinv_rpow : ((((η t).toFiniteMeasure.mass)⁻¹ : ℝ≥0) : ℝ) ^ P = (1 - s t) ^ (-P) := by
    rw [NNReal.coe_inv, hmass_eq, Real.inv_rpow hMpos.le, Real.rpow_neg hMpos.le]
  have hEνt_le : (φ (νt t)).toReal ≤ (1 - s t) ^ (-P) * (Eν - e * s t) := by
    change (powerRelaxedEnergy m hα (fun i ↦ (hp i).le) (νt t).toHKMeasure).toReal ≤ _
    rw [hnorm_smul]
    refine hνt_scale.trans ?_
    rw [hinv_rpow]
    exact mul_le_mul_of_nonneg_left hη_toReal (Real.rpow_nonneg hMpos.le (-P))
  have hE_bound : ((φ (νt t)).toReal - Eν) / ((1 - (t : ℝ)) * βm.mass) ≤ F2 t :=
    energy_diff_quot_le hn ht1 hs0 hEνt_le
  -- Distance bound on νt t.
  have hφt0 : 0 ≤ dist μ (νt t) := dist_nonneg
  have hφtpi : dist μ (νt t) ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ (νt t)
  have hsinc_t_pos : 0 < shkSinc (dist μ (νt t)) := shkSinc_pos hφt0 hφtpi
  have hcos_t : Real.cos (dist μ (νt t)) =
      (1 + (1 - s t) - hkDistance μ.toHKMeasure (η t) ^ 2) / (2 * Real.sqrt (1 - s t)) := by
    rw [hνt_eq]
    have hnorm := SHKMeasure.cos_dist_normalize μ (η t) hne
    have hm : (((η t).toFiniteMeasure : Measure X) univ).toReal = 1 - s t := by
      rw [real_mass_toReal, hmass_eq]
    rwa [hm] at hnorm
  have hgain := hkDistance_sq_gain_shrink_target_of_split hsrc hsplit ht1.le
  have hcos_diff : Real.cos θ - Real.cos (dist μ (νt t)) ≤
      ((1 - (t : ℝ)) * βm.mass) * (Real.sqrt (1 - s t))⁻¹ *
        (qratio - Real.cos θ * ((1 + (t : ℝ)) / (1 + Real.sqrt (1 - s t)))) := by
    rw [hcos_t]
    exact cos_sub_normalize_le hn ht1 hs1 (hkDistance_sq_of_shk_cos μ ν) hgain
  have hD_bound : (dist μ (νt t) ^ 2 - θ ^ 2) / (2 * τ) / ((1 - (t : ℝ)) * βm.mass) ≤ F1 t := by
    have hconv := half_sq_sub_le_inv_shkSinc_mul_cos_sub hθ0 hθpi hφt0 hφtpi
    have h1 : (dist μ (νt t) ^ 2 - θ ^ 2) / (2 * τ) ≤
        (τ * shkSinc (dist μ (νt t)))⁻¹ * (Real.cos θ - Real.cos (dist μ (νt t))) := by
      have hmul := mul_le_mul_of_nonneg_left hconv (inv_pos.mpr hτ).le
      have hL : τ⁻¹ * ((dist μ (νt t) ^ 2 - θ ^ 2) / 2) =
          (dist μ (νt t) ^ 2 - θ ^ 2) / (2 * τ) := by field_simp [hτ.ne']
      have hR : τ⁻¹ * ((shkSinc (dist μ (νt t)))⁻¹ * (Real.cos θ - Real.cos (dist μ (νt t)))) =
          (τ * shkSinc (dist μ (νt t)))⁻¹ * (Real.cos θ - Real.cos (dist μ (νt t))) := by
        rw [mul_inv_rev]
        ring
      linarith only [hmul, hL, hR]
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hcos_diff
      (inv_pos.mpr (mul_pos hτ hsinc_t_pos)).le)
    rw [div_le_iff₀ hden_pos]
    refine h2.trans_eq ?_
    dsimp [F1]
    ring
  -- Combine with step minimality.
  have hmin := hstep.toReal_le hbot hfin hνt_fin
  have h0_le : 0 ≤ (dist μ (νt t) ^ 2 - θ ^ 2) / (2 * τ) + ((φ (νt t)).toReal - Eν) := by
    dsimp [θ, Eν]
    rw [sub_div]
    linarith only [hmin]
  have h0_le_div : 0 ≤ (dist μ (νt t) ^ 2 - θ ^ 2) / (2 * τ) / ((1 - (t : ℝ)) * βm.mass) +
      ((φ (νt t)).toReal - Eν) / ((1 - (t : ℝ)) * βm.mass) := by
    rw [← add_div]
    exact div_nonneg h0_le hden_pos.le
  linarith only [h0_le_div, hD_bound, hE_bound, hFt_neg]

/-- **D2–D3 Theorem 3.3, one-step SHK upper bound (3.9), general subgradient form.**
For an exact SHK minimising step of `powerGrowthEnergy` from an absolutely continuous
probability with density `≤ c`, at any positive density `a` with supporting slope `e` of
`powerE α p` and positive denominator `D = cos θ + 2 τ · shkSinc θ · (e - P · E(ν))`,
the new measure is absolutely continuous and satisfies `ρ_ν ≤ max a (c / D²)` a.e.
Valid for every angle `θ = dist μ ν ∈ [0, π / 2]`, including `θ = 0` (`shkSinc 0 = 1`). -/
theorem shk_power_upper_step_of_subgradient (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP : ∀ i, p i ≤ P) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X} (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν)
    {c a e : ℝ} (hc : 0 ≤ c) (hρ : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ c)
    (ha : 0 < a) (he : IsEnergySubgradient (powerE α p) a e)
    (hD : 0 < Real.cos (dist μ ν) +
      2 * τ * shkSinc (dist μ ν) * (e - P * (powerGrowthEnergy m hα hp ν).toReal)) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤
        max a (c / (Real.cos (dist μ ν) +
          2 * τ * shkSinc (dist μ ν) * (e - P * (powerGrowthEnergy m hα hp ν).toReal)) ^ 2) := by
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hνac : ν.toProbabilityMeasure.toMeasure ≪ m :=
    cp_nouphill_ac_shk m hE hτ μ ν hμac hstep
  have hμdom : μ ∈ dom (powerGrowthEnergy m hα hp) :=
    (powerGrowth_energy_le_of_cap m hα hp hμac hρ).trans_lt (EReal.coe_lt_top _)
  have hνfin : powerGrowthEnergy m hα hp ν < ⊤ := hstep.mem_dom hτ hμdom
  refine ⟨hνac, ?_⟩
  let D := Real.cos (dist μ ν) +
    2 * τ * shkSinc (dist μ ν) * (e - P * (powerGrowthEnergy m hα hp ν).toReal)
  apply ae_upper_of_level_null m (ha.le.trans (le_max_left _ _))
  intro ξ hξ
  by_contra hpos
  obtain ⟨o, _⟩ := nonempty_of_measure_ne_zero hpos
  obtain ⟨Pplan, hPlan, hphys⟩ := exists_sphericalPlan_attaining_hkCostInf μ.toHKMeasure ν.toHKMeasure
  have hopt := hPlan.1.halfCost_eq_of_optimal hphys
  have hdown := cp_nouphill_plan_shk m hE hτ hμac hstep hPlan.1 hopt o Filter.EventuallyEq.rfl
  let k : ℝ≥0 := ⟨D⁻¹, (inv_pos.mpr hD).le⟩
  let c₀ : ℝ≥0 := ⟨c, hc⟩
  have hξr : (k : ℝ) ^ 2 * (c₀ : ℝ) < (ξ : ℝ) := by
    apply lt_of_eq_of_lt _ ((le_max_right _ _).trans_lt hξ)
    change D⁻¹ ^ 2 * c = c / D ^ 2
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hk : (k : ℝ)⁻¹ ≤ D := by
    change D⁻¹⁻¹ ≤ D
    rw [inv_inv]
  exact hpos (shk_power_upper_cut_null (k := k) m hα hp hP hτ hνac hνfin hstep hPlan.1 hopt o
    hdown ((density_comparison m μ.toHKMeasure hμac c₀).2 hρ)
    (by exact_mod_cast hξr) ha.le ((le_max_left _ _).trans_lt hξ) he (inv_pos.mpr hD) hk)

/-- **D2–D3 Theorem 3.3, one-step SHK upper bound (3.9)** with `e = powerE' α p a` and any
energy cap `c₀` bounding the step energy `(powerGrowthEnergy m hα hp ν).toReal ≤ c₀`. -/
theorem shk_power_upper_step_of_energy_le (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ i, p i ≤ P) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X} (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν)
    {c a c₀ : ℝ} (hc : 0 ≤ c) (hρ : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ c)
    (ha : 0 < a) (hEν : (powerGrowthEnergy m hα hp ν).toReal ≤ c₀)
    (hD : 0 < Real.cos (dist μ ν) +
      2 * τ * shkSinc (dist μ ν) * (powerE' α p a - P * c₀)) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤
        max a (c / (Real.cos (dist μ ν) +
          2 * τ * shkSinc (dist μ ν) * (powerE' α p a - P * c₀)) ^ 2) := by
  let θ := dist μ ν
  have hsinc : 0 < shkSinc θ := shkSinc_pos dist_nonneg (SHKMeasure.sphere.dist_le_pi_div_two μ ν)
  let D₀ := Real.cos θ + 2 * τ * shkSinc θ * (powerE' α p a - P * c₀)
  let Dν := Real.cos θ +
    2 * τ * shkSinc θ * (powerE' α p a - P * (powerGrowthEnergy m hα hp ν).toReal)
  have hDle : D₀ ≤ Dν := by
    dsimp [D₀, Dν]
    have hmul : P * (powerGrowthEnergy m hα hp ν).toReal ≤ P * c₀ :=
      mul_le_mul_of_nonneg_left hEν hP0
    have hsub : powerE' α p a - P * c₀ ≤
        powerE' α p a - P * (powerGrowthEnergy m hα hp ν).toReal := by linarith
    have := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 * τ * shkSinc θ)
    linarith
  obtain ⟨hνac, hbound⟩ := shk_power_upper_step_of_subgradient m hα hp hP hτ hμac hstep hc hρ ha
    (isEnergySubgradient_powerE hα hp ha.le) (hD.trans_le hDle)
  refine ⟨hνac, hbound.mono fun x hx ↦ hx.trans ?_⟩
  apply max_le_max_left a
  exact div_le_div_of_nonneg_left hc (sq_pos_of_pos hD) (pow_le_pow_left₀ hD.le hDle 2)

/-- **D2–D3 Theorem 3.3, one-step SHK upper bound (3.9)** with initial energy cap
`(powerGrowthEnergy m hα hp μ).toReal ≤ c₀`. -/
theorem shk_power_upper_step (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ i, p i ≤ P) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X} (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν)
    {c a c₀ : ℝ} (hc : 0 ≤ c) (hρ : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ c)
    (ha : 0 < a) (hEμ : (powerGrowthEnergy m hα hp μ).toReal ≤ c₀)
    (hD : 0 < Real.cos (dist μ ν) +
      2 * τ * shkSinc (dist μ ν) * (powerE' α p a - P * c₀)) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤
        max a (c / (Real.cos (dist μ ν) +
          2 * τ * shkSinc (dist μ ν) * (powerE' α p a - P * c₀)) ^ 2) := by
  have hμdom : μ ∈ dom (powerGrowthEnergy m hα hp) :=
    (powerGrowth_energy_le_of_cap m hα hp hμac hρ).trans_lt (EReal.coe_lt_top _)
  have hbot : NeverBot (powerGrowthEnergy m hα hp) := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hνdom := hstep.mem_dom hτ hμdom
  have hEν : (powerGrowthEnergy m hα hp ν).toReal ≤ c₀ := by
    have hle := hstep.toReal_le hbot hνdom hμdom
    rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero] at hle
    have hnn : 0 ≤ dist μ ν ^ 2 / (2 * τ) := by positivity
    linarith
  exact shk_power_upper_step_of_energy_le m hα hp hP0 hP hτ hμac hstep hc hρ ha hEν hD

end OneStepSHK

/-! ### Part 4: Discrete telescoping product bound along an exact SHK MM scheme -/

section TelescopingScheme

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- Product-sum Bernoulli lower bound: `1 - ∑ x_i ≤ ∏ (1 - x_i)` for `x_i ∈ [0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub {f : ℕ → ℝ} (n : ℕ)
    (h0 : ∀ j < n, 0 ≤ f j) (h1 : ∀ j < n, f j ≤ 1) :
    1 - ∑ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, (1 - f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hih := ih (fun j hj ↦ h0 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ h1 j (Nat.lt_succ_of_lt hj))
    have hfn0 : 0 ≤ f n := h0 n (Nat.lt_succ_self n)
    have hfn1 : 0 ≤ 1 - f n := sub_nonneg.mpr (h1 n (Nat.lt_succ_self n))
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range n, f j :=
      Finset.sum_nonneg fun j hj ↦ h0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    calc
      1 - (∑ j ∈ Finset.range n, f j + f n)
        ≤ (1 - ∑ j ∈ Finset.range n, f j) * (1 - f n) := by nlinarith
      _ ≤ (∏ j ∈ Finset.range n, (1 - f j)) * (1 - f n) :=
        mul_le_mul_of_nonneg_right hih hfn1

private theorem prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ)
    (hf : ∀ j < n, 0 ≤ f j) (hfg : ∀ j < n, f j ≤ g j) :
    ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hih := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj))
    have hprod0 : 0 ≤ ∏ j ∈ Finset.range n, f j :=
      Finset.prod_nonneg fun j hj ↦ hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hgn : 0 ≤ g n := (hf n (Nat.lt_succ_self n)).trans (hfg n (Nat.lt_succ_self n))
    exact mul_le_mul hih (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n)) (hprod0.trans hih)

private theorem prod_range_le_one {f : ℕ → ℝ} (n : ℕ)
    (h0 : ∀ j < n, 0 ≤ f j) (h1 : ∀ j < n, f j ≤ 1) :
    ∏ j ∈ Finset.range n, f j ≤ 1 := by
  simpa using prod_range_le_prod_range (g := fun _ ↦ (1 : ℝ)) n h0 h1

/-- **D2–D3 Theorem 3.3, Step 2 (discrete telescoping iteration).**
Along any exact SHK minimising movement scheme `U` of `powerGrowthEnergy` with step size
`τ > 0` satisfying `τ * c₀ < 1 / 4`, the telescoping cosine product
`P_n = ∏_{j < n} cos(dist (U j) (U (j + 1)))` satisfies `1 - τ * c₀ ≤ P_n ≤ 1`, and any
positive barrier sequence `R : ℕ → ℝ` obeying the single-step inequality with effective step
`τ * (1 - τ * c₀ / 3)` propagates the bound `ρ(U n) ≤ (R n / P_n)²` a.e. for every `n : ℕ`. -/
theorem shk_power_scheme_product_bound (m : Measure X) [IsFiniteMeasure m]
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ i, p i ≤ P)
    {τ u₀ c₀ : ℝ} (hτ : 0 < τ) (_hu₀ : 0 ≤ u₀) (hsmall : τ * c₀ < 1 / 4)
    {U : ℕ → SHKMeasure X} (hU : IsMMScheme (powerGrowthEnergy m hα hp) τ U)
    (hac0 : (U 0).toProbabilityMeasure.toMeasure ≪ m)
    (hcap0 : ∀ᵐ x ∂m, measureDensity (U 0).toHKMeasure m x ≤ u₀)
    (hE0 : (powerGrowthEnergy m hα hp (U 0)).toReal ≤ c₀)
    {R : ℕ → ℝ} (hRpos : ∀ n, 0 < R n) (hR0 : u₀ ≤ R 0 ^ 2)
    (hR_eq : ∀ n, 0 ≤ powerE' α p (R (n + 1) ^ 2) - P * c₀)
    (hR_step : ∀ n, R n ≤ R (n + 1) *
      (1 + 2 * τ * (1 - τ * c₀ / 3) * (powerE' α p (R (n + 1) ^ 2) - P * c₀))) :
    ∀ n : ℕ,
      let Pn := ∏ j ∈ Finset.range n, Real.cos (dist (U j) (U (j + 1)))
      (1 - τ * c₀ ≤ Pn ∧ Pn ≤ 1) ∧
      (U n).toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity (U n).toHKMeasure m x ≤ (R n / Pn) ^ 2 := by
  let φ := powerGrowthEnergy m hα hp
  have hbot : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hdom0 : U 0 ∈ dom φ :=
    (powerGrowth_energy_le_of_cap m hα hp hac0 hcap0).trans_lt (EReal.coe_lt_top _)
  -- Monotonicity of energy and sum of squared step angles.
  have hdom_all : ∀ n, U n ∈ dom φ ∧ (φ (U n)).toReal ≤ c₀ := by
    intro n
    induction n with
    | zero => exact ⟨hdom0, hE0⟩
    | succ n ih =>
      have hd := (hU.step n).mem_dom hτ ih.1
      have hle := (hU.step n).toReal_le hbot hd ih.1
      rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero] at hle
      have hnn : 0 ≤ dist (U n) (U (n + 1)) ^ 2 / (2 * τ) := by positivity
      exact ⟨hd, by linarith [ih.2]⟩
  have hsum_sq : ∀ n, ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * c₀ := by
    intro n
    have h1 := hU.sum_dist_sq_le hτ hbot n
    have hnn : 0 ≤ (φ (U n)).toReal :=
      EReal.toReal_nonneg (powerRelaxedEnergy_nonneg m hα (fun i ↦ (hp i).le) (U n).toHKMeasure)
    have h2 : (φ (U 0)).toReal - (φ (U n)).toReal ≤ c₀ := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hstep_sq : ∀ j, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * c₀ := by
    intro j
    have h1 := hsum_sq (j + 1)
    have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    have hle := Finset.single_le_sum (f := fun i ↦ dist (U i) (U (i + 1)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    exact hle.trans h1
  have hcos_pos : ∀ j, 0 < Real.cos (dist (U j) (U (j + 1))) := by
    intro j
    have h1 := one_sub_sq_div_two_le_cos (dist_nonneg (x := U j) (y := U (j + 1)))
    have h2 := hstep_sq j
    linarith
  have hP_bounds : ∀ n,
      1 - τ * c₀ ≤ (∏ j ∈ Finset.range n, Real.cos (dist (U j) (U (j + 1)))) ∧
      (∏ j ∈ Finset.range n, Real.cos (dist (U j) (U (j + 1)))) ≤ 1 := by
    intro n
    constructor
    · have h1 : 1 - ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 / 2 ≤
          ∏ j ∈ Finset.range n, (1 - dist (U j) (U (j + 1)) ^ 2 / 2) :=
        one_sub_sum_le_prod_one_sub n (fun _ _ ↦ by positivity)
          (fun j _ ↦ by linarith [hstep_sq j])
      have h2 : ∏ j ∈ Finset.range n, (1 - dist (U j) (U (j + 1)) ^ 2 / 2) ≤
          ∏ j ∈ Finset.range n, Real.cos (dist (U j) (U (j + 1))) :=
        prod_range_le_prod_range n
          (fun j _ ↦ by linarith [hstep_sq j])
          (fun j _ ↦ one_sub_sq_div_two_le_cos dist_nonneg)
      have h3 : ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 / 2 ≤ τ * c₀ := by
        rw [← Finset.sum_div]
        linarith [hsum_sq n]
      linarith
    · exact prod_range_le_one n (fun j _ ↦ (hcos_pos j).le) (fun _ _ ↦ Real.cos_le_one _)
  -- Main induction on n.
  intro n
  induction n with
  | zero =>
    refine ⟨by simpa using hP_bounds 0, hac0, hcap0.mono fun x hx ↦ ?_⟩
    simpa using hx.trans hR0
  | succ n ih =>
    obtain ⟨⟨hPn_lo, hPn_hi⟩, hacn, hcapn⟩ := ih
    obtain ⟨hPn1_lo, hPn1_hi⟩ := hP_bounds (n + 1)
    let Pn := ∏ j ∈ Finset.range n, Real.cos (dist (U j) (U (j + 1)))
    let θ := dist (U n) (U (n + 1))
    let Pn1 := ∏ j ∈ Finset.range (n + 1), Real.cos (dist (U j) (U (j + 1)))
    have hPn1_eq : Pn1 = Pn * Real.cos θ := Finset.prod_range_succ _ n
    have hPn_pos : 0 < Pn := by linarith
    have hPn1_pos : 0 < Pn1 := by linarith
    have hcθ_pos : 0 < Real.cos θ := hcos_pos n
    have hcθ_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    let a := (R (n + 1) / Pn1) ^ 2
    have ha_pos : 0 < a := sq_pos_of_pos (div_pos (hRpos (n + 1)) hPn1_pos)
    have ha_ge : R (n + 1) ^ 2 ≤ a := by
      dsimp [a]
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hPn1_pos)]
      have hsq1 : Pn1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (R (n + 1))]
    have hE'_ge : powerE' α p (R (n + 1) ^ 2) ≤ powerE' α p a :=
      powerE'_mono hα (fun i ↦ (hp i).le) (sq_nonneg _) ha_ge
    have hdiff_nn : 0 ≤ powerE' α p a - P * c₀ := by linarith [hR_eq n]
    have hsinc_ge : 1 - τ * c₀ / 3 ≤ shkSinc θ := by
      have h1 := one_sub_sq_div_six_le_shkSinc (dist_nonneg (x := U n) (y := U (n + 1)))
      have h2 := hstep_sq n
      linarith
    have hσ_pos : 0 < 1 - τ * c₀ / 3 := by linarith
    have hsinc_pos : 0 < shkSinc θ := hσ_pos.trans_le hsinc_ge
    let D := Real.cos θ + 2 * τ * shkSinc θ * (powerE' α p a - P * c₀)
    have hD_pos : 0 < D := by
      dsimp [D]
      have hnn : 0 ≤ 2 * τ * shkSinc θ * (powerE' α p a - P * c₀) := by positivity
      linarith
    have hstep_res := shk_power_upper_step m hα hp hP0 hP hτ hacn (hU.step n)
      (sq_nonneg _) hcapn ha_pos (hdom_all n).2 hD_pos
    refine ⟨⟨hPn1_lo, hPn1_hi⟩, hstep_res.1, hstep_res.2.mono fun x hx ↦ hx.trans ?_⟩
    apply max_le le_rfl
    rw [div_le_iff₀ (sq_pos_of_pos hD_pos)]
    have hlin : R n / Pn ≤ (R (n + 1) / Pn1) * D := by
      have hrew : (R (n + 1) / Pn1) * D = (R (n + 1) * D / Real.cos θ) / Pn := by
        rw [hPn1_eq]
        field_simp [hPn_pos.ne', hcθ_pos.ne']
      rw [hrew, div_le_div_iff_of_pos_right hPn_pos]
      have hDdiv : 1 + 2 * τ * (1 - τ * c₀ / 3) * (powerE' α p (R (n + 1) ^ 2) - P * c₀) ≤
          D / Real.cos θ := by
        dsimp [D]
        rw [add_div, div_self hcθ_pos.ne', add_le_add_iff_left]
        have h1 : 1 - τ * c₀ / 3 ≤ shkSinc θ / Real.cos θ := by
          rw [le_div_iff₀ hcθ_pos]
          nlinarith [hsinc_ge, hcθ_le1, hσ_pos]
        have h2 : 2 * τ * (1 - τ * c₀ / 3) * (powerE' α p (R (n + 1) ^ 2) - P * c₀) ≤
            2 * τ * (shkSinc θ / Real.cos θ) * (powerE' α p a - P * c₀) := by
          have hA : 2 * τ * (1 - τ * c₀ / 3) ≤ 2 * τ * (shkSinc θ / Real.cos θ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          exact mul_le_mul hA (by linarith) (hR_eq n) (by positivity)
        calc
          _ ≤ 2 * τ * (shkSinc θ / Real.cos θ) * (powerE' α p a - P * c₀) := h2
          _ = 2 * τ * shkSinc θ * (powerE' α p a - P * c₀) / Real.cos θ := by ring
      calc
        R n ≤ R (n + 1) *
            (1 + 2 * τ * (1 - τ * c₀ / 3) * (powerE' α p (R (n + 1) ^ 2) - P * c₀)) := hR_step n
        _ ≤ R (n + 1) * (D / Real.cos θ) :=
            mul_le_mul_of_nonneg_left hDdiv (hRpos (n + 1)).le
        _ = R (n + 1) * D / Real.cos θ := by ring
    have hsq := pow_le_pow_left₀ (div_nonneg (hRpos n).le hPn_pos.le) hlin 2
    simpa [a, mul_pow] using hsq

end TelescopingScheme

private theorem exists_larger_energy_with_densityBound_lt {A P C t b : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hC : 0 < C) (ht : 0 < t)
    (hb : shkPowerInstantBound A P C t < b) :
    ∃ c > C, shkPowerInstantBound A P c t < b := by
  have he := ((shkPowerInstantBound_continuousAt_energy hA hP hC ht).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi C))).eventually_lt_const hb
  have hgt : ∀ᶠ c : ℝ in 𝓝[>] C, C < c := self_mem_nhdsWithin
  exact (hgt.and he).exists

/-- Energy recovery by bounded densities lets a closed estimate pass to general data
inside any strictly larger energy sublevel. Author: codex. -/
private theorem power_flow_closed_of_bounded_data {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [Fintype ι] (m : Measure X) [IsFiniteMeasure m]
    [m.IsOpenPosMeasure] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {F : SHKMeasure X → SHKMeasure X} {C L : ℝ}
    (hcon : ∀ x ∈ sublevel (powerGrowthEnergy m hα hp) C,
      ∀ y ∈ sublevel (powerGrowthEnergy m hα hp) C, dist (F x) (F y) ≤ L * dist x y)
    {D : Set (SHKMeasure X)} (hD : IsClosed D)
    (hgood : ∀ z ∈ sublevel (powerGrowthEnergy m hα hp) C,
      z.toProbabilityMeasure.toMeasure ≪ m → ∀ u₀ : ℝ, 0 ≤ u₀ →
      (∀ᵐ x ∂m, measureDensity z.toHKMeasure m x ≤ u₀) → F z ∈ D)
    {μ : SHKMeasure X} (hμ : powerGrowthEnergy m hα hp μ < (C : EReal)) : F μ ∈ D := by
  let φ := powerGrowthEnergy m hα hp
  obtain ⟨z, hz, hzlim, hzE⟩ := cp_recovery_shk m (isEnergyDensity_powerE hα (fun i ↦ (hp i).le)) μ
  change Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) at hzE
  have hsub : ∀ᶠ n in atTop, z n ∈ sublevel φ C := (hzE.eventually_lt_const hμ).mono
    fun _ h ↦ h.le
  have hdist : Tendsto (fun n ↦ L * dist (z n) μ) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hzlim).const_mul L
  have hlim : Tendsto (fun n ↦ F (z n)) atTop (𝓝 (F μ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (hsub.mono fun n hn ↦
      hcon _ hn _ hμ.le) hdist
  apply hD.mem_of_tendsto hlim
  filter_upwards [hsub] with n hn
  obtain ⟨j, hj⟩ := (hz n).1
  exact hgood _ hn hj.1 ((j : ℝ) + 2) (by positivity) (hj.2.mono fun _ hx ↦ hx.2)

/-- A scalar barrier for the active maximal power bounds the measure at the last node.
The lower bound for the cosine product is uniform in the number of steps. Author: codex. -/
private theorem power_terminal_node_dominated {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] [Fintype ι]
    (m : Measure X) [IsFiniteMeasure m] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hP : 0 ≤ P) (hmax : ∀ i, p i ≤ P)
    {τ u₀ C : ℝ} (hτ : 0 < τ) (hu₀ : 0 ≤ u₀) (hsmall : τ * C < 1 / 4)
    {U : ℕ → SHKMeasure X} (hU : IsMMScheme (powerGrowthEnergy m hα hp) τ U)
    (hac : (U 0).toProbabilityMeasure.toMeasure ≪ m)
    (hcap : ∀ᵐ x ∂m, measureDensity (U 0).toHKMeasure m x ≤ u₀)
    (hE : (powerGrowthEnergy m hα hp (U 0)).toReal ≤ C)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hR₀ : u₀ ≤ (R 0) ^ 2)
    (heq : ∀ n, 0 ≤ powerTopCoefficient α p P * P * ((R (n + 1)) ^ 2) ^ (P - 1) - P * C)
    (hstep : ∀ n, R n ≤ R (n + 1) * (1 + 2 * τ * (1 - τ * C / 3) *
      (powerTopCoefficient α p P * P * ((R (n + 1)) ^ 2) ^ (P - 1) - P * C)))
    (n : ℕ) (b : ℝ≥0) (hb : (R n / (1 - τ * C)) ^ 2 ≤ b) :
    (U n).toProbabilityMeasure.toMeasure ≤ b • m := by
  have hterm (r : ℝ) := powerTopCoefficient_mul_le_powerE' hα
    (fun i ↦ zero_le_one.trans (hp i).le) P (sq_nonneg r)
  have hfactor : 0 ≤ 2 * τ * (1 - τ * C / 3) :=
    mul_nonneg (by positivity) (by linarith)
  have result := shk_power_scheme_product_bound m hα hp hP hmax hτ hu₀ hsmall hU hac hcap hE hR hR₀
    (fun k ↦ (heq k).trans (sub_le_sub_right (hterm _) _))
    (fun k ↦ (hstep k).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hterm _) _) hfactor)) (hR _).le)) n
  obtain ⟨⟨hlo, _⟩, hacn, hnode⟩ := result
  have hc : 0 < 1 - τ * C := by linarith
  apply (density_comparison m (U n).toHKMeasure hacn b).2
  filter_upwards [hnode] with x hx
  exact hx.trans ((pow_le_pow_left₀ (div_nonneg (hR n).le (hc.le.trans hlo))
    (div_le_div_of_nonneg_left (hR n).le hc hlo) 2).trans hb)

/-- Formula (3.7) on a compact convex Euclidean body, with the full coefficient of
the maximal power even when several terms have that exponent. Author: codex. -/
theorem powerGrowth_instant_density_bound_topCoefficient {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u → ∀ {t : ℝ}, 0 < t →
      (u t).toProbabilityMeasure.toMeasure ≪ ref ∧
      ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤
        shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal t := by
  intro hspace ref hfin φ u hu t ht
  obtain ⟨j, hj, hjP⟩ := hatt
  have hA := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  let : Nonempty K := (hi.mono interior_subset).to_subtype
  let : ref.IsOpenPosMeasure := EVIPaper.isOpenPosMeasure_comap_convex m hK.measurableSet hc hi
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hc
  let hE := isEnergyDensity_powerE hα (fun i ↦ (hp i).le)
  have hn (z : SHKMeasure K) : 0 ≤ φ z := powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) _
  have hbot : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (hn z)).ne'
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite ref hE
  have hdom := hu.mem_dom (show 0 ≤ (0 : ℝ) by rfl)
  let C₀ := (φ (u 0)).toReal
  have hC₀ : 0 < C₀ :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (u 0) hdom
  have hP : 1 < P := hjP ▸ hp j
  let B := shkPowerInstantBound (powerTopCoefficient α p P) P C₀ t
  have hB : 0 < B := shkPowerInstantBound_pos hA hP hC₀ ht
  obtain ⟨S, hS⟩ := sub_powers_compact_tight m hK hc hi hα hp ⟨j, hj⟩ hmax
  obtain ⟨hzero, hsol⟩ := hS.solution (u 0) hdom
  have hbase : IsBaseSolution φ C₀ (powerLam P C₀) (fun s ↦ S s (u 0)) := by
    simpa only [hzero] using hsol.isBaseSolution_initial hbot
  have hgen : u t = S t (u 0) :=
    (hu.isBaseSolution_initial hbot).eq_of_init hbot hlsc hbase hzero.symm ht.le
  have ac : (u t).toProbabilityMeasure.toMeasure ≪ ref := by
    rw [powerGrowth_measure_eq_density ref hα hp hmax j hj hjP (u t) (hu.mem_dom ht.le)]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨ac, ?_⟩
  have bigger (b : ℝ≥0) (hb : B < (b : ℝ)) :
      ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ (b : ℝ) := by
    obtain ⟨C, hC, hCb⟩ := exists_larger_energy_with_densityBound_lt hA hP hC₀ ht hb
    have hμ : φ (u 0) < (C : EReal) := by
      rw [← EReal.coe_toReal hdom.ne (hbot _)]
      exact EReal.coe_lt_coe_iff.mpr hC
    let D := {z : SHKMeasure K | z.toProbabilityMeasure.toMeasure ≤ b • ref}
    have closed : IsClosed D := shk_isClosed_dominated (b • ref)
    have target : S t (u 0) ∈ D := by
      apply power_flow_closed_of_bounded_data ref hα hp (fun x hx y hy ↦ hS.contraction C x hx y hy t ht.le)
        closed _ hμ
      intro z hz hac M hM hcap
      have hzdom : z ∈ dom φ := sublevel_subset_dom φ C hz
      have hE₀ : (φ z).toReal ≤ C := by
        simpa using EReal.toReal_le_toReal (show φ z ≤ (C : EReal) from hz) (hbot _) (EReal.coe_ne_top _)
      obtain ⟨δ, hδ, hr⟩ := exists_shkPower_barrier hP hA (hC₀.trans hC) ht hM hCb
      apply sublevel_mem_closed_of_terminal_nodes hlsc (sub_powerSL_subdomain m hK.isClosed hα hp
        ⟨j, hj⟩ hmax) hn hS.solution hS.semigroup hzdom hδ
        (fun τ hτ _ ↦ cp_scheme_shk ref hE hτ z hzdom) closed _ ⟨ht.le, le_rfl⟩
      intro τ hτ hτδ U h₀ hU n htime
      obtain ⟨hsmall, R, hR, hR₀, heq, hstep, hlast⟩ := hr hτ hτδ
      apply power_terminal_node_dominated ref hα hp (zero_le_one.trans hP.le) hmax hτ hM hsmall hU
        (h₀.symm ▸ hac) (h₀.symm ▸ hcap) (h₀.symm ▸ hE₀) hR hR₀ heq hstep n b (hlast n htime)
    have hdominated : (u t).toProbabilityMeasure.toMeasure ≤ b • ref := hgen.symm ▸ target
    exact (shk_ac_and_density_le_of_le_smul ref (μ := u t) hdominated).2
  let bn (n : ℕ) : ℝ≥0 := ⟨B + 1 / ((n : ℝ) + 1), by positivity⟩
  have hgt (n : ℕ) : B < (bn n : ℝ) := lt_add_of_pos_right _ (by positivity)
  have hall := ae_all_iff.mpr (fun n : ℕ ↦ bigger (bn n) (hgt n))
  have hlim : Tendsto (fun n ↦ (bn n : ℝ)) atTop (𝓝 B) := by
    change Tendsto (fun n : ℕ ↦ B + 1 / ((n : ℝ) + 1)) atTop (𝓝 B)
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add B
  filter_upwards [hall] with x hx
  exact ge_of_tendsto hlim (Eventually.of_forall hx)

/-- D2–D3 Theorem 3.3, formula (3.7) on a compact convex Euclidean body. Every
finite-energy probability has a bounded density at positive time, with the stated cap
depending only on its initial energy, time and active maximal power. Author: codex. -/
theorem powerGrowth_instant_density_bound {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u → ∀ {t : ℝ}, 0 < t →
      (u t).toProbabilityMeasure.toMeasure ≪ ref ∧
      ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤
        shkPowerInstantBound (α j) P (φ (u 0)).toReal t := by
  intro hspace ref hfin φ u hu t ht
  obtain ⟨hac, hbound⟩ :=
    powerGrowth_instant_density_bound_topCoefficient m hK hc hi hα hp hmax ⟨j, hj, hjP⟩ hu ht
  have hC := powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le)
    ⟨j, hj, hp j⟩ _ (hu.mem_dom le_rfl)
  exact ⟨hac, hbound.mono fun _ hx ↦ hx.trans (shkPowerInstantBound_antitone_coefficient hj
    (le_powerTopCoefficient_of_eq hα j hjP) (hjP ▸ hp j) hC ht)⟩

/-- Every initial probability has the summed-coefficient density bound at positive time,
using the energy of the compact extension at half time. Author: codex. -/
theorem sub_powers_compact_extension_density_bound_topCoefficient {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun s ↦ S s z)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ (z : SHKMeasure K) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        ∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound (powerTopCoefficient α p P) P (φ (F (t / 2) z)).toReal (t / 2) := by
  intro hspace ref hfin φ
  obtain ⟨j, hj, hjP⟩ := hatt
  obtain ⟨S, F, hS, hF, _⟩ := sub_powers_compact_regularizing_extension_of_linear_sublevels
    m hK hc hi hα hp ⟨j, hj⟩ hmax
  refine ⟨S, F, hS, hF, ?_⟩
  intro z t ht
  have hh := half_pos ht
  obtain ⟨hz, hsol⟩ := hS _ (hF.enters z (mem_univ _) _ hh)
  have hr : F t z = S (t / 2) (F (t / 2) z) := by
    simpa only [add_halves] using hF.restart z (mem_univ _) (t / 2) hh (t / 2) hh.le
  have hcap := powerGrowth_instant_density_bound_topCoefficient m hK hc hi hα hp hmax
    ⟨j, hj, hjP⟩ hsol hh
  simpa only [hr, hz] using hcap

/-- For arbitrary initial probabilities the compact extension has a bounded density at every
positive time. The explicit cap uses the energy at the half-time restart. Author: codex. -/
theorem sub_powers_compact_extension_density_bound {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure] {K : Set V} (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun s ↦ S s z)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ (z : SHKMeasure K) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        ∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound (α j) P (φ (F (t / 2) z)).toReal (t / 2) := by
  intro hspace ref hfin φ
  obtain ⟨S, F, hS, hF, hbound⟩ :=
    sub_powers_compact_extension_density_bound_topCoefficient m hK hc hi hα hp hmax ⟨j, hj, hjP⟩
  refine ⟨S, F, hS, hF, ?_⟩
  intro z t ht
  obtain ⟨hac, hcap⟩ := hbound z ht
  have hh := half_pos ht
  have hC := powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ _
    (hF.enters z (mem_univ _) _ hh)
  exact ⟨hac, hcap.mono fun _ hx ↦ hx.trans (shkPowerInstantBound_antitone_coefficient hj
    (le_powerTopCoefficient_of_eq hα j hjP) (hjP ▸ hp j) hC hh)⟩

open scoped RealInnerProductSpace in
/-- The spatial pressure and action bounds of D2–D3 Theorem 4.1(3) for a finite-energy
compact power flow on a positive time interval, using (3.7) at its left endpoint. Author: codex. -/
theorem powerGrowth_pressure_H1_after_positive_time {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (α j) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∀ t ∈ Icc a b, MemLp (w t) ⊤ ref ∧ MemLp (w t) 2 ref ∧
        ∃ g : K → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref) ∧
      IntegrableOn (fun t ↦ M * metricSpeed u t ^ 2) (Ioc a b) ∧
      (∫ t in a..b, M * metricSpeed u t ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro hspace ref hfin φ u hu a b ha hab M
  have hc₀ : 0 < (φ (u 0)).toReal := powerRelaxedEnergy_pos_probability ref hα
    (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ _ (hu.mem_dom le_rfl)
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hj (hjP ▸ hp j) hc₀ ha).le
  exact powerGrowth_pressure_H1_flow m hK hc hα hp hmax j hj hjP hi hu ha hab hM
    (powerGrowth_instant_density_bound m hK hc hi hα hp hmax j hj hjP hu ha).2

open scoped RealInnerProductSpace in
/-- The pressure and action bounds on a positive time interval, with the full coefficient
of the maximal power in the density cap at its left endpoint. Author: codex. -/
theorem powerGrowth_pressure_H1_after_positive_time_topCoefficient {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∀ t ∈ Icc a b, MemLp (w t) ⊤ ref ∧ MemLp (w t) 2 ref ∧
        ∃ g : K → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪g x, ξ x⟫ ∂ref) ∧
      IntegrableOn (fun t ↦ M * metricSpeed u t ^ 2) (Ioc a b) ∧
      (∫ t in a..b, M * metricSpeed u t ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro hspace ref hfin φ u hu a b ha hab M
  obtain ⟨j, hj, hjP⟩ := hatt
  have hc₀ : 0 < (φ (u 0)).toReal := powerRelaxedEnergy_pos_probability ref hα
    (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ _ (hu.mem_dom le_rfl)
  have hA := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hA (hjP ▸ hp j) hc₀ ha).le
  exact powerGrowth_pressure_H1_flow m hK hc hα hp hmax j hj hjP hi hu ha hab hM
    (powerGrowth_instant_density_bound_topCoefficient m hK hc hi hα hp hmax ⟨j, hj, hjP⟩ hu ha).2

end EVIPaper.Sec8

/-! ### D2–D3, Theorem 3.3. Passing the instant density bound to an unbounded domain.
Proofs by antigravity, integrated by codex. -/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology Sec2 Sec5 Sec6 Sec7
open scoped ENNReal NNReal

section UnboundedExhaustion

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
  {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) (hactive : ∃ i, 0 < α i)
  {P : ℝ} (hmax : ∀ i, p i ≤ P)

local notation "height" => (fun x : Ω ↦ ‖(x : V)‖)
local notation "φ" => powerEuclideanEnergy (Ω := Ω) m hα hp
local notation "J" => powerEuclideanExhaustion m hc hi hα hp hactive hmax

include hc hi hactive hmax in
/-- Compact-ball instant density bound at coefficient `A`, passed along `powerEuclideanExhaustion`'s
ball flow `(J).S R` for any core measure supported in the `R`-ball. -/
private theorem powerEuclidean_ball_flow_dominated {A : ℝ} (hA : 0 < A) (hP : 1 < P)
    (hball_bound : ∀ {K : Set V} (hK : IsCompact K) (_hcK : Convex ℝ K) (_hiK : (interior K).Nonempty),
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK
      let refK := m.comap (Subtype.val : K → V)
      let : IsFiniteMeasure refK := finiteMeasure_comap_compact m hK
      let φK := powerGrowthEnergy refK hα hp
      ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φK (powerLam P) u → ∀ {t : ℝ}, 0 < t →
        (u t).toProbabilityMeasure.toMeasure ≪ refK ∧
        ∀ᵐ x ∂refK, measureDensity (u t).toHKMeasure refK x ≤
          shkPowerInstantBound A P (φK (u 0)).toReal t)
    {R : ℝ} (hR : hkEuclideanRmin hi ≤ R) {ν : SHKMeasure Ω}
    (hνR : ν ∈ shkExhaustionXR height R) (hνdom : ν ∈ dom φ) {t : ℝ} (ht : 0 < t) :
    ((J).S R t ν).toProbabilityMeasure.toMeasure ≤
      Real.toNNReal (shkPowerInstantBound A P (φ ν).toReal t) •
        (m.comap (Subtype.val : Ω → V)) := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hinter := (hkEuclideanRmin_spec hi).2
  obtain ⟨hK, hcv, hiK⟩ := hk_ball_subdomain_geometry hΩ hc hinter hR
  let K₀ : Set V := Ω ∩ closedBall 0 R
  let A₀ : Set Ω := hkExhaustionSet height R
  have hA₀_closed : IsClosed A₀ := hkNestedSet_isClosed Ω R
  let : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK
  let mK : Measure K₀ := m.comap (Subtype.val : K₀ → V)
  let : IsFiniteMeasure mK := finiteMeasure_comap_compact m hK
  let mA : Measure A₀ := ref.comap (Subtype.val : A₀ → Ω)
  let : IsFiniteMeasure mA := shkNested_finiteMeasure Ω R hΩ m hK
  let : SigmaFinite mA := inferInstance
  let φK := powerGrowthEnergy mK hα hp
  -- Isometry eR : SHKMeasure K₀ → SHKMeasure Ω with range equal to (J).XR R.
  let iNested : SHKMeasure K₀ → SHKMeasure A₀ := shkNestedMap Ω R
  let eR : SHKMeasure K₀ → SHKMeasure Ω := SHKMeasure.extend (s := A₀) ∘ iNested
  have heR_iso : Isometry eR :=
    (SHKMeasure.isometry_extend hA₀_closed.measurableSet).comp (shkNestedMap_isometry Ω R)
  have heR_range : range eR = shkExhaustionXR height R :=
    shkNestedMap_range_extend Ω R
  have heR_energy : φ ∘ eR = φK := by
    funext x
    have h1 : relaxedEnergy (powerE α p) (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
        ref (iNested x).toHKMeasure.extend
        (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top) =
        relaxedEnergy (powerE α p) (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
        mA (iNested x).toHKMeasure
        (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top) :=
      relaxedEnergy_extend ref (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
        hA₀_closed.measurableSet (iNested x).toHKMeasure
        (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top)
    exact h1.trans (shkNestedMap_powerEnergy Ω R hΩ m hα hp x)
  -- Sublevel solution of the ball flow `(J).S R · ν` lies in `range eR` for all times.
  obtain ⟨hXR, _, hRmin, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hflow_R := (J).flow R (hRmin ▸ hR) ν ⟨hXR ▸ hνR, hνdom⟩
  have hmem_range : ∀ s : ℝ, (J).S R s ν ∈ range eR := by
    intro s
    have hν_ext : ν ∈ range (SHKMeasure.extend (s := A₀)) := by
      rw [SHKMeasure.range_extend hA₀_closed.measurableSet]
      exact hνR
    obtain ⟨η, hη⟩ := hν_ext
    have hS_def : (J).S R s ν =
        ((sub_powers_intrinsic_ball_family m hc hi hα hp hactive hmax).choose R s η).extend := by
      change extendFlow (SHKMeasure.extend (s := A₀))
        ((sub_powers_intrinsic_ball_family m hc hi hα hp hactive hmax).choose R) s ν = _
      rw [← hη, extendFlow_apply_image
        (SHKMeasure.isometry_extend hA₀_closed.measurableSet).injective]
    obtain ⟨x, hx⟩ := shkNestedMap_surjective Ω R
      ((sub_powers_intrinsic_ball_family m hc hi hα hp hactive hmax).choose R s η)
    refine ⟨x, ?_⟩
    change (shkNestedMap Ω R x).extend = (J).S R s ν
    rw [hx, hS_def]
  let uK (s : ℝ) : SHKMeasure K₀ := (hmem_range s).choose
  have huK_eq : ∀ s : ℝ, eR (uK s) = (J).S R s ν := fun s ↦ (hmem_range s).choose_spec
  have hcomp_eq : eR ∘ uK = fun s ↦ (J).S R s ν := funext huK_eq
  have hsub_uK : IsSublevelSolution φK (powerLam P) uK := by
    rw [← heR_energy]
    refine (isSublevelSolution_isometry_restrictTo_iff heR_iso φ (powerLam P) uK).mpr ?_
    rw [hcomp_eq, heR_range, ← hXR]
    exact hflow_R.2
  have huK0_energy : φK (uK 0) = φ ν := by
    have h0 : eR (uK 0) = ν := (huK_eq 0).trans hflow_R.1
    rw [← heR_energy, Function.comp_apply, h0]
  -- Apply the parameterized compact-ball instant density bound to uK.
  obtain ⟨hacK, hcapK⟩ := hball_bound hK hcv hiK hsub_uK ht
  have hcapK' : ∀ᵐ x ∂mK, measureDensity (uK t).toHKMeasure mK x ≤
      shkPowerInstantBound A P (φ ν).toReal t := by
    have hcapK0 : ∀ᵐ x ∂mK, measureDensity (uK t).toHKMeasure mK x ≤
        shkPowerInstantBound A P (φK (uK 0)).toReal t := hcapK
    rwa [huK0_energy] at hcapK0
  have hC₀ : 0 < (φ ν).toReal :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le)
      (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) ν hνdom
  have hB_pos : 0 < shkPowerInstantBound A P (φ ν).toReal t :=
    shkPowerInstantBound_pos hA hP hC₀ ht
  -- Transport AC and density bound from K₀ → A₀ → Ω.
  have hm_map : mK.map (hkNestedBaseEquiv Ω R) = mA := shkNestedReference_map Ω R hΩ m
  have hacA : (iNested (uK t)).toProbabilityMeasure.toMeasure ≪ mA := by
    rw [← hm_map]
    exact (shkNestedMap_ac_iff Ω R (uK t) mK).mpr hacK
  have hcapA : ∀ᵐ x ∂mA, measureDensity (iNested (uK t)).toHKMeasure mA x ≤
      shkPowerInstantBound A P (φ ν).toReal t :=
    (shkNestedMap_densityBound_iff Ω R (uK t) mK mA hm_map _).mpr hcapK'
  have hacΩ : ((J).S R t ν).toProbabilityMeasure.toMeasure ≪ ref := by
    rw [← huK_eq t]
    exact (power_extend_ac_iff ref hA₀_closed.measurableSet (iNested (uK t))).mpr hacA
  have hcapΩ : ∀ᵐ x ∂ref, measureDensity ((J).S R t ν).toHKMeasure ref x ≤
      shkPowerInstantBound A P (φ ν).toReal t := by
    rw [← huK_eq t]
    exact (power_extend_density_cap_iff ref hA₀_closed.measurableSet (iNested (uK t)) hB_pos.le).mpr hcapA
  exact shk_le_smul_of_ac_and_density_le ref hacΩ
    (by simpa only [Real.coe_toNNReal _ hB_pos.le] using hcapΩ)

include hc hi hactive hmax in
/-- **D2–D3 Theorem 3.3 (3.7) on arbitrary (possibly unbounded) closed convex Euclidean bodies,
parameterized by a leading coefficient `A > 0` and a compact-ball instant density bound at `A`.**
Passes the compact-ball bound along `powerEuclideanExhaustion` to core data, then to arbitrary
finite-energy initial data via `sub_powers_core_recovery` and sublevel contraction. -/
theorem powerEuclidean_instant_density_bound_of_compact {A : ℝ} (hA : 0 < A) (hP : 1 < P)
    (hball_bound : ∀ {K : Set V} (hK : IsCompact K) (_hcK : Convex ℝ K) (_hiK : (interior K).Nonempty),
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK
      let refK := m.comap (Subtype.val : K → V)
      let : IsFiniteMeasure refK := finiteMeasure_comap_compact m hK
      let φK := powerGrowthEnergy refK hα hp
      ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φK (powerLam P) u → ∀ {t : ℝ}, 0 < t →
        (u t).toProbabilityMeasure.toMeasure ≪ refK ∧
        ∀ᵐ x ∂refK, measureDensity (u t).toHKMeasure refK x ≤
          shkPowerInstantBound A P (φK (u 0)).toReal t)
    {u : ℝ → SHKMeasure Ω} (hu : IsSublevelSolution φ (powerLam P) u) {t : ℝ} (ht : 0 < t) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    (u t).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
    ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (u t).toHKMeasure (m.comap Subtype.val) x ≤
      shkPowerInstantBound A P (φ (u 0)).toReal t := by
  let ref := m.comap (Subtype.val : Ω → V)
  let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
  have hball_ref : ∀ (x : Ω) (r : ℝ), ref (closedBall x r) ≠ ⊤ :=
    subdomainReference_closedBall_ne_top m hΩ
  have hnonneg (z : SHKMeasure Ω) : 0 ≤ φ z :=
    powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (hnonneg z)).ne'
  obtain ⟨S, hS, hcon, _, _, _, hbase, _, _, hrate⟩ :=
    sub_powers_unbdd_euclidean m hc hi hα hp hactive hmax
  have hu_eq : u t = S t (u 0) :=
    hbase (φ (u 0)).toReal u (hu.isBaseSolution_initial hbot) t ht.le
  have hdom0 : u 0 ∈ dom φ := hu.mem_dom le_rfl
  let C₀ : ℝ := (φ (u 0)).toReal
  have hC₀ : 0 < C₀ :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le)
      (hactive.imp fun i hi ↦ ⟨hi, hp i⟩) (u 0) hdom0
  let B : ℝ := shkPowerInstantBound A P C₀ t
  have hB_pos : 0 < B := shkPowerInstantBound_pos hA hP hC₀ ht
  -- Step 1: Pass ball-flow domination to the ambient flow `S t ν` for any core datum `ν`.
  have hcore_dom : ∀ ν ∈ boundedPowerCore ref height (hkEuclideanRmin hi),
      (S t ν).toProbabilityMeasure.toMeasure ≤
        Real.toNNReal (shkPowerInstantBound A P (φ ν).toReal t) • ref := by
    intro ν hν_core
    obtain ⟨⟨R₀, hR₀_min, hνR₀⟩, hac_ν, M, hM0, hcap_ν⟩ := hν_core
    obtain ⟨_, _, _, hcEq, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
    have hνdom : ν ∈ dom φ := (J).core_dom (hcEq.symm ▸ ⟨⟨R₀, hR₀_min, hνR₀⟩, hac_ν, M, hM0, hcap_ν⟩)
    have hsupp : ν.toProbabilityMeasure.toMeasure.support ⊆ hkExhaustionSet height R₀ :=
      (hkExhaustionXR_iff_support (μ := ν.toHKMeasure) (hk_subdomain_norm_lipschitz Ω).continuous).mp hνR₀
    obtain ⟨C₂, R₁, _, hR₀R₁, _, hR_rate⟩ := hrate ν M R₀ hac_ν hcap_ν hsupp t ht
    have hconv : Tendsto (fun R : ℝ ↦ (J).S R t ν) atTop (𝓝 (S t ν)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        ((eventually_ge_atTop R₁).mono fun R hR ↦ hR_rate R hR t ⟨ht.le, le_rfl⟩)
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul C₂
    let bν : ℝ≥0 := Real.toNNReal (shkPowerInstantBound A P (φ ν).toReal t)
    have hclosed := shk_isClosed_dominated_of_closedBall ref hball_ref bν
    apply hclosed.mem_of_tendsto hconv
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRmin : hkEuclideanRmin hi ≤ R := hR₀_min.trans hR
    have hνR : ν ∈ shkExhaustionXR height R := shkExhaustionXR_mono height hR hνR₀
    exact powerEuclidean_ball_flow_dominated m hc hi hα hp hactive hmax hA hP hball_bound
      hRmin hνR hνdom ht
  -- Step 2: Pass from core data to arbitrary `u 0 ∈ dom φ` for any `b > B`.
  have hdom_gt : ∀ b : ℝ≥0, B < (b : ℝ) → (u t).toProbabilityMeasure.toMeasure ≤ b • ref := by
    intro b hb
    obtain ⟨x, hx_core, hx_lim, hx_E⟩ := sub_powers_core_recovery m hc hi hα hp hactive hmax (u 0)
    have hC_lt : φ (u 0) < ((C₀ + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hdom0.ne (hbot _)]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_one C₀)
    have hx_sub : ∀ᶠ n in atTop, x n ∈ sublevel φ (C₀ + 1) :=
      (hx_E.eventually_lt_const hC_lt).mono fun _ h ↦ h.le
    have hS_lim : Tendsto (fun n ↦ S t (x n)) atTop (𝓝 (S t (u 0))) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hdist_lim : Tendsto (fun n ↦ Real.exp (-powerLam P (C₀ + 1) * t) * dist (x n) (u 0))
          atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.mp hx_lim).const_mul
          (Real.exp (-powerLam P (C₀ + 1) * t))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hx_sub.mono fun n hn ↦ hcon (C₀ + 1) (x n) hn (u 0) hC_lt.le t ht.le) hdist_lim
    -- Energy values `(φ (x n)).toReal → C₀`, so eventually `shkPowerInstantBound A P (φ (x n)).toReal t ≤ b`.
    have hx_toReal : Tendsto (fun n ↦ (φ (x n)).toReal) atTop (𝓝 C₀) :=
      (EReal.tendsto_toReal hdom0.ne (hbot _)).comp hx_E
    have hB_lim : Tendsto (fun n ↦ shkPowerInstantBound A P (φ (x n)).toReal t) atTop (𝓝 B) :=
      (shkPowerInstantBound_continuousAt_energy hA hP hC₀ ht).tendsto.comp hx_toReal
    have hB_lt : ∀ᶠ n in atTop, shkPowerInstantBound A P (φ (x n)).toReal t < (b : ℝ) :=
      hB_lim.eventually (gt_mem_nhds hb)
    rw [hu_eq]
    apply (shk_isClosed_dominated_of_closedBall ref hball_ref b).mem_of_tendsto hS_lim
    filter_upwards [hB_lt] with n hBn
    refine (hcore_dom (x n) (hx_core n).1).trans ?_
    apply Measure.le_iff'.mpr
    intro s
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hBn.le)) zero_le
  -- Step 3: Let `b_n = B + 1 / (n + 1) ↓ B` to get AC and the exact `B` density cap a.e.
  let bn (n : ℕ) : ℝ≥0 := ⟨B + 1 / ((n : ℝ) + 1), by positivity⟩
  have hgt (n : ℕ) : B < (bn n : ℝ) := lt_add_of_pos_right B (by positivity)
  have hres (n : ℕ) := shk_ac_and_density_le_of_le_smul ref (hdom_gt (bn n) (hgt n))
  refine ⟨(hres 0).1, ?_⟩
  have hall := ae_all_iff.mpr fun n : ℕ ↦ (hres n).2
  have hlim : Tendsto (fun n : ℕ ↦ (bn n : ℝ)) atTop (𝓝 B) := by
    change Tendsto (fun n : ℕ ↦ B + 1 / ((n : ℝ) + 1)) atTop (𝓝 B)
    simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add B
  filter_upwards [hall] with x hx
  exact ge_of_tendsto hlim (Eventually.of_forall hx)

include hc hi hactive hmax in
/-- **Arbitrary-probability instant `L^∞` density bound on arbitrary (possibly unbounded) closed
convex Euclidean domains**, parameterized by `A > 0` and a compact-ball bound at `A`. -/
theorem sub_powers_unbdd_extension_density_bound_of_compact {A : ℝ} (hA : 0 < A) (hP : 1 < P)
    (hball_bound : ∀ {K : Set V} (hK : IsCompact K) (_hcK : Convex ℝ K) (_hiK : (interior K).Nonempty),
      let : CompactSpace K := isCompact_iff_compactSpace.mp hK
      let refK := m.comap (Subtype.val : K → V)
      let : IsFiniteMeasure refK := finiteMeasure_comap_compact m hK
      let φK := powerGrowthEnergy refK hα hp
      ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φK (powerLam P) u → ∀ {t : ℝ}, 0 < t →
        (u t).toProbabilityMeasure.toMeasure ≪ refK ∧
        ∀ᵐ x ∂refK, measureDensity (u t).toHKMeasure refK x ≤
          shkPowerInstantBound A P (φK (u 0)).toReal t) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun s ↦ S s z)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
        ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (F t z).toHKMeasure (m.comap Subtype.val) x ≤
          shkPowerInstantBound A P (φ (F (t / 2) z)).toReal (t / 2) := by
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  obtain ⟨S, F, hS, hF, _⟩ :=
    sub_powers_unbdd_regularizing_extension m hc hi hα hp hactive hmax
  refine ⟨S, F, hS, hF, ?_⟩
  intro z t ht
  have hh : 0 < t / 2 := half_pos ht
  obtain ⟨hz, hsol⟩ := hS _ (hF.enters z (mem_univ _) _ hh)
  have hr : F t z = S (t / 2) (F (t / 2) z) := by
    simpa only [add_halves] using hF.restart z (mem_univ _) (t / 2) hh (t / 2) hh.le
  have hcap := powerEuclidean_instant_density_bound_of_compact m hc hi hα hp hactive hmax
    hA hP hball_bound hsol hh
  simpa only [hr, hz] using hcap

include hc hi hmax in
/-- With the sum of the coefficients of all maximal powers,
formula (3.7) holds on every closed convex Euclidean body with nonempty interior. -/
theorem powerEuclidean_instant_density_bound_topCoefficient
    (hatt : ∃ j, 0 < α j ∧ p j = P)
    {u : ℝ → SHKMeasure Ω} (hu : IsSublevelSolution φ (powerLam P) u) {t : ℝ} (ht : 0 < t) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    (u t).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
    ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (u t).toHKMeasure (m.comap Subtype.val) x ≤
      shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal t := by
  obtain ⟨j, hj, hjP⟩ := hatt
  exact powerEuclidean_instant_density_bound_of_compact m hc hi hα hp ⟨j, hj⟩ hmax
    (hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)) (hjP ▸ hp j)
    (fun hK hcK hiK ↦
      powerGrowth_instant_density_bound_topCoefficient m hK hcK hiK hα hp hmax ⟨j, hj, hjP⟩)
    hu ht

include hc hi hmax in
/-- With the sum of the coefficients of all maximal powers,
the half-time restart gives an essential density bound for every initial probability. -/
theorem sub_powers_unbdd_extension_density_bound_topCoefficient
    (hatt : ∃ j, 0 < α j ∧ p j = P) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun s ↦ S s z)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
        ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (F t z).toHKMeasure (m.comap Subtype.val) x ≤
          shkPowerInstantBound (powerTopCoefficient α p P) P (φ (F (t / 2) z)).toReal (t / 2) := by
  obtain ⟨j, hj, hjP⟩ := hatt
  exact sub_powers_unbdd_extension_density_bound_of_compact m hc hi hα hp ⟨j, hj⟩ hmax
    (hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)) (hjP ▸ hp j)
    (fun hK hcK hiK ↦
      powerGrowth_instant_density_bound_topCoefficient m hK hcK hiK hα hp hmax ⟨j, hj, hjP⟩)

include hc hi hmax in
/-- With one positive maximal-power coefficient,
formula (3.7) holds on every closed convex Euclidean body with nonempty interior. -/
theorem powerEuclidean_instant_density_bound (j : ι) (hj : 0 < α j) (hjP : p j = P)
    {u : ℝ → SHKMeasure Ω} (hu : IsSublevelSolution φ (powerLam P) u) {t : ℝ} (ht : 0 < t) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    (u t).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
    ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (u t).toHKMeasure (m.comap Subtype.val) x ≤
      shkPowerInstantBound (α j) P (φ (u 0)).toReal t :=
  powerEuclidean_instant_density_bound_of_compact m hc hi hα hp ⟨j, hj⟩ hmax
    hj (hjP ▸ hp j)
    (fun hK hcK hiK ↦ powerGrowth_instant_density_bound m hK hcK hiK hα hp hmax j hj hjP)
    hu ht

include hc hi hmax in
/-- With one positive maximal-power coefficient,
the half-time restart gives an essential density bound for every initial probability. -/
theorem sub_powers_unbdd_extension_density_bound (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun s ↦ S s z)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P * 2 ^ (P + 1)) 0 ∧
      ∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ m.comap Subtype.val ∧
        ∀ᵐ x ∂(m.comap Subtype.val), measureDensity (F t z).toHKMeasure (m.comap Subtype.val) x ≤
          shkPowerInstantBound (α j) P (φ (F (t / 2) z)).toReal (t / 2) :=
  sub_powers_unbdd_extension_density_bound_of_compact m hc hi hα hp ⟨j, hj⟩ hmax
    hj (hjP ▸ hp j)
    (fun hK hcK hiK ↦ powerGrowth_instant_density_bound m hK hcK hiK hα hp hmax j hj hjP)

end UnboundedExhaustion

section PowerPressureTimeMeasurability

/-! Compact SHK pressure in Bochner space. Proofs by antigravity. Canonical integration by codex. -/

open MeasureTheory Set EVIPaper.Sec2
open scoped ENNReal NNReal

/-- **D2–D3, compact case. Time measurability of density and pressure.**
For a finite-energy SHK power flow `u` on a compact convex Euclidean body `K` with nonempty
interior and any positive time interval `[a, b]` (`0 < a ≤ b`), with uniform density cap
`M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a`:
1. There exists a jointly measurable nonnegative density `ρ : ℝ → K → ℝ` agreeing with
   `measureDensity (u t).toHKMeasure ref` `ref`-a.e. at every `t ≥ 0` and bounded by `M` `ref`-a.e.
   at every `t ∈ Icc a b`.
2. There exists a globally strongly measurable `L²(ref)`-valued extension of the pressure `P : ℝ → Lp ℝ 2 ref`
   agreeing with `powerPressure α p (measureDensity (u t).toHKMeasure ref ·)` `ref`-a.e. at every
   `t ∈ Icc a b`, uniformly bounded in `L²(ref)`, and Bochner square-integrable on `Icc a b`.
3. Every `L²(ref)`-valued map `Q : ℝ → Lp ℝ 2 ref` whose slice equals
   `powerPressure α p (measureDensity (u t).toHKMeasure ref ·)` `ref`-a.e. for a.e. `t ∈ Icc a b`
   is a.e. strongly measurable on both `Icc a b` and `Ioc a b`, and is square-integrable and
   integrable on `Icc a b`. -/
theorem powerGrowth_exists_jointDensity_and_pressure_L2 {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∃ ρ : ℝ → K → ℝ,
        Measurable (Function.uncurry ρ) ∧
        (∀ t x, 0 ≤ ρ t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂ref, ρ t x = measureDensity (u t).toHKMeasure ref x) ∧
        (∀ t ∈ Icc a b, ∀ᵐ x ∂ref, ρ t x ≤ M)) ∧
      (∃ P_L2 : ℝ → Lp ℝ 2 ref,
        StronglyMeasurable P_L2 ∧
        (∀ t ∈ Icc a b, (P_L2 t : K → ℝ) =ᵐ[ref] w t) ∧
        (∀ t : ℝ, ‖P_L2 t‖ ≤ powerPressure α p M * (ref univ).toReal ^ ((1 : ℝ) / 2)) ∧
        MemLp P_L2 2 (volume.restrict (Icc a b)) ∧
        IntegrableOn P_L2 (Icc a b) volume) ∧
      (∀ Q : ℝ → Lp ℝ 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), (Q t : K → ℝ) =ᵐ[ref] w t) →
          AEStronglyMeasurable Q (volume.restrict (Icc a b)) ∧
          AEStronglyMeasurable Q (volume.restrict (Ioc a b)) ∧
          MemLp Q 2 (volume.restrict (Icc a b)) ∧
          IntegrableOn Q (Icc a b) volume) := by
  intro hspace ref hfin φ u hu a b ha _hab M w
  obtain ⟨j, hj, hjP⟩ := hatt
  have hC₀ : 0 < (φ (u 0)).toReal :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (u 0)
      (hu.mem_dom le_rfl)
  have hA : 0 < powerTopCoefficient α p P :=
    hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hA (hjP ▸ hp j) hC₀ ha).le
  -- Propagate the positive-time density cap from the left endpoint.
  have hcap_a : ∀ᵐ x ∂ref, measureDensity (u a).toHKMeasure ref x ≤ M :=
    (powerGrowth_instant_density_bound_topCoefficient m hK hc hi hα hp hmax ⟨j, hj, hjP⟩ hu ha).2
  have hcap_Icc : ∀ t ∈ Icc a b, ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M :=
    fun t ht ↦ powerGrowth_density_cap_flow m hK hc hα hp hmax j hj hjP hi hu ha.le ht.1 hM hcap_a
  -- Choose a single measurable representative for all nonnegative times.
  obtain ⟨ρ, hρ_meas, hρ_nn, hρ_ae⟩ := shkCurveOnIci_exists_jointDensity ref hu.continuousOn
  have hρ_cap_Icc : ∀ t ∈ Icc a b, ∀ᵐ x ∂ref, ρ t x ≤ M := by
    intro t ht
    filter_upwards [hρ_ae t (ha.le.trans ht.1), hcap_Icc t ht] with x hx1 hx2
    rwa [hx1]
  -- Clipping gives a globally bounded extension and preserves the pressure on [a, b].
  let W : ℝ → K → ℝ := fun t x ↦ powerPressure α p (min (ρ t x) M)
  have hW_meas : Measurable (Function.uncurry W) :=
    (measurable_powerPressure α p).comp (hρ_meas.min measurable_const)
  have hW_bounds : ∀ t x, 0 ≤ W t x ∧ W t x ≤ powerPressure α p M := by
    intro t x
    have hmin_nn : 0 ≤ min (ρ t x) M := le_min (hρ_nn t x) hM
    exact ⟨powerPressure_nonneg hα hp hmin_nn,
      powerPressure_mono hα hp hmin_nn (min_le_right _ _)⟩
  have hW_mem : ∀ t : ℝ, MemLp (W t) 2 ref := fun t ↦
    MemLp.of_bound (hW_meas.comp measurable_prodMk_left).aestronglyMeasurable
      (powerPressure α p M) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hW_bounds t x).1]
        exact (hW_bounds t x).2)
  let P_L2 : ℝ → Lp ℝ 2 ref := fun t ↦ (hW_mem t).toLp (W t)
  have hP_sm : StronglyMeasurable P_L2 :=
    stronglyMeasurable_toLp_of_joint_measurable ref hW_meas hW_mem
  have hP_ae_Icc : ∀ t ∈ Icc a b, (P_L2 t : K → ℝ) =ᵐ[ref] w t := by
    intro t ht
    filter_upwards [(hW_mem t).coeFn_toLp, hρ_ae t (ha.le.trans ht.1), hρ_cap_Icc t ht] with x hx1 hx2 hx3
    rw [hx1]
    dsimp [W, w]
    rw [min_eq_left hx3, hx2]
  have hP_norm : ∀ t : ℝ, ‖P_L2 t‖ ≤ powerPressure α p M * (ref univ).toReal ^ ((1 : ℝ) / 2) := by
    intro t
    have hCnn : 0 ≤ powerPressure α p M := powerPressure_nonneg hα hp hM
    have he : eLpNorm (W t) 2 ref ≤ ENNReal.ofReal (powerPressure α p M) * ref univ ^ ((1 : ℝ) / 2) := by
      have h1 := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := ref) (f := W t)
        (C := powerPressure α p M) (hW_mem t).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hW_bounds t x).1]
          exact (hW_bounds t x).2)
      simpa [mul_comm] using h1
    rw [Lp.norm_toLp]
    have hfin_rhs : ENNReal.ofReal (powerPressure α p M) * ref univ ^ ((1 : ℝ) / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top ref univ))
    have htoReal := ENNReal.toReal_mono hfin_rhs he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCnn, ← ENNReal.toReal_rpow] at htoReal
    exact htoReal
  let _ : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hP_memLp : MemLp P_L2 2 (volume.restrict (Icc a b)) :=
    MemLp.of_bound hP_sm.aestronglyMeasurable
      (powerPressure α p M * (ref univ).toReal ^ ((1 : ℝ) / 2))
      (ae_of_all _ hP_norm)
  have hP_int : IntegrableOn P_L2 (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hP_memLp.mono_exponent (by norm_num))
  -- Transfer time measurability and integrability to every representative on [a, b].
  refine ⟨⟨ρ, hρ_meas, hρ_nn, hρ_ae, hρ_cap_Icc⟩,
    ⟨P_L2, hP_sm, hP_ae_Icc, hP_norm, hP_memLp, hP_int⟩, ?_⟩
  intro Q hQ
  have hQP_ae : Q =ᵐ[volume.restrict (Icc a b)] P_L2 := by
    have hmem : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ∈ Icc a b :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem, hQ] with t ht hQt
    rw [Lp.ext_iff]
    exact hQt.trans (hP_ae_Icc t ht).symm
  have hQ_asm : AEStronglyMeasurable Q (volume.restrict (Icc a b)) :=
    hP_sm.aestronglyMeasurable.congr hQP_ae.symm
  have hQ_asm_Ioc : AEStronglyMeasurable Q (volume.restrict (Ioc a b)) :=
    hQ_asm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hQ_memLp : MemLp Q 2 (volume.restrict (Icc a b)) :=
    hP_memLp.ae_eq hQP_ae.symm
  have hQ_int : IntegrableOn Q (Icc a b) volume :=
    hP_int.congr_fun_ae hQP_ae.symm
  exact ⟨hQ_asm, hQ_asm_Ioc, hQ_memLp, hQ_int⟩

/-- Direct specialization to the canonical `MemLp.toLp` pressure curve on `[a, b]` built from
any proof `hMem` that `w t ∈ L²(ref)` for `t ∈ Icc a b` (such as
`powerGrowth_pressure_H1_after_positive_time_topCoefficient`). -/
theorem powerGrowth_pressure_toLp_aestronglyMeasurable {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∀ (hMem : ∀ t ∈ Icc a b, MemLp (w t) 2 ref),
      let Q : ℝ → Lp ℝ 2 ref := fun t ↦ if ht : t ∈ Icc a b then (hMem t ht).toLp (w t) else 0
      AEStronglyMeasurable Q (volume.restrict (Icc a b)) ∧
      AEStronglyMeasurable Q (volume.restrict (Ioc a b)) ∧
      MemLp Q 2 (volume.restrict (Icc a b)) ∧
      IntegrableOn Q (Icc a b) volume := by
  intro hspace ref hfin φ u hu a b ha hab w hMem Q
  have hmain := (powerGrowth_exists_jointDensity_and_pressure_L2 m hK hc hi hα hp hmax hatt
    hu ha hab).2.2 Q
  apply hmain
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [Q]
  split_ifs
  exact (hMem t ht).coeFn_toLp

end PowerPressureTimeMeasurability

section CompactPressureGradientBochner

/-! Proofs by antigravity. Canonical integration by codex. -/

open MeasureTheory Set EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A finite-energy SHK power flow on a compact convex body has a unique square-integrable
weak gradient on each positive-time interval, given an a.e. strongly measurable representative
of its pressure. The density cap at the left endpoint multiplies the energy drop. -/
theorem powerGrowth_weakGradient_bochner_of_pressure_L2 {ι : Type*} [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∀ {P_L2 : ℝ → Lp ℝ 2 ref},
      AEStronglyMeasurable P_L2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : K → ℝ) =ᵐ[ref] w t) →
      (∃ G : ℝ → Lp V 2 ref,
        AEStronglyMeasurable G (volume.restrict (Icc a b)) ∧
        AEStronglyMeasurable G (volume.restrict (Ioc a b)) ∧
        MemLp G 2 (volume.restrict (Icc a b)) ∧
        MemLp G 2 (volume.restrict (Ioc a b)) ∧
        IntegrableOn G (Icc a b) volume ∧
        IntegrableOn G (Ioc a b) volume ∧
        (∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal)) ∧
      (∀ G₁ G₂ : ℝ → Lp V 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G₁ t : K → V) x, ξ x⟫ ∂ref) →
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsInteriorPressureTest K ξ →
          -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G₂ t : K → V) x, ξ x⟫ ∂ref) →
        G₁ =ᵐ[volume.restrict (Icc a b)] G₂) := by
  intro hspace ref hfin φ u hu a b ha hab M w P_L2 hP_asm hP_ae
  obtain ⟨hpt, hB_int, hB_drop⟩ :=
    powerGrowth_pressure_H1_after_positive_time_topCoefficient m hK hc hi hα hp hmax hatt hu ha hab
  exact weakGradient_bochner_of_pressure_L2 m hK hc hab hP_asm hP_ae
    (fun t ht ↦ (hpt t ht).2.2) hB_int hB_drop

/-- Bochner pressure regularity for compact, finite-energy SHK power flows. The pressure
and its distributional weak gradient are square-integrable in time on `[a,b]` for `0 < a ≤ b`.
The gradient obeys both the pointwise speed estimate and the integrated energy-drop estimate.
The companion theorem above gives a.e. uniqueness of the gradient. -/
theorem powerGrowth_pressure_bochner_H1 {ι : Type*} [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∃ (P_L2 : ℝ → Lp ℝ 2 ref) (G : ℝ → Lp V 2 ref),
        StronglyMeasurable P_L2 ∧
        MemLp P_L2 2 (volume.restrict (Icc a b)) ∧
        IntegrableOn P_L2 (Icc a b) volume ∧
        (∀ t ∈ Icc a b, (P_L2 t : K → ℝ) =ᵐ[ref] w t) ∧
        AEStronglyMeasurable G (volume.restrict (Icc a b)) ∧
        AEStronglyMeasurable G (volume.restrict (Ioc a b)) ∧
        MemLp G 2 (volume.restrict (Icc a b)) ∧
        MemLp G 2 (volume.restrict (Ioc a b)) ∧
        IntegrableOn G (Icc a b) volume ∧
        IntegrableOn G (Ioc a b) volume ∧
        (∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsInteriorPressureTest K ξ →
            -pressurePairing ref (w t) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro hspace ref hfin φ u hu a b ha hab M w
  obtain ⟨_, ⟨P_L2, hP_sm, hP_ae_all, _, hP_memLp, hP_int⟩, _⟩ :=
    powerGrowth_exists_jointDensity_and_pressure_L2 m hK hc hi hα hp hmax hatt hu ha hab
  have hP_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : K → ℝ) =ᵐ[ref] w t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hP_ae_all t ht
  obtain ⟨⟨G, hG_asm_Icc, hG_asm_Ioc, hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc,
      hG_prop, hG_sq_int, hG_drop⟩, _⟩ :=
    powerGrowth_weakGradient_bochner_of_pressure_L2 m hK hc hi hα hp hmax hatt hu ha hab
      hP_sm.aestronglyMeasurable hP_ae
  exact ⟨P_L2, G, hP_sm, hP_memLp, hP_int, hP_ae_all, hG_asm_Icc, hG_asm_Ioc,
    hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc, hG_prop, hG_sq_int, hG_drop⟩

/-- The compact finite-energy pressure is a Bochner `L²` curve with values in `H¹(int K)`.
Its value at each time in the interval has the physical pressure as first coordinate and
the distributional weak gradient as second coordinate. Author: codex. -/
theorem powerGrowth_pressure_memLp_H1 {ι : Type*} [Fintype ι] (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    ∀ {u : ℝ → SHKMeasure K}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∃ U : ℝ → interiorPressureH1 ref,
        MemLp U 2 (volume.restrict (Icc a b)) ∧
        (∀ t ∈ Icc a b, ((U t).val.1 : K → ℝ) =ᵐ[ref] w t ∧
          ‖(U t).val.2‖ ^ 2 ≤ M * metricSpeed u t ^ 2) ∧
        (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro hspace ref hfin φ u hu a b ha hab M w
  obtain ⟨P₂, G, _, hP, _, hPw, _, _, hG, _, _, _, htest, _, hdrop⟩ :=
    powerGrowth_pressure_bochner_H1 m hK hc hi hα hp hmax hatt hu ha hab
  have hweak : ∀ t ∈ Icc a b, ∀ ξ : V → V, IsInteriorPressureTest K ξ →
      -pressurePairing ref (P₂ t : K → ℝ) ξ = ∫ x : K, ⟪(G t : K → V) x, ξ x⟫ ∂ref := by
    intro t ht ξ hξ
    have hpair : pressurePairing ref (P₂ t : K → ℝ) ξ = pressurePairing ref (w t) ξ := by
      unfold pressurePairing
      apply integral_congr_ae
      filter_upwards [hPw t ht] with x hx
      rw [hx]
    rw [hpair]
    exact (htest t ht).2 ξ hξ
  obtain ⟨U, hU, hcoord⟩ := exists_memLp_interiorPressureH1 ref hP hG hweak
  refine ⟨U, hU, fun t ht ↦ ?_, ?_⟩
  · rw [hcoord t ht]
    exact ⟨hPw t ht, (htest t ht).1⟩
  · rw [intervalIntegral.integral_of_le hab] at hdrop ⊢
    calc (∫ t in Ioc a b, ‖(U t).val.2‖ ^ 2)
        = ∫ t in Ioc a b, ‖G t‖ ^ 2 := setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            rw [hcoord t (Ioc_subset_Icc_self ht)]
      _ ≤ _ := hdrop

end CompactPressureGradientBochner

end EVIPaper.Sec8

/-! ### Positive-time pressure for finite-energy flows on closed convex Euclidean domains

The localization and spatial estimates are due to antigravity. Canonical integration by codex. -/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

section UnboundedPowerPressure

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure]

/-- On an arbitrary closed Euclidean domain `Ω` (possibly of infinite reference volume),
finite spherical power energy with an attained active maximal exponent `P > 1` yields absolute
continuity, `L¹` and `L^{p_i}` integrability of the density for every index `i`, and the exact
integral formula for the energy. -/
theorem powerEuclidean_finite_density_data {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    (μ : SHKMeasure Ω) (hμ : μ ∈ dom (powerEuclideanEnergy (Ω := Ω) m hα hp)) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ρ := measureDensity μ.toHKMeasure ref
    μ.toProbabilityMeasure.toMeasure ≪ ref ∧
      μ.toProbabilityMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ref ∧ (∫ x, ρ x ∂ref) = 1 ∧
      (∀ i, Integrable (fun x ↦ ρ x ^ p i) ref) ∧
      (powerEuclideanEnergy (Ω := Ω) m hα hp μ).toReal = ∫ x, powerE α p (ρ x) ∂ref := by
  intro ref hsf ρ
  exact powerSHKEnergy_finite_density_data ref hα hp hmax hatt μ hμ

set_option maxHeartbeats 1200000 in
/-- Formula (4.3) for the relaxed power energy on an arbitrary (possibly unbounded) closed
convex Euclidean domain `Ω`, tested against compactly supported smooth interior fields.
Each perturbation stays in `Ω`, equals the identity outside a compact convex ball
`K = Ω ∩ closedBall 0 R` containing `tsupport ξ` in its interior, and cancels the unchanged
exterior energy integral identically. -/
theorem powerEuclidean_pressure_first_variation (hc : Convex ℝ Ω) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    HasCompactPressureFirstVariation ref (powerEuclideanEnergy (Ω := Ω) m hα hp)
      (fun μ x ↦ powerPressure α p (measureDensity μ.toHKMeasure ref x)) := by
  classical
  intro ref hsf μ hμ ξ hξ
  let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
  -- Localize `tsupport ξ` inside `interior (Ω ∩ closedBall 0 R)`.
  obtain ⟨R₀, hR₀⟩ := hξ.2.1.isBounded.subset_closedBall (0 : V)
  let R : ℝ := max R₀ 0 + 1
  have hR₀_lt : R₀ < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  let K : Set V := Ω ∩ closedBall (0 : V) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset
      (hΩ.inter isClosed_closedBall) inter_subset_right
  have hcK : Convex ℝ K := hc.inter (convex_closedBall (0 : V) R)
  have htsupp_ball : tsupport ξ ⊆ ball (0 : V) R :=
    hR₀.trans (closedBall_subset_ball hR₀_lt)
  have htsupp_intK : tsupport ξ ⊆ interior K := by
    rw [show K = Ω ∩ closedBall (0 : V) R from rfl, interior_inter]
    exact subset_inter hξ.2.2
      (htsupp_ball.trans (interior_maximal ball_subset_closedBall isOpen_ball))
  have hξK : IsInteriorPressureTest K ξ := ⟨hξ.1, htsupp_intK⟩
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let refK : Measure K := m.comap (Subtype.val : K → V)
  let _ : IsFiniteMeasure refK := finiteMeasure_comap_compact m hK
  let ιK : K → Ω := fun y ↦ ⟨y.1, y.2.1⟩
  have hιK_meas : Measurable ιK := (continuous_subtype_val.subtype_mk _).measurable
  let A : Set Ω := Subtype.val ⁻¹' K
  have hA_meas : MeasurableSet A := (hK.isClosed.preimage continuous_subtype_val).measurableSet
  -- Identify `ref.restrict A` with `refK.map ιK`.
  have href_map : refK.map ιK = ref.restrict A := by
    ext1 S hS
    rw [Measure.map_apply hιK_meas hS, Measure.restrict_apply hS,
      comap_subtype_coe_apply hK.measurableSet, comap_subtype_coe_apply hΩ.measurableSet]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ιK x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨z, ⟨hzS, hzK⟩, rfl⟩
      exact ⟨⟨z.1, hzK⟩, hzS, rfl⟩
  have hwd_map : ∀ (g : Ω → ℝ), Measurable g →
      (refK.withDensity (fun y ↦ ENNReal.ofReal (g (ιK y)))).map ιK =
        (ref.restrict A).withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    intro g hg
    ext1 S hS
    rw [Measure.map_apply hιK_meas hS, withDensity_apply _ (hιK_meas hS),
      withDensity_apply _ hS, ← href_map,
      setLIntegral_map hS hg.ennreal_ofReal hιK_meas]
  have hwd_add : ∀ (f : Ω → ℝ≥0∞),
      (ref.restrict A).withDensity f + (ref.restrict Aᶜ).withDensity f = ref.withDensity f := by
    intro f
    ext1 S hS
    rw [Measure.add_apply, withDensity_apply _ hS, withDensity_apply _ hS, withDensity_apply _ hS,
      Measure.restrict_restrict hS, Measure.restrict_restrict hS,
      ← lintegral_union (hS.inter hA_meas.compl)
        (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right),
      ← inter_union_distrib_left, union_compl_self, inter_univ]
  have hmap_add : ∀ (μ₁ μ₂ : Measure Ω) {f : Ω → Ω}, Measurable f →
      (μ₁ + μ₂).map f = μ₁.map f + μ₂.map f := by
    intro μ₁ μ₂ f hf
    ext1 S hS
    simp only [Measure.map_apply hf hS, Measure.add_apply]
  -- Extract finite-energy density data for `μ` on `Ω` and restrict to `K`.
  let r : Ω → ℝ := measureDensity μ.toHKMeasure ref
  let rK : K → ℝ := fun y ↦ r (ιK y)
  obtain ⟨_, hdata, hm, hr0, _, _, hi, he⟩ :=
    powerEuclidean_finite_density_data m hα hp hmax hatt μ hμ
  have hmK : Measurable rK := hm.comp hιK_meas
  have hrK0 : ∀ y : K, 0 ≤ rK y := fun y ↦ hr0 (ιK y)
  have hiK (i : ι) : Integrable (fun y : K ↦ rK y ^ p i) refK := by
    have h1 : Integrable (fun x : Ω ↦ r x ^ p i) (ref.restrict A) := (hi i).integrableOn
    rw [← href_map] at h1
    exact (integrable_map_measure (hm.pow_const (p i)).aestronglyMeasurable
      hιK_meas.aemeasurable).mp h1
  -- Global deformation `T t x = x + t • ξ x` (identity outside `K`).
  let T (t : ℝ) (x : V) := x + t • ξ x
  let dT (t : ℝ) (x : V) := (1 : V →L[ℝ] V) + t • fderiv ℝ ξ x
  let F (t : ℝ) : Ω → Ω := if h : MapsTo (T t) Ω Ω then h.restrict (T t) Ω Ω else id
  let ν (t : ℝ) : SHKMeasure Ω := SHKMeasure.mk (μ.toProbabilityMeasure.map (F t))
  let GK (t : ℝ) : ℝ := ∑ i, α i * ∫ y : K, rK y ^ p i * pressureJac ξ t y ^ (1 - p i) ∂refK
  let E_out : ℝ := ∑ i, α i * ∫ x in Aᶜ, r x ^ p i ∂ref
  have hder (t : ℝ) (x : V) : HasFDerivAt (T t) (dT t x) x :=
    (hasFDerivAt_id x).fun_add ((hξ.1.differentiable (by norm_num) x).hasFDerivAt.const_smul t)
  have hdTcont (t : ℝ) : Continuous (dT t) :=
    (continuous_const (y := (1 : V →L[ℝ] V))).add ((hξ.1.continuous_fderiv (by norm_num)).const_smul t)
  have hJ (t : ℝ) : ContinuousOn (fun x ↦ (dT t x).det) K :=
    ((contDiff_det_endomorphism V (n := 1)).continuous.comp (hdTcont t)).continuousOn
  have hT_out (t : ℝ) {x : V} (hx : x ∉ K) : T t x = x := by
    have hnot : x ∉ tsupport ξ := fun h ↦ hx (interior_subset (htsupp_intK h))
    simp [T, image_eq_zero_of_notMem_tsupport hnot]
  have hmove : ∀ᶠ t in 𝓝 (0 : ℝ), Measurable (F t) ∧
      (∀ x : Ω, (F t x : V) = T t x) ∧ φ (ν t) = ((GK t + E_out : ℝ) : EReal) := by
    filter_upwards [eventually_pressure_deformation hK hcK hξK] with t ht
    obtain ⟨hmapK, hinjK, hboundK⟩ := ht
    have hmapΩ : MapsTo (T t) Ω Ω := by
      intro x hx
      by_cases hxK : x ∈ K
      · exact (hmapK hxK).1
      · rwa [hT_out t hxK]
    have hF : F t = hmapΩ.restrict (T t) Ω Ω := dite_eq_left hmapΩ
    have hTcont : Continuous (T t) := continuous_id.add (continuous_const.smul hξ.1.continuous)
    have hfm : Measurable (F t) := hF ▸ ((hTcont.comp continuous_subtype_val).subtype_mk _).measurable
    have hF_val (x : Ω) : (F t x : V) = T t x := by rw [hF]; rfl
    have hpos (x : V) (hx : x ∈ K) : 0 < (dT t x).det :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans (hboundK x hx)
    -- Apply compact change of variables on `K`.
    let FK : K → K := hmapK.restrict (T t) K K
    have hFK_meas : Measurable FK := ((hTcont.comp continuous_subtype_val).subtype_mk _).measurable
    obtain ⟨wK, hwK, hwK0, houtK, hmomentK⟩ := pressure_pushforward_moments m hK
      (fun x _ ↦ (hder t x).hasFDerivWithinAt) hinjK hmapK hpos (hJ t) hmK hrK0
    -- Glue `wK` on `A = Ω ∩ closedBall 0 R` and `r` on `Aᶜ`.
    let wFull : Ω → ℝ := fun x ↦ if hx : (x : V) ∈ K then wK ⟨x.1, hx⟩ else r x
    have hwFull_meas : Measurable wFull := by
      apply measurable_of_restrict_of_restrict_compl hA_meas
      · have hrest : A.domRestrict wFull = fun z : A ↦ wK ⟨z.1.1, z.2⟩ := by
          funext z
          exact dite_eq_left z.2
        rw [hrest]
        exact hwK.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).measurable
      · have hrest : Aᶜ.domRestrict wFull = fun z : ↥(Aᶜ) ↦ r z.1 := by
          funext z
          exact dite_eq_right (show (z.1 : V) ∉ K from z.2)
        rw [hrest]
        exact hm.comp measurable_subtype_coe
    have hwFull0 (x : Ω) : 0 ≤ wFull x := by
      dsimp only [wFull]
      split_ifs with hx
      · exact hwK0 ⟨x.1, hx⟩
      · exact hr0 x
    have hwFull_ιK (y : K) : wFull (ιK y) = wK y := dite_eq_left y.2
    have hF_ιK : F t ∘ ιK = ιK ∘ FK := by
      funext y
      apply Subtype.ext
      exact hF_val (ιK y)
    have hF_compl : ∀ x ∈ Aᶜ, F t x = x := by
      intro x hx
      apply Subtype.ext
      exact (hF_val x).trans (hT_out t hx)
    -- Push forward `μ = μ|_A + μ|_{Aᶜ}` under `F t`.
    have hν : (ν t).toHKMeasure.toFiniteMeasure.toMeasure =
        ref.withDensity (fun x ↦ ENNReal.ofReal (wFull x)) := by
      change μ.toProbabilityMeasure.toMeasure.map (F t) = _
      rw [hdata]
      set μm := ref.withDensity (fun x ↦ ENNReal.ofReal (r x))
      have hsplit : μm = μm.restrict A + μm.restrict Aᶜ :=
        (Measure.restrict_add_restrict_compl hA_meas).symm
      rw [hsplit, hmap_add _ _ hfm]
      have hpartA : (μm.restrict A).map (F t) =
          (ref.restrict A).withDensity (fun x ↦ ENNReal.ofReal (wFull x)) := by
        have h1 : μm.restrict A = (refK.withDensity (fun y ↦ ENNReal.ofReal (rK y))).map ιK := by
          rw [hwd_map r hm, restrict_withDensity hA_meas]
        rw [h1, Measure.map_map hfm hιK_meas, hF_ιK, ← Measure.map_map hιK_meas hFK_meas, houtK]
        simpa only [hwFull_ιK] using hwd_map wFull hwFull_meas
      have hpartAc : (μm.restrict Aᶜ).map (F t) =
          (ref.restrict Aᶜ).withDensity (fun x ↦ ENNReal.ofReal (wFull x)) := by
        have hcongr : (μm.restrict Aᶜ).map (F t) = (μm.restrict Aᶜ).map id := by
          refine Measure.map_congr ?_
          filter_upwards [ae_restrict_mem hA_meas.compl] with x hx
          exact hF_compl x hx
        rw [hcongr, Measure.map_id, restrict_withDensity hA_meas.compl]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem hA_meas.compl] with x hx
        dsimp only [wFull]
        rw [dite_eq_right (show (x : V) ∉ K from hx)]
      rw [hpartA, hpartAc, hwd_add]
    have heqw : measureDensity (ν t).toHKMeasure ref =ᵐ[ref] wFull := by
      filter_upwards [Measure.rnDeriv_withDensity ref hwFull_meas.ennreal_ofReal] with x hx
      change ((ν t).toHKMeasure.toFiniteMeasure.toMeasure.rnDeriv ref x).toReal = wFull x
      rw [hν, hx, ENNReal.toReal_ofReal (hwFull0 x)]
    -- Compute each power moment on `Ω = A ∪ Aᶜ`.
    have hqK (i : ι) := hmomentK (p i) (zero_lt_one.trans (hp i))
      (integrable_mul_pressureJac (hiK i) hξ.1 hpos (1 - p i))
    have hq_full (i : ι) : Integrable (fun x : Ω ↦ wFull x ^ p i) ref ∧
        (∫ x : Ω, wFull x ^ p i ∂ref) =
          (∫ y : K, rK y ^ p i * pressureJac ξ t y ^ (1 - p i) ∂refK) +
            (∫ x in Aᶜ, r x ^ p i ∂ref) := by
      have hA_int : IntegrableOn (fun x : Ω ↦ wFull x ^ p i) A ref := by
        change Integrable (fun x : Ω ↦ wFull x ^ p i) (ref.restrict A)
        rw [← href_map]
        refine (integrable_map_measure (hwFull_meas.pow_const (p i)).aestronglyMeasurable
          hιK_meas.aemeasurable).mpr ?_
        simpa only [Function.comp_def, hwFull_ιK] using (hqK i).1
      have hAc_int : IntegrableOn (fun x : Ω ↦ wFull x ^ p i) Aᶜ ref := by
        refine (hi i).integrableOn.congr_fun (fun x hx ↦ ?_) hA_meas.compl
        dsimp only [wFull]
        rw [dite_eq_right (show (x : V) ∉ K from hx)]
      have hfull_int : Integrable (fun x : Ω ↦ wFull x ^ p i) ref := by
        rw [← integrableOn_univ, ← union_compl_self A]
        exact hA_int.union hAc_int
      refine ⟨hfull_int, ?_⟩
      rw [← setIntegral_univ, ← union_compl_self A,
        setIntegral_union disjoint_compl_right hA_meas.compl hA_int hAc_int]
      congr 1
      · change (∫ x, wFull x ^ p i ∂(ref.restrict A)) = _
        rw [← href_map,
          integral_map hιK_meas.aemeasurable (hwFull_meas.pow_const (p i)).aestronglyMeasurable]
        simp only [hwFull_ιK]
        exact (hqK i).2
      · refine setIntegral_congr_fun hA_meas.compl fun x hx ↦ ?_
        dsimp only [wFull]
        rw [dite_eq_right (show (x : V) ∉ K from hx)]
    have heq : (fun x ↦ powerE α p (measureDensity (ν t).toHKMeasure ref x)) =ᵐ[ref]
        (fun x ↦ powerE α p (wFull x)) := heqw.mono fun x hx ↦ congrArg (powerE α p) hx
    have hint : Integrable (fun x ↦ powerE α p (wFull x)) ref :=
      integrable_finsetSum _ fun i _ ↦ (hq_full i).1.const_mul (α i)
    refine ⟨hfm, hF_val, ?_⟩
    have hv := relaxedEnergy_ac_eq_integral_of_guard (isEnergyDensity_powerE hα (fun i ↦ (hp i).le))
      ref (ν t).toHKMeasure (by rw [energyNegative_powerE _ hα]; exact ENNReal.zero_ne_top)
      (hν ▸ withDensity_absolutelyContinuous _ _) (hint.congr heq.symm)
    change φ (ν t) = _ at hv
    rw [hv, integral_congr_ae heq]
    congr 1
    change (∫ x, ∑ i, α i * wFull x ^ p i ∂ref) = GK t + E_out
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (hq_full i).1.const_mul (α i))]
    simp_rw [integral_const_mul, (hq_full _).2, mul_add]
    rw [Finset.sum_add_distrib]
  -- Evaluate `(φ μ).toReal = GK 0 + E_out`.
  have hzero : (φ μ).toReal = GK 0 + E_out := by
    rw [he]
    change (∫ x, ∑ i, α i * r x ^ p i ∂ref) = GK 0 + E_out
    rw [integral_finsetSum Finset.univ (fun i _ ↦ (hi i).const_mul (α i))]
    have hsplit_i (i : ι) :
        (∫ x : Ω, r x ^ p i ∂ref) =
          (∫ y : K, rK y ^ p i ∂refK) + (∫ x in Aᶜ, r x ^ p i ∂ref) := by
      rw [← setIntegral_univ, ← union_compl_self A,
        setIntegral_union disjoint_compl_right hA_meas.compl (hi i).integrableOn (hi i).integrableOn]
      congr 1
      change (∫ x, r x ^ p i ∂(ref.restrict A)) = _
      rw [← href_map, integral_map hιK_meas.aemeasurable (hm.pow_const (p i)).aestronglyMeasurable]
    have hsum_eq : (∑ i, ∫ x : Ω, α i * r x ^ p i ∂ref) =
        ∑ i, (α i * ∫ y : K, rK y ^ p i ∂refK + α i * ∫ x in Aᶜ, r x ^ p i ∂ref) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, hsplit_i i, mul_add]
    change (∑ i, ∫ x : Ω, α i * r x ^ p i ∂ref) = GK 0 + E_out
    rw [hsum_eq, Finset.sum_add_distrib]
    congr 1
    unfold GK
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [pressureJac, zero_smul, add_zero, show (1 : V →L[ℝ] V).det = 1 from LinearMap.det_id,
      Real.one_rpow, mul_one]
  -- Identify the pressure pairing on `K` and on `Ω`.
  have hpair_eq : pressurePairing refK (fun y ↦ powerPressure α p (rK y)) ξ =
      pressurePairing ref (fun x ↦ powerPressure α p (r x)) ξ := by
    unfold pressurePairing
    have hw_int : Integrable (fun x ↦ powerPressure α p (r x)) ref :=
      integrable_finsetSum _ fun i _ ↦ (hi i).const_mul (α i * (p i - 1))
    obtain ⟨B, hB⟩ := hξ.hasCompactSupport_divergence.exists_bound_of_continuous
      hξ.continuous_divergence
    have hf_int : Integrable
        (fun x : Ω ↦ powerPressure α p (r x) * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap)
        ref :=
      hw_int.mul_bdd (hξ.continuous_divergence.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hB x)
    rw [← setIntegral_univ (μ := ref), ← union_compl_self A,
      setIntegral_union disjoint_compl_right hA_meas.compl hf_int.integrableOn hf_int.integrableOn]
    have hzero_out : ∫ x in Aᶜ,
        powerPressure α p (r x) * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap ∂ref = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hnot : (x : V) ∉ tsupport ξ := fun h ↦ (show (x : V) ∉ K from hx) (interior_subset (htsupp_intK h))
      simp only [fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.toLinearMap_zero,
        map_zero, mul_zero]
    rw [hzero_out, add_zero]
    change _ = ∫ x, powerPressure α p (r x) * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap
      ∂(ref.restrict A)
    have hf_asm_map : AEStronglyMeasurable
        (fun x : Ω ↦ powerPressure α p (r x) * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap)
        (refK.map ιK) := by
      rw [href_map]
      exact hf_int.integrableOn.aestronglyMeasurable
    rw [← href_map, integral_map hιK_meas.aemeasurable hf_asm_map]
  have hd := (power_pressure_jacobian_derivative α p hiK hξ.1).neg
  rw [hpair_eq] at hd
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  simp only [neg_neg] at hlim
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [hmove.filter_mono nhdsWithin_le_nhds] with t ht
    exact ⟨ht.1.aemeasurable, ae_of_all _ ht.2.1,
      (show φ (ν t) < ⊤ by rw [ht.2.2]; exact EReal.coe_lt_top _)⟩
  · apply hlim.congr'
    filter_upwards [hmove.filter_mono nhdsWithin_le_nhds] with t ht
    change slope (-GK) 0 t = ((φ μ).toReal - (φ (ν t)).toReal) / t
    rw [ht.2.2, EReal.toReal_coe, hzero, slope_fun_def_field]
    simp only [Pi.neg_apply, sub_zero]
    ring

/-- Lemma 4.1 for the concrete power energy on an arbitrary (possibly unbounded) closed convex
Euclidean domain `Ω`. The pressure is integrable and has an integrable distributional gradient
against compactly supported smooth interior tests, represented by the density times an `L²(μ)`
vector field. -/
theorem powerEuclidean_pressure_weak_gradient (hc : Convex ℝ Ω) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ μ ∈ dom φ, metricSlope φ μ < ⊤ →
      let r := measureDensity μ.toHKMeasure ref
      let w := fun x ↦ powerPressure α p (r x)
      Integrable w ref ∧ ∃ v : Lp V 2 μ.toProbabilityMeasure.toMeasure,
        ‖v‖ ≤ (metricSlope φ μ).toReal ∧ Integrable (fun x ↦ r x • v x) ref ∧
        (∫ x, ‖r x • v x‖ ∂ref) ≤ (metricSlope φ μ).toReal ∧
        ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref w ξ = ∫ x : Ω, ⟪r x • v x, ξ x⟫ ∂ref := by
  intro ref hsf φ μ hμ hs r w
  have hbot : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  obtain ⟨_, hwith, hm, hr0, _, _, hi, _⟩ :=
    powerEuclidean_finite_density_data m hα hp hmax hatt μ hμ
  have hw : Integrable w ref :=
    integrable_finsetSum _ fun i _ ↦ (hi i).const_mul (α i * (p i - 1))
  exact ⟨hw, compactPressure_weak_gradient_le_shk_slope
    (powerEuclidean_pressure_first_variation m hc hα hp hmax hatt)
    hbot hμ hs hw hm hr0 hwith⟩

/-- Spatial part of D2–D3 Theorem 4.1(3) on an arbitrary (possibly unbounded) closed convex
Euclidean domain `Ω`. At a bounded finite-energy density of finite SHK slope, the pressure lies
in `L^∞ ∩ L¹ ∩ L²` (even when `ref Ω = ∞`, via `w² ≤ powerPressure α p M * w`) and has an
`L²(ref; V)` interior weak gradient whose squared `L²` norm is bounded by the density cap times
the squared SHK slope. -/
theorem powerEuclidean_pressure_H1_of_density_bound (hc : Convex ℝ Ω) {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {P : ℝ} (hmax : ∀ i, p i ≤ P)
    (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ μ ∈ dom φ, metricSlope φ μ < ⊤ → ∀ M : ℝ, 0 ≤ M →
      let r := measureDensity μ.toHKMeasure ref
      let w := fun x ↦ powerPressure α p (r x)
      (∀ᵐ x ∂ref, r x ≤ M) →
        MemLp w ⊤ ref ∧ Integrable w ref ∧ MemLp w 2 ref ∧
        ∃ g : Ω → V, MemLp g 2 ref ∧
          (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * (metricSlope φ μ).toReal ^ 2 ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref w ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref := by
  intro ref hsf φ μ hμ hs M hM r w hcap
  obtain ⟨hw, v, hv, hg, _, hid⟩ :=
    powerEuclidean_pressure_weak_gradient m hc hα hp hmax hatt μ hμ hs
  obtain ⟨_, hwith, hm, hr0, _, _, _, _⟩ :=
    powerEuclidean_finite_density_data m hα hp hmax hatt μ hμ
  have hcoef (i : ι) : 0 ≤ α i * (p i - 1) := mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)
  have hwpos (x : Ω) : 0 ≤ w x := powerE_nonneg (p := p) hcoef (hr0 x)
  have hwb : ∀ᵐ x ∂ref, ‖w x‖ ≤ powerPressure α p M := by
    filter_upwards [hcap] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hwpos x)]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hr0 x) hx (zero_lt_one.trans (hp i)).le) (hcoef i)
  have hw2_int : Integrable (fun x ↦ ‖w x‖ ^ 2) ref := by
    refine (hw.const_mul (powerPressure α p M)).mono' (hw.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hwb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    calc ‖w x‖ * ‖w x‖ ≤ powerPressure α p M * ‖w x‖ :=
          mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = powerPressure α p M * w x := by rw [Real.norm_eq_abs, abs_of_nonneg (hwpos x)]
  have hw2 : MemLp w 2 ref :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr hw2_int
  obtain ⟨hmem, hnorm⟩ := density_smul_l2 ref μ.toProbabilityMeasure.toMeasure
    hm hr0 hwith hcap v hg.aestronglyMeasurable
  exact ⟨memLp_top_of_bound hw.aestronglyMeasurable _ hwb, hw, hw2, _, hmem,
    hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) hM), hid⟩

/-- **D2–D3 Theorem 4.1(3) on arbitrary (possibly unbounded) closed convex Euclidean domains
with nonempty interior (full top-power coefficient).**
For every finite-energy SHK power sublevel solution `u` and every positive time interval `[a, b]`
(`0 < a ≤ b`), with density cap `M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a`
from time `a`:
1. At every `t ∈ [a, b]`, the density is bounded by `M` `ref`-a.e., the pressure `w t` lies in
   `L^∞ ∩ L¹ ∩ L²(ref)`, and there exists an `L²(ref; V)` weak gradient `g` against all compactly
   supported smooth interior tests with `∫ ‖g‖² ∂ref ≤ M * metricSpeed u t ^ 2`.
2. The majorant `t ↦ M * metricSpeed u t ^ 2` is integrable on `(a, b]` and satisfies the
   energy-drop estimate `∫ t in a..b, M * metricSpeed u t ^ 2 ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal)`.
No boundedness or finite-volume assumption on `Ω` is required. -/
theorem powerEuclidean_pressure_H1_after_positive_time_topCoefficient
    (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∀ t ∈ Icc a b,
        (∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M) ∧
        MemLp (w t) ⊤ ref ∧ Integrable (w t) ref ∧ MemLp (w t) 2 ref ∧
        ∃ g : Ω → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref) ∧
      IntegrableOn (fun t ↦ M * metricSpeed u t ^ 2) (Ioc a b) ∧
      (∫ t in a..b, M * metricSpeed u t ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro ref hsf φ u hu a b ha hab M w
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hA : 0 < powerTopCoefficient α p P :=
    hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hC₀ : 0 < (φ (u 0)).toReal :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (u 0)
      (hu.mem_dom le_rfl)
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hA hP hC₀ ha).le
  have hb : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  obtain ⟨hs₂, haction⟩ := hu.action_le_energyDrop hb hlsc ha.le hab
  refine ⟨?_, hs₂.integrable_sq.const_mul M, ?_⟩
  · intro t ht
    have ht₀ : 0 < t := ha.trans_le ht.1
    have hcap_t : ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M := by
      have hinst := (powerEuclidean_instant_density_bound_topCoefficient m hc hi hα hp hmax
        ⟨j, hj, hjP⟩ hu ht₀).2
      have hanti := shkPowerInstantBound_antitone_time hA hP hC₀ ha ht.1
      exact hinst.mono fun _ hx ↦ hx.trans hanti
    have hs := (hu.isBaseSolution_initial hb).metricSlope_le_metricSpeed hb hlsc ht₀
    obtain ⟨hTop, h1, h2, g, hg, hnorm, htest⟩ := powerEuclidean_pressure_H1_of_density_bound
      m hc hα hp hmax ⟨j, hj, hjP⟩ (u t) (hu.mem_dom ht₀.le)
      (hs.trans_lt (EReal.coe_lt_top _)) M hM hcap_t
    exact ⟨hcap_t, hTop, h1, h2, g, hg,
      hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (EReal.toReal_nonneg (metricSlope_nonneg φ _)) (metricSlope_toReal_le hs) 2) hM),
      htest⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left haction hM

/-- Single-coefficient corollary of `powerEuclidean_pressure_H1_after_positive_time_topCoefficient`,
mirroring `powerGrowth_pressure_H1_after_positive_time` on arbitrary closed convex domains. -/
theorem powerEuclidean_pressure_H1_after_positive_time
    (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (j : ι) (hj : 0 < α j) (hjP : p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (α j) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∀ t ∈ Icc a b,
        (∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M) ∧
        MemLp (w t) ⊤ ref ∧ Integrable (w t) ref ∧ MemLp (w t) 2 ref ∧
        ∃ g : Ω → V, MemLp g 2 ref ∧ (∫ x, ‖g x‖ ^ 2 ∂ref) ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪g x, ξ x⟫ ∂ref) ∧
      IntegrableOn (fun t ↦ M * metricSpeed u t ^ 2) (Ioc a b) ∧
      (∫ t in a..b, M * metricSpeed u t ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro ref hsf φ u hu a b ha hab M w
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  have hP : 1 < P := hjP ▸ hp j
  have hC₀ : 0 < (φ (u 0)).toReal :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (u 0)
      (hu.mem_dom le_rfl)
  have hMtop_le : shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a ≤ M :=
    shkPowerInstantBound_antitone_coefficient hj (le_powerTopCoefficient_of_eq hα j hjP) hP hC₀ ha
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hj hP hC₀ ha).le
  have hb : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  obtain ⟨hpt, _, _⟩ := powerEuclidean_pressure_H1_after_positive_time_topCoefficient
    m hc hi hα hp hmax ⟨j, hj, hjP⟩ hu ha hab
  obtain ⟨hs₂, haction⟩ := hu.action_le_energyDrop hb hlsc ha.le hab
  refine ⟨?_, hs₂.integrable_sq.const_mul M, ?_⟩
  · intro t ht
    obtain ⟨hcap_top, hTop, h1, h2, g, hg, hnorm, htest⟩ := hpt t ht
    exact ⟨hcap_top.mono fun _ hx ↦ hx.trans hMtop_le, hTop, h1, h2, g, hg,
      hnorm.trans (mul_le_mul_of_nonneg_right hMtop_le (sq_nonneg _)), htest⟩
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left haction hM

end UnboundedPowerPressure

end EVIPaper.Sec8

/-! ### Bochner regularity of the pressure along finite-energy flows on closed convex domains

Proofs by antigravity. Canonical integration by codex. -/

namespace EVIPaper.Sec8

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

section UnboundedScalarPressureTime

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] {Ω : Set V} [hΩ : IsClosed Ω]
  (m : Measure V) [m.IsAddHaarMeasure]

/-- **Unbounded-domain joint density and scalar pressure `L²`-valued time measurability.**
For a finite-energy SHK power sublevel solution `u` on an arbitrary closed convex Euclidean domain
`Ω` with nonempty interior and restricted additive Haar measure `ref` (possibly `ref Ω = ∞`), and
any positive time interval `[a, b]` (`0 < a ≤ b`), with density cap
`M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a`:
1. There exists a jointly measurable nonnegative density `ρ : ℝ → Ω → ℝ` agreeing with
   `measureDensity (u t).toHKMeasure ref` `ref`-a.e. at **every** `t ≥ 0` and satisfying
   `ρ t x ≤ M` `ref`-a.e. at **every** `t ∈ Icc a b`.
2. There exists a globally `StronglyMeasurable` pressure curve `P_L2 : ℝ → Lp ℝ 2 ref` agreeing
   with `powerPressure α p (measureDensity (u t).toHKMeasure ref ·)` `ref`-a.e. at **every**
   `t ∈ Icc a b`, uniformly bounded in `L²(ref)` independently of `ref Ω`, and belonging to
   `MemLp ... 2` and `IntegrableOn` on `Icc a b`.
3. Every `L²(ref)`-valued map `Q : ℝ → Lp ℝ 2 ref` agreeing with the physical pressure `ref`-a.e.
   for `volume`-a.e. `t ∈ Icc a b` is `AEStronglyMeasurable` on `Icc a b` and `Ioc a b`, and lies
   in `MemLp ... 2` and `IntegrableOn` on `Icc a b`. -/
theorem powerEuclidean_exists_jointDensity_and_pressure_L2
    (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let C_M := ∑ i, α i * (p i - 1) * M ^ (p i - 1)
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      (∃ ρ : ℝ → Ω → ℝ,
        Measurable (Function.uncurry ρ) ∧
        (∀ t x, 0 ≤ ρ t x) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂ref, ρ t x = measureDensity (u t).toHKMeasure ref x) ∧
        (∀ t ∈ Icc a b, ∀ᵐ x ∂ref, ρ t x ≤ M)) ∧
      (∃ P_L2 : ℝ → Lp ℝ 2 ref,
        StronglyMeasurable P_L2 ∧
        (∀ t ∈ Icc a b, (P_L2 t : Ω → ℝ) =ᵐ[ref] w t) ∧
        (∀ t : ℝ, ‖P_L2 t‖ ≤ Real.sqrt (powerPressure α p M * C_M)) ∧
        MemLp P_L2 2 (volume.restrict (Icc a b)) ∧
        IntegrableOn P_L2 (Icc a b) volume) ∧
      (∀ Q : ℝ → Lp ℝ 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), (Q t : Ω → ℝ) =ᵐ[ref] w t) →
          AEStronglyMeasurable Q (volume.restrict (Icc a b)) ∧
          AEStronglyMeasurable Q (volume.restrict (Ioc a b)) ∧
          MemLp Q 2 (volume.restrict (Icc a b)) ∧
          IntegrableOn Q (Icc a b) volume) := by
  intro ref hsf φ u hu a b ha _hab M C_M w
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : SeparableSpace (Lp ℝ 2 ref) := separableSpace_Lp_closed_subset_vec m (by norm_num)
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hA : 0 < powerTopCoefficient α p P :=
    hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hC₀ : 0 < (φ (u 0)).toReal :=
    powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (u 0)
      (hu.mem_dom le_rfl)
  have hM : 0 ≤ M := (shkPowerInstantBound_pos hA hP hC₀ ha).le
  have hCM_nn : 0 ≤ C_M :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le))
        (Real.rpow_nonneg hM _)
  have hPM_nn : 0 ≤ powerPressure α p M := powerPressure_nonneg hα hp hM
  -- Uniform cap on `Icc a b` directly from `4eb` + time antitonicity.
  have hcap_Icc : ∀ t ∈ Icc a b, ∀ᵐ x ∂ref, measureDensity (u t).toHKMeasure ref x ≤ M := by
    intro t ht
    have ht₀ : 0 < t := ha.trans_le ht.1
    have hinst := (powerEuclidean_instant_density_bound_topCoefficient m hc hi hα hp hmax
      ⟨j, hj, hjP⟩ hu ht₀).2
    have hanti := shkPowerInstantBound_antitone_time hA hP hC₀ ha ht.1
    exact hinst.mono fun _ hx ↦ hx.trans hanti
  -- Construct a jointly measurable nonnegative density on all of `ℝ × Ω`.
  obtain ⟨ρ, hρ_meas, hρ_nn, hρ_ae, hρ_max_ae⟩ :=
    shkCurveOnIci_exists_jointDensity_sigmaFinite ref hu.continuousOn
  have hρ_cap_Icc : ∀ t ∈ Icc a b, ∀ᵐ x ∂ref, ρ t x ≤ M := by
    intro t ht
    filter_upwards [hρ_ae t (ha.le.trans ht.1), hcap_Icc t ht] with x hx1 hx2
    rwa [hx1]
  -- Clip at `M`: `W t x = powerPressure α p (min (ρ t x) M)` is globally in `L²(ref)`!
  let W : ℝ → Ω → ℝ := fun t x ↦ powerPressure α p (min (ρ t x) M)
  have hW_meas : Measurable (Function.uncurry W) :=
    (measurable_powerPressure α p).comp (hρ_meas.min measurable_const)
  have hW_linear : ∀ t x, 0 ≤ W t x ∧ W t x ≤ powerPressure α p M ∧ W t x ≤ C_M * ρ t x := by
    intro t x
    have hmin_nn : 0 ≤ min (ρ t x) M := le_min (hρ_nn t x) hM
    have hmin_M : min (ρ t x) M ≤ M := min_le_right _ _
    have hmin_ρ : min (ρ t x) M ≤ ρ t x := min_le_left _ _
    refine ⟨powerPressure_nonneg hα hp hmin_nn, powerPressure_mono hα hp hmin_nn hmin_M, ?_⟩
    unfold W powerPressure powerE
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hci_nn : 0 ≤ α i * (p i - 1) := mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)
    have hpow_le : min (ρ t x) M ^ p i ≤ M ^ (p i - 1) * ρ t x := by
      rcases eq_or_lt_of_le hmin_nn with hzero | hpos
      · rw [← hzero, Real.zero_rpow (zero_lt_one.trans (hp i)).ne']
        exact mul_nonneg (Real.rpow_nonneg hM _) (hρ_nn t x)
      · have hsplit : min (ρ t x) M ^ p i = min (ρ t x) M ^ (p i - 1) * min (ρ t x) M := by
          rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        rw [hsplit]
        exact mul_le_mul (Real.rpow_le_rpow hmin_nn hmin_M (sub_nonneg.mpr (hp i).le))
          hmin_ρ hmin_nn (Real.rpow_nonneg hM _)
    calc α i * (p i - 1) * min (ρ t x) M ^ p i
        ≤ α i * (p i - 1) * (M ^ (p i - 1) * ρ t x) := mul_le_mul_of_nonneg_left hpow_le hci_nn
      _ = α i * (p i - 1) * M ^ (p i - 1) * ρ t x := by ring
  have hρ_int (t : ℝ) : Integrable (ρ t) ref ∧ (∫ x, ρ t x ∂ref) ≤ 1 := by
    have h1 : Integrable (measureDensity (u (max t 0)).toHKMeasure ref) ref :=
      Measure.integrable_toReal_rnDeriv
    have h2 : Integrable (ρ t) ref := h1.congr ((hρ_max_ae t).mono fun _ h ↦ h.symm)
    refine ⟨h2, ?_⟩
    rw [integral_congr_ae (hρ_max_ae t)]
    have h3 := Measure.integral_toReal_rnDeriv'
      (μ := (u (max t 0)).toHKMeasure.toFiniteMeasure.toMeasure) (ν := ref)
    change (∫ x, (((u (max t 0)).toHKMeasure.toFiniteMeasure.toMeasure).rnDeriv ref x).toReal ∂ref) ≤ 1
    rw [h3]
    have hprob : ((u (max t 0)).toHKMeasure.toFiniteMeasure.toMeasure).real univ = 1 := by
      change (u (max t 0)).toProbabilityMeasure.toMeasure.real univ = 1
      simp
    have hsing_nn : 0 ≤ (((u (max t 0)).toHKMeasure.toFiniteMeasure.toMeasure).singularPart ref).real univ :=
      ENNReal.toReal_nonneg
    linarith
  have hW_sq_int (t : ℝ) : Integrable (fun x ↦ ‖W t x‖ ^ 2) ref ∧
      (∫ x, ‖W t x‖ ^ 2 ∂ref) ≤ powerPressure α p M * C_M := by
    have hW_asm : AEStronglyMeasurable (W t) ref :=
      (hW_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hdom : Integrable (fun x ↦ (powerPressure α p M * C_M) * ρ t x) ref :=
      (hρ_int t).1.const_mul (powerPressure α p M * C_M)
    have hpt_le : ∀ x, ‖W t x‖ ^ 2 ≤ (powerPressure α p M * C_M) * ρ t x := by
      intro x
      obtain ⟨h0, h1, h2⟩ := hW_linear t x
      rw [Real.norm_eq_abs, abs_of_nonneg h0, sq]
      calc W t x * W t x ≤ powerPressure α p M * (C_M * ρ t x) :=
            mul_le_mul h1 h2 h0 hPM_nn
        _ = (powerPressure α p M * C_M) * ρ t x := by ring
    have hint : Integrable (fun x ↦ ‖W t x‖ ^ 2) ref :=
      hdom.mono' (hW_asm.norm.pow 2) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt_le x)
    refine ⟨hint, ?_⟩
    calc (∫ x, ‖W t x‖ ^ 2 ∂ref)
        ≤ ∫ x, (powerPressure α p M * C_M) * ρ t x ∂ref := integral_mono hint hdom hpt_le
      _ = (powerPressure α p M * C_M) * ∫ x, ρ t x ∂ref := integral_const_mul _ _
      _ ≤ (powerPressure α p M * C_M) * 1 :=
          mul_le_mul_of_nonneg_left (hρ_int t).2 (mul_nonneg hPM_nn hCM_nn)
      _ = powerPressure α p M * C_M := mul_one _
  have hW_mem (t : ℝ) : MemLp (W t) 2 ref :=
    (memLp_two_iff_integrable_sq_norm (hW_meas.comp measurable_prodMk_left).aestronglyMeasurable).mpr
      (hW_sq_int t).1
  let P_L2 : ℝ → Lp ℝ 2 ref := fun t ↦ (hW_mem t).toLp (W t)
  have hP_sm : StronglyMeasurable P_L2 :=
    stronglyMeasurable_toLp_of_joint_measurable_of_separable ref hW_meas hW_mem
  have hP_ae_Icc : ∀ t ∈ Icc a b, (P_L2 t : Ω → ℝ) =ᵐ[ref] w t := by
    intro t ht
    filter_upwards [(hW_mem t).coeFn_toLp, hρ_ae t (ha.le.trans ht.1), hρ_cap_Icc t ht]
      with x hx1 hx2 hx3
    rw [hx1]
    dsimp [W, w]
    rw [min_eq_left hx3, hx2]
  have hP_norm (t : ℝ) : ‖P_L2 t‖ ≤ Real.sqrt (powerPressure α p M * C_M) := by
    have hsq : ‖P_L2 t‖ ^ 2 = ∫ x, ‖W t x‖ ^ 2 ∂ref := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hW_mem t).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    exact Real.le_sqrt_of_sq_le (hsq.symm ▸ (hW_sq_int t).2)
  let _ : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hP_memLp : MemLp P_L2 2 (volume.restrict (Icc a b)) :=
    MemLp.of_bound hP_sm.aestronglyMeasurable
      (Real.sqrt (powerPressure α p M * C_M)) (ae_of_all _ hP_norm)
  have hP_int : IntegrableOn P_L2 (Icc a b) volume :=
    memLp_one_iff_integrable.mp (hP_memLp.mono_exponent one_le_two)
  refine ⟨⟨ρ, hρ_meas, hρ_nn, hρ_ae, hρ_cap_Icc⟩,
    ⟨P_L2, hP_sm, hP_ae_Icc, hP_norm, hP_memLp, hP_int⟩, ?_⟩
  intro Q hQ
  have hQP_ae : Q =ᵐ[volume.restrict (Icc a b)] P_L2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hQ] with t ht hQt
    rw [Lp.ext_iff]
    exact hQt.trans (hP_ae_Icc t ht).symm
  have hQ_asm : AEStronglyMeasurable Q (volume.restrict (Icc a b)) :=
    hP_sm.aestronglyMeasurable.congr hQP_ae.symm
  have hQ_asm_Ioc : AEStronglyMeasurable Q (volume.restrict (Ioc a b)) :=
    hQ_asm.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  exact ⟨hQ_asm, hQ_asm_Ioc, hP_memLp.ae_eq hQP_ae.symm, hP_int.congr_fun_ae hQP_ae.symm⟩

end UnboundedScalarPressureTime

section UnboundedPowerBochner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A finite-energy SHK power flow on an arbitrary closed convex Euclidean domain `Ω` with nonempty
interior has a unique (up to a.e. equality on `Icc a b`) square-integrable weak gradient on each
positive-time interval `[a, b]` (`0 < a ≤ b`), given an `AEStronglyMeasurable` `L²(ref)` pressure
representative on `Icc a b`. The constructed weak gradient `G` satisfies the pointwise speed bound
and the distributional test identity at **every** `t ∈ Icc a b`. -/
theorem powerEuclidean_weakGradient_bochner_of_pressure_L2 {ι : Type*} [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∀ {P_L2 : ℝ → Lp ℝ 2 ref},
      AEStronglyMeasurable P_L2 (volume.restrict (Icc a b)) →
      (∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : Ω → ℝ) =ᵐ[ref] w t) →
      (∃ G : ℝ → Lp V 2 ref,
        AEStronglyMeasurable G (volume.restrict (Icc a b)) ∧
        AEStronglyMeasurable G (volume.restrict (Ioc a b)) ∧
        MemLp G 2 (volume.restrict (Icc a b)) ∧
        MemLp G 2 (volume.restrict (Ioc a b)) ∧
        IntegrableOn G (Icc a b) volume ∧
        IntegrableOn G (Ioc a b) volume ∧
        (∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal)) ∧
      (∀ G₁ G₂ : ℝ → Lp V 2 ref,
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G₁ t : Ω → V) x, ξ x⟫ ∂ref) →
        (∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
          -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G₂ t : Ω → V) x, ξ x⟫ ∂ref) →
        G₁ =ᵐ[volume.restrict (Icc a b)] G₂) := by
  intro ref hsf φ u hu a b ha hab M w P_L2 hP_asm hP_ae
  obtain ⟨hpt, hB_int, hB_drop⟩ :=
    powerEuclidean_pressure_H1_after_positive_time_topCoefficient m hc hi hα hp hmax hatt hu ha hab
  exact unboundedWeakGradient_bochner_of_pressure_L2 m hc hab hP_asm hP_ae
    (fun t ht ↦ (hpt t ht).2.2.2.2) hB_int hB_drop

/-- **Unbounded SHK power flow Bochner `(P_L2, G)` regularity (unconditional against 4ef).**
For a finite-energy SHK power sublevel solution `u` on an arbitrary closed convex Euclidean domain
`Ω` with nonempty interior and `0 < a ≤ b`, with density cap `M` from time `a`:
- `P_L2 : ℝ → Lp ℝ 2 ref` is globally `StronglyMeasurable`, lies in `MemLp ... 2` and
  `IntegrableOn` on `Icc a b`, and agrees with the physical pressure `w t` `ref`-a.e. at **every**
  `t ∈ Icc a b`.
- `G : ℝ → Lp V 2 ref` is `AEStronglyMeasurable`, `MemLp ... 2`, and `IntegrableOn` on both
  `Icc a b` and `Ioc a b`, satisfies `‖G t‖² ≤ M * metricSpeed u t ^ 2` and the distributional
  weak-gradient identity against `IsCompactInteriorPressureTest Ω` at **every** `t ∈ Icc a b`,
  and satisfies `∫ t in a..b, ‖G t‖² ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal)`.
The companion theorem `powerEuclidean_weakGradient_bochner_of_pressure_L2` gives a.e. uniqueness
of `G` on `Icc a b`, and `powerEuclidean_exists_jointDensity_and_pressure_L2` supplies the jointly
measurable density `ρ`. -/
theorem powerEuclidean_pressure_bochner_H1 {ι : Type*} [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∃ (P_L2 : ℝ → Lp ℝ 2 ref) (G : ℝ → Lp V 2 ref),
        StronglyMeasurable P_L2 ∧
        MemLp P_L2 2 (volume.restrict (Icc a b)) ∧
        IntegrableOn P_L2 (Icc a b) volume ∧
        (∀ t ∈ Icc a b, (P_L2 t : Ω → ℝ) =ᵐ[ref] w t) ∧
        AEStronglyMeasurable G (volume.restrict (Icc a b)) ∧
        AEStronglyMeasurable G (volume.restrict (Ioc a b)) ∧
        MemLp G 2 (volume.restrict (Icc a b)) ∧
        MemLp G 2 (volume.restrict (Ioc a b)) ∧
        IntegrableOn G (Icc a b) volume ∧
        IntegrableOn G (Ioc a b) volume ∧
        (∀ t ∈ Icc a b, ‖G t‖ ^ 2 ≤ M * metricSpeed u t ^ 2 ∧
          ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
            -pressurePairing ref (w t) ξ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref) ∧
        IntegrableOn (fun t ↦ ‖G t‖ ^ 2) (Ioc a b) volume ∧
        (∫ t in a..b, ‖G t‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro ref hsf φ u hu a b ha hab M w
  obtain ⟨_, ⟨P_L2, hP_sm, hP_ae_all, _, hP_memLp, hP_int⟩, _⟩ :=
    powerEuclidean_exists_jointDensity_and_pressure_L2 m hc hi hα hp hmax hatt hu ha hab
  have hP_ae : ∀ᵐ t ∂(volume.restrict (Icc a b)), (P_L2 t : Ω → ℝ) =ᵐ[ref] w t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hP_ae_all t ht
  obtain ⟨⟨G, hG_asm_Icc, hG_asm_Ioc, hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc,
      hG_prop, hG_sq_int, hG_drop⟩, _⟩ :=
    powerEuclidean_weakGradient_bochner_of_pressure_L2 m hc hi hα hp hmax hatt hu ha hab
      hP_sm.aestronglyMeasurable hP_ae
  exact ⟨P_L2, G, hP_sm, hP_memLp, hP_int, hP_ae_all, hG_asm_Icc, hG_asm_Ioc,
    hG_memLp_Icc, hG_memLp_Ioc, hG_int_Icc, hG_int_Ioc, hG_prop, hG_sq_int, hG_drop⟩

/-- **Unbounded SHK power flow Bochner `L²([a, b]; H¹(int Ω))` curve in the closed Sobolev graph
(unconditional against 4ef).**
For every finite-energy SHK power sublevel solution `u` on an arbitrary closed convex Euclidean
domain `Ω` with nonempty interior and `0 < a ≤ b`, there exists `U : ℝ → unboundedInteriorPressureH1 m`
in `MemLp ... 2 (volume.restrict (Icc a b))` such that at **every** `t ∈ Icc a b` (including endpoints):
- `((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t`,
- `‖(U t).val.2‖² ≤ M * metricSpeed u t ^ 2`,
and `(∫ t in a..b, ‖(U t).val.2‖²) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal)`. -/
theorem powerEuclidean_pressure_memLp_H1 {ι : Type*} [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    ∀ {u : ℝ → SHKMeasure Ω}, IsSublevelSolution φ (powerLam P) u →
      ∀ {a b : ℝ}, 0 < a → a ≤ b →
      let M := shkPowerInstantBound (powerTopCoefficient α p P) P (φ (u 0)).toReal a
      let w := fun t x ↦ powerPressure α p (measureDensity (u t).toHKMeasure ref x)
      ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
        MemLp U 2 (volume.restrict (Icc a b)) ∧
        (∀ t ∈ Icc a b, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
          ‖(U t).val.2‖ ^ 2 ≤ M * metricSpeed u t ^ 2) ∧
        (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M * ((φ (u a)).toReal - (φ (u b)).toReal) := by
  intro ref hsf φ u hu a b ha hab M w
  obtain ⟨P₂, G, _, hP, _, hPw, _, _, hG, _, _, _, htest, _, hdrop⟩ :=
    powerEuclidean_pressure_bochner_H1 m hc hi hα hp hmax hatt hu ha hab
  have hweak : ∀ t ∈ Icc a b, ∀ ξ : V → V, IsCompactInteriorPressureTest Ω ξ →
      -pressurePairing ref (P₂ t : Ω → ℝ) ξ = ∫ x : Ω, ⟪(G t : Ω → V) x, ξ x⟫ ∂ref := by
    intro t ht ξ hξ
    have hpair : pressurePairing ref (P₂ t : Ω → ℝ) ξ = pressurePairing ref (w t) ξ := by
      unfold pressurePairing
      apply integral_congr_ae
      filter_upwards [hPw t ht] with x hx
      rw [hx]
    rw [hpair]
    exact (htest t ht).2 ξ hξ
  obtain ⟨U, hU, hcoord⟩ := exists_memLp_unboundedInteriorPressureH1 m hP hG hweak
  refine ⟨U, hU, fun t ht ↦ ?_, ?_⟩
  · rw [hcoord t ht]
    exact ⟨hPw t ht, (htest t ht).1⟩
  · rw [intervalIntegral.integral_of_le hab] at hdrop ⊢
    calc (∫ t in Ioc a b, ‖(U t).val.2‖ ^ 2)
        = ∫ t in Ioc a b, ‖G t‖ ^ 2 := setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
            rw [hcoord t (Ioc_subset_Icc_self ht)]
      _ ≤ _ := hdrop

end UnboundedPowerBochner

/-! Domain Sobolev dissipation and smoothing for arbitrary initial probabilities.
Proofs by antigravity. Canonical integration by codex. -/

section DomainSobolevApplications

open MeasureTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

/-- **Closed-domain Lemma 4.2(1) with summed top coefficient and `A_low` threshold:**
on any closed convex Euclidean domain `Ω` (bounded or unbounded) satisfying
`HasClosedDomainSobolev ref d CS κ`, the spherical power energy satisfies `HasPowerDissipation`
with explicit threshold `E_thr` (which equals `0` whenever `powerLowCoefficient α p P = 0` and
`κ = 0`) and explicit `C > 0`. -/
theorem powerEuclidean_dissipation_of_sobolev {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    {CS κ : ℝ} (hCS : 0 < CS) (hκ : 0 ≤ κ) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let A_low := powerLowCoefficient α p P
    let M := ∑ i, α i
    let η := (2 * M)⁻¹
    let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * κ / (A_top * η)) ^ ((d : ℝ) * (P - 1)))
    let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
    HasClosedDomainSobolev ref d CS κ →
    0 ≤ E_thr ∧ 0 < C ∧ HasPowerDissipation φ E_thr C (1 + 2 / ((d : ℝ) * (P - 1))) := by
  classical
  intro ref hsf φ d A_top A_low M η E_thr C hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hM : 0 < M := hj.trans_le (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j))
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let b : ℝ := 1 + 1 / ((d : ℝ) * (P - 1))
  have hc_pos : 0 < A_top * (P - 1) * η ^ b / (2 * CS) := by
    have : 0 < P - 1 := sub_pos.mpr hP; positivity
  have hEthr_nn : 0 ≤ E_thr := (mul_nonneg zero_le_two (powerLowCoefficient_nonneg hα P)).trans (le_max_left _ _)
  refine ⟨hEthr_nn, sq_pos_of_pos hc_pos, ?_⟩
  intro μ hμ hhigh s hs
  have hfin := hs.trans_lt (EReal.coe_lt_top s)
  let E := (φ μ).toReal
  have hE : 0 < E := powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ μ hμ
  let r := measureDensity μ.toHKMeasure ref
  let w := fun x ↦ powerPressure α p (r x)
  obtain ⟨_, hρ_eq, hm, hr, hi, hmass, hpow, he⟩ :=
    powerEuclidean_finite_density_data m hα hp hmax ⟨j, hj, hjP⟩ μ hμ
  have hw0 (x : Ω) : 0 ≤ w x := powerPressure_nonneg hα hp (hr x)
  have hwi : Integrable w ref := integrable_finsetSum _ fun i _ ↦ (hpow i).const_mul (α i * (p i - 1))
  have hei : Integrable (fun x ↦ powerE α p (r x)) ref :=
    integrable_finsetSum _ fun i _ ↦ (hpow i).const_mul (α i)
  have htop : Integrable (fun x ↦ r x ^ P) ref := hjP ▸ hpow j
  let J := ∫ x, r x ^ P ∂ref
  have hAtop_eq : A_top = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i := by
    dsimp [A_top, powerTopCoefficient]
    exact (Finset.sum_filter (fun i ↦ p i = P) α).symm
  have hsum (x : Ω) : powerE α p (r x) ≤ A_low * r x + M * r x ^ P := by
    have hsplit : ∑ i : ι, α i * r x ^ p i =
        (∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * r x ^ p i) +
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ p i = P), α i * r x ^ p i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = P) _).symm
    have hfilt_eq : Finset.univ.filter (fun i ↦ ¬ p i = P) = Finset.univ.filter (fun i ↦ p i < P) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hmax i) hne, fun hlt ↦ ne_of_lt hlt⟩
    change (∑ i : ι, α i * r x ^ p i) ≤ _
    rw [hsplit, hfilt_eq]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * r x ^ p i = A_top * r x ^ P := by
      rw [hAtop_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i < P), α i * r x ^ p i ≤
        A_low * r x + A_low * r x ^ P := by
      dsimp [A_low, powerLowCoefficient]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (rpow_le_add (hr x) (hp i).le (hmax i)) (hα i)
      linarith
    have hM_eq : A_top + A_low = M := by
      rw [hAtop_eq]
      dsimp [A_low, powerLowCoefficient, M]
      rw [← hfilt_eq]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = P) α
    linarith [h1, h2, show (A_top + A_low) * r x ^ P = M * r x ^ P by rw [hM_eq]]
  have hEJ : E ≤ A_low + M * J := by
    have h := integral_mono hei ((hi.const_mul A_low).add (htop.const_mul M)) hsum
    change (∫ x, powerE α p (r x) ∂ref) ≤ (∫ x, (A_low * r x + M * r x ^ P) ∂ref) at h
    rw [integral_add (hi.const_mul A_low) (htop.const_mul M), integral_const_mul, integral_const_mul,
      hmass, mul_one] at h
    exact he.le.trans h
  have hJ : η * E ≤ J := by
    have htwo : 2 * A_low ≤ E := (le_max_left _ _).trans hhigh
    dsimp [η]
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith only [hEJ, htwo]
  have hJpos : 0 < J := (mul_pos hη hE).trans_le hJ
  have hwlow (x : Ω) : A_top * (P - 1) * r x ^ P ≤ w x := by
    rw [hAtop_eq]
    dsimp [w, powerPressure, powerE]
    rw [Finset.sum_mul, Finset.sum_mul]
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * (P - 1) * r x ^ P
        = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * (p i - 1) * r x ^ p i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ ≤ ∑ i : ι, α i * (p i - 1) * r x ^ p i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦
            mul_nonneg (mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) (Real.rpow_nonneg (hr x) _)
  have hw1 : (∫ x, w x ∂ref) ≤ (P - 1) * E := by
    rw [show E = ∫ x, powerE α p (r x) ∂ref from he, ← integral_const_mul]
    apply integral_mono hwi (hei.const_mul (P - 1))
    intro x
    change (∑ i, α i * (p i - 1) * r x ^ p i) ≤ (P - 1) * ∑ i, α i * r x ^ p i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right (hmax i) 1)
        (mul_nonneg (hα i) (Real.rpow_nonneg (hr x) (p i)))
      linarith only [h]
  let R := (metricSlope φ μ).toReal
  have hR0 : 0 ≤ R := EReal.toReal_nonneg (metricSlope_nonneg φ μ)
  have hR : R ≤ s := EReal.coe_le_coe_iff.mp (by
    rwa [EReal.coe_toReal hfin.ne (EReal.bot_lt_zero.trans_le (metricSlope_nonneg φ μ)).ne'])
  have hbot : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  obtain ⟨v, _, hg, hgn, hweak⟩ := compactPressure_weak_gradient_le_shk_slope
    (powerEuclidean_pressure_first_variation m hc hα hp hmax ⟨j, hj, hjP⟩) hbot hμ hfin hwi hm hr hρ_eq
  have hSob := hsob w hwi hw0 _ hg hweak
  have hb0 : 0 ≤ CS * (R + κ * ∫ x, w x ∂ref) :=
    mul_nonneg hCS.le (add_nonneg hR0 (mul_nonneg hκ (integral_nonneg hw0)))
  obtain ⟨hint, htest⟩ := sobolev_density_test hd hr hi hmass hw0 hb0
    (hSob.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_left hgn _) hCS.le)))
  have hw_mom := moment_le_dual_pressure (mul_pos hAtop (sub_pos.mpr hP)) hP hd' hr hi hmass
    htop hJpos hwlow hint
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hJb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hη hE).le hJ hb)
    (mul_pos hAtop (sub_pos.mpr hP)).le
  have hbase : A_top * (P - 1) * (η * E) ^ b ≤ CS * (R + κ * ((P - 1) * E)) :=
    hJb.trans (hw_mom.trans (htest.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hw1 hκ) R) hCS.le)))
  have habsorb := (PowerExtension.dissipation_threshold_algebra hd hP hAtop hη hCS hκ hhigh hE).2.2.2.2.1
  change CS * κ * (P - 1) * E ≤ 1 / 2 * (A_top * (P - 1) * (η * E) ^ b) at habsorb
  have hlinear : (A_top * (P - 1) * η ^ b / (2 * CS)) * E ^ b ≤ s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [Real.mul_rpow hη.le hE.le] at habsorb hbase
    linarith only [habsorb, hbase, mul_le_mul_of_nonneg_left hR hCS.le]
  have hpowers : E ^ (1 + 2 / ((d : ℝ) * (P - 1)) + 1) = (E ^ b) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hE.le]
    congr 1; dsimp [b]; ring
  change (A_top * (P - 1) * η ^ b / (2 * CS)) ^ 2 * E ^ _ ≤ s ^ 2
  rw [hpowers, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (Real.rpow_nonneg hE.le b)) hlinear 2

/-! ## Universal energy smoothing (4.9), global Lipschitz stability (4.9),
two-regime `L^∞` bound (4.10), Barenblatt large-time decay, and universal Bochner `H¹` -/

section UniversalBounds

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]

/-- Half-time restart turns a positive energy envelope into density and pressure bounds
for arbitrary initial probabilities. Both versions of (4.10) use this argument.
Proof by antigravity, factored by codex. -/
private theorem powerEuclidean_bounds_of_extension
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    {S F : ℝ → SHKMeasure Ω → SHKMeasure Ω} {E_star factor : ℝ → ℝ}
    (hEstar_pos : ∀ {s : ℝ}, 0 < s → 0 < E_star s) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let A_top := powerTopCoefficient α p P
    (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) →
    IsRegularizingExtension φ S F E_star factor →
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P (E_star (t / 2)) (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_star (t / 2) / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure Ω) {a b : ℝ}, 0 < a → a ≤ b →
        let M_a := shkPowerInstantBound A_top P (E_star (a / 2)) (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_star a) := by
  classical
  intro ref hsf φ A_top hS hF
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hn (ν : SHKMeasure Ω) : 0 ≤ φ ν :=
    powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hbot : NeverBot φ := fun ν ↦ (EReal.bot_lt_zero.trans_le (hn ν)).ne'
  have hφ_le_Estar : ∀ (z : SHKMeasure Ω) {s : ℝ}, 0 < s →
      F s z ∈ dom φ ∧ 0 < (φ (F s z)).toReal ∧ (φ (F s z)).toReal ≤ E_star s := by
    intro z s hs
    have hsub : F s z ∈ sublevel φ (E_star s) := hF.energy z s hs
    have hdom : F s z ∈ dom φ := lt_of_le_of_lt hsub (EReal.coe_lt_top _)
    have hpos : 0 < (φ (F s z)).toReal :=
      powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ (F s z) hdom
    have hle : (φ (F s z)).toReal ≤ E_star s := by
      have hcoe : ((φ (F s z)).toReal : EReal) = φ (F s z) := coe_toReal_of_mem_dom hbot hdom
      exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hsub)
    exact ⟨hdom, hpos, hle⟩
  constructor
  · intro z t ht
    have hh : 0 < t / 2 := half_pos ht
    obtain ⟨hdom_h, hpos_h, hle_h⟩ := hφ_le_Estar z hh
    obtain ⟨hz0, hsol⟩ := hS (F (t / 2) z) hdom_h
    have hr : F t z = S (t / 2) (F (t / 2) z) := by
      simpa only [add_halves] using hF.restart z (t / 2) hh (t / 2) hh.le
    obtain ⟨hac, hcap⟩ := powerEuclidean_instant_density_bound_topCoefficient m hc hi hα hp hmax
      ⟨j, hj, hjP⟩ hsol hh
    rw [← hr] at hac hcap
    rw [hz0] at hcap
    have hmono := shkPowerInstantBound_mono_energy hAtop hP hpos_h hle_h hh
    have htwo := shkPowerInstantBound_half_le_twoRegime hAtop hP (hEstar_pos hh) ht
    exact ⟨hac, hcap.mono fun _ hx ↦ hx.trans hmono, hcap.mono fun _ hx ↦ (hx.trans hmono).trans htwo⟩
  · intro z a b ha hab M_a w
    have ha2 : 0 < a / 2 := half_pos ha
    obtain ⟨hdom_h, hpos_h, hle_h⟩ := hφ_le_Estar z ha2
    obtain ⟨hz0, hsol⟩ := hS (F (a / 2) z) hdom_h
    let u : ℝ → SHKMeasure Ω := fun s ↦ S s (F (a / 2) z)
    have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = F (a / 2 + s) z := fun s hs ↦
      (hF.restart z (a / 2) ha2 s hs).symm
    have hba2 : a / 2 ≤ b - a / 2 := by linarith
    obtain ⟨U₀, hU₀_mem, hU₀_pt, hU₀_drop⟩ :=
      powerEuclidean_pressure_memLp_H1 m hc hi hα hp hmax ⟨j, hj, hjP⟩ hsol ha2 hba2
    let U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω) := fun t ↦ U₀ (t - a / 2)
    have hmp_sub : MeasurePreserving (fun t : ℝ ↦ t - a / 2)
        (volume.restrict (Icc a b)) (volume.restrict (Icc (a / 2) (b - a / 2))) := by
      have h1 := measurePreserving_sub_right (volume : Measure ℝ) (a / 2)
      have hpre : (fun t : ℝ ↦ t - a / 2) ⁻¹' Icc (a / 2) (b - a / 2) = Icc a b := by
        ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [← hpre]
      exact h1.restrict_preimage measurableSet_Icc
    have hU_mem : MemLp U 2 (volume.restrict (Icc a b)) :=
      hU₀_mem.comp_measurePreserving hmp_sub
    have hM_le : shkPowerInstantBound A_top P (φ (u 0)).toReal (a / 2) ≤ M_a := by
      rw [show u 0 = F (a / 2) z from hz0]
      exact shkPowerInstantBound_mono_energy hAtop hP hpos_h hle_h ha2
    have hspeed_eq : ∀ t ∈ Icc a b, metricSpeed u (t - a / 2) = metricSpeed (fun s ↦ F s z) t := by
      intro t ht
      have ht_pos : 0 < t - a / 2 := by linarith [ht.1, ha]
      have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
      unfold metricSpeed
      simp only [ht_pos, ht0, ↓reduceIte]
      congr 1
      funext n
      have hn_nn : (0 : ℝ) ≤ t - a / 2 + 1 / (n : ℝ) := by positivity
      rw [hu_eq _ hn_nn, hu_eq _ ht_pos.le,
        show a / 2 + (t - a / 2 + 1 / (n : ℝ)) = t + 1 / (n : ℝ) by ring,
        show a / 2 + (t - a / 2) = t by ring]
    refine ⟨U, hU_mem, ?_, ?_⟩
    · intro t ht
      have ht' : t - a / 2 ∈ Icc (a / 2) (b - a / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨h1, h2⟩ := hU₀_pt (t - a / 2) ht'
      have hu_t : S (t - a / 2) (F (a / 2) z) = F t z := by
        change u (t - a / 2) = F t z
        rw [hu_eq (t - a / 2) (by linarith [ht.1, ha])]; congr 1; ring
      dsimp only at h1
      rw [hu_t] at h1
      refine ⟨h1, ?_⟩
      change ‖(U₀ (t - a / 2)).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2
      rw [← hspeed_eq t ht]
      exact h2.trans (mul_le_mul_of_nonneg_right hM_le (sq_nonneg _))
    · have hint_shift : ∫ t in a..b, ‖(U t).val.2‖ ^ 2 =
          ∫ s in (a / 2)..(b - a / 2), ‖(U₀ s).val.2‖ ^ 2 := by
        simpa [U, show a - a / 2 = a / 2 by ring] using
          intervalIntegral.integral_comp_sub_right (fun s ↦ ‖(U₀ s).val.2‖ ^ 2) (a / 2) (a := a) (b := b)
      rw [hint_shift]
      have hdrop_le : (φ (u (a / 2))).toReal - (φ (u (b - a / 2))).toReal ≤ E_star a := by
        have hua : u (a / 2) = F a z := by rw [hu_eq (a / 2) ha2.le, add_halves]
        have hle_a := (hφ_le_Estar z ha).2.2
        have hnn_b : 0 ≤ (φ (u (b - a / 2))).toReal := EReal.toReal_nonneg (hn _)
        rw [hua]; linarith
      have hpos_u0 : 0 < (φ (u 0)).toReal := by dsimp [u]; rw [hz0]; exact hpos_h
      have hM_a_nn : 0 ≤ M_a := (shkPowerInstantBound_pos hAtop hP (hEstar_pos ha2) ha2).le
      have hdiff_nn : 0 ≤ (φ (u (a / 2))).toReal - (φ (u (b - a / 2))).toReal := by
        have h1 : (0 : ℝ) ≤ ∫ s in (a / 2)..(b - a / 2), ‖(U₀ s).val.2‖ ^ 2 :=
          intervalIntegral.integral_nonneg hba2 fun _ _ ↦ sq_nonneg _
        have h2 := h1.trans hU₀_drop
        exact nonneg_of_mul_nonneg_right h2 (shkPowerInstantBound_pos hAtop hP hpos_u0 ha2)
      calc (∫ s in (a / 2)..(b - a / 2), ‖(U₀ s).val.2‖ ^ 2)
          ≤ shkPowerInstantBound A_top P (φ (u 0)).toReal (a / 2) *
              ((φ (u (a / 2))).toReal - (φ (u (b - a / 2))).toReal) := hU₀_drop
        _ ≤ M_a * E_star a := mul_le_mul hM_le hdrop_le hdiff_nn hM_a_nn

/-- **D2–D3 Theorem 4.1(2)–(3), equations (4.9)–(4.10), on an arbitrary closed convex Euclidean
domain `Ω` (bounded or unbounded) assuming `HasClosedDomainSobolev ref d CS κ`:**
1. Unique regularizing semigroup `F` extending the finite-energy sublevel flow `S` to all
   probabilities `SHKMeasure Ω`, with **global Lipschitz stability (4.9)** and **universal energy
   smoothing (4.9)**: `F t z ∈ sublevel φ (E* t)` where
   `E* t = max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k)))`, `1 / k = d(P - 1) / (d(P - 1) + 2)`.
2. **Universal two-regime `L^∞` density bound (4.10)** for EVERY `z : SHKMeasure Ω` and `t > 0`,
   via the half-time restart `F t z = S (t / 2) (F (t / 2) z)`:
   `measureDensity (F t z) ref x ≤ shkPowerInstantBound A_top P (E* (t / 2)) (t / 2)`
   `≤ (1 / (2 * A_top * P * (P - 1) * t) + E* (t / 2) / A_top) ^ (1 / (P - 1))` `ref`-a.e.
3. **Universal positive-time Bochner `L²([a, b]; H¹(int Ω))` pressure regularity** for EVERY
   initial probability `z : SHKMeasure Ω` and `0 < a ≤ b`, with universal density cap
   `M_a := shkPowerInstantBound A_top P (E* (a / 2)) (a / 2)` and universal energy drop `E* a`. -/
theorem sub_powers_unbdd_universal_bounds_of_sobolev
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    {CS κ : ℝ} (hCS : 0 < CS) (hκ : 0 ≤ κ) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let A_low := powerLowCoefficient α p P
    let M := ∑ i, α i
    let η := (2 * M)⁻¹
    let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * κ / (A_top * η)) ^ ((d : ℝ) * (P - 1)))
    let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
    let k := 1 + 2 / ((d : ℝ) * (P - 1))
    let E_star : ℝ → ℝ := fun t ↦ max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k)))
    HasClosedDomainSobolev ref d CS κ →
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F E_star
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr ((4 / C) ^ (1 / k)) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P (E_star (t / 2)) (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_star (t / 2) / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure Ω) {a b : ℝ}, 0 < a → a ≤ b →
        let M_a := shkPowerInstantBound A_top P (E_star (a / 2)) (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_star a) := by
  classical
  intro ref hsf φ d A_top A_low M η E_thr C k E_star hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hactive : ∃ i, 0 < α i := ⟨j, hj⟩
  let _ : Nonempty Ω := (hi.mono interior_subset).to_subtype
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  let _ : GeodesicSpace (SHKMeasure Ω) := shk_geodesicSpace_closed_convex hΩ hc
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hn (ν : SHKMeasure Ω) : 0 ≤ φ ν :=
    powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hbot : NeverBot φ := fun ν ↦ (EReal.bot_lt_zero.trans_le (hn ν)).ne'
  have hSL := sub_powerSL_subdomain m hΩ hα hp hactive hmax
  obtain ⟨_, _, _, hcore, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hdense : Dense (dom φ) := by
    intro ν
    obtain ⟨u, hu, hlim, _⟩ := sub_powers_core_recovery m hc hi hα hp hactive hmax ν
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦
      (powerEuclideanExhaustion m hc hi hα hp hactive hmax).core_dom (hcore ▸ (hu n).1))
  obtain ⟨hEthr_nn, hC_pos, hpow⟩ :=
    powerEuclidean_dissipation_of_sobolev m hc hd hα hp hmax ⟨j, hj, hjP⟩ hCS hκ hsob
  obtain ⟨S, hS, hcon, hsemi, _, _, _, hscheme, _, _⟩ :=
    sub_powers_unbdd_euclidean m hc hi hα hp hactive hmax
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hL : 0 ≤ P * 2 ^ (P + 1) := by positivity
  have hex : ∀ ν ∈ dom φ, ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ δ →
      ∃ U, U 0 = ν ∧ IsMMScheme φ τ U := by
    intro ν hν
    let c₀ := (φ ν).toReal
    have hc₀ : 0 ≤ c₀ := EReal.toReal_nonneg (hn ν)
    have hlam_nn : 0 ≤ -powerLam P c₀ := by
      rw [powerLam_of_nonneg P hc₀, neg_neg]; positivity
    let δ : ℝ := min 1 (min (1 / (12 * (-powerLam P c₀) + 1)) (1 / (2 ^ (P + 6) * c₀ + 1)))
    have hδ : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, fun τ hτ hτδ ↦ ?_⟩
    have hτ1 : τ ≤ 1 := hτδ.trans (min_le_left _ _)
    have hτ2 : 12 * (-powerLam P c₀) * τ ≤ 1 := by
      have h1 : τ ≤ 1 / (12 * (-powerLam P c₀) + 1) :=
        hτδ.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * (-powerLam P c₀) + 1)).mp h1
      linarith only [h2, hτ]
    have hτ3 : 2 ^ (P + 6) * τ * c₀ ≤ 1 := by
      have h1 : τ ≤ 1 / (2 ^ (P + 6) * c₀ + 1) :=
        hτδ.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (P + 6) * c₀ + 1)).mp h1
      linarith only [h2, hτ]
    exact (hscheme ν hν τ hτ hτ1 hτ2 hτ3).1
  obtain ⟨F, hF⟩ := sublevel_extension_of_power_dissipation hlsc hSL hn hdense hEthr_nn hC_pos hk hL
    hpow hS hsemi hex
    (fun c hc' x hx y hy t ht ↦ by
      simpa only [powerLam_of_nonneg P hc', neg_neg] using hcon c x hx y hy t ht)
  have hEstar_pos : ∀ {s : ℝ}, 0 < s → 0 < E_star s := fun hs ↦
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (div_pos (by norm_num) hC_pos) _)
      (Real.rpow_pos_of_pos hs _)) (le_max_right _ _)
  exact ⟨S, F, hS, hF, fun _ ht _ hG hagree ↦ hF.unique_map hdense ht hG hagree,
    powerEuclidean_bounds_of_extension m hc hi hα hp hmax ⟨j, hj, hjP⟩ hEstar_pos hS hF⟩

/-- **Large-time Barenblatt exponent corollary (`D2-D3.md` Theorem 4.1(3)):**
for a single-exponent power (`∀ i, p i = P`) on a domain satisfying the homogeneous Sobolev
inequality (`κ = 0`, such as `univ`, any closed half-space, or any unbounded closed convex domain
in `d = 1`), the threshold `E_thr = 0` vanishes, and for every initial probability `z` and all
`t ≥ 1`, the density obeys the porous-medium Barenblatt upper bound
`‖ρ(t)‖_∞ ≤ C_Bar * t ^ (-d / (d(P - 1) + 2))`. -/
theorem sub_powers_unbdd_barenblatt_of_sobolev_zero
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (heq : ∀ i, p i = P) (hatt : ∃ j, 0 < α j)
    {CS : ℝ} (hCS : 0 < CS) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    HasClosedDomainSobolev ref d CS 0 →
    ∃ (S F : ℝ → SHKMeasure Ω → SHKMeasure Ω) (C_Bar : ℝ),
      0 < C_Bar ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      ∀ (z : SHKMeasure Ω) {t : ℝ}, 1 ≤ t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        ∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          C_Bar * t ^ (-((d : ℝ) / ((d : ℝ) * (P - 1) + 2))) := by
  intro ref hsf φ d hsob
  obtain ⟨j, hj⟩ := hatt
  have hmax : ∀ i, p i ≤ P := fun i ↦ (heq i).le
  have hP : 1 < P := heq j ▸ hp j
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let A_top := powerTopCoefficient α p P
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j (heq j))
  obtain ⟨S, F, hS, hF, huniq, hdens, _⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev m hc hi hd hα hp hmax ⟨j, hj, heq j⟩ hCS le_rfl hsob
  let M := ∑ i, α i
  let η := (2 * M)⁻¹
  let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
  have hM : 0 < M := hj.trans_le (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j))
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hC : 0 < C := sq_pos_of_pos (by positivity)
  let k : ℝ := 1 + 2 / ((d : ℝ) * (P - 1))
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hk0 : 0 < k := zero_lt_one.trans hk
  let αexp : ℝ := 1 / k
  have hαexp0 : 0 < αexp := one_div_pos.mpr hk0
  have hαexp1 : αexp < 1 := (div_lt_one hk0).mpr hk
  have hEthr_zero : max (2 * powerLowCoefficient α p P)
      (η⁻¹ * (2 * CS * 0 / (A_top * η)) ^ ((d : ℝ) * (P - 1))) = 0 := by
    rw [powerLowCoefficient_eq_zero_of_eq heq, mul_zero, mul_zero, zero_div,
      Real.zero_rpow (mul_pos hd0 hP1).ne', mul_zero, max_self]
  let C₁ : ℝ := 1 / (2 * A_top * P * (P - 1)) + (4 / C) ^ αexp * (2 : ℝ) ^ αexp / A_top
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨S, F, C₁ ^ (1 / (P - 1)), Real.rpow_pos_of_pos hC₁ _, hS, huniq, ?_⟩
  intro z t ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  obtain ⟨hac, _, htwo⟩ := hdens z ht0
  refine ⟨hac, htwo.mono fun x hx ↦ hx.trans ?_⟩
  have hEstar_half :
      max (max (2 * powerLowCoefficient α p P)
        (η⁻¹ * (2 * CS * 0 / (A_top * η)) ^ ((d : ℝ) * (P - 1))))
        ((4 / C) ^ (1 / k) * (t / 2) ^ (-(1 / k))) =
      (4 / C) ^ αexp * (2 : ℝ) ^ αexp * t ^ (-αexp) := by
    rw [hEthr_zero, max_eq_right (by positivity)]
    have hdiv : (t / 2) ^ (-αexp) = (2 : ℝ) ^ αexp * t ^ (-αexp) := by
      rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    change (4 / C) ^ αexp * (t / 2) ^ (-αexp) = _
    rw [hdiv]; ring
  dsimp only [A_top, M, η, C, k, d] at hEstar_half
  dsimp only
  rw [hEstar_half]
  have ht_pow_le : t⁻¹ ≤ t ^ (-αexp) := by
    rw [← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hinner : 1 / (2 * A_top * P * (P - 1) * t) +
      (4 / C) ^ αexp * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top ≤ C₁ * t ^ (-αexp) := by
    have h1 : 1 / (2 * A_top * P * (P - 1) * t) ≤ 1 / (2 * A_top * P * (P - 1)) * t ^ (-αexp) := by
      have hrew : 1 / (2 * A_top * P * (P - 1) * t) = 1 / (2 * A_top * P * (P - 1)) * t⁻¹ := by
        field_simp [hAtop.ne', hP0.ne', hP1.ne', ht0.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
    dsimp [C₁]
    have h2 : (4 / C) ^ αexp * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top =
        (4 / C) ^ αexp * (2 : ℝ) ^ αexp / A_top * t ^ (-αexp) := by ring
    linarith
  have hexp_bar : (-αexp) * (1 / (P - 1)) = -((d : ℝ) / ((d : ℝ) * (P - 1) + 2)) := by
    dsimp [αexp, k]
    have hden : (d : ℝ) * (P - 1) + 2 ≠ 0 := by positivity
    field_simp [hd0.ne', hP1.ne', hden]
  calc (1 / (2 * A_top * P * (P - 1) * t) +
          (4 / C) ^ αexp * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top) ^ (1 / (P - 1))
      ≤ (C₁ * t ^ (-αexp)) ^ (1 / (P - 1)) :=
        Real.rpow_le_rpow (by positivity) hinner (one_div_pos.mpr hP1).le
    _ = C₁ ^ (1 / (P - 1)) * (t ^ (-αexp)) ^ (1 / (P - 1)) :=
        Real.mul_rpow hC₁.le (Real.rpow_nonneg ht0.le _)
    _ = C₁ ^ (1 / (P - 1)) * t ^ (-((d : ℝ) / ((d : ℝ) * (P - 1) + 2))) := by
        rw [← Real.rpow_mul ht0.le, hexp_bar]

/-- **UNCONDITIONAL compact convex body universal bounds (4.9)–(4.10) and Bochner `H¹` (zero
Sobolev hypothesis):** for EVERY compact convex body `K ⊆ V` with nonempty interior in ANY
dimension `d ≥ 1` (including `d = 1`), discharges `HasDomainSobolev` unconditionally and proves
global Lipschitz stability (4.9), universal energy smoothing (4.9), the universal two-regime
`L^∞` density bound (4.10), and universal positive-time Bochner `H¹` pressure regularity for
arbitrary initial probability measures. -/
theorem sub_powers_compact_universal_bounds
    (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : IsClosed K := hK.isClosed
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := 1 + 2 / ((d : ℝ) * (P - 1))
    ∃ (E_thr C : ℝ) (S F : ℝ → SHKMeasure K → SHKMeasure K),
      0 ≤ E_thr ∧ 0 < C ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (fun t ↦ max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr ((4 / C) ^ (1 / k)) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure K) {t : ℝ}, 0 < t →
        let E_half := max E_thr ((4 / C) ^ (1 / k) * (t / 2) ^ (-(1 / k)))
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure K) {a b : ℝ}, 0 < a → a ≤ b →
        let E_a := max E_thr ((4 / C) ^ (1 / k) * a ^ (-(1 / k)))
        let E_a2 := max E_thr ((4 / C) ^ (1 / k) * (a / 2) ^ (-(1 / k)))
        let M_a := shkPowerInstantBound A_top P E_a2 (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := K),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : K → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_a) := by
  intro _ _ ref _ φ d A_top k
  let _ : IsClosed K := hK.isClosed
  obtain ⟨CS, κ, hCS, hκ, hsob_comp⟩ := exists_hasDomainSobolev_compact_convex m hK hc hi hd
  have hsob : HasClosedDomainSobolev ref d CS κ :=
    (hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact hK ref d CS κ).2 hsob_comp
  obtain ⟨S, F, hS, hF, huniq, hdens, hH1⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev m hc hi hd hα hp hmax hatt hCS hκ hsob
  have hφ_eq : φ = powerEuclideanEnergy (Ω := K) m hα hp := by
    funext ν; rfl
  let A_low := powerLowCoefficient α p P
  let M := ∑ i, α i
  let η := (2 * M)⁻¹
  let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * κ / (A_top * η)) ^ ((d : ℝ) * (P - 1)))
  let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
  obtain ⟨hEthr_nn, hC_pos, _⟩ :=
    powerEuclidean_dissipation_of_sobolev m hc hd hα hp hmax hatt hCS hκ hsob
  rw [hφ_eq]
  exact ⟨E_thr, C, S, F, hEthr_nn, hC_pos, hS, hF, huniq, hdens, hH1⟩

/-- **UNCONDITIONAL whole-space `Ω = univ` universal bounds (4.9)–(4.10) (`d ≥ 1`, `κ = 0`),**
including vanishing threshold `E_thr = 0` when `powerLowCoefficient α p P = 0` (combining with
`sub_powers_unbdd_barenblatt_of_sobolev_zero` for the Barenblatt large-time decay). -/
theorem sub_powers_univ_universal_bounds
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : IsClosed (univ : Set V) := isClosed_univ
    let : CompleteSpace ↥(univ : Set V) := isClosed_univ.completeSpace_coe
    let ref := m.comap (Subtype.val : ↥(univ : Set V) → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference MeasurableSet.univ m
    let φ := powerEuclideanEnergy (Ω := (univ : Set V)) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := 1 + 2 / ((d : ℝ) * (P - 1))
    ∃ (E_thr C : ℝ) (S F : ℝ → SHKMeasure (univ : Set V) → SHKMeasure (univ : Set V)),
      0 ≤ E_thr ∧ 0 < C ∧
      (powerLowCoefficient α p P = 0 → E_thr = 0) ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (fun t ↦ max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr ((4 / C) ^ (1 / k)) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure (univ : Set V) → SHKMeasure (univ : Set V), Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure (univ : Set V)) {t : ℝ}, 0 < t →
        let E_half := max E_thr ((4 / C) ^ (1 / k) * (t / 2) ^ (-(1 / k)))
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) := by
  intro _ _ ref _ φ d A_top k
  have : IsClosed (univ : Set V) := isClosed_univ
  let CS : ℝ := (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (d : ℝ)))
  have hCS : 0 < CS := Real.rpow_pos_of_pos
    (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)) _
  have hsob := hasClosedDomainSobolev_univ m hd
  obtain ⟨S, F, hS, hF, huniq, hdens, _⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev m convex_univ (by simp) hd hα hp hmax hatt hCS le_rfl hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let A_low := powerLowCoefficient α p P
  let M := ∑ i, α i
  let η := (2 * M)⁻¹
  let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * 0 / (A_top * η)) ^ ((d : ℝ) * (P - 1)))
  let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
  obtain ⟨hEthr_nn, hC_pos, _⟩ :=
    powerEuclidean_dissipation_of_sobolev m convex_univ hd hα hp hmax ⟨j, hj, hjP⟩ hCS le_rfl hsob
  refine ⟨E_thr, C, S, F, hEthr_nn, hC_pos, ?_, hS, hF, huniq, hdens⟩
  intro hlow0
  dsimp [E_thr, A_low]
  rw [hlow0, mul_zero, mul_zero, zero_div, Real.zero_rpow (mul_pos hd0 (sub_pos.mpr hP)).ne',
    mul_zero, max_self]

/-- **UNCONDITIONAL closed half-space universal bounds (4.9)–(4.10) (`d ≥ 1`, `κ = 0`).** -/
theorem sub_powers_halfSpace_universal_bounds
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V)
    {ν : V} (hν : ν ≠ 0) (a : ℝ)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let Ω : Set V := {x | a ≤ ⟪ν, x⟫}
    let : IsClosed Ω := isClosed_le continuous_const (continuous_const.inner continuous_id)
    let : CompleteSpace Ω := (isClosed_le continuous_const (continuous_const.inner continuous_id)).completeSpace_coe
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := 1 + 2 / ((d : ℝ) * (P - 1))
    ∃ (E_thr C : ℝ) (S F : ℝ → SHKMeasure Ω → SHKMeasure Ω),
      0 ≤ E_thr ∧ 0 < C ∧
      (powerLowCoefficient α p P = 0 → E_thr = 0) ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (fun t ↦ max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr ((4 / C) ^ (1 / k)) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        let E_half := max E_thr ((4 / C) ^ (1 / k) * (t / 2) ^ (-(1 / k)))
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) := by
  intro Ω _ _ ref _ φ d A_top k
  have hΩ_closed : IsClosed Ω := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hc : Convex ℝ Ω := fun x hx y hy s t hs ht hst ↦ by
    change a ≤ ⟪ν, s • x + t • y⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ s * ⟪ν, x⟫ + t * ⟪ν, y⟫ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have hi : (interior Ω).Nonempty := by
    let x₀ : V := ((a + 1) / ‖ν‖ ^ 2) • ν
    have hx₀ : a < ⟪ν, x₀⟫ := by
      dsimp [x₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))]
      linarith
    have hopen : IsOpen {x : V | a < ⟪ν, x⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    exact ⟨x₀, interior_maximal (fun x (h : a < ⟪ν, x⟫) ↦ (le_of_lt h : a ≤ ⟪ν, x⟫)) hopen hx₀⟩
  obtain ⟨CS, hCS, hsob⟩ := hasClosedDomainSobolev_halfSpace m hd hν a
  obtain ⟨S, F, hS, hF, huniq, hdens, _⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev m hc hi hd hα hp hmax hatt hCS le_rfl hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let A_low := powerLowCoefficient α p P
  let M := ∑ i, α i
  let η := (2 * M)⁻¹
  let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * 0 / (A_top * η)) ^ ((d : ℝ) * (P - 1)))
  let C := (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2
  obtain ⟨hEthr_nn, hC_pos, _⟩ :=
    powerEuclidean_dissipation_of_sobolev m hc hd hα hp hmax ⟨j, hj, hjP⟩ hCS le_rfl hsob
  refine ⟨E_thr, C, S, F, hEthr_nn, hC_pos, ?_, hS, hF, huniq, hdens⟩
  intro hlow0
  dsimp [E_thr, A_low]
  rw [hlow0, mul_zero, mul_zero, zero_div, Real.zero_rpow (mul_pos hd0 (sub_pos.mpr hP)).ne',
    mul_zero, max_self]

/-- **UNCONDITIONAL 1D unbounded closed convex domain universal bounds (4.9)–(4.10) (`κ = 0`).** -/
theorem sub_powers_dim_one_unbdd_universal_bounds
    (m : Measure V) [m.IsAddHaarMeasure] (hd : Module.finrank ℝ V = 1)
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hunb : ¬ Bornology.IsBounded Ω)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let A_top := powerTopCoefficient α p P
    let k := 1 + 2 / (P - 1)
    ∃ (E_thr C : ℝ) (S F : ℝ → SHKMeasure Ω → SHKMeasure Ω),
      0 ≤ E_thr ∧ 0 < C ∧
      (powerLowCoefficient α p P = 0 → E_thr = 0) ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (fun t ↦ max E_thr ((4 / C) ^ (1 / k) * t ^ (-(1 / k))))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr ((4 / C) ^ (1 / k)) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        let E_half := max E_thr ((4 / C) ^ (1 / k) * (t / 2) ^ (-(1 / k)))
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) := by
  intro ref _ φ A_top k
  let CS : ℝ := (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹
  have hCS : 0 < CS := inv_pos.mpr
    (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume))
  have hsob1 := hasClosedDomainSobolev_dim_one_unbounded m hd hc hi hunb
  have hsob : HasClosedDomainSobolev ref (Module.finrank ℝ V) CS 0 := by rwa [hd]
  have hd1 : 1 ≤ Module.finrank ℝ V := by omega
  obtain ⟨S, F, hS, hF, huniq, hdens, _⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev m hc hi hd1 hα hp hmax hatt hCS le_rfl hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  let A_low := powerLowCoefficient α p P
  let M := ∑ i, α i
  let η := (2 * M)⁻¹
  let E_thr := max (2 * A_low) (η⁻¹ * (2 * CS * 0 / (A_top * η)) ^ ((Module.finrank ℝ V : ℝ) * (P - 1)))
  let C := (A_top * (P - 1) * η ^ (1 + 1 / ((Module.finrank ℝ V : ℝ) * (P - 1))) / (2 * CS)) ^ 2
  obtain ⟨hEthr_nn, hC_pos, _⟩ :=
    powerEuclidean_dissipation_of_sobolev m hc hd1 hα hp hmax ⟨j, hj, hjP⟩ hCS le_rfl hsob
  have hk_eq : 1 + 2 / ((Module.finrank ℝ V : ℝ) * (P - 1)) = k := by
    rw [hd]; simp [k]
  rw [hk_eq] at hF hdens
  refine ⟨E_thr, C, S, F, hEthr_nn, hC_pos, ?_, hS, hF, huniq, hdens⟩
  intro hlow0
  dsimp [E_thr, A_low]
  rw [hlow0, hd, Nat.cast_one, one_mul, mul_zero, mul_zero, zero_div,
    Real.zero_rpow (sub_pos.mpr hP).ne', mul_zero, max_self]

end UniversalBounds

/-! Exact prefactors of D2–D3, Lemma 4.2 and Theorem 4.1. Proofs by antigravity, integrated by codex. -/

/-- **Sharp Lemma 4.2(1), equation `(4.6)`:**
on any closed convex Euclidean domain `Ω` (bounded or unbounded) satisfying
`HasClosedDomainSobolev ref d CS κ`, the spherical power energy satisfies `HasPowerDissipation`
with the exact paper constants `powerDissipationThreshold α p P d CS κ` and
`powerDissipationConst α p P d CS κ` (using `η = A_top⁻¹` when `A_low = 0`, `η = (2 * A_tot)⁻¹`
when `A_low > 0`, and denominator `CS` rather than `2 * CS` when `κ = 0`). -/
theorem powerEuclidean_dissipation_of_sobolev_sharp {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Fintype ι]
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    {CS κ : ℝ} (hCS : 0 < CS) (hκ : 0 ≤ κ) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    HasClosedDomainSobolev ref d CS κ →
    0 ≤ powerDissipationThreshold α p P d CS κ ∧
    0 < powerDissipationConst α p P d CS κ ∧
    HasPowerDissipation φ (powerDissipationThreshold α p P d CS κ)
      (powerDissipationConst α p P d CS κ) (powerDissipationK d P) := by
  classical
  intro ref hsf φ d hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hAtop : 0 < powerTopCoefficient α p P := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  let A_top := powerTopCoefficient α p P
  let A_low := powerLowCoefficient α p P
  let M := ∑ i, α i
  let η := powerDissipationEta α p P
  have hM : 0 < M := hj.trans_le (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j))
  have hη : 0 < η := powerDissipationEta_pos hα ⟨j, hj, hjP⟩
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let b : ℝ := 1 + 1 / ((d : ℝ) * (P - 1))
  let denom : ℝ := if κ = 0 then CS else 2 * CS
  have hdenom : 0 < denom := by dsimp [denom]; split_ifs <;> positivity
  have hc_pos : 0 < A_top * (P - 1) * η ^ b / denom := by positivity
  refine ⟨powerDissipationThreshold_nonneg hα P d CS κ,
    powerDissipationConst_pos hP hCS hα ⟨j, hj, hjP⟩, ?_⟩
  intro μ hμ hhigh s hs
  have hfin := hs.trans_lt (EReal.coe_lt_top s)
  let E := (φ μ).toReal
  have hE : 0 < E := powerRelaxedEnergy_pos_probability ref hα (fun i ↦ (hp i).le) ⟨j, hj, hp j⟩ μ hμ
  let r := measureDensity μ.toHKMeasure ref
  let w := fun x ↦ powerPressure α p (r x)
  obtain ⟨_, hρ_eq, hm, hr, hi, hmass, hpow, he⟩ :=
    powerEuclidean_finite_density_data m hα hp hmax ⟨j, hj, hjP⟩ μ hμ
  have hw0 (x : Ω) : 0 ≤ w x := powerPressure_nonneg hα hp (hr x)
  have hwi : Integrable w ref := integrable_finsetSum _ fun i _ ↦ (hpow i).const_mul (α i * (p i - 1))
  have hei : Integrable (fun x ↦ powerE α p (r x)) ref :=
    integrable_finsetSum _ fun i _ ↦ (hpow i).const_mul (α i)
  have htop : Integrable (fun x ↦ r x ^ P) ref := hjP ▸ hpow j
  let J := ∫ x, r x ^ P ∂ref
  have hAtop_eq : A_top = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i := by
    dsimp [A_top, powerTopCoefficient]
    exact (Finset.sum_filter (fun i ↦ p i = P) α).symm
  have hfilt_eq : Finset.univ.filter (fun i ↦ ¬ p i = P) = Finset.univ.filter (fun i ↦ p i < P) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ lt_of_le_of_ne (hmax i) hne, fun hlt ↦ ne_of_lt hlt⟩
  -- Key lower bound `η * E ≤ J`, with exact equality `J = A_top⁻¹ * E` when `A_low = 0`.
  have hJ : η * E ≤ J := by
    by_cases hlow0 : A_low = 0
    · have hα_low : ∀ i ∈ Finset.univ.filter (fun i ↦ p i < P), α i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hα i).mp hlow0
      have hpowE_eq (x : Ω) : powerE α p (r x) = A_top * r x ^ P := by
        change (∑ i : ι, α i * r x ^ p i) = A_top * r x ^ P
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = P) _, hfilt_eq]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * r x ^ p i = A_top * r x ^ P := by
          rw [hAtop_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi' ↦ ?_
          rw [(Finset.mem_filter.mp hi').2]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i < P), α i * r x ^ p i = 0 :=
          Finset.sum_eq_zero fun i hi' ↦ by rw [hα_low i hi', zero_mul]
        rw [h1, h2, add_zero]
      have hE_eq : E = A_top * J := by
        calc E = ∫ x, powerE α p (r x) ∂ref := he
          _ = ∫ x, A_top * r x ^ P ∂ref := by simp_rw [hpowE_eq]
          _ = A_top * J := integral_const_mul A_top _
      have hη_eq : η = A_top⁻¹ := powerDissipationEta_of_low_zero hlow0
      rw [hη_eq, hE_eq, ← mul_assoc, inv_mul_cancel₀ hAtop.ne', one_mul]
    · have hsum (x : Ω) : powerE α p (r x) ≤ A_low * r x + M * r x ^ P := by
        change (∑ i : ι, α i * r x ^ p i) ≤ _
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = P) _, hfilt_eq]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * r x ^ p i = A_top * r x ^ P := by
          rw [hAtop_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi' ↦ ?_
          rw [(Finset.mem_filter.mp hi').2]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ p i < P), α i * r x ^ p i ≤
            A_low * r x + A_low * r x ^ P := by
          dsimp [A_low, powerLowCoefficient]
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle := mul_le_mul_of_nonneg_left (rpow_le_add (hr x) (hp i).le (hmax i)) (hα i)
          linarith
        have hM_eq : A_top + A_low = M := by
          rw [hAtop_eq]
          dsimp [A_low, powerLowCoefficient, M]
          rw [← hfilt_eq]
          exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ p i = P) α
        linarith [h1, h2, show (A_top + A_low) * r x ^ P = M * r x ^ P by rw [hM_eq]]
      have hEJ : E ≤ A_low + M * J := by
        have h := integral_mono hei ((hi.const_mul A_low).add (htop.const_mul M)) hsum
        change (∫ x, powerE α p (r x) ∂ref) ≤ (∫ x, (A_low * r x + M * r x ^ P) ∂ref) at h
        rw [integral_add (hi.const_mul A_low) (htop.const_mul M), integral_const_mul, integral_const_mul,
          hmass, mul_one] at h
        exact he.le.trans h
      have htwo : 2 * A_low ≤ E := (le_max_left _ _).trans hhigh
      have hη_eq : η = (2 * M)⁻¹ := powerDissipationEta_of_low_ne_zero hlow0
      rw [hη_eq, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      linarith only [hEJ, htwo]
  have hJpos : 0 < J := (mul_pos hη hE).trans_le hJ
  have hwlow (x : Ω) : A_top * (P - 1) * r x ^ P ≤ w x := by
    rw [hAtop_eq]
    dsimp [w, powerPressure, powerE]
    rw [Finset.sum_mul, Finset.sum_mul]
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * (P - 1) * r x ^ P
        = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = P), α i * (p i - 1) * r x ^ p i :=
          Finset.sum_congr rfl fun i hi' ↦ by rw [(Finset.mem_filter.mp hi').2]
      _ ≤ ∑ i : ι, α i * (p i - 1) * r x ^ p i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦
            mul_nonneg (mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) (Real.rpow_nonneg (hr x) _)
  have hw1 : (∫ x, w x ∂ref) ≤ (P - 1) * E := by
    rw [show E = ∫ x, powerE α p (r x) ∂ref from he, ← integral_const_mul]
    apply integral_mono hwi (hei.const_mul (P - 1))
    intro x
    change (∑ i, α i * (p i - 1) * r x ^ p i) ≤ (P - 1) * ∑ i, α i * r x ^ p i
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have h := mul_le_mul_of_nonneg_right (sub_le_sub_right (hmax i) 1)
        (mul_nonneg (hα i) (Real.rpow_nonneg (hr x) (p i)))
      linarith only [h]
  let R := (metricSlope φ μ).toReal
  have hR0 : 0 ≤ R := EReal.toReal_nonneg (metricSlope_nonneg φ μ)
  have hR : R ≤ s := EReal.coe_le_coe_iff.mp (by
    rwa [EReal.coe_toReal hfin.ne (EReal.bot_lt_zero.trans_le (metricSlope_nonneg φ μ)).ne'])
  have hbot : NeverBot φ := fun z ↦
    (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  obtain ⟨v, _, hg, hgn, hweak⟩ := compactPressure_weak_gradient_le_shk_slope
    (powerEuclidean_pressure_first_variation m hc hα hp hmax ⟨j, hj, hjP⟩) hbot hμ hfin hwi hm hr hρ_eq
  have hSob := hsob w hwi hw0 _ hg hweak
  have hb0 : 0 ≤ CS * (R + κ * ∫ x, w x ∂ref) :=
    mul_nonneg hCS.le (add_nonneg hR0 (mul_nonneg hκ (integral_nonneg hw0)))
  obtain ⟨hint, htest⟩ := sobolev_density_test hd hr hi hmass hw0 hb0
    (hSob.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_left hgn _) hCS.le)))
  have hw_mom := moment_le_dual_pressure (mul_pos hAtop hP1) hP hd' hr hi hmass
    htop hJpos hwlow hint
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hJb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos hη hE).le hJ hb)
    (mul_pos hAtop hP1).le
  have hbase : A_top * (P - 1) * (η * E) ^ b ≤ CS * (R + κ * ((P - 1) * E)) :=
    hJb.trans (hw_mom.trans (htest.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hw1 hκ) R) hCS.le)))
  have hlinear : (A_top * (P - 1) * η ^ b / denom) * E ^ b ≤ s := by
    by_cases hκ0 : κ = 0
    · have hdenom_eq : denom = CS := by simp [denom, hκ0]
      rw [hdenom_eq, div_mul_eq_mul_div, div_le_iff₀ hCS]
      rw [hκ0, zero_mul, add_zero, Real.mul_rpow hη.le hE.le] at hbase
      linarith only [hbase, mul_le_mul_of_nonneg_left hR hCS.le]
    · have hdenom_eq : denom = 2 * CS := by simp [denom, hκ0]
      have habsorb := (PowerExtension.dissipation_threshold_algebra hd hP hAtop hη hCS hκ hhigh hE).2.2.2.2.1
      change CS * κ * (P - 1) * E ≤ 1 / 2 * (A_top * (P - 1) * (η * E) ^ b) at habsorb
      rw [hdenom_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rw [Real.mul_rpow hη.le hE.le] at habsorb hbase
      linarith only [habsorb, hbase, mul_le_mul_of_nonneg_left hR hCS.le]
  have hpowers : E ^ (powerDissipationK d P + 1) = (E ^ b) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hE.le]
    congr 1; unfold powerDissipationK; dsimp [b]; ring
  change (A_top * (P - 1) * η ^ b / denom) ^ 2 * E ^ (powerDissipationK d P + 1) ≤ s ^ 2
  rw [hpowers, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc_pos.le (Real.rpow_nonneg hE.le b)) hlinear 2

/-! ## Sharp universal bounds `(4.9)`–`(4.10)`, Barenblatt decay, and Bochner `H¹` -/

section SharpUniversalBounds

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]

/-- **Sharp `D2-D3.md` Theorem 4.1(2)–(3), equations `(4.9)`–`(4.10)`, on an arbitrary closed
convex Euclidean domain `Ω` (bounded or unbounded) assuming `HasClosedDomainSobolev ref d CS κ`:**
uses the exact paper constants `E_thr = powerDissipationThreshold α p P d CS κ`,
`C = powerDissipationConst α p P d CS κ`, `C_E = powerEnergyPrefactor α p P d CS κ = (k * C) ^ (-(1 / k))`,
and `E_star t = powerEnergyEnvelope α p P d CS κ t = max E_thr (C_E * t ^ (-(1 / k)))`, and proves:
1. Unique regularizing extension `F` on `SHKMeasure Ω` with exact global Lipschitz factor
   `PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr C_E (1 / k)` and universal energy
   smoothing `F t z ∈ sublevel φ (E_star t)` (`(4.9)`).
2. Universal two-regime `L^∞` density bound `(4.10)` for every `z : SHKMeasure Ω` and `t > 0`.
3. Universal positive-time Bochner `L²([a, b]; H¹(int Ω))` pressure regularity for every
   `z : SHKMeasure Ω` and `0 < a ≤ b`. -/
theorem sub_powers_unbdd_universal_bounds_of_sobolev_sharp
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    {CS κ : ℝ} (hCS : 0 < CS) (hκ : 0 ≤ κ) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let E_thr := powerDissipationThreshold α p P d CS κ
    let C_E := powerEnergyPrefactor α p P d CS κ
    let k := powerDissipationK d P
    let E_star : ℝ → ℝ := powerEnergyEnvelope α p P d CS κ
    HasClosedDomainSobolev ref d CS κ →
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F E_star
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr C_E (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P (E_star (t / 2)) (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_star (t / 2) / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure Ω) {a b : ℝ}, 0 < a → a ≤ b →
        let M_a := shkPowerInstantBound A_top P (E_star (a / 2)) (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_star a) := by
  classical
  intro ref hsf φ d A_top E_thr C_E k E_star hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hactive : ∃ i, 0 < α i := ⟨j, hj⟩
  let _ : Nonempty Ω := (hi.mono interior_subset).to_subtype
  let _ : CompleteSpace Ω := hΩ.completeSpace_coe
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top m hΩ) hα (fun i ↦ (hp i).le)).comp
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hn (ν : SHKMeasure Ω) : 0 ≤ φ ν :=
    powerRelaxedEnergy_nonneg ref hα (fun i ↦ (hp i).le) ν.toHKMeasure
  have hbot : NeverBot φ := fun ν ↦ (EReal.bot_lt_zero.trans_le (hn ν)).ne'
  obtain ⟨_, _, _, hcore, _⟩ := powerEuclideanExhaustion_parameters m hc hi hα hp hactive hmax
  have hdense : Dense (dom φ) := by
    intro ν
    obtain ⟨u, hu, hlim, _⟩ := sub_powers_core_recovery m hc hi hα hp hactive hmax ν
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦
      (powerEuclideanExhaustion m hc hi hα hp hactive hmax).core_dom (hcore ▸ (hu n).1))
  obtain ⟨hEthr_nn, hC_pos, hpow⟩ :=
    powerEuclidean_dissipation_of_sobolev_sharp m hc hd hα hp hmax ⟨j, hj, hjP⟩ hCS hκ hsob
  obtain ⟨S, hS, hcon, hsemi, _, _, _, _, _, _⟩ :=
    sub_powers_unbdd_euclidean m hc hi hα hp hactive hmax
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hL : 0 ≤ P * 2 ^ (P + 1) := by positivity
  obtain ⟨F, hF⟩ := sublevel_extension_of_power_dissipation_sharp hlsc hn hdense hEthr_nn hC_pos hk hL
    hpow hS hsemi
    (fun c hc' x hx y hy t ht ↦ by
      simpa only [powerLam_of_nonneg P hc', neg_neg] using hcon c x hx y hy t ht)
  have hEstar_pos : ∀ {s : ℝ}, 0 < s → 0 < E_star s := fun hs ↦
    powerEnergyEnvelope_pos hd hP hCS hs hα ⟨j, hj, hjP⟩
  exact ⟨S, F, hS, hF, fun _ ht _ hG hagree ↦ hF.unique_map hdense ht hG hagree,
    powerEuclidean_bounds_of_extension m hc hi hα hp hmax ⟨j, hj, hjP⟩ hEstar_pos hS hF⟩

/-- **Sharp large-time Barenblatt exponent corollary (`D2-D3.md` Theorem 4.1(3)):**
for a single active exponent (`powerLowCoefficient α p P = 0`) on a domain satisfying the homogeneous
Sobolev inequality (`κ = 0`), the threshold `E_thr = 0` vanishes, `η = A_top⁻¹`,
`c_* = ((P - 1) / (CS * A_top ^ (1 / (d * (P - 1))))) ^ 2`, and for every `z : SHKMeasure Ω` and
all `t ≥ 1`, the density obeys the explicit Barenblatt upper bound with
`C_Bar = (1 / (2 * A_top * P * (P - 1)) + C_E * 2 ^ (1 / k) / A_top) ^ (1 / (P - 1))`. -/
theorem sub_powers_unbdd_barenblatt_of_sobolev_zero_sharp
    (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P)
    (hlow : powerLowCoefficient α p P = 0)
    {CS : ℝ} (hCS : 0 < CS) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := powerDissipationK d P
    let C_E := powerEnergyPrefactor α p P d CS 0
    let C_Bar := (1 / (2 * A_top * P * (P - 1)) + C_E * (2 : ℝ) ^ (1 / k) / A_top) ^ (1 / (P - 1))
    HasClosedDomainSobolev ref d CS 0 →
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (fun t ↦ C_E * t ^ (-(1 / k)))
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) 0 C_E (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      ∀ (z : SHKMeasure Ω) {t : ℝ}, 1 ≤ t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        ∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          C_Bar * t ^ (-((d : ℝ) / ((d : ℝ) * (P - 1) + 2))) := by
  intro ref hsf φ d A_top k C_E C_Bar hsob
  obtain ⟨j, hj, hjP⟩ := hatt
  have hP : 1 < P := hjP ▸ hp j
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hAtop : 0 < A_top := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hk : 1 < k := lt_add_of_pos_right _ (by positivity)
  have hk0 : 0 < k := zero_lt_one.trans hk
  let αexp : ℝ := 1 / k
  have hαexp1 : αexp < 1 := (div_lt_one hk0).mpr hk
  have hCE : 0 < C_E := powerEnergyPrefactor_pos hd hP hCS hα ⟨j, hj, hjP⟩
  have hEthr0 : powerDissipationThreshold α p P d CS 0 = 0 :=
    powerDissipationThreshold_eq_zero hα hP hd CS hlow
  obtain ⟨S, F, hS, hF, huniq, hdens, _⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev_sharp m hc hi hd hα hp hmax ⟨j, hj, hjP⟩ hCS le_rfl hsob
  have hF' : IsRegularizingExtension φ S F
      (fun t ↦ C_E * t ^ (-(1 / k)))
      (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) 0 C_E (1 / k)) := by
    refine ⟨hF.agrees, hF.zero, hF.continuous_time, ?_, hF.semigroup, ?_, hF.restart, hF.unique_curve⟩
    · intro x y t ht
      have hst := hF.stability x y t ht
      change dist (F t x) (F t y) ≤
        PowerExtension.contractionFactor (P * 2 ^ (P + 1))
          (powerDissipationThreshold α p P d CS 0) C_E (1 / k) t * dist x y at hst
      rwa [hEthr0] at hst
    · intro x t ht
      have h1 := hF.energy x t ht
      rwa [powerEnergyEnvelope_of_low_zero_kappa_zero hd hP hCS ht hα ⟨j, hj, hjP⟩ hlow] at h1
  refine ⟨S, F, hS, hF', huniq, ?_⟩
  intro z t ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hh0 : 0 < t / 2 := half_pos ht0
  obtain ⟨hac, _, htwo⟩ := hdens z ht0
  refine ⟨hac, htwo.mono fun x hx ↦ hx.trans ?_⟩
  have hEhalf : powerEnergyEnvelope α p P d CS 0 (t / 2) = C_E * (2 : ℝ) ^ αexp * t ^ (-αexp) := by
    rw [powerEnergyEnvelope_of_low_zero_kappa_zero hd hP hCS hh0 hα ⟨j, hj, hjP⟩ hlow]
    have hdiv : (t / 2) ^ (-αexp) = (2 : ℝ) ^ αexp * t ^ (-αexp) := by
      rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    change C_E * (t / 2) ^ (-αexp) = _
    rw [hdiv]; ring
  rw [hEhalf]
  let C₁ : ℝ := 1 / (2 * A_top * P * (P - 1)) + C_E * (2 : ℝ) ^ αexp / A_top
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have ht_pow_le : t⁻¹ ≤ t ^ (-αexp) := by
    rw [← Real.rpow_neg_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hinner : 1 / (2 * A_top * P * (P - 1) * t) +
      C_E * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top ≤ C₁ * t ^ (-αexp) := by
    have h1 : 1 / (2 * A_top * P * (P - 1) * t) ≤ 1 / (2 * A_top * P * (P - 1)) * t ^ (-αexp) := by
      have hrew : 1 / (2 * A_top * P * (P - 1) * t) = 1 / (2 * A_top * P * (P - 1)) * t⁻¹ := by
        field_simp [hAtop.ne', hP0.ne', hP1.ne', ht0.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left ht_pow_le (by positivity)
    dsimp [C₁]
    have h2 : C_E * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top =
        C_E * (2 : ℝ) ^ αexp / A_top * t ^ (-αexp) := by ring
    linarith
  have hexp_bar : (-αexp) * (1 / (P - 1)) = -((d : ℝ) / ((d : ℝ) * (P - 1) + 2)) := by
    dsimp [αexp, k]
    rw [one_div_powerDissipationK hd hP]
    have hden : (d : ℝ) * (P - 1) + 2 ≠ 0 := by positivity
    dsimp only [d] at hden ⊢
    field_simp [hd0.ne', hP1.ne', hden]
  calc (1 / (2 * A_top * P * (P - 1) * t) +
          C_E * (2 : ℝ) ^ αexp * t ^ (-αexp) / A_top) ^ (1 / (P - 1))
      ≤ (C₁ * t ^ (-αexp)) ^ (1 / (P - 1)) :=
        Real.rpow_le_rpow (by positivity) hinner (one_div_pos.mpr hP1).le
    _ = C_Bar * (t ^ (-αexp)) ^ (1 / (P - 1)) :=
        Real.mul_rpow hC₁.le (Real.rpow_nonneg ht0.le _)
    _ = C_Bar * t ^ (-((d : ℝ) / ((d : ℝ) * (P - 1) + 2))) := by
        rw [← Real.rpow_mul ht0.le, hexp_bar]

/-- **UNCONDITIONAL sharp compact convex body universal bounds `(4.9)`–`(4.10)` and Bochner `H¹`:**
discharges `HasDomainSobolev ref d CS κ` unconditionally on every compact convex body `K ⊆ V` with
nonempty interior (`d ≥ 1`) and supplies the exact paper prefactors
`E_thr = powerDissipationThreshold α p P d CS κ`, `C_E = powerEnergyPrefactor α p P d CS κ`,
and `E_star = powerEnergyEnvelope α p P d CS κ` (including single-power `η = A_top⁻¹`). -/
theorem sub_powers_compact_universal_bounds_sharp
    (m : Measure V) [m.IsAddHaarMeasure]
    {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let : IsClosed K := hK.isClosed
    let ref := m.comap (Subtype.val : K → V)
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m hK
    let φ := powerGrowthEnergy ref hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := powerDissipationK d P
    ∃ (CS κ : ℝ) (S F : ℝ → SHKMeasure K → SHKMeasure K),
      0 < CS ∧ 0 ≤ κ ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (powerEnergyEnvelope α p P d CS κ)
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1))
          (powerDissipationThreshold α p P d CS κ)
          (powerEnergyPrefactor α p P d CS κ) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure K) {t : ℝ}, 0 < t →
        let E_half := powerEnergyEnvelope α p P d CS κ (t / 2)
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure K) {a b : ℝ}, 0 < a → a ≤ b →
        let E_a := powerEnergyEnvelope α p P d CS κ a
        let E_a2 := powerEnergyEnvelope α p P d CS κ (a / 2)
        let M_a := shkPowerInstantBound A_top P E_a2 (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := K),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : K → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_a) := by
  intro _ _ ref _ φ d A_top k
  let _ : IsClosed K := hK.isClosed
  obtain ⟨CS, κ, hCS, hκ, hsob_comp⟩ := exists_hasDomainSobolev_compact_convex m hK hc hi hd
  have hsob : HasClosedDomainSobolev ref d CS κ :=
    (hasClosedDomainSobolev_iff_hasDomainSobolev_of_compact hK ref d CS κ).2 hsob_comp
  obtain ⟨S, F, hS, hF, huniq, hdens, hH1⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev_sharp m hc hi hd hα hp hmax hatt hCS hκ hsob
  have hφ_eq : φ = powerEuclideanEnergy (Ω := K) m hα hp := by
    funext ν; rfl
  rw [hφ_eq]
  exact ⟨CS, κ, S, F, hCS, hκ, hS, hF, huniq, hdens, hH1⟩

/-- **UNCONDITIONAL sharp whole-space `Ω = univ` universal bounds `(4.9)`–`(4.10)` and Bochner `H¹`
(`d ≥ 1`, `κ = 0`, fully explicit `CS`, `E_thr`, `c_*`, `C_E`, no existential constants).** -/
theorem sub_powers_univ_universal_bounds_sharp
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let : IsClosed (univ : Set V) := isClosed_univ
    let : CompleteSpace ↥(univ : Set V) := isClosed_univ.completeSpace_coe
    let ref := m.comap (Subtype.val : ↥(univ : Set V) → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference MeasurableSet.univ m
    let φ := powerEuclideanEnergy (Ω := (univ : Set V)) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let CS : ℝ := (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ) ^ (-(1 / (d : ℝ)))
    let k := powerDissipationK d P
    let E_thr := powerDissipationThreshold α p P d CS 0
    let C_E := powerEnergyPrefactor α p P d CS 0
    let E_star := powerEnergyEnvelope α p P d CS 0
    ∃ S F : ℝ → SHKMeasure (univ : Set V) → SHKMeasure (univ : Set V),
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F E_star
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr C_E (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure (univ : Set V) → SHKMeasure (univ : Set V), Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure (univ : Set V)) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P (E_star (t / 2)) (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_star (t / 2) / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure (univ : Set V)) {a b : ℝ}, 0 < a → a ≤ b →
        let M_a := shkPowerInstantBound A_top P (E_star (a / 2)) (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := (univ : Set V)),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : ↥(univ : Set V) → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_star a) := by
  intro _ _ ref _ φ d A_top CS k E_thr C_E E_star
  have : IsClosed (univ : Set V) := isClosed_univ
  have hCS : 0 < CS := Real.rpow_pos_of_pos
    (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume)) _
  exact sub_powers_unbdd_universal_bounds_of_sobolev_sharp m convex_univ (by simp) hd hα hp hmax
    hatt hCS le_rfl (hasClosedDomainSobolev_univ m hd)

/-- **UNCONDITIONAL sharp closed half-space universal bounds `(4.9)`–`(4.10)` and Bochner `H¹`
(`d ≥ 1`, `κ = 0`, exact paper prefactors).** -/
theorem sub_powers_halfSpace_universal_bounds_sharp
    (m : Measure V) [m.IsAddHaarMeasure] (hd : 1 ≤ Module.finrank ℝ V)
    {ν : V} (hν : ν ≠ 0) (a : ℝ)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let Ω : Set V := {x | a ≤ ⟪ν, x⟫}
    let : IsClosed Ω := isClosed_le continuous_const (continuous_const.inner continuous_id)
    let : CompleteSpace Ω := (isClosed_le continuous_const (continuous_const.inner continuous_id)).completeSpace_coe
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let d := Module.finrank ℝ V
    let A_top := powerTopCoefficient α p P
    let k := powerDissipationK d P
    ∃ (CS : ℝ) (S F : ℝ → SHKMeasure Ω → SHKMeasure Ω),
      0 < CS ∧
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F
        (powerEnergyEnvelope α p P d CS 0)
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1))
          (powerDissipationThreshold α p P d CS 0)
          (powerEnergyPrefactor α p P d CS 0) (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        let E_half := powerEnergyEnvelope α p P d CS 0 (t / 2)
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P E_half (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_half / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure Ω) {s₁ s₂ : ℝ}, 0 < s₁ → s₁ ≤ s₂ →
        let E_a := powerEnergyEnvelope α p P d CS 0 s₁
        let E_a2 := powerEnergyEnvelope α p P d CS 0 (s₁ / 2)
        let M_a := shkPowerInstantBound A_top P E_a2 (s₁ / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
          MemLp U 2 (volume.restrict (Icc s₁ s₂)) ∧
          (∀ t ∈ Icc s₁ s₂, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in s₁..s₂, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_a) := by
  intro Ω _ _ ref _ φ d A_top k
  have hΩ_closed : IsClosed Ω := isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hc : Convex ℝ Ω := fun x hx y hy s t hs ht hst ↦ by
    change a ≤ ⟪ν, s • x + t • y⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      _ ≤ s * ⟪ν, x⟫ + t * ⟪ν, y⟫ := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
  have hi : (interior Ω).Nonempty := by
    let x₀ : V := ((a + 1) / ‖ν‖ ^ 2) • ν
    have hx₀ : a < ⟪ν, x₀⟫ := by
      dsimp [x₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hν))]
      linarith
    have hopen : IsOpen {x : V | a < ⟪ν, x⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_id)
    exact ⟨x₀, interior_maximal (fun x (h : a < ⟪ν, x⟫) ↦ (le_of_lt h : a ≤ ⟪ν, x⟫)) hopen hx₀⟩
  obtain ⟨CS, hCS, hsob⟩ := hasClosedDomainSobolev_halfSpace m hd hν a
  obtain ⟨S, F, hS, hF, huniq, hdens, hH1⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev_sharp m hc hi hd hα hp hmax hatt hCS le_rfl hsob
  exact ⟨CS, S, F, hCS, hS, hF, huniq, hdens, hH1⟩

/-- **UNCONDITIONAL sharp 1D unbounded closed convex domain universal bounds `(4.9)`–`(4.10)` and
Bochner `H¹` (`finrank ℝ V = 1`, `κ = 0`, fully explicit `CS`, `E_thr`, `c_*`, `C_E`, no
existential constants).** -/
theorem sub_powers_dim_one_unbdd_universal_bounds_sharp
    (m : Measure V) [m.IsAddHaarMeasure] (hd : Module.finrank ℝ V = 1)
    {Ω : Set V} [hΩ : IsClosed Ω] (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hunb : ¬ Bornology.IsBounded Ω)
    {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    {P : ℝ} (hmax : ∀ i, p i ≤ P) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    let ref := m.comap (Subtype.val : Ω → V)
    let : SigmaFinite ref := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := powerEuclideanEnergy (Ω := Ω) m hα hp
    let A_top := powerTopCoefficient α p P
    let CS : ℝ := (Measure.addHaarScalarFactor m (volume : Measure V) : ℝ)⁻¹
    let k := powerDissipationK 1 P
    let E_thr := powerDissipationThreshold α p P 1 CS 0
    let C_E := powerEnergyPrefactor α p P 1 CS 0
    let E_star := powerEnergyEnvelope α p P 1 CS 0
    ∃ S F : ℝ → SHKMeasure Ω → SHKMeasure Ω,
      (∀ z ∈ dom φ, S 0 z = z ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t z)) ∧
      IsRegularizingExtension φ S F E_star
        (PowerExtension.contractionFactor (P * 2 ^ (P + 1)) E_thr C_E (1 / k)) ∧
      (∀ t ≥ 0, ∀ G : SHKMeasure Ω → SHKMeasure Ω, Continuous G →
        (∀ z ∈ dom φ, G z = S t z) → G = F t) ∧
      (∀ (z : SHKMeasure Ω) {t : ℝ}, 0 < t →
        (F t z).toProbabilityMeasure.toMeasure ≪ ref ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          shkPowerInstantBound A_top P (E_star (t / 2)) (t / 2)) ∧
        (∀ᵐ x ∂ref, measureDensity (F t z).toHKMeasure ref x ≤
          (1 / (2 * A_top * P * (P - 1) * t) + E_star (t / 2) / A_top) ^ (1 / (P - 1)))) ∧
      (∀ (z : SHKMeasure Ω) {a b : ℝ}, 0 < a → a ≤ b →
        let M_a := shkPowerInstantBound A_top P (E_star (a / 2)) (a / 2)
        let w := fun t x ↦ powerPressure α p (measureDensity (F t z).toHKMeasure ref x)
        ∃ U : ℝ → unboundedInteriorPressureH1 m (Ω := Ω),
          MemLp U 2 (volume.restrict (Icc a b)) ∧
          (∀ t ∈ Icc a b, ((U t).val.1 : Ω → ℝ) =ᵐ[ref] w t ∧
            ‖(U t).val.2‖ ^ 2 ≤ M_a * metricSpeed (fun s ↦ F s z) t ^ 2) ∧
          (∫ t in a..b, ‖(U t).val.2‖ ^ 2) ≤ M_a * E_star a) := by
  intro ref _ φ A_top CS k E_thr C_E E_star
  have hCS : 0 < CS := inv_pos.mpr
    (NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m volume))
  have hsob1 := hasClosedDomainSobolev_dim_one_unbounded m hd hc hi hunb
  have hsob : HasClosedDomainSobolev ref (Module.finrank ℝ V) CS 0 := by rwa [hd]
  have hd1 : 1 ≤ Module.finrank ℝ V := by omega
  obtain ⟨S, F, hS, hF, huniq, hdens, hH1⟩ :=
    sub_powers_unbdd_universal_bounds_of_sobolev_sharp m hc hi hd1 hα hp hmax hatt hCS le_rfl hsob
  rw [hd] at hF hdens hH1
  exact ⟨S, F, hS, hF, huniq, hdens, hH1⟩

end SharpUniversalBounds

end DomainSobolevApplications

end EVIPaper.Sec8

/-! ## Exponential convergence to the uniform probability (codex) -/

namespace EVIPaper.Sec8

open MeasureTheory Set Sec2
open scoped ENNReal InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι] [Nonempty ι] {K : Set V}

/-- The induced volume on a compact body with interior has positive finite mass. -/
theorem powerBody_reference_volume (hK : IsCompact K) (hi : (interior K).Nonempty) :
    let m := (volume : Measure V).comap (Subtype.val : K → V)
    m.real univ = volume.real K ∧ 0 < m.real univ := by
  intro m
  have he : m.real univ = volume.real K := by
    change (m univ).toReal = (volume K).toReal
    rw [comap_subtype_coe_apply hK.measurableSet, Subtype.coe_image_univ]
  exact ⟨he, he ▸ ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hK.measure_lt_top.ne⟩

/-- The uniform equilibrium of the power flow on a compact body with interior. -/
noncomputable def powerBodyEquilibrium (hK : IsCompact K) (hi : (interior K).Nonempty) :
    SHKMeasure K :=
  letI := finiteMeasure_comap_compact volume hK
  powerEquilibrium _ (powerBody_reference_volume hK hi).2

/-- The energy of the uniform equilibrium, including finiteness of the relaxed energy. -/
theorem powerBody_equilibrium_energy (hK : IsCompact K) (hi : (interior K).Nonempty)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    letI : IsClosed K := hK.isClosed
    powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp (powerBodyEquilibrium hK hi) =
      ((∑ i, α i*(volume.real K)^(1-p i) : ℝ) : EReal) := by
  let _ : IsClosed K := hK.isClosed
  let m := (volume : Measure V).comap (Subtype.val : K → V)
  let _ : IsFiniteMeasure m := finiteMeasure_comap_compact volume hK
  let eq := powerBodyEquilibrium hK hi
  let φ := powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp
  let P := Finset.univ.sup' Finset.univ_nonempty p
  have hmax (i : ι) : p i ≤ P := Finset.le_sup' p (Finset.mem_univ i)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
  have hatt : ∃ j, 0 < α j ∧ p j = P := ⟨j,hα j,hj.symm⟩
  obtain ⟨hvol,hV⟩ := powerBody_reference_volume hK hi
  have he : measureDensity eq.toHKMeasure m =ᵐ[m] fun _ ↦ (m.real univ)⁻¹ :=
    powerEquilibrium_density m hV
  have hac : eq.toProbabilityMeasure.toMeasure ≪ m := Measure.smul_absolutelyContinuous
  have hdom : eq ∈ dom φ := (powerEuclideanEnergy_mem_dom_iff_memLp volume
    (fun i ↦ (hα i).le) hp hmax hatt eq).mpr ⟨hac, (memLp_congr_ae he).mpr (memLp_const _)⟩
  have hbot : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le
    (powerRelaxedEnergy_nonneg m (fun i ↦ (hα i).le) (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
  obtain ⟨_,_,_,_,_,_,_,henergy⟩ :=
    powerEuclidean_finite_density_data volume (fun i ↦ (hα i).le) hp hmax hatt eq hdom
  change φ eq = _
  rw [← coe_toReal_of_mem_dom hbot hdom]
  congr 1
  calc (φ eq).toReal = ∫ x, powerE α p (measureDensity eq.toHKMeasure m x) ∂m := henergy
       _ = ∫ _ : K, powerE α p (m.real univ)⁻¹ ∂m := integral_congr_ae (he.mono fun _ hx ↦ congrArg _ hx)
       _ = ∑ i, α i*(volume.real K)^(1-p i) := by
         rw [integral_const, smul_eq_mul, powerE, Finset.mul_sum, ← hvol]
         apply Finset.sum_congr rfl
         intro i _
         rw [Real.inv_rpow hV.le, Real.rpow_sub hV, Real.rpow_one, div_eq_mul_inv]
         ring

/-- The spatial slope inequality for the actual SHK energy on the whole finite-energy
domain. Its pressure representative comes from the proved transport first variation. -/
theorem powerEuclidean_slope_equilibrium_gap (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ V) {α p : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    letI : IsClosed K := hK.isClosed
    let φ := powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp
    let κ := PowerEquilibriumRate.rate α p (volume.real K)
      (PowerEquilibriumRate.poincareConstant (Module.finrank ℝ V) K)
    ∀ μ ∈ dom φ, ∀ b : ℝ, metricSlope φ μ ≤ (b : EReal) →
      κ*((φ μ).toReal - (φ (powerBodyEquilibrium hK hi)).toReal) ≤ b^2 := by
  let _ : IsClosed K := hK.isClosed
  intro φ κ μ hμ b hsb
  let m := (volume : Measure V).comap (Subtype.val : K → V)
  let P := Finset.univ.sup' Finset.univ_nonempty p
  have hmax (i : ι) : p i ≤ P := Finset.le_sup' p (Finset.mem_univ i)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
  have hatt : ∃ j, 0 < α j ∧ p j = P := ⟨j,hα j,hj.symm⟩
  obtain ⟨_,hwith,hr,hr0,hiρ,hmass,hm,he⟩ :=
    powerEuclidean_finite_density_data volume (fun i ↦ (hα i).le) hp hmax hatt μ hμ
  have hsf : metricSlope φ μ < ⊤ := hsb.trans_lt (EReal.coe_lt_top _)
  obtain ⟨hw,v,hvn,hmi,_,hweak⟩ := powerEuclidean_pressure_weak_gradient volume hc
    (fun i ↦ (hα i).le) hp hmax hatt μ hμ hsf
  obtain ⟨hki,hkn⟩ := density_kinetic_integral m μ.toProbabilityMeasure.toMeasure hr hr0 hwith v
  obtain ⟨hvol,hV⟩ := powerBody_reference_volume hK hi
  have hsp := PowerEquilibriumRate.spatial_gap hK hc (hvol ▸ hV) hd hα hp hr0
    hiρ hmass hm hw hmi hki hweak
  have hsb' : (metricSlope φ μ).toReal ≤ b := by
    have hnb := (EReal.bot_lt_zero.trans_le (metricSlope_nonneg φ μ)).ne'
    exact EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hsf.ne hnb).le.trans hsb)
  have heq : φ (powerBodyEquilibrium hK hi) = _ := powerBody_equilibrium_energy hK hi hα hp
  rw [heq, EReal.toReal_coe, he]
  exact hsp.trans (hkn.le.trans (pow_le_pow_left₀ (norm_nonneg v) (hvn.trans hsb') 2))

omit [Nonempty ι] in
private theorem integral_powerE_sub_uniform {X : Type*} [MeasurableSpace X] (m : Measure X)
    {ρ : X → ℝ} {α p : ι → ℝ} (hm : ∀ i, Integrable (fun x ↦ ρ x ^ p i) m) (v : ℝ) :
    (∫ x, powerE α p (ρ x) ∂m) - ∑ i, α i * v^(1-p i) =
      ∑ i, α i * ((∫ x, ρ x ^ p i ∂m) - v^(1-p i)) := by
  unfold powerE
  rw [integral_finsetSum Finset.univ (f := fun i x ↦ α i * ρ x ^ p i)
    (fun i _ ↦ (hm i).const_mul _), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_sub]

/-- Theorem 8.17 (`sub:decay`). The unique continuous extension of the finite-energy flow
of Corollary 8.13 decays to uniform equilibrium at the printed rate from every initial
probability, including singular data, with the printed multicomponent distance constants. -/
theorem sub_powers_decay (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hd : 1 ≤ Module.finrank ℝ V) {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    letI : IsClosed K := hK.isClosed
    let P := Finset.univ.sup' Finset.univ_nonempty p
    let φ := powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp
    let eq := powerBodyEquilibrium hK hi
    let κ := PowerEquilibriumRate.rate α p (volume.real K)
      (PowerEquilibriumRate.poincareConstant (Module.finrank ℝ V) K)
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P*2^(P+1)) 0 ∧
      (∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t) ∧
      φ eq = ((∑ i, α i*(volume.real K)^(1-p i) : ℝ) : EReal) ∧ 0 < κ ∧
      (∀ ν s t, 0 < s → s ≤ t → F s ν ∈ dom φ ∧ F t ν ∈ dom φ ∧
        (φ (F t ν)).toReal - (φ eq).toReal ≤
          Real.exp (-(κ*(t-s)))*((φ (F s ν)).toReal - (φ eq).toReal)) ∧
      (∀ ν t, 0 < t → ∀ i, dist (F t ν) eq^2 ≤
        Real.pi^2/8*hkDistance (F t ν).toHKMeasure eq.toHKMeasure^2 ∧
        Real.pi^2/8*hkDistance (F t ν).toHKMeasure eq.toHKMeasure^2 ≤
          Real.pi^2*(volume.real K)^(p i-1)/(8*α i*(p i-1))*
            ((φ (F t ν)).toReal - (φ eq).toReal)) := by
  let _ : IsClosed K := hK.isClosed
  intro P φ eq κ
  let m := (volume : Measure V).comap (Subtype.val : K → V)
  let _ : IsFiniteMeasure m := finiteMeasure_comap_compact volume hK
  obtain ⟨hvol,hV⟩ := powerBody_reference_volume hK hi
  have hv : 0 < volume.real K := hvol ▸ hV
  have hκ : 0 < κ := PowerEquilibriumRate.rate_pos hα hp hv
    (PowerEquilibriumRate.poincareConstant_pos hK hv hd)
  have heq : φ eq = _ := powerBody_equilibrium_energy hK hi hα hp
  obtain ⟨S,F,hS,hF,hunique,_,_,_⟩ := sub_powers_measure_data hc hi hα hp
  refine ⟨S,F,hS,hF,hunique,heq,hκ,?_,?_⟩
  · intro ν s t hs hst
    have hh := hF.shift_solution (fun z hz ↦ (hS z hz).2) (mem_univ ν) (half_pos hs)
    have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg m
      (fun i ↦ (hα i).le) (fun i ↦ (hp i).le) z.toHKMeasure)).ne'
    have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball m
      (subdomainReference_closedBall_ne_top volume hK.isClosed) (fun i ↦ (hα i).le)
      (fun i ↦ (hp i).le)).comp SHKMeasure.lipschitzWith_toHKMeasure.continuous
    have ht := (hh.isBaseSolution_initial hb).exp_decay_of_slope_gap hb hlsc hκ.le
      (powerEuclidean_slope_equilibrium_gap hK hc hi hd hα hp)
      (s := s-s/2) (t := t-s/2) (by linarith) (by linarith)
    simp only [add_sub_cancel, sub_sub_sub_cancel_right] at ht
    exact ⟨hF.enters ν (mem_univ ν) s hs, hF.enters ν (mem_univ ν) t (hs.trans_le hst), ht⟩
  · intro ν t ht i
    have hmax (l : ι) : p l ≤ P := Finset.le_sup' p (Finset.mem_univ l)
    obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
    obtain ⟨hac,_,_,_,_,_,hm,he⟩ := powerEuclidean_finite_density_data volume
      (fun l ↦ (hα l).le) hp hmax ⟨j,hα j,hj.symm⟩ (F t ν) (hF.enters ν (mem_univ ν) t ht)
    rw [heq, EReal.toReal_coe, he, ← hvol, integral_powerE_sub_uniform m hm]
    exact power_equilibrium_sum_distance m hV (F t ν) hα hp hac hm i

/-- Step 3 of Theorem 8.17. Each density power of the unique continuous SHK power
flow belongs to the distributional `H¹` graph at every positive time, for every
initial probability and every exponent in the energy. -/
theorem sub_powers_density_h1 (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    letI : IsClosed K := hK.isClosed
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
    let P := Finset.univ.sup' Finset.univ_nonempty p
    let φ := powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P*2^(P+1)) 0 ∧
      (∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t) ∧
      ∀ ν t, 0 < t → ∀ i,
        let ρ := measureDensity (F t ν).toHKMeasure ref
        let f (x : K) := ρ x ^ (p i-1/2)
        ∃ hf : MemLp f 2 ref, ∃ g : Lp V 2 ref, (hf.toLp f, g) ∈ interiorPressureH1 ref := by
  let _ : IsClosed K := hK.isClosed
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro ref
  let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
  intro P φ
  obtain ⟨S, F, hS, hF, huniq, _, _, _⟩ := sub_powers_measure_data hc hi hα hp
  refine ⟨S, F, hS, hF, huniq, ?_⟩
  intro ν t ht i ρ f
  have hdom := hF.enters ν (mem_univ ν) t ht
  have hshift := hF.shift_solution (fun z hz ↦ (hS z hz).2) (mem_univ ν) (half_pos ht)
  have hb : NeverBot φ := fun z ↦ (EReal.bot_lt_zero.trans_le (powerRelaxedEnergy_nonneg ref
    (fun j ↦ (hα j).le) (fun j ↦ (hp j).le) z.toHKMeasure)).ne'
  have hlsc : LowerSemicontinuous φ := (lowerSemicontinuous_powerRelaxedEnergy_ball ref
    (subdomainReference_closedBall_ne_top volume hK.isClosed) (fun j ↦ (hα j).le)
    (fun j ↦ (hp j).le)).comp SHKMeasure.lipschitzWith_toHKMeasure.continuous
  have hs : metricSlope φ (F t ν) < ⊤ := by
    have H := ((hshift.isBaseSolution_initial hb).metricSlope_le_metricSpeed hb hlsc
      (t := t-t/2) (by linarith)).trans_lt (EReal.coe_lt_top _)
    simpa only [add_sub_cancel] using H
  have hmax (j : ι) : p j ≤ P := Finset.le_sup' p (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
  have hatt : ∃ j, 0 < α j ∧ p j = P := ⟨j, hα j, hj.symm⟩
  obtain ⟨_, hwith, hr, hr0, hρi, _, _, _⟩ :=
    powerEuclidean_finite_density_data volume (fun j ↦ (hα j).le) hp hmax hatt (F t ν) hdom
  obtain ⟨hw, v, _, hm, _, hv⟩ := powerEuclidean_pressure_weak_gradient volume hc
    (fun j ↦ (hα j).le) hp hmax hatt (F t ν) hdom hs
  have hki := (density_kinetic_integral ref (F t ν).toProbabilityMeasure.toMeasure hr hr0 hwith v).1
  obtain ⟨hvol, hV⟩ := powerBody_reference_volume hK hi
  obtain ⟨⟨hLp, _⟩, hgrad⟩ := PowerPressureVariance.spatial_with_weak_gradient hK hc
    (hvol ▸ hV) hd hα hp hr0 hρi hw hm hki hv
  have hf : MemLp f 2 ref := hLp i
  obtain ⟨g, hg⟩ := hgrad i
  refine ⟨hf, g, (mem_interiorPressureH1_iff ref _).2 ?_⟩
  intro ξ hξ
  have hpair : pressurePairing ref (hf.toLp f) ξ = pressurePairing ref f ξ :=
    integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ congrArg
      (fun a : ℝ ↦ a * LinearMap.trace ℝ V (fderiv ℝ ξ (x : V)).toLinearMap) hx)
  rw [hpair]
  exact hg ξ ((isCompactInteriorPressureTest_iff_of_compact hK ξ).2 hξ)

/-- The L¹ estimate following Theorem 8.17. At every positive time the actual flow
has a density. Its squared L¹ distance to the uniform density is bounded by four times
the Hellinger integral, and hence by the energy gap with each printed coefficient. -/
theorem sub_powers_density_l1 (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {α p : ι → ℝ} (hα : ∀ i, 0 < α i) (hp : ∀ i, 1 < p i) :
    letI : IsClosed K := hK.isClosed
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
    let P := Finset.univ.sup' Finset.univ_nonempty p
    let φ := powerEuclideanEnergy (Ω := K) volume (fun i ↦ (hα i).le) hp
    let eq := powerBodyEquilibrium hK hi
    let v := volume.real K
    ∃ S F : ℝ → SHKMeasure K → SHKMeasure K,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ (powerLam P) (fun t ↦ S t ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ 0 (P*2^(P+1)) 0 ∧
      (∀ t ≥ 0, Continuous (F t) ∧ ∀ G : SHKMeasure K → SHKMeasure K, Continuous G →
        (∀ ν ∈ dom φ, G ν = S t ν) → G = F t) ∧
      ∀ ν t, 0 < t →
        (F t ν).toProbabilityMeasure.toMeasure ≪ ref ∧
        let ρ := measureDensity (F t ν).toHKMeasure ref
        let H := ∫ x, (Real.sqrt (ρ x) - (Real.sqrt v)⁻¹)^2 ∂ref
        (∫ x, |ρ x - v⁻¹| ∂ref)^2 ≤ 4*H ∧
          ∀ i, 4*H ≤ 4*v^(p i-1)/(α i*(p i-1))*((φ (F t ν)).toReal - (φ eq).toReal) := by
  let _ : IsClosed K := hK.isClosed
  intro ref
  let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
  intro P φ eq v
  obtain ⟨S, F, hS, hF, huniq, heq, _, _, _⟩ := sub_powers_decay hK hc hi hd hα hp
  refine ⟨S, F, hS, hF, huniq, ?_⟩
  intro ν t ht
  have hmax (i : ι) : p i ≤ P := Finset.le_sup' p (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι)) p
  obtain ⟨hac, _, _, hρ0, hρ, hmass, hm, he⟩ := powerEuclidean_finite_density_data volume
    (fun i ↦ (hα i).le) hp hmax ⟨j, hα j, hj.symm⟩ (F t ν) (hF.enters ν (mem_univ ν) t ht)
  obtain ⟨hvol, hv⟩ := powerBody_reference_volume hK hi
  change ref.real univ = v at hvol
  have hv' : 0 < v := hvol ▸ hv
  refine ⟨hac, ?_⟩
  intro ρ H
  have hu : (∫ _ : K, v⁻¹ ∂ref) = 1 := by
    rw [integral_const, smul_eq_mul, hvol, mul_inv_cancel₀ hv'.ne']
  have hl := density_l1_sq_le_four_hellinger ref hρ (integrable_const v⁻¹)
    (.of_forall hρ0) (.of_forall fun _ ↦ (inv_pos.mpr hv').le) hmass hu
  refine ⟨by simpa only [Real.sqrt_inv] using hl, ?_⟩
  intro i
  have hH := power_equilibrium_sum_hellinger ref hv (F t ν) hα hp hac hm i
  change φ eq = ((∑ l, α l*v^(1-p l) : ℝ) : EReal) at heq
  change (φ (F t ν)).toReal = ∫ x, powerE α p (ρ x) ∂ref at he
  rw [heq, EReal.toReal_coe, he, integral_powerE_sub_uniform ref hm v]
  dsimp only at hH
  rw [hvol] at hH
  exact (mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

end EVIPaper.Sec8
