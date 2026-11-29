module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec2.HKMeasure
public import EVIPaper.Inst.Sec2.LMSSufficiency
public import EVIPaper.Sec3.Powers
public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Sec4.NegativePowers
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.E.QuadraticCenterTest
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Sec3.MidpointDilution
public import EVIPaper.Sec3.RigidityMidpointChord
public import EVIPaper.Sec4.RigidityProfile
import Mathlib.Tactic

/-!
# SHK convexity and rigidity of the negative powers

codex. Proposition `tr:negpowers` for finite measures and probability measures.
The exponent is in the manuscript's range and the reference measure of the
closed Euclidean subdomain is finite. The integral below includes arbitrary
singular components through the zero recession slope of the density.
-/

@[expose] public section

namespace EVIPaper.Sec4

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec3
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] {q : ℝ}

/-- The manuscript's negative-power functional on a finite measure. -/
noncomputable def negPowerEnergy (q : ℝ) (μ : HKMeasure X) : ℝ :=
  -(∫ x, (measureDensity μ m x) ^ q ∂m)

theorem negPowerEnergy_nonpos (q : ℝ) (μ : HKMeasure X) : negPowerEnergy m q μ ≤ 0 :=
  neg_nonpos.mpr (integral_nonneg fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q)

/-- Every measure has an integrable moment when the reference is finite and
the exponent lies between zero and one. -/
theorem integrable_negPowerMoment (hq : 0 < q) (hq' : q < 1) (μ : HKMeasure X) :
    Integrable (fun x ↦ measureDensity μ m x ^ q) m := by
  have hm : AEStronglyMeasurable (fun x ↦ measureDensity μ m x ^ q) m :=
    ((measureDensity_measurable μ m).pow_const q).aestronglyMeasurable
  have hf := energyNegative_ne_top_of_finite_reference (isEnergyDensity_neg_rpow hq hq'.le) m μ
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal (.of_forall
    (fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q))).mpr ?_⟩
  simpa only [energyNegative, neg_neg] using hf.lt_top

/-- Hölder's lower bound in the manuscript. The total mass may include a
singular component, and either the reference or the input may be zero. -/
theorem negPowerEnergy_holder_lower (hq : 0 < q) (hq' : q < 1) (μ : HKMeasure X) :
    -(m.real univ ^ (1 - q) * μ.toFiniteMeasure.toMeasure.real univ ^ q) ≤ negPowerEnergy m q μ := by
  let ρ := μ.toFiniteMeasure.toMeasure.rnDeriv m
  have hmass : (∫⁻ x, ρ x ∂m) ≤ μ.toFiniteMeasure.toMeasure univ := by
    calc
      _ = m.withDensity ρ univ := by rw [withDensity_apply ρ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ _ := Measure.withDensity_rnDeriv_le _ _ univ
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := m) (f := ρ) (g := fun _ ↦ (1 : ℝ≥0∞))
    (Measure.measurable_rnDeriv _ _).aemeasurable aemeasurable_const hq.le (sub_nonneg.mpr hq'.le)
    (show q + (1 - q) = 1 by ring)
  have hbound : (∫⁻ x, ρ x ^ q ∂m) ≤ μ.toFiniteMeasure.toMeasure univ ^ q * m univ ^ (1 - q) := by
    calc
      _ ≤ (∫⁻ x, ρ x ∂m) ^ q * m univ ^ (1 - q) := by simpa using h
      _ ≤ _ := by gcongr
  have he : (∫ x, measureDensity μ m x ^ q ∂m) = (∫⁻ x, ρ x ^ q ∂m).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q))
      (integrable_negPowerMoment m hq hq' μ).aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [measureDensity_ae μ m] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg (measureDensity_nonneg μ m x) hq.le, hx]
  have hfin : μ.toFiniteMeasure.toMeasure univ ^ q * m univ ^ (1 - q) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (measure_ne_top _ univ))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq'.le) (measure_ne_top m univ))
  rw [negPowerEnergy, neg_le_neg_iff, he, mul_comm]
  simpa only [Measure.real, ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
    using ENNReal.toReal_mono hfin hbound

/-- Zero recession means the integral is exactly the full relaxed energy, even
on measures with a singular part. -/
theorem negPowerEnergy_eq_relaxedEnergy (hq : 0 < q) (hq' : q < 1) (μ : HKMeasure X) :
    (negPowerEnergy m q μ : EReal) =
      relaxedEnergy (negPow q) (isEnergyDensity_neg_rpow hq hq'.le) m μ
        (energyNegative_ne_top_of_finite_reference (isEnergyDensity_neg_rpow hq hq'.le) m μ) := by
  have hp : energyPositive (negPow q) m μ = 0 := by
    simp [energyPositive, negPow, ENNReal.ofReal_eq_zero.mpr
      (neg_nonpos.mpr (Real.rpow_nonneg (measureDensity_nonneg μ m _) q))]
  have hn : energyNegative (negPow q) m μ ≠ ⊤ :=
    energyNegative_ne_top_of_finite_reference (isEnergyDensity_neg_rpow hq hq'.le) m μ
  have hs : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq hq'
  unfold relaxedEnergy
  rw [hp, hs, zero_mul, add_zero, EReal.coe_ennreal_zero, zero_sub,
    ← EReal.coe_ennreal_toReal hn, negPowerEnergy, EReal.coe_neg,
    integral_eq_lintegral_of_nonneg_ae
      (.of_forall (fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q))
      (integrable_negPowerMoment m hq hq' μ).aestronglyMeasurable]
  simp [energyNegative, negPow]

/-- Scaling the mass by a nonnegative factor scales the energy by its q-th power. -/
theorem negPowerEnergy_smul (q : ℝ) (μ : HKMeasure X) (a : ℝ≥0) :
    negPowerEnergy m q ⟨a • μ.toFiniteMeasure⟩ = (a : ℝ) ^ q * negPowerEnergy m q μ := by
  have h := Measure.rnDeriv_smul_left (μ.toFiniteMeasure : Measure X) m a
  have hi := integral_congr_ae (h.mono fun x hx ↦ by
    have hd : measureDensity ⟨a • μ.toFiniteMeasure⟩ m x = (a : ℝ) * measureDensity μ m x := by
      simpa only [measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx
    exact (congrArg (fun r : ℝ ↦ r ^ q) hd).trans
      (Real.mul_rpow a.coe_nonneg (measureDensity_nonneg μ m x)))
  rw [negPowerEnergy, hi, integral_const_mul, negPowerEnergy, mul_neg]

section Radial

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The radial derivative along a probability measure is exactly twice the
exponent times its energy, including when its absolutely continuous part vanishes. -/
theorem radialDeriv_negPowerEnergy (q : ℝ) (ν : SHKMeasure X) :
    radialDeriv SHKMeasure.metricCone (fun μ ↦ (negPowerEnergy m q μ : EReal)) ν =
      ((2 * q * negPowerEnergy m q ν.toHKMeasure : ℝ) : EReal) := by
  let a := negPowerEnergy m q ν.toHKMeasure
  let f := fun r : ℝ ↦ r ^ (2 * q) * a
  have hprofile (r : ℝ) (hr : 0 < r) :
      negPowerEnergy m q (SHKMeasure.metricCone.scale r ν) = f r := by
    rw [SHKMeasure.metricCone_scale, negPowerEnergy_smul, Real.coe_toNNReal _ (sq_nonneg _)]
    simp only [f, a, ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat]
  have hd : HasDerivAt f (2 * q * a) 1 := by
    simpa [f] using (Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl one_ne_zero)).mul_const a
  have hl := (continuous_coe_real_ereal.tendsto _).comp hd.tendsto_slope_zero_right
  change Filter.liminf (radialQuot (fun r ↦ (negPowerEnergy m q (SHKMeasure.metricCone.scale r ν) : EReal)))
    (𝓝[>] 0) = _
  apply Tendsto.liminf_eq
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [radialQuot, hprofile (1 + h) (by linarith), hprofile 1 one_pos, ← EReal.coe_sub,
    ← EReal.coe_mul, smul_eq_mul, Function.comp_apply]

end Radial

/-- The endpoint rate in integral form. -/
theorem negPower_endpoint_rate_eq_min (q : ℝ) (μ ν : HKMeasure X) :
    -(2 * q * max (negPowerEnergy m q μ) (negPowerEnergy m q ν)) =
      2 * q * min (∫ x, measureDensity μ m x ^ q ∂m) (∫ x, measureDensity ν m x ^ q ∂m) := by
  simp only [negPowerEnergy, max_neg_neg, mul_neg, neg_neg]

private theorem qRange_parameters {d : ℕ} (hr : QRange d q) : 1 ≤ d ∧ 0 < q ∧ q < 1 := by
  rcases hr with ⟨rfl, hl, hu⟩ | ⟨rfl, rfl⟩
  · exact ⟨le_rfl, by linarith, by linarith⟩
  · norm_num

section Subdomain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (reference : Measure V) [reference.IsAddHaarMeasure]
  {Ω : Set V} (hΩ : IsClosed Ω) [IsFiniteMeasure (reference.comap (Subtype.val : Ω → V))]

/-- HK convexity for the actual negative-power integral on a closed subdomain
with finite induced Haar measure. -/
theorem tr_negpowers_hk_on_measures (hr : QRange (Module.finrank ℝ V) q) :
    letI := hΩ.completeSpace_coe
    StronglyGeodesicallyConvex
      (fun μ : HKMeasure Ω ↦ (negPowerEnergy (reference.comap Subtype.val) q μ : EReal)) 0 := by
  let _ := hΩ.completeSpace_coe
  obtain ⟨hd, hq, hq'⟩ := qRange_parameters hr
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq hq'.le
  have hf := lmsSufficiency_relaxedEnergy_subdomain reference hΩ hE (Or.inl inferInstance)
  simpa only [negPowerEnergy_eq_relaxedEnergy _ hq hq'] using
    hf 0 hE hd ((tr_eq_qrange hd hq hq').mpr hr)

/-- Proposition `tr:negpowers`. Along each SHK geodesic the upper endpoint
energy bound persists and the curvature is minus twice the exponent times
that upper bound. The rate is nonnegative, also for singular endpoints. -/
theorem tr_negpowers_on_measures (hr : QRange (Module.finrank ℝ V) q) :
    letI := hΩ.completeSpace_coe
    ∀ {γ : ℝ → SHKMeasure Ω}, IsGeodesic γ →
      let e := fun ν : SHKMeasure Ω ↦ negPowerEnergy (reference.comap Subtype.val) q ν.toHKMeasure
      let M := max (e (γ 0)) (e (γ 1))
      (∀ t ∈ Icc (0 : ℝ) 1, e (γ t) ≤ M) ∧ 0 ≤ -(2 * q * M) ∧
        IsLamConvexAlong (fun ν ↦ (e ν : EReal)) (-(2 * q * M)) γ := by
  let _ := hΩ.completeSpace_coe
  intro γ hγ e M
  have : Nonempty Ω := SHKMeasure.nonempty_iff.mp ⟨γ 0⟩
  let m' := reference.comap (Subtype.val : Ω → V)
  obtain ⟨_, hq, hq'⟩ := qRange_parameters hr
  have hunit (ν : SHKMeasure Ω) : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by simp
  have hls : LowerSemicontinuous (fun μ : HKMeasure Ω ↦ (negPowerEnergy m' q μ : EReal)) := by
    simpa only [negPowerEnergy_eq_relaxedEnergy m' hq hq'] using
      LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m'
        (show IsEnergyDensity (negPow q) from isEnergyDensity_neg_rpow hq hq'.le)
  obtain ⟨hb, hrate⟩ := tr_negpowers SHKMeasure.metricCone SHKMeasure.sphere.baseDiamLeHalfPi
    hq.le hls (fun _ ↦ EReal.coe_ne_bot _) (tr_negpowers_hk_on_measures reference hΩ hr)
    (fun _ ↦ EReal.coe_lt_top _) (fun _ ↦ EReal.coe_nonpos.mpr (negPowerEnergy_nonpos m' q _))
    (fun ν ↦ by rw [radialDeriv_negPowerEnergy, hunit, EReal.toReal_coe]) hγ
  have hM : M ≤ 0 := max_le (negPowerEnergy_nonpos m' q _) (negPowerEnergy_nonpos m' q _)
  refine ⟨?_, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hq.le) hM), ?_⟩
  · simpa only [hunit, EReal.toReal_coe] using hb
  · simpa only [hunit, EReal.toReal_coe] using hrate

/-- Global strong geodesic convexity on probability measures. -/
theorem tr_negpowers_shk_on_measures (hr : QRange (Module.finrank ℝ V) q) :
    letI := hΩ.completeSpace_coe
    StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦
      (negPowerEnergy (reference.comap Subtype.val) q ν.toHKMeasure : EReal)) 0 := by
  let _ := hΩ.completeSpace_coe
  intro γ hγ _ _
  obtain ⟨_, hnonneg, hrate⟩ := tr_negpowers_on_measures reference hΩ hr hγ
  exact hrate.mono hnonneg

/-- For c>0 every SHK geodesic between points of energy at most -c stays
in that sublevel and has geodesic convexity constant 2qc. -/
theorem tr_negpowers_sublevel_on_measures (hr : QRange (Module.finrank ℝ V) q) {c : ℝ} (hc : 0 < c) :
    letI := hΩ.completeSpace_coe
    ∀ {γ : ℝ → SHKMeasure Ω}, IsGeodesic γ →
      let e := fun ν : SHKMeasure Ω ↦ negPowerEnergy (reference.comap Subtype.val) q ν.toHKMeasure
      e (γ 0) ≤ -c → e (γ 1) ≤ -c →
        (∀ t ∈ Icc (0 : ℝ) 1, e (γ t) ≤ -c) ∧
          IsLamConvexAlong (fun ν ↦ (e ν : EReal)) (2 * q * c) γ ∧ 0 < 2 * q * c := by
  let _ := hΩ.completeSpace_coe
  intro γ hγ e h₀ h₁
  obtain ⟨hb, _, hrate⟩ := tr_negpowers_on_measures reference hΩ hr hγ
  have hq := (qRange_parameters hr).2.1
  have hM := max_le h₀ h₁
  refine ⟨fun t ht ↦ (hb t ht).trans hM, hrate.mono ?_, by positivity⟩
  exact (mul_le_mul_of_nonneg_left (le_neg_of_le_neg hM) (mul_nonneg zero_le_two hq.le)).trans_eq
    (mul_neg _ _)

end Subdomain

/-- The negative-power energy splits over a measurable set and its complement.
The reference is finite and both measures may have singular parts. (codex) -/
theorem negPowerEnergy_restrict_add_compl {S : Set X} (hS : MeasurableSet S)
    (hq : 0 < q) (hq' : q < 1) (μ : FiniteMeasure X) :
    negPowerEnergy m q ⟨μ.restrict S⟩ + negPowerEnergy m q ⟨μ.restrict Sᶜ⟩ =
      negPowerEnergy m q ⟨μ⟩ := by
  unfold negPowerEnergy
  rw [← neg_add, ← integral_add (integrable_negPowerMoment m hq hq' _)
    (integrable_negPowerMoment m hq hq' _)]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [measureDensity_restrict_ae ⟨μ⟩ m hS, measureDensity_restrict_ae ⟨μ⟩ m hS.compl]
    with x hx hy
  rw [hx, hy]
  by_cases h : x ∈ S <;> simp [h, Real.zero_rpow hq.ne']

/-- Energies on disjoint carriers add, including for nondensity measures.
Appendix D uses this splitting for the separated reservoir in the proof of `tr:rigidity`.
The localized endpoints are constructed in Step 3. (codex) -/
theorem negPowerEnergy_add_of_mutuallySingular (hq : 0 < q) (hq' : q < 1)
    {μ ν : FiniteMeasure X} (h : μ.toMeasure ⟂ₘ ν.toMeasure) :
    negPowerEnergy m q ⟨μ + ν⟩ = negPowerEnergy m q ⟨μ⟩ + negPowerEnergy m q ⟨ν⟩ := by
  obtain ⟨S, hS, hμ, hν⟩ := h
  have hμS : (μ + ν).restrict Sᶜ = μ := by
    apply FiniteMeasure.toMeasure_injective
    change (μ.toMeasure + ν.toMeasure).restrict Sᶜ = μ.toMeasure
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hν, add_zero]
    exact Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp hμ)
  have hνS : (μ + ν).restrict S = ν := by
    apply FiniteMeasure.toMeasure_injective
    change (μ.toMeasure + ν.toMeasure).restrict S = ν.toMeasure
    rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hμ, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem hν
  simpa only [hμS, hνS, add_comm] using
    (negPowerEnergy_restrict_add_compl m hS hq hq' (μ + ν)).symm

/-- Normalization of a positive-mass endpoint scales the energy by its mass
to the power `-q`. (codex) -/
theorem negPowerEnergy_normalize [Nonempty X] (q : ℝ) (μ : FiniteMeasure X) (hμ : μ ≠ 0) :
    negPowerEnergy m q ⟨μ.normalize.toFiniteMeasure⟩ =
      (μ.mass : ℝ) ^ (-q) * negPowerEnergy m q ⟨μ⟩ := by
  rw [μ.normalize_eq_inv_mass_smul_of_nonzero hμ, negPowerEnergy_smul m q ⟨μ⟩,
    NNReal.coe_inv, Real.inv_rpow μ.mass.coe_nonneg, Real.rpow_neg μ.mass.coe_nonneg]

/-- Energy of the normalized mixture of a unit reservoir and a disjoint moving
component, for every dilution factor including zero. (codex) -/
theorem negPowerEnergy_normalized_reservoir [Nonempty X] (hq : 0 < q) (hq' : q < 1)
    (η : ProbabilityMeasure X) (μ : FiniteMeasure X) (ε : ℝ≥0)
    (hs : η.toMeasure ⟂ₘ μ.toMeasure) :
    negPowerEnergy m q ⟨(η.toFiniteMeasure + ε • μ).normalize.toFiniteMeasure⟩ =
      (1 + (ε : ℝ) * μ.mass) ^ (-q) *
        ((ε : ℝ) ^ q * negPowerEnergy m q ⟨μ⟩ + negPowerEnergy m q ⟨η.toFiniteMeasure⟩) := by
  have hm : (η.toFiniteMeasure + ε • μ).mass = 1 + ε * μ.mass := by
    change (η.toFiniteMeasure + ε • μ) univ = _
    simp only [FiniteMeasure.coeFn_add, Pi.add_apply, ProbabilityMeasure.toFiniteMeasure_apply,
      ProbabilityMeasure.coeFn_univ, FiniteMeasure.smul_apply, smul_eq_mul, FiniteMeasure.mass]
  have hpos : (η.toFiniteMeasure + ε • μ).mass ≠ 0 := by rw [hm]; positivity
  have hdisjoint : η.toFiniteMeasure.toMeasure ⟂ₘ (ε • μ).toMeasure := (hs.symm.smul_nnreal ε).symm
  rw [negPowerEnergy_normalize m q _ ((FiniteMeasure.mass_nonzero_iff _).mp hpos), hm,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, negPowerEnergy_add_of_mutuallySingular m hq hq' hdisjoint,
    negPowerEnergy_smul m q ⟨μ⟩, add_comm (negPowerEnergy m q ⟨η.toFiniteMeasure⟩)]

end EVIPaper.Sec4

/-! codex. A negative three-slice defect precludes weak SHK convexity after
adding a stationary probability reservoir and diluting the moving measures. -/
namespace EVIPaper.Sec4.Rigidity
open EVIPaper.Sec2 EVIPaper.Sec3.RigidityDilution EVIPaper.QuadraticTest MeasureTheory Set Filter Metric Real
open scoped Topology NNReal

variable {X : Type*} [MeasurableSpace X]

private noncomputable abbrev augmented (η : ProbabilityMeasure X) (ε : ℝ≥0) (μ : FiniteMeasure X) :=
  η.toFiniteMeasure + ε • μ

private theorem augmented_mass (η : ProbabilityMeasure X) (ε : ℝ≥0) (μ : FiniteMeasure X) :
    (augmented η ε μ).mass = 1 + ε * μ.mass := by
  change (η.toFiniteMeasure + ε • μ) univ = _
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply, ProbabilityMeasure.toFiniteMeasure_apply,
    ProbabilityMeasure.coeFn_univ, FiniteMeasure.smul_apply, smul_eq_mul, FiniteMeasure.mass]

private theorem augmented_ne_zero (η : ProbabilityMeasure X) (ε : ℝ≥0) (μ : FiniteMeasure X) :
    augmented η ε μ ≠ 0 := by
  apply (FiniteMeasure.mass_nonzero_iff _).mp
  rw [augmented_mass]
  positivity

private theorem augmented_injective (η : ProbabilityMeasure X) {ε : ℝ≥0} (hε : ε ≠ 0) :
    Function.Injective (augmented η ε) := by
  intro μ ν h
  apply FiniteMeasure.eq_of_forall_apply_eq
  intro S _
  have hv := congrArg (fun u : FiniteMeasure X ↦ u S) h
  change (η.toFiniteMeasure + ε • μ) S = (η.toFiniteMeasure + ε • ν) S at hv
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul] at hv
  exact mul_left_cancel₀ hε (add_left_cancel hv)

private theorem distinct_augmented_directions [Nonempty X] (η : ProbabilityMeasure X) {ε : ℝ≥0}
    (hε : ε ≠ 0) {μ ν : FiniteMeasure X} (hd : μ ≠ ν)
    (U : Set X) (hη : η U = 1) (hμ : μ U = 0) (hν : ν U = 0) :
    (augmented η ε μ).normalize ≠ (augmented η ε ν).normalize := by
  let N := augmented η ε
  have hone (v : FiniteMeasure X) (hv : v U = 0) : N v U = 1 := by
    simp only [N, augmented, FiniteMeasure.coeFn_add, Pi.add_apply,
      ProbabilityMeasure.toFiniteMeasure_apply, FiniteMeasure.smul_apply, smul_eq_mul, hη, hv,
      mul_zero, add_zero]
  intro he
  have hu := congrArg (fun p : ProbabilityMeasure X ↦ p U) he
  change (N μ).normalize U = (N ν).normalize U at hu
  rw [FiniteMeasure.normalize_eq_of_nonzero _ (augmented_ne_zero η ε μ),
    FiniteMeasure.normalize_eq_of_nonzero _ (augmented_ne_zero η ε ν), hone μ hμ, hone ν hν,
    mul_one, mul_one, inv_inj] at hu
  apply hd (augmented_injective η hε ?_)
  calc
    N μ = (N μ).mass • (N μ).normalize.toFiniteMeasure := (N μ).self_eq_mass_smul_normalize
    _ = (N ν).mass • (N ν).normalize.toFiniteMeasure := by rw [hu, he]
    _ = N ν := (N ν).self_eq_mass_smul_normalize.symm

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The reservoir argument on actual finite measures, assuming the three local energies
have a strict defect, the squared HK distance scales linearly, and each HK geodesic
has the specified midpoint. -/
theorem tr_rigidity_reservoir (m : Measure X) [IsFiniteMeasure m] {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (η : ProbabilityMeasure X) (μ : ℝ → FiniteMeasure X) (U : Set X) (hη : η U = 1)
    (hU : ∀ s ∈ sampleTimes, μ s U = 0) (hsing : ∀ s ∈ sampleTimes, η.toMeasure ⟂ₘ (μ s).toMeasure)
    (hneg : (1/2 : ℝ) * negPowerEnergy m q ⟨μ 0⟩ + (1/2 : ℝ) * negPowerEnergy m q ⟨μ 1⟩ -
      negPowerEnergy m q ⟨μ (1/2)⟩ < 0) (D : ℝ)
    (hcost : ∀ ε : ℝ≥0, hkDistance ⟨η.toFiniteMeasure + ε • μ 0⟩ ⟨η.toFiniteMeasure + ε • μ 1⟩ ^ 2 = (ε : ℝ) * D ^ 2)
    (hmid : ∀ (ε : ℝ≥0) (γ : ℝ → HKMeasure X), IsGeodesicBetween γ
      ⟨η.toFiniteMeasure + ε • μ 0⟩ ⟨η.toFiniteMeasure + ε • μ 1⟩ → γ (1/2) = ⟨η.toFiniteMeasure + ε • μ (1/2)⟩)
    (lam : ℝ) : ¬ WeaklyGeodesicallyConvex
      (fun p : SHKMeasure X ↦ (negPowerEnergy m q p.toHKMeasure : EReal)) lam := by
  intro hw
  have h0 : (0 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have h1 : (1 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hm : (1/2 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hne : μ 0 ≠ μ 1 := by
    intro h
    let z : HKMeasure X := ⟨augmented η 1 (μ 0)⟩
    have hg : IsGeodesicBetween (fun _ ↦ z) z ⟨augmented η 1 (μ 1)⟩ :=
      ⟨isGeodesic_const z, rfl, by simp only [z, h]⟩
    have he := congrArg HKMeasure.toFiniteMeasure (hmid 1 _ hg)
    have h' : μ 0 = μ (1/2) := augmented_injective η one_ne_zero he
    rw [← h, ← h'] at hneg
    linarith
  let N (e s : ℝ) := augmented η e.toNNReal (μ s)
  let p (e s : ℝ) : SHKMeasure X := ⟨(N e s).normalize⟩
  let δ (e : ℝ) := dist (p e 0) (p e 1)
  let mass (s : ℝ) : ℝ := (μ s).mass
  let t (e : ℝ) := midpointTime (√(1 + e * mass 0)) (√(1 + e * mass 1)) (δ e)
  have hmN (e s : ℝ) (he : 0 < e) : ((N e s).mass : ℝ) = 1 + e * mass s := by
    simp only [N, augmented_mass, NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
      Real.coe_toNNReal _ he.le, mass]
  have hdir (e : ℝ) (he : 0 < e) : (N e 0).normalize ≠ (N e 1).normalize :=
    distinct_augmented_directions η (Real.toNNReal_pos.mpr he).ne' hne U hη (hU 0 h0) (hU 1 h1)
  have hδr : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < δ e ∧ δ e ≤ π / 2 := by
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    exact ⟨dist_pos.mpr (fun h ↦ hdir e he (congrArg SHKMeasure.toProbabilityMeasure h)),
      SHKMeasure.sphere.dist_le_pi_div_two _ _⟩
  have hHK : ∀ᶠ e in 𝓝[>] (0 : ℝ), (1 + e * mass 0) + (1 + e * mass 1) -
      2 * √(1 + e * mass 0) * √(1 + e * mass 1) * cos (δ e) = e * D ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    have heq := (normalized_cone_distance (N e 0) (N e 1)).trans (hcost e.toNNReal)
    simpa only [hmN _ _ he, Real.coe_toNNReal _ he.le] using heq
  obtain ⟨hδ, ht⟩ := shk_midpoint_asymptotics δ hδr hHK
  apply dilution_contradiction (b0 := negPowerEnergy m q ⟨η.toFiniteMeasure⟩)
    (m0 := mass 0) (m1 := mass 1) (mm := mass (1/2)) (lam := lam) hq' hneg t δ ht hδ
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  have hchord := weak_chord_at_common_midpoint (fun v : SHKMeasure X ↦ negPowerEnergy m q v.toHKMeasure)
    lam hw (augmented_ne_zero η e.toNNReal (μ 0)) (augmented_ne_zero η e.toNNReal (μ 1))
    (hdir e he) (hmid e.toNNReal)
  let u := midpointTime (√((N e 0).mass : ℝ)) (√((N e 1).mass : ℝ)) (δ e)
  change negPowerEnergy m q (p e (1/2)).toHKMeasure ≤
    (1 - u) * negPowerEnergy m q (p e 0).toHKMeasure + u * negPowerEnergy m q (p e 1).toHKMeasure -
      lam / 2 * u * (1 - u) * δ e ^ 2 at hchord
  dsimp only [u] at hchord
  rw [hmN _ _ he, hmN _ _ he] at hchord
  have hE (s : ℝ) (hs : s ∈ sampleTimes) : negPowerEnergy m q (p e s).toHKMeasure =
      (1 + e * mass s) ^ (-q) * (e ^ q * negPowerEnergy m q ⟨μ s⟩ +
        negPowerEnergy m q ⟨η.toFiniteMeasure⟩) := by
    change negPowerEnergy m q ⟨(η.toFiniteMeasure + e.toNNReal • μ s).normalize.toFiniteMeasure⟩ = _
    simpa only [mass, Real.coe_toNNReal _ he.le] using
      negPowerEnergy_normalized_reservoir m hq hq' η (μ s) e.toNNReal (hsing s hs)
  rw [hE _ hm, hE _ h0, hE _ h1] at hchord
  dsimp only
  dsimp only [t]
  linarith

end EVIPaper.Sec4.Rigidity

/-! codex. The integrated negative-power defect on the quadratic test measures. -/
namespace EVIPaper.Sec4.Rigidity
open EVIPaper.QuadraticTest MeasureTheory Set Filter Metric Real
open scoped Topology ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Isotropic linear test map for the radial data of Theorem `tr:rigidity`. -/
noncomputable abbrev radialTestMap (β τ : ℝ) : V →L[ℝ] V :=
  (τ * β) • ContinuousLinearMap.id ℝ V

private theorem center_fraction (α β τ s : ℝ) :
    fraction (radialTestMap β τ : V →L[ℝ] V) (α * τ) s 0 = p0 α s τ := by
  simp only [fraction, horizontal, scale_center, r0, p0, mul_assoc]

variable [FiniteDimensional ℝ V]

private theorem center_det (α β τ s : ℝ) :
    (ContinuousLinearMap.id ℝ V -
      fraction (radialTestMap β τ : V →L[ℝ] V) (α * τ) s 0 • radialTestMap β τ).det =
        h0 α β s τ ^ Module.finrank ℝ V := by
  rw [center_fraction]
  have hm : ContinuousLinearMap.id ℝ V - p0 α s τ • radialTestMap β τ =
      h0 α β s τ • ContinuousLinearMap.id ℝ V := by
    rw [radialTestMap, smul_smul, h0, mul_comm (p0 α s τ), sub_smul, one_smul]
  rw [hm]
  change LinearMap.det ((h0 α β s τ) • (LinearMap.id : V →ₗ[ℝ] V)) = _
  simp [LinearMap.det_smul]

private theorem h0_pos {α β τ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hτ : 0 < τ) (hb : τ * |β| ≤ 1 / 4) : 0 < h0 α β s τ := by
  have hp := fraction_mem (radialTestMap β τ : ℝ →L[ℝ] ℝ) (α * τ) hs 0
  rw [center_fraction] at hp
  have hle := mul_le_mul_of_nonneg_left (le_abs_self β) hτ.le
  have hprod := mul_le_mul_of_nonneg_right (hle.trans hb) hp.1
  unfold h0
  linarith [hp.2]

private noncomputable def energyIntegrand (M : V →L[ℝ] V) (q α s : ℝ) (x y : V) :=
  -(densityRatio M α 1 s x y ^ q) * jacobian M α s x y

private theorem energyIntegrand_center {α β τ s : ℝ} (q : ℝ) (x : V)
    (hs : s ∈ Icc (0 : ℝ) 1) (hτ : 0 < τ) (hb : τ * |β| ≤ 1 / 4) :
    energyIntegrand (radialTestMap β τ) q (α * τ) s x x =
      f0 (Module.finrank ℝ V) q α β s τ := by
  have hR : 0 < r0 α s τ := by
    simpa [horizontal, r0, mul_assoc] using
      horizontal_pos (radialTestMap β τ : V →L[ℝ] V) (α * τ) hs 0
  have hH := h0_pos (α := α) hs hτ hb
  let d := Module.finrank ℝ V
  have hJ : 0 < h0 α β s τ ^ d := pow_pos hH _
  have hg : growthSq (radialTestMap β τ : V →L[ℝ] V) (α * τ) s 0 = r0 α s τ ^ 2 := by
    rw [growthSq_center]; simp only [r0, mul_assoc]
  rw [energyIntegrand, densityRatio, sub_self, hg, one_mul, jacobian_center _ _ hs, center_det]
  change -((r0 α s τ ^ 2 / h0 α β s τ ^ d) ^ q) * h0 α β s τ ^ d = _
  have hpow : (r0 α s τ ^ 2) ^ q = r0 α s τ ^ (2 * q) := by
    rw [rpow_mul hR.le, rpow_two]
  have hdetpow : (h0 α β s τ ^ d) ^ (1 - q) = h0 α β s τ ^ ((d : ℝ) * (1 - q)) := by
    rw [rpow_mul hH.le, rpow_natCast]
  rw [f0, ← hdetpow, Real.div_rpow (sq_nonneg _) hJ.le, hpow, rpow_sub hJ, rpow_one]
  ring

omit [FiniteDimensional ℝ V] in
private theorem integrand_continuousAt {M : V →L[ℝ] V} {q α s : ℝ} {x : V}
    (hs : s ∈ Icc (0 : ℝ) 1) (hJ : 0 < jacobian M α s x x) (hq : 0 < q) :
    ContinuousAt (energyIntegrand M q α s x) x := by
  have hg : ContinuousAt (fun y ↦ growthSq M α s (y - x)) x :=
    ((continuous_growthSq M α s).comp (continuous_id.sub continuous_const)).continuousAt
  have hdet := (continuous_jacobian M α hs x).continuousAt (x := x)
  have hd : ContinuousAt (densityRatio M α 1 s x) x :=
    (continuousAt_const.mul hg).div hdet hJ.ne'
  exact ((hd.rpow_const (Or.inr hq.le)).neg).mul hdet

variable [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
private theorem agrees_negPower (m : Measure V) [m.IsAddHaarMeasure] (Ω : Set V)
    [IsFiniteMeasure (m.comap (Subtype.val : Ω → V))] (q : ℝ) :
    CalibratedGraph.AgreesOnInteriorDensities m Ω (Ioi 0)
      (fun u ↦ (-(u ^ q) : ℝ)) (fun μ ↦ (negPowerEnergy (m.comap Subtype.val) q μ : EReal)) := by
  intro Γ ρ _ _ hρ hρ0 _ _ _ _ _ _ hΓ
  change (↑(- ∫ y, measureDensity Γ (m.comap Subtype.val) y ^ q ∂(m.comap Subtype.val)) : EReal) =
    ↑(∫ y, ((↑(-(ρ y ^ q)) : EReal).toReal) ∂(m.comap Subtype.val))
  simp only [EReal.toReal_coe, integral_neg]
  congr 2
  apply integral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity (m.comap (Subtype.val : Ω → V)) hρ.ennreal_ofReal] with y hy
  simp only [measureDensity, hΓ, hy, ENNReal.toReal_ofReal (hρ0 y)]

omit [BorelSpace V] in
private theorem slice_energy (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    [IsFiniteMeasure (m.comap (Subtype.val : Ω → V))]
    {M : V →L[ℝ] V} {q α s r : ℝ} {x : V} {Γ : HKMeasure Ω} (hq : 0 < q)
    (h : SlicePropertiesOn m Ω M α 1 s x r (Ioi 0) Γ) :
    IntegrableOn (energyIntegrand M q α s x) (closedBall x r) m ∧
      negPowerEnergy (m.comap Subtype.val) q Γ =
        ∫ y in closedBall x r, energyIntegrand M q α s x y ∂m := by
  let e (u : ℝ) : ℝ := -(u ^ q)
  have hc : Continuous e := (Real.continuous_rpow_const hq.le).neg
  have hlocal := CalibratedGraph.locallyBoundedOn_of_continuousOn (hc.continuousOn (s := Ioi 0))
  obtain ⟨_, _, hint, _, he⟩ := h.energy (fun u ↦ (e u : EReal))
    (fun μ ↦ (negPowerEnergy (m.comap Subtype.val) q μ : EReal))
    (by simp [e, Real.zero_rpow hq.ne']) (fun _ _ ↦ by simp)
    (by simpa using hc.continuousOn.domRestrict.measurable)
    (by simpa using hlocal) (agrees_negPower m Ω q)
  constructor
  · change IntegrableOn (fun y ↦ -(densityRatio M α 1 s x y ^ q) * jacobian M α s x y)
      (closedBall x r) m
    simpa only [e, EReal.toReal_coe] using hint
  · simpa only [energyIntegrand, e, EReal.toReal_coe] using congrArg EReal.toReal he

/-- The strictly negative center test persists after integrating the energies of the
three actual quadratic test measures over every sufficiently small closed ball. -/
theorem tr_rigidity_integrated_defect (m : Measure V) [m.IsAddHaarMeasure] (Ω : Set V)
    [IsFiniteMeasure (m.comap (Subtype.val : Ω → V))] (x : V)
    {q α β τ r₀ : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hb : τ * |β| ≤ 1 / 4)
    (hneg : F0 (Module.finrank ℝ V) q α β τ < 0) (hr₀ : 0 < r₀)
    (hslice : ∀ r ∈ Ioc 0 r₀, ∀ s ∈ sampleTimes,
      SlicePropertiesOn m Ω (radialTestMap β τ) (α * τ) 1 s x r (Ioi 0)
        (graphMeasure m Ω (radialTestMap β τ) (α * τ) 1 s x r)) :
    ∃ r₁ ∈ Ioc 0 r₀, ∀ r ∈ Ioc 0 r₁,
      let A := fun s ↦ negPowerEnergy (m.comap Subtype.val) q
        (graphMeasure m Ω (radialTestMap β τ) (α * τ) 1 s x r)
      (1 / 2 : ℝ) * A 0 + (1 / 2 : ℝ) * A 1 - A (1 / 2) < 0 := by
  let M := (radialTestMap β τ : V →L[ℝ] V)
  let f := fun s ↦ energyIntegrand M q (α * τ) s x
  let F := fun y ↦ (1 / 2 : ℝ) * f 0 y + (1 / 2 : ℝ) * f 1 y - f (1 / 2) y
  have hc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ContinuousAt (f s) x := by
    apply integrand_continuousAt hs _ hq
    rw [jacobian_center _ _ hs, center_det]
    exact pow_pos (h0_pos hs hτ hb) _
  have hcF : ContinuousAt F x :=
    ((continuousAt_const.mul (hc 0 (by constructor <;> norm_num))).add
      (continuousAt_const.mul (hc 1 (by constructor <;> norm_num)))).sub
      (hc (1 / 2) (by constructor <;> norm_num))
  have hval : F x = F0 (Module.finrank ℝ V) q α β τ := by
    dsimp only [F, f, M, F0]
    rw [energyIntegrand_center _ _ (by constructor <;> norm_num) hτ hb,
      energyIntegrand_center _ _ (by constructor <;> norm_num) hτ hb,
      energyIntegrand_center _ _ (by constructor <;> norm_num) hτ hb]
  have hFx : F x < 0 := hval ▸ hneg
  obtain ⟨r₁, hr₁, hsmall⟩ := exists_small_closedBall_integral_neg m hcF hFx hr₀
  refine ⟨r₁, hr₁, ?_⟩
  intro r hr
  have hr' : r ∈ Ioc 0 r₀ := ⟨hr.1, hr.2.trans hr₁.2⟩
  have he (s : ℝ) (hs : s ∈ sampleTimes) := slice_energy m hq (hslice r hr' s hs)
  obtain ⟨hi0, he0⟩ := he 0 (by simp [sampleTimes])
  obtain ⟨hi1, he1⟩ := he 1 (by simp [sampleTimes])
  obtain ⟨him, hem⟩ := he (1/2) (by simp [sampleTimes])
  change IntegrableOn (f 0) (closedBall x r) m at hi0
  change IntegrableOn (f 1) (closedBall x r) m at hi1
  change IntegrableOn (f (1/2)) (closedBall x r) m at him
  have hi := (hi0.const_mul (1 / 2 : ℝ)).add (hi1.const_mul (1 / 2 : ℝ))
  have hI := hsmall r hr (show IntegrableOn F (closedBall x r) m from hi.sub him)
  dsimp only
  rw [he0, he1, hem]
  change (1/2 : ℝ) * (∫ y in closedBall x r, f 0 y ∂m) +
    (1/2 : ℝ) * (∫ y in closedBall x r, f 1 y ∂m) - (∫ y in closedBall x r, f (1/2) y ∂m) < 0
  change (∫ y in closedBall x r,
    ((1 / 2 : ℝ) * f 0 y + (1 / 2 : ℝ) * f 1 y) - f (1 / 2) y ∂m) < 0 at hI
  rw [integral_sub (f := fun y ↦ (1 / 2 : ℝ) * f 0 y + (1 / 2 : ℝ) * f 1 y)
      (g := f (1 / 2)) hi him,
    integral_add (f := fun y ↦ (1 / 2 : ℝ) * f 0 y) (g := fun y ↦ (1 / 2 : ℝ) * f 1 y)
      (hi0.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul] at hI
  exact hI

open EVIPaper.Sec2 EVIPaper.Sec3
open scoped NNReal

/-- The necessity implication of Theorem `tr:rigidity` on actual SHK measures. A Dirac
probability in the separated interior ball supplies the stationary reservoir. -/
theorem tr_rigidity_not_weak_on_measures (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hopen : (interior K).Nonempty)
    (hdiam : π / 2 < diam K) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hout : ¬ QRange (Module.finrank ℝ V) q) (lam : ℝ) :
    letI := hK.isClosed.completeSpace_coe
    letI := finiteMeasure_comap_compact m hK
    ¬ WeaklyGeodesicallyConvex
      (fun p : SHKMeasure K ↦ (negPowerEnergy (m.comap Subtype.val) q p.toHKMeasure : EReal)) lam := by
  classical
  let _ := hK.isClosed.completeSpace_coe
  let _ := finiteMeasure_comap_compact m hK
  obtain ⟨x, y, rStar, α, β, τ, hrStar, hrπ, hx, hy, hsep, hτ, hb, _, _, hneg⟩ :=
    tr_rigidity_radial_data hconv hopen hdiam hq hq' hout
  let M : V →L[ℝ] V := radialTestMap β τ
  have hsymm : M.toLinearMap.IsSymmetric :=
    LinearMap.IsSymmetric.smul (c := τ * β) (by simp) LinearMap.IsSymmetric.id
  have hM : ‖M‖ ≤ 1 / 4 := by
    rw [show ‖M‖ = |τ * β| * ‖ContinuousLinearMap.id ℝ V‖ from norm_smul _ _,
      abs_mul, abs_of_pos hτ]
    exact (mul_le_of_le_one_right (mul_nonneg hτ.le (abs_nonneg _))
      ContinuousLinearMap.norm_id_le).trans hb
  have hdet (s : ℝ) (hs : s ∈ sampleTimes) :
      0 < (ContinuousLinearMap.id ℝ V - fraction M (α * τ) s 0 • M).det := by
    rw [show (ContinuousLinearMap.id ℝ V - fraction M (α * τ) s 0 • M).det =
      h0 α β s τ ^ Module.finrank ℝ V from center_det α β τ s]
    exact pow_pos (h0_pos (sampleTimes_mem_unit hs) hτ hb) _
  obtain ⟨r₀, _, hr₀, _, _, _, hengine⟩ := nc_engine_openBand m hK.isClosed x rStar hrStar
    (by linarith [Real.pi_pos]) hx M hsymm hM (α * τ) 1 zero_lt_one (Ioi 0) isOpen_Ioi
    Ioi_subset_Ici_self hdet (by
      intro s hs
      have hg := growthSq_pos M (α * τ) (sampleTimes_mem_unit hs) 0
      rw [growthSq_center] at hg
      exact div_pos (mul_pos zero_lt_one hg) (hdet s hs))
  obtain ⟨r, hr, hdef⟩ := tr_rigidity_integrated_defect m K x hq hτ hb hneg hr₀
    (fun r hr ↦ (hengine r hr).2.1)
  obtain ⟨houter, hslice, hgraph⟩ := hengine r hr
  let o : K := ⟨y, interior_subset (hy (mem_ball_self hrStar))⟩
  let : Nonempty K := ⟨o⟩
  let η : ProbabilityMeasure K := diracProba o
  let μ (s : ℝ) := (graphMeasure m K M (α * τ) 1 s x r).toFiniteMeasure
  have hηae : ∀ᵐ z ∂η.toMeasure, z ∈ ({o} : Set K) := by
    change ∀ᵐ z ∂Measure.dirac o, z ∈ ({o} : Set K)
    simp
  have hfar (p : V) (hp : p ∈ ball x (2 * rStar)) (z : K) (hz : z ∈ ({o} : Set K)) :
      π / 2 ≤ dist p (z : V) := by
    obtain rfl : z = o := hz
    exact (hsep p hp y (mem_ball_self hrStar)).le
  have hzero (s : ℝ) (hs : s ∈ sampleTimes) : (μ s).toMeasure {o} = 0 := by
    have sl := hslice s hs
    have hout' : y ∉ transport M (α * τ) s x '' closedBall x r := by
      intro hmem
      have := hsep y (houter (sl.image_subset hmem)) y (mem_ball_self hrStar)
      rw [dist_self] at this
      linarith [Real.pi_pos]
    change (graphMeasure m K M (α * τ) 1 s x r).toFiniteMeasure.toMeasure {o} = 0
    rw [sl.measure_eq, withDensity_apply _ (measurableSet_singleton o), lintegral_singleton]
    change ENNReal.ofReal (sliceDensity M (α * τ) 1 s x r y) * _ = 0
    rw [sl.density_off y hout', ENNReal.ofReal_zero, zero_mul]
  have hgraphs (ε : ℝ≥0) := (hgraph o η.toFiniteMeasure ε {o}
    (measurableSet_singleton o) hηae hfar).1
  let Γ := graphWithReservoir m K M (α * τ) 1 x r η.toFiniteMeasure
  let D := hkDistance (Γ 1 0) (Γ 1 1)
  apply tr_rigidity_reservoir (D := D) (m.comap Subtype.val) hq hq' η μ {o}
  · apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact Measure.dirac_apply_of_mem (mem_singleton o)
  · intro s hs
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact hzero s hs
  · intro s hs
    exact ⟨{o}ᶜ, (measurableSet_singleton o).compl, by simp [η, diracProba],
      by simpa only [compl_compl] using hzero s hs⟩
  · exact hdef r ⟨hr.1, le_rfl⟩
  · intro ε
    have h := (hgraphs ε).2.2.1
    have hone := (hgraphs 1).2.2.1
    change hkDistance (Γ ε 0) (Γ ε 1) ^ 2 = (ε : ℝ) * hkDistance (Γ 1 0) (Γ 1 1) ^ 2
    rw [h, hone]
    simp
  · exact fun ε ↦ (hgraphs ε).2.2.2.2.2

/-- The three equivalent statements of Theorem `tr:rigidity` for finite Borel measures,
under the compact convex body, diameter and exponent hypotheses of the paper. -/
theorem tr_rigidity_on_measures (m : Measure V) [m.IsAddHaarMeasure] {K : Set V}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hopen : (interior K).Nonempty)
    (hdiam : π / 2 < diam K) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    letI := hK.isClosed.completeSpace_coe
    letI := finiteMeasure_comap_compact m hK
    let E := fun p : SHKMeasure K ↦ (negPowerEnergy (m.comap Subtype.val) q p.toHKMeasure : EReal)
    List.TFAE [∃ lam, WeaklyGeodesicallyConvex E lam,
      StronglyGeodesicallyConvex E 0, QRange (Module.finrank ℝ V) q] := by
  let _ := hK.isClosed.completeSpace_coe
  let _ := finiteMeasure_comap_compact m hK
  let : GeodesicSpace (SHKMeasure K) := shk_geodesicSpace_closed_convex hK.isClosed hconv
  dsimp only
  tfae_have 1 → 3 := by
    rintro ⟨lam, hw⟩
    by_contra hout
    exact tr_rigidity_not_weak_on_measures m hK hconv hopen hdiam hq hq' hout lam hw
  tfae_have 3 → 2 := tr_negpowers_shk_on_measures m hK.isClosed
  tfae_have 2 → 1 := fun h ↦ ⟨0, prelim_rem_convexity_i_strong_weak h⟩
  tfae_finish

end EVIPaper.Sec4.Rigidity
