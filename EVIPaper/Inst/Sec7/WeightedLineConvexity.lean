module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.DistributionalLineWeight
public import EVIPaper.Found.R.SubdomainEnergy
public import EVIPaper.Inst.Sec3.RadialEnergy
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
public import EVIPaper.Inst.Sec6.InfiniteVolumeObstruction
import Mathlib.Tactic

/-!
# Convexity of negative powers for weighted measures on the real line

The admissible smooth weights and the densities exp(−a|x|) give strong HK
and SHK convexity. The result transfers to closed intervals and spherical
energy sublevels.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec6.InfiniteVolume
open scoped ENNReal NNReal ContDiff

section Weighted1DConvexity

/-- `[on actual measures]` The weighted reference measure `γ = w · Leb` on `ℝ`. -/
def weightMeasure (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (w x))

/-- An integrable positive weight defines a finite reference measure. -/
theorem weightMeasure_isFinite {w : ℝ → ℝ} (hw_pos : ∀ x, 0 < w x)
    (hw_int : Integrable w volume) : IsFiniteMeasure (weightMeasure w) := by
  refine ⟨?_⟩
  rw [weightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun x ↦ (hw_pos x).le)]
  exact ENNReal.ofReal_lt_top

/-- A continuous positive weight gives positive mass to each nonempty open set. -/
theorem weightMeasure_isOpenPos {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) : (weightMeasure w).IsOpenPosMeasure := by
  refine ⟨fun U hU hUne hzero ↦ ?_⟩
  rw [weightMeasure, withDensity_apply _ hU.measurableSet] at hzero
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (w x)) :=
    hw_cont.measurable.ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  have hvol : volume U = 0 := by
    have hzero_on : ∀ᵐ x ∂volume.restrict U, False := by
      filter_upwards [hae] with x hx
      exact (ENNReal.ofReal_pos.mpr (hw_pos x)).ne' hx
    simpa using hzero_on
  exact hU.measure_ne_zero volume hUne hvol

private theorem volume_ac_weightMeasure {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) : volume ≪ weightMeasure w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [weightMeasure, withDensity_apply _ hs] at hzero
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (w x)) :=
    hw_cont.measurable.ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  have hzero_on : ∀ᵐ x ∂volume.restrict s, False := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_pos.mpr (hw_pos x)).ne' hx
  simpa using hzero_on

private theorem weightMeasure_ac_volume {w : ℝ → ℝ} : weightMeasure w ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- Exact Lebesgue decomposition equivalence between `weightMeasure w` and `volume`. -/
private theorem weightMeasure_density_and_singular {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume) (μ : HKMeasure ℝ) :
    haveI := weightMeasure_isFinite hw_pos hw_int
    let γ := weightMeasure w
    (μ.toFiniteMeasure.toMeasure.singularPart γ = μ.toFiniteMeasure.toMeasure.singularPart volume) ∧
      (∀ᵐ x ∂volume, measureDensity μ γ x = measureDensity μ volume x / w x) ∧
      (∀ᵐ x ∂γ, measureDensity μ γ x = measureDensity μ volume x / w x) := by
  have : IsFiniteMeasure (weightMeasure w) := weightMeasure_isFinite hw_pos hw_int
  let γ := weightMeasure w
  let ν := μ.toFiniteMeasure.toMeasure
  have hvol_ac : volume ≪ γ := volume_ac_weightMeasure hw_cont hw_pos
  have hγ_ac : γ ≪ volume := weightMeasure_ac_volume
  have hsing_vol : ν.singularPart γ ⟂ₘ volume :=
    (Measure.mutuallySingular_singularPart ν γ).mono_ac Measure.AbsolutelyContinuous.rfl hvol_ac
  have hac_vol : (μ.acPart γ).toFiniteMeasure.toMeasure ≪ volume :=
    (withDensity_absolutelyContinuous γ _).trans hγ_ac
  have hdecomp : ν = (μ.acPart γ).toFiniteMeasure.toMeasure + (μ.singularPart γ).toFiniteMeasure.toMeasure := by
    simpa [HKMeasure.acPart, HKMeasure.singularPart, add_comm] using (ν.rnDeriv_add_singularPart γ).symm
  have hparts := HKMeasure.eq_lebesgueParts_of_add μ (μ.acPart γ) (μ.singularPart γ) volume
    hdecomp hac_vol hsing_vol
  have hsing_eq : ν.singularPart γ = ν.singularPart volume :=
    congrArg (fun z : HKMeasure ℝ ↦ (z.toFiniteMeasure : Measure ℝ)) hparts.2
  have hac_eq : volume.withDensity ((fun x ↦ ENNReal.ofReal (w x)) * ν.rnDeriv γ) =
      volume.withDensity (ν.rnDeriv volume) := by
    have h1 : γ.withDensity (ν.rnDeriv γ) = volume.withDensity (ν.rnDeriv volume) :=
      congrArg (fun z : HKMeasure ℝ ↦ (z.toFiniteMeasure : Measure ℝ)) hparts.1
    rw [← h1]
    dsimp only [γ, weightMeasure]
    exact withDensity_mul volume hw_cont.measurable.ennreal_ofReal
      (Measure.measurable_rnDeriv ν _)
  have hrn_eq : ((fun x ↦ ENNReal.ofReal (w x)) * ν.rnDeriv γ) =ᵐ[volume] ν.rnDeriv volume := by
    have h1 := Measure.rnDeriv_withDensity volume
      (hw_cont.measurable.ennreal_ofReal.mul (Measure.measurable_rnDeriv ν γ))
    have h2 := Measure.rnDeriv_withDensity volume (Measure.measurable_rnDeriv ν volume)
    rw [hac_eq] at h1
    exact h1.symm.trans h2
  have hdens_vol : ∀ᵐ x ∂volume, measureDensity μ γ x = measureDensity μ volume x / w x := by
    filter_upwards [hrn_eq] with x hx
    have hreal : (ENNReal.ofReal (w x) * ν.rnDeriv γ x).toReal = (ν.rnDeriv volume x).toReal :=
      congrArg ENNReal.toReal hx
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw_pos x).le] at hreal
    change (ν.rnDeriv γ x).toReal = (ν.rnDeriv volume x).toReal / w x
    exact eq_div_of_mul_eq (hw_pos x).ne' (by linarith)
  exact ⟨hsing_eq, hdens_vol, hγ_ac.ae_le hdens_vol⟩

/-- Exact formula for `negPowerEnergy (weightMeasure w) q μ` as a Lebesgue integral. -/
private theorem negPowerEnergy_weightMeasure_eq_volume {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume)
    (μ : HKMeasure ℝ) :
    haveI := weightMeasure_isFinite hw_pos hw_int
    negPowerEnergy (weightMeasure w) q μ =
      -(∫ x : ℝ, measureDensity μ volume x ^ q * w x ^ (1 - q) ∂volume) := by
  have : IsFiniteMeasure (weightMeasure w) := weightMeasure_isFinite hw_pos hw_int
  let γ := weightMeasure w
  obtain ⟨_, hdens_vol, _⟩ := weightMeasure_density_and_singular hw_cont hw_pos hw_int μ
  unfold negPowerEnergy
  congr 1
  have hint_γ : Integrable (fun x ↦ measureDensity μ γ x ^ q) γ :=
    integrable_negPowerMoment γ hq0 hq1 μ
  have h1 : ∫ x, measureDensity μ γ x ^ q ∂γ =
      ∫ x, w x * measureDensity μ γ x ^ q ∂volume := by
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (w x)) :=
      hw_cont.measurable.ennreal_ofReal
    have hnn_w : ∀ x, 0 ≤ w x := fun x ↦ (hw_pos x).le
    have hnn_d : ∀ x, 0 ≤ measureDensity μ γ x ^ q :=
      fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ γ x) q
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn_d) hint_γ.aestronglyMeasurable]
    have hlint : ∫⁻ x, ENNReal.ofReal (measureDensity μ γ x ^ q) ∂γ =
        ∫⁻ x, ENNReal.ofReal (w x * measureDensity μ γ x ^ q) ∂volume := by
      change ∫⁻ x, ENNReal.ofReal (measureDensity μ γ x ^ q) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (w x)) = _
      rw [lintegral_withDensity_eq_lintegral_mul volume hmeas
        ((measureDensity_measurable μ γ).pow_const q).ennreal_ofReal]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (hnn_w x)).symm
    rw [hlint]
    have hfin : ∫⁻ x, ENNReal.ofReal (w x * measureDensity μ γ x ^ q) ∂volume < ⊤ := by
      rw [← hlint]
      have := hint_γ.hasFiniteIntegral
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn_d)] at this
    have hint_vol : Integrable (fun x ↦ w x * measureDensity μ γ x ^ q) volume :=
      ⟨(hw_cont.measurable.mul ((measureDensity_measurable μ γ).pow_const q)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ mul_nonneg (hnn_w x) (hnn_d x))).mpr hfin⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ mul_nonneg (hnn_w x) (hnn_d x)) hint_vol.aestronglyMeasurable]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hdens_vol] with x hx
  rw [hx, Real.div_rpow (measureDensity_nonneg μ volume x) (hw_pos x).le]
  have hwq : w x / w x ^ q = w x ^ (1 - q) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (w x)]
    exact (Real.rpow_sub (hw_pos x) 1 q).symm
  calc
    w x * (measureDensity μ volume x ^ q / w x ^ q)
        = measureDensity μ volume x ^ q * (w x / w x ^ q) := by ring
    _ = measureDensity μ volume x ^ q * w x ^ (1 - q) := by rw [hwq]

/-- `[on actual measures]` **E6 Theorem 2.1(1) (Strong geodesic `0`-convexity on `(HKMeasure ℝ, HK)`
for every `AdmissibleWeight1D q w`).**
For every `q ∈ (1/3, 1/2]` and every `w` satisfying `AdmissibleWeight1D q w`, the weighted
negative-power functional `negPowerEnergy (weightMeasure w) q` (equivalently
`weightedNegPowerEnergyHK hq0 hq1 (weightMeasure w)`) is strongly geodesically `0`-convex on
`(HKMeasure ℝ, HK)`. -/
theorem weightedNegPower_stronglyGeodesicallyConvex_hk {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    {w : ℝ → ℝ} (hw : AdmissibleWeight1D q w) :
    haveI := weightMeasure_isFinite hw.pos hw.integrable
    StronglyGeodesicallyConvex
      (fun μ : HKMeasure ℝ ↦ (negPowerEnergy (weightMeasure w) q μ : EReal)) 0 := by
  have : IsFiniteMeasure (weightMeasure w) := weightMeasure_isFinite hw.pos hw.integrable
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hsl : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq0 hq1
  let γ_ref : Measure ℝ := weightMeasure w
  have hw_cont : Continuous w := hw.contDiff.continuous
  have hvol_ac : volume ≪ γ_ref := volume_ac_weightMeasure hw_cont hw.pos
  have hγ_ac : γ_ref ≪ volume := weightMeasure_ac_volume
  apply Sec2.prelim_rem_convexity_i_endpoint_iff.mpr
  intro μ_geod hgeod _ _ s hsI
  rcases hsI.1.eq_or_lt with rfl | hs
  · simp
  rcases hsI.2.eq_or_lt with rfl | hs'
  · simp
  simp only [zero_div, zero_mul, sub_zero]
  have hEq (z : HKMeasure ℝ) : (negPowerEnergy γ_ref q z : EReal) =
      relaxedEnergy (negPow q) hE γ_ref z
        (energyNegative_ne_top_of_finite_reference hE γ_ref z) :=
    negPowerEnergy_eq_relaxedEnergy γ_ref hq0 hq1 z
  rw [hEq (μ_geod s), hEq (μ_geod 0), hEq (μ_geod 1)]
  obtain ⟨f, g_dual, hpair, _, _⟩ := LogEntropyTransport.exists_tightOptimalDualPair
    (μ_geod 0).toFiniteMeasure (μ_geod 1).toFiniteMeasure zero_lt_one
  let u := fun x : ℝ ↦ dualSourcePotential 1 (f x)
  let v := fun x : ℝ ↦ dualTargetPotential 1 (g_dual x)
  have hu : ∀ z : ℝ, ((-1 / 2 : ℝ) : EReal) ≤ u z :=
    fun z ↦ LogEntropyTransport.half_floor_le_dualSourcePotential_one (f z)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((LogEntropyTransport.log_tight_iff_hopfLax_tight f g_dual).mp
      ⟨hpair.target_tight, hpair.source_tight⟩).1.le
  have hls : LowerSemicontinuous u :=
    LogEntropyTransport.lowerSemicontinuous_dualSourcePotential_one hpair.semicontinuous.1
  have hus : UpperSemicontinuous v :=
    LogEntropyTransport.upperSemicontinuous_dualTargetPotential_one hpair.semicontinuous.2
  let A := fun i x ↦ (hkSpecificEnergy (negPow q) γ_ref (μ_geod i) x).toReal
  let P := fun i x ↦ hopfLaxCharacteristicGrowth s i u x ^ 2 *
    A i (hopfLaxCharacteristicMap s i u x)
  have hfin_lt (i : ℝ) : relaxedEnergy (negPow q) hE γ_ref (μ_geod i)
      (energyNegative_ne_top_of_finite_reference hE γ_ref (μ_geod i)) ≠ ⊤ := by
    rw [← hEq]; exact EReal.coe_ne_top _
  obtain ⟨hfin₀, hI₀, he₀⟩ := hkSpecificEnergy_integral_of_finite hE γ_ref (μ_geod 0) _ (hfin_lt 0)
  obtain ⟨hfin₁, hI₁, he₁⟩ := hkSpecificEnergy_integral_of_finite hE γ_ref (μ_geod 1) _ (hfin_lt 1)
  have changeVars (i : ℝ) (hi : i ∈ Icc (0 : ℝ) 1)
      (hA : Integrable (A i) (μ_geod i).toFiniteMeasure.toMeasure) :
      Integrable (P i) (μ_geod s).toFiniteMeasure.toMeasure ∧
      ∫ x, P i x ∂(μ_geod s).toFiniteMeasure.toMeasure =
        ∫ y, A i y ∂(μ_geod i).toFiniteMeasure.toMeasure :=
    hpair.integral_characteristic_growth hgeod hs hs' hi hA
  obtain ⟨hP₀, hp₀⟩ := changeVars 0 (left_mem_Icc.mpr zero_le_one) hI₀
  obtain ⟨hP₁, hp₁⟩ := changeVars 1 (right_mem_Icc.mpr zero_le_one) hI₁
  -- Pointwise bound `hkSpecificEnergy (negPow q) γ_ref (μ_geod s) x ≤ (1 - s) P 0 x + s P 1 x`
  -- proved separately on the Lebesgue-AC and singular parts of `μ_geod s`.
  have hpoint : ∀ᵐ x ∂(μ_geod s).toFiniteMeasure.toMeasure,
      hkSpecificEnergy (negPow q) γ_ref (μ_geod s) x ≤
        (((1 - s) * P 0 x + s * P 1 x : ℝ) : EReal) := by
    -- Helper: pullback of `μ_geod i` carrier and density equivalence along characteristics
    have hpull_end (i : ℝ) (hi : i ∈ Icc (0 : ℝ) 1) :
        ∀ᵐ x ∂(μ_geod s).toFiniteMeasure.toMeasure,
          0 < hopfLaxCharacteristicGrowth s i u x →
            let y := hopfLaxCharacteristicMap s i u x
            (y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref ∧
              measureDensity (μ_geod i) γ_ref y = measureDensity (μ_geod i) volume y / w y) ∧
            (y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref) := by
      have hGood_i : ∀ᵐ y ∂(μ_geod i).toFiniteMeasure.toMeasure,
          (y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
            y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref ∧
            measureDensity (μ_geod i) γ_ref y = measureDensity (μ_geod i) volume y / w y) ∧
          (y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
            y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref) := by
        obtain ⟨hsing_i, hdens_i, _⟩ :=
          weightMeasure_density_and_singular hw_cont hw.pos hw.integrable (μ_geod i)
        have hcar_γ_vol : ∀ᵐ y ∂volume, y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref := by
          have h0 : γ_ref (LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref)ᶜ = 0 :=
            (Measure.mutuallySingular_singularPart _ _).measure_compl_nullSet
          exact ae_iff.mpr (hvol_ac h0)
        have hcar_vol : ∀ᵐ y ∂volume, y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume :=
          LSC.ae_mem_carrier _ _
        have h_ac : ∀ᵐ y ∂volume.withDensity ((μ_geod i).toFiniteMeasure.toMeasure.rnDeriv volume),
            (y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref ∧
              measureDensity (μ_geod i) γ_ref y = measureDensity (μ_geod i) volume y / w y) ∧
            (y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref) := by
          filter_upwards [(withDensity_absolutelyContinuous volume _).ae_le hcar_γ_vol,
            (withDensity_absolutelyContinuous volume _).ae_le hdens_i,
            (withDensity_absolutelyContinuous volume _).ae_le hcar_vol] with y hyγ hyd hyvol
          exact ⟨fun _ ↦ ⟨hyγ, hyd⟩, fun hnot ↦ (hnot hyvol).elim⟩
        have h_sing : ∀ᵐ y ∂(μ_geod i).toFiniteMeasure.toMeasure.singularPart volume,
            (y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref ∧
              measureDensity (μ_geod i) γ_ref y = measureDensity (μ_geod i) volume y / w y) ∧
            (y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref) := by
          have hnot_γ : ∀ᵐ y ∂(μ_geod i).toFiniteMeasure.toMeasure.singularPart volume,
              y ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref := by
            rw [← hsing_i]
            exact LSC.ae_notMem_carrier _ _
          filter_upwards [LSC.ae_notMem_carrier (μ_geod i).toFiniteMeasure.toMeasure volume,
            hnot_γ] with y hnv hng
          exact ⟨fun hv ↦ (hnv hv).elim, fun _ ↦ hng⟩
        exact ((ae_add_measure_iff).mpr ⟨h_ac, h_sing⟩).filter_mono
          (by rw [Measure.rnDeriv_add_singularPart])
      have hback := transportGrowthMeasure_ae_pullback
        (measurable_hopfLaxCharacteristicMap hs hs' hu i)
        (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu i)
        (hpair.characteristic_monge hgeod hs hs' hi).weightedImage hGood_i
      exact hback.mono fun x hx hqx ↦ hx (Real.toNNReal_pos.mpr hqx).ne'
    have h₀I : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have h₁I : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    obtain ⟨hsing_s, hdens_s, _⟩ :=
      weightMeasure_density_and_singular hw_cont hw.pos hw.integrable (μ_geod s)
    -- Split `μ_geod s = ac_Leb + sing_Leb`
    refine ((ae_add_measure_iff).mpr ⟨?_, ?_⟩).filter_mono
      (by rw [Measure.rnDeriv_add_singularPart ((μ_geod s).toFiniteMeasure : Measure ℝ) volume])
    · -- AC part of `μ_geod s`
      let c_rn := (μ_geod s).toFiniteMeasure.toMeasure.rnDeriv volume
      have hac_le : volume.withDensity c_rn ≤ (μ_geod s).toFiniteMeasure.toMeasure :=
        Measure.withDensity_rnDeriv_le _ _
      have hvol_to_ac := (withDensity_absolutelyContinuous volume c_rn).ae_le
      have hC := (hpair.ae_mem_hopfLaxContactSet hgeod (r := s) ⟨hs.le, hs'.le⟩).filter_mono
        (ae_mono hac_le)
      have hG := hpair.characteristic_acSource_concentrated hgeod volume hs hs'
      have hZ : ∀ᵐ x ∂volume, x ∈ hopfLaxZeroGradientSet s u v →
          ∀ r ∈ Ioo (0 : ℝ) 1, hopfLaxCharacteristicJacobian s r u v x = 1 :=
        (ae_restrict_iff' (measurableSet_hopfLaxZeroGradientSet hs hs' hu huv)).mp
          ((ae_hopfLaxStaticDensity volume hs hs' hu huv).mono fun _ hx ↦ hx.2.1)
      have hcar_s : ∀ᵐ x ∂volume, x ∈ LSC.carrier (μ_geod s).toFiniteMeasure.toMeasure γ_ref := by
        have h0 : γ_ref (LSC.carrier (μ_geod s).toFiniteMeasure.toMeasure γ_ref)ᶜ = 0 :=
          (Measure.mutuallySingular_singularPart _ _).measure_compl_nullSet
        exact ae_iff.mpr (hvol_ac h0)
      filter_upwards [hC, hG, hvol_to_ac hZ, hvol_to_ac hdens_s, hvol_to_ac hcar_s,
        hvol_to_ac (hpair.characteristic_endpoint_specificEnergy hgeod volume hs hs' h₀I hE),
        hvol_to_ac (hpair.characteristic_endpoint_specificEnergy hgeod volume hs hs' h₁I hE),
        (hpull_end 0 h₀I).filter_mono (ae_mono hac_le),
        (hpull_end 1 h₁I).filter_mono (ae_mono hac_le)] with
        x hCx hgood hZx hds hcars hEnd0 hEnd1 hPull0 hPull1
      obtain ⟨hGx, hcx_lt⟩ := hgood
      set c_val : ℝ := (c_rn x).toReal
      have hc_pos : 0 < c_val := ENNReal.toReal_pos hGx.2.ne' hcx_lt.ne
      have hmeas_c : measureDensity (μ_geod s) volume x = c_val := rfl
      have hspec_s : hkSpecificEnergy (negPow q) γ_ref (μ_geod s) x =
          (((negPow q (c_val / w x) / (c_val / w x)) : ℝ) : EReal) := by
        rw [hkSpecificEnergy_of_mem_carrier hcars, hds, hmeas_c]
      rw [hspec_s, EReal.coe_le_coe_iff]
      -- Endpoint upper-limit lemma for the weighted integrand `Ψ r` at `i ∈ {0, 1}`
      let X_fn : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicMap s r u x
      let g_fn : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicGrowth s r u x
      let δ_fn : ℝ → ℝ := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
      let Ψ : ℝ → ℝ := fun r ↦ -((w (X_fn r) * δ_fn r) ^ (1 - q) * (c_val * g_fn r ^ 2) ^ q)
      have hX_cont : ContinuousOn X_fn (Icc 0 1) :=
        (continuousOn_hopfLaxCharacteristic hs hs' hu hls hus huv hCx).1
      have hg_cont : ContinuousOn g_fn (Icc 0 1) :=
        (continuousOn_hopfLaxCharacteristic hs hs' hu hls hus huv hCx).2
      have hΨ_nonpos : ∀ r ∈ Ioo (0 : ℝ) 1, Ψ r ≤ 0 := fun r hr ↦ by
        have hδp := hopfLaxCharacteristicJacobian_pos hs hs' hr.1 hr.2 hu huv hGx.1.1
        exact neg_nonpos.mpr (mul_nonneg
          (Real.rpow_nonneg (mul_nonneg (hw.pos _).le hδp.le) _)
          (Real.rpow_nonneg (mul_nonneg hc_pos.le (sq_nonneg _)) _))
      have hend (i : ℝ) (hi : i ∈ Icc (0 : ℝ) 1)
          (hEnd : x ∈ hopfLaxRationalDifferentiabilitySet volume s u v ∩ {z | 0 < c_rn z} →
            0 < g_fn i →
            (0 < δ_fn i ∧ X_fn i ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume ∧
              0 < hopfLaxTransportedDensity s i u v c_rn x ∧
              hopfLaxTransportedDensity s i u v c_rn x ≤
                (μ_geod i).toFiniteMeasure.toMeasure.rnDeriv volume (X_fn i) ∧
              (μ_geod i).toFiniteMeasure.toMeasure.rnDeriv volume (X_fn i) < ⊤ ∧
              ((negPow q (hopfLaxTransportedDensity s i u v c_rn x).toReal /
                (hopfLaxTransportedDensity s i u v c_rn x).toReal : ℝ) : EReal) ≤
                hkSpecificEnergy (negPow q) volume (μ_geod i) (X_fn i)) ∨
            (δ_fn i = 0 ∧ X_fn i ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume ∧
              hkSpecificEnergy (negPow q) volume (μ_geod i) (X_fn i) = slopeInf (negPow q)))
          (hPull : 0 < g_fn i →
            (X_fn i ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              X_fn i ∈ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref ∧
              measureDensity (μ_geod i) γ_ref (X_fn i) =
                measureDensity (μ_geod i) volume (X_fn i) / w (X_fn i)) ∧
            (X_fn i ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure volume →
              X_fn i ∉ LSC.carrier (μ_geod i).toFiniteMeasure.toMeasure γ_ref)) :
          ∀ z > c_val * P i x, ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] i, Ψ r < z := by
        intro z hz
        let l := 𝓝[Ioo (0 : ℝ) 1] i
        have hwi : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
        have hX_lim : Tendsto X_fn l (𝓝 (X_fn i)) :=
          (hX_cont i hi).tendsto.mono_left (nhdsWithin_mono i Ioo_subset_Icc_self)
        have hg_lim : Tendsto g_fn l (𝓝 (g_fn i)) :=
          (hg_cont i hi).tendsto.mono_left (nhdsWithin_mono i Ioo_subset_Icc_self)
        have hw_lim : Tendsto (fun r ↦ w (X_fn r)) l (𝓝 (w (X_fn i))) :=
          (hw_cont.continuousAt.tendsto).comp hX_lim
        by_cases hgi : g_fn i = 0
        · -- Collapsed endpoint: `g_fn i = 0`, `δ_fn r = 1` on `(0, 1)`
          have hPi0 : c_val * P i x = 0 := by simp [P, g_fn, hgi]
          have hstat : ∀ r ∈ Ioo (0 : ℝ) 1, δ_fn r = 1 := by
            refine hZx (hopfLax_staticSets_subset_zeroGradientSet hs hs' hu hus huv ?_)
            exact ((hopfLaxCharacteristicGrowth_zero_iff hs hs' hi hu hls hus huv hCx).mp hgi).elim
              (fun hh ↦ Or.inl hh.2) (fun hh ↦ Or.inr hh.2)
          have hΨ_lim : Tendsto Ψ l (𝓝 0) := by
            have hcg : Tendsto (fun r ↦ (c_val * g_fn r ^ 2) ^ q) l (𝓝 0) := by
              have h0 : Tendsto (fun r ↦ c_val * g_fn r ^ 2) l (𝓝 0) := by
                simpa [hgi] using (hg_lim.pow 2).const_mul c_val
              simpa [Function.comp_def, Real.zero_rpow hq0.ne'] using
                ((Real.continuous_rpow_const hq0.le).continuousAt.tendsto).comp h0
            have h1 : Tendsto (fun r ↦ -((w (X_fn r) * 1) ^ (1 - q) * (c_val * g_fn r ^ 2) ^ q)) l (𝓝 0) := by
              have hw1 : Tendsto (fun r ↦ (w (X_fn r) * 1) ^ (1 - q)) l (𝓝 ((w (X_fn i) * 1) ^ (1 - q))) :=
                ((Real.continuous_rpow_const h1q.le).continuousAt.tendsto).comp (hw_lim.mul tendsto_const_nhds)
              simpa using (hw1.mul hcg).neg
            refine h1.congr' ?_
            filter_upwards [hwi] with r hr
            simp [Ψ, hstat r hr]
          rw [hPi0] at hz
          exact hΨ_lim.eventually (gt_mem_nhds hz)
        · have hgi_pos : 0 < g_fn i := (hopfLaxCharGrowth_nonneg ..).lt_of_ne' hgi
          rcases hEnd hGx hgi_pos with ⟨hδi_pos, hcar_vol_i, hwtr_pos, hwtr_le, hd_lt_top, _⟩ |
            ⟨_, hnot_vol_i, _⟩
          · -- Regular endpoint
            have hfac : hopfLaxCharFactor (i - s) (forwardHopfLax s u x).toReal ≠ 0 :=
              (hopfLaxCharFactor_zero_iff_static hs hs' hi hu hls hus huv hCx).not.mpr
                ((hopfLaxCharacteristicGrowth_zero_iff hs hs' hi hu hls hus huv hCx).not.mp hgi)
            have hδ_lim : Tendsto δ_fn l (𝓝 (δ_fn i)) :=
              (hopfLaxCharacteristicJacobian_limit_nonneg hs hs' hi hu huv hGx.1.1 hfac).1
            have hΨ_lim : Tendsto Ψ l (𝓝 (Ψ i)) := by
              have h1 := ((Real.continuous_rpow_const h1q.le).continuousAt.tendsto).comp
                (hw_lim.mul hδ_lim)
              have h2 := ((Real.continuous_rpow_const hq0.le).continuousAt.tendsto).comp
                ((hg_lim.pow 2).const_mul c_val)
              exact (h1.mul h2).neg
            obtain ⟨hcar_γ_i, hdens_γ_i⟩ := (hPull hgi_pos).1 hcar_vol_i
            have hAi_eq : A i (X_fn i) =
                negPow q (measureDensity (μ_geod i) γ_ref (X_fn i)) /
                  measureDensity (μ_geod i) γ_ref (X_fn i) := by
              dsimp only [A]
              rw [hkSpecificEnergy_of_mem_carrier hcar_γ_i, EReal.toReal_coe]
            have htr_real : (hopfLaxTransportedDensity s i u v c_rn x).toReal =
                c_val * g_fn i ^ 2 / δ_fn i := by
              simp only [hopfLaxTransportedDensity, c_val, g_fn, δ_fn, ENNReal.toReal_div,
                ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
                ENNReal.toReal_ofReal hδi_pos.le]
            have hratio_le : c_val * g_fn i ^ 2 / (w (X_fn i) * δ_fn i) ≤
                measureDensity (μ_geod i) γ_ref (X_fn i) := by
              rw [hdens_γ_i]
              have hle_real : c_val * g_fn i ^ 2 / δ_fn i ≤
                  measureDensity (μ_geod i) volume (X_fn i) := by
                rw [← htr_real]
                exact ENNReal.toReal_mono hd_lt_top.ne hwtr_le
              rw [div_mul_eq_div_div, div_right_comm]
              exact div_le_div_of_nonneg_right hle_real (hw.pos (X_fn i)).le
            have hratio_pos : 0 < c_val * g_fn i ^ 2 / (w (X_fn i) * δ_fn i) :=
              div_pos (mul_pos hc_pos (sq_pos_of_pos hgi_pos))
                (mul_pos (hw.pos (X_fn i)) hδi_pos)
            have hquot := hE.quotient_mono hratio_pos hratio_le
            have hΨi_eq : Ψ i =
                (c_val * g_fn i ^ 2) *
                  (negPow q (c_val * g_fn i ^ 2 / (w (X_fn i) * δ_fn i)) /
                    (c_val * g_fn i ^ 2 / (w (X_fn i) * δ_fn i))) := by
              have hwd_pos : 0 < w (X_fn i) * δ_fn i := mul_pos (hw.pos (X_fn i)) hδi_pos
              have hcg_pos : 0 < c_val * g_fn i ^ 2 := mul_pos hc_pos (sq_pos_of_pos hgi_pos)
              dsimp only [Ψ, negPow]
              rw [Real.div_rpow hcg_pos.le hwd_pos.le]
              have hpow : w (X_fn i) * δ_fn i / (w (X_fn i) * δ_fn i) ^ q =
                  (w (X_fn i) * δ_fn i) ^ (1 - q) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (w (X_fn i) * δ_fn i)]
                exact (Real.rpow_sub hwd_pos 1 q).symm
              field_simp [hwd_pos.ne', hcg_pos.ne', (Real.rpow_pos_of_pos hwd_pos q).ne']
              rw [← hpow]
              field_simp [(Real.rpow_pos_of_pos hwd_pos q).ne']
            have hΨi_le : Ψ i ≤ c_val * P i x := by
              rw [hΨi_eq]
              have h1 := mul_le_mul_of_nonneg_left hquot (mul_nonneg hc_pos.le (sq_nonneg (g_fn i)))
              rw [← hAi_eq] at h1
              calc
                _ ≤ c_val * g_fn i ^ 2 * A i (X_fn i) := h1
                _ = c_val * P i x := by dsimp only [P, g_fn, X_fn]; ring
            exact hΨ_lim.eventually (gt_mem_nhds (hΨi_le.trans_lt hz))
          · -- Critical / singular arrival: `A i (X_fn i) = 0`, `Ψ r ≤ 0` everywhere on `(0, 1)`
            have hnot_γ_i := (hPull hgi_pos).2 hnot_vol_i
            have hAi0 : A i (X_fn i) = 0 := by
              dsimp only [A]
              rw [hkSpecificEnergy_of_notMem_carrier hnot_γ_i, hsl]
              simp
            have hPi0 : c_val * P i x = 0 := by simp [P, X_fn, hAi0]
            rw [hPi0] at hz
            filter_upwards [hwi] with r hr
            exact (hΨ_nonpos r hr).trans_lt hz
      have hchord := convexOn_le_endpoint_chord
        (convexOn_hopfLaxCharacteristic_weightedNegPow hqlo hqhi hs hs' hc_pos hw hu huv hGx.1)
        (hend 0 h₀I hEnd0 hPull0) (hend 1 h₁I hEnd1 hPull1) hs hs'
      have hΨs : Ψ s = c_val * (negPow q (c_val / w x) / (c_val / w x)) := by
        have hwx := hw.pos x
        have hcs : c_val * g_fn s ^ 2 = c_val := by
          simp [g_fn, hopfLaxCharacteristicGrowth_self]
        have hXs : X_fn s = x := hopfLaxCharacteristicMap_self s u x
        have hδs : δ_fn s = 1 := hopfLaxCharacteristicJacobian_self hGx.1.1.1
        dsimp only [Ψ, negPow]
        rw [hXs, hδs, mul_one, hcs, Real.div_rpow hc_pos.le hwx.le]
        have hpow : w x / w x ^ q = w x ^ (1 - q) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (w x)]
          exact (Real.rpow_sub hwx 1 q).symm
        field_simp [hc_pos.ne', hwx.ne', (Real.rpow_pos_of_pos hwx q).ne']
        rw [← hpow]
        field_simp [(Real.rpow_pos_of_pos hwx q).ne']
      change Ψ s ≤ (1 - s) * (c_val * P 0 x) + s * (c_val * P 1 x) at hchord
      rw [hΨs] at hchord
      have hscaled : c_val * (negPow q (c_val / w x) / (c_val / w x)) ≤
          c_val * ((1 - s) * P 0 x + s * P 1 x) := by
        linarith
      exact le_of_mul_le_mul_left hscaled hc_pos
    · -- Singular part of `μ_geod s`: LHS = 0 and RHS = 0!
      have hsσ := ae_mono (Measure.singularPart_le (μ_geod s).toFiniteMeasure.toMeasure volume)
      have hnot_γ_s : ∀ᵐ x ∂(μ_geod s).toFiniteMeasure.toMeasure.singularPart volume,
          x ∉ LSC.carrier (μ_geod s).toFiniteMeasure.toMeasure γ_ref := by
        rw [← hsing_s]
        exact LSC.ae_notMem_carrier _ _
      filter_upwards [hpair.characteristic_singular_specificEnergy hgeod volume hs hs' h₀I (negPow q),
        hpair.characteristic_singular_specificEnergy hgeod volume hs hs' h₁I (negPow q),
        (hpull_end 0 h₀I).filter_mono hsσ,
        (hpull_end 1 h₁I).filter_mono hsσ,
        hnot_γ_s] with x hp0 hp1 hpull0 hpull1 hnot_s
      have hP0_zero : P 0 x = 0 := by
        dsimp only [P]
        by_cases hq : hopfLaxCharacteristicGrowth s 0 u x = 0
        · simp [hq]
        · have hqp : 0 < hopfLaxCharacteristicGrowth s 0 u x :=
            (hopfLaxCharGrowth_nonneg ..).lt_of_ne' hq
          have hnot_γ := (hpull0 hqp).2 (hp0 hqp).1
          simp [A, hkSpecificEnergy_of_notMem_carrier hnot_γ, hsl]
      have hP1_zero : P 1 x = 0 := by
        dsimp only [P]
        by_cases hq : hopfLaxCharacteristicGrowth s 1 u x = 0
        · simp [hq]
        · have hqp : 0 < hopfLaxCharacteristicGrowth s 1 u x :=
            (hopfLaxCharGrowth_nonneg ..).lt_of_ne' hq
          have hnot_γ := (hpull1 hqp).2 (hp1 hqp).1
          simp [A, hkSpecificEnergy_of_notMem_carrier hnot_γ, hsl]
      rw [hkSpecificEnergy_of_notMem_carrier hnot_s, hsl, hP0_zero, hP1_zero]
      simp
  have hleft := hP₀.const_mul (1 - s)
  have hright := hP₁.const_mul s
  have hsum : Integrable (fun x ↦ (1 - s) * P 0 x + s * P 1 x)
      (μ_geod s).toFiniteMeasure.toMeasure := hleft.add hright
  have hbound := (relaxedEnergy_le_integral_of_hkSpecificEnergy_le hE γ_ref (μ_geod s)
    (energyNegative_ne_top_of_finite_reference hE γ_ref (μ_geod s)) hsum hpoint).2
  refine hbound.trans_eq ?_
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul, hp₀, hp₁]
  change (((1 - s) * (∫ y, (hkSpecificEnergy (negPow q) γ_ref (μ_geod 0) y).toReal ∂_) +
    s * (∫ y, (hkSpecificEnergy (negPow q) γ_ref (μ_geod 1) y).toReal ∂_) : ℝ) : EReal) = _
  rw [he₀, he₁]

/-- `[on actual measures]` Non-smooth exponential reference measure `exp (-a |x|) · Leb` on `ℝ`
(including the borderline rate `a = √2` at `q = 1/2`). -/
def expAbsMeasure (a : ℝ) : Measure ℝ :=
  weightMeasure (fun x : ℝ ↦ Real.exp (-a * |x|))

/-- `[on actual measures]` `expAbsMeasure a` is finite and open-positive on `ℝ` for every `a > 0`. -/
theorem expAbsMeasure_isFinite_and_openPos {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (expAbsMeasure a) ∧ (expAbsMeasure a).IsOpenPosMeasure :=
  ⟨weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) (integrable_exp_neg_mul_abs ha),
    weightMeasure_isOpenPos (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      (fun _ ↦ Real.exp_pos _)⟩

/-- `[on actual measures]` **E6 Theorem 2.1(1) for non-smooth `w(x) = exp (-a |x|)` (`0 < a ≤ a_*(q)`):**
`negPowerEnergy (expAbsMeasure a) q` is strongly geodesically `0`-convex on `(HKMeasure ℝ, HK)`. -/
theorem weightedNegPower_expAbs_stronglyGeodesicallyConvex_hk {q a : ℝ}
    (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) (ha0 : 0 < a) (ha : a ≤ weighted1DSharpRate q) :
    haveI := (expAbsMeasure_isFinite_and_openPos ha0).1
    StronglyGeodesicallyConvex
      (fun μ : HKMeasure ℝ ↦ (negPowerEnergy (expAbsMeasure a) q μ : EReal)) 0 := by
  have : IsFiniteMeasure (expAbsMeasure a) := (expAbsMeasure_isFinite_and_openPos ha0).1
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  let w_n : ℕ → ℝ → ℝ := fun n x ↦ Real.exp (-a * Real.sqrt (ε n ^ 2 + x ^ 2))
  let w_0 : ℝ → ℝ := fun x ↦ Real.exp (-a * |x|)
  have hw_adm (n : ℕ) : AdmissibleWeight1D q (w_n n) :=
    admissibleWeight1D_smoothSqrt hqlo hqhi ha0 ha (hε_pos n)
  -- Pointwise convergence of the energies `negPowerEnergy (weightMeasure (w_n n)) q μ → negPowerEnergy (expAbsMeasure a) q μ`
  have hlim_energy (μ : HKMeasure ℝ) :
      Tendsto (fun n : ℕ ↦
        haveI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
        negPowerEnergy (weightMeasure (w_n n)) q μ) atTop
        (𝓝 (negPowerEnergy (expAbsMeasure a) q μ)) := by
    have h0_cont : Continuous w_0 := Real.continuous_exp.comp (continuous_const.mul continuous_abs)
    have h0_pos : ∀ x, 0 < w_0 x := fun _ ↦ Real.exp_pos _
    have h0_int : Integrable w_0 volume := integrable_exp_neg_mul_abs ha0
    dsimp only [expAbsMeasure]
    rw [negPowerEnergy_weightMeasure_eq_volume hq0 hq1 h0_cont h0_pos h0_int μ]
    have hcongr : (fun n : ℕ ↦
        haveI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
        negPowerEnergy (weightMeasure (w_n n)) q μ) =
        fun n : ℕ ↦ -(∫ x : ℝ, measureDensity μ volume x ^ q * w_n n x ^ (1 - q) ∂volume) := by
      ext n
      exact negPowerEnergy_weightMeasure_eq_volume hq0 hq1
        (hw_adm n).contDiff.continuous (hw_adm n).pos (hw_adm n).integrable μ
    rw [hcongr]
    apply Tendsto.neg
    -- Dominated convergence with dominating function `q * ρ + (1 - q) * w_0`
    let bound : ℝ → ℝ := fun x ↦ q * measureDensity μ volume x + (1 - q) * w_0 x
    have hρ_int : Integrable (measureDensity μ volume) volume :=
      Measure.integrable_toReal_rnDeriv
    have hbound_int : Integrable bound volume :=
      (hρ_int.const_mul q).add (h0_int.const_mul (1 - q))
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      exact (((measureDensity_measurable μ volume).pow_const q).mul
        (((hw_adm n).contDiff.continuous.measurable).pow_const (1 - q))).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ measureDensity μ volume x ^ q * w_n n x ^ (1 - q) :=
        mul_nonneg (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
          (Real.rpow_nonneg ((hw_adm n).pos x).le (1 - q))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hwn_le : w_n n x ≤ w_0 x := by
        dsimp only [w_n, w_0]
        refine Real.exp_le_exp.mpr ?_
        have habs : |x| ≤ Real.sqrt (ε n ^ 2 + x ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
        nlinarith
      have h1 : measureDensity μ volume x ^ q * w_n n x ^ (1 - q) ≤
          measureDensity μ volume x ^ q * w_0 x ^ (1 - q) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow ((hw_adm n).pos x).le hwn_le h1q.le)
          (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
      have h2 : measureDensity μ volume x ^ q * w_0 x ^ (1 - q) ≤ bound x := by
        have hy := young_rpow_le hq0 hq1 (measureDensity_nonneg μ volume x) (h0_pos x)
        have h3 : w_0 x ^ (q - 1) * w_0 x ^ (1 - q) = 1 := by
          rw [← Real.rpow_add (h0_pos x), show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
        have h4 : w_0 x ^ q * w_0 x ^ (1 - q) = w_0 x := by
          rw [← Real.rpow_add (h0_pos x), show q + (1 - q) = 1 by ring, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (h0_pos x).le (1 - q))
        have hR : (q * w_0 x ^ (q - 1) * measureDensity μ volume x + (1 - q) * w_0 x ^ q) *
            w_0 x ^ (1 - q) = bound x := by
          dsimp only [bound]
          calc
            _ = q * (w_0 x ^ (q - 1) * w_0 x ^ (1 - q)) * measureDensity μ volume x +
                (1 - q) * (w_0 x ^ q * w_0 x ^ (1 - q)) := by ring
            _ = q * measureDensity μ volume x + (1 - q) * w_0 x := by rw [h3, h4]; ring
        linarith
      exact h1.trans h2
    · refine Eventually.of_forall fun x ↦ ?_
      have hε_lim : Tendsto ε atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hrad : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n ^ 2 + x ^ 2)) atTop (𝓝 |x|) := by
        have h1 : Tendsto (fun n : ℕ ↦ ε n ^ 2 + x ^ 2) atTop (𝓝 (0 ^ 2 + x ^ 2)) :=
          (hε_lim.pow 2).add tendsto_const_nhds
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto _).comp h1
      have hw_lim : Tendsto (fun n : ℕ ↦ w_n n x) atTop (𝓝 (w_0 x)) := by
        simpa [Function.comp_def, w_n, w_0] using (Real.continuous_exp.tendsto _).comp (hrad.const_mul (-a))
      have hpow_lim : Tendsto (fun n : ℕ ↦ w_n n x ^ (1 - q)) atTop (𝓝 (w_0 x ^ (1 - q))) :=
        ((Real.continuous_rpow_const h1q.le).continuousAt.tendsto).comp hw_lim
      exact hpow_lim.const_mul (measureDensity μ volume x ^ q)
  apply Sec2.prelim_rem_convexity_i_endpoint_iff.mpr
  intro μ_geod hgeod _ _ t ht
  simp only [zero_div, zero_mul, sub_zero, EReal.toReal_coe, EReal.coe_le_coe_iff]
  have hseq (n : ℕ) :
      haveI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
      negPowerEnergy (weightMeasure (w_n n)) q (μ_geod t) ≤
        (1 - t) * negPowerEnergy (weightMeasure (w_n n)) q (μ_geod 0) +
          t * negPowerEnergy (weightMeasure (w_n n)) q (μ_geod 1) := by
    have : IsFiniteMeasure (weightMeasure (w_n n)) :=
      weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
    have hc := (weightedNegPower_stronglyGeodesicallyConvex_hk hqlo hqhi (hw_adm n)
      μ_geod hgeod (EReal.coe_lt_top _) (EReal.coe_lt_top _)).endpointInequality
      (EReal.coe_lt_top _) (EReal.coe_lt_top _) t ht
    simpa [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] using hc
  exact le_of_tendsto_of_tendsto (hlim_energy (μ_geod t))
    (((hlim_energy (μ_geod 0)).const_mul (1 - t)).add ((hlim_energy (μ_geod 1)).const_mul t))
    (Eventually.of_forall hseq)

/-- `[on actual measures]` **SHK global `0`-convexity and sublevel `(2 q b)`-convexity for any
finite reference `γ` on `ℝ` with `0`-convex `negPowerEnergy γ q` on `HKMeasure ℝ`**
(covering BOTH general `AdmissibleWeight1D` AND non-smooth `expAbsMeasure a`!). -/
theorem weightedNegPower_shk_convex_and_sublevel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0) :
    StronglyGeodesicallyConvex
      (fun ν : SHKMeasure ℝ ↦ (negPowerEnergy γ q ν.toHKMeasure : EReal)) 0 ∧
    ∀ {b : ℝ}, 0 < b → ∀ {σ : ℝ → SHKMeasure ℝ}, IsGeodesic σ →
      negPowerEnergy γ q (σ 0).toHKMeasure ≤ -b →
      negPowerEnergy γ q (σ 1).toHKMeasure ≤ -b →
      (∀ t ∈ Icc (0 : ℝ) 1, negPowerEnergy γ q (σ t).toHKMeasure ≤ -b) ∧
        IsLamConvexAlong (fun ν : SHKMeasure ℝ ↦ (negPowerEnergy γ q ν.toHKMeasure : EReal))
          (2 * q * b) σ := by
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hlsc : LowerSemicontinuous (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) := by
    simpa only [negPowerEnergy_eq_relaxedEnergy γ hq0 hq1] using
      LSC.lowerSemicontinuous_relaxedEnergy_hk_finite γ hE
  have hunit (ν : SHKMeasure ℝ) : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by simp
  have hsub : ∀ {σ : ℝ → SHKMeasure ℝ}, IsGeodesic σ →
      let e := fun ν : SHKMeasure ℝ ↦ negPowerEnergy γ q ν.toHKMeasure
      let M := max (e (σ 0)) (e (σ 1))
      (∀ t ∈ Icc (0 : ℝ) 1, e (σ t) ≤ M) ∧ 0 ≤ -(2 * q * M) ∧
        IsLamConvexAlong (fun ν ↦ (e ν : EReal)) (-(2 * q * M)) σ := by
    intro σ hσ e M
    obtain ⟨hb, hrate⟩ := tr_negpowers SHKMeasure.metricCone SHKMeasure.sphere.baseDiamLeHalfPi
      hq0.le hlsc (fun _ ↦ EReal.coe_ne_bot _) hconv (fun _ ↦ EReal.coe_lt_top _)
      (fun _ ↦ EReal.coe_nonpos.mpr (negPowerEnergy_nonpos γ q _))
      (fun ν ↦ by rw [radialDeriv_negPowerEnergy, hunit, EReal.toReal_coe]) hσ
    have hM : M ≤ 0 := max_le (negPowerEnergy_nonpos γ q _) (negPowerEnergy_nonpos γ q _)
    refine ⟨?_, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hq0.le) hM), ?_⟩
    · simpa only [hunit, EReal.toReal_coe] using hb
    · simpa only [hunit, EReal.toReal_coe] using hrate
  refine ⟨fun σ hσ _ _ ↦ (hsub hσ).2.2.mono (hsub hσ).2.1, ?_⟩
  intro b _ σ hσ h0 h1
  obtain ⟨hb, _, hrate⟩ := hsub hσ
  have hM : max (negPowerEnergy γ q (σ 0).toHKMeasure) (negPowerEnergy γ q (σ 1).toHKMeasure) ≤ -b :=
    max_le h0 h1
  refine ⟨fun t ht ↦ (hb t ht).trans hM, hrate.mono ?_⟩
  have h1 : 2 * q * b ≤ -(2 * q * max (negPowerEnergy γ q (σ 0).toHKMeasure)
      (negPowerEnergy γ q (σ 1).toHKMeasure)) := by
    nlinarith
  exact h1

/-- `[on actual measures]` **Restriction to closed intervals `Icc (-R) R` (`R > 0`)**:
if `γ` is finite and open-positive on `ℝ` and `negPowerEnergy γ q` is strongly geodesically
`0`-convex on `HKMeasure ℝ`, then `γ_R = γ.comap Subtype.val` on `Icc (-R) R` is finite and
open-positive, and `negPowerEnergy γ_R q` is strongly geodesically `0`-convex on BOTH
`HKMeasure (Icc (-R) R)` and `SHKMeasure (Icc (-R) R)`. -/
theorem weightedNegPower_interval_properties {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0) :
    let K : Set ℝ := Icc (-R) R
    let γ_R : Measure K := γ.comap (Subtype.val : K → ℝ)
    IsFiniteMeasure γ_R ∧ γ_R.IsOpenPosMeasure ∧
      (∀ μ : HKMeasure K,
        negPowerEnergy γ q μ.extend =
          (haveI : IsFiniteMeasure γ_R := ⟨by
            rw [Measure.comap_apply _ Subtype.val_injective
              (fun s hs ↦ (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).measurableSet_image.mpr hs)
              _ MeasurableSet.univ]
            exact measure_lt_top γ _⟩
          negPowerEnergy γ_R q μ)) ∧
      (∀ (hfin : IsFiniteMeasure γ_R),
        StronglyGeodesicallyConvex (fun μ : HKMeasure K ↦ (negPowerEnergy γ_R q μ : EReal)) 0 ∧
        StronglyGeodesicallyConvex (fun ν : SHKMeasure K ↦ (negPowerEnergy γ_R q ν.toHKMeasure : EReal)) 0) := by
  intro K γ_R
  have hK_cl : IsClosed K := isClosed_Icc
  have hK_emb := MeasurableEmbedding.subtype_coe hK_cl.measurableSet
  have hfin_R : IsFiniteMeasure γ_R := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hK_emb.measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    exact measure_lt_top γ _⟩
  have hopen_R : γ_R.IsOpenPosMeasure := by
    refine ⟨fun U hU hUne hzero ↦ ?_⟩
    obtain ⟨x, hxU⟩ := hUne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let a : ℝ := max (-R) (x.1 - r)
    let b : ℝ := min R (x.1 + r)
    have hab : a < b := by
      have hxlo : -R ≤ x.1 := x.2.1
      have hxhi : x.1 ≤ R := x.2.2
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsub : Ioo a b ⊆ Subtype.val '' U := by
      intro y hy
      have hyK : y ∈ K := ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      refine ⟨⟨y, hyK⟩, hball ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : x.1 - r < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h2 : y < x.1 + r := lt_of_lt_of_le hy.2 (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hγU : γ (Subtype.val '' U) = 0 := by
      rwa [Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ hK_emb.measurableSet_image.mpr hs) _ hU.measurableSet] at hzero
    have hγI : γ (Ioo a b) = 0 := measure_mono_null hsub hγU
    exact isOpen_Ioo.measure_ne_zero γ (nonempty_Ioo.mpr hab) hγI
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hext : ∀ μ : HKMeasure K, negPowerEnergy γ q μ.extend = negPowerEnergy γ_R q μ := by
    intro μ
    have h1 := relaxedEnergy_extend (reference := γ) hE hK_cl.measurableSet μ
      (energyNegative_ne_top_of_finite_reference hE γ_R μ)
    rw [← negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 μ.extend,
      ← negPowerEnergy_eq_relaxedEnergy γ_R hq0 hq1 μ] at h1
    exact EReal.coe_injective h1
  refine ⟨hfin_R, hopen_R, hext, fun _ ↦ ?_⟩
  have hconv_hk : StronglyGeodesicallyConvex (fun μ : HKMeasure K ↦ (negPowerEnergy γ_R q μ : EReal)) 0 := by
    intro σ hσ _ _
    have hisom := HKMeasure.isometry_extend (X := ℝ) (s := K) hK_cl.measurableSet
    have hσ' : IsGeodesic (fun t ↦ (σ t).extend) :=
      ⟨fun a ha b hb ↦ by
        simpa only [hisom.dist_eq] using hσ.dist_eq a ha b hb⟩
    have hc := hconv (fun t ↦ (σ t).extend) hσ' (EReal.coe_lt_top _) (EReal.coe_lt_top _)
    intro a ha b hb _ _ θ hθ
    simpa only [hext, hisom.dist_eq] using
      hc a ha b hb (EReal.coe_lt_top _) (EReal.coe_lt_top _) θ hθ
  have hconv_shk : StronglyGeodesicallyConvex
      (fun ν : SHKMeasure K ↦ (negPowerEnergy γ_R q ν.toHKMeasure : EReal)) 0 := by
    have hsl : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq0 hq1
    have htr := tr_global_relaxedEnergy_finite γ_R hE
      (by rw [hsl]; exact EReal.zero_ne_top)
      (by simpa only [← negPowerEnergy_eq_relaxedEnergy γ_R hq0 hq1] using hconv_hk)
    have hzero : (0 : ℝ) - 2 * (slopeInf (negPow q)).toReal = 0 := by
      rw [hsl]; simp
    rw [hzero] at htr
    simpa only [← negPowerEnergy_eq_relaxedEnergy γ_R hq0 hq1] using htr
  exact ⟨hconv_hk, hconv_shk⟩

end Weighted1DConvexity


/-! ## Distributional weights and their local doubling constants -/

/-- `[on actual measures]` **E6 Theorem 2.1(1) explicit local doubling (`LaM19` Def. 4.6).**
For every `L`-Lipschitz log-potential `W : ℝ → ℝ`, setting `γ := weightMeasure (fun x ↦ exp (-W x))`,
every `M > 0`, `x : ℝ`, and `0 < r₁ ≤ r₂ ≤ M` satisfy
`γ (ball x r₂) ≤ ENNReal.ofReal (exp (2 * L * M) * (r₂ / r₁)) * γ (ball x r₁)`,
and when `exp (-W) ∈ L¹(ℝ)`, the real ratio satisfies
`(γ (ball x r₂)).toReal / (γ (ball x r₁)).toReal ≤ exp (2 * L * M) * (r₂ / r₁)`. -/
theorem weightMeasure_expNeg_localDoubling {W : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L W)
    {M : ℝ} (_hM : 0 < M) (x : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ M) :
    let γ : Measure ℝ := weightMeasure (fun y : ℝ ↦ Real.exp (-W y))
    γ (Metric.ball x r₂) ≤
      ENNReal.ofReal (Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) * γ (Metric.ball x r₁) ∧
    (Integrable (fun y : ℝ ↦ Real.exp (-W y)) volume →
      (γ (Metric.ball x r₂)).toReal / (γ (Metric.ball x r₁)).toReal ≤
        Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) := by
  intro γ
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hup_pt : ∀ y ∈ Metric.ball x r₂,
      ENNReal.ofReal (Real.exp (-W y)) ≤ ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x)) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hlip := hL.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have habs : |W y - W x| ≤ (L : ℝ) * M := hlip.trans (mul_le_mul_of_nonneg_left (hy.le.trans hr₂) L.coe_nonneg)
    have hW : -(W y) ≤ (L : ℝ) * M - W x := by linarith [(abs_le.mp habs).1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-W y) ≤ Real.exp ((L : ℝ) * M + -W x) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((L : ℝ) * M) * Real.exp (-W x) := Real.exp_add _ _
  have hlo_pt : ∀ y ∈ Metric.ball x r₁,
      ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x)) ≤ ENNReal.ofReal (Real.exp (-W y)) := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hlip := hL.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have habs : |W y - W x| ≤ (L : ℝ) * M :=
      hlip.trans (mul_le_mul_of_nonneg_left (hy.le.trans (hr₁₂.trans hr₂)) L.coe_nonneg)
    have hW : -(L : ℝ) * M - W x ≤ -W y := by linarith [(abs_le.mp habs).2]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (-(L : ℝ) * M) * Real.exp (-W x) = Real.exp (-(L : ℝ) * M + -W x) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-W y) := Real.exp_le_exp.mpr (by linarith)
  have hvol_ball (r : ℝ) (hr : 0 < r) : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_ball]
  have hγ_up : γ (Metric.ball x r₂) ≤
      ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x) * (2 * r₂)) := by
    rw [show γ (Metric.ball x r₂) = ∫⁻ y in Metric.ball x r₂, ENNReal.ofReal (Real.exp (-W y)) ∂volume from
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    calc ∫⁻ y in Metric.ball x r₂, ENNReal.ofReal (Real.exp (-W y)) ∂volume
        ≤ ∫⁻ _ in Metric.ball x r₂, ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x)) ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hup_pt
      _ = ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x)) * volume (Metric.ball x r₂) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x) * (2 * r₂)) := by
          rw [hvol_ball r₂ hr₂_pos, ← ENNReal.ofReal_mul (by positivity)]
  have hγ_lo : ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x) * (2 * r₁)) ≤
      γ (Metric.ball x r₁) := by
    rw [show γ (Metric.ball x r₁) = ∫⁻ y in Metric.ball x r₁, ENNReal.ofReal (Real.exp (-W y)) ∂volume from
      withDensity_apply _ Metric.isOpen_ball.measurableSet]
    calc ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x) * (2 * r₁))
        = ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x)) * volume (Metric.ball x r₁) := by
          rw [hvol_ball r₁ hr₁, ← ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in Metric.ball x r₁, ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball x r₁, ENNReal.ofReal (Real.exp (-W y)) ∂volume :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hlo_pt
  have hid : Real.exp ((L : ℝ) * M) * Real.exp (-W x) * (2 * r₂) =
      (Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) *
        (Real.exp (-(L : ℝ) * M) * Real.exp (-W x) * (2 * r₁)) := by
    have hexp : Real.exp (2 * (L : ℝ) * M) * Real.exp (-(L : ℝ) * M) = Real.exp ((L : ℝ) * M) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [hr₁.ne']
    rw [← Real.exp_add]
    congr 1
    ring
  have hmain : γ (Metric.ball x r₂) ≤
      ENNReal.ofReal (Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) * γ (Metric.ball x r₁) := by
    calc γ (Metric.ball x r₂)
        ≤ ENNReal.ofReal (Real.exp ((L : ℝ) * M) * Real.exp (-W x) * (2 * r₂)) := hγ_up
      _ = ENNReal.ofReal (Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) *
            ENNReal.ofReal (Real.exp (-(L : ℝ) * M) * Real.exp (-W x) * (2 * r₁)) := by
          rw [hid, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) * γ (Metric.ball x r₁) := by
          gcongr
  refine ⟨hmain, fun hint ↦ ?_⟩
  have hfin : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hint
  have hopen : γ.IsOpenPosMeasure :=
    weightMeasure_isOpenPos (Real.continuous_exp.comp hL.continuous.neg) (fun _ ↦ Real.exp_pos _)
  have hpos1 : 0 < (γ (Metric.ball x r₁)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero γ (Metric.nonempty_ball.mpr hr₁))
      (measure_ne_top γ _)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top γ _)) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact (div_le_iff₀ hpos1).mpr htoReal

/-- `[on actual measures]` **E6 Theorem 2.1(1) for every distributional admissible 1D weight:**
for `1/3 < q ≤ 1/2` and any `DistributionalAdmissibleWeight1D q W`, setting
`γ := weightMeasure (fun x ↦ Real.exp (-W x))`, `negPowerEnergy γ q` is strongly geodesically
`0`-convex on `(HKMeasure ℝ, HK)` and on `(SHKMeasure ℝ, SHK)`. -/
theorem weightedNegPower_distributional_stronglyGeodesicallyConvex_hk {q : ℝ}
    (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) {W : ℝ → ℝ}
    (hW : DistributionalAdmissibleWeight1D q W) :
    let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
    haveI := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
    StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0 ∧
    StronglyGeodesicallyConvex (fun ν : SHKMeasure ℝ ↦ (negPowerEnergy γ q ν.toHKMeasure : EReal)) 0 := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨L, hL⟩ := hW.lipschitz
  let w : ℝ → ℝ := fun x ↦ Real.exp (-W x)
  let γ : Measure ℝ := weightMeasure w
  have : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
  have hw_cont : Continuous w := Real.continuous_exp.comp hL.continuous.neg
  have hex_moll : ∀ n : ℕ, ∃ w_n : ℝ → ℝ, AdmissibleWeight1D q w_n ∧
      ∀ x : ℝ, Real.exp (-(L : ℝ) * (1 / ((n : ℝ) + 1))) * w x ≤ w_n x ∧
        w_n x ≤ Real.exp ((L : ℝ) * (1 / ((n : ℝ) + 1))) * w x :=
    fun n ↦ distributionalWeight_mollified_admissible hqlo hq1 hW hL (by positivity)
  choose w_n hw_adm hw_bnd using hex_moll
  have hlim_energy (μ : HKMeasure ℝ) :
      Tendsto (fun n : ℕ ↦
        haveI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
        negPowerEnergy (weightMeasure (w_n n)) q μ) atTop (𝓝 (negPowerEnergy γ q μ)) := by
    have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlo_lim : Tendsto (fun n : ℕ ↦
        Real.exp ((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1))) * negPowerEnergy γ q μ) atTop
        (𝓝 (negPowerEnergy γ q μ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [mul_zero] using hε_lim.const_mul ((1 - q) * (L : ℝ))
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp ((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
      simpa [one_mul] using h1.mul_const (negPowerEnergy γ q μ)
    have hhi_lim : Tendsto (fun n : ℕ ↦
        Real.exp (-((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1)))) * negPowerEnergy γ q μ) atTop
        (𝓝 (negPowerEnergy γ q μ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ -((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa [mul_zero, neg_zero] using (hε_lim.const_mul ((1 - q) * (L : ℝ))).neg
      have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1))))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
      simpa [one_mul] using h1.mul_const (negPowerEnergy γ q μ)
    have hbounds : ∀ n : ℕ,
        letI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
        Real.exp ((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1))) * negPowerEnergy γ q μ ≤
          negPowerEnergy (weightMeasure (w_n n)) q μ ∧
        negPowerEnergy (weightMeasure (w_n n)) q μ ≤
          Real.exp (-((1 - q) * (L : ℝ) * (1 / ((n : ℝ) + 1)))) * negPowerEnergy γ q μ := by
      intro n
      have : IsFiniteMeasure (weightMeasure (w_n n)) :=
        weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
      rw [negPowerEnergy_weightMeasure_eq_volume hq0 hq1 (hw_adm n).contDiff.continuous
          (hw_adm n).pos (hw_adm n).integrable μ,
        negPowerEnergy_weightMeasure_eq_volume hq0 hq1 hw_cont (fun _ ↦ Real.exp_pos _) hW.integrable μ]
      let εn : ℝ := 1 / ((n : ℝ) + 1)
      have hint_w : Integrable (fun x : ℝ ↦ measureDensity μ volume x ^ q * w x ^ (1 - q)) volume := by
        refine (Integrable.add ((Measure.integrable_toReal_rnDeriv (μ := μ.toFiniteMeasure.toMeasure) (ν := volume)).const_mul q)
          (hW.integrable.const_mul (1 - q))).mono'
          (((measureDensity_measurable μ volume).pow_const q).mul
            (hw_cont.measurable.pow_const (1 - q))).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ measureDensity μ volume x ^ q * w x ^ (1 - q) :=
          mul_nonneg (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
            (Real.rpow_nonneg (Real.exp_pos _).le (1 - q))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hy := young_rpow_le hq0 hq1 (measureDensity_nonneg μ volume x) (Real.exp_pos (-W x))
        have h3 : w x ^ (q - 1) * w x ^ (1 - q) = 1 := by
          rw [← Real.rpow_add (Real.exp_pos _), show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
        have h4 : w x ^ q * w x ^ (1 - q) = w x := by
          rw [← Real.rpow_add (Real.exp_pos _), show q + (1 - q) = 1 by ring, Real.rpow_one]
        have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (Real.exp_pos (-W x)).le (1 - q))
        calc measureDensity μ volume x ^ q * w x ^ (1 - q)
            ≤ (q * w x ^ (q - 1) * measureDensity μ volume x + (1 - q) * w x ^ q) * w x ^ (1 - q) := hmul
          _ = q * (w x ^ (q - 1) * w x ^ (1 - q)) * measureDensity μ volume x +
                (1 - q) * (w x ^ q * w x ^ (1 - q)) := by ring
          _ = q * measureDensity μ volume x + (1 - q) * w x := by rw [h3, h4]; ring
      have hint_wn : Integrable (fun x : ℝ ↦ measureDensity μ volume x ^ q * w_n n x ^ (1 - q)) volume := by
        refine (hint_w.const_mul (Real.exp ((1 - q) * (L : ℝ) * εn))).mono'
          (((measureDensity_measurable μ volume).pow_const q).mul
            ((hw_adm n).contDiff.continuous.measurable.pow_const (1 - q))).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ measureDensity μ volume x ^ q * w_n n x ^ (1 - q) :=
          mul_nonneg (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
            (Real.rpow_nonneg ((hw_adm n).pos x).le (1 - q))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hpow := Real.rpow_le_rpow ((hw_adm n).pos x).le (hw_bnd n x).2 h1q.le
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul,
          show (L : ℝ) * εn * (1 - q) = (1 - q) * (L : ℝ) * εn by ring] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
        linarith
      have hI_le : ∫ x : ℝ, measureDensity μ volume x ^ q * w_n n x ^ (1 - q) ∂volume ≤
          Real.exp ((1 - q) * (L : ℝ) * εn) *
            ∫ x : ℝ, measureDensity μ volume x ^ q * w x ^ (1 - q) ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono hint_wn (hint_w.const_mul _) fun x ↦ ?_
        have hpow := Real.rpow_le_rpow ((hw_adm n).pos x).le (hw_bnd n x).2 h1q.le
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul,
          show (L : ℝ) * εn * (1 - q) = (1 - q) * (L : ℝ) * εn by ring] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
        linarith
      have hI_ge : Real.exp (-((1 - q) * (L : ℝ) * εn)) *
            ∫ x : ℝ, measureDensity μ volume x ^ q * w x ^ (1 - q) ∂volume ≤
          ∫ x : ℝ, measureDensity μ volume x ^ q * w_n n x ^ (1 - q) ∂volume := by
        rw [← integral_const_mul]
        refine integral_mono (hint_w.const_mul _) hint_wn fun x ↦ ?_
        have hpow := Real.rpow_le_rpow (by positivity) (hw_bnd n x).1 h1q.le
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul,
          show -(L : ℝ) * εn * (1 - q) = -((1 - q) * (L : ℝ) * εn) by ring] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (measureDensity_nonneg μ volume x) q)
        linarith
      constructor <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim hhi_lim
      (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2)
  have hconv_hk : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0 := by
    apply Sec2.prelim_rem_convexity_i_endpoint_iff.mpr
    intro μ_geod hgeod _ _ t ht
    simp only [zero_div, zero_mul, sub_zero, EReal.toReal_coe, EReal.coe_le_coe_iff]
    have hseq (n : ℕ) :
        haveI := weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
        negPowerEnergy (weightMeasure (w_n n)) q (μ_geod t) ≤
          (1 - t) * negPowerEnergy (weightMeasure (w_n n)) q (μ_geod 0) +
            t * negPowerEnergy (weightMeasure (w_n n)) q (μ_geod 1) := by
      have : IsFiniteMeasure (weightMeasure (w_n n)) :=
        weightMeasure_isFinite (hw_adm n).pos (hw_adm n).integrable
      have hc := (weightedNegPower_stronglyGeodesicallyConvex_hk hqlo hqhi (hw_adm n)
        μ_geod hgeod (EReal.coe_lt_top _) (EReal.coe_lt_top _)).endpointInequality
        (EReal.coe_lt_top _) (EReal.coe_lt_top _) t ht
      simpa [EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] using hc
    exact le_of_tendsto_of_tendsto (hlim_energy (μ_geod t))
      (((hlim_energy (μ_geod 0)).const_mul (1 - t)).add ((hlim_energy (μ_geod 1)).const_mul t))
      (Eventually.of_forall hseq)
  exact ⟨hconv_hk, (weightedNegPower_shk_convex_and_sublevel hq0 hq1 γ hconv_hk).1⟩

end EVIPaper.E6
