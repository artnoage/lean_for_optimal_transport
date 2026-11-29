module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.ChemicalPotentialLevels
public import EVIPaper.Found.E.LETUpperMarginal
public import EVIPaper.Inst.Sec6.CompactHKProfile
public import EVIPaper.Inst.Sec6.CompactHKUpperSource
import Mathlib.Tactic

/-!
# Propagation of chemical-potential bounds at an HK step

For a finite convex density, the right slope at the appropriately scaled
source density determines a measurable lower comparison profile. The upper
bound uses the left derivative on positive densities and the recession cost
on the singular parts of both endpoints.
Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory EVIPaper.Sec2
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {E : ℝ → ℝ}

/-- A lower level tested at the source density divided by `c²` holds at the
target whenever `c > 0` and `1 + 2τK ≤ c`. The source may carry singular mass. -/
theorem hkStep_lowerChemicalPotential_of_scale (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V : X → ℝ} (hV : Continuous V)
    {τ K c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hkc : 1 + 2 * τ * K ≤ c)
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤ rightEnergySlope E (measureDensity μ m x / c ^ 2)) :
    ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤ rightEnergySlope E (measureDensity ν m x) := by
  let b := fun x ↦ (firstDensityAtRightSlope E (K - V x)).toReal
  have hb : Measurable b :=
    ((monotone_firstDensityAtRightSlope E).measurable.comp
      (measurable_const.sub hV.measurable)).ennreal_toReal
  have hnn (x : X) : 0 ≤ b x := ENNReal.toReal_nonneg
  have spec := hin.mono fun x hx ↦ firstDensityAtRightSlope_spec hE
    (div_nonneg (measureDensity_nonneg μ m x) (sq_nonneg c)) hx
  have hbound : ∀ᵐ x ∂m, b x ≤ measureDensity μ m x / c ^ 2 := spec.mono fun _ hx ↦ hx.2.1
  have hsupport : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x) := spec.mono fun _ hx ↦ hx.2.2
  have hir : Integrable (measureDensity μ m) m := Measure.integrable_toReal_rnDeriv
  have hi : Integrable b m :=
    (hir.div_const (c ^ 2)).mono' hb.aestronglyMeasurable
      (hbound.mono fun x hx ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnn x)] using hx)
  let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
  have hscale (t : ℝ) (ht : 0 ≤ t) (htc : t ≤ c) :
      ENNReal.ofReal t ^ 2 • β ≤ μ.toFiniteMeasure.toMeasure := by
    change ENNReal.ofReal t ^ 2 • m.withDensity _ ≤ _
    rw [← withDensity_smul _ hb.ennreal_ofReal]
    refine (withDensity_mono ?_).trans (Measure.withDensity_rnDeriv_le μ.toFiniteMeasure.toMeasure m)
    filter_upwards [hbound, measureDensity_ae μ m] with x hx hd
    change ENNReal.ofReal t ^ 2 * ENNReal.ofReal (b x) ≤ _
    rw [← hd, ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc t ^ 2 * b x ≤ c ^ 2 * b x := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htc _) (hnn x)
         _ ≤ _ := by simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hc)).mp hx
  have htarget : β ≤ ν.toFiniteMeasure.toMeasure := by
    by_cases hk : 0 < 1 + 2 * τ * K
    · exact (hkStep_profile_comparison_nonneg hE m hV hi (.of_forall hnn) hsupport hτ hk
        hstep hfinite).1 (hscale _ hk.le hkc)
    · apply hkStep_profile_floor_of_nonpos_ac hE m hV hb.aemeasurable (.of_forall hnn) hsupport
        hτ (le_of_not_gt hk) _ hstep hfinite
      intro A hA
      have hz := hscale c hc.le le_rfl A
      rw [hA, Measure.smul_apply, smul_eq_mul] at hz
      exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hz)).resolve_left
        (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc).ne')
  let fin : IsFiniteMeasure β := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  have hρ := measureDensity_mono_ae m (ν := ⟨⟨β, fin⟩⟩) (μ := ν) htarget
  filter_upwards [hsupport, hρ, Measure.rnDeriv_withDensity m hb.ennreal_ofReal] with x hs hx hd
  change ((m.withDensity _).rnDeriv m x).toReal ≤ _ at hx
  rw [hd, ENNReal.toReal_ofReal (hnn x)] at hx
  exact hs.le_rightEnergySlope_of_le hE (hnn x) hx

/-- At a positive threshold, test the lower chemical-potential level at the
source density divided by `(1 + 2τK)²`. -/
theorem hkStep_lowerChemicalPotential_scaled (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V : X → ℝ} (hV : Continuous V)
    {τ K : ℝ} (hτ : 0 < τ) (hk : 0 < 1 + 2 * τ * K)
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤
      rightEnergySlope E (measureDensity μ m x / (1 + 2 * τ * K) ^ 2)) :
    ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤ rightEnergySlope E (measureDensity ν m x) :=
  hkStep_lowerChemicalPotential_of_scale hE m hV hτ hk le_rfl hstep hfinite hin

/-- A nonpositive lower chemical-potential level propagates without loss or
restriction on the time step, including at vacuum. -/
theorem hkStep_lowerChemicalPotential (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V : X → ℝ} (hV : Continuous V)
    {τ K : ℝ} (hτ : 0 < τ) (hK : K ≤ 0) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤ rightEnergySlope E (measureDensity μ m x)) :
    ∀ᵐ x ∂m, ((K - V x : ℝ) : EReal) ≤ rightEnergySlope E (measureDensity ν m x) := by
  apply hkStep_lowerChemicalPotential_of_scale hE m hV hτ (c := 1) zero_lt_one _ hstep hfinite
  · simpa only [one_pow, div_one] using hin
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * τ by positivity) hK]

open Filter Set EVIPaper.LogEntropyTransport

private theorem singular_price_le_of_secondFactor_le (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {τ K : ℝ} (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (ho : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    (hv : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal ≤ 1+2*τ*K) :
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal) := by
  by_cases ht : slopeInf E = ⊤
  · rw [Measure.singularPart_eq_zero_of_ac (relaxedEnergyWithPotential_ac_of_infinite_slope hE m hV ht hfinite)]
    simp
  let L := (slopeInf E).toReal
  have hL : slopeInf E = (L : EReal) := (EReal.coe_toReal ht (bot_lt_slopeInf E).ne').symm
  let N := (LSC.carrier ν.toFiniteMeasure.toMeasure m)ᶜ
  have hN : MeasurableSet N := (LSC.measurableSet_carrier _ _).compl
  have hn : m N = 0 := mem_ae_iff.mp (LSC.ae_mem_carrier _ _)
  let W := fun x ↦ L + V x
  let v := fun x ↦ (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal
  have iW : Integrable W ν.toFiniteMeasure.toMeasure :=
    (continuous_const.add hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iv : Integrable v ν.toFiniteMeasure.toMeasure := Measure.integrable_toReal_rnDeriv
  have ha := (marginals_ac_of_objective_ne_top (ho ▸ ENNReal.ofReal_ne_top)).2
  have hbound : W ≤ᵐ[ν.toFiniteMeasure.toMeasure.restrict N] (fun _ ↦ K) := by
    apply ae_le_of_forall_setIntegral_le iW.integrableOn (integrable_const K)
    intro B hB _
    let C := B ∩ N
    have hC : MeasurableSet C := hB.inter hN
    have hj := hkStep_singular_target_marginal hE m hV hL hτ hstep ho hC
      (measure_mono_null (inter_subset_right : C ⊆ N) hn)
    have he : (∫ x in C, v x ∂ν.toFiniteMeasure.toMeasure) = γ.toMeasure.snd.real C :=
      Measure.setIntegral_toReal_rnDeriv ha C
    have hu := integral_mono_ae (iv.integrableOn (s := C)) (integrable_const (1+2*τ*K)) (ae_restrict_of_ae hv)
    rw [he, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, hj] at hu
    rw [Measure.restrict_restrict hB, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    apply le_of_mul_le_mul_left (a := 2*τ) _ (by positivity)
    change 2*τ * (∫ x in C, L + V x ∂ν.toFiniteMeasure.toMeasure) ≤ 2*τ*(ν.toFiniteMeasure.toMeasure.real C * K)
    linarith only [hu]
  rw [← (measure_densityCarrier_restrictions ν m).2, hL]
  exact hbound.mono fun x hx ↦ EReal.coe_le_coe_iff.mpr (by change L + V x ≤ K at hx; linarith only [hx])

/-- At a positive threshold the upper chemical-potential bound transfers from
the scaled source density to the target. Singular mass at either endpoint is
tested using the recession slope. The reference may have arbitrary support. -/
theorem hkStep_upperChemicalPotential_scaled (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {τ K : ℝ} (hτ : 0 < τ)
    (hk : 0 < 1+2*τ*K) {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, leftEnergySlope E (measureDensity μ m x / (1+2*τ*K)^2) ≤ ((K - V x : ℝ) : EReal))
    (hsing : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal)) :
    (∀ᵐ x ∂m, leftEnergySlope E (measureDensity ν m x) ≤ ((K - V x : ℝ) : EReal)) ∧
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal) := by
  obtain ⟨γ, ho, hmin⟩ := exists_ordinaryPlan_minimizes μ.toFiniteMeasure ν.toFiniteMeasure
  have hloc := hkStep_source_restrict_small_firstFactors hE m hV hτ hk hstep hfinite ho hin hsing
  have hv := secondFactor_le_of_small_firstFactors γ (fun π ↦ hmin π.1) hk hloc
  refine ⟨?_, singular_price_le_of_secondFactor_le hE m hV hτ hstep hfinite ho hv⟩
  have hdiff : m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity ν m x)) ≤ ν.toFiniteMeasure.toMeasure := by
    rw [withDensity_congr_ae (measureDensity_ae ν m)]
    exact Measure.withDensity_rnDeriv_le _ _
  have hvρ := (ae_withDensity_iff (measureDensity_measurable ν m).ennreal_ofReal).mp
    (hdiff.absolutelyContinuous.ae_le hv)
  filter_upwards [hvρ, hkStep_occupied_target_subgradient hE m hV hτ hstep hfinite ho] with x hvx hs
  rcases (measureDensity_nonneg ν m x).eq_or_lt with heq | hr
  · simp [leftEnergySlope, ← heq]
  have hsub := (hs hr).leftEnergySlope_le hE hr.le
  apply hsub.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hx := hvx (ENNReal.ofReal_pos.mpr hr).ne'
  have hdiv : ((γ.1.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal - 1)/(2*τ) ≤ K := by
    apply (div_le_iff₀ (by positivity : 0 < 2*τ)).mpr
    linarith only [hx]
  exact sub_le_sub_right hdiv _

/-- If the source test also bounds the right slope at vacuum, the target
obeys that convention as well. No positive lower bound on the density is needed. -/
theorem hkStep_upperChemicalPotential_scaled_with_vacuum (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {τ K : ℝ} (hτ : 0 < τ)
    (hk : 0 < 1+2*τ*K) {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, (if measureDensity μ m x = 0 then slopeZero E else
      leftEnergySlope E (measureDensity μ m x / (1+2*τ*K)^2)) ≤ ((K - V x : ℝ) : EReal))
    (hsing : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal)) :
    (∀ᵐ x ∂m, (if measureDensity ν m x = 0 then slopeZero E else
      leftEnergySlope E (measureDensity ν m x)) ≤ ((K - V x : ℝ) : EReal)) ∧
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal) := by
  have hs := hin.mono fun x hx ↦ show leftEnergySlope E (measureDensity μ m x / (1+2*τ*K)^2) ≤
      ((K - V x : ℝ) : EReal) ∧ slopeZero E ≤ ((K - V x : ℝ) : EReal) from by
    rcases (measureDensity_nonneg μ m x).eq_or_lt with heq | hr
    · simpa [← heq, leftEnergySlope] using hx
    · rw [ite_eq_right hr.ne'] at hx
      exact ⟨hx, slopeZero_le_of_leftEnergySlope hE (div_pos hr (sq_pos_of_pos hk)) hx⟩
  obtain ⟨hν, hσ⟩ := hkStep_upperChemicalPotential_scaled hE m hV hτ hk hstep hfinite
    (hs.mono fun _ hx ↦ hx.1) hsing
  refine ⟨?_, hσ⟩
  filter_upwards [hs, hν] with x hx hνx
  split
  · exact hx.2
  · exact hνx

/-- Every exact finite-energy step preserves an unscaled upper level `K ≥ 0`,
for every positive step size, including for sources with singular mass. -/
theorem hkStep_upperChemicalPotential (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {τ K : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (hin : ∀ᵐ x ∂m, leftEnergySlope E (measureDensity μ m x) ≤ ((K - V x : ℝ) : EReal))
    (hsing : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal)) :
    (∀ᵐ x ∂m, leftEnergySlope E (measureDensity ν m x) ≤ ((K - V x : ℝ) : EReal)) ∧
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal) := by
  have h1 : 1 ≤ 1+2*τ*K := le_add_of_nonneg_right (mul_nonneg (by positivity) hK)
  apply hkStep_upperChemicalPotential_scaled hE m hV hτ (zero_lt_one.trans_le h1) hstep hfinite _ hsing
  filter_upwards [hin] with x hx
  have hr := measureDensity_nonneg μ m x
  exact (monotoneOn_leftEnergySlope hE (div_nonneg hr (sq_nonneg _)) hr (div_le_self hr (one_le_pow₀ h1))).trans hx

end EVIPaper.Sec5
