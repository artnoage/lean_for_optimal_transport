module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ApexTargetCompetitor
public import EVIPaper.Found.E.NoUphillPlan
public import EVIPaper.Found.E.UphillBands
public import EVIPaper.Found.E.NoUphillRepresentatives
public import EVIPaper.Found.R.DensityBandVariation
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.R.BlockEnergy
public import EVIPaper.Found.R.BoundedDensityEnergy
public import EVIPaper.Found.R.CellPreparation
public import EVIPaper.Sec5.RecoveryDensityClass
public import EVIPaper.Sec5.RegularSetInvariance
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.SHKDensityStep
public import EVIPaper.Sec5.HKDensityIteration
public import EVIPaper.Sec5.HKResolventExistence

/-! Author: codex. Lemma 5.4 gives absolute continuity and no uphill transport.
Propositions 5.5 and 5.7 bound densities of HK and SHK steps and their iterates.
Lemma 5.22 gives recovery in distance and energy by measures of finite slope. Lemma 5.23
gives nestedness, discrete invariance and recovery for the regular sets. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set EVIPaper.Sec2
open scoped ENNReal NNReal

section MinimisingSteps

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ}

/-- The strictly positive density hypothesis of Lemma 5.4 supplies a nonzero HK source
on any reference measure of positive mass. -/
theorem ne_zero_of_density_pos {μ : HKMeasure X} (hm : m univ ≠ 0)
    (hpos : ∀ᵐ x ∂m, 0 < measureDensity μ m x) : μ.toFiniteMeasure ≠ 0 := by
  intro hμ
  have hz : ∀ᵐ x ∂m, measureDensity μ m x = 0 := by
    unfold measureDensity
    rw [hμ]
    filter_upwards [Measure.rnDeriv_zero m] with x hx
    simp [hx]
  obtain ⟨x, _, hp, he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (p := fun x ↦ 0 < measureDensity μ m x ∧ measureDensity μ m x = 0)
    (by simpa only [Measure.restrict_univ] using hpos.and hz)
  exact hp.ne' he

/-- If two targets have equal mass, replacing mass on a reference-null set without removing
any mass on its complement does not increase the energy at finite recession slope. -/
theorem relaxedEnergy_le_of_replacing_null_set (hE : IsEnergyDensity E)
    {ν η : HKMeasure X} {B : Set X} (hB : MeasurableSet B) (hmB : m B = 0)
    (hmass : η.toFiniteMeasure.mass = ν.toFiniteMeasure.mass)
    (hres : (ν.toFiniteMeasure : Measure X).restrict Bᶜ ≤ η.toFiniteMeasure)
    (hL : slopeInf E ≠ ⊤) :
    relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
      relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) := by
  let L := (slopeInf E).toReal
  have hcoe : (L : EReal) = slopeInf E := EReal.coe_toReal hL (bot_lt_slopeInf E).ne'
  have hbound := hcoe.ge
  have hi (z : HKMeasure X) : Integrable (fun x ↦ L * measureDensity z m x -
      E (measureDensity z m x)) m :=
    (Measure.integrable_toReal_rnDeriv.const_mul L).sub
      (energyDensity_integrable_of_slopeInf_le hE m z hbound
        (energyNegative_ne_top_of_finite_reference hE m z))
  have hρ : ∀ᵐ x ∂m, measureDensity ν m x ≤ measureDensity η m x := by
    have hmon := measureDensity_mono_ae m
      (ν := ⟨ν.toFiniteMeasure.restrict Bᶜ⟩) (μ := η) hres
    filter_upwards [hmon, measureDensity_restrict_ae ν m hB.compl,
      (show ∀ᵐ x ∂m, x ∈ Bᶜ from (ae_iff.mpr (by simpa using hmB)))] with x hx he hxc
    simpa [he, Set.indicator_of_mem hxc] using hx
  have hint := integral_mono_ae (hi ν) (hi η) (by
    filter_upwards [hρ] with x hx
    have h := Sec3.increment_le_slopeInf hE hbound (measureDensity_nonneg ν m x)
      (sub_nonneg.mpr hx)
    rw [add_sub_cancel] at h
    linarith)
  rw [relaxedEnergy_upper_shift hE m η hbound, relaxedEnergy_upper_shift hE m ν hbound,
    EReal.coe_le_coe_iff]
  have he : ((η.toFiniteMeasure : Measure X) univ).toReal =
      ((ν.toFiniteMeasure : Measure X) univ).toReal := congrArg NNReal.toReal hmass
  dsimp only [L] at *
  simp only [he, sub_self, zero_mul, sub_zero]
  linarith

/-- At infinite recession slope every finite-energy measure is absolutely continuous
with respect to the reference. Author: codex. -/
theorem absolutelyContinuous_of_infinite_slope (hE : IsEnergyDensity E)
    (ν : HKMeasure X) (hL : slopeInf E = ⊤)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤) :
    (ν.toFiniteMeasure : Measure X) ≪ m := by
  by_contra hbad
  have hs : singularMass m ν ≠ 0 := fun hz ↦ hbad ((Measure.singularPart_eq_zero _ _).mp
    (Measure.measure_univ_eq_zero.mp hz))
  have hneg := energyNegative_ne_top_of_finite_reference hE m ν
  have hn : (energyPositive E m ν : EReal) - (energyNegative E m ν : EReal) ≠ ⊥ := by
    simp [sub_eq_add_neg, hneg]
  rw [relaxedEnergy, hL, EReal.top_mul_coe_ennreal hs, EReal.add_top_of_ne_bot hn] at hfinite
  exact lt_irrefl _ hfinite

private theorem finite_energy_of_finite_competitor {Y : Type*} [MetricSpace Y] {φ : Y → EReal}
    {τ : ℝ} {y ν w : Y} (hstep : IsMMStep φ τ y ν) (hw : φ w < ⊤) : φ ν < ⊤ := by
  by_contra! h
  have hcmp := hstep w
  have hfin := EReal.add_lt_top hw.ne (EReal.coe_ne_top (dist y w ^ 2 / (2 * τ)))
  have ht := top_unique h
  simpa [mmFunctional, ht] using (hcmp.trans_lt hfin)

private theorem no_closer_at_lower_energy {Y : Type*} [MetricSpace Y] {φ : Y → EReal}
    {τ : ℝ} {y ν η : Y} (hτ : 0 < τ) (hstep : IsMMStep φ τ y ν) (hbot : φ ν ≠ ⊥)
    (hfinite : φ ν < ⊤) (hE : φ η ≤ φ ν) : dist y ν ≤ dist y η := by
  by_contra! hd
  have hcost : dist y η ^ 2 / (2 * τ) < dist y ν ^ 2 / (2 * τ) :=
    div_lt_div_of_pos_right (sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := η)]) hd)
      (by positivity)
  have hlt : mmFunctional φ τ y η < mmFunctional φ τ y ν := by
    calc
      _ ≤ φ ν + ((dist y η ^ 2 / (2 * τ) : ℝ) : EReal) := add_le_add_left hE _
      _ < _ := by
        change _ < φ ν + _
        nth_rw 1 2 [← EReal.coe_toReal hfinite.ne hbot]
        exact EReal.add_lt_add_left_coe (EReal.coe_lt_coe_iff.mpr hcost) _
  exact hlt.not_ge (hstep η)

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
private theorem finite_energy_probability (hE : IsEnergyDensity E) (hm : m univ ≠ 0) :
    ∃ w : SHKMeasure X, relaxedEnergy E hE m w.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m w.toHKMeasure) < ⊤ := by
  let w : SHKMeasure X := ⟨⟨(m univ)⁻¹ • m, ⟨by
    exact ENNReal.inv_mul_cancel hm (measure_ne_top _ _)⟩⟩⟩
  refine ⟨w, ?_⟩
  have hw : (w.toHKMeasure.toFiniteMeasure : Measure X) =
      (m univ)⁻¹ • m.restrict univ + (0 : ℝ≥0∞) • m.restrict (∅ : Set X) := by
    simp only [Measure.restrict_univ, zero_smul, add_zero]
    rfl
  rw [relaxedEnergy_of_disjoint_restrictions hE m MeasurableSet.univ MeasurableSet.empty
    (by simp) (m univ)⁻¹ 0 w.toHKMeasure hw]
  exact EReal.coe_lt_top _

/-- Both step functionals minimise the HK distance among targets of equal mass and
no larger energy. This formulation allows the same measure comparison in both spaces. -/
private abbrev MinimalAtMass (φ : HKMeasure X → EReal) (μ ν : HKMeasure X) : Prop :=
  ∀ η : HKMeasure X, η.toFiniteMeasure.mass = ν.toFiniteMeasure.mass →
    φ η ≤ φ ν → hkDistance μ ν ≤ hkDistance μ η

/-- A supplied HK step has finite energy even when the starting energy is infinite. -/
theorem cp_step_energy_lt_top_hk (hE : IsEnergyDensity E) {τ : ℝ} {μ ν : HKMeasure X}
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν) :
    relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤ := by
  apply finite_energy_of_finite_competitor (φ := fun z ↦ relaxedEnergy E hE m z
    (energyNegative_ne_top_of_finite_reference hE m z)) (w := ⟨0⟩) hstep
  exact (relaxedEnergy_zero m hE _).trans_lt (by norm_num)

/-- On a nonzero finite reference, a supplied SHK step has finite energy for every starting
probability. The competitor is the normalised reference measure. -/
theorem cp_step_energy_lt_top_shk (hE : IsEnergyDensity E) (hm : m univ ≠ 0)
    {τ : ℝ} {μ ν : SHKMeasure X} (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m
      z.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν) :
    relaxedEnergy E hE m ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m ν.toHKMeasure) < ⊤ := by
  obtain ⟨w, hw⟩ := finite_energy_probability m hE hm
  exact finite_energy_of_finite_competitor (φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m
    z.toHKMeasure (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) (w := w) hstep hw

private theorem hk_step_minimalAtMass (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    (μ ν : HKMeasure X) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    IsMMStep φ τ μ ν → φ ν < ⊤ ∧ MinimalAtMass φ μ ν := by
  intro φ hstep
  have hfin := cp_step_energy_lt_top_hk m hE hstep
  exact ⟨hfin, fun η _ he ↦ no_closer_at_lower_energy hτ hstep
    (relaxedEnergy_ne_bot _ hE m ν _) hfin he⟩

private theorem shk_step_minimalAtMass (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    (μ ν : SHKMeasure X) (hμ : (μ.toProbabilityMeasure : Measure X) ≪ m) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    IsMMStep (fun z : SHKMeasure X ↦ φ z.toHKMeasure) τ μ ν →
      φ ν.toHKMeasure < ⊤ ∧ MinimalAtMass φ μ.toHKMeasure ν.toHKMeasure := by
  intro φ hstep
  have hmass : m univ ≠ 0 := fun hz ↦ one_ne_zero (by simpa only [measure_univ] using hμ hz)
  have hfin := cp_step_energy_lt_top_shk m hE hmass hstep
  refine ⟨hfin, fun η hm he ↦ ?_⟩
  have hone : (η.toFiniteMeasure : Measure X) univ = 1 := by
    rw [← FiniteMeasure.ennreal_mass, hm, FiniteMeasure.ennreal_mass]
    change (ν.toProbabilityMeasure : Measure X) univ = 1
    exact measure_univ
  let θ : SHKMeasure X := ⟨⟨η.toFiniteMeasure.toMeasure, ⟨hone⟩⟩⟩
  have hd := no_closer_at_lower_energy (η := θ) hτ hstep
    (relaxedEnergy_ne_bot _ hE m ν.toHKMeasure _) hfin he
  by_contra! h
  apply hd.not_gt
  rw [SHKMeasure.dist_eq_arccos, SHKMeasure.dist_eq_arccos]
  have hbound := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
  change _ ≤ (μ.toProbabilityMeasure.toMeasure univ).toReal +
    (ν.toProbabilityMeasure.toMeasure univ).toReal at hbound
  simp only [measure_univ, ENNReal.toReal_one] at hbound
  have hs : hkDistance μ.toHKMeasure θ.toHKMeasure ^ 2 < hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 :=
    (sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mpr h
  have hn := sq_nonneg (hkDistance μ.toHKMeasure θ.toHKMeasure)
  exact Real.arccos_lt_arccos (by linarith) (by linarith) (by linarith)

private theorem ac_of_minimalAtMass (hE : IsEnergyDensity E) (μ ν : HKMeasure X)
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : (μ.toFiniteMeasure : Measure X) ≪ m)
    (hfinite : relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) < ⊤)
    (hmin : MinimalAtMass (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) μ ν) :
    (ν.toFiniteMeasure : Measure X) ≪ m := by
  by_cases hL : slopeInf E = ⊤
  · exact absolutelyContinuous_of_infinite_slope m hE ν hL hfinite
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hmB
  by_contra hνB
  obtain ⟨η, hm, hres, hd⟩ := LogEntropyTransport.exists_closer_of_null_source_cut_of_ne_zero
    μ.toFiniteMeasure ν.toFiniteMeasure hμ hB (hμac hmB) hνB
  exact hd.not_ge (hmin ⟨η⟩ hm (relaxedEnergy_le_of_replacing_null_set m hE hB hmB hm hres hL))

/-- Every HK step from a nonzero absolutely continuous source has an absolutely continuous target. -/
theorem cp_nouphill_ac_hk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) (μ ν : HKMeasure X)
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : (μ.toFiniteMeasure : Measure X) ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν) :
    (ν.toFiniteMeasure : Measure X) ≪ m := by
  obtain ⟨hf, hm⟩ := hk_step_minimalAtMass m hE hτ μ ν hstep
  exact ac_of_minimalAtMass m hE μ ν hμ hμac hf hm

/-- Every SHK step from an absolutely continuous probability has an absolutely continuous target. -/
theorem cp_nouphill_ac_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) (μ ν : SHKMeasure X)
    (hμac : (μ.toProbabilityMeasure : Measure X) ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν) :
    (ν.toProbabilityMeasure : Measure X) ≪ m := by
  obtain ⟨hf, hm⟩ := shk_step_minimalAtMass m hE hτ μ ν hμac hstep
  have hpos : μ.toHKMeasure.toFiniteMeasure ≠ 0 := by
    intro hz
    have h := congrArg (fun z : FiniteMeasure X ↦ z.toMeasure univ) hz
    change (μ.toProbabilityMeasure : Measure X) univ = 0 at h
    simp at h
  exact ac_of_minimalAtMass m hE μ.toHKMeasure ν.toHKMeasure hpos hμac hf hm

omit [CompleteSpace X] in
private theorem no_uphill_cut (hE : IsEnergyDensity E) {μ ν : HKMeasure X}
    (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hmin : MinimalAtMass (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν)
    {S : Set (PhysicalCone X × PhysicalCone X)} (hS : MeasurableSet S)
    (hs₀ : homogeneousMarginalAt 0 (P.restrict S) ≠ 0)
    (hs₁ : homogeneousMarginalAt 1 (P.restrict S) ≠ 0)
    {a b : ℝ} (K : ℝ≥0) (ha : 0 ≤ a) (hab : a < b)
    (hs : homogeneousMarginalAt 0 (P.restrict S) ≤ K • m.restrict {x | measureDensity ν m x ≤ a})
    (ht : homogeneousMarginalAt 1 (P.restrict S) ≤
      ν.toFiniteMeasure.toMeasure.restrict {x | b ≤ measureDensity ν m x}) : False := by
  let L := {x | measureDensity ν m x ≤ a}
  let H := {x | b ≤ measureDensity ν m x}
  have hL : MeasurableSet L := measurableSet_le (measureDensity_measurable ν m) measurable_const
  have hLH : L ∩ H = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun _ h ↦ hab.not_ge (h.2.trans h.1))
  have hsing : homogeneousMarginalAt 0 (P.restrict S) ⟂ₘ homogeneousMarginalAt 1 (P.restrict S) := by
    refine ⟨Lᶜ, hL.compl, le_antisymm ((hs Lᶜ).trans ?_) bot_le, ?_⟩
    · simp [Measure.smul_apply, Measure.restrict_apply, hL.compl, L]
    · rw [compl_compl]
      apply le_antisymm ((ht L).trans ?_) bot_le
      change ν.toFiniteMeasure.toMeasure.restrict H L ≤ 0
      rw [Measure.restrict_apply hL, hLH, measure_empty]
  obtain ⟨α, β, βR, hc, _, _, hνsum, hcomp⟩ :=
    hP.exists_fractionalReplacement_of_cut hopt hS hs₀ hs₁ hsing
  rw [hc.1] at hs₀ hs
  rw [hc.2] at ht
  have hα : α ≠ 0 := fun h ↦ hs₀ (h ▸ rfl)
  let k := β.mass / α.mass
  have hk : k * α.mass = β.mass := div_mul_cancel₀ _ (α.mass_nonzero_iff.mpr hα)
  have hsc : (k • α).toMeasure ≤ (k * K) • m.restrict L := by
    rw [FiniteMeasure.toMeasure_smul, mul_smul]
    intro s
    change (k : ℝ≥0∞) * α.toMeasure s ≤ (k : ℝ≥0∞) * (K • m.restrict L) s
    gcongr
  have hmass : (k • α).toMeasure univ = β.toMeasure univ := by
    rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass]
    congr 1
    change (k • α) univ = β.mass
    rw [FiniteMeasure.smul_apply, smul_eq_mul]
    exact hk
  obtain ⟨t, htpos, htone, henergy⟩ := exists_relaxedEnergy_le_of_density_band_transfer hE m hν
    (k • α).toMeasure β.toMeasure (k * K) hsc ht hmass ha hab
  let η := fractionalReplacement α β βR t
  obtain ⟨hm, hd⟩ := hcomp t htpos htone.le
  have hbal : η.toMeasure + t • β.toMeasure = ν.toFiniteMeasure.toMeasure + t • (k • α).toMeasure := by
    have hz := fractionalReplacement_add_removed α β βR htone.le
    rw [hνsum, ← smul_smul] at hz
    exact congrArg FiniteMeasure.toMeasure hz
  exact hd.not_ge (hmin ⟨η⟩ hm (henergy ⟨η⟩ hbal))

open PhysicalCone

/-- On pairs of positive radii, the target density at arrival is at most its value at departure. -/
def NoUphillOnPlan (o : X) (f : X → ℝ) (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    Prop := ∀ᵐ p ∂P.toMeasure, 0 < radius p.1 → 0 < radius p.2 →
      f (baseWithDefault o p.2) ≤ f (baseWithDefault o p.1)

omit [CompleteSpace X] in
private theorem canonical_noUphill_of_minimalAtMass (hE : IsEnergyDensity E) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure.toMeasure ≪ m) (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hmin : MinimalAtMass (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν) (o : X) :
    NoUphillOnPlan o (measureDensity ν m) P := by
  by_contra hbad
  obtain ⟨a, b, K, S, ha, hab, hS, _, h₀, h₁, hs, ht⟩ := hP.exists_uphill_bands
    m hμ o (measureDensity_measurable ν m) (measureDensity_nonneg ν m) hbad
  exact no_uphill_cut m hE hν hmin hP hopt hS h₀ h₁ K ha hab hs ht

/-- Lemma 5.4 on HK for every plan attaining the half-angle transport cost and every
representative of the target density. Physical optimal plans satisfy this cost identity. -/
theorem cp_nouphill_plan_hk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ ν P)
    (hopt : halfConePlanCost P = hkCostInf μ ν) (o : X)
    {ρ : X → ℝ} (hρ : ρ =ᵐ[m] measureDensity ν m) : NoUphillOnPlan o ρ P := by
  obtain ⟨hf, hm⟩ := hk_step_minimalAtMass m hE hτ μ ν hstep
  have hν := ac_of_minimalAtMass m hE μ ν hμ hμac hf hm
  exact hP.noUphill_congr_ae hμac hν o hρ
    (canonical_noUphill_of_minimalAtMass m hE hμac hν hm hP hopt o)

/-- Lemma 5.4 on SHK for every plan attaining the half-angle transport cost. -/
theorem cp_nouphill_plan_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : SHKMeasure X}
    (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) (o : X)
    {ρ : X → ℝ} (hρ : ρ =ᵐ[m] measureDensity ν.toHKMeasure m) : NoUphillOnPlan o ρ P := by
  have hm := (shk_step_minimalAtMass m hE hτ μ ν hμac hstep).2
  have hν := cp_nouphill_ac_shk m hE hτ μ ν hμac hstep
  exact hP.noUphill_congr_ae hμac hν o hρ
    (canonical_noUphill_of_minimalAtMass m hE (μ := μ.toHKMeasure) (ν := ν.toHKMeasure)
      hμac hν hm hP hopt o)

/-- Every optimal transport–growth pair for an HK step satisfies the printed density inequality. -/
theorem cp_nouphill_hk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    {T : X → X} {q : X → ℝ≥0}
    (hpair : LogEntropyTransport.IsOptimalMongePair μ.toFiniteMeasure ν.toFiniteMeasure T q)
    {ρ : X → ℝ} (hρ : ρ =ᵐ[m] measureDensity ν m) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, 0 < q x → ρ (T x) ≤ ρ x := by
  cases isEmpty_or_nonempty X with
  | inl h => exact Filter.Eventually.of_forall (fun x ↦ isEmptyElim x)
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨hP, hopt⟩ := hpair.halfConeGraph_optimal
    exact LogEntropyTransport.ae_noUphill_of_halfConeGraph μ.toFiniteMeasure
      hpair.aemeasurable_target hpair.aemeasurable_growth o
      (cp_nouphill_plan_hk m hE hτ hμ hμac hstep hP hopt o hρ)

/-- Every optimal transport–growth pair for an SHK step satisfies the printed density inequality. -/
theorem cp_nouphill_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : SHKMeasure X}
    (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν)
    {T : X → X} {q : X → ℝ≥0} (hpair : LogEntropyTransport.IsOptimalMongePair
      μ.toHKMeasure.toFiniteMeasure ν.toHKMeasure.toFiniteMeasure T q)
    {ρ : X → ℝ} (hρ : ρ =ᵐ[m] measureDensity ν.toHKMeasure m) :
    ∀ᵐ x ∂μ.toProbabilityMeasure.toMeasure, 0 < q x → ρ (T x) ≤ ρ x := by
  cases isEmpty_or_nonempty X with
  | inl h => exact Filter.Eventually.of_forall (fun x ↦ isEmptyElim x)
  | inr h =>
    obtain ⟨o⟩ := h
    obtain ⟨hP, hopt⟩ := hpair.halfConeGraph_optimal
    exact LogEntropyTransport.ae_noUphill_of_halfConeGraph μ.toHKMeasure.toFiniteMeasure
      hpair.aemeasurable_target hpair.aemeasurable_growth o
      (cp_nouphill_plan_shk m hE hτ hμac hstep hP hopt o hρ)

/-- The pointwise lower density bound for every HK minimising step, Proposition 5.5(i). -/
theorem cp_density_hk_lower (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    {c b e : ℝ} (hc : 0 < c) (hρ : ∀ᵐ x ∂m, c ≤ measureDensity μ m x)
    (hb : 0 < b) (he : IsEnergySubgradient E b e) :
    ∀ᵐ x ∂m, min b (c / (1 + 2 * τ * max e 0) ^ 2) ≤ measureDensity ν m x :=
  cp_density_hk_lower_of_noUphill m hE hτ hμac (cp_nouphill_ac_hk m hE hτ μ ν hμ hμac hstep)
    (cp_step_energy_lt_top_hk m hE hstep) hstep
    (fun _ hP hopt o ↦ cp_nouphill_plan_hk m hE hτ hμ hμac hstep hP hopt o Filter.EventuallyEq.rfl)
    hc hρ hb he

/-- A positive lower bound at the source rules out a zero HK minimiser. -/
theorem cp_density_hk_ne_zero (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hm : m univ ≠ 0) (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    {c : ℝ} (hc : 0 < c) (hρ : ∀ᵐ x ∂m, c ≤ measureDensity μ m x) : ν.toFiniteMeasure ≠ 0 := by
  obtain ⟨e, he⟩ := hE.exists_supporting_slope_at (c := 1) zero_lt_one
  have hμ := ne_zero_of_density_pos m hm (hρ.mono fun _ hx ↦ hc.trans_le hx)
  have hl := cp_density_hk_lower m hE hτ hμ hμac hstep hc hρ zero_lt_one he
  have hd : 0 < 1 + 2 * τ * max e 0 := by positivity
  exact ne_zero_of_density_pos m hm (hl.mono fun _ hx ↦
    (lt_min zero_lt_one (div_pos hc (sq_pos_of_pos hd))).trans_le hx)

/-- The pointwise upper density bound for every HK minimising step, Proposition 5.5(ii). -/
theorem cp_density_hk_upper (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure ≠ 0) (hμac : μ.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ μ ν)
    {c a e : ℝ} (hc : 0 ≤ c) (hρ : ∀ᵐ x ∂m, measureDensity μ m x ≤ c)
    (ha : 0 < a) (he : IsEnergySubgradient E a e) (hden : 0 < 1 + 2 * τ * e) :
    ∀ᵐ x ∂m, measureDensity ν m x ≤ max a (c / (1 + 2 * τ * min e 0) ^ 2) :=
  cp_density_hk_upper_of_noUphill m hE hτ hμac (cp_nouphill_ac_hk m hE hτ μ ν hμ hμac hstep)
    (cp_step_energy_lt_top_hk m hE hstep) hstep
    (fun _ hP hopt o ↦ cp_nouphill_plan_hk m hE hτ hμ hμac hstep hP hopt o Filter.EventuallyEq.rfl)
    hc hρ ha he hden

/-- For each of the first `N` supplied minimisers, the density lies in the rational band
of Proposition 5.5(iii). At smaller steps it also lies in the stated exponential band. -/
theorem cp_density_hk_iter (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) (hm : m univ ≠ 0)
    {N : ℕ} (v : ℕ → HKMeasure X) (hμ : (v 0).toFiniteMeasure.toMeasure ≪ m)
    (hsteps : ∀ j < N, IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ (v j) (v (j + 1)))
    {ℓ u eℓ eu : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity (v 0) m x ∧ measureDensity (v 0) m x ≤ u)
    (hsubℓ : IsEnergySubgradient E ℓ eℓ) (hsubu : IsEnergySubgradient E u eu) :
    let L := max eℓ 0
    let U := max (-eu) 0
    2 * τ * U < 1 → ∀ n ≤ N, (v n).toFiniteMeasure.toMeasure ≪ m ∧
      (∀ᵐ x ∂m, ℓ / (1 + 2 * τ * L) ^ (2 * n) ≤ measureDensity (v n) m x ∧
        measureDensity (v n) m x ≤ u / (1 - 2 * τ * U) ^ (2 * n)) ∧
      (τ * U ≤ 1 / 4 → ∀ᵐ x ∂m, ℓ * Real.exp (-4 * L * (n : ℝ) * τ) ≤ measureDensity (v n) m x ∧
        measureDensity (v n) m x ≤ u * Real.exp (8 * U * (n : ℝ) * τ)) := by
  intro L U hstepSize
  let Good (n : ℕ) (a b : ℝ) := (v n).toFiniteMeasure.toMeasure ≪ m ∧
    ∀ᵐ x ∂m, a ≤ measureDensity (v n) m x ∧ measureDensity (v n) m x ≤ b
  have hL : 0 ≤ L := le_max_right _ _
  have hU : 0 ≤ U := le_max_right _ _
  have hu := hℓ.trans_le hℓu
  have heq : min eu 0 = -U := by
    rcases le_total eu 0 with he | he
    · rw [min_eq_left he, show U = -eu from max_eq_left (neg_nonneg.mpr he), neg_neg]
    · rw [min_eq_right he, show U = 0 from max_eq_right (neg_nonpos.mpr he), neg_zero]
  have hden : 0 < 1 + 2 * τ * eu := by
    have he := (min_le_left eu 0)
    rw [heq] at he
    nlinarith only [hstepSize, mul_le_mul_of_nonneg_left he hτ.le]
  have next : ∀ j < N, ∀ a b : ℝ, 0 < a → a ≤ ℓ → u ≤ b → Good j a b →
      Good (j + 1) (min ℓ (a / (1 + 2 * τ * L) ^ 2)) (max u (b / (1 - 2 * τ * U) ^ 2)) := by
    intro j hj a b ha _ hub hv
    obtain ⟨hac, hband⟩ := hv
    have hpos := ne_zero_of_density_pos m hm (hband.mono fun _ hx ↦ ha.trans_le hx.1)
    have hstep := hsteps j hj
    have hlo := cp_density_hk_lower m hE hτ hpos hac hstep ha (hband.mono fun _ hx ↦ hx.1) hℓ hsubℓ
    have hhi := cp_density_hk_upper m hE hτ hpos hac hstep (hu.le.trans hub)
      (hband.mono fun _ hx ↦ hx.2) hu hsubu hden
    rw [heq, mul_neg, ← sub_eq_add_neg] at hhi
    exact ⟨cp_nouphill_ac_hk m hE hτ _ _ hpos hac hstep, hlo.and hhi⟩
  intro n hn
  obtain ⟨hac, hband⟩ := cp_density_hk_iterate Good hℓ hℓu hL hU hτ hstepSize ⟨hμ, hρ⟩ next n hn
  refine ⟨hac, hband, fun hsmall ↦ ?_⟩
  exact hband.mono fun _ hx ↦ ⟨(cp_density_hk_exp_lower hℓ.le hL hτ.le n).trans hx.1,
    hx.2.trans (cp_density_hk_exp_upper hu.le hU hτ.le hsmall n)⟩

/-- A lower bound `-K / √c` on the right derivative above `c₀` gives a quadratic
upper density bound for every supplied finite run of HK minimisers, at every positive step. -/
theorem cp_density_hk_quadratic (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    (hm : m univ ≠ 0) {N : ℕ} (v : ℕ → HKMeasure X) (hμ : (v 0).toFiniteMeasure.toMeasure ≪ m)
    (hsteps : ∀ j < N, IsMMStep (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) τ (v j) (v (j + 1)))
    {ℓ u c₀ K : ℝ} (hℓ : 0 < ℓ) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity (v 0) m x ∧ measureDensity (v 0) m x ≤ u)
    (hslope : ∀ c ≥ c₀, -K / Real.sqrt c ≤ derivWithin E (Ioi c) c) :
    ∀ n ≤ N, (v n).toFiniteMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, measureDensity (v n) m x ≤ (Real.sqrt (max u c₀) + 2 * K * n * τ) ^ 2 := by
  let R (n : ℕ) := Real.sqrt (max u c₀) + 2 * K * n * τ
  have hbase : 0 < max u c₀ := hc₀.trans_le (le_max_right _ _)
  have hrad (n : ℕ) : Real.sqrt (max u c₀) ≤ R n := le_add_of_nonneg_right (by positivity)
  have hR (n : ℕ) : 0 < R n := (Real.sqrt_pos.2 hbase).trans_le (hrad n)
  have hthreshold (n : ℕ) : c₀ ≤ R n ^ 2 := calc
    c₀ ≤ max u c₀ := le_max_right _ _
    _ = Real.sqrt (max u c₀) ^ 2 := (Real.sq_sqrt hbase.le).symm
    _ ≤ R n ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hrad n) 2
  have hsucc (n : ℕ) : R (n + 1) = R n + 2 * τ * K := by
    simp only [R, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨eℓ, hel⟩ := hE.exists_supporting_slope_at hℓ
  have band (n : ℕ) (hn : n ≤ N) : (v n).toFiniteMeasure.toMeasure ≪ m ∧
      (∃ a > 0, ∀ᵐ x ∂m, a ≤ measureDensity (v n) m x) ∧
      ∀ᵐ x ∂m, measureDensity (v n) m x ≤ R n ^ 2 := by
    induction n with
    | zero =>
      have hinit : u ≤ R 0 ^ 2 := by simp [R, Real.sq_sqrt hbase.le]
      exact ⟨hμ, ⟨ℓ, hℓ, hρ.mono fun _ h ↦ h.1⟩, hρ.mono fun _ h ↦ h.2.trans hinit⟩
    | succ j ih =>
      obtain ⟨hac, ⟨a, ha, hlo⟩, hhi⟩ := ih (Nat.le_of_succ_le hn)
      have hstep := hsteps j hn
      have hpos := ne_zero_of_density_pos m hm (hlo.mono fun _ hx ↦ ha.trans_le hx)
      let c := R (j + 1) ^ 2
      let e := derivWithin E (Ioi c) c
      have hc : 0 < c := sq_pos_of_pos (hR _)
      have he : IsEnergySubgradient E c e := hE.rightDeriv_supports hc
      have hemin : -K / R (j + 1) ≤ e := by
        simpa only [c, Real.sqrt_sq (hR _).le] using hslope c (hthreshold _)
      obtain ⟨hden, hbound⟩ := cp_density_hk_quadratic_step (hR j) (hR (j + 1)) hτ hK (hsucc j) hemin
      have hu := cp_density_hk_upper m hE hτ hpos hac hstep (sq_nonneg _) hhi hc he hden
      rw [max_eq_left hbound] at hu
      have hl := cp_density_hk_lower m hE hτ hpos hac hstep ha hlo hℓ hel
      have hd : 0 < 1 + 2 * τ * max eℓ 0 := by positivity
      exact ⟨cp_nouphill_ac_hk m hE hτ _ _ hpos hac hstep,
        ⟨_, lt_min hℓ (div_pos ha (sq_pos_of_pos hd)), hl⟩, hu⟩
  exact fun n hn ↦ ⟨(band n hn).1, (band n hn).2.2⟩

/-- A SHK step preserves the density bounds for any nonnegative upper bound. Taking the
lower bound to be zero allows vacuum in the initial density (codex). -/
theorem cp_density_shk_of_nonneg_cap (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ)
    {μ ν : SHKMeasure X}
    (hμ : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν)
    {ℓ u : ℝ} (hu : 0 ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ u) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ u := by
  have hν := cp_nouphill_ac_shk m hE hτ μ ν hμ hstep
  refine ⟨hν, density_bounds_of_equal_mass_minimality m hE (μ := μ.toHKMeasure) (ν := ν.toHKMeasure) hμ hν ?_
    (shk_step_minimalAtMass m hE hτ μ ν hμ hstep).2 ?_ hu hρ⟩
  · change μ.toProbabilityMeasure.toMeasure.real univ = ν.toProbabilityMeasure.toMeasure.real univ
    simp only [probReal_univ]
  · exact fun _ hP hopt o ↦ cp_nouphill_plan_shk m hE hτ hμ hstep hP hopt o Filter.EventuallyEq.rfl

/-- Proposition 5.7. Every SHK minimising step from a positive bounded density preserves
both bounds exactly, for arbitrary positive step size. -/
theorem cp_density_shk (hE : IsEnergyDensity E) {τ : ℝ} (hτ : 0 < τ) {μ ν : SHKMeasure X}
    (hμ : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν)
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ u) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity ν.toHKMeasure m x ∧ measureDensity ν.toHKMeasure m x ≤ u :=
  cp_density_shk_of_nonneg_cap m hE hτ hμ hstep (hℓ.le.trans hℓu) hρ

/-- Every member of a supplied SHK sequence stays in the original density interval,
including the initial member. The positive time steps can vary with the index. -/
theorem cp_density_shk_iter (hE : IsEnergyDensity E) {N : ℕ} (τ : ℕ → ℝ)
    (hτ : ∀ j < N, 0 < τ j) (v : ℕ → SHKMeasure X) (hμ : (v 0).toProbabilityMeasure.toMeasure ≪ m)
    (hsteps : ∀ j < N, IsMMStep (fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) (τ j) (v j) (v (j + 1)))
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity (v 0).toHKMeasure m x ∧
      measureDensity (v 0).toHKMeasure m x ≤ u) :
    ∀ n ≤ N, (v n).toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, ℓ ≤ measureDensity (v n).toHKMeasure m x ∧ measureDensity (v n).toHKMeasure m x ≤ u := by
  intro n
  induction n with
  | zero => exact fun _ ↦ ⟨hμ, hρ⟩
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    obtain ⟨hac, hband⟩ := ih hn'.le
    exact cp_density_shk m hE (hτ n hn') hac (hsteps n hn') hℓ hℓu hband

open Filter Topology

/-- One HK step in Lemma 5.22. A supporting slope at one and the positivity of its
denominator suffice to produce a positive lower and a finite upper density bound. -/
theorem cp_recovery_hk_step_bounds (hE : IsEnergyDensity E) (hm : m univ ≠ 0)
    {y z : HKMeasure X} {ℓ u τ e : ℝ} (hℓ : 0 < ℓ) (ht : 0 < τ)
    (hac : y.toFiniteMeasure.toMeasure ≪ m)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity y m x ∧ measureDensity y m x ≤ u)
    (he : IsEnergySubgradient E 1 e) (hden : 0 < 1 + 2 * τ * e)
    (hstep : IsMMStep (fun v ↦ relaxedEnergy E hE m v (energyNegative_ne_top_of_finite_reference hE m v))
      τ y z) : z.toFiniteMeasure.toMeasure ≪ m ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᵐ x ∂m, a ≤ measureDensity z m x ∧ measureDensity z m x ≤ b := by
  have hlow := hband.mono fun _ h ↦ h.1
  have hpos := ne_zero_of_density_pos m hm (hlow.mono fun _ h ↦ hℓ.trans_le h)
  have hlo := cp_density_hk_lower m hE ht hpos hac hstep hℓ hlow zero_lt_one he
  have hhi := cp_density_hk_upper m hE ht hpos hac hstep (c := max u 0) (le_max_right _ _)
    (hband.mono fun _ h ↦ h.2.trans (le_max_left _ _)) zero_lt_one he hden
  have hplus : 0 < 1 + 2 * τ * max e 0 := by positivity
  exact ⟨cp_nouphill_ac_hk m hE ht _ _ hpos hac hstep, _, _,
    lt_min zero_lt_one (div_pos hℓ (sq_pos_of_pos hplus)),
    (min_le_left _ _).trans (le_max_left _ _), hlo.and hhi⟩

set_option maxHeartbeats 800000 in
/-- The variational stage of Lemma 5.22 on actual compact HK. A prepared sequence
with positive bounded densities can be regularised to finite slope while recovering
the limiting measure and its energy. The new density interval may depend on the step. -/
theorem cp_recovery_hk_from_bounded_densities [CompactSpace X] (hE : IsEnergyDensity E)
    (hm : m univ ≠ 0) {μ : HKMeasure X} (y : ℕ → HKMeasure X) (ℓ u : ℕ → ℝ)
    (hac : ∀ n, (y n).toFiniteMeasure.toMeasure ≪ m) (hℓ : ∀ n, 0 < ℓ n)
    (hband : ∀ n, ∀ᵐ x ∂m, ℓ n ≤ measureDensity (y n) m x ∧ measureDensity (y n) m x ≤ u n)
    (hy : Tendsto y atTop (𝓝 μ)) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z (energyNegative_ne_top_of_finite_reference hE m z)
    Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ μ)) →
    ∃ z : ℕ → HKMeasure X, (∀ n, (z n).toFiniteMeasure.toMeasure ≪ m ∧
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᵐ x ∂m, a ≤ measureDensity (z n) m x ∧
        measureDensity (z n) m x ≤ b) ∧ metricSlope φ (z n) < ⊤ ∧ φ (z n) ≤ φ (y n)) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ hφy
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE
  have hbot : NeverBot φ := fun v ↦ relaxedEnergy_ne_bot _ hE m v _
  have hyfin (n : ℕ) : y n ∈ dom φ := relaxedEnergy_lt_top_of_bounded_density m hE _ (hac n)
    ((hband n).mono fun _ h ↦ h.2)
  obtain ⟨s, hs, hsteps⟩ := exists_uniform_hk_steps_of_compact_mass_sets m hE
    (fun R ↦ (HKMeasure.narrowHomeomorph (X := X)).isCompact_preimage.mpr
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X R)) hlsc
  let e := derivWithin E (Ioi 1) 1
  have he : IsEnergySubgradient E 1 e := hE.rightDeriv_supports zero_lt_one
  let Good (_ : ℕ) (z : HKMeasure X) := z.toFiniteMeasure.toMeasure ≪ m ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ᵐ x ∂m, a ≤ measureDensity z m x ∧ measureDensity z m x ≤ b
  obtain ⟨z, hz, hzμ, hφz⟩ := finiteSlope_recovery_of_bounded_steps (φ := φ) (Good := Good)
    hbot hlsc hyfin hy hφy (by
      intro n
      let k := 1 / (4 * (|e| + 1))
      have hk : 0 < k := by dsimp [k]; positivity
      refine ⟨min s k, lt_min hs hk, fun t ht hts ↦ ?_⟩
      obtain ⟨z, hstep⟩ := hsteps t ht (hts.trans (min_le_left _ _)) (y n)
      have hden : 0 < 1 + 2 * t * e := by
        have hsmall := (le_div_iff₀ (by positivity : 0 < 4 * (|e| + 1))).mp
          (hts.trans (min_le_right s k))
        have he' := mul_le_mul_of_nonneg_left (neg_abs_le e) (by positivity : 0 ≤ 2 * t)
        nlinarith only [hsmall, he', ht]
      exact ⟨z, hstep, cp_recovery_hk_step_bounds m hE hm (hℓ n) ht (hac n) (hband n) he hden hstep⟩)
  exact ⟨z, fun n ↦ ⟨(hz n).1.1, (hz n).1.2, (hz n).2⟩, hzμ, hφz⟩

set_option maxHeartbeats 800000 in
/-- The variational stage of Lemma 5.22 on actual compact SHK. Every positive interval
of a prepared approximation is preserved, including a common prescribed upper bound. -/
theorem cp_recovery_shk_from_bounded_densities [CompactSpace X] (hE : IsEnergyDensity E)
    {μ : SHKMeasure X} (y : ℕ → SHKMeasure X) (ℓ u : ℕ → ℝ)
    (hac : ∀ n, (y n).toProbabilityMeasure.toMeasure ≪ m)
    (hℓ : ∀ n, 0 < ℓ n) (hℓu : ∀ n, ℓ n ≤ u n)
    (hband : ∀ n, ∀ᵐ x ∂m, ℓ n ≤ measureDensity (y n).toHKMeasure m x ∧
      measureDensity (y n).toHKMeasure m x ≤ u n)
    (hy : Tendsto y atTop (𝓝 μ)) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ μ)) →
    ∃ z : ℕ → SHKMeasure X, (∀ n, (z n).toProbabilityMeasure.toMeasure ≪ m ∧
      (∀ᵐ x ∂m, ℓ n ≤ measureDensity (z n).toHKMeasure m x ∧
        measureDensity (z n).toHKMeasure m x ≤ u n) ∧
      metricSlope φ (z n) < ⊤ ∧ φ (z n) ≤ φ (y n)) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ hφy
  have hlsc : LowerSemicontinuous φ := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE
  have hyfin (n : ℕ) : y n ∈ dom φ := relaxedEnergy_lt_top_of_bounded_density m hE _ (hac n)
    ((hband n).mono fun _ h ↦ h.2)
  let Good (n : ℕ) (z : SHKMeasure X) := z.toProbabilityMeasure.toMeasure ≪ m ∧
    ∀ᵐ x ∂m, ℓ n ≤ measureDensity z.toHKMeasure m x ∧ measureDensity z.toHKMeasure m x ≤ u n
  have hbot : NeverBot φ := fun v ↦ relaxedEnergy_ne_bot _ hE m v.toHKMeasure _
  obtain ⟨z, hz, hzμ, hφz⟩ := finiteSlope_recovery_of_bounded_steps (φ := φ) (Good := Good)
    hbot hlsc hyfin hy hφy (by
      intro n
      refine ⟨1, zero_lt_one, fun t ht _ ↦ ?_⟩
      obtain ⟨z, hs⟩ := exists_mmStep_of_compact hlsc t (y n)
      exact ⟨z, hs, cp_density_shk m hE ht (hac n) hs (hℓ n) (hℓu n) (hband n)⟩)
  exact ⟨z, fun n ↦ ⟨(hz n).1.1, (hz n).1.2, (hz n).2⟩, hzμ, hφz⟩

end MinimisingSteps

open Filter Topology

/-- On a compact metric base, every finite measure admits recovery in HK distance
and relaxed energy by measures of finite slope and positive, bounded density. -/
theorem cp_recovery_hk {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompactSpace X] (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (μ : HKMeasure X) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    ∃ z : ℕ → HKMeasure X,
      (∀ n, (∃ j, recoveryDensityClass m j (z n)) ∧ metricSlope φ (z n) < ⊤) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ ↦ μ, fun _ ↦ ⟨⟨0, recoveryDensityClass_of_isEmpty m 0 μ⟩, ?_⟩,
      tendsto_const_nhds, tendsto_const_nhds⟩
    exact (metricSlope_relaxedEnergy_eq_zero_of_isEmpty m hE μ).le.trans_lt (EReal.coe_lt_top 0)
  · have hm : m univ ≠ 0 := (isOpen_univ.measure_pos m univ_nonempty).ne'
    obtain ⟨p, hp⟩ := exists_recovery_partitions m
    let u (n : ℕ) := cellWeightBound (p n) μ.toFiniteMeasure
    obtain ⟨hprep, hlim, henergy⟩ := cellPreparation_spec m hE μ.toFiniteMeasure p hp 1 u
      (fun n i ↦ weight_le_cellWeightBound (p n) μ.toFiniteMeasure i)
    let y (n : ℕ) : HKMeasure X := ⟨cellPreparation m μ.toFiniteMeasure p 1 n⟩
    have hy : Tendsto y atTop (𝓝 μ) :=
      ((HKMeasure.narrowHomeomorph (X := X)).symm.continuous.tendsto μ.toFiniteMeasure).comp hlim
    obtain ⟨z, hz, hzμ, hφz⟩ := cp_recovery_hk_from_bounded_densities m hE hm y
      (fun n ↦ (recoveryMixWeight n : ℝ)) (fun n ↦ max (u n) 1)
      (fun n ↦ (hprep n).1) (fun n ↦ by exact_mod_cast recoveryMixWeight_pos n)
      (fun n ↦ by simpa only [NNReal.coe_one, mul_one] using (hprep n).2) hy henergy
    exact ⟨z, fun n ↦
      ⟨exists_recoveryDensityClass_of_bounds m (hz n).1 (hz n).2.1, (hz n).2.2.1⟩, hzμ, hφz⟩

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
variable (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ}

private theorem weight_le_of_probability_density_cap (p : PositiveCellPartition m)
    (μ : SHKMeasure X) {M : ℝ} (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hM : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) (i : Fin p.size) :
    (p.weight μ.toProbabilityMeasure.toMeasure i).toReal ≤ M := by
  let A := p.cell i
  have hpos : 0 < m.real A := ENNReal.toReal_pos (p.positive i).ne' (measure_ne_top _ _)
  change (μ.toProbabilityMeasure.toMeasure A / m A).toReal ≤ M
  rw [ENNReal.toReal_div]
  apply (div_le_iff₀ hpos).mpr
  calc
    _ = ∫ x in A, measureDensity μ.toHKMeasure m x ∂m :=
      (Measure.setIntegral_toReal_rnDeriv hac A).symm
    _ ≤ ∫ _ in A, M ∂m := integral_mono_ae Measure.integrable_toReal_rnDeriv.integrableOn
      (integrable_const _) (ae_restrict_of_ae hM)
    _ = _ := by simp [mul_comm]

private theorem recovery_shk_of_cell_weights [m.IsOpenPosMeasure]
    (hE : IsEnergyDensity E) (μ : SHKMeasure X) (p : ℕ → PositiveCellPartition m)
    (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i → y ∈ (p n).cell i →
      dist x y ≤ 1 / ((n : ℝ) + 1))
    (u : ℕ → ℝ) (hw : ∀ n i, ((p n).weight μ.toProbabilityMeasure.toMeasure i).toReal ≤ u n) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    ∃ z : ℕ → SHKMeasure X, (∀ n, (∃ j, recoveryDensityClass m j (z n).toHKMeasure) ∧
      metricSlope φ (z n) < ⊤ ∧ ∀ᵐ x ∂m,
        measureDensity (z n).toHKMeasure m x ≤ max (u n) (referenceProbabilityDensity m : ℝ)) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  let : Nonempty X := nonempty_of_isProbabilityMeasure (μ.toProbabilityMeasure : Measure X)
  have hm : m univ ≠ 0 := isOpen_univ.measure_ne_zero m univ_nonempty
  let c := referenceProbabilityDensity m
  let v := cellPreparation m μ.toProbabilityMeasure.toFiniteMeasure p c
  have hv (n : ℕ) : (v n).mass = 1 := by
    apply finiteMeasureMix_mass_one (recoveryMixWeight_le_one n)
    · change ((p n).average μ.toProbabilityMeasure.toMeasure univ).toNNReal = 1
      rw [PositiveCellPartition.average_mass, measure_univ]
      rfl
    · exact constantDensityFiniteMeasure_reference_mass_one m hm
  let y : ℕ → SHKMeasure X := fun n ↦ ⟨⟨(v n).toMeasure, ⟨by
    rw [← FiniteMeasure.ennreal_mass, hv, ENNReal.coe_one]⟩⟩⟩
  obtain ⟨hband, hvlim, hφv⟩ :=
    cellPreparation_spec m hE μ.toProbabilityMeasure.toFiniteMeasure p hmesh c u hw
  have hylim : Tendsto y atTop (𝓝 μ) := SHKMeasure.narrowHomeomorph.isInducing.tendsto_nhds_iff.mpr
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mpr hvlim)
  let ℓ (n : ℕ) := (recoveryMixWeight n : ℝ) * c
  have hℓ (n : ℕ) : 0 < ℓ n := mul_pos (show (0 : ℝ) < recoveryMixWeight n from recoveryMixWeight_pos n)
    (show (0 : ℝ) < c from referenceProbabilityDensity_pos m hm)
  have hℓu (n : ℕ) : ℓ n ≤ max (u n) (c : ℝ) := by
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_of_le_one_left c.coe_nonneg (show (recoveryMixWeight n : ℝ) ≤ 1 from
      recoveryMixWeight_le_one n)
  obtain ⟨z, hz, hzlim, hφz⟩ := cp_recovery_shk_from_bounded_densities m hE (μ := μ)
    y ℓ (fun n ↦ max (u n) (c : ℝ)) (fun n ↦ (hband n).1) hℓ hℓu
    (fun n ↦ (hband n).2) hylim hφv
  refine ⟨z, fun n ↦ ⟨?_, (hz n).2.2.1, (hz n).2.1.mono fun _ hx ↦ hx.2⟩, hzlim, hφz⟩
  exact exists_recoveryDensityClass_of_bounds m (hz n).1
    ⟨_, _, hℓ n, hℓu n, (hz n).2.1⟩

/-- Compact SHK recovery in distance and relaxed energy by positive bounded densities
with finite descending slope, for every input probability. -/
theorem cp_recovery_shk [m.IsOpenPosMeasure]
    (hE : IsEnergyDensity E) (μ : SHKMeasure X) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    ∃ z : ℕ → SHKMeasure X, (∀ n, (∃ j, recoveryDensityClass m j (z n).toHKMeasure) ∧
      metricSlope φ (z n) < ⊤) ∧ Tendsto z atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  intro φ
  obtain ⟨p, hmesh⟩ := exists_recovery_partitions m
  let μf := μ.toProbabilityMeasure.toFiniteMeasure
  obtain ⟨z, hz, hzlim, hφz⟩ := recovery_shk_of_cell_weights m hE μ p hmesh
    (fun n ↦ cellWeightBound (p n) μf) (fun n i ↦ weight_le_cellWeightBound (p n) μf i)
  exact ⟨z, fun n ↦ ⟨(hz n).1, (hz n).2.1⟩, hzlim, hφz⟩

/-- If the input probability density is at most `M`, all densities in the SHK
recovery sequence are at most the same real `M`. -/
theorem cp_recovery_shk_density_cap [m.IsOpenPosMeasure]
    (hE : IsEnergyDensity E) (μ : SHKMeasure X) {M : ℝ} (hac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hM : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    ∃ z : ℕ → SHKMeasure X, (∀ n, (∃ j, recoveryDensityClass m j (z n).toHKMeasure) ∧
      metricSlope φ (z n) < ⊤ ∧ ∀ᵐ x ∂m, measureDensity (z n).toHKMeasure m x ≤ M) ∧
      Tendsto z atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (z n)) atTop (𝓝 (φ μ)) := by
  obtain ⟨p, hmesh⟩ := exists_recovery_partitions m
  have hc := referenceProbabilityDensity_le_of_density_bound m μ hac hM
  simpa only [max_eq_left hc] using recovery_shk_of_cell_weights m hE μ p hmesh (fun _ ↦ M)
    (fun n ↦ weight_le_of_probability_density_cap m (p n) μ hac hM)

/-- On compact HK the positive bounded densities of finite descending slope are dense. -/
theorem cp_recovery_hk_dense [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) :
    let φ := fun v : HKMeasure X ↦ relaxedEnergy E hE m v
      (energyNegative_ne_top_of_finite_reference hE m v)
    Dense {v : HKMeasure X | (∃ j, recoveryDensityClass m j v) ∧ metricSlope φ v < ⊤} := by
  intro φ
  apply dense_of_recovering_sequence
  intro μ
  obtain ⟨z, hz, hlim, _⟩ := cp_recovery_hk m hE μ
  exact ⟨z, hz, hlim⟩

/-- On compact SHK the positive bounded probability densities of finite descending slope are dense. -/
theorem cp_recovery_shk_dense [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) :
    let φ := fun v : SHKMeasure X ↦ relaxedEnergy E hE m v.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m v.toHKMeasure)
    Dense {v : SHKMeasure X | (∃ j, recoveryDensityClass m j v.toHKMeasure) ∧ metricSlope φ v < ⊤} := by
  intro φ
  apply dense_of_recovering_sequence
  intro μ
  obtain ⟨z, hz, hlim, _⟩ := cp_recovery_shk m hE μ
  exact ⟨z, hz, hlim⟩

/-- Every finite measure lies in the HK closure of the energy domain. -/
theorem cp_recovery_hk_domain_closure [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) :
    closure (dom fun v : HKMeasure X ↦ relaxedEnergy E hE m v
      (energyNegative_ne_top_of_finite_reference hE m v)) = univ := by
  apply Dense.closure_eq
  apply (cp_recovery_hk_dense m hE).mono
  rintro v ⟨⟨j, hj⟩, _⟩
  exact recoveryDensityClass_energy_lt_top m hE hj

/-- Every probability lies in the SHK closure of the energy domain. -/
theorem cp_recovery_shk_domain_closure [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) :
    closure (dom fun v : SHKMeasure X ↦ relaxedEnergy E hE m v.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m v.toHKMeasure)) = univ := by
  apply Dense.closure_eq
  apply (cp_recovery_shk_dense m hE).mono
  rintro v ⟨⟨j, hj⟩, _⟩
  exact recoveryDensityClass_energy_lt_top m hE hj

/-- The affine-minorant part of the printed cutoff supplies a next minimiser from
every HK measure, including the last node of a partial scheme. -/
theorem cp_invariance_hk_next_step (hE : IsEnergyDensity E) {a b τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (hτ : 0 < τ) (hτa : τ ≤ 1 / (4 * a + 1)) (y : HKMeasure X) :
    ∃ z, IsMMStep (fun v ↦ relaxedEnergy E hE m v
      (energyNegative_ne_top_of_finite_reference hE m v)) τ y z := by
  have ht := (le_div_iff₀ (by positivity : 0 < 4 * a + 1)).mp hτa
  have hs : 2 * a * τ < 1 := by nlinarith only [ht, hτ]
  exact (exists_hk_step_of_compact_mass_sets m hE
    (fun R ↦ (HKMeasure.narrowHomeomorph (X := X)).isCompact_preimage.mpr
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X R))
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE) ha hb hbound hτ hs y).1

/-- The printed HK time threshold in Lemma 5.23 controls all partial schemes of
minimisers in a single density class up to the time horizon. -/
theorem cp_invariance_hk_density_bounds [m.IsOpenPosMeasure] (hE : IsEnergyDensity E)
    (j₀ : ℕ) {T ℓ a b eLo eHi : ℝ} (hT : 0 < T) (hℓ : 0 ≤ ℓ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (hsubLo : IsEnergySubgradient E (1 / ((j₀ : ℝ) + 2)) eLo)
    (hsubHi : IsEnergySubgradient E ((j₀ : ℝ) + 2) eHi) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let U := max (-eHi) 0
    let τstar := min 1 (min (1 / (4 * a + 1)) (min (1 / (2 * ℓ + 1)) (1 / (4 * U + 1))))
    ∃ j : ℕ, ∀ x₀ : HKMeasure X, recoveryDensityClass m j₀ x₀ →
      Horizon φ ℓ {z | recoveryDensityClass m j z} x₀ T τstar := by
  intro φ U τstar
  let L := max eLo 0
  let u := (j₀ : ℝ) + 2
  have hL : 0 ≤ L := le_max_right _ _
  have hU : 0 ≤ U := le_max_right _ _
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : 1 ≤ u := by dsimp [u]; linarith only [Nat.cast_nonneg (α := ℝ) j₀]
  have hτstar : 0 < τstar := lt_min one_pos (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hcuts : τstar ≤ 1 ∧ τstar ≤ 1 / (4 * a + 1) ∧
      τstar ≤ 1 / (2 * ℓ + 1) ∧ τstar ≤ 1 / (4 * U + 1) := by
    simpa only [τstar, le_min_iff] using (le_refl τstar)
  have hsmall : ℓ * τstar ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * ℓ + 1)).mp hcuts.2.2.1
    nlinarith only [h, hτstar]
  let j := ⌈u * max (Real.exp (4 * L * (T + 1))) (Real.exp (8 * U * (T + 1)))⌉₊
  have hj : u * max (Real.exp (4 * L * (T + 1))) (Real.exp (8 * U * (T + 1))) ≤
      (j : ℝ) + 2 := by
    exact (Nat.le_ceil _).trans (by linarith)
  have hjLo := (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le).trans hj
  have hjHi := (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.le).trans hj
  refine ⟨j, fun x₀ hx₀ ↦ ⟨hτstar, hcuts.1, hsmall, ?_⟩⟩
  intro τ hτ hτle v hv n hn hsteps
  refine ⟨?_, fun _ ↦ cp_invariance_hk_next_step m hE ha hb hbound hτ (hτle.trans hcuts.2.1) _⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact recoveryDensityClass_of_isEmpty m j (v n)
  · have hm : m univ ≠ 0 := (isOpen_univ.measure_pos m univ_nonempty).ne'
    have hinit : recoveryDensityClass m j₀ (v 0) := hv ▸ hx₀
    have htU := (le_div_iff₀ (by positivity : 0 < 4 * U + 1)).mp (hτle.trans hcuts.2.2.2)
    have hquarter : τ * U ≤ 1 / 4 := by nlinarith only [htU, hτ]
    have hden : 2 * τ * U < 1 := by nlinarith only [hquarter]
    have hdens := cp_density_hk_iter m hE hτ hm v hinit.1 hsteps
      (one_div_pos.mpr hu) ((div_le_self zero_le_one hu₁).trans hu₁)
      hinit.2 hsubLo hsubHi hden n le_rfl
    have hnτ : (n : ℝ) * τ ≤ T + 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le).trans
        (ceil_mul_le hτ (hτle.trans hcuts.1) hT.le)
    have hlo : 1 / ((j : ℝ) + 2) ≤ 1 / u * Real.exp (-4 * L * (n : ℝ) * τ) := by
      calc
        _ ≤ 1 / (u * Real.exp (4 * L * (T + 1))) := one_div_le_one_div_of_le (by positivity) hjLo
        _ = 1 / u * Real.exp (-(4 * L * (T + 1))) := by rw [Real.exp_neg, one_div, one_div, mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left hnτ hL])) (one_div_pos.mpr hu).le
    have hhi : u * Real.exp (8 * U * (n : ℝ) * τ) ≤ (j : ℝ) + 2 := by
      apply le_trans _ hjHi
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hnτ hU])) hu.le
    exact ⟨hdens.1, (hdens.2.2 hquarter).mono fun _ hx ↦ ⟨hlo.trans hx.1, hx.2.trans hhi⟩⟩

/-- Every partial SHK scheme stays in its initial density interval and admits a next
minimiser. This holds at any positive step size and at the last supplied index. -/
theorem cp_invariance_shk_density_step (hE : IsEnergyDensity E) {j₀ : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (U : ℕ → SHKMeasure X) (hU : recoveryDensityClass m j₀ (U 0).toHKMeasure) (n : ℕ) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    (∀ k < n, IsMMStep φ τ (U k) (U (k + 1))) →
      recoveryDensityClass m j₀ (U n).toHKMeasure ∧ ∃ V, IsMMStep φ τ (U n) V := by
  intro φ hsteps
  have hpos : (0 : ℝ) < (j₀ : ℝ) + 2 := by positivity
  have hinterval : 1 / ((j₀ : ℝ) + 2) ≤ (j₀ : ℝ) + 2 := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) j₀, sq_nonneg (j₀ : ℝ)]
  exact ⟨cp_density_shk_iter m hE (fun _ ↦ τ) (fun _ _ ↦ hτ) U hU.1 hsteps
    (one_div_pos.mpr hpos) hinterval hU.2 n le_rfl,
    exists_mmStep_of_compact (LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE) τ (U n)⟩

/-- The SHK density class alone is invariant at the cutoff printed in Lemma 5.23,
and each partial scheme on the horizon extends by an exact minimising step. -/
theorem cp_invariance_shk_threshold (hE : IsEnergyDensity E) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {j₀ : ℕ} {μ : SHKMeasure X} (hμ : recoveryDensityClass m j₀ μ.toHKMeasure) (T : ℝ) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    Horizon φ ℓ {z : SHKMeasure X | recoveryDensityClass m j₀ z.toHKMeasure}
      μ T (min 1 (1 / (2 * ℓ + 1))) := by
  intro φ
  have hd : 0 < 2 * ℓ + 1 := by positivity
  refine ⟨lt_min zero_lt_one (one_div_pos.mpr hd), min_le_left _ _, ?_, ?_⟩
  · calc
      ℓ * min 1 (1 / (2 * ℓ + 1)) ≤ ℓ * (1 / (2 * ℓ + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hℓ
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hd]; linarith
  · intro τ hτ _ U hU n _ hsteps
    have hinit : recoveryDensityClass m j₀ (U 0).toHKMeasure := hU ▸ hμ
    obtain ⟨hn, hnext⟩ := cp_invariance_shk_density_step m hE hτ U hinit n hsteps
    exact ⟨hn, fun _ ↦ hnext⟩

/-- The HK regular sets of `cp:eq-Aj` are invariant at the exact printed time cutoff,
uniformly in the initial measure and every partial choice of minimisers. The lower affine
bound and supporting slopes are explicit so that the caller can retain their chosen cutoff. -/
theorem cp_invariance_hk_regular_horizon [m.IsOpenPosMeasure] (hE : IsEnergyDensity E)
    (j₀ : ℕ) {lam T a b eLo eHi : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbound : ∀ c : ℝ, 0 ≤ c → -a * c - b ≤ E c)
    (hsubLo : IsEnergySubgradient E (1 / ((j₀ : ℝ) + 2)) eLo)
    (hsubHi : IsEnergySubgradient E ((j₀ : ℝ) + 2) eHi) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let dens := fun j ↦ {z : HKMeasure X | recoveryDensityClass m j z}
    let ℓ := ell lam
    let U := max (-eHi) 0
    let τstar := min 1 (min (1 / (4 * a + 1)) (min (1 / (2 * ℓ + 1)) (1 / (4 * U + 1))))
    WeaklyGeodesicallyConvex φ lam → ∃ j : ℕ, ∀ x₀ ∈ regularSet φ dens j₀,
      Horizon φ ℓ (regularSet φ dens j) x₀ T τstar := by
  intro φ dens ℓ U τstar hw
  obtain ⟨j₁, hD⟩ := cp_invariance_hk_density_bounds m hE j₀ hT (ell_nonneg lam)
    ha hb hbound hsubLo hsubHi
  refine ⟨max j₁ ⌈Real.exp (2 * ℓ * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊, fun x₀ hx₀ ↦ ?_⟩
  exact cp_invariance_horizon_of_weak (fun z ↦ relaxedEnergy_ne_bot _ hE m z _)
    (recoveryDensityClass_mono m)
    (fun _ _ hz ↦ recoveryDensityClass_energy_lt_top m hE hz) hw hx₀ hT.le (hD x₀ hx₀.1)

/-- The SHK regular sets of `cp:eq-Aj` are invariant at the exact printed cutoff.
The same initial density band is preserved, and only the regular-set index needed to absorb
the exponential slope bound is enlarged. -/
theorem cp_invariance_shk_regular_horizon (hE : IsEnergyDensity E) (j₀ : ℕ)
    {lam T : ℝ} (hT : 0 ≤ T) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ lam → ∀ x₀ ∈ regularSet φ dens j₀,
      Horizon φ (ell lam)
        (regularSet φ dens
          (max j₀ ⌈Real.exp (2 * ell lam * (T + 1)) * ((j₀ : ℝ) + 2)⌉₊))
        x₀ T (min 1 (1 / (2 * ell lam + 1))) := by
  intro φ dens hw x₀ hx₀
  have hmono : Monotone dens := by
    intro i j hij z hz
    exact recoveryDensityClass_mono m hij hz
  have hdom : ∀ j, dens j ⊆ dom φ := by
    intro j z hz
    exact recoveryDensityClass_energy_lt_top m hE (μ := z.toHKMeasure) hz
  exact cp_invariance_horizon_of_weak (φ := φ) (dens := dens)
    (fun z ↦ relaxedEnergy_ne_bot _ hE m z.toHKMeasure _)
    hmono hdom hw hx₀ hT
    (cp_invariance_shk_threshold m hE (ell_nonneg lam) hx₀.1 T)

/-- **Lemma `cp:invariance`, HK, without (A1).** For the actual relaxed energy of any
admissible density that is weakly geodesically `λ`-convex, the printed regular sets are nested
and satisfy (A2) and (A3). No density, minimiser, or recovery interface is assumed. -/
theorem cp_invariance_hk [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let dens := fun j ↦ {z : HKMeasure X | recoveryDensityClass m j z}
    WeaklyGeodesicallyConvex φ lam →
      Monotone (regularSet φ dens) ∧ RegularSetA2 φ dens ∧ RegularSetA3 φ dens := by
  intro φ dens hw
  have hmono : Monotone dens := recoveryDensityClass_mono m
  refine ⟨cp_invariance_mono hmono, ?_, cp_invariance_A3 hmono (fun x _ ↦ cp_recovery_hk m hE x)⟩
  apply cp_invariance_A2 (fun z ↦ relaxedEnergy_ne_bot _ hE m z _) hmono
    (fun _ _ hz ↦ recoveryDensityClass_energy_lt_top m hE hz) hw
  intro j₀ x₀ hx₀ T hT
  obtain ⟨a₀, b₀, ha₀, hb₀, hbound₀⟩ := hE.exists_nonpos_affine_minorant
  have hbound : ∀ c : ℝ, 0 ≤ c → -(-a₀) * c - (-b₀) ≤ E c := by
    intro c hc
    simpa only [neg_neg, sub_neg_eq_add] using hbound₀ c hc
  have hLo : IsEnergySubgradient E (1 / ((j₀ : ℝ) + 2))
      (derivWithin E (Ioi (1 / ((j₀ : ℝ) + 2))) (1 / ((j₀ : ℝ) + 2))) :=
    hE.rightDeriv_supports (by positivity)
  have hHi : IsEnergySubgradient E ((j₀ : ℝ) + 2)
      (derivWithin E (Ioi ((j₀ : ℝ) + 2)) ((j₀ : ℝ) + 2)) :=
    hE.rightDeriv_supports (by positivity)
  obtain ⟨j, hD⟩ := cp_invariance_hk_density_bounds m hE j₀ hT (ell_nonneg lam)
    (neg_nonneg.mpr ha₀) (neg_nonneg.mpr hb₀) hbound hLo hHi
  exact ⟨j, _, hD x₀ hx₀⟩

/-- **Lemma `cp:invariance`, SHK, without (A1).** For the actual probability energy of any
admissible density that is weakly geodesically `λ`-convex, the printed regular sets are nested
and satisfy (A2) and (A3). No density, minimiser, or recovery interface is assumed. -/
theorem cp_invariance_shk [m.IsOpenPosMeasure] (hE : IsEnergyDensity E) {lam : ℝ} :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ lam →
      Monotone (regularSet φ dens) ∧ RegularSetA2 φ dens ∧ RegularSetA3 φ dens := by
  intro φ dens hw
  have hmono : Monotone dens := fun _ _ hij _ hz ↦ recoveryDensityClass_mono m hij hz
  have hdom : ∀ j, dens j ⊆ dom φ := by
    intro j z hz
    exact recoveryDensityClass_energy_lt_top m hE (μ := z.toHKMeasure) hz
  refine ⟨cp_invariance_mono hmono, ?_, cp_invariance_A3 hmono (fun x _ ↦ cp_recovery_shk m hE x)⟩
  apply cp_invariance_A2 (φ := φ) (dens := dens)
    (fun z ↦ relaxedEnergy_ne_bot _ hE m z.toHKMeasure _) hmono hdom hw
  intro j₀ x₀ hx₀ T _
  exact ⟨j₀, _, cp_invariance_shk_threshold m hE (ell_nonneg lam) hx₀ T⟩

end EVIPaper.Sec5
