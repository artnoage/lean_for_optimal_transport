module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTargetVariation
public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.M.AffineMinorants
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.R.PotentialEnergy
public import EVIPaper.Found.R.ProfileTargetVariation
public import EVIPaper.Sec5.Scheme
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Target variations where the reference density is positive

Scaling the target on a Borel set away from its singular part gives a localized
inequality for a general convex energy. Testing all positive rational scales
recovers its subgradient at every occupied diffuse site up to a null set.
Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal Classical

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

private theorem measureDensity_scale_on (m : Measure X) [IsFiniteMeasure m]
    (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A) (c : ℝ≥0) :
    ∀ᵐ x ∂m, measureDensity ⟨scaleTargetOn ν.toFiniteMeasure A c⟩ m x =
      if x ∈ A then (c : ℝ) * measureDensity ν m x else measureDensity ν m x := by
  classical
  filter_upwards [toReal_rnDeriv_add_smul m (ν.toFiniteMeasure.toMeasure.restrict Aᶜ)
    (ν.toFiniteMeasure.toMeasure.restrict A) c, measureDensity_restrict_ae ν m hA.compl,
    measureDensity_restrict_ae ν m hA] with x hadd hoff hon
  change measureDensity ⟨scaleTargetOn ν.toFiniteMeasure A c⟩ m x =
    measureDensity ⟨ν.toFiniteMeasure.restrict Aᶜ⟩ m x +
      (c : ℝ) * measureDensity ⟨ν.toFiniteMeasure.restrict A⟩ m x at hadd
  rw [hadd, hoff, hon]
  by_cases hx : x ∈ A <;> simp [hx]

private theorem singularMass_scale_diffuse (m : Measure X) [IsFiniteMeasure m]
    (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A)
    (hσ : (ν.toFiniteMeasure.toMeasure.singularPart m) A = 0) (c : ℝ≥0) :
    singularMass m ⟨scaleTargetOn ν.toFiniteMeasure A c⟩ = singularMass m ν := by
  let σ := ν.toFiniteMeasure.toMeasure.singularPart m
  have hz : σ.restrict A = 0 := Measure.restrict_eq_zero.mpr hσ
  have hcomp : σ.restrict Aᶜ = σ := by
    simpa only [hz, zero_add] using (Measure.restrict_add_restrict_compl (μ := σ) hA)
  change ((ν.toFiniteMeasure.toMeasure.restrict Aᶜ + c • ν.toFiniteMeasure.toMeasure.restrict A
    ).singularPart m) univ = σ univ
  rw [Measure.singularPart_add, Measure.singularPart_smul, Measure.singularPart_restrict _ _ hA,
    Measure.singularPart_restrict _ _ hA.compl, hz, smul_zero, add_zero, hcomp]

private theorem integral_scale_target (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A)
    (c : ℝ≥0) {V : X → ℝ} (hi : Integrable V ν.toFiniteMeasure.toMeasure) :
    (∫ x, V x ∂(scaleTargetOn ν.toFiniteMeasure A c).toMeasure) =
      (∫ x, V x ∂ν.toFiniteMeasure.toMeasure) + (c - 1) * ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure := by
  change (∫ x, V x ∂(ν.toFiniteMeasure.toMeasure.restrict Aᶜ + c • ν.toFiniteMeasure.toMeasure.restrict A)) = _
  rw [integral_add_measure hi.integrableOn hi.integrableOn.smul_measure_nnreal, integral_smul_nnreal_measure,
    ← integral_add_compl hA hi]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- On a set carrying no singular target mass, multiplying the target by `c`
changes the internal energy by the integral of the density increment on that
set. The formula includes infinite recession and allows singular mass elsewhere. -/
theorem relaxedEnergyWithPotential_scale_diffuse (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) (ν : HKMeasure X)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    {A : Set X} (hA : MeasurableSet A) (hσ : (ν.toFiniteMeasure.toMeasure.singularPart m) A = 0)
    (c : ℝ≥0) (hcI : IntegrableOn (fun x ↦ E (c * measureDensity ν m x)) A m) :
    relaxedEnergyWithPotential hE m V ⟨scaleTargetOn ν.toFiniteMeasure A c⟩ =
      relaxedEnergyWithPotential hE m V ν +
      (((∫ x in A, E (c * measureDensity ν m x) - E (measureDensity ν m x) ∂m) +
        (c - 1) * ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure : ℝ) : EReal) := by
  classical
  let η : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
  have hiV (θ : HKMeasure X) : Integrable V θ.toFiniteMeasure.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := relaxedEnergyWithPotential_integrable_density hE m (hiV ν) hfinite
  have hs := measureDensity_scale_on m ν hA c
  have hon : (fun x ↦ E (measureDensity η m x)) =ᵐ[m.restrict A]
      fun x ↦ E (c * measureDensity ν m x) := by
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem hA] with x hx ha
    exact congrArg E (hx.trans (ite_eq_left ha))
  have hoff : (fun x ↦ E (measureDensity η m x)) =ᵐ[m.restrict Aᶜ]
      fun x ↦ E (measureDensity ν m x) := by
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem hA.compl] with x hx ha
    exact congrArg E (hx.trans (ite_eq_right ha))
  have hiη : Integrable (fun x ↦ E (measureDensity η m x)) m := by
    have ha := hcI.integrable.congr hon.symm
    have hb := hi.integrableOn.congr hoff.symm
    simpa only [Measure.restrict_add_restrict_compl hA] using ha.add_measure hb
  have hI : (∫ x, E (measureDensity η m x) ∂m) = (∫ x, E (measureDensity ν m x) ∂m) +
      ∫ x in A, E (c * measureDensity ν m x) - E (measureDensity ν m x) ∂m := by
    rw [← integral_add_compl hA hiη, ← integral_add_compl hA hi, integral_congr_ae hon,
      integral_congr_ae hoff, integral_sub hcI hi.integrableOn]
    ring
  change relaxedEnergyWithPotential hE m V η = _
  rw [relaxedEnergyWithPotential_eq_integrals_add_singular hE m η (hiV η) hiη, relaxedEnergyWithPotential_eq_integrals_add_singular hE m ν (hiV ν) hi,
    singularMass_scale_diffuse m ν hA hσ c, hI, integral_scale_target ν hA c (hiV ν)]
  simp only [EReal.coe_add]
  ac_rfl

private theorem scale_diffuse_minimality (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hσ : (ν.toFiniteMeasure.toMeasure.singularPart m) A = 0)
    (c : ℝ≥0) (hc : c ≠ 0) (hcI : IntegrableOn (fun x ↦ E (c * measureDensity ν m x)) A m) :
    0 ≤ 2 * τ * (∫ x in A, E (c * measureDensity ν m x) - E (measureDensity ν m x) ∂m) +
      (c-1) * (ν.toFiniteMeasure.toMeasure.real A + 2*τ * ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure) -
        Real.log c * γ.toMeasure.snd.real A := by
  let η : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
  have hbot : NeverBot (relaxedEnergyWithPotential hE m V) := fun θ ↦
    EReal.add_ne_bot_iff.mpr ⟨relaxedEnergy_ne_bot _ _ _ _ _, E6.potentialEnergy_ne_bot V θ⟩
  have h0 : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  obtain ⟨hη0, hobj⟩ := objective_scaleTargetOn hA hc h0
  have hd := ENNReal.toReal_mono hη0 (hkDistance_sq_le_objective μ.toFiniteMeasure η.toFiniteMeasure γ)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), hobj, hopt, ENNReal.toReal_ofReal (sq_nonneg _)] at hd
  have he := relaxedEnergyWithPotential_scale_diffuse hE m hV ν hfinite hA hσ c hcI
  change relaxedEnergyWithPotential hE m V η = _ at he
  have hdom : relaxedEnergyWithPotential hE m V η < ⊤ := by
    rw [he]
    exact EReal.add_lt_top hfinite.ne (EReal.coe_ne_top _)
  have hm := mmStep_toReal_le hstep hbot hfinite hdom
  change _ + hkDistance μ ν ^ 2 / (2*τ) ≤ (relaxedEnergyWithPotential hE m V η).toReal +
    hkDistance μ η ^ 2 / (2*τ) at hm
  rw [he, EReal.toReal_add hfinite.ne (hbot ν) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe] at hm
  have hgain : -((∫ x in A, E (c * measureDensity ν m x) - E (measureDensity ν m x) ∂m) +
      (c-1) * ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure) ≤ (hkDistance μ η ^ 2 - hkDistance μ ν ^ 2)/(2*τ) := by
    rw [sub_div]
    linarith only [hm]
  have h := (le_div_iff₀ (by positivity : 0 < 2*τ)).mp hgain
  change hkDistance μ η ^ 2 ≤ _ at hd
  nlinarith only [h, hd]

private theorem setIntegral_diffuse (ν : HKMeasure X) (m : Measure X) [IsFiniteMeasure m]
    {A : Set X} (hA : MeasurableSet A) (hσ : (ν.toFiniteMeasure.toMeasure.singularPart m) A = 0)
    (g : X → ℝ) :
    (∫ x in A, g x ∂ν.toFiniteMeasure.toMeasure) = ∫ x in A, measureDensity ν m x * g x ∂m := by
  have hres : ν.toFiniteMeasure.toMeasure.restrict A =
      (m.withDensity (ν.toFiniteMeasure.toMeasure.rnDeriv m)).restrict A := by
    have he := congrArg (fun θ : Measure X ↦ θ.restrict A)
      (Measure.haveLebesgueDecomposition_add ν.toFiniteMeasure.toMeasure m)
    simpa only [Measure.restrict_add, Measure.restrict_eq_zero.mpr hσ, zero_add] using he
  rw [hres]
  exact (setIntegral_withDensity_eq_setIntegral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)) g hA)

private theorem integrable_mul_density (ν : HKMeasure X) (m : Measure X) [IsFiniteMeasure m]
    {g : X → ℝ} (hg : Integrable g ν.toFiniteMeasure.toMeasure) :
    Integrable (fun x ↦ measureDensity ν m x * g x) m :=
  (integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _)).mp (hg.mono_measure (Measure.withDensity_rnDeriv_le _ _))

private def scaleGap (E : ℝ → ℝ) (τ r V v c : ℝ) : ℝ :=
  2*τ * (E (c*r) - E r) + (c-1) * (r + 2*τ * (r*V)) - Real.log c * (r*v)

/-- Extract the scalar variation at a fixed scale by testing measurable subsets
of the diffuse carrier where the scaled internal energy is integrable. -/
private theorem scaleGap_ae_nonneg (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    (c : ℝ≥0) (hc : c ≠ 0) :
    ∀ᵐ x ∂m, 0 ≤ scaleGap E τ (measureDensity ν m x) (V x)
      ((γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure.toMeasure x).toReal) c := by
  let r := measureDensity ν m
  let v := fun x ↦ (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure.toMeasure x).toReal
  let T := LSC.carrier ν.toFiniteMeasure.toMeasure m
  let D := fun n : ℕ ↦ T ∩ {x | ‖E (c * r x)‖ ≤ (n : ℝ)}
  have hm : Measurable (fun x ↦ E (c * r x)) := by
    have hcont : Continuous (fun s : Ici (0 : ℝ) ↦ E s) :=
      continuousOn_iff_continuous_domRestrict.mp (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero)
    have hm' : Measurable (fun x ↦ (⟨c * r x, mul_nonneg c.2 (measureDensity_nonneg ν m x)⟩ : Ici (0 : ℝ))) :=
      (measurable_const.mul (measureDensity_measurable ν m)).subtype_mk
    exact hcont.measurable.comp hm'
  have hD (n) : MeasurableSet (D n) := (LSC.measurableSet_carrier _ _).inter
    (measurableSet_le hm.norm measurable_const)
  have hVν : Integrable V ν.toFiniteMeasure.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEν := relaxedEnergyWithPotential_integrable_density hE m hVν hfinite
  have ir : Integrable r m := Measure.integrable_toReal_rnDeriv
  have irV := integrable_mul_density ν m hVν
  have irv := integrable_mul_density ν m (g := v) Measure.integrable_toReal_rnDeriv
  have h0 : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  have hac := (marginals_ac_of_objective_ne_top h0).2
  have onBand (n : ℕ) : ∀ᵐ x ∂m.restrict (D n), 0 ≤ scaleGap E τ (r x) (V x) (v x) c := by
    have hin : IntegrableOn (fun x ↦ E (c * r x)) (D n) m :=
      Integrable.of_bound hm.aestronglyMeasurable (n : ℝ) ((ae_restrict_mem (hD n)).mono fun _ hx ↦ hx.2)
    apply ae_nonneg_of_forall_setIntegral_nonneg
    · exact (((hin.sub hEν.integrableOn).const_mul (2*τ)).add
        ((ir.integrableOn.add (irV.integrableOn.const_mul (2*τ))).const_mul (c-1))).sub
          (irv.integrableOn.const_mul (Real.log c))
    intro B hB _
    let A := B ∩ D n
    have ha : MeasurableSet A := hB.inter (hD n)
    have hσ : (ν.toFiniteMeasure.toMeasure.singularPart m) A = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2.1) (Measure.mutuallySingular_singularPart ν.toFiniteMeasure.toMeasure m).measure_nullSet
    have hiA : IntegrableOn (fun x ↦ E (c * r x)) A m := hin.mono_set inter_subset_right
    have hmass : ν.toFiniteMeasure.toMeasure.real A = ∫ x in A, r x ∂m := by
      simpa [r] using setIntegral_diffuse ν m ha hσ (fun _ ↦ (1 : ℝ))
    have hj : γ.toMeasure.snd.real A = ∫ x in A, r x * v x ∂m :=
      (Measure.setIntegral_toReal_rnDeriv hac A).symm.trans (setIntegral_diffuse ν m ha hσ v)
    have h := scale_diffuse_minimality hE m hV hτ hstep hfinite hopt ha hσ c hc hiA
    rw [hmass, setIntegral_diffuse ν m ha hσ V, hj] at h
    rw [Measure.restrict_restrict hB]
    change 0 ≤ ∫ x in A, scaleGap E τ (r x) (V x) (v x) c ∂m
    have iE : IntegrableOn (fun x ↦ 2*τ*(E (c*r x) - E (r x))) A m :=
      (hiA.sub hEν.integrableOn).const_mul (2*τ)
    have iV : IntegrableOn (fun x ↦ 2*τ*(r x * V x)) A m := irV.integrableOn.const_mul (2*τ)
    have iM : IntegrableOn (fun x ↦ ((c : ℝ)-1)*(r x+2*τ*(r x*V x))) A m :=
      (ir.integrableOn.add iV).const_mul _
    have iJ : IntegrableOn (fun x ↦ Real.log c * (r x * v x)) A m :=
      irv.integrableOn.const_mul _
    unfold scaleGap
    have hsplit := integral_sub (iE.add iM) iJ
    simp only [Pi.add_apply] at hsplit
    rw [hsplit, integral_add iE iM]
    simp only [integral_const_mul, integral_add ir.integrableOn iV]
    exact h
  filter_upwards [LSC.ae_mem_carrier ν.toFiniteMeasure.toMeasure m,
    ae_all_iff.mpr (fun n ↦ (ae_restrict_iff' (hD n)).mp (onBand n))] with x hx hall
  obtain ⟨n, hn⟩ := exists_nat_ge ‖E (c * r x)‖
  exact hall n ⟨hx, hn⟩

private theorem subgradient_of_scaleGap {τ r V v : ℝ} (hE : IsEnergyDensity E)
    (hτ : 0 < τ) (hr : 0 < r) (hq : ∀ q : ℚ, 0 < (q : ℝ) → 0 ≤ scaleGap E τ r V v q) :
    IsEnergySubgradient E r ((v-1)/(2*τ) - V) := by
  have hall (c : ℝ) (hc : 0 < c) : 0 ≤ scaleGap E τ r V v c := by
    have hEc : ContinuousAt E (c*r) :=
      (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).continuousAt
        (Ici_mem_nhds (mul_pos hc hr))
    have hcomp : ContinuousAt (fun t : ℝ ↦ E (t*r)) c :=
      hEc.comp (f := fun t : ℝ ↦ t*r) (continuousAt_id.mul continuousAt_const)
    have hlog := Real.continuousAt_log hc.ne'
    have hgap : ContinuousAt (scaleGap E τ r V v) c := by
      unfold scaleGap
      fun_prop
    obtain ⟨a, _, ha, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto c
    exact ge_of_tendsto' (hgap.tendsto.comp hlim) fun n ↦ hq (a n) (hc.trans (ha n))
  let G := fun s : ℝ ↦ if 0 < s then
    ((s-r)*(1+2*τ*V) - Real.log (s/r)*(r*v))/(2*τ) else E r - E 0
  have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (s/r)) (1/r) r := by
    have h := (Real.hasDerivAt_log (div_ne_zero hr.ne' hr.ne')).comp (h := fun s : ℝ ↦ s/r) r
      ((hasDerivAt_id' r).div_const r)
    simpa [div_self hr.ne', Function.comp_def] using h
  have hG : HasDerivAt G ((1+2*τ*V-v)/(2*τ)) r := by
    have h := ((((hasDerivAt_id' r).sub_const r).mul_const (1+2*τ*V)).sub
      (hdlog.mul_const (r*v))).div_const (2*τ)
    have he := h.congr_of_eventuallyEq (f₁ := G) (by
      filter_upwards [lt_mem_nhds hr] with s hs
      simp [G, hs])
    convert! he using 1
    field_simp
  have hmin : IsMinOn (fun s ↦ E s + G s) (Ici 0) r := by
    apply isMinOn_iff.mpr
    intro y hy
    change E r + G r ≤ E y + G y
    have hGr : G r = 0 := by simp [G, hr, hr.ne']
    rw [hGr, add_zero]
    rcases eq_or_lt_of_le (show 0 ≤ y from hy) with heq | hypos
    · subst y
      simp [G]
    have h := hall (y/r) (div_pos hypos hr)
    have hδ : (y/r-1)*(r+2*τ*(r*V)) = (y-r)*(1+2*τ*V) := by
      field_simp
    rw [scaleGap, div_mul_cancel₀ _ hr.ne', hδ] at h
    have hs : E r - E y ≤ ((y-r)*(1+2*τ*V) - Real.log (y/r)*(r*v))/(2*τ) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*τ)).mpr
      linarith only [h]
    simpa only [G, ite_eq_left hypos] using (sub_le_iff_le_add'.mp hs)
  have h := energySubgradient_of_smooth_cost_min hE.convexOn hr.le hG hmin
  convert! h using 1
  field_simp
  ring

/-- At almost every positive reference density of a finite-energy minimizing
target, the ordinary plan's second marginal gives a subgradient of the energy.
No differentiability or strict convexity of the density is needed. -/
theorem hkStep_occupied_target_subgradient (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2)) :
    ∀ᵐ x ∂m, 0 < measureDensity ν m x → IsEnergySubgradient E (measureDensity ν m x)
      (((γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure.toMeasure x).toReal - 1)/(2*τ) - V x) := by
  let v := fun x ↦ (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure.toMeasure x).toReal
  have hq (q : ℚ) : ∀ᵐ x ∂m, 0 < (q : ℝ) →
      0 ≤ scaleGap E τ (measureDensity ν m x) (V x) (v x) q := by
    by_cases hp : 0 < (q : ℝ)
    · have he := scaleGap_ae_nonneg hE m hV hτ hstep hfinite hopt (Real.toNNReal q)
        (Real.toNNReal_pos.mpr hp).ne'
      filter_upwards [he] with x hx _
      simpa only [Real.coe_toNNReal _ hp.le] using hx
    exact .of_forall fun _ ht ↦ (hp ht).elim
  filter_upwards [ae_all_iff.mpr hq] with x hx hr
  exact subgradient_of_scaleGap hE hτ hr hx

/-- A profile with subgradient `K - V` separates both strict density regions
at occupied diffuse sites. The weak label inequalities cover affine pieces. -/
theorem hkStep_occupied_profile_bounds (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {b : X → ℝ} {K : ℝ} (hb : ∀ᵐ x ∂m, 0 ≤ b x)
    (hprofile : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x)) :
    ∀ᵐ x ∂m, 0 < measureDensity ν m x →
      let v := (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure.toMeasure x).toReal
      (measureDensity ν m x < b x → v ≤ 1+2*τ*K) ∧ (b x < measureDensity ν m x → 1+2*τ*K ≤ v) := by
  filter_upwards [hb, hprofile, hkStep_occupied_target_subgradient hE m hV hτ hstep hfinite hopt]
    with x hbx hp hs hr
  exact profile_factor_bounds_of_subgradients hτ hr.le hbx hp (hs hr)

end EVIPaper.Sec5
