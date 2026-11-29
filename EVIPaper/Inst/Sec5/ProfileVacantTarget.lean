module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.DensityBoundSplice
public import EVIPaper.Found.E.LETTargetVariation
public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.R.ChemicalPotentialLevels
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.R.PotentialEnergy
public import EVIPaper.Sec5.Scheme
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-!
# Source factors on vacant target sets in the general HK profile comparison

A fraction of the source restriction can be removed from the original plan's
source and sent to the same sites at a prescribed radius. The variation gives
a lower bound on the first marginal where a vacant target can accept diffuse
mass below its comparison profile.
Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  {E : ℝ → ℝ}

/-- Adding diffuse mass towards a density with bounded left derivative costs
at most the specified chemical potential per unit of added mass. -/
theorem relaxedEnergyWithPotential_add_below_left_level (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) {K : ℝ}
    (hb : ∀ᵐ x ∂m, 0 ≤ b x) (hp : ∀ᵐ x ∂m, leftEnergySlope E (b x) ≤ ((K - V x : ℝ) : EReal))
    (ν : HKMeasure X) (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (a : FiniteMeasure X) (ha : a.toMeasure ≪ m) (s : ℝ≥0)
    (hband : ∀ᵐ x ∂m, measureDensity ν m x + s * measureDensity ⟨a⟩ m x ∈
      uIcc (measureDensity ν m x) (b x)) :
    relaxedEnergyWithPotential hE m V ⟨ν.toFiniteMeasure + s • a⟩ ≤
      relaxedEnergyWithPotential hE m V ν + ((K * s * (a.mass : ℝ) : ℝ) : EReal) := by
  let η : HKMeasure X := ⟨ν.toFiniteMeasure + s • a⟩
  let d := measureDensity (HKMeasure.mk a) m
  let price := fun x ↦ (s : ℝ) * (K * d x - d x * V x)
  have iV (θ : FiniteMeasure X) : Integrable V θ.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := relaxedEnergyWithPotential_integrable_density hE m (iV ν.toFiniteMeasure) hfinite
  have iden : Integrable d m := Measure.integrable_toReal_rnDeriv
  have idV : Integrable (fun x ↦ d x * V x) m :=
    (integrable_toReal_rnDeriv_mul_iff ha).mpr (iV a)
  have ip : Integrable price m := ((iden.const_mul K).sub idV).const_mul _
  have hsum := toReal_rnDeriv_add_smul m ν.toFiniteMeasure.toMeasure a.toMeasure s
  have hup : ∀ᵐ x ∂m, E (measureDensity η m x) ≤ E (measureDensity ν m x) + price x := by
    filter_upwards [hb, hp, hband, hsum] with x hbx hpx hbandx hx
    change measureDensity η m x = measureDensity ν m x + (s : ℝ)*d x at hx
    have h := increment_le_of_leftEnergySlope hE (measureDensity_nonneg ν m x) hbx
      (le_add_of_nonneg_right (mul_nonneg s.2 (measureDensity_nonneg ⟨a⟩ m x))) hbandx hpx
    change E (measureDensity ν m x + s*d x) - E (measureDensity ν m x) ≤
      (K - V x) * (measureDensity ν m x + s*d x - measureDensity ν m x) at h
    rw [hx]
    dsimp only [price]
    linarith only [h]
  obtain ⟨l, C, _, _, hl⟩ := hE.exists_nonpos_affine_minorant
  have ilo : Integrable (fun x ↦ l * measureDensity η m x + C) m :=
    ((Measure.integrable_toReal_rnDeriv (μ := η.toFiniteMeasure.toMeasure) (ν := m)).const_mul l).add
      (integrable_const _)
  have hiη := integrable_of_le_of_le (energyDensity_measurable hE η m).aestronglyMeasurable
    (.of_forall fun x ↦ hl _ (measureDensity_nonneg η m x)) hup ilo (hi.add ip)
  have hI := integral_mono_ae hiη (hi.add ip) hup
  rw [integral_add' hi ip] at hI
  have hm : (∫ x, d x ∂m) = (a.mass : ℝ) := Measure.integral_toReal_rnDeriv ha
  have hVd : (∫ x, d x * V x ∂m) = ∫ x, V x ∂a.toMeasure := integral_toReal_rnDeriv_mul ha
  have hprice : (∫ x, price x ∂m) = s * (K * a.mass - ∫ x, V x ∂a.toMeasure) := by
    dsimp only [price]
    rw [integral_const_mul, integral_sub (iden.const_mul K) idV, integral_const_mul, hm, hVd]
  have hpot : (∫ x, V x ∂η.toFiniteMeasure.toMeasure) = (∫ x, V x ∂ν.toFiniteMeasure.toMeasure) +
      s * ∫ x, V x ∂a.toMeasure := by
    change (∫ x, V x ∂(ν.toFiniteMeasure.toMeasure + s • a.toMeasure)) = _
    rw [integral_add_measure (iV _) (iV a).smul_measure_nnreal, integral_smul_nnreal_measure]
    rfl
  have hs : singularMass m η = singularMass m ν := by
    change ((ν.toFiniteMeasure.toMeasure + s • a.toMeasure).singularPart m) univ = _
    rw [Measure.singularPart_add, Measure.singularPart_smul, Measure.singularPart_eq_zero_of_ac ha,
      smul_zero, add_zero]
    rfl
  let R := fun θ : HKMeasure X ↦ (∫ x, E (measureDensity θ m x) ∂m) + ∫ x, V x ∂θ.toFiniteMeasure.toMeasure
  have hr : R η ≤ R ν + K*s*a.mass := by
    dsimp only [R]
    rw [hpot]
    rw [hprice] at hI
    linarith only [hI]
  change relaxedEnergyWithPotential hE m V η ≤ _
  rw [relaxedEnergyWithPotential_eq_integrals_add_singular hE m η (iV _) hiη,
    relaxedEnergyWithPotential_eq_integrals_add_singular hE m ν (iV _) hi, hs]
  change (R η : EReal) + _ ≤ (R ν : EReal) + _ + _
  calc
    _ ≤ ((R ν + K*s*a.mass : ℝ) : EReal) + slopeInf E * (singularMass m ν : EReal) :=
      add_le_add_left (EReal.coe_le_coe_iff.mpr hr) _
    _ = _ := by rw [EReal.coe_add]; ac_rfl

/-- If the addition of a diffuse submeasure moves each density towards the
profile, its total energy cost is at most the chemical potential times the
added mass. The target may also have finite-energy singular mass. -/
theorem relaxedEnergyWithPotential_add_towards_profile (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) {K : ℝ}
    (hb : ∀ᵐ x ∂m, 0 ≤ b x) (hp : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K-V x))
    (ν : HKMeasure X) (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤)
    (a : FiniteMeasure X) (ha : a.toMeasure ≪ m) (s : ℝ≥0)
    (hband : ∀ᵐ x ∂m, measureDensity ν m x + s * measureDensity ⟨a⟩ m x ∈
      uIcc (measureDensity ν m x) (b x)) :
    relaxedEnergyWithPotential hE m V ⟨ν.toFiniteMeasure + s • a⟩ ≤
      relaxedEnergyWithPotential hE m V ν + ((K * s * (a.mass : ℝ) : ℝ) : EReal) :=
  relaxedEnergyWithPotential_add_below_left_level hE m hV hb
    (hp.and hb |>.mono fun _ hx ↦ hx.1.leftEnergySlope_le hE hx.2) ν hfinite a ha s hband

/-- Send a fraction of a source restriction diagonally at radius multiplier
`h` and use the original ordinary plan for the rest. -/
theorem hkDistance_sq_add_diagonal_fraction {μ ν : HKMeasure X} {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (h t : ℝ≥0) (ht : t < 1) :
    hkDistance μ ⟨ν.toFiniteMeasure + (t*h^2) • μ.toFiniteMeasure.restrict A⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 + (t : ℝ) * ((h : ℝ)^2-2*h) * μ.toFiniteMeasure.toMeasure.real A -
        Real.log (1-(t : ℝ)) * γ.toMeasure.fst.real A := by
  let a := μ.toFiniteMeasure.restrict A
  let μc := scaleTargetOn μ.toFiniteMeasure A (1-t)
  have hc : (1-t : ℝ≥0) ≠ 0 := (tsub_pos_of_lt ht).ne'
  have hsum : μc + t • a = μ.toFiniteMeasure := by
    dsimp only [μc, scaleTargetOn, a]
    rw [add_assoc, ← add_smul, tsub_add_cancel_of_le ht.le, one_smul, add_comm,
      FiniteMeasureOps.restrict_add_compl _ hA]
  have h0 : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  obtain ⟨hfin, hval⟩ := objective_scaleSourceOn hA hc h0
  have hd := ENNReal.toReal_mono hfin (hkDistance_sq_le_objective μc ν.toFiniteMeasure γ)
  rw [ENNReal.toReal_ofReal (sq_nonneg _), hval, hopt, ENNReal.toReal_ofReal (sq_nonneg _),
    NNReal.coe_sub ht.le, NNReal.coe_one] at hd
  have hcst := hkDistance_sq_add_le ⟨μc⟩ ν ⟨t • a⟩ ⟨(t*h^2) • a⟩
  change hkDistance ⟨μc + t • a⟩ ⟨ν.toFiniteMeasure + (t*h^2) • a⟩ ^ 2 ≤
    hkDistance ⟨μc⟩ ν ^ 2 + hkDistance ⟨t • a⟩ ⟨(t*h^2) • a⟩ ^ 2 at hcst
  rw [hsum, hkDistance_sq_stationary_part] at hcst
  have hmass : (a.mass : ℝ) = μ.toFiniteMeasure.toMeasure.real A := by
    simp only [a, FiniteMeasure.restrict_mass, measureReal_def,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  rw [hmass] at hcst
  linarith only [hd, hcst]

/-- If small diagonal insertions have total energy price at most `K` per unit
mass, differentiation of the source entropy bounds the mass of the first marginal. -/
theorem hkStep_firstMarginal_of_diagonal_price {φ : HKMeasure X → EReal} (hbot : NeverBot φ)
    {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ) (hstep : IsMMStep φ τ μ ν) (hfinite : φ ν < ⊤)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (h : ℝ≥0) {K : ℝ}
    (hprice : ∀ᶠ t : ℝ in 𝓝[>] 0, φ ⟨ν.toFiniteMeasure + (t.toNNReal*h^2) • μ.toFiniteMeasure.restrict A⟩ ≤
      φ ν + ((K * (t*(h : ℝ)^2) * μ.toFiniteMeasure.toMeasure.real A : ℝ) : EReal)) :
    (2*h-(1+2*τ*K)*(h : ℝ)^2) * μ.toFiniteMeasure.toMeasure.real A ≤ γ.toMeasure.fst.real A := by
  let M := μ.toFiniteMeasure.toMeasure.real A
  let J := γ.toMeasure.fst.real A
  let P := ((1+2*τ*K)*(h : ℝ)^2 - 2*h)*M
  let f := fun t : ℝ ↦ t*P - Real.log (1-t)*J
  have hf : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ f t := by
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [hprice, self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with t hp ht ht'
    have htn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (le_of_lt ht)
    have hlt : t.toNNReal < 1 := by exact_mod_cast (show (t.toNNReal : ℝ) < (1 : ℝ) by rwa [htn])
    let η : HKMeasure X := ⟨ν.toFiniteMeasure + (t.toNNReal*h^2) • μ.toFiniteMeasure.restrict A⟩
    have htop := EReal.add_lt_top hfinite.ne (EReal.coe_ne_top (K*(t*(h : ℝ)^2)*M))
    have hm := mmStep_toReal_le hstep hbot hfinite (lt_of_le_of_lt hp htop)
    change (φ ν).toReal + hkDistance μ ν ^ 2/(2*τ) ≤ (φ η).toReal + hkDistance μ η ^ 2/(2*τ) at hm
    have hpr := EReal.toReal_le_toReal hp (hbot η) htop.ne
    rw [EReal.toReal_add hfinite.ne (hbot ν) (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at hpr
    change (φ η).toReal ≤ (φ ν).toReal + K*(t*(h : ℝ)^2)*M at hpr
    have hd := hkDistance_sq_add_diagonal_fraction hopt hA h t.toNNReal hlt
    change hkDistance μ η ^ 2 ≤ hkDistance μ ν ^ 2 + t.toNNReal * ((h : ℝ)^2-2*h)*M -
      Real.log (1-(t.toNNReal : ℝ))*J at hd
    rw [htn] at hd
    have hgain : -(K*(t*(h : ℝ)^2)*M) ≤ (hkDistance μ η ^ 2 - hkDistance μ ν ^ 2)/(2*τ) := by
      rw [sub_div]
      linarith only [hm, hpr]
    have hmul := (le_div_iff₀ (by positivity : 0 < 2*τ)).mp hgain
    dsimp only [f, P]
    linarith only [hmul, hd]
  have hdlog : HasDerivAt (fun t : ℝ ↦ Real.log (1-t)) (-1) 0 := by
    have hd := (Real.hasDerivAt_log (show 1-(0:ℝ) ≠ 0 by norm_num)).comp
      (h := fun t : ℝ ↦ 1-t) 0 ((hasDerivAt_id' (0:ℝ)).const_sub 1)
    simpa [Function.comp_def] using hd
  have hder : HasDerivAt f (P+J) 0 := by
    simpa only [f, Pi.sub_def, one_mul, neg_one_mul, sub_neg_eq_add] using
      (((hasDerivAt_id' (0:ℝ)).mul_const P).sub (hdlog.mul_const J))
  have hnon : 0 ≤ P + J := by
    apply ge_of_tendsto hder.tendsto_slope_zero_right
    filter_upwards [hf, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hpos
    simpa [f, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) ht
  change _ * M ≤ J
  dsimp only [P] at hnon
  linarith only [hnon]

private theorem density_zero_on_null_set (ν : HKMeasure X) (m : Measure X) [IsFiniteMeasure m]
    {A : Set X} (hA : MeasurableSet A) (hz : ν.toFiniteMeasure.toMeasure A = 0) :
    ∀ᵐ x ∂m, x ∈ A → measureDensity ν m x = 0 := by
  have h0 : ν.toFiniteMeasure.restrict A = 0 :=
    FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr hz)
  have hr := measureDensity_restrict_ae ν m hA
  rw [h0] at hr
  filter_upwards [hr, Measure.rnDeriv_zero m] with x hx hzero hxA
  rw [indicator_of_mem hxA] at hx
  change ((0 : Measure X).rnDeriv m x).toReal = _ at hx
  simpa only [hzero, Pi.zero_apply, ENNReal.toReal_zero] using hx.symm

/-- On a diffuse strict deficit, testing only the left derivative at the
comparison density suffices for the lower bound on the source marginal. -/
theorem hkStep_deficit_source_bound_of_left_level (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) (hb : Measurable b)
    (hbnn : ∀ᵐ x ∂m, 0 ≤ b x) {K : ℝ} (hprofile : ∀ᵐ x ∂m, leftEnergySlope E (b x) ≤ ((K - V x : ℝ) : EReal))
    {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ) (h : ℝ≥0)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A)
    (hbelow : ∀ᵐ x ∂m, x ∈ A → measureDensity ν m x < b x)
    (hμA : μ.toFiniteMeasure.toMeasure.restrict A ≪ m) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict A, 2*h-(1+2*τ*K)*(h : ℝ)^2 ≤
      (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure.toMeasure x).toReal := by
  let L := 2*h-(1+2*τ*K)*(h : ℝ)^2
  let u := fun x ↦ (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure.toMeasure x).toReal
  let D := fun n : ℕ ↦ A ∩ {x | measureDensity μ m x ≤ (n : ℝ)*(b x - measureDensity ν m x)}
  have hD (n) : MeasurableSet (D n) := hA.inter
    (measurableSet_le (measureDensity_measurable μ m) (measurable_const.mul (hb.sub (measureDensity_measurable ν m))))
  have hbot : NeverBot (relaxedEnergyWithPotential hE m V) := fun θ ↦
    EReal.add_ne_bot_iff.mpr ⟨relaxedEnergy_ne_bot _ _ _ _ _, E6.potentialEnergy_ne_bot V θ⟩
  have h0 : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  have hac := (marginals_ac_of_objective_ne_top h0).1
  have hmass (n : ℕ) {C : Set X} (hC : MeasurableSet C) (hsub : C ⊆ D n) :
      L * μ.toFiniteMeasure.toMeasure.real C ≤ γ.toMeasure.fst.real C := by
    let a := μ.toFiniteMeasure.restrict C
    have ha : a.toMeasure ≪ m := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set μ.toFiniteMeasure.toMeasure (hsub.trans inter_subset_left))).trans hμA
    have hprice : ∀ᶠ t : ℝ in 𝓝[>] 0,
        relaxedEnergyWithPotential hE m V ⟨ν.toFiniteMeasure + (t.toNNReal*h^2) • a⟩ ≤
        relaxedEnergyWithPotential hE m V ν +
          ((K * (t*(h : ℝ)^2) * μ.toFiniteMeasure.toMeasure.real C : ℝ) : EReal) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t * ((h : ℝ)^2*(n : ℝ))) 0 := by fun_prop
      have hlim : Tendsto (fun t : ℝ ↦ t * ((h : ℝ)^2*(n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [hlim.eventually_lt_const zero_lt_one, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htpos
      have htco : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (le_of_lt htpos)
      let s := t.toNNReal*h^2
      have hs : (s : ℝ)*(n : ℝ) ≤ 1 := by
        simpa only [s, NNReal.coe_mul, NNReal.coe_pow, htco, mul_assoc] using ht.le
      have band : ∀ᵐ x ∂m, measureDensity ν m x + s * measureDensity ⟨a⟩ m x ∈
          uIcc (measureDensity ν m x) (b x) := by
        filter_upwards [measureDensity_restrict_ae μ m hC, hbelow] with x haρ hbx
        change measureDensity ⟨a⟩ m x = _ at haρ
        by_cases hx : x ∈ C
        · obtain ⟨hxA, hxD⟩ := hsub hx
          have hgap := sub_nonneg.mpr (hbx hxA).le
          rw [haρ, indicator_of_mem hx, uIcc_of_le (hbx hxA).le]
          refine ⟨le_add_of_nonneg_right (mul_nonneg s.2 (measureDensity_nonneg μ m x)), ?_⟩
          have hinc : (s : ℝ)*measureDensity μ m x ≤ b x - measureDensity ν m x := calc
            _ ≤ s*((n : ℝ)*(b x - measureDensity ν m x)) := mul_le_mul_of_nonneg_left hxD s.2
            _ ≤ _ := by simpa only [← mul_assoc, one_mul] using mul_le_mul_of_nonneg_right hs hgap
          linarith only [hinc]
        · rw [haρ, indicator_of_notMem hx, mul_zero, add_zero]
          exact left_mem_uIcc
      have he := relaxedEnergyWithPotential_add_below_left_level hE m hV hbnn
        hprofile ν hfinite a ha s band
      have ham : (a.mass : ℝ) = μ.toFiniteMeasure.toMeasure.real C := by
        simp only [a, FiniteMeasure.restrict_mass, measureReal_def,
          ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
      simpa only [s, NNReal.coe_mul, NNReal.coe_pow, htco, ham] using he
    exact hkStep_firstMarginal_of_diagonal_price hbot hτ hstep hfinite hopt hC h hprice
  have onBand (n : ℕ) : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict (D n), L ≤ u x := by
    have hu : Integrable u μ.toFiniteMeasure.toMeasure := Measure.integrable_toReal_rnDeriv
    have hnon : 0 ≤ᵐ[μ.toFiniteMeasure.toMeasure.restrict (D n)] fun x ↦ u x - L := by
      apply ae_nonneg_of_forall_setIntegral_nonneg (hu.integrableOn.sub (integrable_const _))
      intro B hB _
      let C := B ∩ D n
      rw [Measure.restrict_restrict hB]
      change 0 ≤ ∫ x in C, u x - L ∂μ.toFiniteMeasure.toMeasure
      rw [integral_sub hu.integrableOn (integrable_const _), integral_const, measureReal_restrict_apply_univ]
      have hj : (∫ x in C, u x ∂μ.toFiniteMeasure.toMeasure) = γ.toMeasure.fst.real C :=
        Measure.setIntegral_toReal_rnDeriv hac C
      rw [hj, smul_eq_mul, mul_comm]
      exact sub_nonneg.mpr (hmass n (hB.inter (hD n)) inter_subset_right)
    exact hnon.mono fun _ hx ↦ sub_nonneg.mp hx
  have hall := ae_all_iff.mpr (fun n ↦ (ae_restrict_iff' (hD n)).mp (onBand n))
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hA, hμA.ae_le hbelow] with x hx hxA hp
  obtain ⟨n, hn⟩ := exists_nat_ge (measureDensity μ m x / (b x - measureDensity ν m x))
  exact hx n ⟨hxA, (div_le_iff₀ (sub_pos.mpr (hp hxA))).mp hn⟩

/-- On a diffuse source set where the target has a strict profile deficit,
each diagonal radius gives a lower bound on the first marginal. -/
theorem hkStep_deficit_source_bound (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) (hb : Measurable b)
    (hbnn : ∀ᵐ x ∂m, 0 ≤ b x) {K : ℝ} (hprofile : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K-V x))
    {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ) (h : ℝ≥0)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A)
    (hbelow : ∀ᵐ x ∂m, x ∈ A → measureDensity ν m x < b x)
    (hμA : μ.toFiniteMeasure.toMeasure.restrict A ≪ m) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict A, 2*h-(1+2*τ*K)*(h : ℝ)^2 ≤
      (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure.toMeasure x).toReal :=
  hkStep_deficit_source_bound_of_left_level hE m hV hb hbnn
    (hprofile.and hbnn |>.mono fun _ hx ↦ hx.1.leftEnergySlope_le hE hx.2)
    hτ h hstep hfinite hopt hA hbelow hμA

/-- The optimal source factor on a target-null set is at least the reciprocal
of a positive profile threshold when the source restricted to that set is diffuse. -/
theorem hkStep_vacant_profile_source_bound (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V b : X → ℝ} (hV : Continuous V) (hb : Measurable b)
    (hbpos : ∀ᵐ x ∂m, 0 < b x) {K : ℝ} (hprofile : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K-V x))
    {μ ν : HKMeasure X} {τ : ℝ} (hτ : 0 < τ) (hk : 0 < 1+2*τ*K)
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hνA : ν.toFiniteMeasure.toMeasure A = 0)
    (hμA : μ.toFiniteMeasure.toMeasure.restrict A ≪ m) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict A, 1/(1+2*τ*K) ≤
      (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure.toMeasure x).toReal := by
  let k := 1+2*τ*K
  let h := (1/k).toNNReal
  have hcoe : (h : ℝ) = 1/k := Real.coe_toNNReal _ (one_div_pos.mpr hk).le
  have hbelow : ∀ᵐ x ∂m, x ∈ A → measureDensity ν m x < b x := by
    filter_upwards [density_zero_on_null_set ν m hA hνA, hbpos] with x hx hp hxA
    rwa [hx hxA]
  have H := hkStep_deficit_source_bound hE m hV hb (hbpos.mono fun _ hx ↦ hx.le)
    hprofile hτ h hstep hfinite hopt hA hbelow hμA
  have he : 2*(h : ℝ) - k*(h : ℝ)^2 = 1/k := by rw [hcoe]; field_simp [show k ≠ 0 from hk.ne']; ring
  exact H.mono fun _ hx ↦ he ▸ hx

end EVIPaper.Sec5
