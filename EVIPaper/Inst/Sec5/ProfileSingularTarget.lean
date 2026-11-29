module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTargetVariation
public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.R.DensityBoundEnergy
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.Scheme
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Singular target mass in the HK comparison with a potential

On a set of zero reference measure the relaxed internal energy charges the
recession slope per unit of target mass. Varying that mass in an exact HK step
determines the second marginal of every optimal ordinary plan on that set.
Author: codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- At infinite recession slope the addition of a continuous potential leaves
every finite-energy target absolutely continuous with respect to the reference. -/
theorem relaxedEnergyWithPotential_ac_of_infinite_slope (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) (hL : slopeInf E = ⊤)
    {ν : HKMeasure X} (hfinite : relaxedEnergyWithPotential hE m V ν < ⊤) :
    ν.toFiniteMeasure.toMeasure ≪ m := by
  apply absolutelyContinuous_of_infinite_slope m hE ν hL
  by_contra! ht
  have hi : Integrable V ν.toFiniteMeasure.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [relaxedEnergyWithPotential, top_unique ht, E6.potentialEnergy, ite_eq_left hi,
    EReal.top_add_coe] at hfinite
  exact (lt_irrefl _) hfinite

private theorem energy_eq_of_finite_recession (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {L : ℝ} (hL : slopeInf E = L)
    (ν : HKMeasure X) :
    relaxedEnergyWithPotential hE m V ν =
      ((∫ x, L + V x ∂ν.toFiniteMeasure.toMeasure) -
        (∫ x, L * measureDensity ν m x - E (measureDensity ν m x) ∂m) : ℝ) := by
  have hi : Integrable V ν.toFiniteMeasure.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [relaxedEnergyWithPotential, relaxedEnergy_upper_shift hE m ν hL.le,
    E6.potentialEnergy, ite_eq_left hi, hL, EReal.toReal_coe, sub_self, zero_mul, sub_zero,
    ← EReal.coe_add, integral_add (integrable_const _) hi, integral_const]
  congr 1
  simp only [smul_eq_mul, measureReal_def]
  ring

/-- The cost of inserting arbitrary reference-singular mass is its recession
cost plus its potential, including when both endpoints charge the same null set. -/
theorem relaxedEnergyWithPotential_add_singular (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {L : ℝ} (hL : slopeInf E = L)
    (ν : HKMeasure X) (a : FiniteMeasure X) (ha : a.toMeasure ⟂ₘ m) (s : ℝ≥0) :
    relaxedEnergyWithPotential hE m V ⟨ν.toFiniteMeasure + s • a⟩ =
      relaxedEnergyWithPotential hE m V ν + (((s : ℝ) * ∫ x, L + V x ∂a.toMeasure : ℝ) : EReal) := by
  let η : HKMeasure X := ⟨ν.toFiniteMeasure + s • a⟩
  have hd : measureDensity η m =ᵐ[m] measureDensity ν m := by
    filter_upwards [toReal_rnDeriv_add_smul m ν.toFiniteMeasure.toMeasure a.toMeasure s,
      ha.rnDeriv_ae_eq_zero] with x hx hz
    change measureDensity η m x = measureDensity ν m x + (s : ℝ) * (a.toMeasure.rnDeriv m x).toReal at hx
    simpa only [hz, Pi.zero_apply, ENNReal.toReal_zero, mul_zero, add_zero] using hx
  have hI := integral_congr_ae (hd.mono fun _ hx ↦ congrArg (fun r ↦ L*r-E r) hx)
  have hW (θ : FiniteMeasure X) : Integrable (fun x ↦ L + V x) θ.toMeasure :=
    (continuous_const.add hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change relaxedEnergyWithPotential hE m V η = _
  rw [energy_eq_of_finite_recession hE m hV hL η, energy_eq_of_finite_recession hE m hV hL ν,
    ← EReal.coe_add]
  congr 1
  change (∫ x, L + V x ∂(ν.toFiniteMeasure.toMeasure + s • a.toMeasure)) - _ = _
  rw [hI, integral_add_measure (hW _) (hW a).smul_measure_nnreal, integral_smul_nnreal_measure]
  change _ + (s : ℝ) * _ - _ = _
  ring

/-- Scaling the target on a reference-null set changes only the recession cost
and the potential on that set. The original target can have any singular part. -/
theorem relaxedEnergyWithPotential_scale_null (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {L : ℝ} (hL : slopeInf E = L)
    (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A) (hnull : m A = 0) (c : ℝ≥0) :
    (relaxedEnergyWithPotential hE m V ⟨scaleTargetOn ν.toFiniteMeasure A c⟩).toReal =
      (relaxedEnergyWithPotential hE m V ν).toReal +
        (c - 1) * ∫ x in A, L + V x ∂ν.toFiniteMeasure.toMeasure := by
  classical
  let η : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
  have hout : ∀ᵐ x ∂m, x ∉ A := ae_iff.mpr (by simpa using hnull)
  have hdensity : measureDensity η m =ᵐ[m] measureDensity ν m := by
    filter_upwards [toReal_rnDeriv_add_smul m (ν.toFiniteMeasure.toMeasure.restrict Aᶜ)
      (ν.toFiniteMeasure.toMeasure.restrict A) c, measureDensity_restrict_ae ν m hA.compl,
      measureDensity_restrict_ae ν m hA, hout] with x hadd hoff hon hx
    change measureDensity η m x = measureDensity ⟨ν.toFiniteMeasure.restrict Aᶜ⟩ m x +
      (c : ℝ) * measureDensity ⟨ν.toFiniteMeasure.restrict A⟩ m x at hadd
    simp [hadd, hoff, hon, hx]
  have hd : (∫ x, L * measureDensity η m x - E (measureDensity η m x) ∂m) =
      ∫ x, L * measureDensity ν m x - E (measureDensity ν m x) ∂m :=
    integral_congr_ae (hdensity.mono fun _ hx ↦ congrArg (fun r ↦ L * r - E r) hx)
  let W := fun x ↦ L + V x
  have hW : Integrable W ν.toFiniteMeasure.toMeasure :=
    (continuous_const.add hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : (∫ x, W x ∂η.toFiniteMeasure.toMeasure) =
      (∫ x in Aᶜ, W x ∂ν.toFiniteMeasure.toMeasure) +
        (c : ℝ) * ∫ x in A, W x ∂ν.toFiniteMeasure.toMeasure := by
    change (∫ x, W x ∂(ν.toFiniteMeasure.toMeasure.restrict Aᶜ +
      c • ν.toFiniteMeasure.toMeasure.restrict A)) = _
    rw [integral_add_measure hW.integrableOn hW.integrableOn.smul_measure_nnreal,
      integral_smul_nnreal_measure]
    rfl
  change (relaxedEnergyWithPotential hE m V η).toReal = _
  rw [energy_eq_of_finite_recession hE m hV hL η, energy_eq_of_finite_recession hE m hV hL ν,
    EReal.toReal_coe, EReal.toReal_coe, hd, hw, ← integral_add_compl hA hW]
  dsimp only [W]
  ring

/-- First variation at a singular target. On each reference-null measurable set,
the second marginal has density `1 + 2τ(L + V)` against the target, for finite
recession slope `L`. No absolute continuity of either endpoint is required. -/
theorem hkStep_singular_target_marginal (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] {V : X → ℝ} (hV : Continuous V) {L : ℝ} (hL : slopeInf E = L)
    {τ : ℝ} (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hnull : m A = 0) :
    γ.toMeasure.snd.real A = ν.toFiniteMeasure.toMeasure.real A +
      2 * τ * ∫ x in A, L + V x ∂ν.toFiniteMeasure.toMeasure := by
  let N := ν.toFiniteMeasure.toMeasure.real A
  let P := ∫ x in A, L + V x ∂ν.toFiniteMeasure.toMeasure
  let G := γ.toMeasure.snd.real A
  let f := fun c : ℝ ↦ (c - 1) * (N + 2 * τ * P) - Real.log c * G
  have hfin : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  have hbot : NeverBot (relaxedEnergyWithPotential hE m V) := fun θ ↦ by
    rw [energy_eq_of_finite_recession hE m hV hL θ]
    exact EReal.coe_ne_bot _
  have hdom (θ : HKMeasure X) : θ ∈ dom (relaxedEnergyWithPotential hE m V) := by
    change relaxedEnergyWithPotential hE m V θ < ⊤
    rw [energy_eq_of_finite_recession hE m hV hL θ]
    exact EReal.coe_lt_top _
  have hmin : IsLocalMin f 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    let c := r.toNNReal
    have hc : (c : ℝ) = r := Real.coe_toNNReal _ hr.le
    have hc0 : c ≠ 0 := by exact_mod_cast (show (c : ℝ) ≠ 0 by rw [hc]; exact hr.ne')
    let η : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
    obtain ⟨hηfin, hobj⟩ := objective_scaleTargetOn hA hc0 hfin
    have hd := ENNReal.toReal_mono hηfin (hkDistance_sq_le_objective μ.toFiniteMeasure η.toFiniteMeasure γ)
    rw [ENNReal.toReal_ofReal (sq_nonneg _), hobj, hopt, ENNReal.toReal_ofReal (sq_nonneg _),
      hc] at hd
    have hm := mmStep_toReal_le hstep hbot (hdom ν) (hdom η)
    change _ + hkDistance μ ν ^ 2 / (2 * τ) ≤
      (relaxedEnergyWithPotential hE m V η).toReal + hkDistance μ η ^ 2 / (2 * τ) at hm
    have he := relaxedEnergyWithPotential_scale_null hE m hV hL ν hA hnull c
    change (relaxedEnergyWithPotential hE m V η).toReal = _ at he
    rw [he, hc] at hm
    have hm' : -(r - 1) * P ≤ (hkDistance μ η ^ 2 - hkDistance μ ν ^ 2) / (2*τ) := by
      dsimp only [P]
      rw [sub_div]
      linarith only [hm]
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * τ)).mp hm'
    change hkDistance μ η ^ 2 ≤ hkDistance μ ν ^ 2 + (r-1)*N - Real.log r*G at hd
    change f 1 ≤ f r
    simp only [f, sub_self, zero_mul, Real.log_one]
    nlinarith only [ht, hd]
  have hlog : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hd : HasDerivAt f (N + 2 * τ * P - G) 1 := by
    simpa [f, Pi.sub_def, id_def] using
      ((((hasDerivAt_id (1 : ℝ)).sub_const 1).mul_const (N + 2 * τ * P)).sub (hlog.mul_const G))
  have h := hmin.hasDerivAt_eq_zero hd
  change G = N + 2 * τ * P
  linarith only [h]

omit [BorelSpace X] [CompactSpace X] in
/-- A stationary profile bounds the finite recession cost everywhere, including
on reference-null carriers, when the reference has full support. -/
theorem profile_recession_ge (hE : IsEnergyDensity E) (m : Measure X) [m.IsOpenPosMeasure]
    {V b : X → ℝ} (hV : Continuous V) {K L : ℝ} (hL : slopeInf E ≤ (L : EReal))
    (hb : ∀ᵐ x ∂m, 0 ≤ b x) (hprofile : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x)) :
    ∀ x, K ≤ L + V x := by
  have hAE : ∀ᵐ x ∂m, K ≤ L + V x := by
    filter_upwards [hb, hprofile] with x hbx hs
    have hu := Sec3.increment_le_slopeInf hE hL hbx (show (0 : ℝ) ≤ 1 by norm_num)
    have hl := hs (b x + 1) (by linarith only [hbx])
    linarith only [hu, hl]
  exact fun x ↦ le_on_closure (s := {y | K ≤ L + V y}) (fun _ hy ↦ hy)
    continuous_const.continuousOn (continuous_const.add hV).continuousOn (m.dense_of_ae hAE x)

/-- On every reference-null set, an optimal second marginal dominates the
stationary threshold times the target mass. This is the singular part of the
upper profile comparison for an arbitrary admissible energy of finite recession. -/
theorem hkStep_singular_profile_bound (hE : IsEnergyDensity E) (m : Measure X)
    [IsFiniteMeasure m] [m.IsOpenPosMeasure] {V b : X → ℝ} (hV : Continuous V)
    {K L τ : ℝ} (hL : slopeInf E = L) (hτ : 0 < τ) (hb : ∀ᵐ x ∂m, 0 ≤ b x)
    (hprofile : ∀ᵐ x ∂m, IsEnergySubgradient E (b x) (K - V x))
    {μ ν : HKMeasure X} (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hnull : m A = 0) :
    (1 + 2 * τ * K) * ν.toFiniteMeasure.toMeasure.real A ≤ γ.toMeasure.snd.real A := by
  have hW : Integrable (fun x ↦ L + V x) ν.toFiniteMeasure.toMeasure :=
    (continuous_const.add hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const K) (hW.integrableOn (s := A))
    (profile_recession_ge hE m hV hL.le hb hprofile)
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h
  rw [hkStep_singular_target_marginal hE m hV hL hτ hstep hopt hA hnull]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * τ by positivity)]

end EVIPaper.Sec5
