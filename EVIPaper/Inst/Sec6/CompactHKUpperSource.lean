module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.AffineMinorants
public import EVIPaper.Inst.Sec5.ProfileSingularTarget
public import EVIPaper.Inst.Sec5.ProfileVacantTarget
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-!
# Source bounds for the upper chemical potential of an HK step

On a singular source the cost of a diagonal insertion is the recession cost.
On a diffuse source it is bounded by the left derivative at the scaled source
density whenever the target lies below it. Author: codex.
-/

@[expose] public section
noncomputable section

namespace EVIPaper.Sec5

open MeasureTheory Set Filter Topology EVIPaper.Sec2 EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {E : ℝ → ℝ}

/-- Restriction to the reference carrier and its complement gives the two
parts of the Lebesgue decomposition of an HK measure. -/
theorem measure_densityCarrier_restrictions (θ : HKMeasure X) (m : Measure X) [IsFiniteMeasure m] :
    let T := LSC.carrier θ.toFiniteMeasure.toMeasure m
    θ.toFiniteMeasure.toMeasure.restrict T = m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity θ m x)) ∧
    θ.toFiniteMeasure.toMeasure.restrict Tᶜ = θ.toFiniteMeasure.toMeasure.singularPart m := by
  let T := LSC.carrier θ.toFiniteMeasure.toMeasure m
  let σ := θ.toFiniteMeasure.toMeasure.singularPart m
  let υ := m.withDensity (fun x ↦ ENNReal.ofReal (measureDensity θ m x))
  have hd : θ.toFiniteMeasure.toMeasure = σ + υ := measureDensity_decomposition θ m
  have hσ : ∀ᵐ x ∂σ, x ∉ T := LSC.ae_notMem_carrier _ _
  have hυ : ∀ᵐ x ∂υ, x ∈ T := (withDensity_absolutelyContinuous m _).ae_le (LSC.ae_mem_carrier _ _)
  have hυ0 : υ Tᶜ = 0 := mem_ae_iff.mp hυ
  constructor
  · change θ.toFiniteMeasure.toMeasure.restrict T = υ
    rw [hd, Measure.restrict_add, Measure.restrict_eq_zero.mpr (measure_eq_zero_iff_ae_notMem.mpr hσ),
      zero_add, Measure.restrict_eq_self_of_ae_mem hυ]
  · change θ.toFiniteMeasure.toMeasure.restrict Tᶜ = σ
    conv_lhs => rw [hd, Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem (s := Tᶜ) hσ,
      Measure.restrict_eq_zero.mpr hυ0, add_zero]

variable [MetricSpace X] [BorelSpace X] [CompactSpace X]

private theorem singular_source_price (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    {V : X → ℝ} (hV : Continuous V) {K L τ : ℝ} (hL : slopeInf E = L)
    (hτ : 0 < τ) (h : ℝ≥0) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν)
    (hf : relaxedEnergyWithPotential hE m V ν < ⊤) {γ : FiniteMeasure (X × X)}
    (ho : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {N : Set X} (hN : MeasurableSet N) (hn : m N = 0)
    (hcap : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict N, L + V x ≤ K) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.restrict N, 2*h - (1+2*τ*K)*(h : ℝ)^2 ≤
      (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal := by
  let u := fun x ↦ (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal
  let P := 2*h - (1+2*τ*K)*(h : ℝ)^2
  have hu : Integrable u μ.toFiniteMeasure.toMeasure := Measure.integrable_toReal_rnDeriv
  have hac := (marginals_ac_of_objective_ne_top (ho ▸ ENNReal.ofReal_ne_top)).1
  have hb : NeverBot (relaxedEnergyWithPotential hE m V) := fun θ ↦
    EReal.add_ne_bot_iff.mpr ⟨relaxedEnergy_ne_bot _ _ _ _ _, E6.potentialEnergy_ne_bot V θ⟩
  have H : 0 ≤ᵐ[μ.toFiniteMeasure.toMeasure.restrict N] fun x ↦ u x - P := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (hu.integrableOn.sub (integrable_const _))
    intro B hB _
    let C := B ∩ N
    have hC : MeasurableSet C := hB.inter hN
    let a := μ.toFiniteMeasure.restrict C
    have hsing : a.toMeasure ⟂ₘ m :=
      ⟨Cᶜ, hC.compl, by simp [a, FiniteMeasure.restrict_measure_eq, Measure.restrict_apply, hC],
        by simpa only [compl_compl] using measure_mono_null (inter_subset_right : C ⊆ N) hn⟩
    have ham : a.toMeasure.real univ = μ.toFiniteMeasure.toMeasure.real C := measureReal_restrict_apply_univ _
    have hWa : Integrable (fun x ↦ L + V x) a.toMeasure :=
      (continuous_const.add hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpay := integral_mono_ae hWa (integrable_const K)
      ((Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set _ (inter_subset_right : C ⊆ N))).ae_le hcap)
    rw [integral_const, smul_eq_mul, ham] at hpay
    have hmass := hkStep_firstMarginal_of_diagonal_price hb hτ hstep hf ho hC h (K := K) (by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      let s := t.toNNReal*h^2
      have hs : (s : ℝ) = t*(h : ℝ)^2 := by simp only [s, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (le_of_lt ht)]
      rw [relaxedEnergyWithPotential_add_singular hE m hV hL ν a hsing]
      apply add_le_add_right
      apply EReal.coe_le_coe_iff.mpr
      calc (s : ℝ) * _ ≤ s * (μ.toFiniteMeasure.toMeasure.real C * K) := mul_le_mul_of_nonneg_left hpay s.2
           _ = _ := by rw [hs]; ring)
    rw [Measure.restrict_restrict hB]
    change 0 ≤ ∫ x in C, u x - P ∂μ.toFiniteMeasure.toMeasure
    rw [integral_sub hu.integrableOn (integrable_const _), integral_const, measureReal_restrict_apply_univ]
    have he : (∫ x in C, u x ∂μ.toFiniteMeasure.toMeasure) = γ.toMeasure.fst.real C :=
      Measure.setIntegral_toReal_rnDeriv hac C
    rw [he, smul_eq_mul, mul_comm]
    exact sub_nonneg.mpr hmass
  exact H.mono fun _ hx ↦ sub_nonneg.mp hx

/-- Testing the recession price on the singular source forces its first marginal
factor to be at least the reciprocal threshold wherever it carries mass. -/
theorem hkStep_firstFactor_ge_on_singular_source (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    {V : X → ℝ} (hV : Continuous V) {K τ : ℝ} (hτ : 0 < τ) (hk : 0 < 1+2*τ*K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν) (hf : relaxedEnergyWithPotential hE m V ν < ⊤)
    {γ : FiniteMeasure (X × X)} (ho : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    (hcap : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal)) :
    ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, 1/(1+2*τ*K) ≤ (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal := by
  by_cases htop : slopeInf E = ⊤
  · exact hcap.mono fun x hx ↦ False.elim (EReal.coe_lt_top (K - V x) |>.not_ge (htop ▸ hx))
  let N := (LSC.carrier μ.toFiniteMeasure.toMeasure m)ᶜ
  have hN : MeasurableSet N := (LSC.measurableSet_carrier _ _).compl
  have hn : m N = 0 := mem_ae_iff.mp (LSC.ae_mem_carrier _ _)
  have heq : μ.toFiniteMeasure.toMeasure.restrict N = μ.toFiniteMeasure.toMeasure.singularPart m :=
    (measure_densityCarrier_restrictions μ m).2
  let L := (slopeInf E).toReal
  have hL : slopeInf E = (L : EReal) := (EReal.coe_toReal htop (bot_lt_slopeInf E).ne').symm
  let k := 1+2*τ*K
  let h := (1/k).toNNReal
  have hco : (h : ℝ) = 1/k := Real.coe_toNNReal _ (one_div_pos.mpr hk).le
  have hp : 2*(h : ℝ) - k*(h : ℝ)^2 = 1/k := by
    rw [hco]; field_simp [show k ≠ 0 from hk.ne']; ring
  rw [← heq]
  apply (singular_source_price hE m hV hL hτ h hstep hf ho hN hn ?_).mono
    (fun _ hx ↦ hp ▸ hx)
  rw [heq]
  exact hcap.mono fun _ hx ↦ by rw [hL] at hx; linarith only [EReal.coe_le_coe_iff.mp hx]

/-- Domination by the scaled target on the source sites with small first
factor. This is the localized mass inequality used by the upper bound. -/
theorem hkStep_source_restrict_small_firstFactors (hE : IsEnergyDensity E) (m : Measure X) [IsFiniteMeasure m]
    {V : X → ℝ} (hV : Continuous V) {K τ : ℝ} (hτ : 0 < τ) (hk : 0 < 1+2*τ*K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (relaxedEnergyWithPotential hE m V) τ μ ν) (hf : relaxedEnergyWithPotential hE m V ν < ⊤)
    {γ : FiniteMeasure (X × X)} (ho : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    (hin : ∀ᵐ x ∂m, leftEnergySlope E (measureDensity μ m x / (1+2*τ*K)^2) ≤ ((K - V x : ℝ) : EReal))
    (hcap : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure.singularPart m, slopeInf E ≤ ((K - V x : ℝ) : EReal)) :
    μ.toFiniteMeasure.toMeasure.restrict {x | (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal < 1/(1+2*τ*K)} ≤
      ENNReal.ofReal (1+2*τ*K)^2 • ν.toFiniteMeasure.toMeasure := by
  classical
  let k := 1+2*τ*K
  let u := fun x ↦ (γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal
  let U := {x | u x < 1/k}
  have hU : MeasurableSet U := measurableSet_lt (Measure.measurable_rnDeriv _ _).ennreal_toReal measurable_const
  let T := LSC.carrier μ.toFiniteMeasure.toMeasure m
  let b := fun x ↦ measureDensity μ m x / k^2
  let D := T ∩ {x | measureDensity ν m x < b x}
  have hb : Measurable b := (measureDensity_measurable μ m).div_const _
  have hD : MeasurableSet D := (LSC.measurableSet_carrier _ _).inter (measurableSet_lt (measureDensity_measurable ν m) hb)
  have hacT : μ.toFiniteMeasure.toMeasure.restrict T ≪ m := by
    rw [(measure_densityCarrier_restrictions μ m).1]
    exact withDensity_absolutelyContinuous _ _
  have hacD := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono_set μ.toFiniteMeasure.toMeasure
    (inter_subset_left : D ⊆ T))).trans hacT
  let h := (1/k).toNNReal
  have hco : (h : ℝ) = 1/k := Real.coe_toNNReal _ (one_div_pos.mpr hk).le
  have hp : 2*(h : ℝ) - k*(h : ℝ)^2 = 1/k := by
    rw [hco]; field_simp [show k ≠ 0 from hk.ne']; ring
  have hDge := hkStep_deficit_source_bound_of_left_level hE m hV hb
    (.of_forall fun x ↦ div_nonneg (measureDensity_nonneg μ m x) (sq_nonneg k)) hin
    hτ h hstep hf ho hD (.of_forall fun _ hx ↦ hx.2) hacD
  let w (θ : HKMeasure X) := fun x ↦ ENNReal.ofReal (measureDensity θ m x)
  have hw (θ : HKMeasure X) : Measurable (w θ) := (measureDensity_measurable θ m).ennreal_ofReal
  have hle (θ : HKMeasure X) : m.withDensity (w θ) ≤ θ.toFiniteMeasure.toMeasure := by
    rw [withDensity_congr_ae (measureDensity_ae θ m)]
    exact Measure.withDensity_rnDeriv_le _ _
  have hdiff := (ae_withDensity_iff (hw μ)).mp ((hle μ).absolutelyContinuous.ae_le ((ae_restrict_iff' hD).mp hDge))
  have hσU : (μ.toFiniteMeasure.toMeasure.singularPart m) U = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((hkStep_firstFactor_ge_on_singular_source hE m hV hτ hk hstep hf ho hcap).mono
      fun _ hx ↦ not_lt_of_ge hx)
  have hres := congrArg (fun η : Measure X ↦ η.restrict U) (measureDensity_decomposition μ m)
  change μ.toFiniteMeasure.toMeasure.restrict U = (μ.toFiniteMeasure.toMeasure.singularPart m + m.withDensity (w μ)).restrict U at hres
  rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hσU, zero_add, restrict_withDensity hU,
    ← withDensity_indicator hU] at hres
  change μ.toFiniteMeasure.toMeasure.restrict U ≤ ENNReal.ofReal k ^ 2 • ν.toFiniteMeasure.toMeasure
  rw [hres]
  calc m.withDensity (U.indicator (w μ)) ≤ ENNReal.ofReal k ^ 2 • m.withDensity (w ν) := by
          rw [← withDensity_smul _ (hw ν)]
          apply withDensity_mono
          filter_upwards [hdiff, LSC.ae_mem_carrier μ.toFiniteMeasure.toMeasure m] with x hx hxT
          by_cases hxU : x ∈ U
          · rw [indicator_of_mem hxU]
            by_cases hz : w μ x = 0
            · simp [hz]
            have hρ : b x ≤ measureDensity ν m x := le_of_not_gt fun hlt ↦
              (show u x < 1/k from hxU).not_ge (hp ▸ hx hz ⟨hxT,hlt⟩)
            change ENNReal.ofReal (measureDensity μ m x) ≤ ENNReal.ofReal k ^ 2 * ENNReal.ofReal (measureDensity ν m x)
            rw [← ENNReal.ofReal_pow hk.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos hk)).mp hρ
          · simp [indicator_of_notMem hxU]
       _ ≤ _ := fun A ↦ mul_le_mul_right (hle ν A) _

end EVIPaper.Sec5
