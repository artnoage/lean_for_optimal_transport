module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec7.WeightedLineConvexity
public import EVIPaper.Inst.Sec7.NegativePowerSphericalStep
public import EVIPaper.Inst.Sec5.ActualCompactFlow
public import EVIPaper.Inst.Sec5.NegativePowerZeroDatum
public import EVIPaper.Inst.Sec6.ProperMinimiser
public import EVIPaper.Inst.Sec7.SharpFarCut
public import EVIPaper.Inst.Sec7.ConfinedExhaustionBounds
public import EVIPaper.Sec6.Exhaustion
public import EVIPaper.Sec6.HKMeasureExhaustion
public import EVIPaper.Sec7.SHKMeasureExhaustion
public import EVIPaper.Sec8.SHKMeasureDomination
import Mathlib.Tactic

/-!
# Weighted one-dimensional HK and SHK flows

The construction uses exact minimizing steps and compact-interval exhaustion.
For either weight class in WeightedLineConvexity it yields global flows. On
SHK it also gives sublevel contraction, an energy bound, and exponential
convergence at every positive rate below the limiting rate. E6 Theorem 1.3
applies to the constructed family with density exp(−ε√(1+x²)).

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec6 EVIPaper.Sec6.InfiniteVolume EVIPaper.Sec7 EVIPaper.Sec8
open scoped ENNReal NNReal ContDiff

/-- Left monotonicity of `ℝ≥0∞`-scalar multiplication on measures. -/
private theorem measure_smul_mono_left_ennreal {X : Type*} [MeasurableSpace X]
    {a b : ℝ≥0∞} {m : Measure X} (h : a ≤ b) : a • m ≤ b • m :=
  Measure.le_iff'.mpr fun s ↦ by
    simp only [Measure.smul_apply, smul_eq_mul]
    gcongr

/-- Left monotonicity of `ℝ≥0`-scalar multiplication on measures. -/
private theorem measure_smul_mono_left_nnreal {X : Type*} [MeasurableSpace X]
    {a b : ℝ≥0} {m : Measure X} (h : a ≤ b) : a • m ≤ b • m :=
  Measure.le_iff'.mpr fun s ↦ by
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    gcongr

/-- `SHKMeasure ℝ` is a geodesic space (by projection from HK). -/
private theorem shk_geodesicSpace_real : GeodesicSpace (SHKMeasure ℝ) := by
  have : GeodesicSpace (HKMeasure ℝ) := hk_geodesicSpace_normed
  exact shk_geodesicSpace_of_hk

/-- Tail mass `(μ (Icc (-R) R)ᶜ).toReal` tends to `0` as `R → ∞` for any finite Borel measure on `ℝ`. -/
private theorem tendsto_Icc_compl_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun R : ℝ ↦ (μ (Icc (-R) R)ᶜ).toReal) atTop (𝓝 0) := by
  let m : HKMeasure ℝ := ⟨⟨μ, inferInstance⟩⟩
  have h := tendsto_hkExhaustionTail continuous_abs.measurable m
  have heq (R : ℝ) : hkExhaustionSet (fun x : ℝ ↦ |x|) R = Icc (-R) R := by
    ext x; simp [hkExhaustionSet, abs_le]
  refine h.congr fun R ↦ ?_
  change (μ (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ).toReal = (μ (Icc (-R) R)ᶜ).toReal
  rw [heq R]


/-! ## Part 3: Unconditional Exact Global `HK` and `SHK` JKO Step Attainment on `ℝ` -/

section GlobalJKOAttainment

/-- Tightness energy gain on a measurable complement: `-negPowerEnergy γ q ⟨μ.restrict sᶜ⟩`
is controlled by `(γ sᶜ).toReal ^ (1 - q) * (μ sᶜ).toReal ^ q`. -/
private theorem negPowerEnergy_restrict_compl_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ : HKMeasure ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    -negPowerEnergy γ q ⟨μ.toFiniteMeasure.restrict sᶜ⟩ ≤
      (γ sᶜ).toReal ^ (1 - q) * ((μ.toFiniteMeasure : Measure ℝ) sᶜ).toReal ^ q := by
  let ρ := μ.toFiniteMeasure.toMeasure.rnDeriv γ
  have hmass : (∫⁻ x in sᶜ, ρ x ∂γ) ≤ (μ.toFiniteMeasure : Measure ℝ) sᶜ := by
    rw [← withDensity_apply ρ hs.compl]
    exact Measure.withDensity_rnDeriv_le _ _ sᶜ
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := γ.restrict sᶜ) (f := ρ)
    (g := fun _ ↦ (1 : ℝ≥0∞)) (Measure.measurable_rnDeriv _ _).aemeasurable aemeasurable_const
    hq0.le (sub_nonneg.mpr hq1.le) (by ring : q + (1 - q) = 1)
  have hbound : (∫⁻ x in sᶜ, ρ x ^ q ∂γ) ≤
      ((μ.toFiniteMeasure : Measure ℝ) sᶜ) ^ q * (γ sᶜ) ^ (1 - q) := by
    calc
      (∫⁻ x in sᶜ, ρ x ^ q ∂γ) ≤ (∫⁻ x in sᶜ, ρ x ∂γ) ^ q * (γ.restrict sᶜ univ) ^ (1 - q) := by
        simpa using h
      _ = (∫⁻ x in sᶜ, ρ x ∂γ) ^ q * (γ sᶜ) ^ (1 - q) := by rw [Measure.restrict_apply_univ]
      _ ≤ ((μ.toFiniteMeasure : Measure ℝ) sᶜ) ^ q * (γ sᶜ) ^ (1 - q) := by gcongr
  have heq : -negPowerEnergy γ q ⟨μ.toFiniteMeasure.restrict sᶜ⟩ =
      (∫⁻ x in sᶜ, ρ x ^ q ∂γ).toReal := by
    unfold negPowerEnergy
    rw [neg_neg]
    have hcongr : (fun x ↦ measureDensity (⟨μ.toFiniteMeasure.restrict sᶜ⟩ : HKMeasure ℝ) γ x ^ q) =ᵐ[γ]
        sᶜ.indicator (fun x ↦ measureDensity μ γ x ^ q) := by
      filter_upwards [EVIPaper.measureDensity_restrict_ae μ γ hs.compl] with x hx
      rw [hx]
      by_cases hxs : x ∈ sᶜ
      · simp [Set.indicator_of_mem hxs]
      · simp [Set.indicator_of_notMem hxs, Real.zero_rpow hq0.ne']
    rw [integral_congr_ae hcongr, integral_indicator hs.compl,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ γ x) q)
        (integrable_negPowerMoment γ hq0 hq1 μ).aestronglyMeasurable.restrict]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (measureDensity_ae μ γ)] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg (measureDensity_nonneg μ γ x) hq0.le, hx]
  have hfin : ((μ.toFiniteMeasure : Measure ℝ) sᶜ) ^ q * (γ sᶜ) ^ (1 - q) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (measure_ne_top _ _))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq1.le) (measure_ne_top γ _))
  rw [heq, mul_comm]
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using ENNReal.toReal_mono hfin hbound

/-- Mass tail of a finite measure `γ` outside open balls tends to `0`. -/
private theorem tendsto_measure_ball_compl_zero (γ : Measure ℝ) [IsFiniteMeasure γ] :
    Tendsto (fun R : ℝ ↦ (γ (Metric.ball (0 : ℝ) R)ᶜ).toReal) atTop (𝓝 0) := by
  let γ_hk : HKMeasure ℝ := ⟨⟨γ, inferInstance⟩⟩
  exact HKMeasure.tendsto_ballTail (0 : ℝ) γ_hk

/-- `[on actual measures]` **E6 Theorem 2.1(2a) (Unconditional exact `HK` JKO step attainment on
unbounded `ℝ` for ALL `τ > 0` and ANY finite Borel reference `γ`).**
For `0 < q < 1`, any finite Borel measure `γ` on `ℝ`, every `τ > 0`, and every `μ₀ : HKMeasure ℝ`,
there exists a global minimiser `μ : HKMeasure ℝ` of `mmFunctional φ τ μ₀` where
`φ ν = (negPowerEnergy γ q ν : EReal)`. -/
theorem weightedNegPower_hk_exists_mmStep {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (μ₀ : HKMeasure ℝ) :
    let φ : HKMeasure ℝ → EReal := fun ν ↦ (negPowerEnergy γ q ν : EReal)
    ∃ μ : HKMeasure ℝ, IsMMStep φ τ μ₀ μ := by
  intro φ
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hlsc : LowerSemicontinuous φ := by
    simpa only [φ, negPowerEnergy_eq_relaxedEnergy γ hq0 hq1] using
      LSC.lowerSemicontinuous_relaxedEnergy_hk_finite γ hE
  have hstep_lsc : LowerSemicontinuous (mmFunctional φ τ μ₀) :=
    lowerSemicontinuous_mmFunctional hlsc τ μ₀
  let G : ℝ := (γ univ).toReal
  let M₀ : ℝ := ((μ₀.toFiniteMeasure : Measure ℝ) univ).toReal
  have hG_nn : 0 ≤ G := ENNReal.toReal_nonneg
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  -- Coercive lower bound on `J ν = negPowerEnergy γ q ν + dist μ₀ ν ^ 2 / (2 * τ)`
  let t₀ : ℝ := (8 * τ * q * (G + 1) ^ (1 - q)) ^ (1 / (1 - q))
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  let C_coerc : ℝ := (1 - q) * t₀ ^ q * (G + 1) ^ (1 - q)
  have hC_nn : 0 ≤ C_coerc := by positivity
  have hJ_real (ν : HKMeasure ℝ) :
      mmFunctional φ τ μ₀ ν =
        ((negPowerEnergy γ q ν + dist μ₀ ν ^ 2 / (2 * τ) : ℝ) : EReal) := by
    simp [mmFunctional, φ, ← EReal.coe_add]
  have hJ_coerc (ν : HKMeasure ℝ) :
      let m := ((ν.toFiniteMeasure : Measure ℝ) univ).toReal
      m / (8 * τ) - M₀ / (2 * τ) - C_coerc ≤
        negPowerEnergy γ q ν + dist μ₀ ν ^ 2 / (2 * τ) := by
    intro m
    have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
    have hdist_lo : m / 2 - M₀ ≤ dist μ₀ ν ^ 2 := by
      have habs := abs_sqrt_mass_sub_le_hkDistance μ₀ ν
      have hsq : (Real.sqrt M₀ - Real.sqrt m) ^ 2 ≤ dist μ₀ ν ^ 2 := by
        calc
          (Real.sqrt M₀ - Real.sqrt m) ^ 2 = |Real.sqrt M₀ - Real.sqrt m| ^ 2 := (sq_abs _).symm
          _ ≤ dist μ₀ ν ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hquad : m / 2 - M₀ ≤ (Real.sqrt M₀ - Real.sqrt m) ^ 2 := by
        have h1 : 0 ≤ (Real.sqrt m / Real.sqrt 2 - Real.sqrt 2 * Real.sqrt M₀) ^ 2 := sq_nonneg _
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_nn
        have hsM : Real.sqrt M₀ ^ 2 = M₀ := Real.sq_sqrt hM₀_nn
        have hexp : (Real.sqrt m / Real.sqrt 2 - Real.sqrt 2 * Real.sqrt M₀) ^ 2 =
            m / 2 - 2 * Real.sqrt M₀ * Real.sqrt m + 2 * M₀ := by
          rw [sub_sq, div_pow, mul_pow, hs2, hsm, hsM]
          field_simp [hs2_ne]
        have hexp2 : (Real.sqrt M₀ - Real.sqrt m) ^ 2 = M₀ - 2 * Real.sqrt M₀ * Real.sqrt m + m := by
          linear_combination hsM + hsm
        linarith
      exact hquad.trans hsq
    have hE_lo : -(G ^ (1 - q) * m ^ q) ≤ negPowerEnergy γ q ν :=
      negPowerEnergy_holder_lower γ hq0 hq1 ν
    have hGp : G ^ (1 - q) ≤ (G + 1) ^ (1 - q) :=
      Real.rpow_le_rpow hG_nn (by linarith) h1q.le
    have hyoung : G ^ (1 - q) * m ^ q ≤ m / (8 * τ) + C_coerc := by
      have hy := young_rpow_le hq0 hq1 hm_nn ht₀
      have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg (by linarith : 0 ≤ G + 1) (1 - q))
      have hcoeff : q * t₀ ^ (q - 1) * (G + 1) ^ (1 - q) = 1 / (8 * τ) := by
        have ht₀_pow : t₀ ^ (1 - q) = 8 * τ * q * (G + 1) ^ (1 - q) := by
          dsimp only [t₀]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1q.ne', Real.rpow_one]
        have hinv : t₀ ^ (q - 1) = (t₀ ^ (1 - q))⁻¹ := by
          rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg ht₀.le]
        rw [hinv, ht₀_pow]
        have hG1_pos : 0 < (G + 1) ^ (1 - q) := Real.rpow_pos_of_pos (by linarith) _
        field_simp [hτ.ne', hq0.ne', hG1_pos.ne']
      have h1 : G ^ (1 - q) * m ^ q ≤ (G + 1) ^ (1 - q) * m ^ q :=
        mul_le_mul_of_nonneg_right hGp (Real.rpow_nonneg hm_nn q)
      have h2 : (q * t₀ ^ (q - 1) * m + (1 - q) * t₀ ^ q) * (G + 1) ^ (1 - q) =
          (q * t₀ ^ (q - 1) * (G + 1) ^ (1 - q)) * m + C_coerc := by
        dsimp only [C_coerc]; ring
      rw [h2, hcoeff] at hmul
      have h3 : m ^ q * (G + 1) ^ (1 - q) = (G + 1) ^ (1 - q) * m ^ q := mul_comm _ _
      have h4 : 1 / (8 * τ) * m = m / (8 * τ) := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hdist_lo (by positivity : (0 : ℝ) ≤ 2 * τ)
    have hrew : (m / 2 - M₀) / (2 * τ) = m / (4 * τ) - M₀ / (2 * τ) := by
      field_simp [hτ.ne']; ring
    have hhalf : m / (8 * τ) ≤ m / (4 * τ) - m / (8 * τ) := by
      field_simp [hτ.ne']; linarith
    linarith
  let fJ : HKMeasure ℝ → ℝ := fun ν ↦ negPowerEnergy γ q ν + dist μ₀ ν ^ 2 / (2 * τ)
  have hbdd : BddBelow (range fJ) := ⟨-(M₀ / (2 * τ)) - C_coerc, by
    rintro _ ⟨ν, rfl⟩
    dsimp only [fJ]
    have hm_nn : 0 ≤ ((ν.toFiniteMeasure : Measure ℝ) univ).toReal / (8 * τ) :=
      div_nonneg ENNReal.toReal_nonneg (by positivity)
    have hc := hJ_coerc ν
    dsimp only at hc
    linarith⟩
  let infJ : ℝ := sInf (range fJ)
  have hle_zero : infJ ≤ M₀ / (2 * τ) := by
    have h0 : fJ ⟨0⟩ = M₀ / (2 * τ) := by
      dsimp only [fJ]
      have hE0 : negPowerEnergy γ q ⟨0⟩ = 0 :=
        EReal.coe_injective ((negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 ⟨0⟩).trans
          (relaxedEnergy_zero γ _ _))
      have hd0 : dist μ₀ ⟨0⟩ ^ 2 = M₀ := by
        change hkDistance μ₀ ⟨0⟩ ^ 2 = M₀
        exact hkDistance_zero_right_sq μ₀
      rw [hE0, hd0, zero_add]
    exact (csInf_le hbdd ⟨⟨0⟩, rfl⟩).trans_eq h0
  have hex_seq : ∀ n : ℕ, ∃ ν : HKMeasure ℝ, fJ ν < infJ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have : Nonempty (HKMeasure ℝ) := ⟨⟨0⟩⟩
    obtain ⟨_, ⟨ν, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (range_nonempty fJ)
      (lt_add_of_pos_right infJ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨ν, hlt⟩
  choose μ hμ_min using hex_seq
  -- Uniform total-mass bound `M_*`
  let M_star : ℝ := 8 * τ * (M₀ / τ + C_coerc + 1)
  have hM_star_nn : 0 ≤ M_star := by positivity
  have hmass_le (n : ℕ) : ((μ n).toFiniteMeasure : Measure ℝ).real univ ≤ M_star := by
    have h1 := hJ_coerc (μ n)
    have h2 : fJ (μ n) ≤ M₀ / (2 * τ) + 1 := by
      have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      linarith [hμ_min n, hle_zero]
    have h3 : ((μ n).toFiniteMeasure : Measure ℝ).real univ / (8 * τ) ≤ M₀ / τ + C_coerc + 1 := by
      have : M₀ / (2 * τ) + M₀ / (2 * τ) = M₀ / τ := by field_simp [hτ.ne']; ring
      change ((μ n).toFiniteMeasure : Measure ℝ).real univ / (8 * τ) - M₀ / (2 * τ) - C_coerc ≤ fJ (μ n) at h1
      linarith
    exact (div_le_iff₀ (by positivity : 0 < 8 * τ)).mp h3 |>.trans_eq (by ring)
  -- Uniform ball-tail tightness of `μ` via `hkDistance_farCut_ball`
  have htight : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop, HKMeasure.ballTail 0 R (μ n) ≤ η := by
    intro η hη
    have hlim_tail : Tendsto (fun r : ℝ ↦
        2 * Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) +
          2 * τ * (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q) * M_star ^ q)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ 2 * Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀)) atTop (𝓝 0) := by
        have ha := (HKMeasure.tendsto_ballTail (0 : ℝ) μ₀).const_mul M_star
        rw [mul_zero] at ha
        simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp ha).const_mul 2
      have h2 : Tendsto (fun r : ℝ ↦
          2 * τ * (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q) * M_star ^ q)
          atTop (𝓝 0) := by
        have hshift : Tendsto (fun r : ℝ ↦ r + Real.pi / 2) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_id
        have hb := (tendsto_measure_ball_compl_zero γ).comp hshift
        have hc : Tendsto (fun r : ℝ ↦
            (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.zero_rpow h1q.ne'] using
            ((Real.continuous_rpow_const h1q.le).continuousAt.tendsto).comp hb
        simpa using (hc.const_mul (2 * τ)).mul_const (M_star ^ q)
      simpa using h1.add h2
    obtain ⟨r, hr⟩ := (hlim_tail.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))).exists
    refine ⟨r + Real.pi / 2, ?_⟩
    have heps : Tendsto (fun n : ℕ ↦ 2 * τ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * τ)
    filter_upwards [heps.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))] with n hn
    let keep : Set ℝ := Metric.ball (0 : ℝ) (r + Real.pi / 2)
    let tilde : HKMeasure ℝ := ⟨(μ n).toFiniteMeasure.restrict keep⟩
    have hfar := hkDistance_farCut_ball (0 : ℝ) r μ₀ (μ n)
    have hcut_E : negPowerEnergy γ q tilde - negPowerEnergy γ q (μ n) ≤
        (γ keepᶜ).toReal ^ (1 - q) * M_star ^ q := by
      have hkeep_meas : MeasurableSet keep := Metric.isOpen_ball.measurableSet
      have hsplit := negPowerEnergy_restrict_add_compl γ hkeep_meas hq0 hq1
        (μ n).toFiniteMeasure
      have hle := negPowerEnergy_restrict_compl_le hq0 hq1 γ (μ n) hkeep_meas
      have htail_le_M : (((μ n).toFiniteMeasure : Measure ℝ) keepᶜ).toReal ≤ M_star := by
        have h1 : ((μ n).toFiniteMeasure : Measure ℝ) keepᶜ ≤
            ((μ n).toFiniteMeasure : Measure ℝ) univ := measure_mono (subset_univ _)
        exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hmass_le n)
      have hpow_le : (((μ n).toFiniteMeasure : Measure ℝ) keepᶜ).toReal ^ q ≤ M_star ^ q :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg htail_le_M hq0.le
      have h2 := mul_le_mul_of_nonneg_left hpow_le
        (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := γ keepᶜ)) (1 - q))
      change negPowerEnergy γ q tilde + negPowerEnergy γ q ⟨(μ n).toFiniteMeasure.restrict keepᶜ⟩ =
        negPowerEnergy γ q (μ n) at hsplit
      linarith
    have hcomp : fJ (μ n) ≤ fJ tilde + 1 / ((n : ℝ) + 1) := by
      have hinf_le : infJ ≤ fJ tilde := csInf_le hbdd ⟨tilde, rfl⟩
      linarith [hμ_min n]
    have htail_le_M : HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) ≤ M_star := by
      have h1 : ((μ n).toFiniteMeasure : Measure ℝ) keepᶜ ≤
          ((μ n).toFiniteMeasure : Measure ℝ) univ := measure_mono (subset_univ _)
      exact (ENNReal.toReal_mono (measure_ne_top _ _) h1).trans (hmass_le n)
    have hsqrt_le : Real.sqrt (HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) *
        HKMeasure.ballTail 0 r μ₀) ≤ Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right htail_le_M (HKMeasure.ballTail_nonneg 0 r μ₀))
    have hfar_div : (dist μ₀ tilde ^ 2 - dist μ₀ (μ n) ^ 2) / (2 * τ) ≤
        (-HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) +
          2 * Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀)) / (2 * τ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      change dist μ₀ tilde ^ 2 ≤ dist μ₀ (μ n) ^ 2 -
        HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) +
        2 * Real.sqrt (HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) * HKMeasure.ballTail 0 r μ₀) at hfar
      linarith
    have hmain : HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) / (2 * τ) ≤
        Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) / τ +
          (γ keepᶜ).toReal ^ (1 - q) * M_star ^ q + 1 / ((n : ℝ) + 1) := by
      have h1 : (dist μ₀ (μ n) ^ 2 - dist μ₀ tilde ^ 2) / (2 * τ) ≤
          (negPowerEnergy γ q tilde - negPowerEnergy γ q (μ n)) + 1 / ((n : ℝ) + 1) := by
        dsimp only [fJ] at hcomp
        field_simp [hτ.ne'] at hcomp ⊢
        linarith
      have h2 : (-HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) +
          2 * Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀)) / (2 * τ) =
          -(HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) / (2 * τ)) +
            Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) / τ := by
        field_simp [hτ.ne']
      have h3 : (dist μ₀ (μ n) ^ 2 - dist μ₀ tilde ^ 2) / (2 * τ) =
          -((dist μ₀ tilde ^ 2 - dist μ₀ (μ n) ^ 2) / (2 * τ)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * τ)
    have hL : 2 * τ * (HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) / (2 * τ)) =
        HKMeasure.ballTail 0 (r + Real.pi / 2) (μ n) := by
      field_simp [hτ.ne']
    have hR : 2 * τ * (Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) / τ +
        (γ keepᶜ).toReal ^ (1 - q) * M_star ^ q + 1 / ((n : ℝ) + 1)) =
        (2 * Real.sqrt (M_star * HKMeasure.ballTail 0 r μ₀) +
          2 * τ * (γ keepᶜ).toReal ^ (1 - q) * M_star ^ q) +
          2 * τ * (1 / ((n : ℝ) + 1)) := by
      field_simp [hτ.ne']
    rw [hL, hR] at hmul
    linarith
  obtain ⟨z, ψ, hψ_mono, hz_lim⟩ := HKMeasure.exists_subseq_of_ballTail 0 μ ⟨M_star, hmass_le⟩ htight
  refine ⟨z, fun η ↦ ?_⟩
  have hz_le : mmFunctional φ τ μ₀ z ≤ (infJ : EReal) := by
    rw [hJ_real, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim_sub : Tendsto (fun k : ℕ ↦ 1 / (((ψ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hle_ev : ∀ᶠ k in atTop, mmFunctional φ τ μ₀ (μ (ψ k)) ≤ ((infJ + ε : ℝ) : EReal) := by
      filter_upwards [hlim_sub.eventually (gt_mem_nhds hε)] with k hk
      rw [hJ_real, EReal.coe_le_coe_iff]
      linarith [hμ_min (ψ k)]
    have hbot_J : NeverBot (mmFunctional φ τ μ₀) := fun w ↦ by
      rw [hJ_real]; exact EReal.coe_ne_bot _
    have h1 := le_coe_of_tendsto hbot_J hstep_lsc hz_lim (by
      filter_upwards [hle_ev] with k hk
      refine ⟨lt_of_le_of_lt hk (EReal.coe_lt_top _), ?_⟩
      rwa [hJ_real, EReal.toReal_coe, ← EReal.coe_le_coe_iff, ← hJ_real])
    rwa [hJ_real, EReal.coe_le_coe_iff] at h1
  refine hz_le.trans ?_
  rw [hJ_real, EReal.coe_le_coe_iff]
  exact csInf_le hbdd ⟨η, rfl⟩

/-- Any probability measure on `ℝ` has strict `HK² < 2` distance (equivalently `SHK < π/2`)
to any open-positive probability measure on `ℝ`. -/
private theorem shk_dist_lt_pi_div_two_of_openPos (ν₀ η : SHKMeasure ℝ)
    (hη_open : (η.toProbabilityMeasure : Measure ℝ).IsOpenPosMeasure) :
    dist ν₀ η < Real.pi / 2 := by
  let μ : FiniteMeasure ℝ := ν₀.toHKMeasure.toFiniteMeasure
  let ρ : FiniteMeasure ℝ := η.toHKMeasure.toFiniteMeasure
  -- Cover `ℝ` by countably many balls of radius `3/4` (`diam ≤ 3/2 < π/2`)
  have hcov : (⋃ k : ℤ, Metric.ball (k : ℝ) (3 / 4 : ℝ)) = Set.univ := by
    ext x
    simp only [mem_iUnion, Metric.mem_ball, Real.dist_eq, mem_univ, iff_true]
    refine ⟨round x, ?_⟩
    have h := abs_sub_round x
    linarith
  have hex_k : ∃ k : ℤ, (μ : Measure ℝ) (Metric.ball (k : ℝ) (3 / 4 : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (μ : Measure ℝ) Set.univ = 0 := by
      rw [← hcov]
      exact measure_iUnion_null hall
    have hone : (μ : Measure ℝ) Set.univ = 1 := by
      change (ν₀.toProbabilityMeasure : Measure ℝ) Set.univ = 1
      exact measure_univ
    rw [hone] at hzero
    exact one_ne_zero hzero
  obtain ⟨k, hk_ne⟩ := hex_k
  let B : Set ℝ := Metric.ball (k : ℝ) (3 / 4 : ℝ)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have ha_pos : 0 < ((μ : Measure ℝ) B).toReal :=
    ENNReal.toReal_pos hk_ne (measure_ne_top _ _)
  have hb_ne : (ρ : Measure ℝ) B ≠ 0 :=
    hB_open.measure_ne_zero (η.toProbabilityMeasure : Measure ℝ) (Metric.nonempty_ball.mpr (by norm_num))
  have hb_pos : 0 < ((ρ : Measure ℝ) B).toReal :=
    ENNReal.toReal_pos hb_ne (measure_ne_top _ _)
  set a : ℝ := ((μ : Measure ℝ) B).toReal
  set b : ℝ := ((ρ : Measure ℝ) B).toReal
  let μB : FiniteMeasure ℝ := μ.restrict B
  let ρB : FiniteMeasure ℝ := ρ.restrict B
  -- Product transport-growth plan on `B × B`
  let plan : FiniteMeasure (ℝ × ℝ) := ⟨(μB : Measure ℝ).prod (ρB : Measure ℝ), inferInstance⟩
  let q₀ : ℝ × ℝ → ℝ≥0 := fun _ ↦ Real.toNNReal (Real.sqrt b)⁻¹
  let q₁ : ℝ × ℝ → ℝ≥0 := fun _ ↦ Real.toNNReal (Real.sqrt a)⁻¹
  have hq₀_sq : ((q₀ (0, 0) : ℝ) ^ 2) = b⁻¹ := by
    dsimp only [q₀]
    rw [Real.coe_toNNReal _ (by positivity), inv_pow, Real.sq_sqrt hb_pos.le]
  have hq₁_sq : ((q₁ (0, 0) : ℝ) ^ 2) = a⁻¹ := by
    dsimp only [q₁]
    rw [Real.coe_toNNReal _ (by positivity), inv_pow, Real.sq_sqrt ha_pos.le]
  have hs₀ : Integrable (fun y : ℝ × ℝ ↦ (q₀ y : ℝ) ^ 2) plan.toMeasure := by
    dsimp only [q₀]; exact integrable_const _
  have hs₁ : Integrable (fun y : ℝ × ℝ ↦ (q₁ y : ℝ) ^ 2) plan.toMeasure := by
    dsimp only [q₁]; exact integrable_const _
  have hm0 : (⟨transportGrowth plan Prod.fst q₀ hs₀⟩ : HKMeasure ℝ) = ⟨μB⟩ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure ((μB : Measure ℝ).prod (ρB : Measure ℝ)) Prod.fst q₀ = (μB : Measure ℝ)
    unfold transportGrowthMeasure
    have hwd : ((μB : Measure ℝ).prod (ρB : Measure ℝ)).withDensity (fun y ↦ ((q₀ y : ℝ≥0∞) ^ 2)) =
        (ENNReal.ofReal b⁻¹) • ((μB : Measure ℝ).prod (ρB : Measure ℝ)) := by
      have hsq : ∀ y : ℝ × ℝ, (q₀ y : ℝ≥0∞) ^ 2 = ENNReal.ofReal b⁻¹ := fun _ ↦ by
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hq₀_sq]
      simp_rw [hsq]
      exact withDensity_const _
    rw [hwd, Measure.map_smul, Measure.map_fst_prod]
    · have hρB_univ : (ρB : Measure ℝ) univ = ENNReal.ofReal b := by
        change (ρ : Measure ℝ).restrict B univ = _
        rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hρB_univ, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hb_pos.le),
        inv_mul_cancel₀ hb_pos.ne', ENNReal.ofReal_one, one_smul]
    · exact measurable_fst.aemeasurable
  have hm1 : (⟨transportGrowth plan Prod.snd q₁ hs₁⟩ : HKMeasure ℝ) = ⟨ρB⟩ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure ((μB : Measure ℝ).prod (ρB : Measure ℝ)) Prod.snd q₁ = (ρB : Measure ℝ)
    unfold transportGrowthMeasure
    have hwd : ((μB : Measure ℝ).prod (ρB : Measure ℝ)).withDensity (fun y ↦ ((q₁ y : ℝ≥0∞) ^ 2)) =
        (ENNReal.ofReal a⁻¹) • ((μB : Measure ℝ).prod (ρB : Measure ℝ)) := by
      have hsq : ∀ y : ℝ × ℝ, (q₁ y : ℝ≥0∞) ^ 2 = ENNReal.ofReal a⁻¹ := fun _ ↦ by
        rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hq₁_sq]
      simp_rw [hsq]
      exact withDensity_const _
    rw [hwd, Measure.map_smul, Measure.map_snd_prod]
    · have hμB_univ : (μB : Measure ℝ) univ = ENNReal.ofReal a := by
        change (μ : Measure ℝ).restrict B univ = _
        rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hμB_univ, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le),
        inv_mul_cancel₀ ha_pos.ne', ENNReal.ofReal_one, one_smul]
    · exact measurable_snd.aemeasurable
  have hB_cost := hkDistance_sq_le_transportGrowth plan measurable_fst measurable_snd
    (q₀ := q₀) (q₁ := q₁) measurable_const measurable_const hs₀ hs₁
  rw [hm0, hm1] at hB_cost
  have hcos_pos : 0 < Real.cos (3 / 2 : ℝ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hae_B : ∀ᵐ y : ℝ × ℝ ∂plan.toMeasure, y.1 ∈ B ∧ y.2 ∈ B := by
    have h1 : ∀ᵐ x ∂(μB : Measure ℝ), x ∈ B := ae_restrict_mem hB_meas
    have h2 : ∀ᵐ z ∂(ρB : Measure ℝ), z ∈ B := ae_restrict_mem hB_meas
    have hp1 : ((μB : Measure ℝ).prod (ρB : Measure ℝ)) {y : ℝ × ℝ | ¬(y.1 ∈ B ∧ y.2 ∈ B)} = 0 := by
      have hsub : {y : ℝ × ℝ | ¬(y.1 ∈ B ∧ y.2 ∈ B)} ⊆ (Bᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ) := by
        intro y hy
        by_cases h1' : y.1 ∈ B
        · exact Or.inr ⟨mem_univ _, fun h2' ↦ hy ⟨h1', h2'⟩⟩
        · exact Or.inl ⟨h1', mem_univ _⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod]
        have hzero : (μB : Measure ℝ) Bᶜ = 0 := by
          change (μ : Measure ℝ).restrict B Bᶜ = 0
          simp [Measure.restrict_apply hB_meas.compl]
        simp [hzero]
      · rw [Measure.prod_prod]
        have hzero : (ρB : Measure ℝ) Bᶜ = 0 := by
          change (ρ : Measure ℝ).restrict B Bᶜ = 0
          simp [Measure.restrict_apply hB_meas.compl]
        simp [hzero]
    exact ae_iff.mpr hp1
  have hpi_mass : (plan.toMeasure univ).toReal = a * b := by
    change (((μB : Measure ℝ).prod (ρB : Measure ℝ)) univ).toReal = a * b
    rw [← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    change ((μ : Measure ℝ).restrict B univ).toReal * ((ρ : Measure ℝ).restrict B univ).toReal = a * b
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  have hB_le : hkDistance ⟨μB⟩ ⟨ρB⟩ ^ 2 ≤ a + b - 2 * Real.sqrt (a * b) * Real.cos (3 / 2 : ℝ) := by
    have hint_l : Integrable (fun y : ℝ × ℝ ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist y.1 y.2) (Real.pi / 2))) plan.toMeasure := by
      refine ((hs₀.add hs₁).sub ?_)
      have hmeas : Measurable (fun y : ℝ × ℝ ↦ Real.cos (min (dist y.1 y.2) (Real.pi / 2))) :=
        Real.continuous_cos.measurable.comp
          ((continuous_dist.comp (continuous_fst.prodMk continuous_snd)).measurable.min measurable_const)
      change Integrable (fun y : ℝ × ℝ ↦ (2 * (q₀ (0, 0) : ℝ) * (q₁ (0, 0) : ℝ)) *
        Real.cos (min (dist y.1 y.2) (Real.pi / 2))) plan.toMeasure
      refine Integrable.mono' (integrable_const (2 * (q₀ (0, 0) : ℝ) * (q₁ (0, 0) : ℝ)))
        (measurable_const.mul hmeas).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hpt : ∀ᵐ y : ℝ × ℝ ∂plan.toMeasure,
        (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
          2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist y.1 y.2) (Real.pi / 2)) ≤
          b⁻¹ + a⁻¹ - 2 * (Real.sqrt b)⁻¹ * (Real.sqrt a)⁻¹ * Real.cos (3 / 2 : ℝ) := by
      filter_upwards [hae_B] with y hy
      have hdist_le : dist y.1 y.2 ≤ 3 / 2 := by
        have h1 : dist y.1 (k : ℝ) < 3 / 4 := hy.1
        have h2 : dist y.2 (k : ℝ) < 3 / 4 := hy.2
        linarith [dist_triangle_right y.1 y.2 (k : ℝ)]
      have hmin_le : min (dist y.1 y.2) (Real.pi / 2) ≤ 3 / 2 :=
        (min_le_left _ _).trans hdist_le
      have hcos_ge : Real.cos (3 / 2 : ℝ) ≤ Real.cos (min (dist y.1 y.2) (Real.pi / 2)) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_min dist_nonneg (by positivity))
          (by linarith [Real.pi_gt_three]) hmin_le
      have hq0_eq : (q₀ y : ℝ) = (Real.sqrt b)⁻¹ := Real.coe_toNNReal _ (by positivity)
      have hq1_eq : (q₁ y : ℝ) = (Real.sqrt a)⁻¹ := Real.coe_toNNReal _ (by positivity)
      rw [hq0_eq, hq1_eq, inv_pow, inv_pow, Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * (Real.sqrt b)⁻¹ * (Real.sqrt a)⁻¹)
        (sub_nonneg.mpr hcos_ge)]
    refine hB_cost.trans ((integral_mono_ae hint_l (integrable_const _) hpt).trans_eq ?_)
    rw [integral_const, smul_eq_mul, Measure.real_def, hpi_mass]
    have hsq_ab : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha_pos.le b
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_pos.le
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_pos.le
    rw [hsq_ab]
    field_simp [ha_pos.ne', hb_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', (Real.sqrt_pos.mpr hb_pos).ne']
    have hsqprod : Real.sqrt b * Real.sqrt a * (Real.sqrt b * Real.sqrt a) = a * b := by
      calc
        Real.sqrt b * Real.sqrt a * (Real.sqrt b * Real.sqrt a)
            = Real.sqrt a ^ 2 * Real.sqrt b ^ 2 := by ring
        _ = a * b := by rw [hsqa, hsqb]
    calc
      (a + b) * Real.sqrt b * Real.sqrt a - a * b * 2 * Real.cos (3 / 2 : ℝ)
          = (a + b) * Real.sqrt b * Real.sqrt a -
              (Real.sqrt b * Real.sqrt a * (Real.sqrt b * Real.sqrt a)) * 2 * Real.cos (3 / 2 : ℝ) := by
            rw [hsqprod]
      _ = Real.sqrt b * Real.sqrt a * (a + b - 2 * Real.sqrt b * Real.sqrt a * Real.cos (3 / 2 : ℝ)) := by
            ring
  have hsum_μ : μB + μ.restrict Bᶜ = μ := FiniteMeasureOps.restrict_add_compl μ hB_meas
  have hsum_ρ : ρB + ρ.restrict Bᶜ = ρ := FiniteMeasureOps.restrict_add_compl ρ hB_meas
  have hadd := hkDistance_sq_add_le ⟨μB⟩ ⟨ρB⟩ ⟨μ.restrict Bᶜ⟩ ⟨ρ.restrict Bᶜ⟩
  have hadd_eq_l : (⟨μB + μ.restrict Bᶜ⟩ : HKMeasure ℝ) = ν₀.toHKMeasure :=
    HKMeasure.equiv.injective hsum_μ
  have hadd_eq_r : (⟨ρB + ρ.restrict Bᶜ⟩ : HKMeasure ℝ) = η.toHKMeasure :=
    HKMeasure.equiv.injective hsum_ρ
  rw [hadd_eq_l, hadd_eq_r] at hadd
  have hcompl := hkDistance_sq_le_mass_add ⟨μ.restrict Bᶜ⟩ ⟨ρ.restrict Bᶜ⟩
  have hm_μc : ((μ.restrict Bᶜ : Measure ℝ) univ).toReal = 1 - a := by
    change ((ν₀.toProbabilityMeasure : Measure ℝ).restrict Bᶜ univ).toReal = 1 - a
    rw [Measure.restrict_apply_univ, prob_compl_eq_one_sub hB_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  have hm_ρc : ((ρ.restrict Bᶜ : Measure ℝ) univ).toReal = 1 - b := by
    change ((η.toProbabilityMeasure : Measure ℝ).restrict Bᶜ univ).toReal = 1 - b
    rw [Measure.restrict_apply_univ, prob_compl_eq_one_sub hB_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  have hhk_lt : hkDistance ν₀.toHKMeasure η.toHKMeasure ^ 2 < 2 := by
    change hkDistance ⟨μ.restrict Bᶜ⟩ ⟨ρ.restrict Bᶜ⟩ ^ 2 ≤
      ((μ.restrict Bᶜ : Measure ℝ) univ).toReal + ((ρ.restrict Bᶜ : Measure ℝ) univ).toReal at hcompl
    rw [hm_μc, hm_ρc] at hcompl
    have hgain : 0 < 2 * Real.sqrt (a * b) * Real.cos (3 / 2 : ℝ) := by positivity
    linarith
  rw [SHKMeasure.dist_eq_arccos, ← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) (by linarith) (by linarith [sq_nonneg (hkDistance ν₀.toHKMeasure η.toHKMeasure)])

/-- `[on actual measures]` **E6 Theorem 2.1(2b) (Unconditional exact `SHK` JKO step attainment on
unbounded `ℝ` for ALL `τ > 0` and ANY finite open-positive Borel reference `γ`).**
Uses the global minimiser `bar γ = γ / γ(ℝ)` to keep the affinity `cos SHK(ν₀, ν_n)` strictly
bounded away from `0` for arbitrarily large `τ > 0`, then applies `SharpFarCut.squared_distance_gain`
and `SHKMeasure.exists_subseq_of_ballTail`. -/
theorem weightedNegPower_shk_exists_mmStep {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure] (ν₀ : SHKMeasure ℝ) :
    let φ : SHKMeasure ℝ → EReal := fun ν ↦ (negPowerEnergy γ q ν.toHKMeasure : EReal)
    ∃ ν : SHKMeasure ℝ, IsMMStep φ τ ν₀ ν := by
  intro φ
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hlsc : LowerSemicontinuous φ := by
    simpa only [φ, negPowerEnergy_eq_relaxedEnergy γ hq0 hq1] using
      LSC.lowerSemicontinuous_relaxedEnergy_shk_finite γ hE
  have hstep_lsc : LowerSemicontinuous (mmFunctional φ τ ν₀) :=
    lowerSemicontinuous_mmFunctional hlsc τ ν₀
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hγ_pos : 0 < (γ univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
  let G : ℝ := (γ univ).toReal
  let barγ : SHKMeasure ℝ := normalizedRefSHK γ hγ_pos
  have hbar_open : (barγ.toProbabilityMeasure : Measure ℝ).IsOpenPosMeasure := by
    refine ⟨fun U hU hUne hzero ↦ ?_⟩
    change ((γ univ)⁻¹ • γ) U = 0 at hzero
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hzero
    rcases hzero with hinv | hγU
    · exact ENNReal.inv_ne_zero.mpr (measure_ne_top γ univ) hinv
    · exact hU.measure_ne_zero γ hUne hγU
  have hθ_lt : dist ν₀ barγ < Real.pi / 2 := shk_dist_lt_pi_div_two_of_openPos ν₀ barγ hbar_open
  have hbar_E : negPowerEnergy γ q barγ.toHKMeasure = -(G ^ (1 - q)) := by
    have h1 := weightedNegPowerEnergySHK_normalizedRef hq0 hq1 γ hγ_pos
    unfold weightedNegPowerEnergySHK weightedNegPowerEnergyHK at h1
    rw [← negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 barγ.toHKMeasure] at h1
    exact EReal.coe_injective h1
  have hbar_min (ν : SHKMeasure ℝ) : -(G ^ (1 - q)) ≤ negPowerEnergy γ q ν.toHKMeasure := by
    have h := negPowerEnergy_holder_lower γ hq0 hq1 ν.toHKMeasure
    have hm : ((ν.toHKMeasure.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
      change ((ν.toProbabilityMeasure : Measure ℝ) univ).toReal = 1
      rw [measure_univ, ENNReal.toReal_one]
    dsimp only [G]
    simpa only [Measure.real_def, hm, Real.one_rpow, mul_one] using h
  let fJ : SHKMeasure ℝ → ℝ := fun ν ↦ negPowerEnergy γ q ν.toHKMeasure + dist ν₀ ν ^ 2 / (2 * τ)
  have hJ_real (ν : SHKMeasure ℝ) : mmFunctional φ τ ν₀ ν = (fJ ν : EReal) := by
    simp [mmFunctional, φ, fJ, ← EReal.coe_add]
  have hbdd : BddBelow (range fJ) := ⟨-(G ^ (1 - q)), by
    rintro _ ⟨ν, rfl⟩
    have hnn : 0 ≤ dist ν₀ ν ^ 2 / (2 * τ) := div_nonneg (sq_nonneg _) (by positivity)
    linarith [hbar_min ν]⟩
  let infJ : ℝ := sInf (range fJ)
  have hinf_le_bar : infJ ≤ -(G ^ (1 - q)) + dist ν₀ barγ ^ 2 / (2 * τ) := by
    have h1 : fJ barγ = -(G ^ (1 - q)) + dist ν₀ barγ ^ 2 / (2 * τ) := by
      dsimp only [fJ]; rw [hbar_E]
    exact (csInf_le hbdd ⟨barγ, rfl⟩).trans_eq h1
  have hex_seq : ∀ n : ℕ, ∃ ν : SHKMeasure ℝ, fJ ν < infJ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have : Nonempty (SHKMeasure ℝ) := ⟨ν₀⟩
    obtain ⟨_, ⟨ν, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (range_nonempty fJ)
      (lt_add_of_pos_right infJ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨ν, hlt⟩
  choose ν hν_min using hex_seq
  -- Uniform strict affinity lower bound `I_* > 0` for all sufficiently large `n`
  let θ_sq_mid : ℝ := (dist ν₀ barγ ^ 2 + (Real.pi / 2) ^ 2) / 2
  have hθ_sq_lt : dist ν₀ barγ ^ 2 < (Real.pi / 2) ^ 2 :=
    pow_lt_pow_left₀ hθ_lt dist_nonneg two_ne_zero
  have hmid_lt : θ_sq_mid < (Real.pi / 2) ^ 2 := by dsimp only [θ_sq_mid]; linarith
  have hmid_nn : 0 ≤ θ_sq_mid := by dsimp only [θ_sq_mid]; positivity
  let θ_1 : ℝ := Real.sqrt θ_sq_mid
  have hθ1_lt : θ_1 < Real.pi / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hmid_lt
  let I_star : ℝ := Real.cos θ_1
  have hI_star_pos : 0 < I_star :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.sqrt_nonneg θ_sq_mid, Real.pi_pos], hθ1_lt⟩
  have haff_ev : ∀ᶠ n in atTop, I_star ≤ Real.cos (dist ν₀ (ν n)) := by
    have hgap : 0 < (θ_sq_mid - dist ν₀ barγ ^ 2) / (2 * τ) :=
      div_pos (by dsimp only [θ_sq_mid]; linarith) (by positivity)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hgap)] with n hn
    have h1 : -(G ^ (1 - q)) + dist ν₀ (ν n) ^ 2 / (2 * τ) ≤
        -(G ^ (1 - q)) + dist ν₀ barγ ^ 2 / (2 * τ) + 1 / ((n : ℝ) + 1) := by
      have hlo := hbar_min (ν n)
      linarith [hν_min n, hinf_le_bar]
    have hdsq : dist ν₀ (ν n) ^ 2 ≤ θ_sq_mid := by
      have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * τ)).mp hn
      have h3 := mul_le_mul_of_nonneg_left (show dist ν₀ (ν n) ^ 2 / (2 * τ) ≤
        dist ν₀ barγ ^ 2 / (2 * τ) + 1 / ((n : ℝ) + 1) by linarith) (by positivity : (0 : ℝ) ≤ 2 * τ)
      have hL : 2 * τ * (dist ν₀ (ν n) ^ 2 / (2 * τ)) = dist ν₀ (ν n) ^ 2 := by field_simp [hτ.ne']
      have hR : 2 * τ * (dist ν₀ barγ ^ 2 / (2 * τ) + 1 / ((n : ℝ) + 1)) =
          dist ν₀ barγ ^ 2 + 2 * τ * (1 / ((n : ℝ) + 1)) := by field_simp [hτ.ne']
      linarith
    have hd_le : dist ν₀ (ν n) ≤ θ_1 := by
      rw [← Real.sqrt_sq (dist_nonneg (x := ν₀) (y := ν n))]
      exact Real.sqrt_le_sqrt hdsq
    exact Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [Real.pi_pos]) hd_le
  -- Uniform ball-tail tightness via `SharpFarCut.squared_distance_gain`
  have htight : ∀ η : ℝ, 0 < η → ∃ R : ℝ,
      ∀ᶠ n in atTop, HKMeasure.ballTail 0 R (ν n).toHKMeasure ≤ η := by
    intro η hη
    have hlim_r : Tendsto (fun r : ℝ ↦
        max (4 * HKMeasure.ballTail 0 r ν₀.toHKMeasure / I_star ^ 2)
          ((2 / I_star) * (Real.sqrt (HKMeasure.ballTail 0 r ν₀.toHKMeasure) +
            τ * (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q)))) atTop (𝓝 0) := by
      have ht0 := HKMeasure.tendsto_ballTail (0 : ℝ) ν₀.toHKMeasure
      have h1 : Tendsto (fun r : ℝ ↦ 4 * HKMeasure.ballTail 0 r ν₀.toHKMeasure / I_star ^ 2)
          atTop (𝓝 0) := by
        simpa using (ht0.const_mul 4).div_const (I_star ^ 2)
      have h2 : Tendsto (fun r : ℝ ↦
          (2 / I_star) * (Real.sqrt (HKMeasure.ballTail 0 r ν₀.toHKMeasure) +
            τ * (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q))) atTop (𝓝 0) := by
        have ha : Tendsto (fun r : ℝ ↦ Real.sqrt (HKMeasure.ballTail 0 r ν₀.toHKMeasure))
            atTop (𝓝 0) := by
          simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht0
        have hb : Tendsto (fun r : ℝ ↦
            τ * (γ (Metric.ball (0 : ℝ) (r + Real.pi / 2))ᶜ).toReal ^ (1 - q)) atTop (𝓝 0) := by
          have hshift : Tendsto (fun r : ℝ ↦ r + Real.pi / 2) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_id
          have hc := ((Real.continuous_rpow_const h1q.le).continuousAt.tendsto).comp
            ((tendsto_measure_ball_compl_zero γ).comp hshift)
          simpa [Function.comp_def, Real.zero_rpow h1q.ne'] using hc.const_mul τ
        simpa using (ha.add hb).const_mul (2 / I_star)
      simpa using h1.max h2
    have hlim_eps0 : Tendsto (fun r : ℝ ↦ Real.sqrt (HKMeasure.ballTail 0 r ν₀.toHKMeasure))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (HKMeasure.tendsto_ballTail (0 : ℝ) ν₀.toHKMeasure)
    obtain ⟨r, hr_eta, hr_small⟩ :=
      ((hlim_r.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))).and
        (hlim_eps0.eventually (gt_mem_nhds (show 0 < I_star / 4 by positivity)))).exists
    refine ⟨r + Real.pi / 2, ?_⟩
    have hlim_n : Tendsto (fun n : ℕ ↦ (2 / I_star) * (τ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul τ).const_mul (2 / I_star)
    filter_upwards [haff_ev, hlim_n.eventually (gt_mem_nhds (show 0 < η / 2 by positivity))]
      with n hI_ge hn_err
    let source : Set ℝ := Metric.ball (0 : ℝ) r
    let keep : Set ℝ := Metric.ball (0 : ℝ) (r + Real.pi / 2)
    set a : ℝ := HKMeasure.ballTail 0 (r + Real.pi / 2) (ν n).toHKMeasure
    set ε : ℝ := HKMeasure.ballTail 0 r ν₀.toHKMeasure
    have ha_nn : 0 ≤ a := HKMeasure.ballTail_nonneg 0 _ _
    have hε_nn : 0 ≤ ε := HKMeasure.ballTail_nonneg 0 _ _
    have ha_le1 : a ≤ 1 := by
      change (((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ).toReal ≤ 1
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
    have ha_lt1_enn : ((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ < 1 := by
      -- If `a = 1`, `hkDistance_farCut_ball` forces `I_n ≤ √ε < I_star / 4`, contradicting `I_star ≤ I_n`!
      by_contra hnot
      have hge1 : 1 ≤ ((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ := le_of_not_gt hnot
      have heq1 : ((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ = 1 :=
        le_antisymm prob_le_one hge1
      have ha1 : a = 1 := by
        change (((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ).toReal = 1
        rw [heq1, ENNReal.toReal_one]
      have hkeep0 : ((ν n).toProbabilityMeasure : Measure ℝ) keep = 0 :=
        (prob_compl_eq_one_iff Metric.isOpen_ball.measurableSet).mp heq1
      have hrest0 : (⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩ : HKMeasure ℝ) = ⟨0⟩ := by
        apply HKMeasure.equiv.injective
        apply FiniteMeasure.toMeasure_injective
        change ((ν n).toProbabilityMeasure : Measure ℝ).restrict keep = 0
        exact Measure.restrict_eq_zero.mpr hkeep0
      have hfar := hkDistance_farCut_ball (0 : ℝ) r ν₀.toHKMeasure (ν n).toHKMeasure
      rw [hrest0, hkDistance_zero_right_sq] at hfar
      have hm0 : ((ν₀.toHKMeasure.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
        change ((ν₀.toProbabilityMeasure : Measure ℝ) univ).toReal = 1
        rw [measure_univ, ENNReal.toReal_one]
      have hcos := SHKMeasure.sphere.cos_dist ν₀ (ν n)
      change Real.cos (dist ν₀ (ν n)) = 1 - hkDistance ν₀.toHKMeasure (ν n).toHKMeasure ^ 2 / 2 at hcos
      rw [hm0] at hfar
      change 1 ≤ hkDistance ν₀.toHKMeasure (ν n).toHKMeasure ^ 2 - a + 2 * Real.sqrt (a * ε) at hfar
      rw [ha1, one_mul] at hfar
      linarith
    -- Case split: `a * I < 2 * √(a * ε)` vs `2 * √(a * ε) ≤ a * I`
    by_cases hcase : a * Real.cos (dist ν₀ (ν n)) < 2 * Real.sqrt (a * ε)
    · have ha_bound : a ≤ 4 * ε / I_star ^ 2 := by
        rcases ha_nn.eq_or_lt with ha0 | ha_pos
        · rw [← ha0]; positivity
        have h1 : a * I_star < 2 * Real.sqrt (a * ε) :=
          (mul_le_mul_of_nonneg_left hI_ge ha_nn).trans_lt hcase
        have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha_nn hε_nn)] at hsq
        have h2 : a * I_star ^ 2 ≤ 4 * ε := by nlinarith
        exact (le_div_iff₀ (sq_pos_of_pos hI_star_pos)).mpr h2
      have hle_max : 4 * ε / I_star ^ 2 ≤ max (4 * ε / I_star ^ 2)
          ((2 / I_star) * (Real.sqrt ε + τ * (γ keepᶜ).toReal ^ (1 - q))) := le_max_left _ _
      linarith
    · push Not at hcase
      let ν' : SHKMeasure ℝ := (ν n).normalizedRestrict Metric.isOpen_ball.measurableSet ha_lt1_enn
      have hgain : dist ν₀ ν' ^ 2 / 2 ≤ dist ν₀ (ν n) ^ 2 / 2 -
          (a * Real.cos (dist ν₀ (ν n)) / 2 - Real.sqrt (a * ε)) := by
        have hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y := fun x hx y hy ↦ by
          have hx' : dist x 0 < r := hx
          have hy' : r + Real.pi / 2 ≤ dist y 0 := le_of_not_gt hy
          linarith [dist_triangle_left y 0 x, dist_comm x y]
        exact SharpFarCut.squared_distance_gain ν₀ (ν n)
          Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsep ha_lt1_enn hcase
      -- Normalization IMPROVES energy inside `keep` (`(1 - a)^{-q} ≥ 1`)!
      have hE_diff : negPowerEnergy γ q ν'.toHKMeasure - negPowerEnergy γ q (ν n).toHKMeasure ≤
          (γ keepᶜ).toReal ^ (1 - q) := by
        have h1ma_pos : 0 < 1 - a := by
          have h1 : a < 1 := by
            change (((ν n).toProbabilityMeasure : Measure ℝ) keepᶜ).toReal < 1
            simpa only [ENNReal.toReal_one] using
              (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 ha_lt1_enn
          linarith
        have hkeep_mass : (((ν n).toHKMeasure.toFiniteMeasure.restrict keep : Measure ℝ) univ).toReal = 1 - a := by
          change (((ν n).toProbabilityMeasure : Measure ℝ).restrict keep univ).toReal = 1 - a
          rw [Measure.restrict_apply_univ, ← compl_compl keep,
            prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet.compl,
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
          rfl
        have hscale : ν'.toHKMeasure =
            ⟨(Real.toNNReal (1 - a)⁻¹) • (ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩ := by
          apply HKMeasure.equiv.injective
          apply FiniteMeasure.toMeasure_injective
          change ((ν'.toProbabilityMeasure : Measure ℝ)) =
            (Real.toNNReal (1 - a)⁻¹ : ℝ≥0∞) • ((ν n).toProbabilityMeasure : Measure ℝ).restrict keep
          rw [SHKMeasure.normalizedRestrict_toMeasure]
          congr 1
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
            ENNReal.ofReal_inv_of_pos h1ma_pos]
          congr 1
          have h1 : ((ν n).toProbabilityMeasure : Measure ℝ) keep = ENNReal.ofReal (1 - a) := by
            rw [← hkeep_mass]
            change ((ν n).toProbabilityMeasure : Measure ℝ) keep =
              ENNReal.ofReal (((ν n).toProbabilityMeasure : Measure ℝ).restrict keep univ).toReal
            rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact h1
        have hE_nu' : negPowerEnergy γ q ν'.toHKMeasure =
            ((1 - a)⁻¹) ^ q * negPowerEnergy γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩ := by
          rw [hscale, negPowerEnergy_smul, Real.coe_toNNReal _ (by positivity)]
        have hpow_ge1 : 1 ≤ ((1 - a)⁻¹) ^ q := by
          have h1 : 1 ≤ (1 - a)⁻¹ := one_le_inv₀ h1ma_pos |>.mpr (by linarith)
          exact Real.one_le_rpow h1 hq0.le
        have hinside_le : negPowerEnergy γ q ν'.toHKMeasure ≤
            negPowerEnergy γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩ := by
          rw [hE_nu']
          have hnp := negPowerEnergy_nonpos γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩
          nlinarith
        have hkeep_meas : MeasurableSet keep := Metric.isOpen_ball.measurableSet
        have hsplit := negPowerEnergy_restrict_add_compl γ hkeep_meas hq0 hq1
          (ν n).toHKMeasure.toFiniteMeasure
        have hcompl_le := negPowerEnergy_restrict_compl_le hq0 hq1 γ (ν n).toHKMeasure hkeep_meas
        change negPowerEnergy γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keep⟩ +
          negPowerEnergy γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keepᶜ⟩ =
          negPowerEnergy γ q (ν n).toHKMeasure at hsplit
        change -negPowerEnergy γ q ⟨(ν n).toHKMeasure.toFiniteMeasure.restrict keepᶜ⟩ ≤
          (γ keepᶜ).toReal ^ (1 - q) * a ^ q at hcompl_le
        have haq_le1 : a ^ q ≤ 1 := by
          simpa [Real.one_rpow] using Real.rpow_le_rpow ha_nn ha_le1 hq0.le
        have hprod_le : (γ keepᶜ).toReal ^ (1 - q) * a ^ q ≤ (γ keepᶜ).toReal ^ (1 - q) :=
          mul_le_of_le_one_right (Real.rpow_nonneg ENNReal.toReal_nonneg _) haq_le1
        linarith
      have hcomp : fJ (ν n) ≤ fJ ν' + 1 / ((n : ℝ) + 1) := by
        have hinf_le : infJ ≤ fJ ν' := csInf_le hbdd ⟨ν', rfl⟩
        linarith [hν_min n]
      have hgain_div : (a * Real.cos (dist ν₀ (ν n)) / 2 - Real.sqrt (a * ε)) / τ ≤
          dist ν₀ (ν n) ^ 2 / (2 * τ) - dist ν₀ ν' ^ 2 / (2 * τ) := by
        have h1 := div_le_div_of_nonneg_right hgain hτ.le
        field_simp [hτ.ne'] at h1 ⊢
        linarith
      have hsqrt_le : Real.sqrt (a * ε) ≤ Real.sqrt ε :=
        Real.sqrt_le_sqrt (mul_le_of_le_one_left hε_nn ha_le1)
      have haI_le : a * I_star / 2 ≤ Real.sqrt ε + τ * (γ keepᶜ).toReal ^ (1 - q) + τ * (1 / ((n : ℝ) + 1)) := by
        have h1 : (a * Real.cos (dist ν₀ (ν n)) / 2 - Real.sqrt (a * ε)) / τ ≤
            (γ keepᶜ).toReal ^ (1 - q) + 1 / ((n : ℝ) + 1) := by
          dsimp only [fJ] at hcomp
          linarith
        have h2 := (div_le_iff₀ hτ).mp h1
        have h3 : a * I_star / 2 ≤ a * Real.cos (dist ν₀ (ν n)) / 2 := by
          have := mul_le_mul_of_nonneg_left hI_ge ha_nn
          linarith
        linarith
      have ha_le : a ≤ (2 / I_star) * (Real.sqrt ε + τ * (γ keepᶜ).toReal ^ (1 - q)) +
          (2 / I_star) * (τ * (1 / ((n : ℝ) + 1))) := by
        have h1 := mul_le_mul_of_nonneg_left haI_le (show (0 : ℝ) ≤ 2 / I_star by positivity)
        have hL : (2 / I_star) * (a * I_star / 2) = a := by field_simp [hI_star_pos.ne']
        rw [hL] at h1
        linarith
      have hle_max : (2 / I_star) * (Real.sqrt ε + τ * (γ keepᶜ).toReal ^ (1 - q)) ≤
          max (4 * ε / I_star ^ 2)
            ((2 / I_star) * (Real.sqrt ε + τ * (γ keepᶜ).toReal ^ (1 - q))) := le_max_right _ _
      linarith
  obtain ⟨z, ψ, hψ_mono, hz_lim⟩ := SHKMeasure.exists_subseq_of_ballTail 0 ν htight
  refine ⟨z, fun η ↦ ?_⟩
  have hz_le : mmFunctional φ τ ν₀ z ≤ (infJ : EReal) := by
    rw [hJ_real, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim_sub : Tendsto (fun k : ℕ ↦ 1 / (((ψ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    have hle_ev : ∀ᶠ k in atTop, mmFunctional φ τ ν₀ (ν (ψ k)) ≤ ((infJ + ε : ℝ) : EReal) := by
      filter_upwards [hlim_sub.eventually (gt_mem_nhds hε)] with k hk
      rw [hJ_real, EReal.coe_le_coe_iff]
      linarith [hν_min (ψ k)]
    have h1 := le_coe_of_tendsto (fun w ↦ by rw [hJ_real]; exact EReal.coe_ne_bot _)
      hstep_lsc hz_lim (by
        filter_upwards [hle_ev] with k hk
        refine ⟨lt_of_le_of_lt hk (EReal.coe_lt_top _), ?_⟩
        rwa [hJ_real, EReal.toReal_coe, ← EReal.coe_le_coe_iff, ← hJ_real])
    rwa [hJ_real, EReal.coe_le_coe_iff] at h1
  refine hz_le.trans ?_
  rw [hJ_real, EReal.coe_le_coe_iff]
  exact csInf_le hbdd ⟨η, rfl⟩

end GlobalJKOAttainment

/-! ## Part 4: Unconditional Global `EVI_0` Gradient Flows on `HKMeasure ℝ` and `SHKMeasure ℝ` -/

section GlobalWeightedFlows

/-- Closedness of `{μ : HKMeasure X | μ ≤ b • ref}` for a finite reference `ref` on a Polish space. -/
private theorem hk_isClosed_dominated_of_finite {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [IsFiniteMeasure ref] (b : ℝ≥0) :
    IsClosed {μ : HKMeasure X | μ.toFiniteMeasure.toMeasure ≤ b • ref} := by
  apply IsSeqClosed.isClosed
  intro v μ hv hlim
  have hf := (HKMeasure.continuous_toFiniteMeasure.tendsto μ).comp hlim
  let η : Measure X := b • ref
  have : IsFiniteMeasure η := ⟨by
    change (b : ℝ≥0∞) * ref univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ref univ)⟩
  have hmass : Tendsto (fun n : ℕ ↦ ((v n).toFiniteMeasure : Measure X) univ) atTop
      (𝓝 ((μ.toFiniteMeasure : Measure X) univ)) := by
    simpa only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, FiniteMeasure.mass,
      Function.comp_def, id_eq] using
      (ENNReal.continuous_coe.tendsto μ.toFiniteMeasure.mass).comp hf.mass
  apply Measure.le_iff'.mpr
  intro A
  rw [A.measure_eq_iInf_isOpen η]
  refine le_iInf fun G ↦ le_iInf fun hAG ↦ le_iInf fun hG ↦ ?_
  refine (measure_mono hAG).trans ?_
  have hcl : atTop.limsup (fun n : ℕ ↦ ((v n).toFiniteMeasure : Measure X) Gᶜ) ≤
      (μ.toFiniteMeasure : Measure X) Gᶜ :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto hf hG.isClosed_compl
  have hsub_lim : Tendsto (fun n : ℕ ↦ ((v n).toFiniteMeasure : Measure X) univ - η G) atTop
      (𝓝 ((μ.toFiniteMeasure : Measure X) univ - η G)) :=
    ENNReal.Tendsto.sub hmass tendsto_const_nhds (Or.inr (measure_ne_top η G))
  have hle_sub : (μ.toFiniteMeasure : Measure X) univ - η G ≤
      (μ.toFiniteMeasure : Measure X) Gᶜ := by
    rw [← hsub_lim.limsup_eq]
    refine (Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)).trans hcl
    rw [tsub_le_iff_left]
    calc
      ((v n).toFiniteMeasure : Measure X) univ
          = ((v n).toFiniteMeasure : Measure X) G + ((v n).toFiniteMeasure : Measure X) Gᶜ :=
            (measure_add_measure_compl hG.measurableSet).symm
      _ ≤ η G + ((v n).toFiniteMeasure : Measure X) Gᶜ :=
            add_le_add ((hv n : _ ≤ b • ref) G) le_rfl
  have huniv_le : (μ.toFiniteMeasure : Measure X) univ ≤
      (μ.toFiniteMeasure : Measure X) Gᶜ + η G := tsub_le_iff_right.mp hle_sub
  rw [← measure_add_measure_compl hG.measurableSet, add_comm] at huniv_le
  exact (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).mp huniv_le

/-- Domination by `b • ref` gives absolute continuity and `measureDensity ≤ b` a.e. for `HKMeasure`. -/
private theorem hk_ac_and_density_le_of_le_smul {X : Type*} [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] {μ : HKMeasure X} {b : ℝ≥0}
    (hdom : μ.toFiniteMeasure.toMeasure ≤ b • ref) :
    μ.toFiniteMeasure.toMeasure ≪ ref ∧
      ∀ᵐ x ∂ref, measureDensity μ ref x ≤ (b : ℝ) := by
  refine ⟨hdom.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left b), ?_⟩
  let ν := μ.toFiniteMeasure.toMeasure
  have hRN : ν.rnDeriv ref ≤ᵐ[ref] fun _ ↦ (b : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv ref)
    intro s hs _
    simpa only [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] using (Measure.setLIntegral_rnDeriv_le
        (μ := ν) (ν := ref) s).trans (hdom s)
  filter_upwards [hRN] with x hx
  exact ENNReal.toReal_mono ENNReal.coe_ne_top hx

/-- Converse domination for `HKMeasure`: `μ ≪ ref` and `measureDensity ≤ b` a.e. imply `μ ≤ b • ref`. -/
private theorem hk_le_smul_of_ac_and_density_le {X : Type*} [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] {μ : HKMeasure X}
    (hac : μ.toFiniteMeasure.toMeasure ≪ ref) {b : ℝ≥0}
    (hcap : ∀ᵐ x ∂ref, measureDensity μ ref x ≤ (b : ℝ)) :
    μ.toFiniteMeasure.toMeasure ≤ b • ref := by
  have hμ := measureDensity_decomposition μ ref
  rw [Measure.singularPart_eq_zero_of_ac hac, zero_add] at hμ
  have hb : b • ref = ref.withDensity (fun _ ↦ (b : ℝ≥0∞)) := (withDensity_const _).symm
  rw [hb, hμ]
  apply withDensity_mono
  filter_upwards [hcap] with x hx
  simpa only [← ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hx

/-- For `negPow q` (`0 < q < 1`) and a nonzero finite reference `m`, no `HK` JKO minimiser is zero. -/
private theorem negPow_hk_step_ne_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [IsFiniteMeasure m] (hm : m univ ≠ 0)
    {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    {μ ν : HKMeasure X}
    (hstep : IsMMStep (fun z : HKMeasure X ↦ (negPowerEnergy m q z : EReal)) τ μ ν) :
    ν.toFiniteMeasure ≠ 0 := by
  intro hzero
  have hν0 : ν = ⟨0⟩ := HKMeasure.equiv.injective hzero
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let ε : ℝ := τ ^ (1 / (1 - q))
  have hε : 0 < ε := Real.rpow_pos_of_pos hτ _
  let η : HKMeasure X := ⟨⟨ENNReal.ofReal ε • m, ⟨by
    simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m univ)]⟩⟩⟩
  have hη_wd : (η.toFiniteMeasure : Measure X) = m.withDensity (fun _ ↦ ENNReal.ofReal ε) := by
    ext s hs
    rw [withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]
    rfl
  have hη_dens : measureDensity η m =ᵐ[m] fun _ ↦ ε := by
    have hrn := Measure.rnDeriv_withDensity m (measurable_const : Measurable fun _ : X ↦ ENNReal.ofReal ε)
    rw [← hη_wd] at hrn
    filter_upwards [hrn] with x hx
    simp [measureDensity, hx, ENNReal.toReal_ofReal hε.le]
  have hE_η : negPowerEnergy m q η = -(ε ^ q * (m univ).toReal) := by
    unfold negPowerEnergy
    have hcongr : (fun x ↦ measureDensity η m x ^ q) =ᵐ[m] fun _ ↦ ε ^ q :=
      hη_dens.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, Measure.real_def]
    ring
  have hE_0 : negPowerEnergy m q ⟨0⟩ = 0 :=
    EReal.coe_injective ((negPowerEnergy_eq_relaxedEnergy m hq0 hq1 ⟨0⟩).trans
      (relaxedEnergy_zero m _ _))
  have hdist_η : dist μ η ^ 2 ≤
      ((μ.toFiniteMeasure : Measure X) univ).toReal + ε * (m univ).toReal := by
    have h1 : dist μ η ^ 2 ≤ ((μ.toFiniteMeasure : Measure X) univ).toReal +
        ((η.toFiniteMeasure : Measure X) univ).toReal := hkDistance_sq_le_mass_add μ η
    have hm_η : ((η.toFiniteMeasure : Measure X) univ).toReal = ε * (m univ).toReal := by
      change ((ENNReal.ofReal ε • m) univ).toReal = ε * (m univ).toReal
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    simpa only [hm_η] using h1
  have hdist_0 : dist μ ⟨0⟩ ^ 2 = ((μ.toFiniteMeasure : Measure X) univ).toReal :=
    hkDistance_zero_right_sq μ
  have hcmp := hstep η
  rw [hν0] at hcmp
  simp only [mmFunctional, hE_0, hE_η, ← EReal.coe_add, EReal.coe_le_coe_iff, hdist_0, zero_add] at hcmp
  have hdiv := div_le_div_of_nonneg_right hdist_η (by positivity : (0 : ℝ) ≤ 2 * τ)
  have hm_pos : 0 < (m univ).toReal := ENNReal.toReal_pos hm (measure_ne_top m univ)
  have hε_eq : ε = τ * ε ^ q := by
    have h1 : ε ^ (1 - q) = τ := by
      dsimp only [ε]
      rw [← Real.rpow_mul hτ.le, one_div_mul_cancel h1q.ne', Real.rpow_one]
    calc
      ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ = ε ^ ((1 - q) + q) := by congr 1; ring
      _ = ε ^ (1 - q) * ε ^ q := Real.rpow_add hε (1 - q) q
      _ = τ * ε ^ q := by rw [h1]
  have hgain : ε * (m univ).toReal / (2 * τ) - ε ^ q * (m univ).toReal < 0 := by
    have hrew : ε * (m univ).toReal / (2 * τ) - ε ^ q * (m univ).toReal =
        -(1 / 2 * ε ^ q * (m univ).toReal) := by
      calc
        ε * (m univ).toReal / (2 * τ) - ε ^ q * (m univ).toReal
            = (τ * ε ^ q) * (m univ).toReal / (2 * τ) - ε ^ q * (m univ).toReal := by
              conv_lhs => arg 1; arg 1; arg 1; rw [hε_eq]
        _ = -(1 / 2 * ε ^ q * (m univ).toReal) := by field_simp [hτ.ne']; ring
    rw [hrew]
    have hpos : 0 < 1 / 2 * ε ^ q * (m univ).toReal := by positivity
    linarith
  have hrew2 : (((μ.toFiniteMeasure : Measure X) univ).toReal + ε * (m univ).toReal) / (2 * τ) =
      ((μ.toFiniteMeasure : Measure X) univ).toReal / (2 * τ) + ε * (m univ).toReal / (2 * τ) := by ring
  linarith

/-- Uniform quadratic-in-time upper density domination along any compact `HK` `EVI_0` flow
for `negPow q` (`1 / 3 < q ≤ 1 / 2`), allowing vacuum in the initial datum `μ₀ ≤ u • m`. -/
private theorem compact_hk_flow_upper_domination {K : Set ℝ} [CompactSpace K]
    (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure] [Nonempty K]
    {q : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2)
    {F : ℝ → HKMeasure K → HKMeasure K}
    (hF : FiniteEnergyMMFlow (fun z : HKMeasure K ↦ (negPowerEnergy m q z : EReal)) 0 F)
    (hconv : WeaklyGeodesicallyConvex (fun z : HKMeasure K ↦ (negPowerEnergy m q z : EReal)) 0)
    {u : ℝ} (hu : 0 ≤ u) {μ₀ : HKMeasure K}
    (hμ₀ : μ₀.toFiniteMeasure.toMeasure ≤ Real.toNNReal u • m)
    {t : ℝ} (ht : 0 ≤ t) :
    (F t μ₀).toFiniteMeasure.toMeasure ≤
      Real.toNNReal ((Real.sqrt (max u 1) + 2 * q * t) ^ 2) • m := by
  have hq1 : q < 1 := by linarith
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hm_ne : m univ ≠ 0 := isOpen_univ.measure_ne_zero m univ_nonempty
  let φ : HKMeasure K → EReal := fun z ↦ (negPowerEnergy m q z : EReal)
  have hφ_eq (z : HKMeasure K) : φ z =
      relaxedEnergy (negPow q) hE m z (energyNegative_ne_top_of_finite_reference hE m z) :=
    negPowerEnergy_eq_relaxedEnergy m hq0 hq1 z
  -- First prove for nonzero `μ₀`
  have hnonzero : ∀ (v₀ : HKMeasure K), v₀.toFiniteMeasure ≠ 0 → ∀ (u' : ℝ), 0 ≤ u' →
      v₀.toFiniteMeasure.toMeasure ≤ Real.toNNReal u' • m →
      (F t v₀).toFiniteMeasure.toMeasure ≤
        Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * t) ^ 2) • m := by
    intro v₀ hv₀_ne u' hu' hv₀_dom
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hF.flow.map_zero v₀ (mem_univ v₀)]
      refine hv₀_dom.trans (measure_smul_mono_left_nnreal ?_)
      refine Real.toNNReal_mono ?_
      have h1 : u' ≤ max u' 1 := le_max_left _ _
      have h2 : max u' 1 = Real.sqrt (max u' 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      simp [mul_zero, add_zero, ← h2]
    · have hw_rel : WeaklyGeodesicallyConvex (fun z : HKMeasure K ↦
          relaxedEnergy (negPow q) hE m z (energyNegative_ne_top_of_finite_reference hE m z)) 0 := by
        simpa only [← hφ_eq] using hconv
      obtain ⟨τe, hτe, hscheme⟩ := cp_scheme_hk_interpolant m hE hw_rel
      -- Every exact scheme `U` from `v₀` obeys the quadratic density cap at every index `n`
      have hcap_scheme : ∀ {τ : ℝ} (_ : 0 < τ) {U : ℕ → HKMeasure K}, U 0 = v₀ →
          IsMMScheme φ τ U → ∀ n : ℕ,
            (U n).toFiniteMeasure.toMeasure ≤
              Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * (n : ℝ) * τ) ^ 2) • m := by
        intro τ hτ U hU0 hU
        have hband : ∀ n : ℕ, (U n).toFiniteMeasure ≠ 0 ∧ (U n).toFiniteMeasure.toMeasure ≪ m ∧
            ∀ᵐ x ∂m, measureDensity (U n) m x ≤
              (Real.sqrt (max u' 1) + 2 * q * (n : ℝ) * τ) ^ 2 := by
          intro n
          induction n with
          | zero =>
            rw [hU0]
            obtain ⟨hac, hdens⟩ := hk_ac_and_density_le_of_le_smul m hv₀_dom
            refine ⟨hv₀_ne, hac, hdens.mono fun x hx ↦ ?_⟩
            have h1 : (Real.toNNReal u' : ℝ) = u' := Real.coe_toNNReal u' hu'
            have h2 : u' ≤ max u' 1 := le_max_left _ _
            have h3 : (Real.sqrt (max u' 1) + 2 * q * ((0 : ℕ) : ℝ) * τ) ^ 2 = max u' 1 := by
              simp [Real.sq_sqrt (show (0 : ℝ) ≤ max u' 1 by positivity)]
            linarith
          | succ j ih =>
            obtain ⟨hne_j, hac_j, hdens_j⟩ := ih
            have hstep_j : IsMMStep φ τ (U j) (U (j + 1)) := hU.step j
            have hstep_rel : IsMMStep (fun z : HKMeasure K ↦
                relaxedEnergy (negPow q) hE m z (energyNegative_ne_top_of_finite_reference hE m z))
                τ (U j) (U (j + 1)) := by
              simpa only [← hφ_eq] using hstep_j
            have hne_succ : (U (j + 1)).toFiniteMeasure ≠ 0 :=
              negPow_hk_step_ne_zero m hm_ne hq0 hq1 hτ hstep_j
            have hac_succ : (U (j + 1)).toFiniteMeasure.toMeasure ≪ m :=
              cp_nouphill_ac_hk m hE hτ (U j) (U (j + 1)) hne_j hac_j hstep_rel
            let r_j : ℝ := Real.sqrt (max u' 1) + 2 * q * (j : ℝ) * τ
            let s_j : ℝ := Real.sqrt (max u' 1) + 2 * q * ((j + 1 : ℕ) : ℝ) * τ
            have hr_ge1 : 1 ≤ r_j := by
              have h1 : 1 ≤ Real.sqrt (max u' 1) := by
                conv_lhs => rw [← Real.sqrt_one]
                exact Real.sqrt_le_sqrt (le_max_right u' 1)
              have h2 : 0 ≤ 2 * q * (j : ℝ) * τ := by positivity
              linarith
            have hs_eq : s_j = r_j + 2 * τ * q := by
              dsimp only [r_j, s_j]; push_cast; ring
            have hr_pos : 0 < r_j := zero_lt_one.trans_le hr_ge1
            have hs_ge1 : 1 ≤ s_j := by linarith [show 0 ≤ 2 * τ * q by positivity]
            have hs_pos : 0 < s_j := zero_lt_one.trans_le hs_ge1
            have hc_pos : 0 < s_j ^ 2 := sq_pos_of_pos hs_pos
            have he_sub : IsEnergySubgradient (negPow q) (s_j ^ 2) (negPow1 q (s_j ^ 2)) := by
              have hd := hasDerivAt_negPow q (s_j ^ 2) hc_pos
              have heq_d : derivWithin (negPow q) (Ioi (s_j ^ 2)) (s_j ^ 2) = negPow1 q (s_j ^ 2) :=
                hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (s_j ^ 2))
              rw [← heq_d]
              exact hE.rightDeriv_supports hc_pos
            have he_ge : -q / s_j ≤ negPow1 q (s_j ^ 2) := by
              unfold negPow1
              have hpow : (s_j ^ 2) ^ (q - 1) ≤ (s_j ^ 2) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
              have hinv : (s_j ^ 2) ^ (-(1 / 2 : ℝ)) = s_j⁻¹ := by
                rw [Real.rpow_neg (sq_nonneg s_j), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs_pos.le]
              rw [hinv] at hpow
              have h1 := mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hq0.le)
              simpa [div_eq_mul_inv, neg_mul] using h1
            obtain ⟨hden, hbound⟩ := cp_density_hk_quadratic_step hr_pos hs_pos hτ hq0.le hs_eq he_ge
            have hup := cp_density_hk_upper m hE hτ hne_j hac_j hstep_rel (sq_nonneg r_j)
              hdens_j hc_pos he_sub hden
            rw [max_eq_left hbound] at hup
            exact ⟨hne_succ, hac_succ, hup⟩
        intro n
        exact hk_le_smul_of_ac_and_density_le m (hband n).2.1
          ((hband n).2.2.mono fun x hx ↦ by
            rwa [Real.coe_toNNReal _ (sq_nonneg _)])
      -- Pass `τ_k ↓ 0` along exact schemes converging to `F t v₀` via `hF.convergence`!
      obtain ⟨η_mod, hη_mod, hη_bound⟩ := hF.convergence v₀ (EReal.coe_lt_top _) t ht
      have hell0 : 0 ≤ ell 0 := ell_nonneg 0
      let τ0 : ℝ := min τe (min 1 (1 / (12 * ell 0 + 1)))
      have hτ0_pos : 0 < τ0 := lt_min hτe (lt_min one_pos (by positivity))
      let τk : ℕ → ℝ := fun k ↦ τ0 / ((k : ℝ) + 1)
      have hτk_pos (k : ℕ) : 0 < τk k := by positivity
      have hτk_le_τe (k : ℕ) : τk k ≤ τe :=
        (div_le_self hτ0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (min_le_left _ _)
      have hτk_le_conv (k : ℕ) : τk k ≤ min 1 (1 / (12 * ell 0 + 1)) :=
        (div_le_self hτ0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans (min_le_right _ _)
      have hex_U (k : ℕ) : ∃ U : ℕ → HKMeasure K, U 0 = v₀ ∧ IsMMScheme φ (τk k) U := by
        obtain ⟨U, hU0, hU_rel, _⟩ := hscheme (hτk_pos k) (hτk_le_τe k) v₀ (by
          show relaxedEnergy (negPow q) hE m v₀ _ < ⊤
          rw [← hφ_eq]
          exact EReal.coe_lt_top _)
        exact ⟨U, hU0, by simpa only [← hφ_eq] using hU_rel⟩
      choose U hU0 hU using hex_U
      have hτk_lim : Tendsto τk atTop (𝓝 0) := by
        simpa [τk, div_eq_mul_inv] using
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul τ0
      have hlim_U : Tendsto (fun k : ℕ ↦ piecewiseConstant (τk k) (U k) t) atTop (𝓝 (F t v₀)) := by
        have hτk_within : Tendsto τk atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτk_lim
            (Eventually.of_forall hτk_pos)
        have hη_lim : Tendsto (fun k : ℕ ↦ η_mod (τk k)) atTop (𝓝 0) :=
          (tendsto_zero_of_quarter_normalized hη_mod).comp hτk_within
        refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hη_lim)
        exact (hη_bound (τk k) (hτk_pos k) (hτk_le_conv k) (U k) (hU0 k) (hU k) t ⟨ht, le_rfl⟩).1
      -- For every `δ > 0`, eventually `piecewiseConstant (τk k) (U k) t ≤ (√(max u' 1) + 2 q (t + δ))^2 • m`
      have hdom_delta : ∀ δ : ℝ, 0 < δ →
          (F t v₀).toFiniteMeasure.toMeasure ≤
            Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * (t + δ)) ^ 2) • m := by
        intro δ hδ
        refine (hk_isClosed_dominated_of_finite m _).mem_of_tendsto hlim_U ?_
        filter_upwards [hτk_lim.eventually (gt_mem_nhds hδ)] with k hk
        have hpc : piecewiseConstant (τk k) (U k) t = U k ⌈t / τk k⌉₊ := rfl
        rw [hpc]
        refine (hcap_scheme (hτk_pos k) (hU0 k) (hU k) ⌈t / τk k⌉₊).trans (measure_smul_mono_left_nnreal ?_)
        refine Real.toNNReal_mono (pow_le_pow_left₀ (by positivity) ?_ 2)
        have hceil : (⌈t / τk k⌉₊ : ℝ) * τk k ≤ t + τk k := by
          have h1 : (⌈t / τk k⌉₊ : ℝ) < t / τk k + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 := mul_lt_mul_of_pos_right h1 (hτk_pos k)
          rw [add_mul, div_mul_cancel₀ _ (hτk_pos k).ne', one_mul] at h2
          exact h2.le
        have hmul_le : 2 * q * (⌈t / τk k⌉₊ : ℝ) * τk k ≤ 2 * q * (t + δ) := by
          have h1 : 2 * q * ((⌈t / τk k⌉₊ : ℝ) * τk k) ≤ 2 * q * (t + δ) :=
            mul_le_mul_of_nonneg_left (hceil.trans (by linarith)) (by positivity)
          linarith
        linarith
      -- Pass `δ ↓ 0` on every measurable set `s`
      apply Measure.le_iff.mpr
      intro s _
      have hlim_rhs : Tendsto (fun k : ℕ ↦
          (Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * (t + 1 / ((k : ℝ) + 1))) ^ 2) : ℝ≥0∞) * m s)
          atTop (𝓝 ((Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * t) ^ 2) : ℝ≥0∞) * m s)) := by
        have h1 : Tendsto (fun k : ℕ ↦ (Real.sqrt (max u' 1) + 2 * q * (t + 1 / ((k : ℝ) + 1))) ^ 2)
            atTop (𝓝 ((Real.sqrt (max u' 1) + 2 * q * t) ^ 2)) := by
          have ha : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rw [add_zero] at ha
          exact ((ha.const_mul (2 * q)).const_add (Real.sqrt (max u' 1))).pow 2
        have h2 : Tendsto (fun k : ℕ ↦
            (Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * (t + 1 / ((k : ℝ) + 1))) ^ 2) : ℝ≥0∞))
            atTop (𝓝 ((Real.toNNReal ((Real.sqrt (max u' 1) + 2 * q * t) ^ 2) : ℝ≥0∞))) :=
          (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.tendsto.comp h1
        exact ENNReal.Tendsto.mul_const h2 (Or.inr (measure_ne_top m s))
      exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun k ↦ hdom_delta (1 / ((k : ℝ) + 1)) (by positivity) s)
  -- Now handle arbitrary `μ₀` (including `μ₀ = 0` by approximating `μ₀ + ε • m`)
  by_cases hμ₀_ne : μ₀.toFiniteMeasure ≠ 0
  · exact hnonzero μ₀ hμ₀_ne u hu hμ₀
  · push Not at hμ₀_ne
    have hμ₀_eq0 : μ₀ = ⟨0⟩ := HKMeasure.equiv.injective hμ₀_ne
    let eps : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let vk : ℕ → HKMeasure K := fun k ↦ ⟨⟨ENNReal.ofReal (eps k) • m, ⟨by
      simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top m univ)]⟩⟩⟩
    have hvk_lim : Tendsto vk atTop (𝓝 μ₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hmass : Tendsto (fun k : ℕ ↦ Real.sqrt (eps k * (m univ).toReal)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦ eps k * (m univ).toReal) atTop (𝓝 (0 * (m univ).toReal)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
        rw [zero_mul] at h1
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
      obtain ⟨N₀, hN₀⟩ := (hmass.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
      refine ⟨N₀, fun k hk ↦ ?_⟩
      have hd_sq : dist (vk k) μ₀ ^ 2 = eps k * (m univ).toReal := by
        rw [hμ₀_eq0]
        change hkDistance (vk k) ⟨0⟩ ^ 2 = _
        rw [hkDistance_zero_right_sq]
        change ((ENNReal.ofReal (eps k) • m) univ).toReal = _
        rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ eps k)]
      have hd : dist (vk k) μ₀ = Real.sqrt (eps k * (m univ).toReal) := by
        rw [← hd_sq, Real.sqrt_sq dist_nonneg]
      rw [hd]
      exact hN₀ k hk
    have hF_lim : Tendsto (fun k : ℕ ↦ F t (vk k)) atTop (𝓝 (F t μ₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hvk_lim ε hε)
      refine ⟨N₀, fun k hk ↦ ?_⟩
      have hc := hF.contraction (vk k) μ₀ t ht
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hc
      exact hc.trans_lt (hN₀ k hk)
    refine (hk_isClosed_dominated_of_finite m _).mem_of_tendsto hF_lim (Eventually.of_forall fun k ↦ ?_)
    have hvk_ne : (vk k).toFiniteMeasure ≠ 0 := by
      intro hz
      have h1 := congrArg (fun z : FiniteMeasure K ↦ z.toMeasure univ) hz
      change (ENNReal.ofReal (eps k) • m) univ = 0 at h1
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h1
      rcases h1 with h2 | h2
      · exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < eps k)).ne' h2
      · exact hm_ne h2
    have hvk_dom : (vk k).toFiniteMeasure.toMeasure ≤ Real.toNNReal 1 • m := by
      rw [Real.toNNReal_one]
      change ENNReal.ofReal (eps k) • m ≤ (1 : ℝ≥0∞) • m
      refine measure_smul_mono_left_ennreal ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    refine (hnonzero (vk k) hvk_ne 1 zero_le_one hvk_dom).trans (measure_smul_mono_left_nnreal ?_)
    refine Real.toNNReal_mono (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h1le : (1 : ℝ) ≤ max u 1 := le_max_right u 1
    have hsq : Real.sqrt (max (1 : ℝ) 1) ≤ Real.sqrt (max u 1) :=
      Real.sqrt_le_sqrt (by simp)
    linarith

/-- Uniform upper density preservation along any compact `SHK` `EVI_0` flow for `negPow q`,
allowing vacuum in the initial probability `ν₀ ≤ u • m`. -/
private theorem compact_shk_flow_upper_domination {K : Set ℝ} [CompactSpace K]
    (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {F : ℝ → SHKMeasure K → SHKMeasure K}
    (hF : FiniteEnergyMMFlow (fun z : SHKMeasure K ↦ (negPowerEnergy m q z.toHKMeasure : EReal)) 0 F)
    (hconv : WeaklyGeodesicallyConvex (fun z : SHKMeasure K ↦ (negPowerEnergy m q z.toHKMeasure : EReal)) 0)
    {u : ℝ} (hu : 0 ≤ u) {ν₀ : SHKMeasure K}
    (hν₀ : ν₀.toProbabilityMeasure.toMeasure ≤ Real.toNNReal u • m)
    {t : ℝ} (ht : 0 ≤ t) :
    (F t ν₀).toProbabilityMeasure.toMeasure ≤ Real.toNNReal u • m := by
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  let φ : SHKMeasure K → EReal := fun z ↦ (negPowerEnergy m q z.toHKMeasure : EReal)
  have hφ_eq (z : SHKMeasure K) : φ z =
      relaxedEnergy (negPow q) hE m z.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure) :=
    negPowerEnergy_eq_relaxedEnergy m hq0 hq1 z.toHKMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · rwa [hF.flow.map_zero ν₀ (mem_univ ν₀)]
  have hw_rel : WeaklyGeodesicallyConvex (fun z : SHKMeasure K ↦
      relaxedEnergy (negPow q) hE m z.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) 0 := by
    simpa only [← hφ_eq] using hconv
  have hcap_scheme : ∀ {τ : ℝ} (_ : 0 < τ) {U : ℕ → SHKMeasure K}, U 0 = ν₀ →
      IsMMScheme φ τ U → ∀ n : ℕ, (U n).toProbabilityMeasure.toMeasure ≤ Real.toNNReal u • m := by
    intro τ hτ U hU0 hU
    have hband : ∀ n : ℕ, (U n).toProbabilityMeasure.toMeasure ≪ m ∧
        ∀ᵐ x ∂m, 0 ≤ measureDensity (U n).toHKMeasure m x ∧
          measureDensity (U n).toHKMeasure m x ≤ u := by
      intro n
      induction n with
      | zero =>
        rw [hU0]
        obtain ⟨hac, hdens⟩ := shk_ac_and_density_le_of_le_smul m hν₀
        exact ⟨hac, hdens.mono fun x hx ↦ ⟨measureDensity_nonneg _ m x,
          by rwa [Real.coe_toNNReal u hu] at hx⟩⟩
      | succ j ih =>
        have hstep_rel : IsMMStep (fun z : SHKMeasure K ↦
            relaxedEnergy (negPow q) hE m z.toHKMeasure
              (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ (U j) (U (j + 1)) := by
          simpa only [← hφ_eq] using hU.step j
        exact cp_density_shk_of_nonneg_cap m hE hτ ih.1 hstep_rel hu ih.2
    intro n
    exact shk_le_smul_of_ac_and_density_le m (hband n).1
      ((hband n).2.mono fun x hx ↦ by rw [Real.coe_toNNReal u hu]; exact hx.2)
  obtain ⟨η_mod, hη_mod, hη_bound⟩ := hF.convergence ν₀ (EReal.coe_lt_top _) t ht
  have hell0 : 0 ≤ ell 0 := ell_nonneg 0
  let τ0 : ℝ := min 1 (1 / (12 * ell 0 + 1))
  have hτ0_pos : 0 < τ0 := lt_min one_pos (by positivity)
  let τk : ℕ → ℝ := fun k ↦ τ0 / ((k : ℝ) + 1)
  have hτk_pos (k : ℕ) : 0 < τk k := by positivity
  have hτk_le_conv (k : ℕ) : τk k ≤ τ0 :=
    div_le_self hτ0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hex_U (k : ℕ) : ∃ U : ℕ → SHKMeasure K, U 0 = ν₀ ∧ IsMMScheme φ (τk k) U := by
    obtain ⟨U, hU0, hU_rel, _⟩ := cp_scheme_shk_interpolant m hE hw_rel (hτk_pos k) ν₀ (by
      show relaxedEnergy (negPow q) hE m ν₀.toHKMeasure _ < ⊤
      rw [← hφ_eq]
      exact EReal.coe_lt_top _)
    exact ⟨U, hU0, by simpa only [← hφ_eq] using hU_rel⟩
  choose U hU0 hU using hex_U
  have hτk_lim : Tendsto τk atTop (𝓝 0) := by
    simpa [τk, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul τ0
  have hlim_U : Tendsto (fun k : ℕ ↦ piecewiseConstant (τk k) (U k) t) atTop (𝓝 (F t ν₀)) := by
    have hτk_within : Tendsto τk atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτk_lim
        (Eventually.of_forall hτk_pos)
    have hη_lim : Tendsto (fun k : ℕ ↦ η_mod (τk k)) atTop (𝓝 0) :=
      (tendsto_zero_of_quarter_normalized hη_mod).comp hτk_within
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hη_lim)
    exact (hη_bound (τk k) (hτk_pos k) (hτk_le_conv k) (U k) (hU0 k) (hU k) t ⟨ht, le_rfl⟩).1
  refine (shk_isClosed_dominated_of_closedBall m (fun _ _ ↦ measure_ne_top m _) _).mem_of_tendsto
    hlim_U (Eventually.of_forall fun k ↦ ?_)
  have hpc : piecewiseConstant (τk k) (U k) t = U k ⌈t / τk k⌉₊ := rfl
  rw [hpc]
  exact hcap_scheme (hτk_pos k) (hU0 k) (hU k) ⌈t / τk k⌉₊

/-- Dense-core exhaustion structure (generalising `Sec6.Exhaustion` when uniform tightness holds
on a dense core `Core R ⊆ XR R ∩ dom φ` rather than on all of `XR R ∩ dom φ`). -/
private structure CoreExhaustion {X : Type*} [MetricSpace X] (φ : X → EReal) (lam : ℝ) where
  XR : ℝ → Set X
  Core : ℝ → Set X
  S : ℝ → ℝ → X → X
  P : ℝ → X → X
  tail : ℝ → X → ℝ
  Rmin : ℝ
  δ : ℝ
  K : ℝ
  K_nonneg : 0 ≤ K
  neverBot : NeverBot φ
  closed : ∀ R : ℝ, IsClosed (XR R)
  mono : ∀ R R' : ℝ, R ≤ R' → XR R ⊆ XR R'
  core_subset : ∀ R : ℝ, Rmin ≤ R → Core R ⊆ XR R ∩ dom φ
  core_dense : closure (dom φ) ⊆ closure {y | ∃ R : ℝ, Rmin ≤ R ∧ y ∈ Core R}
  flow : ∀ R : ℝ, Rmin ≤ R → IsEVIFlow (restrictTo φ (XR R)) lam (XR R) (S R)
  P_mem : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, P R x ∈ XR R
  tail_nonneg : ∀ (R : ℝ) (x : X), 0 ≤ tail R x
  tail_tendsto : ∀ x : X, Tendsto (fun R : ℝ ↦ tail R x) atTop (𝓝 0)
  trunc_dist : ∀ R : ℝ, Rmin ≤ R → ∀ x : X, dist (P R x) x ^ 2 ≤ δ ^ 2 * tail R x
  trunc_energy : ∀ R : ℝ, Rmin ≤ R → ∀ x ∈ dom φ,
    φ (P R x) ≤ φ x + ((K * tail R x : ℝ) : EReal)
  tight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ x ∈ Core R₀, ∀ T : ℝ, 0 < T →
    ∃ C₁ D R₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ D ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
      (∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T, tail R (S R' t x) ≤ C₁ / R) ∧
      (∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, (φ x).toReal - D ≤ (φ (S R t x)).toReal)

/-- Dense-core exhaustion theorem: produces the unique global `EVI_lam` flow on `closure (dom φ)`,
with contraction and locally uniform convergence from `S R`. -/
private theorem core_exhaustion_main {X : Type*} [MetricSpace X] [CompleteSpace X]
    {φ : X → EReal} {lam : ℝ} (E : CoreExhaustion φ lam) (hlsc : LowerSemicontinuous φ) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      (∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x) ∧
      (∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y) ∧
      (∀ R₀ : ℝ, E.Rmin ≤ R₀ → ∀ x ∈ E.Core R₀, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (E.S R t x) (S t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ)) := by
  have hP_dom : ∀ {R : ℝ}, E.Rmin ≤ R → ∀ {x : X}, x ∈ dom φ → E.P R x ∈ E.XR R ∩ dom φ :=
    fun {R} hR {x} hx ↦ ⟨E.P_mem R hR x, (toReal_le_of_le_add_coe E.neverBot hx (E.trunc_energy R hR x hx)).1⟩
  have hdist_P : ∀ {R : ℝ}, E.Rmin ≤ R → ∀ x : X, dist (E.P R x) x ≤ |E.δ| * Real.sqrt (E.tail R x) :=
    fun {R} hR x ↦ dist_le_abs_mul_sqrt (E.tail_nonneg R x) (E.trunc_dist R hR x)
  have htend_P : ∀ x : X, Tendsto (fun R : ℝ ↦ E.P R x) atTop (𝓝 x) :=
    fun x ↦ tendsto_of_dist_le_abs_mul_sqrt (E.tail_tendsto x) fun _ hR ↦ hdist_P hR x
  have htend_E : ∀ {x : X}, x ∈ dom φ →
      Tendsto (fun R : ℝ ↦ (φ (E.P R x)).toReal) atTop (𝓝 (φ x).toReal) := by
    intro x hx
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : ((a : ℝ) : EReal) < φ x := by
        rw [← coe_toReal_of_mem_dom E.neverBot hx]
        exact EReal.coe_lt_coe_iff.2 ha
      filter_upwards [(htend_P x).eventually (hlsc x a ha'), eventually_ge_atTop E.Rmin] with R hR1 hR2
      have hd := (hP_dom hR2 hx).2
      have h1 : ((a : ℝ) : EReal) < (((φ (E.P R x)).toReal : ℝ) : EReal) := by
        rw [coe_toReal_of_mem_dom E.neverBot hd]; exact hR1
      exact EReal.coe_lt_coe_iff.1 h1
    · have h1 : Tendsto (fun R : ℝ ↦ (φ x).toReal + E.K * E.tail R x) atTop
          (𝓝 ((φ x).toReal + E.K * 0)) := ((E.tail_tendsto x).const_mul E.K).const_add _
      rw [mul_zero, add_zero] at h1
      filter_upwards [h1.eventually (gt_mem_nhds ha), eventually_ge_atTop E.Rmin] with R hR1 hR2
      exact lt_of_le_of_lt (toReal_le_of_le_add_coe E.neverBot hx (E.trunc_energy R hR2 x hx)).2 hR1
  have hcauchy : ∀ {R₀ : ℝ}, E.Rmin ≤ R₀ → ∀ {x : X}, x ∈ E.Core R₀ → ∀ {T : ℝ}, 0 < T →
      ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' →
        ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t x) (E.S R' t x) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
    intro R₀ hR₀ x hx_core T hT
    have hx := E.core_subset R₀ hR₀ hx_core
    obtain ⟨C₁, D, R₁, hC₁, hD, hR₁, hR₁1, htail, hen⟩ := E.tight R₀ hR₀ x hx_core T hT
    refine ⟨Real.sqrt (compConst T lam |E.δ| E.K * (5 * C₁ + D)), R₁, Real.sqrt_nonneg _, hR₁, hR₁1, ?_⟩
    intro R R' hR hRR' t ht
    have hRmin : E.Rmin ≤ R := hR₀.trans (hR₁.trans hR)
    have hRmin' : E.Rmin ≤ R' := hRmin.trans hRR'
    have hxR : x ∈ E.XR R := E.mono R₀ R (hR₁.trans hR) hx.1
    have hxR' : x ∈ E.XR R' := E.mono R R' hRR' hxR
    have hS := E.flow R hRmin
    have hS' := E.flow R' hRmin'
    refine hk_comparison_rate (φ := φ) (u := fun r ↦ E.S R r x) (v := fun r ↦ E.S R' r x)
      (P := E.P R) (c₀ := (φ x).toReal - D) hD (hR₁1.trans hR) hC₁ E.K_nonneg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
    · show E.S R 0 x = E.S R' 0 x
      rw [hS.map_zero x hxR, hS'.map_zero x hxR']
    · intro r hr
      refine ⟨hen R (hR₁.trans hR) r hr, ?_⟩
      have h1 := restrictedFlow_energy_mono hS (E.closed R) E.neverBot hlsc hxR hx.2 le_rfl hr.1
      rw [hS.map_zero x hxR] at h1
      show (φ (E.S R r x)).toReal ≤ (φ x).toReal - D + D
      linarith
    · intro r hr
      refine ⟨hen R' (hR₁.trans (hR.trans hRR')) r hr, ?_⟩
      have h1 := restrictedFlow_energy_mono hS' (E.closed R') E.neverBot hlsc hxR' hx.2 le_rfl hr.1
      rw [hS'.map_zero x hxR'] at h1
      show (φ (E.S R' r x)).toReal ≤ (φ x).toReal - D + D
      linarith
    · intro s r hs hsr _
      exact restrictedFlow_energy_mono hS' (E.closed R') E.neverBot hlsc hxR' hx.2 hs hsr
    · intro s hs
      exact (hdist_P hRmin (E.S R' s x)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail R R' hR hRR' s hs)) (abs_nonneg _))
    · intro s hs
      have hmem := restrictedFlow_mem hS' hxR' hx.2 hs.1
      have h1 := (toReal_le_of_le_add_coe E.neverBot hmem.2 (E.trunc_energy R hRmin _ hmem.2)).2
      have h2 := mul_le_mul_of_nonneg_left (htail R R' hR hRR' s hs) E.K_nonneg
      show (φ (E.P R (E.S R' s x))).toReal ≤ (φ (E.S R' s x)).toReal + E.K * (C₁ / R)
      linarith
    · intro s r hs hsr _
      have hmem := restrictedFlow_mem hS' hxR' hx.2 hs
      exact restrictedFlow_expEVI hS (E.closed R) E.neverBot hlsc hxR (hP_dom hRmin hmem.2) hs hsr
    · intro s r hs hsr _
      have hmem := restrictedFlow_mem hS hxR hx.2 (hs.trans hsr.le)
      exact restrictedFlow_expEVI hS' (E.closed R') E.neverBot hlsc hxR'
        ⟨E.mono R R' hRR' hmem.1, hmem.2⟩ hs hsr
  let limC (x : X) (t : ℝ) : X :=
    have : Nonempty X := ⟨x⟩
    limUnder atTop fun k : ℕ ↦ E.S (k : ℝ) t x
  have hlim_props : ∀ {R₀ : ℝ} (hR₀ : E.Rmin ≤ R₀) {x : X} (hx_core : x ∈ E.Core R₀),
      IsEVISolution φ lam (limC x) ∧ StartsAt (limC x) x ∧ limC x 0 = x ∧
      ∀ {T : ℝ}, 0 < T → ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
        ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t x) (limC x t) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
    intro R₀ hR₀ x hx_core
    have hx := E.core_subset R₀ hR₀ hx_core
    have : Nonempty X := ⟨x⟩
    have htend : ∀ {t : ℝ}, 0 ≤ t → Tendsto (fun k : ℕ ↦ E.S (k : ℝ) t x) atTop (𝓝 (limC x t)) := by
      intro t ht
      obtain ⟨_, _, _, _, _, hc⟩ := hcauchy hR₀ hx_core (by linarith : (0 : ℝ) < t + 1)
      exact tendsto_limUnder_of_cauchy_rate (F := fun R r ↦ E.S R r x) hc ⟨ht, by linarith⟩
    have hrate : ∀ {T : ℝ}, 0 < T → ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
        ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T, dist (E.S R t x) (limC x t) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
      intro T hT
      obtain ⟨C₂, R₁, hC₂, hR₁, hR₁1, hc⟩ := hcauchy hR₀ hx_core hT
      exact ⟨C₂, R₁, hC₂, hR₁, hR₁1, fun R hR t ht ↦
        dist_limUnder_le_of_cauchy_rate (F := fun R r ↦ E.S R r x) hc hR ht⟩
    have hex_ap : ∀ {T : ℝ}, 0 < T → ∀ Rw : ℝ,
        ∃ ρ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ k : ℕ, R₀ ≤ ρ k ∧ Rw ≤ ρ k) ∧
          ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, dist (E.S (ρ k) t x) (limC x t) ≤ δ k := by
      intro T hT Rw
      obtain ⟨C₂, R₁, -, hR₁, -, hc⟩ := hrate hT
      exact exists_approx_of_rate (F := fun R r ↦ E.S R r x) hc hR₁ Rw
    have hzero : limC x 0 = x := by
      refine tendsto_nhds_unique (htend le_rfl) (tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R₀)] with k hk
      exact ((E.flow k (hR₀.trans hk)).map_zero x (E.mono R₀ k hk hx.1)).symm
    have hen_lim : ∀ {t : ℝ}, 0 ≤ t → limC x t ∈ dom φ ∧ (φ (limC x t)).toReal ≤ (φ x).toReal := by
      intro t ht
      have h1 : φ (limC x t) ≤ (((φ x).toReal : ℝ) : EReal) := by
        refine le_coe_of_tendsto E.neverBot hlsc (htend ht) ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R₀)] with k hk
        have hS := E.flow k (hR₀.trans hk)
        have hxk := E.mono R₀ k hk hx.1
        refine ⟨(restrictedFlow_mem hS hxk hx.2 ht).2, ?_⟩
        have h2 := restrictedFlow_energy_mono hS (E.closed k) E.neverBot hlsc hxk hx.2 le_rfl ht
        rwa [hS.map_zero x hxk] at h2
      exact ⟨lt_of_le_of_lt h1 (EReal.coe_lt_top _), toReal_le_of_le_coe E.neverBot h1⟩
    have hcont : ContinuousOn (limC x) (Ici 0) := by
      refine continuousOn_Ici_of_forall_Icc fun T hT ↦ ?_
      obtain ⟨ρ, δ, hδ, hρ, hd⟩ := hex_ap hT R₀
      refine continuousOn_of_uniform_limit (uk := fun k r ↦ E.S (ρ k) r x) (fun k ↦ ?_) hδ hd
      exact (restrictedFlow_continuousOn (E.flow (ρ k) (hR₀.trans (hρ k).1))
        (E.mono R₀ (ρ k) (hρ k).1 hx.1)).mono Icc_subset_Ici_self
    have hstart : StartsAt (limC x) x := by
      have h0 : Tendsto (limC x) (𝓝[>] 0) (𝓝 (limC x 0)) :=
        continuousWithinAt_Ioi_iff_Ici.2 (hcont 0 (mem_Ici.2 le_rfl))
      rwa [hzero] at h0
    have hint : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        IntervalIntegrable (fun r : ℝ ↦ (φ (limC x r)).toReal) volume s t := by
      intro s t hs hst
      have hsubI : Icc s t ⊆ Ici (0 : ℝ) := fun r hr ↦ hs.trans hr.1
      have hcu : ContinuousOn (limC x) (Icc s t) := hcont.mono hsubI
      obtain ⟨c', hc'⟩ := exists_lower_on_curve E.neverBot hlsc hcu
      refine intervalIntegrable_energy hlsc hst hcu (a := -c') (b := (φ x).toReal) fun r hr ↦ ?_
      have h1 := hen_lim (hsubI hr)
      exact ⟨coe_le_toReal (hc' r hr) h1.1, h1.2⟩
    have hevi_core : ∀ {Rw : ℝ} {w : X}, w ∈ E.XR Rw ∩ dom φ → ∀ {s t : ℝ}, 0 < s → s < t →
        EVIInequality φ lam (limC x) w s t := by
      intro Rw w hw s t hs hst
      have ht0 : 0 < t := hs.trans hst
      obtain ⟨ρ, δ, hδ, hρ, hd⟩ := hex_ap ht0 Rw
      obtain ⟨_, D, _, _, _, _, _, _, hen⟩ := E.tight R₀ hR₀ x hx_core t ht0
      have hsub : Icc s t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hs.le
      have hsubI : Icc s t ⊆ Ici (0 : ℝ) := fun r hr ↦ hs.le.trans hr.1
      have hcu : ContinuousOn (limC x) (Icc s t) := hcont.mono hsubI
      obtain ⟨c', hc'⟩ := exists_lower_on_curve E.neverBot hlsc hcu
      have hdomu : ∀ r ∈ Icc s t, limC x r ∈ dom φ := fun r hr ↦ (hen_lim (hsubI hr)).1
      have hlowu : ∀ r ∈ Icc s t, -c' ≤ (φ (limC x r)).toReal := fun r hr ↦
        coe_le_toReal (hc' r hr) (hdomu r hr)
      have hflow (k : ℕ) := E.flow (ρ k) (hR₀.trans (hρ k).1)
      have hxk (k : ℕ) : x ∈ E.XR (ρ k) := E.mono R₀ (ρ k) (hρ k).1 hx.1
      refine eviInequality_of_tendsto_curves E.neverBot hlsc (uk := fun k r ↦ E.S (ρ k) r x)
        (c₀ := max c' (D - (φ x).toReal)) hst.le
        (fun k ↦ (restrictedFlow_sol (hflow k) (hxk k)).evi w
          ⟨E.mono Rw (ρ k) (hρ k).2 hw.1, hw.2⟩ s t hs hst)
        (fun k ↦ (restrictedFlow_continuousOn (hflow k) (hxk k)).mono hsubI)
        hcu (fun k ↦ (restrictedFlow_sol (hflow k) (hxk k)).intervalIntegrable s t hs hst.le)
        (hint hs.le hst.le)
        (fun k r hr ↦ (restrictedFlow_mem (hflow k) (hxk k) hx.2 (hsubI hr)).2)
        hdomu
        (fun k r hr ↦ by
          have h1 := hen (ρ k) (hρ k).1 r (hsub hr)
          have h2 := le_max_right c' (D - (φ x).toReal)
          show -max c' (D - (φ x).toReal) ≤ (φ (E.S (ρ k) r x)).toReal
          linarith)
        (fun r hr ↦ by
          have h1 := hlowu r hr
          have h2 := le_max_left c' (D - (φ x).toReal)
          linarith)
        hδ (fun k r hr ↦ hd k r (hsub hr))
    have hsol : IsEVISolution φ lam (limC x) := by
      refine ⟨fun t ht ↦ (hen_lim ht.le).1, hcont.mono Ioi_subset_Ici_self,
        fun s t hs hst ↦ hint hs.le hst, ?_, Subset.rfl⟩
      intro w hw s t hs hst
      have hρ : Tendsto (fun k : ℕ ↦ (k : ℝ) + E.Rmin) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine eviInequality_of_tendsto_observers (wk := fun k ↦ E.P ((k : ℝ) + E.Rmin) w) hst.le
        (fun k ↦ hevi_core (hP_dom (by linarith [Nat.cast_nonneg (α := ℝ) k]) hw) hs hst)
        (hcont.mono fun r hr ↦ hs.le.trans hr.1) (hint hs.le hst.le)
        ((htend_P w).comp hρ) ((htend_E hw).comp hρ)
    exact ⟨hsol, hstart, hzero, hrate⟩
  let coreSet : Set X := {y | ∃ R : ℝ, E.Rmin ≤ R ∧ y ∈ E.Core R}
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) :=
    fun c ↦ (hlsc.isClosed_preimage (c : EReal)).isComplete
  have hsol_core : ∀ x ∈ coreSet, ∃ u : ℝ → X, IsEVISolution φ lam u ∧ StartsAt u x := by
    rintro x ⟨R₀, hR₀, hx⟩
    exact ⟨limC x, (hlim_props hR₀ hx).1, (hlim_props hR₀ hx).2.1⟩
  obtain ⟨S, hS⟩ := ms_cor_3_8 E.neverBot hcomplete hsol_core
  have hclos : closure (coreSet ∪ {y | ∃ x ∈ coreSet, ∃ u : ℝ → X, IsEVISolution φ lam u ∧
      StartsAt u x ∧ ∃ t : ℝ, 0 < t ∧ y = u t}) = closure (dom φ) := by
    apply Subset.antisymm
    · refine closure_mono ?_
      rintro y (⟨R, hR, hy⟩ | ⟨_, _, u, hu, _, t, ht, rfl⟩)
      · exact (E.core_subset R hR hy).2
      · exact hu.mem_dom t ht
    · exact E.core_dense.trans (closure_mono subset_union_left)
  rw [hclos] at hS
  have huniq : ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
      ∀ t : ℝ, 0 < t → u t = S t x :=
    fun x hx u hu hst t ht ↦ evi_unique hu (hS.solution x hx) hst (hS.startsAt x hx) ht
  have hcontr : ∀ x ∈ closure (dom φ), ∀ y ∈ closure (dom φ), ∀ t : ℝ, 0 ≤ t →
      dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y :=
    fun x hx y hy t ht ↦ isEVIFlow_dist_le hS hx hy ht
  refine ⟨S, hS, huniq, hcontr, fun R₀ hR₀ x hx_core T hT ↦ ?_⟩
  obtain ⟨hsol, hstart, hzero, hrate⟩ := hlim_props hR₀ hx_core
  obtain ⟨C₂, R₁, hC₂, hR₁, hR₁1, hc⟩ := hrate hT
  have hxc : x ∈ closure (dom φ) := subset_closure (E.core_subset R₀ hR₀ hx_core).2
  refine ⟨C₂, R₁, hC₂, hR₁, hR₁1, fun R hR t ht ↦ ?_⟩
  have hSeq : S t x = limC x t := by
    rcases ht.1.eq_or_lt with h0 | hpos
    · rw [← h0, hS.map_zero x hxc, hzero]
    · exact (huniq x hxc _ hsol hstart t hpos).symm
  rw [hSeq]
  exact hc R hR t ht

/-- Dense core of compactly supported bounded-`γ`-density measures in `HKMeasure ℝ` and `SHKMeasure ℝ`. -/
private theorem dense_core_hk_bounded (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure] :
    Dense {μ : HKMeasure ℝ | ∃ R : ℝ, 1 ≤ R ∧
      (μ.toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ μ.toFiniteMeasure.toMeasure ≤ Real.toNNReal C • γ} := by
  rw [Metric.dense_iff]
  intro μ ε hε
  -- First truncate `μ` to `Icc (-R) R` with `R ≥ 1` so `dist μ μ_R < ε / 2`
  have htend : Tendsto (fun R : ℝ ↦ hkExhaustionTail (fun x : ℝ ↦ |x|) R μ) atTop (𝓝 0) :=
    tendsto_hkExhaustionTail continuous_abs.measurable μ
  obtain ⟨R, hR_ge1, hR_tail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (gt_mem_nhds (show 0 < (ε / 2) ^ 2 by positivity)))).exists
  let K : Set ℝ := Icc (-R) R
  have hK_eq : hkExhaustionSet (fun x : ℝ ↦ |x|) R = K := by
    ext x; simp [hkExhaustionSet, K, abs_le]
  have hK_cl : IsClosed K := isClosed_Icc
  let μ_R : HKMeasure ℝ := hkExhaustionP (fun x : ℝ ↦ |x|) R μ
  have hdist1 : dist μ_R μ < ε / 2 := by
    have hsq := dist_hkExhaustionP_sq_le continuous_abs.measurable R μ
    have h1 : dist μ_R μ ^ 2 < (ε / 2) ^ 2 := hsq.trans_lt hR_tail
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h2
  have hμR_mem : μ_R ∈ range (HKMeasure.extend (s := K)) := by
    rw [HKMeasure.range_extend hK_cl.measurableSet, ← hK_eq]
    exact hkExhaustionP_mem continuous_abs.measurable R μ
  obtain ⟨η, hη_eq⟩ := hμR_mem
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let γ_R : Measure K := γ.comap (Subtype.val : K → ℝ)
  have hK_emb := MeasurableEmbedding.subtype_coe hK_cl.measurableSet
  have : IsFiniteMeasure γ_R := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hK_emb.measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    exact measure_lt_top γ _⟩
  have : γ_R.IsOpenPosMeasure := by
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
    have hsub : Ioo a b ⊆ Subtype.val '' U := fun y hy ↦
      ⟨⟨y, (le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩,
        hball (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (-R) (x.1 - r), hy.1],
            by linarith [min_le_right R (x.1 + r), hy.2]⟩), rfl⟩
    have hγU : γ (Subtype.val '' U) = 0 := by
      rwa [Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ hK_emb.measurableSet_image.mpr hs) _ hU.measurableSet] at hzero
    exact isOpen_Ioo.measure_ne_zero γ (nonempty_Ioo.mpr hab) (measure_mono_null hsub hγU)
  -- On compact `K`, bounded-density measures are dense in `HKMeasure K` via `cp_recovery_hk`!
  have hE : IsEnergyDensity (negPow (1 / 2 : ℝ)) := isEnergyDensity_neg_rpow (by norm_num) (by norm_num)
  obtain ⟨z, hz, hz_lim, _⟩ := cp_recovery_hk γ_R hE η
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hz_lim (ε / 2) (by positivity)
  refine ⟨(z n).extend, ?_, ?_⟩
  · rw [Metric.mem_ball]
    have hdist2 : dist (z n).extend μ_R < ε / 2 := by
      rw [← hη_eq]
      exact (HKMeasure.isometry_extend hK_cl.measurableSet).dist_eq (z n) η ▸ hn n le_rfl
    linarith [dist_triangle (z n).extend μ_R μ]
  · obtain ⟨⟨j, hj⟩, _⟩ := hz n
    have hdom_K : (z n).toFiniteMeasure.toMeasure ≤ Real.toNNReal ((j : ℝ) + 2) • γ_R := by
      obtain ⟨hac, hdens⟩ := hj
      exact hk_le_smul_of_ac_and_density_le γ_R hac
        (hdens.mono fun x hx ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact hx.2)
    refine ⟨R, hR_ge1, ?_, (j : ℝ) + 2, by positivity, ?_⟩
    · have hmem : (z n).extend ∈ range (HKMeasure.extend (s := K)) := mem_range_self _
      rwa [HKMeasure.range_extend hK_cl.measurableSet] at hmem
    · apply Measure.le_iff.mpr
      intro s hs
      change ((z n).toFiniteMeasure.toMeasure.map (Subtype.val : K → ℝ)) s ≤
        (Real.toNNReal ((j : ℝ) + 2) • γ) s
      rw [Measure.map_apply measurable_subtype_coe hs]
      refine (hdom_K (Subtype.val ⁻¹' s)).trans ?_
      simp only [Measure.smul_apply]
      gcongr
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ (hs.preimage measurable_subtype_coe)]
      exact measure_mono (image_preimage_subset Subtype.val s)

/-- Dense core of compactly supported bounded-`γ`-density probabilities in `SHKMeasure ℝ`. -/
private theorem dense_core_shk_bounded (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure] :
    Dense {ν : SHKMeasure ℝ | ∃ R : ℝ, 1 ≤ R ∧
      (ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ν.toProbabilityMeasure.toMeasure ≤ Real.toNNReal C • γ} := by
  rw [Metric.dense_iff]
  intro ν ε hε
  have htend : Tendsto (fun R : ℝ ↦ shkExhaustionTail (fun x : ℝ ↦ |x|) R ν) atTop (𝓝 0) :=
    tendsto_hkExhaustionTail continuous_abs.measurable ν.toHKMeasure
  have hsmall : 0 < min (1 / 2 : ℝ) ((ε / (2 * Real.pi)) ^ 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨R, hR_ge1, hR_tail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (gt_mem_nhds hsmall))).exists
  let K : Set ℝ := Icc (-R) R
  have hK_eq : hkExhaustionSet (fun x : ℝ ↦ |x|) R = K := by
    ext x; simp [hkExhaustionSet, K, abs_le]
  have hK_cl : IsClosed K := isClosed_Icc
  have htail_lt1 : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < 1 :=
    lt_trans (hR_tail.trans_le (min_le_left _ _)) (by norm_num)
  let ν_R : SHKMeasure ℝ := shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν
  have hdist1 : dist ν_R ν < ε / 2 := by
    have hto := shkExhaustionTrunc_toHKMeasure continuous_abs.measurable (0 : ℝ) R ν htail_lt1
    have hmass := shkExhaustionCut_mass continuous_abs.measurable R ν
    have hcut_dist := hkDistance_restrict_sq_le ν.toHKMeasure (isClosed_hkExhaustionSet continuous_abs R).measurableSet
    have htr := SHKMeasure.sphere.prelim_eq_truncSHK ν ν_R htail_lt1 hmass hcut_dist hto
    have hle_sqrt : dist ν_R ν ≤ Real.pi / 2 * Real.sqrt (shkExhaustionTail (fun x : ℝ ↦ |x|) R ν) := by
      rw [dist_comm]
      exact htr.1.trans htr.2
    have hsq : dist ν_R ν ^ 2 ≤ (Real.pi / 2) ^ 2 * shkExhaustionTail (fun x : ℝ ↦ |x|) R ν := by
      have h3 := pow_le_pow_left₀ dist_nonneg hle_sqrt 2
      rwa [mul_pow, Real.sq_sqrt
        (show 0 ≤ shkExhaustionTail (fun x : ℝ ↦ |x|) R ν from
          hkExhaustionTail_nonneg (fun x : ℝ ↦ |x|) R ν.toHKMeasure)] at h3
    have h1 : dist ν_R ν ^ 2 < (ε / 2) ^ 2 := by
      have ha_lt : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < (ε / (2 * Real.pi)) ^ 2 :=
        hR_tail.trans_le (min_le_right _ _)
      have h2 : (Real.pi / 2) ^ 2 * shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < (ε / 2) ^ 2 := by
        have hpi : 0 < (Real.pi / 2) ^ 2 := by positivity
        have hmul := mul_lt_mul_of_pos_left ha_lt hpi
        have hrhs : (Real.pi / 2) ^ 2 * (ε / (2 * Real.pi)) ^ 2 = (ε / 4) ^ 2 := by
          field_simp [Real.pi_pos.ne']; ring
        rw [hrhs] at hmul
        have hle : (ε / 4) ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        linarith
      linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h2
  have hνR_mem : ν_R ∈ range (SHKMeasure.extend (s := K)) := by
    rw [SHKMeasure.range_extend hK_cl.measurableSet, ← hK_eq]
    exact shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hR_ge1.trans' zero_le_one]) ν
  obtain ⟨η, hη_eq⟩ := hνR_mem
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let γ_R : Measure K := γ.comap (Subtype.val : K → ℝ)
  have hK_emb := MeasurableEmbedding.subtype_coe hK_cl.measurableSet
  have : IsFiniteMeasure γ_R := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ hK_emb.measurableSet_image.mpr hs)
      _ MeasurableSet.univ]
    exact measure_lt_top γ _⟩
  have : γ_R.IsOpenPosMeasure := by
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
    have hsub : Ioo a b ⊆ Subtype.val '' U := fun y hy ↦
      ⟨⟨y, (le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩,
        hball (by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (-R) (x.1 - r), hy.1],
            by linarith [min_le_right R (x.1 + r), hy.2]⟩), rfl⟩
    have hγU : γ (Subtype.val '' U) = 0 := by
      rwa [Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ hK_emb.measurableSet_image.mpr hs) _ hU.measurableSet] at hzero
    exact isOpen_Ioo.measure_ne_zero γ (nonempty_Ioo.mpr hab) (measure_mono_null hsub hγU)
  have hE : IsEnergyDensity (negPow (1 / 2 : ℝ)) := isEnergyDensity_neg_rpow (by norm_num) (by norm_num)
  obtain ⟨z, hz, hz_lim, _⟩ := cp_recovery_shk γ_R hE η
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hz_lim (ε / 2) (by positivity)
  refine ⟨(z n).extend, ?_, ?_⟩
  · rw [Metric.mem_ball]
    have hdist2 : dist (z n).extend ν_R < ε / 2 := by
      rw [← hη_eq]
      exact (SHKMeasure.isometry_extend hK_cl.measurableSet).dist_eq (z n) η ▸ hn n le_rfl
    linarith [dist_triangle (z n).extend ν_R ν]
  · obtain ⟨⟨j, hj⟩, _⟩ := hz n
    have hdom_K : (z n).toProbabilityMeasure.toMeasure ≤ Real.toNNReal ((j : ℝ) + 2) • γ_R := by
      obtain ⟨hac, hdens⟩ := hj
      exact hk_le_smul_of_ac_and_density_le γ_R (μ := (z n).toHKMeasure) hac
        (hdens.mono fun x hx ↦ by rw [Real.coe_toNNReal _ (by positivity)]; exact hx.2)
    refine ⟨R, hR_ge1, ?_, (j : ℝ) + 2, by positivity, ?_⟩
    · have hmem : (z n).extend ∈ range (SHKMeasure.extend (s := K)) := mem_range_self _
      rwa [SHKMeasure.range_extend hK_cl.measurableSet] at hmem
    · apply Measure.le_iff.mpr
      intro s hs
      change ((z n).toProbabilityMeasure.toMeasure.map (Subtype.val : K → ℝ)) s ≤
        (Real.toNNReal ((j : ℝ) + 2) • γ) s
      rw [Measure.map_apply measurable_subtype_coe hs]
      refine (hdom_K (Subtype.val ⁻¹' s)).trans ?_
      simp only [Measure.smul_apply]
      gcongr
      rw [Measure.comap_apply _ Subtype.val_injective
        (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ (hs.preimage measurable_subtype_coe)]
      exact measure_mono (image_preimage_subset Subtype.val s)

/-- Monotone unbounded radius schedule `R_of` making `(γ (Icc (-R_of u) (R_of u))ᶜ).toReal ≤ 1 / u`
for every `u ≥ 1`, for an arbitrary finite Borel measure `γ` on `ℝ`. -/
private theorem exists_radius_schedule (γ : Measure ℝ) [IsFiniteMeasure γ] :
    ∃ R_of : ℝ → ℝ, Monotone R_of ∧ (∀ u : ℝ, 1 ≤ R_of u) ∧ Tendsto R_of atTop atTop ∧
      ∀ u : ℝ, 1 ≤ u → (γ (Icc (-(R_of u)) (R_of u))ᶜ).toReal ≤ 1 / u := by
  have htend : Tendsto (fun r : ℝ ↦ (γ (Icc (-r) r)ᶜ).toReal) atTop (𝓝 0) :=
    tendsto_Icc_compl_zero γ
  have hstep : ∀ (n : ℕ) (r : ℝ), ∃ r' : ℝ, max (r + 1) ((n : ℝ) + 1) ≤ r' ∧
      (γ (Icc (-r') r')ᶜ).toReal ≤ 1 / ((n : ℝ) + 1) := by
    intro n r
    obtain ⟨r', hr1, hr2⟩ := ((eventually_ge_atTop (max (r + 1) ((n : ℝ) + 1))).and
      (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))))).exists
    exact ⟨r', hr1, hr2.le⟩
  let ρ : ℕ → ℝ := Nat.rec 1 fun n r ↦ Classical.choose (hstep (n + 1) r)
  have hρ_spec (n : ℕ) : max (ρ n + 1) (((n + 1 : ℕ) : ℝ) + 1) ≤ ρ (n + 1) ∧
      (γ (Icc (-(ρ (n + 1))) (ρ (n + 1)))ᶜ).toReal ≤ 1 / (((n + 1 : ℕ) : ℝ) + 1) :=
    Classical.choose_spec (hstep (n + 1) (ρ n))
  have hρ_mono : Monotone ρ := monotone_nat_of_le_succ fun n ↦
    le_trans (by linarith) ((le_max_left _ _).trans (hρ_spec n).1)
  have hρ_ge_nat (n : ℕ) : (n : ℝ) + 1 ≤ ρ n := by
    cases n with
    | zero => simp [ρ]
    | succ k => exact (le_max_right _ _).trans (hρ_spec k).1
  let R_of : ℝ → ℝ := fun u ↦ ρ (⌈max u 1⌉₊ + 1)
  refine ⟨R_of, fun a b hab ↦ hρ_mono (Nat.add_le_add_right (Nat.ceil_mono (max_le_max_right 1 hab)) 1),
    fun u ↦ by linarith [hρ_ge_nat (⌈max u 1⌉₊ + 1), Nat.cast_nonneg (α := ℝ) (⌈max u 1⌉₊ + 1)],
    ?_, fun u hu ↦ ?_⟩
  · refine tendsto_atTop_mono (fun u ↦ ?_) tendsto_id
    change u ≤ R_of u
    have h1 : u ≤ max u 1 := le_max_left _ _
    have h2 : max u 1 ≤ (⌈max u 1⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈max u 1⌉₊ + 1 : ℕ) : ℝ) + 1 ≤ R_of u := hρ_ge_nat (⌈max u 1⌉₊ + 1)
    push_cast at h3
    linarith
  · refine (hρ_spec ⌈max u 1⌉₊).2.trans ?_
    refine one_div_le_one_div_of_le (by linarith) ?_
    have h1 : u ≤ (⌈max u 1⌉₊ : ℝ) := (le_max_left u 1).trans (Nat.le_ceil _)
    push_cast
    linarith

/-- Helper: `HK` truncation energy bound for `negPow q` using `tail R μ := μ(Icc (-R) R)ᶜ + γ(Icc (-R) R)ᶜ`. -/
private theorem negPowerEnergy_hk_trunc_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] (R : ℝ) (μ : HKMeasure ℝ) :
    let K : Set ℝ := Icc (-R) R
    (negPowerEnergy γ q ⟨μ.toFiniteMeasure.restrict K⟩ : EReal) ≤
      (negPowerEnergy γ q μ : EReal) +
        ((((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal + (γ Kᶜ).toReal : ℝ) : EReal) := by
  intro K
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hK_meas : MeasurableSet K := isClosed_Icc.measurableSet
  have hsplit := negPowerEnergy_restrict_add_compl γ hK_meas hq0 hq1 μ.toFiniteMeasure
  have hcompl := negPowerEnergy_restrict_compl_le hq0 hq1 γ μ hK_meas
  have h1 : (γ Kᶜ).toReal ^ (1 - q) * ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal ^ q ≤
      ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal + (γ Kᶜ).toReal := by
    by_cases hγ0 : (γ Kᶜ).toReal = 0
    · rw [hγ0, Real.zero_rpow (sub_pos.mpr hq1).ne', zero_mul]
      exact add_nonneg ENNReal.toReal_nonneg le_rfl
    · have hγp : 0 < (γ Kᶜ).toReal := ENNReal.toReal_nonneg.lt_of_ne' hγ0
      have hy2 := young_rpow_le hq0 hq1 (show 0 ≤ ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal from ENNReal.toReal_nonneg) hγp
      have hmul := mul_le_mul_of_nonneg_left hy2 (Real.rpow_nonneg hγp.le (1 - q))
      have hpow1 : (γ Kᶜ).toReal ^ (1 - q) * (γ Kᶜ).toReal ^ (q - 1) = 1 := by
        rw [← Real.rpow_add hγp, show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero]
      have hpow2 : (γ Kᶜ).toReal ^ (1 - q) * (γ Kᶜ).toReal ^ q = (γ Kᶜ).toReal := by
        rw [← Real.rpow_add hγp, show 1 - q + q = 1 by ring, Real.rpow_one]
      have hrhs : (γ Kᶜ).toReal ^ (1 - q) *
          (q * (γ Kᶜ).toReal ^ (q - 1) * ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal +
            (1 - q) * (γ Kᶜ).toReal ^ q) =
          q * ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal + (1 - q) * (γ Kᶜ).toReal := by
        calc
          _ = q * ((γ Kᶜ).toReal ^ (1 - q) * (γ Kᶜ).toReal ^ (q - 1)) *
                ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal +
              (1 - q) * ((γ Kᶜ).toReal ^ (1 - q) * (γ Kᶜ).toReal ^ q) := by ring
          _ = _ := by rw [hpow1, hpow2]; ring
      rw [hrhs] at hmul
      have hq_le : q * ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal ≤
          ((μ.toFiniteMeasure : Measure ℝ) Kᶜ).toReal :=
        mul_le_of_le_one_left ENNReal.toReal_nonneg hq1.le
      have h1q_le : (1 - q) * (γ Kᶜ).toReal ≤ (γ Kᶜ).toReal :=
        mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith)
      linarith
  linarith

/-- `[on actual measures]` **E6 Theorem 2.1(3a) — Unconditional global `EVI_0` gradient flow on
`(HKMeasure ℝ, HK)` for ANY finite open-positive reference `γ` with `0`-convex `negPowerEnergy γ q`
(`1/3 < q ≤ 1/2`).**
Delivers:
1. Global `IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 γ) 0 Set.univ S` on ALL of `HKMeasure ℝ`;
2. Uniqueness among all `IsEVISolution`s and `0`-contraction;
3. Full `FiniteEnergyMMFlow` (`MuS20` MM convergence & error estimates);
4. Unconditional exact `HK` JKO step attainment for EVERY `τ > 0` and EVERY `μ₀ : HKMeasure ℝ`;
5. Compact-interval `EVI_0` flows `F R` on `Icc (-R) R` (`R > 0`) whose extended trajectories
   converge locally uniformly in `t ∈ [0, T]` to `S t μ₀` as `R → ∞` for EVERY `μ₀ : HKMeasure ℝ`
   (proved via an internal `O((γ (Icc (-R) R)ᶜ)^{1/6})` dense-core exhaustion rate). -/
theorem weightedNegPower_global_hk_flow {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    let φ : HKMeasure ℝ → EReal := weightedNegPowerEnergyHK hq0 hq1 γ
    ∃ S : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      IsEVIFlow φ 0 Set.univ S ∧
      (∀ μ₀ : HKMeasure ℝ, ∀ u : ℝ → HKMeasure ℝ, IsEVISolution φ 0 u → StartsAt u μ₀ →
        ∀ t : ℝ, 0 < t → u t = S t μ₀) ∧
      (∀ μ₀ ν₀ : HKMeasure ℝ, ∀ t : ℝ, 0 ≤ t → dist (S t μ₀) (S t ν₀) ≤ dist μ₀ ν₀) ∧
      FiniteEnergyMMFlow φ 0 S ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ μ₀ : HKMeasure ℝ, ∃ μ : HKMeasure ℝ, IsMMStep φ τ μ₀ μ) ∧
      (∃ F : (R : ℝ) → ℝ → HKMeasure (Icc (-R) R) → HKMeasure (Icc (-R) R),
        (∀ R : ℝ, ∀ hR : 0 < R,
          let γ_R : Measure (Icc (-R) R) := γ.comap Subtype.val
          haveI : IsFiniteMeasure γ_R := (weightedNegPower_interval_properties (by linarith) (by linarith) hR γ hconv).1
          IsEVIFlow (fun μ : HKMeasure (Icc (-R) R) ↦ (negPowerEnergy γ_R q μ : EReal)) 0 Set.univ (F R)) ∧
        ∀ μ₀ : HKMeasure ℝ, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
          ∀ t ∈ Icc (0 : ℝ) T,
            dist (extendFlow (HKMeasure.extend (s := Icc (-R) R)) (F R) t
              ⟨μ₀.toFiniteMeasure.restrict (Icc (-R) R)⟩) (S t μ₀) ≤ η) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  let φ : HKMeasure ℝ → EReal := weightedNegPowerEnergyHK hq0 hq1 γ
  have hφ_eq (μ : HKMeasure ℝ) : φ μ = (negPowerEnergy γ q μ : EReal) :=
    (negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 μ).symm
  have hbot : NeverBot φ := fun μ ↦ by rw [hφ_eq]; exact EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous φ := weightedNegPowerEnergyHK_lsc hq0 hq1 γ
  have hdom_univ : dom φ = Set.univ := by
    ext μ; simp only [dom, mem_ofPred_eq, mem_univ, iff_true, hφ_eq]; exact EReal.coe_lt_top _
  -- Construct compact-interval flows `F R` for every `R > 0` via `cp_main_hk_finite_energy`
  have hcomp_ex : ∀ R : ℝ, ∀ hR : 0 < R,
      ∃ FR : ℝ → HKMeasure (Icc (-R) R) → HKMeasure (Icc (-R) R),
        let γ_R : Measure (Icc (-R) R) := γ.comap Subtype.val
        haveI := (weightedNegPower_interval_properties hq0 hq1 hR γ hconv).1
        FiniteEnergyMMFlow (fun μ : HKMeasure (Icc (-R) R) ↦ (negPowerEnergy γ_R q μ : EReal)) 0 FR := by
    intro R hR
    obtain ⟨hfin_R, hopen_R, _, hconv_R⟩ := weightedNegPower_interval_properties hq0 hq1 hR γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R) R → ℝ)) := hfin_R
    have : (γ.comap (Subtype.val : Icc (-R) R → ℝ)).IsOpenPosMeasure := hopen_R
    have : GeodesicSpace (HKMeasure (Icc (-R) R)) :=
      hk_geodesicSpace_closed_convex isClosed_Icc (convex_Icc (-R) R)
    have hw_rel : WeaklyGeodesicallyConvex (fun μ : HKMeasure (Icc (-R) R) ↦
        relaxedEnergy (negPow q) hE (γ.comap Subtype.val) μ
          (energyNegative_ne_top_of_finite_reference hE _ μ)) 0 := by
      have hc := prelim_rem_convexity_i_strong_weak (hconv_R hfin_R).1
      simpa only [negPowerEnergy_eq_relaxedEnergy (γ.comap Subtype.val) hq0 hq1] using hc
    obtain ⟨⟨FR, hFR⟩, _⟩ := cp_main_hk_finite_energy (γ.comap Subtype.val) hE hw_rel
    exact ⟨FR, by simpa only [← negPowerEnergy_eq_relaxedEnergy (γ.comap Subtype.val) hq0 hq1] using hFR⟩
  let F : (R : ℝ) → ℝ → HKMeasure (Icc (-R) R) → HKMeasure (Icc (-R) R) :=
    fun R ↦ if hR : 0 < R then Classical.choose (hcomp_ex R hR) else fun _ μ ↦ μ
  have hF_mm : ∀ R : ℝ, ∀ hR : 0 < R,
      haveI := (weightedNegPower_interval_properties hq0 hq1 hR γ hconv).1
      FiniteEnergyMMFlow (fun μ : HKMeasure (Icc (-R) R) ↦
        (negPowerEnergy (γ.comap Subtype.val) q μ : EReal)) 0 (F R) := fun R hR ↦ by
    dsimp only [F]; rw [dite_eq_left hR]; exact Classical.choose_spec (hcomp_ex R hR)
  -- Ambient extended flow `S_amb R` on `XR_real R = {μ | μ (Icc (-R) R)ᶜ = 0}`
  let XR_real (R : ℝ) : Set (HKMeasure ℝ) := hkExhaustionXR (fun x : ℝ ↦ |x|) R
  let S_amb (R : ℝ) : ℝ → HKMeasure ℝ → HKMeasure ℝ :=
    extendFlow (HKMeasure.extend (s := Icc (-R) R)) (F R)
  have hK_eq (R : ℝ) : hkExhaustionSet (fun x : ℝ ↦ |x|) R = Icc (-R) R := by
    ext x; simp [hkExhaustionSet, abs_le]
  have hS_amb_flow (R : ℝ) (hR : 0 < R) :
      IsEVIFlow (restrictTo φ (XR_real R)) 0 (XR_real R) (S_amb R) := by
    obtain ⟨hfin_R, _, hext_R, _⟩ := weightedNegPower_interval_properties hq0 hq1 hR γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R) R → ℝ)) := hfin_R
    have hfl := (hF_mm R hR).flow
    have hcomp_eq : φ ∘ (HKMeasure.extend (s := Icc (-R) R)) =
        fun μ : HKMeasure (Icc (-R) R) ↦ (negPowerEnergy (γ.comap Subtype.val) q μ : EReal) := by
      ext μ; simp only [Function.comp_apply, hφ_eq, hext_R μ]
    rw [← hcomp_eq] at hfl
    have htr := isEVIFlow_extendFlow (HKMeasure.isometry_extend isClosed_Icc.measurableSet) hfl
    have hrng : range (HKMeasure.extend (s := Icc (-R) R)) = XR_real R := by
      rw [HKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq R]
      rfl
    simpa only [image_univ, hrng] using htr
  -- Uniform domination along `S_amb R'` for bounded-`γ`-density data
  have hS_amb_dom : ∀ {R' : ℝ} (hR' : 0 < R') {C : ℝ} (hC : 0 ≤ C) {μ₀ : HKMeasure ℝ},
      μ₀ ∈ XR_real R' → μ₀.toFiniteMeasure.toMeasure ≤ Real.toNNReal C • γ →
      ∀ {t : ℝ}, 0 ≤ t →
        (S_amb R' t μ₀).toFiniteMeasure.toMeasure ≤
          Real.toNNReal ((Real.sqrt (max C 1) + 2 * q * t) ^ 2) • γ := by
    intro R' hR' C hC μ₀ hμ₀_R' hμ₀_dom t ht
    obtain ⟨hfin_R', hopen_R', _, hconv_R'⟩ := weightedNegPower_interval_properties hq0 hq1 hR' γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R') R' → ℝ)) := hfin_R'
    have : (γ.comap (Subtype.val : Icc (-R') R' → ℝ)).IsOpenPosMeasure := hopen_R'
    have : Nonempty (Icc (-R') R') := ⟨⟨0, by linarith, by linarith⟩⟩
    have hrng : μ₀ ∈ range (HKMeasure.extend (s := Icc (-R') R')) := by
      rw [HKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq R']; exact hμ₀_R'
    obtain ⟨η, rfl⟩ := hrng
    dsimp only [S_amb]
    rw [extendFlow_apply_image (HKMeasure.isometry_extend isClosed_Icc.measurableSet).injective]
    have hK_emb := MeasurableEmbedding.subtype_coe (isClosed_Icc (a := -R') (b := R')).measurableSet
    have hη_dom : η.toFiniteMeasure.toMeasure ≤ Real.toNNReal C • (γ.comap (Subtype.val : Icc (-R') R' → ℝ)) := by
      apply Measure.le_iff.mpr
      intro s hs
      have him_eq : Subtype.val ⁻¹' (Subtype.val '' s) = s := preimage_image_eq s Subtype.val_injective
      have h1 : (η.extend.toFiniteMeasure : Measure ℝ) (Subtype.val '' s) = η.toFiniteMeasure.toMeasure s := by
        change (η.toFiniteMeasure.toMeasure.map Subtype.val) (Subtype.val '' s) = _
        rw [Measure.map_apply measurable_subtype_coe (hK_emb.measurableSet_image.mpr hs), him_eq]
      rw [← h1]
      refine (hμ₀_dom (Subtype.val '' s)).trans_eq ?_
      simp only [Measure.smul_apply]
      rw [Measure.comap_apply _ Subtype.val_injective (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ hs]
    have : GeodesicSpace (HKMeasure (Icc (-R') R')) :=
      hk_geodesicSpace_closed_convex isClosed_Icc (convex_Icc (-R') R')
    have hdom_K := compact_hk_flow_upper_domination (γ.comap Subtype.val) hq0 hqhi
      (hF_mm R' hR') (prelim_rem_convexity_i_strong_weak (hconv_R' hfin_R').1) hC hη_dom ht
    apply Measure.le_iff.mpr
    intro s hs
    change ((F R' t η).toFiniteMeasure.toMeasure.map Subtype.val) s ≤ _
    rw [Measure.map_apply measurable_subtype_coe hs]
    refine (hdom_K (Subtype.val ⁻¹' s)).trans ?_
    simp only [Measure.smul_apply]
    gcongr
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ (hs.preimage measurable_subtype_coe)]
    exact measure_mono (image_preimage_subset Subtype.val s)
  -- Build `CoreExhaustion` with schedule `R_of`
  obtain ⟨R_of, hR_of_mono, hR_of_ge1, hR_of_top, hR_of_tail⟩ := exists_radius_schedule γ
  let tail_real (R : ℝ) (μ : HKMeasure ℝ) : ℝ :=
    ((μ.toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal + (γ (Icc (-R) R)ᶜ).toReal
  let P_real (R : ℝ) (μ : HKMeasure ℝ) : HKMeasure ℝ := ⟨μ.toFiniteMeasure.restrict (Icc (-R) R)⟩
  let E_core : CoreExhaustion φ 0 := {
    XR := fun u ↦ XR_real (R_of u)
    Core := fun u ↦ {μ : HKMeasure ℝ | μ ∈ XR_real (R_of u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ μ.toFiniteMeasure.toMeasure ≤ Real.toNNReal C • γ}
    S := fun u ↦ S_amb (R_of u)
    P := fun u ↦ P_real (R_of u)
    tail := fun u ↦ tail_real (R_of u)
    Rmin := 1
    δ := 1
    K := 1
    K_nonneg := zero_le_one
    neverBot := hbot
    closed := fun u ↦ isClosed_hkExhaustionXR continuous_abs (R_of u)
    mono := fun u v huv ↦ hkExhaustionXR_mono (fun x : ℝ ↦ |x|) (hR_of_mono huv)
    core_subset := fun u _ μ hμ ↦ ⟨hμ.1, hdom_univ ▸ mem_univ μ⟩
    core_dense := by
      rw [hdom_univ, closure_univ]
      refine (dense_core_hk_bounded γ).closure_eq.symm.trans_subset (closure_mono ?_)
      rintro μ ⟨R, hR1, hsupp, C, hC, hdom⟩
      obtain ⟨u, hu1, huR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hR_of_top.eventually (eventually_ge_atTop R))).exists
      refine ⟨u, hu1, ?_, C, hC, hdom⟩
      change (μ.toFiniteMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) (R_of u))ᶜ = 0
      rw [hK_eq (R_of u)]
      exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) huR)) hsupp
    flow := fun u _ ↦ hS_amb_flow (R_of u) (zero_lt_one.trans_le (hR_of_ge1 u))
    P_mem := fun u _ μ ↦ by
      change (μ.toFiniteMeasure.restrict (Icc (-(R_of u)) (R_of u)) : Measure ℝ)
        (hkExhaustionSet (fun x : ℝ ↦ |x|) (R_of u))ᶜ = 0
      rw [hK_eq (R_of u)]
      simp [Measure.restrict_apply isClosed_Icc.measurableSet.compl]
    tail_nonneg := fun u μ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    tail_tendsto := fun μ ↦ by
      have h1 : Tendsto (fun R : ℝ ↦ ((μ.toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal)
          atTop (𝓝 0) := tendsto_Icc_compl_zero (μ.toFiniteMeasure : Measure ℝ)
      have h2 : Tendsto (fun R : ℝ ↦ (γ (Icc (-R) R)ᶜ).toReal) atTop (𝓝 0) :=
        tendsto_Icc_compl_zero γ
      simpa using (h1.comp hR_of_top).add (h2.comp hR_of_top)
    trunc_dist := fun u _ μ ↦ by
      rw [one_pow, one_mul]
      have h1 := dist_hkExhaustionP_sq_le continuous_abs.measurable (R_of u) μ
      have hP_eq : hkExhaustionP (fun x : ℝ ↦ |x|) (R_of u) μ = P_real (R_of u) μ := by
        simp [hkExhaustionP, P_real, hK_eq]
      rw [hP_eq] at h1
      have ht_eq : hkExhaustionTail (fun x : ℝ ↦ |x|) (R_of u) μ =
          ((μ.toFiniteMeasure : Measure ℝ) (Icc (-(R_of u)) (R_of u))ᶜ).toReal := by
        simp [hkExhaustionTail, hK_eq, Measure.real_def]
      rw [ht_eq] at h1
      exact h1.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    trunc_energy := fun u _ μ _ ↦ by
      simpa only [hφ_eq, one_mul] using negPowerEnergy_hk_trunc_bound hq0 hq1 γ (R_of u) μ
    tight := by
      intro u₀ hu₀ μ₀ ⟨hμ₀_R, C, hC, hμ₀_dom⟩ T hT
      let C_T : ℝ := (Real.sqrt (max C 1) + 2 * q * T) ^ 2
      have hCT_nn : 0 ≤ C_T := sq_nonneg _
      let G : ℝ := (γ univ).toReal
      let D : ℝ := G ^ (1 - q) * (C_T * G) ^ q + |(φ μ₀).toReal|
      refine ⟨C_T + 1, D, max u₀ 1, by positivity, by positivity, le_max_left _ _, le_max_right _ _,
        ?_, ?_⟩
      · intro u v hu huv t ht
        have hu1 : 1 ≤ u := (le_max_right u₀ 1).trans hu
        have hv_pos : 0 < R_of v := zero_lt_one.trans_le (hR_of_ge1 v)
        have hμ₀_v : μ₀ ∈ XR_real (R_of v) :=
          hkExhaustionXR_mono (fun x : ℝ ↦ |x|) (hR_of_mono ((le_max_left u₀ 1).trans (hu.trans huv))) hμ₀_R
        have hdom_t := hS_amb_dom hv_pos hC hμ₀_v hμ₀_dom ht.1
        have ht0 : 0 ≤ t := ht.1
        have hcap_T : (Real.sqrt (max C 1) + 2 * q * t) ^ 2 ≤ C_T :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [ht.2]) 2
        have hmeas_le : ((S_amb (R_of v) t μ₀).toFiniteMeasure : Measure ℝ) (Icc (-(R_of u)) (R_of u))ᶜ ≤
            Real.toNNReal C_T * γ (Icc (-(R_of u)) (R_of u))ᶜ := by
          refine (hdom_t _).trans ?_
          simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
          gcongr
        have hreal_le : (((S_amb (R_of v) t μ₀).toFiniteMeasure : Measure ℝ)
            (Icc (-(R_of u)) (R_of u))ᶜ).toReal ≤ C_T * (γ (Icc (-(R_of u)) (R_of u))ᶜ).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ _)) hmeas_le
          rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T hCT_nn] at h1
        have htail_u := hR_of_tail u hu1
        calc
          tail_real (R_of u) (S_amb (R_of v) t μ₀)
              ≤ (C_T + 1) * (γ (Icc (-(R_of u)) (R_of u))ᶜ).toReal := by dsimp only [tail_real]; linarith
          _ ≤ (C_T + 1) * (1 / u) := mul_le_mul_of_nonneg_left htail_u (by positivity)
          _ = (C_T + 1) / u := by ring
      · intro u hu t ht
        have hu_pos : 0 < R_of u := zero_lt_one.trans_le (hR_of_ge1 u)
        have hμ₀_u : μ₀ ∈ XR_real (R_of u) :=
          hkExhaustionXR_mono (fun x : ℝ ↦ |x|) (hR_of_mono hu) hμ₀_R
        have hdom_t := hS_amb_dom hu_pos hC hμ₀_u hμ₀_dom ht.1
        have ht0 : 0 ≤ t := ht.1
        have hcap_T : (Real.sqrt (max C 1) + 2 * q * t) ^ 2 ≤ C_T :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [ht.2]) 2
        have hmass_le : (((S_amb (R_of u) t μ₀).toFiniteMeasure : Measure ℝ) univ).toReal ≤ C_T * G := by
          have h1 : ((S_amb (R_of u) t μ₀).toFiniteMeasure : Measure ℝ) univ ≤
              Real.toNNReal C_T * γ univ := by
            refine (hdom_t univ).trans ?_
            simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
            gcongr
          have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ univ)) h1
          rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T hCT_nn] at h2
        have hlo := negPowerEnergy_holder_lower γ hq0 hq1 (S_amb (R_of u) t μ₀)
        rw [Measure.real_def, Measure.real_def] at hlo
        have hpow_le : (((S_amb (R_of u) t μ₀).toFiniteMeasure : Measure ℝ) univ).toReal ^ q ≤
            (C_T * G) ^ q := Real.rpow_le_rpow ENNReal.toReal_nonneg hmass_le hq0.le
        have h1 : -(G ^ (1 - q) * (C_T * G) ^ q) ≤ (φ (S_amb (R_of u) t μ₀)).toReal := by
          rw [hφ_eq, EReal.toReal_coe]
          have h2 := mul_le_mul_of_nonneg_left hpow_le
            (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := γ univ)) (1 - q))
          dsimp only [G]
          linarith
        have habs : (φ μ₀).toReal ≤ |(φ μ₀).toReal| := le_abs_self _
        dsimp only [D]
        linarith
  }
  obtain ⟨S, hS, huniq, hcontr, hrate_u⟩ := core_exhaustion_main E_core hlsc
  rw [hdom_univ, closure_univ] at hS huniq hcontr
  have hconv_φ : StronglyGeodesicallyConvex φ 0 := by
    simpa only [← hφ_eq] using hconv
  have : GeodesicSpace (HKMeasure ℝ) := hk_geodesicSpace_normed
  have hmm : FiniteEnergyMMFlow φ 0 S :=
    finiteEnergyMMFlow_of_flow hbot hlsc (prelim_rem_convexity_i_strong_weak hconv_φ) hS
  -- Upgrade convergence from schedule `R_of u` to ALL real radii `R → ∞`!
  have hconv_all_R : ∀ μ₀ : HKMeasure ℝ, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η →
      ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
        dist (S_amb R t (P_real R μ₀)) (S t μ₀) ≤ η := by
    intro μ₀ T hT η hη
    -- First pick a bounded-density compactly supported `y` within `η / 6` of `μ₀`
    obtain ⟨y, ⟨R₀, hR₀1, hy_supp, C, hC, hy_dom⟩, hy_dist⟩ :=
      Metric.mem_closure_iff.mp ((dense_core_hk_bounded γ).closure_eq.symm ▸ mem_univ μ₀)
        (η / 6) (by positivity)
    -- For `y`, compare `S_amb R · y` directly with `S_amb (R_of u) · y` (`R_of u ≥ R`) via `hk_comparison_rate`!
    let C_T : ℝ := (Real.sqrt (max C 1) + 2 * q * T) ^ 2
    let G : ℝ := (γ univ).toReal
    let D : ℝ := G ^ (1 - q) * (C_T * G) ^ q + |(φ y).toReal|
    have hD_nn : 0 ≤ D := by positivity
    let C₂ : ℝ := Real.sqrt (compConst T 0 1 1 * (5 * (C_T + 1) + D))
    have htend_γ : Tendsto (fun R : ℝ ↦ (γ (Icc (-R) R)ᶜ).toReal) atTop (𝓝 0) :=
      tendsto_Icc_compl_zero γ
    have hrate_y : ∀ R : ℝ, R₀ ≤ R → (γ (Icc (-R) R)ᶜ).toReal ≤ 1 →
        ∀ t ∈ Icc (0 : ℝ) T, dist (S_amb R t y) (S t y) ≤ C₂ * ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ) := by
      intro R hR hγR_le1 t ht
      have hγR_pos : 0 < (γ (Icc (-R) R)ᶜ).toReal := by
        have hopen_compl : IsOpen (Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl
        have hne : (Icc (-R) R)ᶜ.Nonempty := ⟨R + 1, by simp⟩
        exact ENNReal.toReal_pos (hopen_compl.measure_ne_zero γ hne) (measure_ne_top γ _)
      -- Choose `u₀` so `y ∈ E_core.Core u₀`
      obtain ⟨u₀, hu₀1, hu₀R⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hR_of_top.eventually (eventually_ge_atTop R₀))).exists
      have hy_core : y ∈ E_core.Core u₀ := by
        refine ⟨?_, C, hC, hy_dom⟩
        change (y.toFiniteMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) (R_of u₀))ᶜ = 0
        rw [hK_eq]
        exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hu₀R)) hy_supp
      obtain ⟨C₂', u₁, -, hu₁, -, hrate_u'⟩ := hrate_u u₀ hu₀1 y hy_core T hT
      -- Pass `u → ∞` in `dist (S_amb R t y) (S_amb (R_of u) t y) ≤ C₂ * (γ (Icc (-R) R)ᶜ)^{1/6}`
      have hlim_v : Tendsto (fun k : ℕ ↦ dist (S_amb R t y) (S_amb (R_of (k : ℝ)) t y))
          atTop (𝓝 (dist (S_amb R t y) (S t y))) := by
        have h1 : Tendsto (fun k : ℕ ↦ S_amb (R_of (k : ℝ)) t y) atTop (𝓝 (S t y)) := by
          rw [Metric.tendsto_atTop]
          intro ε' hε'
          have hpow : Tendsto (fun k : ℕ ↦ C₂' * (k : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
              tendsto_natCast_atTop_atTop).const_mul C₂'
          obtain ⟨N₀, hN₀⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u₁)).and
            (hpow.eventually (gt_mem_nhds hε'))).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hrate_u' (k : ℝ) (hN₀ k hk).1 t ht).trans_lt (hN₀ k hk).2⟩
        exact (continuous_const.dist continuous_id).continuousAt.tendsto.comp h1
      refine le_of_tendsto hlim_v ?_
      filter_upwards [(hR_of_top.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R)]
        with k hkR
      let R_eff : ℝ := ((γ (Icc (-R) R)ᶜ).toReal)⁻¹
      have hReff_ge1 : 1 ≤ R_eff := (one_le_inv₀ hγR_pos).mpr hγR_le1
      have hR_pos : 0 < R := zero_lt_one.trans_le (hR₀1.trans hR)
      have hRu_pos : 0 < R_of (k : ℝ) := hR_pos.trans_le hkR
      have hSR := hS_amb_flow R hR_pos
      have hSR' := hS_amb_flow (R_of (k : ℝ)) hRu_pos
      have hyR : y ∈ XR_real R := by
        change (y.toFiniteMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
        rw [hK_eq]
        exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hR)) hy_supp
      have hyR' : y ∈ XR_real (R_of (k : ℝ)) :=
        hkExhaustionXR_mono (fun x : ℝ ↦ |x|) hkR hyR
      have hcomp_k := hk_comparison_rate (φ := φ) (lam := 0) (δ := 1) (K := 1)
        (u := fun r ↦ S_amb R r y) (v := fun r ↦ S_amb (R_of (k : ℝ)) r y)
        (P := P_real R) (c₀ := (φ y).toReal - D) hD_nn hReff_ge1 (by positivity : 0 ≤ C_T + 1)
        zero_le_one
        (by show S_amb R 0 y = S_amb (R_of (k : ℝ)) 0 y; rw [hSR.map_zero y hyR, hSR'.map_zero y hyR'])
        (fun r hr ↦ by
          refine ⟨?_, ?_⟩
          · have hdom_r := hS_amb_dom hR_pos hC hyR hy_dom hr.1
            have hr0 : 0 ≤ r := hr.1
            have hcap : (Real.sqrt (max C 1) + 2 * q * r) ^ 2 ≤ C_T :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [hr.2]) 2
            have hm_le : (((S_amb R r y).toFiniteMeasure : Measure ℝ) univ).toReal ≤ C_T * G := by
              have hle : ((S_amb R r y).toFiniteMeasure : Measure ℝ) univ ≤ Real.toNNReal C_T * γ univ := by
                refine (hdom_r univ).trans ?_
                simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
                gcongr
              have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ univ)) hle
              rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T (sq_nonneg _)] at h1
            have hlo := negPowerEnergy_holder_lower γ hq0 hq1 (S_amb R r y)
            rw [Measure.real_def, Measure.real_def] at hlo
            have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hm_le hq0.le)
              (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := γ univ)) (1 - q))
            dsimp only [D, G] at hp ⊢; simp only [hφ_eq, EReal.toReal_coe]
            linarith [le_abs_self (negPowerEnergy γ q y)]
          · have h1 := restrictedFlow_energy_mono hSR (isClosed_hkExhaustionXR continuous_abs R)
              hbot hlsc hyR (hdom_univ ▸ mem_univ y) le_rfl hr.1
            rw [hSR.map_zero y hyR] at h1
            linarith)
        (fun r hr ↦ by
          refine ⟨?_, ?_⟩
          · have hdom_r := hS_amb_dom hRu_pos hC hyR' hy_dom hr.1
            have hr0 : 0 ≤ r := hr.1
            have hcap : (Real.sqrt (max C 1) + 2 * q * r) ^ 2 ≤ C_T :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [hr.2]) 2
            have hm_le : (((S_amb (R_of (k : ℝ)) r y).toFiniteMeasure : Measure ℝ) univ).toReal ≤ C_T * G := by
              have hle : ((S_amb (R_of (k : ℝ)) r y).toFiniteMeasure : Measure ℝ) univ ≤
                  Real.toNNReal C_T * γ univ := by
                refine (hdom_r univ).trans ?_
                simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
                gcongr
              have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ univ)) hle
              rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T (sq_nonneg _)] at h1
            have hlo := negPowerEnergy_holder_lower γ hq0 hq1 (S_amb (R_of (k : ℝ)) r y)
            rw [Measure.real_def, Measure.real_def] at hlo
            have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hm_le hq0.le)
              (Real.rpow_nonneg (ENNReal.toReal_nonneg (a := γ univ)) (1 - q))
            dsimp only [D, G] at hp ⊢; simp only [hφ_eq, EReal.toReal_coe]
            linarith [le_abs_self (negPowerEnergy γ q y)]
          · have h1 := restrictedFlow_energy_mono hSR' (isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ)))
              hbot hlsc hyR' (hdom_univ ▸ mem_univ y) le_rfl hr.1
            rw [hSR'.map_zero y hyR'] at h1
            linarith)
        (fun s r hs hsr _ ↦ restrictedFlow_energy_mono hSR' (isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ)))
          hbot hlsc hyR' (hdom_univ ▸ mem_univ y) hs hsr)
        (fun s hs ↦ by
          have hdom_s := hS_amb_dom hRu_pos hC hyR' hy_dom hs.1
          have hs0 : 0 ≤ s := hs.1
          have hcap : (Real.sqrt (max C 1) + 2 * q * s) ^ 2 ≤ C_T :=
            pow_le_pow_left₀ (by positivity) (by nlinarith [hs.2]) 2
          have hreal_le : (((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤
              C_T * (γ (Icc (-R) R)ᶜ).toReal := by
            have hle : ((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ ≤
                Real.toNNReal C_T * γ (Icc (-R) R)ᶜ := by
              refine (hdom_s _).trans ?_
              simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
              gcongr
            have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ _)) hle
            rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T (sq_nonneg _)] at h1
          have hd_sq : dist (P_real R (S_amb (R_of (k : ℝ)) s y)) (S_amb (R_of (k : ℝ)) s y) ^ 2 ≤
              (C_T + 1) / R_eff := by
            have h1 := dist_hkExhaustionP_sq_le continuous_abs.measurable R (S_amb (R_of (k : ℝ)) s y)
            have hP_eq : hkExhaustionP (fun x : ℝ ↦ |x|) R (S_amb (R_of (k : ℝ)) s y) =
                P_real R (S_amb (R_of (k : ℝ)) s y) := by simp [hkExhaustionP, P_real, hK_eq]
            have ht_eq : hkExhaustionTail (fun x : ℝ ↦ |x|) R (S_amb (R_of (k : ℝ)) s y) =
                (((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal := by
              simp [hkExhaustionTail, hK_eq, Measure.real_def]
            rw [hP_eq, ht_eq] at h1
            have hrw : (C_T + 1) / R_eff = (C_T + 1) * (γ (Icc (-R) R)ᶜ).toReal := by
              dsimp only [R_eff]; rw [div_inv_eq_mul]
            rw [hrw]
            linarith [ENNReal.toReal_nonneg (a := γ (Icc (-R) R)ᶜ)]
          have hd_sq' : dist (P_real R (S_amb (R_of (k : ℝ)) s y)) (S_amb (R_of (k : ℝ)) s y) ^ 2 ≤
              (1 : ℝ) ^ 2 * ((C_T + 1) / R_eff) := by simpa using hd_sq
          simpa using dist_le_abs_mul_sqrt (show 0 ≤ (C_T + 1) / R_eff by positivity) hd_sq')
        (fun s hs ↦ by
          have hdom_s := hS_amb_dom hRu_pos hC hyR' hy_dom hs.1
          have hs0 : 0 ≤ s := hs.1
          have hcap : (Real.sqrt (max C 1) + 2 * q * s) ^ 2 ≤ C_T :=
            pow_le_pow_left₀ (by positivity) (by nlinarith [hs.2]) 2
          have hreal_le : (((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤
              C_T * (γ (Icc (-R) R)ᶜ).toReal := by
            have hle : ((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure : Measure ℝ) (Icc (-R) R)ᶜ ≤
                Real.toNNReal C_T * γ (Icc (-R) R)ᶜ := by
              refine (hdom_s _).trans ?_
              simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
              gcongr
            have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ _)) hle
            rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C_T (sq_nonneg _)] at h1
          have htr := negPowerEnergy_hk_trunc_bound hq0 hq1 γ R (S_amb (R_of (k : ℝ)) s y)
          dsimp only at htr
          rw [← EReal.coe_add, EReal.coe_le_coe_iff] at htr
          rw [hφ_eq, hφ_eq, EReal.toReal_coe, EReal.toReal_coe]
          have hrw : (C_T + 1) / R_eff = (C_T + 1) * (γ (Icc (-R) R)ᶜ).toReal := by
            dsimp only [R_eff]; rw [div_inv_eq_mul]
          rw [one_mul, hrw]
          linarith)
        (fun s r hs hsr _ ↦ by
          have hP_mem : P_real R (S_amb (R_of (k : ℝ)) s y) ∈ XR_real R ∩ dom φ := by
            refine ⟨?_, hdom_univ ▸ mem_univ _⟩
            change (((S_amb (R_of (k : ℝ)) s y).toFiniteMeasure.restrict (Icc (-R) R) : Measure ℝ))
              (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
            rw [hK_eq]; simp [Measure.restrict_apply isClosed_Icc.measurableSet.compl]
          exact restrictedFlow_expEVI hSR (isClosed_hkExhaustionXR continuous_abs R)
            hbot hlsc hyR hP_mem hs hsr)
        (fun s r hs hsr _ ↦ by
          have hmem := restrictedFlow_mem hSR hyR (hdom_univ ▸ mem_univ y) (hs.trans hsr.le)
          exact restrictedFlow_expEVI hSR' (isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ)))
            hbot hlsc hyR' ⟨hkExhaustionXR_mono (fun x : ℝ ↦ |x|) hkR hmem.1, hmem.2⟩ hs hsr)
        ht
      have hpow_eq : R_eff ^ (-(1 / 6) : ℝ) = ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ) := by
        dsimp only [R_eff]
        rw [Real.inv_rpow hγR_pos.le, ← Real.rpow_neg hγR_pos.le, neg_neg]
      rwa [hpow_eq] at hcomp_k
    -- Now combine via triangle inequality for `μ₀`!
    have htend_P0 : Tendsto (fun R : ℝ ↦ dist (P_real R μ₀) μ₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ Real.sqrt (hkExhaustionTail (fun x : ℝ ↦ |x|) R μ₀)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp (tendsto_hkExhaustionTail continuous_abs.measurable μ₀)
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun R ↦ ?_) h1
      have hsq := dist_hkExhaustionP_sq_le continuous_abs.measurable R μ₀
      have hP_eq : hkExhaustionP (fun x : ℝ ↦ |x|) R μ₀ = P_real R μ₀ := by simp [hkExhaustionP, P_real, hK_eq]
      rw [hP_eq] at hsq
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq dist_nonneg] at h2
    have htend_rate : Tendsto (fun R : ℝ ↦ C₂ * ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)] using
        (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)).continuousAt.tendsto).comp
          htend_γ).const_mul C₂
    obtain ⟨Rs, hRs⟩ := eventually_atTop.mp
      ((eventually_ge_atTop R₀).and
        ((htend_γ.eventually (gt_mem_nhds one_pos)).and
          ((htend_P0.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).and
            (htend_rate.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))))))
    refine ⟨Rs, fun R hR t ht ↦ ?_⟩
    obtain ⟨hR_ge, hγR_lt1, hP0_lt, hrate_lt⟩ := hRs R hR
    have hγR_le1 : (γ (Icc (-R) R)ᶜ).toReal ≤ 1 := hγR_lt1.le
    have hR_pos : 0 < R := zero_lt_one.trans_le (hR₀1.trans hR_ge)
    have hSR := hS_amb_flow R hR_pos
    have hP0_mem : P_real R μ₀ ∈ XR_real R := by
      change ((μ₀.toFiniteMeasure.restrict (Icc (-R) R) : Measure ℝ))
        (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
      rw [hK_eq]; simp [Measure.restrict_apply isClosed_Icc.measurableSet.compl]
    have hyR : y ∈ XR_real R := by
      change (y.toFiniteMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
      rw [hK_eq]
      exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hR_ge)) hy_supp
    have t1 := isEVIFlow_dist_le hSR hP0_mem hyR ht.1
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at t1
    have t2 := hrate_y R hR_ge hγR_le1 t ht
    have t3 := hcontr y (mem_univ y) μ₀ (mem_univ μ₀) t ht.1
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at t3
    rw [dist_comm y μ₀] at t3
    have tri1 := dist_triangle (S_amb R t (P_real R μ₀)) (S_amb R t y) (S t μ₀)
    have tri2 := dist_triangle (S_amb R t y) (S t y) (S t μ₀)
    have tri3 := dist_triangle (P_real R μ₀) μ₀ y
    linarith
  refine ⟨S, hS, fun μ₀ u hu hst t ht ↦ huniq μ₀ (mem_univ μ₀) u hu hst t ht,
    fun μ₀ ν₀ t ht ↦ by simpa using hcontr μ₀ (mem_univ μ₀) ν₀ (mem_univ ν₀) t ht,
    hmm, fun hτ μ₀ ↦ ?_, F, fun R hR ↦ (hF_mm R hR).flow, hconv_all_R⟩
  obtain ⟨μ, hstep⟩ := weightedNegPower_hk_exists_mmStep hq0 hq1 hτ γ μ₀
  exact ⟨μ, by simpa only [← hφ_eq] using hstep⟩

/-- Strict global minimality of `normalizedRefSHK γ hG` for `negPowerEnergy γ q` on any finite
measure `γ` with `0 < (γ univ).toReal`. -/
private theorem negPowerEnergy_shk_unique_min {X : Type*} [MeasurableSpace X]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : Measure X) [IsFiniteMeasure m]
    (hG : 0 < (m univ).toReal) (ν : SHKMeasure X) :
    let G : ℝ := (m univ).toReal
    let bar_m : SHKMeasure X :=
      ⟨⟨(m univ)⁻¹ • m, ⟨ENNReal.inv_mul_cancel (fun h ↦ by simp [h] at hG) (measure_ne_top m univ)⟩⟩⟩
    negPowerEnergy m q bar_m.toHKMeasure = -(G ^ (1 - q)) ∧
    negPowerEnergy m q bar_m.toHKMeasure ≤ negPowerEnergy m q ν.toHKMeasure ∧
    (negPowerEnergy m q ν.toHKMeasure = negPowerEnergy m q bar_m.toHKMeasure → ν = bar_m) := by
  intro G bar_m
  have hm_ne : m univ ≠ 0 := fun h ↦ by simp [h] at hG
  have hwd : (bar_m.toProbabilityMeasure : Measure X) = m.withDensity (fun _ ↦ ENNReal.ofReal G⁻¹) := by
    ext s hs
    rw [withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]
    change ((m univ)⁻¹ • m) s = ENNReal.ofReal G⁻¹ * m s
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos hG,
      ENNReal.ofReal_toReal (measure_ne_top m univ)]
  have hdens_bar : measureDensity bar_m.toHKMeasure m =ᵐ[m] fun _ ↦ G⁻¹ := by
    have hrn := Measure.rnDeriv_withDensity m (measurable_const : Measurable fun _ : X ↦ ENNReal.ofReal G⁻¹)
    rw [← hwd] at hrn
    filter_upwards [hrn] with x hx
    change ((bar_m.toProbabilityMeasure : Measure X).rnDeriv m x).toReal = G⁻¹
    rw [hx, ENNReal.toReal_ofReal (inv_nonneg.mpr hG.le)]
  have hbar_E : negPowerEnergy m q bar_m.toHKMeasure = -(G ^ (1 - q)) := by
    unfold negPowerEnergy
    have hcongr : (fun x ↦ measureDensity bar_m.toHKMeasure m x ^ q) =ᵐ[m] fun _ ↦ G⁻¹ ^ q :=
      hdens_bar.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, Measure.real_def]
    congr 1
    dsimp only [G]
    rw [Real.inv_rpow hG.le, ← div_eq_mul_inv]
    conv_lhs => arg 1; rw [← Real.rpow_one ((m univ).toReal)]
    exact (Real.rpow_sub hG 1 q).symm
  have hmin : -(G ^ (1 - q)) ≤ negPowerEnergy m q ν.toHKMeasure := by
    have h := negPowerEnergy_holder_lower m hq0 hq1 ν.toHKMeasure
    have hm1 : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
      change ((ν.toProbabilityMeasure : Measure X) univ).toReal = 1
      rw [measure_univ, ENNReal.toReal_one]
    dsimp only [G]
    simpa only [Measure.real_def, hm1, Real.one_rpow, mul_one] using h
  refine ⟨hbar_E, hbar_E ▸ hmin, fun heq ↦ ?_⟩
  rw [hbar_E] at heq
  -- Strict concavity of `u ↦ u^q` forces `measureDensity ν m = G⁻¹` a.e. and zero singular part!
  let c : ℝ := G⁻¹
  have hc : 0 < c := inv_pos.mpr hG
  let f : X → ℝ := fun x ↦ q * c ^ (q - 1) * measureDensity ν.toHKMeasure m x +
    (1 - q) * c ^ q - measureDensity ν.toHKMeasure m x ^ q
  have hf_nn : ∀ x : X, 0 ≤ f x := fun x ↦ by
    have hy := young_rpow_le hq0 hq1 (measureDensity_nonneg ν.toHKMeasure m x) hc
    dsimp only [f]; linarith
  have hρ_int : Integrable (measureDensity ν.toHKMeasure m) m :=
    Measure.integrable_toReal_rnDeriv
  have hf_int : Integrable f m :=
    ((hρ_int.const_mul (q * c ^ (q - 1))).add
      (integrable_const ((1 - q) * c ^ q))).sub (integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure)
  have hmass_ac : ∫ x, measureDensity ν.toHKMeasure m x ∂m ≤ 1 := by
    have hle : (m.withDensity ((ν.toProbabilityMeasure : Measure X).rnDeriv m)) univ ≤
        (ν.toProbabilityMeasure : Measure X) univ :=
      Measure.withDensity_rnDeriv_le _ _ univ
    have hν1 : (ν.toProbabilityMeasure : Measure X) univ = 1 := measure_univ
    rw [hν1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hle
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ measureDensity_nonneg ν.toHKMeasure m x)
      (measureDensity_measurable ν.toHKMeasure m).aestronglyMeasurable]
    have hcongr : ∫⁻ x, ENNReal.ofReal (measureDensity ν.toHKMeasure m x) ∂m =
        ∫⁻ x, (ν.toProbabilityMeasure : Measure X).rnDeriv m x ∂m :=
      lintegral_congr_ae (measureDensity_ae ν.toHKMeasure m)
    rw [hcongr]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  have hint_f_le0 : ∫ x, f x ∂m ≤ 0 := by
    have hsplit : ∫ x, f x ∂m =
        q * c ^ (q - 1) * (∫ x, measureDensity ν.toHKMeasure m x ∂m) +
          (1 - q) * c ^ q * G - ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m := by
      have h_add_int : Integrable (fun x ↦ q * c ^ (q - 1) * measureDensity ν.toHKMeasure m x +
          (1 - q) * c ^ q) m :=
        (hρ_int.const_mul (q * c ^ (q - 1))).add (integrable_const ((1 - q) * c ^ q))
      dsimp only [f]
      rw [integral_sub h_add_int (integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure),
        integral_add (hρ_int.const_mul (q * c ^ (q - 1))) (integrable_const ((1 - q) * c ^ q)),
        integral_const_mul, integral_const, smul_eq_mul, Measure.real_def]
      ring
    have hG_id : q * c ^ (q - 1) * 1 + (1 - q) * c ^ q * G = G ^ (1 - q) := by
      dsimp only [c]
      rw [Real.inv_rpow hG.le, Real.inv_rpow hG.le]
      have h1 : (G ^ (q - 1))⁻¹ = G ^ (1 - q) := by
        rw [← Real.rpow_neg hG.le]; congr 1; ring
      have h2 : (G ^ q)⁻¹ * G = G ^ (1 - q) := by
        rw [mul_comm, ← div_eq_mul_inv]
        conv_lhs => arg 1; rw [← Real.rpow_one G]
        exact (Real.rpow_sub hG 1 q).symm
      rw [mul_one, h1, mul_assoc, h2]
      ring
    have hI_eq : ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m = G ^ (1 - q) := by
      unfold negPowerEnergy at heq; linarith
    have hm_mul : q * c ^ (q - 1) * (∫ x, measureDensity ν.toHKMeasure m x ∂m) ≤ q * c ^ (q - 1) * 1 :=
      mul_le_mul_of_nonneg_left hmass_ac (by positivity)
    linarith
  have hint_f_eq0 : ∫ x, f x ∂m = 0 := le_antisymm hint_f_le0 (integral_nonneg hf_nn)
  have hf_ae0 : f =ᵐ[m] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hint_f_eq0
  -- Strict concavity of `r ↦ r^q` at `c > 0`: `q c^{q-1} u + (1-q) c^q = u^q ↔ u = c`!
  have hdens_eq : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x = c := by
    filter_upwards [hf_ae0] with x hx
    set u : ℝ := measureDensity ν.toHKMeasure m x
    have hu : 0 ≤ u := measureDensity_nonneg ν.toHKMeasure m x
    by_contra hne
    have hstrict : u ^ q < q * c ^ (q - 1) * u + (1 - q) * c ^ q := by
      let g : ℝ → ℝ := fun r ↦ q * c ^ (q - 1) * r + (1 - q) * c ^ q - r ^ q
      have hg_c : g c = 0 := by
        dsimp only [g]
        have h1 : c ^ (q - 1) * c = c ^ q := by
          rw [Real.rpow_sub_one hc.ne']; field_simp [hc.ne']
        calc
          q * c ^ (q - 1) * c + (1 - q) * c ^ q - c ^ q
              = q * (c ^ (q - 1) * c) + (1 - q) * c ^ q - c ^ q := by ring
          _ = q * c ^ q + (1 - q) * c ^ q - c ^ q := by rw [h1]
          _ = 0 := by ring
      have hg_deriv : ∀ r > 0, HasDerivAt g (q * (c ^ (q - 1) - r ^ (q - 1))) r := fun r hr ↦ by
        have h1 : HasDerivAt (fun t ↦ q * c ^ (q - 1) * t + (1 - q) * c ^ q) (q * c ^ (q - 1)) r := by
          simpa using ((hasDerivAt_id r).const_mul (q * c ^ (q - 1))).add_const ((1 - q) * c ^ q)
        have h2 := Real.hasDerivAt_rpow_const (p := q) (Or.inl hr.ne')
        exact (h1.sub h2).congr_deriv (by ring)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- `u < c`: strictly decreasing on `[u, c]`
        have hcont : ContinuousOn g (Icc u c) :=
          ((continuous_const.mul continuous_id).add continuous_const).sub
            (Real.continuous_rpow_const hq0.le) |>.continuousOn
        have hanti : StrictAntiOn g (Icc u c) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc u c) hcont fun r hr ↦ ?_
          rw [interior_Icc] at hr
          have hr_pos : 0 < r := hu.trans_lt hr.1
          rw [(hg_deriv r hr_pos).deriv]
          have hpow : c ^ (q - 1) < r ^ (q - 1) :=
            Real.rpow_lt_rpow_of_neg hr_pos hr.2 (by linarith)
          nlinarith
        have := hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
        rw [hg_c] at this
        dsimp only [g] at this; linarith
      · -- `c < u`: strictly increasing on `[c, u]`
        have hcont : ContinuousOn g (Icc c u) :=
          ((continuous_const.mul continuous_id).add continuous_const).sub
            (Real.continuous_rpow_const hq0.le) |>.continuousOn
        have hmono : StrictMonoOn g (Icc c u) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc c u) hcont fun r hr ↦ ?_
          rw [interior_Icc] at hr
          have hr_pos : 0 < r := hc.trans hr.1
          rw [(hg_deriv r hr_pos).deriv]
          have hpow : r ^ (q - 1) < c ^ (q - 1) :=
            Real.rpow_lt_rpow_of_neg hc hr.1 (by linarith)
          nlinarith
        have := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
        rw [hg_c] at this
        dsimp only [g] at this; linarith
    change q * c ^ (q - 1) * u + (1 - q) * c ^ q - u ^ q = 0 at hx
    linarith
  -- Now `ν_ac = bar_m`, and both are probabilities so `ν_s = 0` and `ν = bar_m`!
  have hac_eq : m.withDensity ((ν.toProbabilityMeasure : Measure X).rnDeriv m) =
      (bar_m.toProbabilityMeasure : Measure X) := by
    rw [hwd]
    refine withDensity_congr_ae ?_
    filter_upwards [measureDensity_ae ν.toHKMeasure m, hdens_eq] with x h1 h2
    change (ν.toHKMeasure.toFiniteMeasure : Measure X).rnDeriv m x = ENNReal.ofReal G⁻¹
    rw [← h1, h2]
  have hle : (bar_m.toProbabilityMeasure : Measure X) ≤ (ν.toProbabilityMeasure : Measure X) := by
    rw [← hac_eq]
    exact Measure.withDensity_rnDeriv_le _ _
  have hsing_zero : (ν.toProbabilityMeasure : Measure X).singularPart m = 0 := by
    have hsum := (ν.toProbabilityMeasure : Measure X).rnDeriv_add_singularPart m
    rw [hac_eq] at hsum
    have huniv : ((bar_m.toProbabilityMeasure : Measure X) +
        (ν.toProbabilityMeasure : Measure X).singularPart m) univ = 1 := by
      rw [hsum]; exact measure_univ
    rw [Measure.add_apply, measure_univ] at huniv
    have hs0 : (ν.toProbabilityMeasure : Measure X).singularPart m univ = 0 := by
      have h1 : (1 : ℝ≥0∞) + (ν.toProbabilityMeasure : Measure X).singularPart m univ = 1 + 0 := by
        simpa using huniv
      exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp h1
    exact Measure.measure_univ_eq_zero.mp hs0
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  have hsum := (ν.toProbabilityMeasure : Measure X).rnDeriv_add_singularPart m
  rw [hac_eq, hsing_zero, add_zero] at hsum
  exact hsum.symm

/-- Sublevel `EVI_{2 q b}` upgrade on compact `Icc (-R) R` for `negPowerEnergy γ_R q` on `SHKMeasure`:
the compact `EVI_0` flow `F_R` automatically satisfies `EVI_{2 q b}` on `sublevel φ_R (-b)` for EVERY
`b > 0`! -/
private theorem compact_shk_flow_sublevel_evi {K : Set ℝ} [CompactSpace K]
    [GeodesicSpace (SHKMeasure K)]
    (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure] [Nonempty K]
    {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb : 0 < b)
    (hconv_hk : StronglyGeodesicallyConvex (fun μ : HKMeasure K ↦ (negPowerEnergy m q μ : EReal)) 0)
    {F : ℝ → SHKMeasure K → SHKMeasure K}
    (hF : IsEVIFlow (fun ν : SHKMeasure K ↦ (negPowerEnergy m q ν.toHKMeasure : EReal)) 0 Set.univ F)
    {ν₀ : SHKMeasure K} (hν₀ : negPowerEnergy m q ν₀.toHKMeasure ≤ -b) :
    IsEVISolutionOn (fun ν : SHKMeasure K ↦ (negPowerEnergy m q ν.toHKMeasure : EReal))
      (2 * q * b) (sublevel (fun ν : SHKMeasure K ↦ (negPowerEnergy m q ν.toHKMeasure : EReal)) (-b))
      (fun t ↦ F t ν₀) := by
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  let φ : SHKMeasure K → EReal := fun ν ↦ (negPowerEnergy m q ν.toHKMeasure : EReal)
  have hφ_eq (ν : SHKMeasure K) : φ ν =
      relaxedEnergy (negPow q) hE m ν.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hE m ν.toHKMeasure) :=
    negPowerEnergy_eq_relaxedEnergy m hq0 hq1 ν.toHKMeasure
  have hlsc_φ : LowerSemicontinuous φ := by
    simpa only [← hφ_eq] using LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE
  have hbot_φ : NeverBot φ := fun _ ↦ EReal.coe_ne_bot _
  let S_b : Set (SHKMeasure K) := sublevel φ (-b)
  have hS_b_closed : IsClosed S_b := hlsc_φ.isClosed_preimage ((-b : ℝ) : EReal)
  let ψ : SHKMeasure K → EReal := restrictTo φ S_b
  have hbot_ψ : NeverBot ψ := neverBot_restrictTo hbot_φ S_b
  have hlsc_ψ : LowerSemicontinuous ψ := lowerSemicontinuous_restrictTo hlsc_φ hS_b_closed
  have hdom_ψ : dom ψ = S_b := by
    rw [dom_restrictTo]
    ext ν; simp [dom, φ]
  have hclos_ψ : closure (dom ψ) = S_b := by rw [hdom_ψ, hS_b_closed.closure_eq]
  let G : ℝ := (m univ).toReal
  have hG : 0 < G :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero m univ_nonempty) (measure_ne_top m univ)
  let bar_m : SHKMeasure K :=
    ⟨⟨(m univ)⁻¹ • m, ⟨ENNReal.inv_mul_cancel (isOpen_univ.measure_ne_zero m univ_nonempty) (measure_ne_top m univ)⟩⟩⟩
  obtain ⟨hbar_E, hbar_le, hbar_uniq⟩ := negPowerEnergy_shk_unique_min hq0 hq1 m hG ν₀
  -- Sublevel `(2 q b)`-convexity of `ψ` via `tr_negpowers`
  have hconv_ψ : StronglyGeodesicallyConvex ψ (2 * q * b) := by
    have hlsc_hk : LowerSemicontinuous (fun μ : HKMeasure K ↦ (negPowerEnergy m q μ : EReal)) := by
      simpa only [negPowerEnergy_eq_relaxedEnergy m hq0 hq1] using
        LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE
    have hunit (ν : SHKMeasure K) : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by simp
    intro σ hσ h0 h1
    rw [hdom_ψ] at h0 h1
    obtain ⟨hb_geod, hrate⟩ := tr_negpowers SHKMeasure.metricCone SHKMeasure.sphere.baseDiamLeHalfPi
      hq0.le hlsc_hk (fun _ ↦ EReal.coe_ne_bot _) hconv_hk (fun _ ↦ EReal.coe_lt_top _)
      (fun _ ↦ EReal.coe_nonpos.mpr (negPowerEnergy_nonpos m q _))
      (fun ν ↦ by rw [radialDeriv_negPowerEnergy, hunit, EReal.toReal_coe]) hσ
    have h0' : negPowerEnergy m q (σ 0).toHKMeasure ≤ -b := EReal.coe_le_coe_iff.mp h0
    have h1' : negPowerEnergy m q (σ 1).toHKMeasure ≤ -b := EReal.coe_le_coe_iff.mp h1
    have hM : max (negPowerEnergy m q (σ 0).toHKMeasure) (negPowerEnergy m q (σ 1).toHKMeasure) ≤ -b :=
      max_le h0' h1'
    have hstay : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ S_b := fun t ht ↦ by
      have ht' := hb_geod t ht
      simp only [hunit, EReal.toReal_coe] at ht'
      exact EReal.coe_le_coe_iff.mpr (ht'.trans hM)
    have hlam_ge : 2 * q * b ≤ -(2 * q * max (negPowerEnergy m q (σ 0).toHKMeasure)
        (negPowerEnergy m q (σ 1).toHKMeasure)) := by nlinarith
    have hrate' : IsLamConvexAlong φ (2 * q * b) σ := by
      have h := hrate.mono (by simpa only [hunit, EReal.toReal_coe] using hlam_ge)
      simpa only [hunit, EReal.toReal_coe] using h
    intro s₀ hs₀ s₁ hs₁ _ _ ϑ hϑ
    have hcomb : (1 - ϑ) * s₀ + ϑ * s₁ ∈ Icc (0 : ℝ) 1 :=
      convex_Icc 0 1 hs₀ hs₁ (sub_nonneg.mpr hϑ.2) hϑ.1 (by ring)
    have hc := hrate' s₀ hs₀ s₁ hs₁ (EReal.coe_lt_top _) (EReal.coe_lt_top _) ϑ hϑ
    simpa only [ψ, restrictTo_of_mem (hstay _ hs₀), restrictTo_of_mem (hstay _ hs₁),
      restrictTo_of_mem (hstay _ hcomb)] using hc
  -- Build `AbstractHyp ψ A κ` on `A j := regularSet φ dens j ∩ S_b`
  let dens : ℕ → Set (SHKMeasure K) := fun j ↦ {z : SHKMeasure K | recoveryDensityClass m j z.toHKMeasure}
  let A : ℕ → Set (SHKMeasure K) := fun j ↦ regularSet φ dens j ∩ S_b
  obtain ⟨κ, hκ⟩ := cp_semiconc_shk_indexed m
  have hconv_φ0 : WeaklyGeodesicallyConvex φ 0 := by
    have hsl : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq0 hq1
    have htr := tr_global_relaxedEnergy_finite m hE
      (by rw [hsl]; exact EReal.zero_ne_top)
      (by simpa only [← negPowerEnergy_eq_relaxedEnergy m hq0 hq1] using hconv_hk)
    have hzero : (0 : ℝ) - 2 * (slopeInf (negPow q)).toReal = 0 := by
      rw [hsl]; simp
    rw [hzero] at htr
    exact prelim_rem_convexity_i_strong_weak (by simpa only [← hφ_eq] using htr : StronglyGeodesicallyConvex φ 0)
  have hconv_rel0 : WeaklyGeodesicallyConvex (fun z : SHKMeasure K ↦
      relaxedEnergy (negPow q) hE m z.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) 0 := by
    simpa only [← hφ_eq] using hconv_φ0
  obtain ⟨hmono_reg, hA2_reg, _⟩ := cp_invariance_shk m hE hconv_rel0
  have hA2_φ : RegularSetA2 φ dens := by simpa only [← hφ_eq] using hA2_reg
  have hmono_φ : Monotone (regularSet φ dens) := by simpa only [← hφ_eq] using hmono_reg
  have hslope_le : ∀ z ∈ S_b, metricSlope ψ z ≤ metricSlope φ z := by
    intro z hz
    rw [metricSlope_eq_of_mem_dom (hdom_ψ ▸ hz), metricSlope_eq_of_mem_dom (φ := φ) (EReal.coe_lt_top _)]
    by_cases hbot_f : (𝓝[≠] z) = ⊥
    · simp [hbot_f]
    have : (𝓝[≠] z).NeBot := Filter.neBot_iff.mpr hbot_f
    refine max_le_max le_rfl (Filter.limsup_le_limsup ?_
      (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : (0 : ℝ) < dist z y := dist_pos.mpr (Ne.symm hy)
    by_cases hyS : y ∈ S_b
    · simp only [ψ, restrictTo_of_mem hz, restrictTo_of_mem hyS]; exact le_rfl
    · have htop : ψ y = ⊤ := by simp [ψ, restrictTo, hyS]
      have hsub : ψ z - ψ y = ⊥ := by
        rw [htop]
        dsimp only [ψ]
        rw [restrictTo_of_mem hz, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      rw [hsub, max_eq_right bot_le]
      exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hpos.le) (le_max_right _ _)
  have hstep_iff : ∀ {x y : SHKMeasure K} {τ : ℝ}, 0 < τ → x ∈ S_b →
      (IsMMStep ψ τ x y ↔ IsMMStep φ τ x y) := by
    intro x y τ hτ hx
    have hφ_drop : ∀ w : SHKMeasure K, IsMMStep φ τ x w → w ∈ S_b := by
      intro w hw
      have h1 := hw x
      simp only [mmFunctional, dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero] at h1
      have hnn : (0 : EReal) ≤ ((dist x w ^ 2 / (2 * τ) : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
      have h2 : φ w ≤ φ x := by
        calc φ w = φ w + 0 := (add_zero _).symm
          _ ≤ φ w + ((dist x w ^ 2 / (2 * τ) : ℝ) : EReal) := add_le_add le_rfl hnn
          _ ≤ φ x := h1
      exact h2.trans hx
    constructor
    · intro hstep w
      have hy_mem : y ∈ S_b := by
        by_contra hnot
        have htop : ψ y = ⊤ := by simp [ψ, restrictTo, hnot]
        have hcmp := hstep x
        simp only [mmFunctional, htop, EReal.top_add_coe, ψ, restrictTo_of_mem hx,
          dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero] at hcmp
        exact (EReal.coe_lt_top _).not_ge hcmp
      by_cases hw : w ∈ S_b
      · have h1 := hstep w
        simpa only [mmFunctional, ψ, restrictTo_of_mem hy_mem, restrictTo_of_mem hw] using h1
      · have hgt : φ x < φ w := lt_of_le_of_lt hx (lt_of_not_ge hw)
        have h1 : mmFunctional φ τ x y ≤ φ x := by
          have h2 := hstep x
          simpa only [mmFunctional, ψ, restrictTo_of_mem hy_mem, restrictTo_of_mem hx,
            dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero] using h2
        have hnn : (0 : EReal) ≤ ((dist x w ^ 2 / (2 * τ) : ℝ) : EReal) :=
          EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
        calc
          mmFunctional φ τ x y ≤ φ x := h1
          _ ≤ φ w := hgt.le
          _ = φ w + 0 := (add_zero _).symm
          _ ≤ mmFunctional φ τ x w := add_le_add le_rfl hnn
    · intro hstep w
      have hy_mem := hφ_drop y hstep
      by_cases hw : w ∈ S_b
      · simpa only [mmFunctional, ψ, restrictTo_of_mem hy_mem, restrictTo_of_mem hw] using hstep w
      · simp [mmFunctional, ψ, restrictTo, hw]
  have hbar_reg : bar_m ∈ ⋃ j, A j := by
    have hbar_mem : bar_m ∈ S_b := EReal.coe_le_coe_iff.mpr (hbar_le.trans hν₀)
    have hwd : (bar_m.toProbabilityMeasure : Measure K) = m.withDensity (fun _ ↦ ENNReal.ofReal G⁻¹) := by
      ext s hs
      rw [withDensity_apply _ hs, lintegral_const, Measure.restrict_apply_univ]
      change ((m univ)⁻¹ • m) s = ENNReal.ofReal G⁻¹ * m s
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_inv_of_pos hG,
        ENNReal.ofReal_toReal (measure_ne_top m univ)]
    have hdens_bar : measureDensity bar_m.toHKMeasure m =ᵐ[m] fun _ ↦ G⁻¹ := by
      have hrn := Measure.rnDeriv_withDensity m (measurable_const : Measurable fun _ : K ↦ ENNReal.ofReal G⁻¹)
      rw [← hwd] at hrn
      filter_upwards [hrn] with x hx
      change ((bar_m.toProbabilityMeasure : Measure K).rnDeriv m x).toReal = G⁻¹
      rw [hx, ENNReal.toReal_ofReal (inv_nonneg.mpr hG.le)]
    have hbar_ac : bar_m.toHKMeasure.toFiniteMeasure.toMeasure ≪ m := by
      change (bar_m.toProbabilityMeasure : Measure K) ≪ m
      rw [hwd]
      exact withDensity_absolutelyContinuous m _
    obtain ⟨j, hj⟩ := exists_recoveryDensityClass_of_bounds m (μ := bar_m.toHKMeasure)
      hbar_ac ⟨G⁻¹, G⁻¹, inv_pos.mpr hG, le_rfl, hdens_bar.mono fun _ hx ↦ ⟨hx.ge, hx.le⟩⟩
    have hslope0 : metricSlope φ bar_m = 0 := by
      refine le_antisymm ?_ (metricSlope_nonneg φ bar_m)
      rw [metricSlope_eq_of_mem_dom (φ := φ) (EReal.coe_lt_top _), max_le_iff]
      refine ⟨le_rfl, ?_⟩
      by_cases hbot_f : (𝓝[≠] bar_m) = ⊥
      · simp [hbot_f]
      have : (𝓝[≠] bar_m).NeBot := Filter.neBot_iff.mpr hbot_f
      refine Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun _ ↦ bot_le)
        (Eventually.of_forall fun y ↦ ?_)
      have hmin_y := (negPowerEnergy_shk_unique_min hq0 hq1 m hG y).2.1
      have hbar_id : (⟨⟨(m univ)⁻¹ • m, ⟨ENNReal.inv_mul_cancel
          (fun h ↦ by simp [G, h] at hG) (measure_ne_top m univ)⟩⟩⟩ : SHKMeasure K) = bar_m := rfl
      rw [hbar_id] at hmin_y
      have hsub_le : φ bar_m - φ y ≤ 0 := by
        change (negPowerEnergy m q bar_m.toHKMeasure : EReal) - (negPowerEnergy m q y.toHKMeasure : EReal) ≤ 0
        rw [← EReal.coe_sub, EReal.coe_nonpos]
        linarith
      rw [max_eq_right hsub_le, EReal.zero_div]
    refine mem_iUnion.mpr ⟨j, ⟨hj, ?_⟩, hbar_mem⟩
    change metricSlope φ bar_m ≤ (((j : ℝ) + 2 : ℝ) : EReal)
    rw [hslope0]
    exact EReal.coe_nonneg.mpr (by positivity)
  -- Verify `(A3)` on `S_b` via strict-energy convex mixture toward `bar_m` + `cp_recovery_shk`
  have hA3 : ∀ x ∈ dom ψ, ∃ xs : ℕ → SHKMeasure K, (∀ n, xs n ∈ ⋃ j, A j) ∧
      Tendsto xs atTop (𝓝 x) ∧ Tendsto (fun n ↦ ψ (xs n)) atTop (𝓝 (ψ x)) := by
    intro x hx
    rw [hdom_ψ] at hx
    by_cases hxeq : x = bar_m
    · subst hxeq
      exact ⟨fun _ ↦ bar_m, fun _ ↦ hbar_reg, tendsto_const_nhds, tendsto_const_nhds⟩
    · -- Mix `x_ε = (1 - ε) x + ε bar_m` which has STRICT energy `< -b`!
      have hstrict_x : negPowerEnergy m q bar_m.toHKMeasure < negPowerEnergy m q x.toHKMeasure :=
        lt_of_le_of_ne (negPowerEnergy_shk_unique_min hq0 hq1 m hG x).2.1 fun heq ↦
          hxeq ((negPowerEnergy_shk_unique_min hq0 hq1 m hG x).2.2 heq.symm)
      have hmix : ∀ k : ℕ, ∃ z : SHKMeasure K, z ∈ ⋃ j, A j ∧
          dist z x < 1 / ((k : ℝ) + 1) ∧
          |(negPowerEnergy m q z.toHKMeasure) - (negPowerEnergy m q x.toHKMeasure)| < 1 / ((k : ℝ) + 1) := by
        intro k
        -- Pick `ε ∈ (0, 1)` small enough so `x_ε` is close to `x` in `SHK` and in energy
        let mix (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : SHKMeasure K :=
          ⟨⟨Real.toNNReal (1 - ε) • (x.toProbabilityMeasure : Measure K) +
            Real.toNNReal ε • (bar_m.toProbabilityMeasure : Measure K), ⟨by
              rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
                ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
                measure_univ, measure_univ, mul_one, mul_one,
                ← ENNReal.coe_add, ← Real.toNNReal_add (sub_nonneg.mpr hε1) hε0,
                sub_add_cancel, Real.toNNReal_one, ENNReal.coe_one]⟩⟩⟩
        have hmix_E : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
            negPowerEnergy m q (mix ε hε0.le hε1.le).toHKMeasure ≤
              (1 - ε) * negPowerEnergy m q x.toHKMeasure + ε * negPowerEnergy m q bar_m.toHKMeasure := by
          intro ε hε0 hε1
          have : IsFiniteMeasure (Real.toNNReal (1 - ε) • (x.toProbabilityMeasure : Measure K)) :=
            ⟨by rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
                exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
          have hadd := toReal_rnDeriv_add_smul m
            (Real.toNNReal (1 - ε) • (x.toProbabilityMeasure : Measure K))
            (bar_m.toProbabilityMeasure : Measure K) (Real.toNNReal ε)
          have hs1 := Measure.rnDeriv_smul_left (x.toProbabilityMeasure : Measure K) m
            (Real.toNNReal (1 - ε))
          have hdens_mix : ∀ᵐ y ∂m, measureDensity (mix ε hε0.le hε1.le).toHKMeasure m y =
              (1 - ε) * measureDensity x.toHKMeasure m y + ε * measureDensity bar_m.toHKMeasure m y := by
            filter_upwards [hadd, hs1] with y hy h1
            change ((Real.toNNReal (1 - ε) • (x.toProbabilityMeasure : Measure K) +
              Real.toNNReal ε • (bar_m.toProbabilityMeasure : Measure K)).rnDeriv m y).toReal = _
            rw [hy, h1, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
              ENNReal.coe_toReal, Real.coe_toNNReal _ (sub_nonneg.mpr hε1.le), Real.coe_toNNReal _ hε0.le]
            rfl
          have hconv_rpow : ConvexOn ℝ (Ici (0 : ℝ)) (negPow q) := hE.convexOn
          have hpt : ∀ᵐ y ∂m,
              (1 - ε) * measureDensity x.toHKMeasure m y ^ q + ε * measureDensity bar_m.toHKMeasure m y ^ q ≤
                measureDensity (mix ε hε0.le hε1.le).toHKMeasure m y ^ q := by
            filter_upwards [hdens_mix] with y hy
            have hc := hconv_rpow.2 (measureDensity_nonneg x.toHKMeasure m y)
              (measureDensity_nonneg bar_m.toHKMeasure m y) (sub_nonneg.mpr hε1.le) hε0.le (by ring)
            simp only [smul_eq_mul, negPow] at hc
            rw [hy]
            linarith
          have hint_l : Integrable (fun y ↦ (1 - ε) * measureDensity x.toHKMeasure m y ^ q +
              ε * measureDensity bar_m.toHKMeasure m y ^ q) m :=
            ((integrable_negPowerMoment m hq0 hq1 x.toHKMeasure).const_mul (1 - ε)).add
              ((integrable_negPowerMoment m hq0 hq1 bar_m.toHKMeasure).const_mul ε)
          have hint_m := integral_mono_ae hint_l
            (integrable_negPowerMoment m hq0 hq1 (mix ε hε0.le hε1.le).toHKMeasure) hpt
          rw [integral_add ((integrable_negPowerMoment m hq0 hq1 x.toHKMeasure).const_mul (1 - ε))
              ((integrable_negPowerMoment m hq0 hq1 bar_m.toHKMeasure).const_mul ε),
            integral_const_mul, integral_const_mul] at hint_m
          unfold negPowerEnergy
          linarith
        have hmix_dist : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
            dist (mix ε hε0.le hε1.le) x ≤ Real.pi / 2 * Real.sqrt (2 * ε) := by
          intro ε hε0 hε1
          have hhk_sq : hkDistance (mix ε hε0.le hε1.le).toHKMeasure x.toHKMeasure ^ 2 ≤ 2 * ε := by
            let a_meas : FiniteMeasure K := Real.toNNReal (1 - ε) • x.toHKMeasure.toFiniteMeasure
            let b1 : FiniteMeasure K := Real.toNNReal ε • bar_m.toHKMeasure.toFiniteMeasure
            let b2 : FiniteMeasure K := Real.toNNReal ε • x.toHKMeasure.toFiniteMeasure
            have hadd := hkDistance_sq_add_le ⟨a_meas⟩ ⟨a_meas⟩ ⟨b1⟩ ⟨b2⟩
            rw [hkDistance_self, zero_pow two_ne_zero, zero_add] at hadd
            have hl : (⟨a_meas + b1⟩ : HKMeasure K) = (mix ε hε0.le hε1.le).toHKMeasure := by
              apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
              rfl
            have hr : (⟨a_meas + b2⟩ : HKMeasure K) = x.toHKMeasure := by
              apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
              change Real.toNNReal (1 - ε) • (x.toProbabilityMeasure : Measure K) +
                Real.toNNReal ε • (x.toProbabilityMeasure : Measure K) = (x.toProbabilityMeasure : Measure K)
              rw [← add_smul, ← Real.toNNReal_add (sub_nonneg.mpr hε1.le) hε0.le,
                sub_add_cancel, Real.toNNReal_one, one_smul]
            rw [hl, hr] at hadd
            have hbm := hkDistance_sq_le_mass_add ⟨b1⟩ ⟨b2⟩
            have hm1 : ((b1 : Measure K) univ).toReal = ε := by
              change ((Real.toNNReal ε • (bar_m.toProbabilityMeasure : Measure K)) univ).toReal = ε
              rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one,
                ENNReal.coe_toReal, Real.coe_toNNReal _ hε0.le]
            have hm2 : ((b2 : Measure K) univ).toReal = ε := by
              change ((Real.toNNReal ε • (x.toProbabilityMeasure : Measure K)) univ).toReal = ε
              rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one,
                ENNReal.coe_toReal, Real.coe_toNNReal _ hε0.le]
            change hkDistance ⟨b1⟩ ⟨b2⟩ ^ 2 ≤ ((b1 : Measure K) univ).toReal + ((b2 : Measure K) univ).toReal at hbm
            rw [hm1, hm2] at hbm
            linarith
          have hshk : dist (mix ε hε0.le hε1.le) x ≤
              Real.pi / 2 * hkDistance (mix ε hε0.le hε1.le).toHKMeasure x.toHKMeasure :=
            (SHKMeasure.sphere.dist_le_mul_dist_toM (mix ε hε0.le hε1.le) x).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left Real.pi_pos.le two_pos
                  (by nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]))
                (hkDistance_nonneg _ _))
          have hsq := Real.sqrt_le_sqrt hhk_sq
          rw [Real.sqrt_sq (hkDistance_nonneg _ _)] at hsq
          exact hshk.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        -- Choose `ε ∈ (0, 1)` small enough so `x_ε` is close to `x` in distance AND energy (by l.s.c.!)
        let δ_k : ℝ := 1 / (2 * ((k : ℝ) + 1))
        have hδk_pos : 0 < δ_k := by positivity
        have hlsc_nhds := hlsc_φ x (((negPowerEnergy m q x.toHKMeasure - δ_k : ℝ) : EReal))
          (EReal.coe_lt_coe_iff.mpr (by linarith))
        obtain ⟨r_lsc, hr_lsc_pos, hr_lsc⟩ := Metric.eventually_nhds_iff.mp hlsc_nhds
        let ε : ℝ := min (1 / 2)
          (min (δ_k / (1 + |negPowerEnergy m q x.toHKMeasure - negPowerEnergy m q bar_m.toHKMeasure|))
            ((min δ_k (r_lsc / 2)) ^ 2 / (2 * (Real.pi / 2) ^ 2 + 1)))
        have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
        have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let x_ε : SHKMeasure K := mix ε hε0.le hε1.le
        have hdx : dist x_ε x < min δ_k (r_lsc / 2) := by
          have h1 : ε ≤ (min δ_k (r_lsc / 2)) ^ 2 / (2 * (Real.pi / 2) ^ 2 + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h2 : (Real.pi / 2) ^ 2 * (2 * ε) < (min δ_k (r_lsc / 2)) ^ 2 := by
            have h3 := (le_div_iff₀ (by positivity : 0 < 2 * (Real.pi / 2) ^ 2 + 1)).mp h1
            have h4 : 0 < (min δ_k (r_lsc / 2)) ^ 2 := sq_pos_of_pos (lt_min hδk_pos (half_pos hr_lsc_pos))
            nlinarith
          have h3 := Real.sqrt_lt_sqrt (by positivity) h2
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (le_of_lt (lt_min hδk_pos (half_pos hr_lsc_pos)))] at h3
          exact (hmix_dist ε hε0 hε1).trans_lt h3
        have hE_hi : negPowerEnergy m q x_ε.toHKMeasure < -b := by
          have h1 := hmix_E ε hε0 hε1
          have hx_le : negPowerEnergy m q x.toHKMeasure ≤ -b := EReal.coe_le_coe_iff.mp hx
          nlinarith
        have hE_lo : negPowerEnergy m q x.toHKMeasure - δ_k < negPowerEnergy m q x_ε.toHKMeasure := by
          have hmem := hr_lsc (hdx.trans_le ((min_le_right _ _).trans (by linarith)))
          exact EReal.coe_lt_coe_iff.mp hmem
        have hE_diff : |negPowerEnergy m q x_ε.toHKMeasure - negPowerEnergy m q x.toHKMeasure| < δ_k := by
          have h1 := hmix_E ε hε0 hε1
          have hup : negPowerEnergy m q x_ε.toHKMeasure ≤ negPowerEnergy m q x.toHKMeasure := by
            nlinarith
          rw [abs_lt]
          exact ⟨by linarith, by linarith⟩
        -- Approximate `x_ε` by `cp_recovery_shk`!
        obtain ⟨zs, hzs_reg, hzs_lim, hzs_E⟩ := cp_recovery_shk m hE x_ε
        have hzs_E_real : Tendsto (fun n : ℕ ↦ negPowerEnergy m q (zs n).toHKMeasure) atTop
            (𝓝 (negPowerEnergy m q x_ε.toHKMeasure)) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((negPowerEnergy m q (zs n).toHKMeasure : ℝ) : EReal)) atTop
              (𝓝 ((negPowerEnergy m q x_ε.toHKMeasure : ℝ) : EReal)) := by
            simpa only [← negPowerEnergy_eq_relaxedEnergy m hq0 hq1] using hzs_E
          simpa only [Function.comp_def, EReal.toReal_coe] using
            (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp h1
        have hgap_b : 0 < -b - negPowerEnergy m q x_ε.toHKMeasure := by linarith
        obtain ⟨n, ⟨hn_d, hn_E⟩, hn_b⟩ :=
          (((Metric.tendsto_nhds.mp hzs_lim δ_k hδk_pos).and
            (Metric.tendsto_nhds.mp hzs_E_real δ_k hδk_pos)).and
            (hzs_E_real.eventually (gt_mem_nhds (show negPowerEnergy m q x_ε.toHKMeasure < -b from hE_hi)))).exists
        refine ⟨zs n, ?_, ?_, ?_⟩
        · obtain ⟨⟨j₀, hj₀⟩, hslope_lt⟩ := hzs_reg n
          have hslope_lt' : metricSlope φ (zs n) < ⊤ := by
            simpa only [← hφ_eq] using hslope_lt
          let j' : ℕ := max j₀ ⌈(metricSlope φ (zs n)).toReal⌉₊
          refine mem_iUnion.mpr ⟨j', ⟨recoveryDensityClass_mono m (le_max_left j₀ _) hj₀, ?_⟩,
            EReal.coe_le_coe_iff.mpr hn_b.le⟩
          change metricSlope φ (zs n) ≤ (((j' : ℝ) + 2 : ℝ) : EReal)
          rw [← EReal.coe_toReal hslope_lt'.ne
            (ne_bot_of_le_ne_bot EReal.zero_ne_bot (metricSlope_nonneg φ (zs n)))]
          exact EReal.coe_le_coe_iff.mpr ((Nat.le_ceil _).trans (by
            have hle_j : (⌈(metricSlope φ (zs n)).toReal⌉₊ : ℝ) ≤ (j' : ℝ) := by
              exact_mod_cast le_max_right j₀ _
            linarith))
        · have hd1 : dist x_ε x < δ_k := hdx.trans_le (min_le_left _ _)
          have htri := dist_triangle (zs n) x_ε x
          have h2δ : 2 * δ_k = 1 / ((k : ℝ) + 1) := by dsimp only [δ_k]; field_simp
          linarith
        · rw [Real.dist_eq] at hn_E
          have h2δ : 2 * δ_k = 1 / ((k : ℝ) + 1) := by dsimp only [δ_k]; field_simp
          have htri := abs_add_le (negPowerEnergy m q (zs n).toHKMeasure - negPowerEnergy m q x_ε.toHKMeasure)
            (negPowerEnergy m q x_ε.toHKMeasure - negPowerEnergy m q x.toHKMeasure)
          rw [sub_add_sub_cancel] at htri
          linarith
      choose zs hzs_A hzs_d hzs_E using hmix
      refine ⟨zs, hzs_A, ?_, ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
        exact ⟨N₀, fun k hk ↦ (hzs_d k).trans (hN₀ k hk)⟩
      · have hreal : Tendsto (fun k : ℕ ↦ negPowerEnergy m q (zs k).toHKMeasure) atTop
            (𝓝 (negPowerEnergy m q x.toHKMeasure)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hzs_E k).trans (hN₀ k hk)⟩
        have heq_ψ : (fun k : ℕ ↦ ψ (zs k)) = fun k : ℕ ↦ (negPowerEnergy m q (zs k).toHKMeasure : EReal) := by
          ext k
          obtain ⟨j, hj⟩ := mem_iUnion.mp (hzs_A k)
          simp [ψ, restrictTo_of_mem hj.2, φ]
        rw [heq_ψ]
        dsimp only [ψ]
        rw [restrictTo_of_mem hx]
        exact (continuous_coe_real_ereal.tendsto _).comp hreal
  have hAbs : AbstractHyp ψ A κ := {
    mono := fun i j hij _ hx ↦ ⟨hmono_φ hij hx.1, hx.2⟩
    subset_dom := fun _ _ hx ↦ hdom_ψ ▸ hx.2
    slope_fin := fun _ x hx ↦ (hslope_le x hx.2).trans_lt (cp_invariance_slope_fin hx.1)
    A1 := fun j ↦ (((hκ j).2 φ).mono (fun _ hx ↦ hx.1)).toDerivGeomHyp
    A2 := by
      intro x₀ hx₀ T hT
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx₀
      obtain ⟨j, τs, hτs, hinv⟩ := hA2_φ x₀ (mem_iUnion.mpr ⟨j₀, hj₀.1⟩) T hT
      refine ⟨j, τs, hτs, fun τ hτ hτle U hU0 n hn hsteps ↦ ?_⟩
      have hsteps_φ : ∀ k < n, IsMMStep φ τ (U k) (U (k + 1)) ∧ U (k + 1) ∈ S_b := by
        have hind : ∀ m ≤ n, U m ∈ S_b ∧ (∀ k < m, IsMMStep φ τ (U k) (U (k + 1))) := by
          intro m
          induction m with
          | zero => intro _; exact ⟨hU0 ▸ hj₀.2, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
          | succ k ih =>
            intro hk
            obtain ⟨hk_mem, hk_st⟩ := ih (Nat.le_of_succ_le hk)
            have hst_k : IsMMStep φ τ (U k) (U (k + 1)) :=
              (hstep_iff hτ hk_mem).mp (hsteps k hk)
            have hmem_succ : U (k + 1) ∈ S_b := by
              have h1 := hst_k (U k)
              simp only [mmFunctional, dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero] at h1
              have hnn : (0 : EReal) ≤ ((dist (U k) (U (k + 1)) ^ 2 / (2 * τ) : ℝ) : EReal) :=
                EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
              have hle_succ : φ (U (k + 1)) ≤ φ (U (k + 1)) + ((dist (U k) (U (k + 1)) ^ 2 / (2 * τ) : ℝ) : EReal) := by
                conv_lhs => rw [← add_zero (φ (U (k + 1)))]
                exact add_le_add le_rfl hnn
              exact (hle_succ.trans h1).trans hk_mem
            exact ⟨hmem_succ, fun i hi ↦ by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
              · exact hk_st i hi'
              · exact hst_k⟩
        intro k hk
        exact ⟨(hind n le_rfl).2 k hk, (hind (k + 1) hk).1⟩
      obtain ⟨hreg_n, hnext_n⟩ := hinv τ hτ hτle U hU0 n hn (fun k hk ↦ (hsteps_φ k hk).1)
      have hmem_n : U n ∈ S_b := by
        cases n with
        | zero => exact hU0 ▸ hj₀.2
        | succ k => exact (hsteps_φ k (Nat.lt_succ_self k)).2
      refine ⟨⟨hreg_n, hmem_n⟩, fun hlt ↦ ?_⟩
      obtain ⟨V, hV⟩ := hnext_n hlt
      exact ⟨V, (hstep_iff hτ hmem_n).mpr hV⟩
    A3 := hA3
  }
  -- `cp_abstract'` yields the `EVI_{2 q b}` flow `F_b` on `S_b`; uniqueness at `lam = 0` identifies `F_b = F`!
  obtain ⟨F_b, hF_b, _, _⟩ := cp_abstract' hbot_ψ hlsc_ψ (prelim_rem_convexity_i_strong_weak hconv_ψ) hAbs
  rw [hclos_ψ] at hF_b
  have hν₀_mem : ν₀ ∈ S_b := EReal.coe_le_coe_iff.mpr hν₀
  have hF_stays : ∀ t : ℝ, 0 < t → F t ν₀ ∈ S_b := fun t ht ↦ by
    have hle := (hF.solution ν₀ (mem_univ ν₀)).energy_le_initial hbot_φ hlsc_φ
      (hF.startsAt ν₀ (mem_univ ν₀)) (EReal.coe_lt_top _) ht
    simp only [φ, EReal.toReal_coe] at hle
    exact EReal.coe_le_coe_iff.mpr (hle.trans hν₀)
  have hF_sol_ψ0 : IsEVISolution ψ 0 (fun t ↦ F t ν₀) :=
    (isEVISolution_restrictTo_iff φ S_b 0 (fun t ↦ F t ν₀)).mpr
      ⟨(hF.solution ν₀ (mem_univ ν₀)).mono_set (fun _ hw ↦ hw.2), hF_stays⟩
  have hFb_sol_ψ0 : IsEVISolution ψ 0 (fun t ↦ F_b t ν₀) :=
    (hF_b.solution ν₀ hν₀_mem).mono_lam (by positivity)
  have heq_pos : ∀ t : ℝ, 0 < t → F t ν₀ = F_b t ν₀ := fun t ht ↦
    evi_unique hF_sol_ψ0 hFb_sol_ψ0 (hF.startsAt ν₀ (mem_univ ν₀)) (hF_b.startsAt ν₀ hν₀_mem) ht
  have hsol_ψ : IsEVISolution ψ (2 * q * b) (fun t ↦ F t ν₀) :=
    (hF_b.solution ν₀ hν₀_mem).congr heq_pos
  have hres := ((isEVISolution_restrictTo_iff φ S_b (2 * q * b) (fun t ↦ F t ν₀)).mp hsol_ψ).1
  simpa only [inter_eq_left.mpr (show S_b ⊆ dom φ by intro ν _; exact EReal.coe_lt_top _)] using hres

/-- Helper extracting sublevel `EVI_{2 q b}`, exponential contraction, and global convergence
to `bar γ` for a global `EVI_0` flow `S` approximated by compact-interval flows `F R`. -/
private theorem shk_global_flow_sublevel_and_asymptotic
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0)
    (hG : 0 < (γ univ).toReal)
    (F : (R : ℝ) → ℝ → SHKMeasure (Icc (-R) R) → SHKMeasure (Icc (-R) R))
    (hF_mm : ∀ R : ℝ, ∀ hR : 0 < R,
      haveI := (weightedNegPower_interval_properties hq0 hq1 hR γ hconv).1
      FiniteEnergyMMFlow (fun ν : SHKMeasure (Icc (-R) R) ↦
        (negPowerEnergy (γ.comap Subtype.val) q ν.toHKMeasure : EReal)) 0 (F R))
    (S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ)
    (hS : IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 γ) 0 Set.univ S)
    (hcontr : ∀ ν₀ η₀ : SHKMeasure ℝ, ∀ t : ℝ, 0 ≤ t → dist (S t ν₀) (S t η₀) ≤ dist ν₀ η₀)
    (hS_amb_flow : ∀ R : ℝ, 0 < R →
      IsEVIFlow (restrictTo (weightedNegPowerEnergySHK hq0 hq1 γ)
        (shkExhaustionXR (fun x : ℝ ↦ |x|) R)) 0
        (shkExhaustionXR (fun x : ℝ ↦ |x|) R)
        (extendFlow (SHKMeasure.extend (s := Icc (-R) R)) (F R)))
    (hP_dist_sq : ∀ R : ℝ, 0 ≤ R → ∀ ν : SHKMeasure ℝ,
      dist (shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν) ν ^ 2 ≤
        (Real.pi / 2) ^ 2 *
          (((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal + (γ (Icc (-R) R)ᶜ).toReal))
    (hP_energy : ∀ R : ℝ, 0 ≤ R → ∀ ν : SHKMeasure ℝ,
      weightedNegPowerEnergySHK hq0 hq1 γ (shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν) ≤
        weightedNegPowerEnergySHK hq0 hq1 γ ν +
          ((max 1 ((γ univ).toReal ^ (1 - q)) *
            (((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal +
              (γ (Icc (-R) R)ᶜ).toReal) : ℝ) : EReal))
    (hconv_all_R : ∀ ν₀ : SHKMeasure ℝ, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η →
      ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
        dist (extendFlow (SHKMeasure.extend (s := Icc (-R) R)) (F R) t
          (shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν₀)) (S t ν₀) ≤ η)
    (hbar_stat : ∀ t : ℝ, 0 ≤ t → S t (normalizedRefSHK γ hG) = normalizedRefSHK γ hG)
    (henergy_decay : ∀ ν₀ : SHKMeasure ℝ, ∀ t : ℝ, 0 < t →
      negPowerEnergy γ q (S t ν₀).toHKMeasure ≤ -((γ univ).toReal ^ (1 - q)) + Real.pi ^ 2 / (8 * t)) :
    let φ : SHKMeasure ℝ → EReal := weightedNegPowerEnergySHK hq0 hq1 γ
    let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
    let G : ℝ := (γ univ).toReal
    (∀ {b : ℝ}, 0 < b → ∀ ν₀ : SHKMeasure ℝ, negPowerEnergy γ q ν₀.toHKMeasure ≤ -b →
      IsEVISolutionOn φ (2 * q * b) (sublevel φ (-b)) (fun t ↦ S t ν₀)) ∧
    (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
      negPowerEnergy γ q ν.toHKMeasure ≤ -b → negPowerEnergy γ q η.toHKMeasure ≤ -b →
      ∀ t : ℝ, 0 ≤ t → dist (S t ν) (S t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < G ^ (1 - q) →
      let t_ε : ℝ := Real.pi ^ 2 / (8 * ε)
      let b_ε : ℝ := G ^ (1 - q) - ε
      ∀ ν₀ η₀ : SHKMeasure ℝ, ∀ t : ℝ, t_ε ≤ t →
        dist (S t ν₀) (S t η₀) ≤ Real.exp (-(2 * q * b_ε) * (t - t_ε)) * dist (S t_ε ν₀) (S t_ε η₀) ∧
        dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(2 * q * b_ε) * (t - t_ε))) ∧
    (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S t ν₀) atTop (𝓝 barγ)) := by
  intro φ barγ G
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hφ_eq (ν : SHKMeasure ℝ) : φ ν = (negPowerEnergy γ q ν.toHKMeasure : EReal) :=
    (negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 ν.toHKMeasure).symm
  have hbot : NeverBot φ := fun ν ↦ by rw [hφ_eq]; exact EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous φ := weightedNegPowerEnergySHK_lsc hq0 hq1 γ
  have hdom_univ : dom φ = Set.univ := by
    ext ν; simp only [dom, mem_ofPred_eq, mem_univ, iff_true, hφ_eq]; exact EReal.coe_lt_top _
  let XR_real (R : ℝ) : Set (SHKMeasure ℝ) := shkExhaustionXR (fun x : ℝ ↦ |x|) R
  let S_amb (R : ℝ) : ℝ → SHKMeasure ℝ → SHKMeasure ℝ :=
    extendFlow (SHKMeasure.extend (s := Icc (-R) R)) (F R)
  let P_real (R : ℝ) (ν : SHKMeasure ℝ) : SHKMeasure ℝ :=
    shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν
  let tail_real (R : ℝ) (ν : SHKMeasure ℝ) : ℝ :=
    ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal + (γ (Icc (-R) R)ᶜ).toReal
  let K_shk : ℝ := max 1 (G ^ (1 - q))
  have hK_eq (R : ℝ) : hkExhaustionSet (fun x : ℝ ↦ |x|) R = Icc (-R) R := by
    ext x; simp [hkExhaustionSet, abs_le]
  have hsub_evi : ∀ {b : ℝ}, 0 < b → ∀ ν₀ : SHKMeasure ℝ,
      negPowerEnergy γ q ν₀.toHKMeasure ≤ -b →
      IsEVISolutionOn φ (2 * q * b) (sublevel φ (-b)) (fun t ↦ S t ν₀) := by
    intro b hb ν₀ hν₀_b
    have hsol0 := hS.solution ν₀ (mem_univ ν₀)
    refine ⟨hsol0.mem_dom, hsol0.continuousOn, hsol0.intervalIntegrable, ?_, fun _ _ ↦ hdom_univ ▸ mem_univ _⟩
    have hstrict_evi : ∀ (ν₁ w₁ : SHKMeasure ℝ),
        negPowerEnergy γ q ν₁.toHKMeasure < -b → negPowerEnergy γ q w₁.toHKMeasure < -b →
        ∀ s t : ℝ, 0 < s → s < t → EVIInequality φ (2 * q * b) (fun r ↦ S r ν₁) w₁ s t := by
      intro ν₁ w₁ hν₁_lt hw₁_lt s t hs hst
      have htend_E (z : SHKMeasure ℝ) :
          Tendsto (fun R : ℝ ↦ (φ (P_real R z)).toReal) atTop (𝓝 (φ z).toReal) := by
        have htail_z : Tendsto (fun R : ℝ ↦ tail_real R z) atTop (𝓝 0) := by
          have h1 := tendsto_Icc_compl_zero (z.toProbabilityMeasure : Measure ℝ)
          have h2 := tendsto_Icc_compl_zero γ
          simpa using h1.add h2
        have hP_z : Tendsto (fun R : ℝ ↦ P_real R z) atTop (𝓝 z) :=
          tendsto_of_dist_le_abs_mul_sqrt htail_z fun R (hR : 0 ≤ R) ↦
            dist_le_abs_mul_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hP_dist_sq R hR z)
        rw [tendsto_order]
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · have ha' : ((a : ℝ) : EReal) < φ z := by
            rw [hφ_eq, EReal.toReal_coe] at ha
            rw [hφ_eq]
            exact EReal.coe_lt_coe_iff.mpr ha
          filter_upwards [hP_z.eventually (hlsc z (a : EReal) ha')] with R hR
          change ((a : ℝ) : EReal) < φ (P_real R z) at hR
          rw [hφ_eq] at hR
          simpa [hφ_eq] using EReal.coe_lt_coe_iff.mp hR
        · have hup : Tendsto (fun R : ℝ ↦ (φ z).toReal + K_shk * tail_real R z) atTop
              (𝓝 ((φ z).toReal + K_shk * 0)) := (htail_z.const_mul K_shk).const_add _
          rw [mul_zero, add_zero] at hup
          filter_upwards [hup.eventually (gt_mem_nhds ha), eventually_ge_atTop (0 : ℝ)] with R hR1 hR2
          exact lt_of_le_of_lt (toReal_le_of_le_add_coe hbot (hdom_univ ▸ mem_univ z)
            (hP_energy R hR2 z)).2 hR1
      have hP_lim (z : SHKMeasure ℝ) : Tendsto (fun R : ℝ ↦ P_real R z) atTop (𝓝 z) := by
        have htail_z : Tendsto (fun R : ℝ ↦ tail_real R z) atTop (𝓝 0) := by
          have h1 := tendsto_Icc_compl_zero (z.toProbabilityMeasure : Measure ℝ)
          have h2 := tendsto_Icc_compl_zero γ
          simpa using h1.add h2
        exact tendsto_of_dist_le_abs_mul_sqrt htail_z fun R (hR : 0 ≤ R) ↦
          dist_le_abs_mul_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hP_dist_sq R hR z)
      have hE_ev_ν₁ : ∀ᶠ R in atTop, negPowerEnergy γ q (P_real R ν₁).toHKMeasure ≤ -b := by
        filter_upwards [(htend_E ν₁).eventually (gt_mem_nhds (by simpa [hφ_eq] using hν₁_lt))] with R hR
        simpa [hφ_eq] using hR.le
      have hE_ev_w₁ : ∀ᶠ R in atTop, negPowerEnergy γ q (P_real R w₁).toHKMeasure ≤ -b := by
        filter_upwards [(htend_E w₁).eventually (gt_mem_nhds (by simpa [hφ_eq] using hw₁_lt))] with R hR
        simpa [hφ_eq] using hR.le
      have ht0 : 0 < t := hs.trans hst
      have hex_Rk : ∀ k : ℕ, ∃ R : ℝ, 1 ≤ R ∧
          negPowerEnergy γ q (P_real R ν₁).toHKMeasure ≤ -b ∧
          negPowerEnergy γ q (P_real R w₁).toHKMeasure ≤ -b ∧
          dist (P_real R w₁) w₁ < 1 / ((k : ℝ) + 1) ∧
          |(φ (P_real R w₁)).toReal - (φ w₁).toReal| < 1 / ((k : ℝ) + 1) ∧
          ∀ r ∈ Icc (0 : ℝ) t, dist (S_amb R r (P_real R ν₁)) (S r ν₁) ≤ 1 / ((k : ℝ) + 1) := by
        intro k
        obtain ⟨Rs, hRs⟩ := hconv_all_R ν₁ t ht0 (1 / ((k : ℝ) + 1)) (by positivity)
        have hdist_w := (Metric.tendsto_nhds.mp (hP_lim w₁)) (1 / ((k : ℝ) + 1)) (by positivity)
        have hE_w := (Metric.tendsto_nhds.mp (htend_E w₁)) (1 / ((k : ℝ) + 1)) (by positivity)
        obtain ⟨R, h1, h2, h3, h4, h5⟩ :=
          ((eventually_ge_atTop (max 1 Rs)).and
            (hE_ev_ν₁.and (hE_ev_w₁.and (hdist_w.and hE_w)))).exists
        exact ⟨R, (le_max_left 1 Rs).trans h1, h2, h3, h4, by simpa [Real.dist_eq] using h5,
          hRs R ((le_max_right 1 Rs).trans h1)⟩
      choose Rk hRk1 hRk_ν hRk_w hRk_dw hRk_Ew hRk_unif using hex_Rk
      have hevi_k (k : ℕ) : EVIInequality φ (2 * q * b)
          (fun r ↦ S_amb (Rk k) r (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) s t := by
        have hRk_pos : 0 < Rk k := zero_lt_one.trans_le (hRk1 k)
        obtain ⟨hfin_R, hopen_R, hext_R, hconv_R⟩ := weightedNegPower_interval_properties hq0 hq1 hRk_pos γ hconv
        have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-(Rk k)) (Rk k) → ℝ)) := hfin_R
        have : (γ.comap (Subtype.val : Icc (-(Rk k)) (Rk k) → ℝ)).IsOpenPosMeasure := hopen_R
        have : Nonempty (Icc (-(Rk k)) (Rk k)) := ⟨⟨0, by linarith, by linarith⟩⟩
        have : GeodesicSpace (SHKMeasure (Icc (-(Rk k)) (Rk k))) :=
          shk_geodesicSpace_closed_convex isClosed_Icc (convex_Icc (-(Rk k)) (Rk k))
        have hν_rng : P_real (Rk k) ν₁ ∈ range (SHKMeasure.extend (s := Icc (-(Rk k)) (Rk k))) := by
          rw [SHKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq]
          exact shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hRk_pos.le]) ν₁
        have hw_rng : P_real (Rk k) w₁ ∈ range (SHKMeasure.extend (s := Icc (-(Rk k)) (Rk k))) := by
          rw [SHKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq]
          exact shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hRk_pos.le]) w₁
        obtain ⟨η_ν, hην⟩ := hν_rng
        obtain ⟨η_w, hηw⟩ := hw_rng
        have hην_b : negPowerEnergy (γ.comap Subtype.val) q η_ν.toHKMeasure ≤ -b := by
          rw [← hext_R η_ν.toHKMeasure]
          change negPowerEnergy γ q η_ν.extend.toHKMeasure ≤ -b
          rw [hην]; exact hRk_ν k
        have hηw_b : negPowerEnergy (γ.comap Subtype.val) q η_w.toHKMeasure ≤ -b := by
          rw [← hext_R η_w.toHKMeasure]
          change negPowerEnergy γ q η_w.extend.toHKMeasure ≤ -b
          rw [hηw]; exact hRk_w k
        have hsub_K := compact_shk_flow_sublevel_evi (γ.comap Subtype.val) hq0 hq1 hb
          (hconv_R hfin_R).1 (hF_mm (Rk k) hRk_pos).flow hην_b
        have hevi_K := hsub_K.evi η_w (EReal.coe_le_coe_iff.mpr hηw_b) s t hs hst
        have hisom := SHKMeasure.isometry_extend (X := ℝ) (s := Icc (-(Rk k)) (Rk k)) isClosed_Icc.measurableSet
        have hcurv_eq : ∀ r : ℝ, S_amb (Rk k) r (P_real (Rk k) ν₁) = (F (Rk k) r η_ν).extend := fun r ↦ by
          dsimp only [S_amb]
          rw [← hην, extendFlow_apply_image hisom.injective]
        unfold EVIInequality at hevi_K ⊢
        rw [← hηw]
        simp_rw [hcurv_eq, hisom.dist_eq, show ∀ z : SHKMeasure (Icc (-(Rk k)) (Rk k)),
          φ z.extend = (negPowerEnergy (γ.comap Subtype.val) q z.toHKMeasure : EReal) from
            fun z ↦ by rw [hφ_eq]; exact EReal.coe_eq_coe_iff.mpr (hext_R z.toHKMeasure)]
        exact hevi_K
      let R_seq : ℕ → ℝ := fun k ↦
        -(1 / 2 * dist (S_amb (Rk k) t (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) ^ 2 -
          1 / 2 * dist (S_amb (Rk k) s (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) ^ 2 -
          (t - s) * (φ (P_real (Rk k) w₁)).toReal)
      let R_lim : ℝ :=
        -(1 / 2 * dist (S t ν₁) w₁ ^ 2 - 1 / 2 * dist (S s ν₁) w₁ ^ 2 - (t - s) * (φ w₁).toReal)
      have hlim_R : Tendsto R_seq atTop (𝓝 R_lim) := by
        have hu_t : Tendsto (fun k : ℕ ↦ S_amb (Rk k) t (P_real (Rk k) ν₁)) atTop (𝓝 (S t ν₁)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hRk_unif k t ⟨ht0.le, le_rfl⟩).trans_lt (hN₀ k hk)⟩
        have hu_s : Tendsto (fun k : ℕ ↦ S_amb (Rk k) s (P_real (Rk k) ν₁)) atTop (𝓝 (S s ν₁)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hRk_unif k s ⟨hs.le, hst.le⟩).trans_lt (hN₀ k hk)⟩
        have hw_lim : Tendsto (fun k : ℕ ↦ P_real (Rk k) w₁) atTop (𝓝 w₁) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hRk_dw k).trans (hN₀ k hk)⟩
        have hEw_lim : Tendsto (fun k : ℕ ↦ (φ (P_real (Rk k) w₁)).toReal) atTop (𝓝 (φ w₁).toReal) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ by rw [Real.dist_eq]; exact (hRk_Ew k).trans (hN₀ k hk)⟩
        exact ((((hu_t.dist hw_lim).pow 2).const_mul (1 / 2) |>.sub
          (((hu_s.dist hw_lim).pow 2).const_mul (1 / 2))).sub (hEw_lim.const_mul (t - s))).neg
      let f_lim : ℝ → ℝ := fun r ↦ (φ (S r ν₁)).toReal + (2 * q * b) / 2 * dist (S r ν₁) w₁ ^ 2
      let f_k : ℕ → ℝ → ℝ := fun k r ↦
        (φ (S_amb (Rk k) r (P_real (Rk k) ν₁))).toReal +
          (2 * q * b) / 2 * dist (S_amb (Rk k) r (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) ^ 2
      have hfatou : ∫ r in s..t, f_lim r ≤ R_lim := by
        refine fatou_intervalIntegral (f := f_k) (g := f_lim) (c₀ := G ^ (1 - q)) (R := R_seq) (R₀ := R_lim)
          hst.le ?_ ?_ ?_ ?_ ?_ hlim_R ?_
        · intro k
          have hRk_pos : 0 < Rk k := zero_lt_one.trans_le (hRk1 k)
          have hP_mem : P_real (Rk k) ν₁ ∈ XR_real (Rk k) :=
            shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hRk_pos.le]) ν₁
          have hsol_k := restrictedFlow_sol (hS_amb_flow (Rk k) hRk_pos) hP_mem
          exact hsol_k.intervalIntegrable_integrand (2 * q * b) (P_real (Rk k) w₁) hs hst.le
        · exact (hS.solution ν₁ (mem_univ ν₁)).intervalIntegrable_integrand (2 * q * b) w₁ hs hst.le
        · intro k r _
          have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG
            (S_amb (Rk k) r (P_real (Rk k) ν₁))).2.1
          rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1] at hlo
          dsimp only [f_k, G]
          rw [hφ_eq, EReal.toReal_coe]
          have hnn : 0 ≤ (2 * q * b) / 2 * dist (S_amb (Rk k) r (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) ^ 2 := by
            positivity
          linarith
        · intro r _
          have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S r ν₁)).2.1
          rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1] at hlo
          dsimp only [f_lim, G]
          rw [hφ_eq, EReal.toReal_coe]
          have hnn : 0 ≤ (2 * q * b) / 2 * dist (S r ν₁) w₁ ^ 2 := by positivity
          linarith
        · intro r hr y hy
          have hur : Tendsto (fun k : ℕ ↦ S_amb (Rk k) r (P_real (Rk k) ν₁)) atTop (𝓝 (S r ν₁)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
            exact ⟨N₀, fun k hk ↦ (hRk_unif k r ⟨hs.le.trans hr.1.le, hr.2⟩).trans_lt (hN₀ k hk)⟩
          have hw_lim : Tendsto (fun k : ℕ ↦ P_real (Rk k) w₁) atTop (𝓝 w₁) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨N₀, hN₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
            exact ⟨N₀, fun k hk ↦ (hRk_dw k).trans (hN₀ k hk)⟩
          have hdist_lim : Tendsto (fun k : ℕ ↦
              (2 * q * b) / 2 * dist (S_amb (Rk k) r (P_real (Rk k) ν₁)) (P_real (Rk k) w₁) ^ 2)
              atTop (𝓝 ((2 * q * b) / 2 * dist (S r ν₁) w₁ ^ 2)) :=
            ((hur.dist hw_lim).pow 2).const_mul _
          set δ : ℝ := (f_lim r - y) / 2
          have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hy)
          have hlt_φ : (((φ (S r ν₁)).toReal - δ : ℝ) : EReal) < φ (S r ν₁) := by
            rw [hφ_eq, EReal.toReal_coe]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
          have hev1 := hur.eventually (hlsc (S r ν₁) _ hlt_φ)
          have hev2 := hdist_lim.eventually (lt_mem_nhds
            (show (2 * q * b) / 2 * dist (S r ν₁) w₁ ^ 2 - δ <
              (2 * q * b) / 2 * dist (S r ν₁) w₁ ^ 2 by linarith))
          filter_upwards [hev1, hev2] with k h1 h2
          change (((φ (S r ν₁)).toReal - δ : ℝ) : EReal) < φ (S_amb (Rk k) r (P_real (Rk k) ν₁)) at h1
          simp only [hφ_eq, EReal.toReal_coe] at h1
          have h1' := EReal.coe_lt_coe_iff.mp h1
          dsimp only [f_k, f_lim, δ] at h1' h2 ⊢
          simp only [hφ_eq, EReal.toReal_coe] at h1' h2 ⊢
          linarith
        · filter_upwards with k
          have hk := hevi_k k
          unfold EVIInequality at hk
          dsimp only [f_k, R_seq]
          linarith
      unfold EVIInequality
      dsimp only [f_lim, R_lim] at hfatou
      linarith
    intro w hw s t hs hst
    have hw_b : negPowerEnergy γ q w.toHKMeasure ≤ -b := by
      rw [sublevel, mem_ofPred_eq, hφ_eq, EReal.coe_le_coe_iff] at hw; exact hw
    have happrox_strict : ∀ (z : SHKMeasure ℝ), negPowerEnergy γ q z.toHKMeasure ≤ -b →
        ∃ zs : ℕ → SHKMeasure ℝ,
          (∀ n, negPowerEnergy γ q (zs n).toHKMeasure < -b ∨ zs n = barγ) ∧
          Tendsto zs atTop (𝓝 z) ∧
          Tendsto (fun n ↦ (φ (zs n)).toReal) atTop (𝓝 (φ z).toReal) := by
      intro z hz_b
      by_cases hzeq : z = barγ
      · subst hzeq
        exact ⟨fun _ ↦ barγ, fun _ ↦ Or.inr rfl, tendsto_const_nhds, tendsto_const_nhds⟩
      · have hstrict_z : negPowerEnergy γ q barγ.toHKMeasure < negPowerEnergy γ q z.toHKMeasure :=
          lt_of_le_of_ne (negPowerEnergy_shk_unique_min hq0 hq1 γ hG z).2.1 fun heq ↦
            hzeq ((negPowerEnergy_shk_unique_min hq0 hq1 γ hG z).2.2 heq.symm)
        let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
        have heps0 (n : ℕ) : 0 < eps n := by positivity
        have heps1 (n : ℕ) : eps n < 1 := by
          dsimp only [eps]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        let zs : ℕ → SHKMeasure ℝ := fun n ↦
          ⟨⟨Real.toNNReal (1 - eps n) • (z.toProbabilityMeasure : Measure ℝ) +
            Real.toNNReal (eps n) • (barγ.toProbabilityMeasure : Measure ℝ), ⟨by
              rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
                ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
                measure_univ, measure_univ, mul_one, mul_one,
                ← ENNReal.coe_add, ← Real.toNNReal_add (sub_nonneg.mpr (heps1 n).le) (heps0 n).le,
                sub_add_cancel, Real.toNNReal_one, ENNReal.coe_one]⟩⟩⟩
        have hzs_E_le (n : ℕ) : negPowerEnergy γ q (zs n).toHKMeasure ≤
            (1 - eps n) * negPowerEnergy γ q z.toHKMeasure + eps n * negPowerEnergy γ q barγ.toHKMeasure := by
          have : IsFiniteMeasure (Real.toNNReal (1 - eps n) • (z.toProbabilityMeasure : Measure ℝ)) :=
            ⟨by rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
                exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
          have hadd := toReal_rnDeriv_add_smul γ
            (Real.toNNReal (1 - eps n) • (z.toProbabilityMeasure : Measure ℝ))
            (barγ.toProbabilityMeasure : Measure ℝ) (Real.toNNReal (eps n))
          have hs1 := Measure.rnDeriv_smul_left (z.toProbabilityMeasure : Measure ℝ) γ
            (Real.toNNReal (1 - eps n))
          have hdens_mix : ∀ᵐ y ∂γ, measureDensity (zs n).toHKMeasure γ y =
              (1 - eps n) * measureDensity z.toHKMeasure γ y + eps n * measureDensity barγ.toHKMeasure γ y := by
            filter_upwards [hadd, hs1] with y hy h1
            change ((Real.toNNReal (1 - eps n) • (z.toProbabilityMeasure : Measure ℝ) +
              Real.toNNReal (eps n) • (barγ.toProbabilityMeasure : Measure ℝ)).rnDeriv γ y).toReal = _
            rw [hy, h1, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
              ENNReal.coe_toReal, Real.coe_toNNReal _ (sub_nonneg.mpr (heps1 n).le), Real.coe_toNNReal _ (heps0 n).le]
            rfl
          have hpt : ∀ᵐ y ∂γ,
              (1 - eps n) * measureDensity z.toHKMeasure γ y ^ q + eps n * measureDensity barγ.toHKMeasure γ y ^ q ≤
                measureDensity (zs n).toHKMeasure γ y ^ q := by
            filter_upwards [hdens_mix] with y hy
            have hc := hE.convexOn.2 (measureDensity_nonneg z.toHKMeasure γ y)
              (measureDensity_nonneg barγ.toHKMeasure γ y) (sub_nonneg.mpr (heps1 n).le) (heps0 n).le (by ring)
            simp only [smul_eq_mul, negPow] at hc
            rw [hy]; linarith
          have h_add_int : Integrable (fun y ↦ (1 - eps n) * measureDensity z.toHKMeasure γ y ^ q +
              eps n * measureDensity barγ.toHKMeasure γ y ^ q) γ :=
            ((integrable_negPowerMoment γ hq0 hq1 z.toHKMeasure).const_mul (1 - eps n)).add
              ((integrable_negPowerMoment γ hq0 hq1 barγ.toHKMeasure).const_mul (eps n))
          have hint_m := integral_mono_ae h_add_int
            (integrable_negPowerMoment γ hq0 hq1 (zs n).toHKMeasure) hpt
          rw [integral_add ((integrable_negPowerMoment γ hq0 hq1 z.toHKMeasure).const_mul (1 - eps n))
              ((integrable_negPowerMoment γ hq0 hq1 barγ.toHKMeasure).const_mul (eps n)),
            integral_const_mul, integral_const_mul] at hint_m
          unfold negPowerEnergy; linarith
        have hzs_dist (n : ℕ) : dist (zs n) z ≤ Real.pi / 2 * Real.sqrt (2 * eps n) := by
          have hhk_sq : hkDistance (zs n).toHKMeasure z.toHKMeasure ^ 2 ≤ 2 * eps n := by
            let a_meas : FiniteMeasure ℝ := Real.toNNReal (1 - eps n) • z.toHKMeasure.toFiniteMeasure
            let b1 : FiniteMeasure ℝ := Real.toNNReal (eps n) • barγ.toHKMeasure.toFiniteMeasure
            let b2 : FiniteMeasure ℝ := Real.toNNReal (eps n) • z.toHKMeasure.toFiniteMeasure
            have hadd := hkDistance_sq_add_le ⟨a_meas⟩ ⟨a_meas⟩ ⟨b1⟩ ⟨b2⟩
            rw [hkDistance_self, zero_pow two_ne_zero, zero_add] at hadd
            have hl : (⟨a_meas + b1⟩ : HKMeasure ℝ) = (zs n).toHKMeasure := by
              apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
              rfl
            have hr : (⟨a_meas + b2⟩ : HKMeasure ℝ) = z.toHKMeasure := by
              apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
              change Real.toNNReal (1 - eps n) • (z.toProbabilityMeasure : Measure ℝ) +
                Real.toNNReal (eps n) • (z.toProbabilityMeasure : Measure ℝ) = (z.toProbabilityMeasure : Measure ℝ)
              rw [← add_smul, ← Real.toNNReal_add (sub_nonneg.mpr (heps1 n).le) (heps0 n).le,
                sub_add_cancel, Real.toNNReal_one, one_smul]
            rw [hl, hr] at hadd
            have hbm := hkDistance_sq_le_mass_add ⟨b1⟩ ⟨b2⟩
            have hm1 : ((b1 : Measure ℝ) univ).toReal = eps n := by
              change ((Real.toNNReal (eps n) • (barγ.toProbabilityMeasure : Measure ℝ)) univ).toReal = eps n
              rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one,
                ENNReal.coe_toReal, Real.coe_toNNReal _ (heps0 n).le]
            have hm2 : ((b2 : Measure ℝ) univ).toReal = eps n := by
              change ((Real.toNNReal (eps n) • (z.toProbabilityMeasure : Measure ℝ)) univ).toReal = eps n
              rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ, mul_one,
                ENNReal.coe_toReal, Real.coe_toNNReal _ (heps0 n).le]
            change hkDistance ⟨b1⟩ ⟨b2⟩ ^ 2 ≤ ((b1 : Measure ℝ) univ).toReal + ((b2 : Measure ℝ) univ).toReal at hbm
            rw [hm1, hm2] at hbm
            linarith
          have hshk : dist (zs n) z ≤ Real.pi / 2 * hkDistance (zs n).toHKMeasure z.toHKMeasure :=
            (SHKMeasure.sphere.dist_le_mul_dist_toM (zs n) z).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left Real.pi_pos.le two_pos
                  (by nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]))
                (hkDistance_nonneg _ _))
          have hsq := Real.sqrt_le_sqrt hhk_sq
          rw [Real.sqrt_sq (hkDistance_nonneg _ _)] at hsq
          exact hshk.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
        have hzs_lim : Tendsto zs atTop (𝓝 z) := by
          have heps_lim : Tendsto eps atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            refine h1.congr fun n ↦ ?_
            dsimp only [eps]; push_cast; ring
          have h2eps : Tendsto (fun n : ℕ ↦ 2 * eps n) atTop (𝓝 0) := by
            simpa using heps_lim.const_mul 2
          have hrad : Tendsto (fun n : ℕ ↦ Real.pi / 2 * Real.sqrt (2 * eps n)) atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using
              ((Real.continuous_sqrt.tendsto 0).comp h2eps).const_mul (Real.pi / 2)
          exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hzs_dist hrad)
        refine ⟨zs, fun n ↦ Or.inl (by nlinarith [hzs_E_le n, heps0 n]), hzs_lim, ?_⟩
        rw [tendsto_order]
        refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
        · have ha' : ((a : ℝ) : EReal) < φ z := by
            rw [hφ_eq, EReal.toReal_coe] at ha
            rw [hφ_eq]
            exact EReal.coe_lt_coe_iff.mpr ha
          filter_upwards [hzs_lim.eventually (hlsc z (a : EReal) ha')] with n hn
          change ((a : ℝ) : EReal) < φ (zs n) at hn
          rw [hφ_eq] at hn
          simpa [hφ_eq] using EReal.coe_lt_coe_iff.mp hn
        · filter_upwards with n
          rw [hφ_eq, EReal.toReal_coe] at ha ⊢
          have hup : negPowerEnergy γ q (zs n).toHKMeasure ≤ negPowerEnergy γ q z.toHKMeasure := by
            nlinarith [hzs_E_le n, heps0 n]
          exact hup.trans_lt ha
    by_cases hbar_lt : negPowerEnergy γ q barγ.toHKMeasure < -b
    · obtain ⟨νs, hνs_strict, hνs_lim, _⟩ := happrox_strict ν₀ hν₀_b
      obtain ⟨ws, hws_strict, hws_lim, hws_E⟩ := happrox_strict w hw_b
      have hνs_lt (n : ℕ) : negPowerEnergy γ q (νs n).toHKMeasure < -b :=
        (hνs_strict n).elim id fun heq ↦ heq ▸ hbar_lt
      have hws_lt (n : ℕ) : negPowerEnergy γ q (ws n).toHKMeasure < -b :=
        (hws_strict n).elim id fun heq ↦ heq ▸ hbar_lt
      have hevi_ws (m : ℕ) : EVIInequality φ (2 * q * b) (fun r ↦ S r ν₀) (ws m) s t := by
        refine eviInequality_of_tendsto_curves hbot hlsc (uk := fun n r ↦ S r (νs n))
          (c₀ := G ^ (1 - q)) hst.le
          (fun n ↦ hstrict_evi (νs n) (ws m) (hνs_lt n) (hws_lt m) s t hs hst)
          (fun n ↦ (hS.solution (νs n) (mem_univ _)).continuousOn.mono fun r hr ↦ hs.trans_le hr.1)
          (hsol0.continuousOn.mono fun r hr ↦ hs.trans_le hr.1)
          (fun n ↦ (hS.solution (νs n) (mem_univ _)).intervalIntegrable s t hs hst.le)
          (hsol0.intervalIntegrable s t hs hst.le)
          (fun _ _ _ ↦ hdom_univ ▸ mem_univ _)
          (fun _ _ ↦ hdom_univ ▸ mem_univ _)
          (fun n r _ ↦ by
            have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S r (νs n))).2.1
            rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1] at hlo
            rw [hφ_eq, EReal.toReal_coe]; dsimp only [G]; exact hlo)
          (fun r _ ↦ by
            have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S r ν₀)).2.1
            rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1] at hlo
            rw [hφ_eq, EReal.toReal_coe]; dsimp only [G]; exact hlo)
          (tendsto_iff_dist_tendsto_zero.mp hνs_lim)
          (fun n r hr ↦ hcontr (νs n) ν₀ r (hs.le.trans hr.1))
      exact eviInequality_of_tendsto_observers hst.le hevi_ws
        (hsol0.continuousOn.mono fun r hr ↦ hs.trans_le hr.1)
        (hsol0.intervalIntegrable s t hs hst.le) hws_lim hws_E
    · have hbar_id : (⟨⟨(γ univ)⁻¹ • γ, ⟨ENNReal.inv_mul_cancel
          (fun h ↦ by simp [h] at hG) (measure_ne_top γ univ)⟩⟩⟩ : SHKMeasure ℝ) = barγ := rfl
      have hν_eq : ν₀ = barγ := by
        have hmin := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG ν₀).2.1
        rw [hbar_id] at hmin
        have heq := le_antisymm (by linarith) hmin
        exact hbar_id ▸ (negPowerEnergy_shk_unique_min hq0 hq1 γ hG ν₀).2.2 (by rwa [hbar_id])
      have hw_eq : w = barγ := by
        have hmin := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG w).2.1
        rw [hbar_id] at hmin
        have heq := le_antisymm (by linarith) hmin
        exact hbar_id ▸ (negPowerEnergy_shk_unique_min hq0 hq1 γ hG w).2.2 (by rwa [hbar_id])
      subst hν_eq; subst hw_eq
      unfold EVIInequality
      dsimp only
      rw [hbar_stat t (hs.trans hst).le, hbar_stat s hs.le, dist_self, zero_pow two_ne_zero,
        mul_zero, sub_self, zero_add]
      have hcongr : EqOn (fun r ↦ (φ (S r barγ)).toReal + (2 * q * b) / 2 * dist (S r barγ) barγ ^ 2)
          (fun _ ↦ (φ barγ).toReal) (uIcc s t) := by
        intro r hr
        rw [uIcc_of_le hst.le] at hr
        dsimp only
        rw [show S r barγ = barγ from hbar_stat r (hs.le.trans hr.1),
          dist_self, zero_pow two_ne_zero, mul_zero, add_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hsub_contr : ∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
      negPowerEnergy γ q ν.toHKMeasure ≤ -b → negPowerEnergy γ q η.toHKMeasure ≤ -b →
      ∀ t : ℝ, 0 ≤ t → dist (S t ν) (S t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η := by
    intro b hb ν η hν_b hη_b t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hS.map_zero ν (mem_univ _), hS.map_zero η (mem_univ _)]; simp
    · let S_b := sublevel φ (-b)
      let ψ := restrictTo φ S_b
      have hstay (z : SHKMeasure ℝ) (hz : negPowerEnergy γ q z.toHKMeasure ≤ -b) (r : ℝ) (hr : 0 < r) :
          S r z ∈ S_b := by
        have hle := (hS.solution z (mem_univ z)).energy_le_initial hbot hlsc
          (hS.startsAt z (mem_univ z)) (hdom_univ ▸ mem_univ z) hr
        simp only [hφ_eq, EReal.toReal_coe] at hle
        change φ (S r z) ≤ ((-b : ℝ) : EReal)
        rw [hφ_eq]
        exact EReal.coe_le_coe_iff.mpr (hle.trans hz)
      have hsol_ν : IsEVISolution ψ (2 * q * b) (fun r ↦ S r ν) :=
        (isEVISolution_restrictTo_iff φ S_b (2 * q * b) (fun r ↦ S r ν)).mpr
          ⟨(hsub_evi hb ν hν_b).mono_set inter_subset_left, hstay ν hν_b⟩
      have hsol_η : IsEVISolution ψ (2 * q * b) (fun r ↦ S r η) :=
        (isEVISolution_restrictTo_iff φ S_b (2 * q * b) (fun r ↦ S r η)).mpr
          ⟨(hsub_evi hb η hη_b).mono_set inter_subset_left, hstay η hη_b⟩
      exact evi_contraction_of_startsAt hsol_ν hsol_η (hS.startsAt ν (mem_univ _)) (hS.startsAt η (mem_univ _)) ht_pos
  have hasymp : ∀ {ε : ℝ}, 0 < ε → ε < G ^ (1 - q) →
      let t_ε : ℝ := Real.pi ^ 2 / (8 * ε)
      let b_ε : ℝ := G ^ (1 - q) - ε
      ∀ ν₀ η₀ : SHKMeasure ℝ, ∀ t : ℝ, t_ε ≤ t →
        dist (S t ν₀) (S t η₀) ≤ Real.exp (-(2 * q * b_ε) * (t - t_ε)) * dist (S t_ε ν₀) (S t_ε η₀) ∧
        dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(2 * q * b_ε) * (t - t_ε)) := by
    intro ε hε hε_lt t_ε b_ε ν₀ η₀ t ht
    have htε_pos : 0 < t_ε := by dsimp only [t_ε]; positivity
    have hbε_pos : 0 < b_ε := sub_pos.mpr hε_lt
    have hsplit_t : t = (t - t_ε) + t_ε := by ring
    have hmem_tε (z : SHKMeasure ℝ) : negPowerEnergy γ q (S t_ε z).toHKMeasure ≤ -b_ε := by
      have h1 := henergy_decay z t_ε htε_pos
      have h2 : Real.pi ^ 2 / (8 * t_ε) = ε := by
        dsimp only [t_ε]; field_simp [Real.pi_pos.ne', hε.ne']
      rw [h2] at h1
      dsimp only [b_ε, G]; linarith
    have hbar_b : negPowerEnergy γ q barγ.toHKMeasure ≤ -b_ε := by
      have hbar_E : negPowerEnergy γ q barγ.toHKMeasure = -(G ^ (1 - q)) :=
        (negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1
      rw [hbar_E]
      dsimp only [b_ε, G]; linarith
    have hsemi (z : SHKMeasure ℝ) : S t z = S (t - t_ε) (S t_ε z) := by
      conv_lhs => rw [hsplit_t]
      exact hS.semigroup (t - t_ε) t_ε (sub_nonneg.mpr ht) htε_pos.le z (mem_univ z)
    refine ⟨?_, ?_⟩
    · rw [hsemi ν₀, hsemi η₀]
      exact hsub_contr hbε_pos (S t_ε ν₀) (S t_ε η₀) (hmem_tε ν₀) (hmem_tε η₀) (t - t_ε) (sub_nonneg.mpr ht)
    · have hbar_eq : S (t - t_ε) barγ = barγ := hbar_stat (t - t_ε) (sub_nonneg.mpr ht)
      rw [hsemi ν₀, ← hbar_eq]
      have hc := hsub_contr hbε_pos (S t_ε ν₀) barγ (hmem_tε ν₀) hbar_b (t - t_ε) (sub_nonneg.mpr ht)
      have hd := SHKMeasure.sphere.dist_le_pi_div_two (S t_ε ν₀) barγ
      calc
        dist (S (t - t_ε) (S t_ε ν₀)) (S (t - t_ε) barγ)
            ≤ Real.exp (-(2 * q * b_ε) * (t - t_ε)) * dist (S t_ε ν₀) barγ := hc
        _ ≤ Real.exp (-(2 * q * b_ε) * (t - t_ε)) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
        _ = (Real.pi / 2) * Real.exp (-(2 * q * b_ε) * (t - t_ε)) := mul_comm _ _
  have htend_bar : ∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S t ν₀) atTop (𝓝 barγ) := by
    intro ν₀
    let ε₀ : ℝ := G ^ (1 - q) / 2
    have hε₀ : 0 < ε₀ := half_pos (Real.rpow_pos_of_pos hG _)
    have hε₀_lt : ε₀ < G ^ (1 - q) := half_lt_self (Real.rpow_pos_of_pos hG _)
    let t₀ : ℝ := Real.pi ^ 2 / (8 * ε₀)
    let b₀ : ℝ := G ^ (1 - q) - ε₀
    have hb₀ : 0 < b₀ := sub_pos.mpr hε₀_lt
    have hlim_exp : Tendsto (fun t : ℝ ↦ (Real.pi / 2) * Real.exp (-(2 * q * b₀) * (t - t₀)))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -(2 * q * b₀) * (t - t₀)) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop := tendsto_atTop_add_const_right _ (-t₀) tendsto_id
        exact Tendsto.const_mul_atTop_of_neg (by nlinarith) h1
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (Real.pi / 2)
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim_exp)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (hasymp hε₀ hε₀_lt ν₀ ν₀ t ht).2
  exact ⟨hsub_evi, hsub_contr, hasymp, htend_bar⟩

/-- `[on actual measures]` **E6 Theorem 2.1(3b)–(4) — Unconditional global `EVI_0` gradient flow on
`(SHKMeasure ℝ, SHK)` with sublevel `EVI_{2 q b}` upgrade and exponential convergence to `bar γ`.**
For ANY `q ∈ (1/3, 1/2]` and ANY finite open-positive reference `γ` on `ℝ` with `0`-convex
`negPowerEnergy γ q` on `HKMeasure ℝ`:
1. Global `IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 γ) 0 Set.univ S`, uniqueness, `0`-contraction,
   `FiniteEnergyMMFlow`, unconditional exact `SHK` JKO step attainment for ALL `τ > 0`, and locally
   uniform convergence from compact-interval flows `F R` on `Icc (-R) R` as `R → ∞`;
2. `bar γ = normalizedRefSHK γ hG` is stationary (`S t bar γ = bar γ`), with `O(1/t)` energy decay
   `negPowerEnergy γ q (S t ν₀).toHKMeasure ≤ -G^{1 - q} + π² / (8 t)` for all `ν₀` and `t > 0`;
3. **Sublevel `EVI_{2 q b}` upgrade:** for EVERY `b > 0` and EVERY `ν₀` with
   `negPowerEnergy γ q ν₀.toHKMeasure ≤ -b`, the curve `t ↦ S t ν₀` satisfies
   `IsEVISolutionOn φ (2 * q * b) (sublevel φ (-b))`;
4. **Sublevel & asymptotic exponential contraction + global convergence to `bar γ`:**
   - for all `ν, η` with energy `≤ -b` and all `t ≥ 0`:
     `dist (S t ν) (S t η) ≤ exp (-2 * q * b * t) * dist ν η`;
   - for every `ε ∈ (0, G^{1 - q})`, setting `t_ε = π² / (8 ε)` and `b_ε = G^{1 - q} - ε`:
     for ALL `ν₀, η₀ : SHKMeasure ℝ` and ALL `t ≥ t_ε`,
     `dist (S t ν₀) (S t η₀) ≤ exp (-2 * q * b_ε * (t - t_ε)) * dist (S t_ε ν₀) (S t_ε η₀)`
     and `dist (S t ν₀) bar γ ≤ (π / 2) * exp (-2 * q * b_ε * (t - t_ε))`;
   - in particular, `Tendsto (fun t ↦ S t ν₀) atTop (𝓝 bar γ)` for EVERY `ν₀ : SHKMeasure ℝ`. -/
theorem weightedNegPower_global_shk_flow {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    have hG : 0 < (γ univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
    let φ : SHKMeasure ℝ → EReal := weightedNegPowerEnergySHK hq0 hq1 γ
    let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
    let G : ℝ := (γ univ).toReal
    ∃ S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      IsEVIFlow φ 0 Set.univ S ∧
      (∀ ν₀ : SHKMeasure ℝ, ∀ u : ℝ → SHKMeasure ℝ, IsEVISolution φ 0 u → StartsAt u ν₀ →
        ∀ t : ℝ, 0 < t → u t = S t ν₀) ∧
      (∀ ν₀ η₀ : SHKMeasure ℝ, ∀ t : ℝ, 0 ≤ t → dist (S t ν₀) (S t η₀) ≤ dist ν₀ η₀) ∧
      FiniteEnergyMMFlow φ 0 S ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ ν₀ : SHKMeasure ℝ, ∃ ν : SHKMeasure ℝ, IsMMStep φ τ ν₀ ν) ∧
      (∀ t : ℝ, 0 ≤ t → S t barγ = barγ) ∧
      (∀ ν₀ : SHKMeasure ℝ, ∀ t : ℝ, 0 < t →
        negPowerEnergy γ q (S t ν₀).toHKMeasure ≤ -(G ^ (1 - q)) + Real.pi ^ 2 / (8 * t)) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν₀ : SHKMeasure ℝ, negPowerEnergy γ q ν₀.toHKMeasure ≤ -b →
        IsEVISolutionOn φ (2 * q * b) (sublevel φ (-b)) (fun t ↦ S t ν₀)) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
        negPowerEnergy γ q ν.toHKMeasure ≤ -b → negPowerEnergy γ q η.toHKMeasure ≤ -b →
        ∀ t : ℝ, 0 ≤ t → dist (S t ν) (S t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
      (∀ {ε : ℝ}, 0 < ε → ε < G ^ (1 - q) →
        let t_ε : ℝ := Real.pi ^ 2 / (8 * ε)
        let b_ε : ℝ := G ^ (1 - q) - ε
        ∀ ν₀ η₀ : SHKMeasure ℝ, ∀ t : ℝ, t_ε ≤ t →
          dist (S t ν₀) (S t η₀) ≤ Real.exp (-(2 * q * b_ε) * (t - t_ε)) * dist (S t_ε ν₀) (S t_ε η₀) ∧
          dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(2 * q * b_ε) * (t - t_ε))) ∧
      (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S t ν₀) atTop (𝓝 barγ)) ∧
      (∃ F : (R : ℝ) → ℝ → SHKMeasure (Icc (-R) R) → SHKMeasure (Icc (-R) R),
        (∀ R : ℝ, ∀ hR : 0 < R,
          let γ_R : Measure (Icc (-R) R) := γ.comap Subtype.val
          haveI : IsFiniteMeasure γ_R := (weightedNegPower_interval_properties (by linarith) (by linarith) hR γ hconv).1
          IsEVIFlow (fun ν : SHKMeasure (Icc (-R) R) ↦ (negPowerEnergy γ_R q ν.toHKMeasure : EReal)) 0 Set.univ (F R)) ∧
        ∀ ν₀ : SHKMeasure ℝ, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
          ∀ t ∈ Icc (0 : ℝ) T,
            dist (extendFlow (SHKMeasure.extend (s := Icc (-R) R)) (F R) t
              (shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν₀)) (S t ν₀) ≤ η) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hG : 0 < (γ univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  let φ : SHKMeasure ℝ → EReal := weightedNegPowerEnergySHK hq0 hq1 γ
  let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
  let G : ℝ := (γ univ).toReal
  have hφ_eq (ν : SHKMeasure ℝ) : φ ν = (negPowerEnergy γ q ν.toHKMeasure : EReal) :=
    (negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 ν.toHKMeasure).symm
  have hbot : NeverBot φ := fun ν ↦ by rw [hφ_eq]; exact EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous φ := weightedNegPowerEnergySHK_lsc hq0 hq1 γ
  have hdom_univ : dom φ = Set.univ := by
    ext ν; simp only [dom, mem_ofPred_eq, mem_univ, iff_true, hφ_eq]; exact EReal.coe_lt_top _
  have hconv_shk := (weightedNegPower_shk_convex_and_sublevel hq0 hq1 γ hconv).1
  have hconv_φ : StronglyGeodesicallyConvex φ 0 := by
    simpa only [← hφ_eq] using hconv_shk
  -- Construct compact-interval SHK flows `F R` for `R > 0`
  have hcomp_ex : ∀ R : ℝ, ∀ hR : 0 < R,
      ∃ FR : ℝ → SHKMeasure (Icc (-R) R) → SHKMeasure (Icc (-R) R),
        let γ_R : Measure (Icc (-R) R) := γ.comap Subtype.val
        haveI := (weightedNegPower_interval_properties hq0 hq1 hR γ hconv).1
        FiniteEnergyMMFlow (fun ν : SHKMeasure (Icc (-R) R) ↦ (negPowerEnergy γ_R q ν.toHKMeasure : EReal)) 0 FR := by
    intro R hR
    obtain ⟨hfin_R, hopen_R, _, hconv_R⟩ := weightedNegPower_interval_properties hq0 hq1 hR γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R) R → ℝ)) := hfin_R
    have : (γ.comap (Subtype.val : Icc (-R) R → ℝ)).IsOpenPosMeasure := hopen_R
    have : GeodesicSpace (SHKMeasure (Icc (-R) R)) :=
      shk_geodesicSpace_closed_convex isClosed_Icc (convex_Icc (-R) R)
    have hw_rel : WeaklyGeodesicallyConvex (fun ν : SHKMeasure (Icc (-R) R) ↦
        relaxedEnergy (negPow q) hE (γ.comap Subtype.val) ν.toHKMeasure
          (energyNegative_ne_top_of_finite_reference hE _ ν.toHKMeasure)) 0 := by
      have hc := prelim_rem_convexity_i_strong_weak (hconv_R hfin_R).2
      simpa only [negPowerEnergy_eq_relaxedEnergy (γ.comap Subtype.val) hq0 hq1] using hc
    obtain ⟨⟨FR, hFR⟩, _⟩ := cp_main_shk_finite_energy (γ.comap Subtype.val) hE hw_rel
    exact ⟨FR, by simpa only [← negPowerEnergy_eq_relaxedEnergy (γ.comap Subtype.val) hq0 hq1] using hFR⟩
  let F : (R : ℝ) → ℝ → SHKMeasure (Icc (-R) R) → SHKMeasure (Icc (-R) R) :=
    fun R ↦ if hR : 0 < R then Classical.choose (hcomp_ex R hR) else fun _ ν ↦ ν
  have hF_mm : ∀ R : ℝ, ∀ hR : 0 < R,
      haveI := (weightedNegPower_interval_properties hq0 hq1 hR γ hconv).1
      FiniteEnergyMMFlow (fun ν : SHKMeasure (Icc (-R) R) ↦
        (negPowerEnergy (γ.comap Subtype.val) q ν.toHKMeasure : EReal)) 0 (F R) := fun R hR ↦ by
    dsimp only [F]; rw [dite_eq_left hR]; exact Classical.choose_spec (hcomp_ex R hR)
  let XR_real (R : ℝ) : Set (SHKMeasure ℝ) := shkExhaustionXR (fun x : ℝ ↦ |x|) R
  let S_amb (R : ℝ) : ℝ → SHKMeasure ℝ → SHKMeasure ℝ :=
    extendFlow (SHKMeasure.extend (s := Icc (-R) R)) (F R)
  let P_real (R : ℝ) (ν : SHKMeasure ℝ) : SHKMeasure ℝ :=
    shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν
  have hK_eq (R : ℝ) : hkExhaustionSet (fun x : ℝ ↦ |x|) R = Icc (-R) R := by
    ext x; simp [hkExhaustionSet, abs_le]
  have hS_amb_flow (R : ℝ) (hR : 0 < R) :
      IsEVIFlow (restrictTo φ (XR_real R)) 0 (XR_real R) (S_amb R) := by
    obtain ⟨hfin_R, _, hext_R, _⟩ := weightedNegPower_interval_properties hq0 hq1 hR γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R) R → ℝ)) := hfin_R
    have hfl := (hF_mm R hR).flow
    have hcomp_eq : φ ∘ (SHKMeasure.extend (s := Icc (-R) R)) =
        fun ν : SHKMeasure (Icc (-R) R) ↦ (negPowerEnergy (γ.comap Subtype.val) q ν.toHKMeasure : EReal) := by
      ext ν; simp only [Function.comp_apply, hφ_eq]
      exact EReal.coe_eq_coe_iff.mpr (hext_R ν.toHKMeasure)
    rw [← hcomp_eq] at hfl
    have htr := isEVIFlow_extendFlow (SHKMeasure.isometry_extend isClosed_Icc.measurableSet) hfl
    have hrng : range (SHKMeasure.extend (s := Icc (-R) R)) = XR_real R := by
      rw [SHKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq R]
      rfl
    simpa only [image_univ, hrng] using htr
  -- Uniform `C • γ`-domination preserved identically along `S_amb R'`!
  have hS_amb_dom : ∀ {R' : ℝ} (hR' : 0 < R') {C : ℝ} (hC : 0 ≤ C) {ν₀ : SHKMeasure ℝ},
      ν₀ ∈ XR_real R' → ν₀.toProbabilityMeasure.toMeasure ≤ Real.toNNReal C • γ →
      ∀ {t : ℝ}, 0 ≤ t →
        (S_amb R' t ν₀).toProbabilityMeasure.toMeasure ≤ Real.toNNReal C • γ := by
    intro R' hR' C hC ν₀ hν₀_R' hν₀_dom t ht
    obtain ⟨hfin_R', hopen_R', _, hconv_R'⟩ := weightedNegPower_interval_properties hq0 hq1 hR' γ hconv
    have : IsFiniteMeasure (γ.comap (Subtype.val : Icc (-R') R' → ℝ)) := hfin_R'
    have : (γ.comap (Subtype.val : Icc (-R') R' → ℝ)).IsOpenPosMeasure := hopen_R'
    have hrng : ν₀ ∈ range (SHKMeasure.extend (s := Icc (-R') R')) := by
      rw [SHKMeasure.range_extend isClosed_Icc.measurableSet, ← hK_eq R']; exact hν₀_R'
    obtain ⟨η, rfl⟩ := hrng
    dsimp only [S_amb]
    rw [extendFlow_apply_image (SHKMeasure.isometry_extend isClosed_Icc.measurableSet).injective]
    have hK_emb := MeasurableEmbedding.subtype_coe (isClosed_Icc (a := -R') (b := R')).measurableSet
    have hη_dom : η.toProbabilityMeasure.toMeasure ≤ Real.toNNReal C • (γ.comap (Subtype.val : Icc (-R') R' → ℝ)) := by
      apply Measure.le_iff.mpr
      intro s hs
      have him_eq : Subtype.val ⁻¹' (Subtype.val '' s) = s := preimage_image_eq s Subtype.val_injective
      have h1 : (η.extend.toProbabilityMeasure : Measure ℝ) (Subtype.val '' s) = η.toProbabilityMeasure.toMeasure s := by
        change (η.toProbabilityMeasure.toMeasure.map Subtype.val) (Subtype.val '' s) = _
        rw [Measure.map_apply measurable_subtype_coe (hK_emb.measurableSet_image.mpr hs), him_eq]
      rw [← h1]
      refine (hν₀_dom (Subtype.val '' s)).trans_eq ?_
      simp only [Measure.smul_apply]
      rw [Measure.comap_apply _ Subtype.val_injective (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ hs]
    have : GeodesicSpace (SHKMeasure (Icc (-R') R')) :=
      shk_geodesicSpace_closed_convex isClosed_Icc (convex_Icc (-R') R')
    have hdom_K := compact_shk_flow_upper_domination (γ.comap Subtype.val) hq0 hq1
      (hF_mm R' hR') (prelim_rem_convexity_i_strong_weak (hconv_R' hfin_R').2) hC hη_dom ht
    apply Measure.le_iff.mpr
    intro s hs
    change ((F R' t η).toProbabilityMeasure.toMeasure.map Subtype.val) s ≤ _
    rw [Measure.map_apply measurable_subtype_coe hs]
    refine (hdom_K (Subtype.val ⁻¹' s)).trans ?_
    simp only [Measure.smul_apply]
    gcongr
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ (hs.preimage measurable_subtype_coe)]
    exact measure_mono (image_preimage_subset Subtype.val s)
  -- SHK truncation distance & energy bounds for `tail_real R ν = ν(Icc (-R) R)ᶜ + γ(Icc (-R) R)ᶜ`
  let tail_real (R : ℝ) (ν : SHKMeasure ℝ) : ℝ :=
    ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal + (γ (Icc (-R) R)ᶜ).toReal
  have hP_dist_sq : ∀ R : ℝ, 0 ≤ R → ∀ ν : SHKMeasure ℝ,
      dist (P_real R ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 * tail_real R ν := by
    intro R _ ν
    by_cases hlt : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < 1
    · have hto := shkExhaustionTrunc_toHKMeasure continuous_abs.measurable (0 : ℝ) R ν hlt
      have hmass := shkExhaustionCut_mass continuous_abs.measurable R ν
      have hcut_dist := hkDistance_restrict_sq_le ν.toHKMeasure (isClosed_hkExhaustionSet continuous_abs R).measurableSet
      have htr := SHKMeasure.sphere.prelim_eq_truncSHK ν (P_real R ν) hlt hmass hcut_dist hto
      have hle_sqrt : dist (P_real R ν) ν ≤ Real.pi / 2 * Real.sqrt (shkExhaustionTail (fun x : ℝ ↦ |x|) R ν) := by
        rw [dist_comm]
        exact htr.1.trans htr.2
      have hsq : dist (P_real R ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 * shkExhaustionTail (fun x : ℝ ↦ |x|) R ν := by
        have h3 := pow_le_pow_left₀ dist_nonneg hle_sqrt 2
        rwa [mul_pow, Real.sq_sqrt
          (show 0 ≤ shkExhaustionTail (fun x : ℝ ↦ |x|) R ν from
            hkExhaustionTail_nonneg (fun x : ℝ ↦ |x|) R ν.toHKMeasure)] at h3
      have ht_eq : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν =
          ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal := by
        change ((ν.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ).toReal = _
        rw [hK_eq]
      rw [ht_eq] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) (sq_nonneg _))
    · have hone : ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal = 1 := by
        have h1 : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν = 1 :=
          le_antisymm (shkExhaustionTail_le_one _ R ν) (le_of_not_gt hlt)
        change ((ν.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ).toReal = 1 at h1
        rwa [hK_eq] at h1
      have hd := SHKMeasure.sphere.dist_le_pi_div_two (P_real R ν) ν
      have hsq : dist (P_real R ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 * 1 := by
        rw [mul_one]; exact pow_le_pow_left₀ dist_nonneg hd 2
      exact hsq.trans (mul_le_mul_of_nonneg_left
        (by dsimp only [tail_real]; linarith [ENNReal.toReal_nonneg (a := γ (Icc (-R) R)ᶜ)]) (sq_nonneg _))
  let K_shk : ℝ := max 1 (G ^ (1 - q))
  have hP_energy : ∀ R : ℝ, 0 ≤ R → ∀ ν : SHKMeasure ℝ,
      φ (P_real R ν) ≤ φ ν + ((K_shk * tail_real R ν : ℝ) : EReal) := by
    intro R _ ν
    rw [hφ_eq, hφ_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    by_cases hlt : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < 1
    · have hlt_enn := (shkExhaustionTail_lt_one_iff (fun x : ℝ ↦ |x|) R ν).mp hlt
      have htr_eq : P_real R ν = ν.normalizedRestrict (isClosed_hkExhaustionSet continuous_abs R).measurableSet hlt_enn :=
        shkExhaustionTrunc_of_tail_lt_one continuous_abs.measurable (0 : ℝ) R ν hlt
      set a : ℝ := ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal
      have ha_lt1 : a < 1 := by
        change ((ν.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ).toReal < 1 at hlt
        rwa [hK_eq] at hlt
      have h1ma_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
      have hscale : (P_real R ν).toHKMeasure =
          ⟨Real.toNNReal (1 - a)⁻¹ • ν.toHKMeasure.toFiniteMeasure.restrict (Icc (-R) R)⟩ := by
        apply HKMeasure.equiv.injective; apply FiniteMeasure.toMeasure_injective
        rw [htr_eq]
        change ((ν.normalizedRestrict (isClosed_hkExhaustionSet continuous_abs R).measurableSet hlt_enn).toProbabilityMeasure : Measure ℝ) =
          (Real.toNNReal (1 - a)⁻¹ : ℝ≥0∞) • (ν.toProbabilityMeasure : Measure ℝ).restrict (Icc (-R) R)
        rw [SHKMeasure.normalizedRestrict_toMeasure, hK_eq]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
          ENNReal.ofReal_inv_of_pos h1ma_pos]
        congr 1
        have hm : ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal = 1 - a := by
          rw [← compl_compl (Icc (-R) R), prob_compl_eq_one_sub isClosed_Icc.measurableSet.compl,
            ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        rw [← hm, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hE_p : negPowerEnergy γ q (P_real R ν).toHKMeasure =
          ((1 - a)⁻¹) ^ q * negPowerEnergy γ q ⟨ν.toHKMeasure.toFiniteMeasure.restrict (Icc (-R) R)⟩ := by
        rw [hscale, negPowerEnergy_smul, Real.coe_toNNReal _ (by positivity)]
      have hpow_ge1 : 1 ≤ ((1 - a)⁻¹) ^ q :=
        Real.one_le_rpow ((one_le_inv₀ h1ma_pos).mpr (by linarith [ENNReal.toReal_nonneg (a := (ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ)])) hq0.le
      have hinside_le : negPowerEnergy γ q (P_real R ν).toHKMeasure ≤
          negPowerEnergy γ q ⟨ν.toHKMeasure.toFiniteMeasure.restrict (Icc (-R) R)⟩ := by
        rw [hE_p]
        have hnp := negPowerEnergy_nonpos γ q ⟨ν.toHKMeasure.toFiniteMeasure.restrict (Icc (-R) R)⟩
        nlinarith
      have hhk_tr := negPowerEnergy_hk_trunc_bound hq0 hq1 γ R ν.toHKMeasure
      dsimp only at hhk_tr
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hhk_tr
      change negPowerEnergy γ q ⟨ν.toHKMeasure.toFiniteMeasure.restrict (Icc (-R) R)⟩ ≤
        negPowerEnergy γ q ν.toHKMeasure + tail_real R ν at hhk_tr
      have hK_ge1 : 1 ≤ K_shk := le_max_left _ _
      have ht_nn : 0 ≤ tail_real R ν := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      have hK_mul : tail_real R ν ≤ K_shk * tail_real R ν := le_mul_of_one_le_left ht_nn hK_ge1
      linarith
    · have hone : ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal = 1 := by
        have h1 : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν = 1 :=
          le_antisymm (shkExhaustionTail_le_one _ R ν) (le_of_not_gt hlt)
        change ((ν.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ).toReal = 1 at h1
        rwa [hK_eq] at h1
      have hnp := negPowerEnergy_nonpos γ q (P_real R ν).toHKMeasure
      have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG ν).2.1
      rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG ν).1] at hlo
      have hK_geG : G ^ (1 - q) ≤ K_shk := le_max_right _ _
      have ht_ge1 : 1 ≤ tail_real R ν := by
        dsimp only [tail_real]; linarith [ENNReal.toReal_nonneg (a := γ (Icc (-R) R)ᶜ)]
      have hK_nn : 0 ≤ K_shk := le_trans zero_le_one (le_max_left _ _)
      have hG_le : G ^ (1 - q) ≤ K_shk * tail_real R ν :=
        hK_geG.trans (le_mul_of_one_le_right hK_nn ht_ge1)
      linarith
  -- Build `CoreExhaustion` with schedule `R_of`
  obtain ⟨R_of, hR_of_mono, hR_of_ge1, hR_of_top, hR_of_tail⟩ := exists_radius_schedule γ
  let E_core : CoreExhaustion φ 0 := {
    XR := fun u ↦ XR_real (R_of u)
    Core := fun u ↦ {ν : SHKMeasure ℝ | ν ∈ XR_real (R_of u) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ν.toProbabilityMeasure.toMeasure ≤ Real.toNNReal C • γ}
    S := fun u ↦ S_amb (R_of u)
    P := fun u ↦ P_real (R_of u)
    tail := fun u ↦ tail_real (R_of u)
    Rmin := 1
    δ := Real.pi / 2
    K := K_shk
    K_nonneg := le_trans zero_le_one (le_max_left _ _)
    neverBot := hbot
    closed := fun u ↦ (isClosed_hkExhaustionXR continuous_abs (R_of u)).preimage
      SHKMeasure.lipschitzWith_toHKMeasure.continuous
    mono := fun u v huv ↦ shkExhaustionXR_mono (fun x : ℝ ↦ |x|) (hR_of_mono huv)
    core_subset := fun u _ ν hν ↦ ⟨hν.1, hdom_univ ▸ mem_univ ν⟩
    core_dense := by
      rw [hdom_univ, closure_univ]
      refine (dense_core_shk_bounded γ).closure_eq.symm.trans_subset (closure_mono ?_)
      rintro ν ⟨R, hR1, hsupp, C, hC, hdom⟩
      obtain ⟨u, hu1, huR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hR_of_top.eventually (eventually_ge_atTop R))).exists
      refine ⟨u, hu1, ?_, C, hC, hdom⟩
      change (ν.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) (R_of u))ᶜ = 0
      rw [hK_eq (R_of u)]
      exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) huR)) hsupp
    flow := fun u _ ↦ hS_amb_flow (R_of u) (zero_lt_one.trans_le (hR_of_ge1 u))
    P_mem := fun u _ ν ↦ shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ)
      (by simp [(zero_le_one.trans (hR_of_ge1 u))]) ν
    tail_nonneg := fun u ν ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    tail_tendsto := fun ν ↦ by
      have h1 : Tendsto (fun R : ℝ ↦ ((ν.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal)
          atTop (𝓝 0) := tendsto_Icc_compl_zero (ν.toProbabilityMeasure : Measure ℝ)
      have h2 : Tendsto (fun R : ℝ ↦ (γ (Icc (-R) R)ᶜ).toReal) atTop (𝓝 0) :=
        tendsto_Icc_compl_zero γ
      simpa using (h1.comp hR_of_top).add (h2.comp hR_of_top)
    trunc_dist := fun u _ ν ↦ hP_dist_sq (R_of u) (zero_le_one.trans (hR_of_ge1 u)) ν
    trunc_energy := fun u _ ν _ ↦ hP_energy (R_of u) (zero_le_one.trans (hR_of_ge1 u)) ν
    tight := by
      intro u₀ hu₀ ν₀ ⟨hν₀_R, C, hC, hν₀_dom⟩ T hT
      let D : ℝ := G ^ (1 - q) + |(φ ν₀).toReal|
      refine ⟨C + 1, D, max u₀ 1, by positivity, by positivity, le_max_left _ _, le_max_right _ _,
        ?_, ?_⟩
      · intro u v hu huv t ht
        have hu1 : 1 ≤ u := (le_max_right u₀ 1).trans hu
        have hv_pos : 0 < R_of v := zero_lt_one.trans_le (hR_of_ge1 v)
        have hν₀_v : ν₀ ∈ XR_real (R_of v) :=
          shkExhaustionXR_mono (fun x : ℝ ↦ |x|) (hR_of_mono ((le_max_left u₀ 1).trans (hu.trans huv))) hν₀_R
        have hdom_t := hS_amb_dom hv_pos hC hν₀_v hν₀_dom ht.1
        have hreal_le : (((S_amb (R_of v) t ν₀).toProbabilityMeasure : Measure ℝ)
            (Icc (-(R_of u)) (R_of u))ᶜ).toReal ≤ C * (γ (Icc (-(R_of u)) (R_of u))ᶜ).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ (Icc (-(R_of u)) (R_of u))ᶜ))
            (hdom_t (Icc (-(R_of u)) (R_of u))ᶜ)
          rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C hC] at h1
        have htail_u := hR_of_tail u hu1
        calc
          tail_real (R_of u) (S_amb (R_of v) t ν₀)
              ≤ (C + 1) * (γ (Icc (-(R_of u)) (R_of u))ᶜ).toReal := by dsimp only [tail_real]; linarith
          _ ≤ (C + 1) * (1 / u) := mul_le_mul_of_nonneg_left htail_u (by positivity)
          _ = (C + 1) / u := by ring
      · intro u _ t _
        have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb (R_of u) t ν₀)).2.1
        rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb (R_of u) t ν₀)).1] at hlo
        dsimp only [D, G]
        simp only [hφ_eq, EReal.toReal_coe]
        linarith [le_abs_self (negPowerEnergy γ q ν₀.toHKMeasure)]
  }
  obtain ⟨S, hS, huniq, hcontr, hrate_u⟩ := core_exhaustion_main E_core hlsc
  rw [hdom_univ, closure_univ] at hS huniq hcontr
  have : GeodesicSpace (SHKMeasure ℝ) := shk_geodesicSpace_real
  have hmm : FiniteEnergyMMFlow φ 0 S :=
    finiteEnergyMMFlow_of_flow hbot hlsc (prelim_rem_convexity_i_strong_weak hconv_φ) hS
  -- Stationarity of `barγ`
  have hbar_stat : ∀ t : ℝ, 0 ≤ t → S t barγ = barγ := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact hS.map_zero barγ (mem_univ barγ)
    · have hle := (hS.solution barγ (mem_univ barγ)).energy_le_initial hbot hlsc
        (hS.startsAt barγ (mem_univ barγ)) (hdom_univ ▸ mem_univ barγ) ht_pos
      have hge := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S t barγ)).2.1
      have hbar_id : (⟨⟨(γ univ)⁻¹ • γ, ⟨ENNReal.inv_mul_cancel
          (fun h ↦ by simp [h] at hG) (measure_ne_top γ univ)⟩⟩⟩ : SHKMeasure ℝ) = barγ := rfl
      rw [hbar_id] at hge
      simp only [hφ_eq, EReal.toReal_coe] at hle
      have heq := le_antisymm hle hge
      have hres := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S t barγ)).2.2 heq
      exact hres
  -- `O(1/t)` energy decay to `-G^{1 - q}` via `EVI_0` regularization against `barγ`
  have henergy_decay : ∀ ν₀ : SHKMeasure ℝ, ∀ t : ℝ, 0 < t →
      negPowerEnergy γ q (S t ν₀).toHKMeasure ≤ -(G ^ (1 - q)) + Real.pi ^ 2 / (8 * t) := by
    intro ν₀ t ht
    have hreg := (hS.solution ν₀ (mem_univ ν₀)).energy_le_of_startsAt hbot hlsc
      (hS.startsAt ν₀ (mem_univ ν₀)) (hdom_univ ▸ mem_univ barγ) ht
    have hexp0 : expWeight 0 t = t := by simp [expWeight]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, hexp0, hφ_eq, EReal.toReal_coe] at hreg
    have hbar_E : negPowerEnergy γ q barγ.toHKMeasure = -(G ^ (1 - q)) :=
      (negPowerEnergy_shk_unique_min hq0 hq1 γ hG barγ).1
    rw [hbar_E] at hreg
    have hdsq : dist ν₀ barγ ^ 2 / (2 * t) ≤ Real.pi ^ 2 / (8 * t) := by
      have h1 : dist ν₀ barγ ^ 2 ≤ (Real.pi / 2) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (SHKMeasure.sphere.dist_le_pi_div_two ν₀ barγ) 2
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * t)
      have h3 : (Real.pi / 2) ^ 2 / (2 * t) = Real.pi ^ 2 / (8 * t) := by
        field_simp [ht.ne']; ring
      linarith
    linarith
  -- Full real-radius convergence `S_amb R t (P_real R ν₀) → S t ν₀`
  have hconv_all_R : ∀ ν₀ : SHKMeasure ℝ, ∀ T : ℝ, 0 < T → ∀ η : ℝ, 0 < η →
      ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
        dist (S_amb R t (P_real R ν₀)) (S t ν₀) ≤ η := by
    intro ν₀ T hT η hη
    obtain ⟨y, ⟨R₀, hR₀1, hy_supp, C, hC, hy_dom⟩, hy_dist⟩ :=
      Metric.mem_closure_iff.mp ((dense_core_shk_bounded γ).closure_eq.symm ▸ mem_univ ν₀)
        (η / 6) (by positivity)
    let D : ℝ := G ^ (1 - q) + |(φ y).toReal|
    have hD_nn : 0 ≤ D := by positivity
    let C₂ : ℝ := Real.sqrt (compConst T 0 |Real.pi / 2| K_shk * (5 * (C + 1) + D))
    have htend_γ : Tendsto (fun R : ℝ ↦ (γ (Icc (-R) R)ᶜ).toReal) atTop (𝓝 0) :=
      tendsto_Icc_compl_zero γ
    have hrate_y : ∀ R : ℝ, R₀ ≤ R → (γ (Icc (-R) R)ᶜ).toReal ≤ 1 →
        ∀ t ∈ Icc (0 : ℝ) T, dist (S_amb R t y) (S t y) ≤ C₂ * ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ) := by
      intro R hR hγR_le1 t ht
      have hγR_pos : 0 < (γ (Icc (-R) R)ᶜ).toReal :=
        ENNReal.toReal_pos (isClosed_Icc.isOpen_compl.measure_ne_zero γ ⟨R + 1, by simp⟩) (measure_ne_top γ _)
      obtain ⟨u₀, hu₀1, hu₀R⟩ := ((eventually_ge_atTop (1 : ℝ)).and
        (hR_of_top.eventually (eventually_ge_atTop R₀))).exists
      have hy_core : y ∈ E_core.Core u₀ := by
        refine ⟨?_, C, hC, hy_dom⟩
        change (y.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) (R_of u₀))ᶜ = 0
        rw [hK_eq]
        exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hu₀R)) hy_supp
      obtain ⟨C₂', u₁, -, hu₁, -, hrate_u'⟩ := hrate_u u₀ hu₀1 y hy_core T hT
      have hlim_v : Tendsto (fun k : ℕ ↦ dist (S_amb R t y) (S_amb (R_of (k : ℝ)) t y))
          atTop (𝓝 (dist (S_amb R t y) (S t y))) := by
        have h1 : Tendsto (fun k : ℕ ↦ S_amb (R_of (k : ℝ)) t y) atTop (𝓝 (S t y)) := by
          rw [Metric.tendsto_atTop]
          intro ε' hε'
          have hpow : Tendsto (fun k : ℕ ↦ C₂' * (k : ℝ) ^ (-(1 / 6) : ℝ)) atTop (𝓝 0) := by
            simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
              tendsto_natCast_atTop_atTop).const_mul C₂'
          obtain ⟨N₀, hN₀⟩ := ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u₁)).and
            (hpow.eventually (gt_mem_nhds hε'))).exists_forall_of_atTop
          exact ⟨N₀, fun k hk ↦ (hrate_u' (k : ℝ) (hN₀ k hk).1 t ht).trans_lt (hN₀ k hk).2⟩
        exact (continuous_const.dist continuous_id).continuousAt.tendsto.comp h1
      refine le_of_tendsto hlim_v ?_
      filter_upwards [(hR_of_top.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop R)]
        with k hkR
      let R_eff : ℝ := ((γ (Icc (-R) R)ᶜ).toReal)⁻¹
      have hReff_ge1 : 1 ≤ R_eff := (one_le_inv₀ hγR_pos).mpr hγR_le1
      have hR_pos : 0 < R := zero_lt_one.trans_le (hR₀1.trans hR)
      have hRu_pos : 0 < R_of (k : ℝ) := hR_pos.trans_le hkR
      have hSR := hS_amb_flow R hR_pos
      have hSR' := hS_amb_flow (R_of (k : ℝ)) hRu_pos
      have hyR : y ∈ XR_real R := by
        change (y.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
        rw [hK_eq]
        exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hR)) hy_supp
      have hyR' : y ∈ XR_real (R_of (k : ℝ)) :=
        shkExhaustionXR_mono (fun x : ℝ ↦ |x|) hkR hyR
      have hcomp_k := hk_comparison_rate (φ := φ) (lam := 0) (δ := |Real.pi / 2|) (K := K_shk)
        (u := fun r ↦ S_amb R r y) (v := fun r ↦ S_amb (R_of (k : ℝ)) r y)
        (P := P_real R) (c₀ := (φ y).toReal - D) hD_nn hReff_ge1 (by positivity : 0 ≤ C + 1)
        (le_trans zero_le_one (le_max_left _ _))
        (by show S_amb R 0 y = S_amb (R_of (k : ℝ)) 0 y; rw [hSR.map_zero y hyR, hSR'.map_zero y hyR'])
        (fun r hr ↦ by
          refine ⟨?_, ?_⟩
          · have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb R r y)).2.1
            rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb R r y)).1] at hlo
            dsimp only [D, G]; simp only [hφ_eq, EReal.toReal_coe]
            linarith [le_abs_self (negPowerEnergy γ q y.toHKMeasure)]
          · have h1 := restrictedFlow_energy_mono hSR
              ((isClosed_hkExhaustionXR continuous_abs R).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous)
              hbot hlsc hyR (hdom_univ ▸ mem_univ y) le_rfl hr.1
            rw [hSR.map_zero y hyR] at h1
            linarith)
        (fun r hr ↦ by
          refine ⟨?_, ?_⟩
          · have hlo := (negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb (R_of (k : ℝ)) r y)).2.1
            rw [(negPowerEnergy_shk_unique_min hq0 hq1 γ hG (S_amb (R_of (k : ℝ)) r y)).1] at hlo
            dsimp only [D, G]; simp only [hφ_eq, EReal.toReal_coe]
            linarith [le_abs_self (negPowerEnergy γ q y.toHKMeasure)]
          · have h1 := restrictedFlow_energy_mono hSR'
              ((isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ))).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous)
              hbot hlsc hyR' (hdom_univ ▸ mem_univ y) le_rfl hr.1
            rw [hSR'.map_zero y hyR'] at h1
            linarith)
        (fun s r hs hsr _ ↦ restrictedFlow_energy_mono hSR'
          ((isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ))).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous)
          hbot hlsc hyR' (hdom_univ ▸ mem_univ y) hs hsr)
        (fun s hs ↦ by
          have hdom_s := hS_amb_dom hRu_pos hC hyR' hy_dom hs.1
          have hreal_le : (((S_amb (R_of (k : ℝ)) s y).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤
              C * (γ (Icc (-R) R)ᶜ).toReal := by
            have h1 := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ (Icc (-R) R)ᶜ))
              (hdom_s (Icc (-R) R)ᶜ)
            rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C hC] at h1
          have htail_le : tail_real R (S_amb (R_of (k : ℝ)) s y) ≤ (C + 1) / R_eff := by
            have hrw : (C + 1) / R_eff = (C + 1) * (γ (Icc (-R) R)ᶜ).toReal := by
              dsimp only [R_eff]; rw [div_inv_eq_mul]
            rw [hrw]; dsimp only [tail_real]; linarith
          have hd_sq := (hP_dist_sq R hR_pos.le (S_amb (R_of (k : ℝ)) s y)).trans
            (mul_le_mul_of_nonneg_left htail_le (sq_nonneg _))
          exact dist_le_abs_mul_sqrt (by positivity) hd_sq)
        (fun s hs ↦ by
          have hdom_s := hS_amb_dom hRu_pos hC hyR' hy_dom hs.1
          have hreal_le : (((S_amb (R_of (k : ℝ)) s y).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal ≤
              C * (γ (Icc (-R) R)ᶜ).toReal := by
            have h1 := ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ (Icc (-R) R)ᶜ))
              (hdom_s (Icc (-R) R)ᶜ)
            rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal C hC] at h1
          have htail_le : tail_real R (S_amb (R_of (k : ℝ)) s y) ≤ (C + 1) / R_eff := by
            have hrw : (C + 1) / R_eff = (C + 1) * (γ (Icc (-R) R)ᶜ).toReal := by
              dsimp only [R_eff]; rw [div_inv_eq_mul]
            rw [hrw]; dsimp only [tail_real]; linarith
          have htr := hP_energy R hR_pos.le (S_amb (R_of (k : ℝ)) s y)
          have htr_real := (toReal_le_of_le_add_coe hbot (hdom_univ ▸ mem_univ _) htr).2
          have hK_mul := mul_le_mul_of_nonneg_left htail_le
            (show 0 ≤ K_shk from le_trans zero_le_one (le_max_left _ _))
          linarith)
        (fun s r hs hsr _ ↦ by
          have hP_mem : P_real R (S_amb (R_of (k : ℝ)) s y) ∈ XR_real R ∩ dom φ :=
            ⟨shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hR_pos.le]) _,
              hdom_univ ▸ mem_univ _⟩
          exact restrictedFlow_expEVI hSR
            ((isClosed_hkExhaustionXR continuous_abs R).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous)
            hbot hlsc hyR hP_mem hs hsr)
        (fun s r hs hsr _ ↦ by
          have hmem := restrictedFlow_mem hSR hyR (hdom_univ ▸ mem_univ y) (hs.trans hsr.le)
          exact restrictedFlow_expEVI hSR'
            ((isClosed_hkExhaustionXR continuous_abs (R_of (k : ℝ))).preimage SHKMeasure.lipschitzWith_toHKMeasure.continuous)
            hbot hlsc hyR' ⟨shkExhaustionXR_mono (fun x : ℝ ↦ |x|) hkR hmem.1, hmem.2⟩ hs hsr)
        ht
      have hpow_eq : R_eff ^ (-(1 / 6) : ℝ) = ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ) := by
        dsimp only [R_eff]
        rw [Real.inv_rpow hγR_pos.le, ← Real.rpow_neg hγR_pos.le, neg_neg]
      rwa [hpow_eq] at hcomp_k
    have htend_P0 : Tendsto (fun R : ℝ ↦ dist (P_real R ν₀) ν₀) atTop (𝓝 0) := by
      have htail0 : Tendsto (fun R : ℝ ↦ tail_real R ν₀) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ ↦ ((ν₀.toProbabilityMeasure : Measure ℝ) (Icc (-R) R)ᶜ).toReal)
            atTop (𝓝 0) := tendsto_Icc_compl_zero (ν₀.toProbabilityMeasure : Measure ℝ)
        simpa using h1.add htend_γ
      exact tendsto_iff_dist_tendsto_zero.mp (tendsto_of_dist_le_abs_mul_sqrt htail0
        fun R (hR : 0 ≤ R) ↦
          dist_le_abs_mul_sqrt (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hP_dist_sq R hR ν₀))
    have htend_rate : Tendsto (fun R : ℝ ↦ C₂ * ((γ (Icc (-R) R)ᶜ).toReal) ^ (1 / 6 : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 6 : ℝ) ≠ 0)] using
        (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 6)).continuousAt.tendsto).comp
          htend_γ).const_mul C₂
    obtain ⟨Rs, hRs⟩ := eventually_atTop.mp
      ((eventually_ge_atTop R₀).and
        ((htend_γ.eventually (gt_mem_nhds one_pos)).and
          ((htend_P0.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))).and
            (htend_rate.eventually (gt_mem_nhds (show 0 < η / 3 by positivity))))))
    refine ⟨Rs, fun R hR t ht ↦ ?_⟩
    obtain ⟨hR_ge, hγR_lt1, hP0_lt, hrate_lt⟩ := hRs R hR
    have hγR_le1 : (γ (Icc (-R) R)ᶜ).toReal ≤ 1 := hγR_lt1.le
    have hR_pos : 0 < R := zero_lt_one.trans_le (hR₀1.trans hR_ge)
    have hSR := hS_amb_flow R hR_pos
    have hP0_mem : P_real R ν₀ ∈ XR_real R :=
      shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hR_pos.le]) ν₀
    have hyR : y ∈ XR_real R := by
      change (y.toProbabilityMeasure : Measure ℝ) (hkExhaustionSet (fun x : ℝ ↦ |x|) R)ᶜ = 0
      rw [hK_eq]
      exact measure_mono_null (compl_subset_compl.mpr (Icc_subset_Icc (by linarith) hR_ge)) hy_supp
    have t1 := isEVIFlow_dist_le hSR hP0_mem hyR ht.1
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at t1
    have t2 := hrate_y R hR_ge hγR_le1 t ht
    have t3 := hcontr y (mem_univ y) ν₀ (mem_univ ν₀) t ht.1
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at t3
    rw [dist_comm y ν₀] at t3
    have tri1 := dist_triangle (S_amb R t (P_real R ν₀)) (S_amb R t y) (S t ν₀)
    have tri2 := dist_triangle (S_amb R t y) (S t y) (S t ν₀)
    have tri3 := dist_triangle (P_real R ν₀) ν₀ y
    linarith
  -- Sublevel `EVI_{2 q b}` upgrade, sublevel/asymptotic exponential contraction, and global convergence to `barγ`
  obtain ⟨hsub_evi, hsub_contr, hasymp, htend_bar⟩ :=
    shk_global_flow_sublevel_and_asymptotic hq0 hq1 γ hconv hG F hF_mm S hS
      (fun ν₀ η₀ t ht ↦ by simpa using hcontr ν₀ (mem_univ _) η₀ (mem_univ _) t ht)
      hS_amb_flow hP_dist_sq hP_energy hconv_all_R hbar_stat henergy_decay
  refine ⟨S, hS, fun ν₀ u hu hst t ht ↦ huniq ν₀ (mem_univ _) u hu hst t ht,
    fun ν₀ η₀ t ht ↦ by simpa using hcontr ν₀ (mem_univ _) η₀ (mem_univ _) t ht,
    hmm, fun hτ ν₀ ↦ ?_, hbar_stat, henergy_decay, hsub_evi, hsub_contr, hasymp, htend_bar,
    F, fun R hR ↦ (hF_mm R hR).flow, hconv_all_R⟩
  obtain ⟨ν, hstep⟩ := weightedNegPower_shk_exists_mmStep hq0 hq1 hτ γ ν₀
  exact ⟨ν, by simpa only [← hφ_eq] using hstep⟩

end GlobalWeightedFlows

/-! ## Part 5: Concrete Unconditional Instantiations & Unconditional Discharge of Theorem 1.3 -/

section ConcreteUnconditionalFlows

/-- [on actual measures] Global HK and SHK minimizing-movement flows for admissible smooth weights, with every positive step attained, SHK sublevel contraction and convergence to the normalized reference. -/
theorem weightedNegPower_admissible_global_flows {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    {w : ℝ → ℝ} (hw : AdmissibleWeight1D q w) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    haveI := weightMeasure_isFinite hw.pos hw.integrable
    haveI := weightMeasure_isOpenPos hw.contDiff.continuous hw.pos
    have hG : 0 < (weightMeasure w univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero (weightMeasure w) univ_nonempty)
        (measure_ne_top (weightMeasure w) univ)
    (∃ S_HK : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergyHK hq0 hq1 (weightMeasure w)) 0 S_HK ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ μ₀ : HKMeasure ℝ,
        ∃ μ : HKMeasure ℝ, IsMMStep (weightedNegPowerEnergyHK hq0 hq1 (weightMeasure w)) τ μ₀ μ) ∧
    (∃ S_SHK : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergySHK hq0 hq1 (weightMeasure w)) 0 S_SHK ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ ν₀ : SHKMeasure ℝ,
        ∃ ν : SHKMeasure ℝ, IsMMStep (weightedNegPowerEnergySHK hq0 hq1 (weightMeasure w)) τ ν₀ ν) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
        negPowerEnergy (weightMeasure w) q ν.toHKMeasure ≤ -b →
        negPowerEnergy (weightMeasure w) q η.toHKMeasure ≤ -b →
        ∀ t : ℝ, 0 ≤ t → dist (S_SHK t ν) (S_SHK t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
      (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S_SHK t ν₀) atTop
        (𝓝 (normalizedRefSHK (weightMeasure w) hG)))) := by
  have : IsFiniteMeasure (weightMeasure w) := weightMeasure_isFinite hw.pos hw.integrable
  have : (weightMeasure w).IsOpenPosMeasure := weightMeasure_isOpenPos hw.contDiff.continuous hw.pos
  have hconv := weightedNegPower_stronglyGeodesicallyConvex_hk hqlo hqhi hw
  obtain ⟨S_HK, _, _, _, hmm_hk, hjko_hk, _⟩ :=
    weightedNegPower_global_hk_flow hqlo hqhi (weightMeasure w) hconv
  obtain ⟨S_SHK, _, _, _, hmm_shk, hjko_shk, _, _, _, hsub_contr, _, htend_bar, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi (weightMeasure w) hconv
  exact ⟨⟨S_HK, hmm_hk, hjko_hk⟩, ⟨S_SHK, hmm_shk, hjko_shk, hsub_contr, htend_bar⟩⟩

/-- [on actual measures] Global HK and SHK minimizing-movement flows for exp(−a|x|), including the limiting positive slope. The SHK flow contracts on negative sublevels and converges to the normalized reference. -/
theorem weightedNegPower_expAbs_global_flows {q a : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (ha0 : 0 < a) (ha : a ≤ weighted1DSharpRate q) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    haveI := (expAbsMeasure_isFinite_and_openPos ha0).1
    haveI := (expAbsMeasure_isFinite_and_openPos ha0).2
    have hG : 0 < (expAbsMeasure a univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero (expAbsMeasure a) univ_nonempty)
        (measure_ne_top (expAbsMeasure a) univ)
    (∃ S_HK : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergyHK hq0 hq1 (expAbsMeasure a)) 0 S_HK ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ μ₀ : HKMeasure ℝ,
        ∃ μ : HKMeasure ℝ, IsMMStep (weightedNegPowerEnergyHK hq0 hq1 (expAbsMeasure a)) τ μ₀ μ) ∧
    (∃ S_SHK : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergySHK hq0 hq1 (expAbsMeasure a)) 0 S_SHK ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ ν₀ : SHKMeasure ℝ,
        ∃ ν : SHKMeasure ℝ, IsMMStep (weightedNegPowerEnergySHK hq0 hq1 (expAbsMeasure a)) τ ν₀ ν) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
        negPowerEnergy (expAbsMeasure a) q ν.toHKMeasure ≤ -b →
        negPowerEnergy (expAbsMeasure a) q η.toHKMeasure ≤ -b →
        ∀ t : ℝ, 0 ≤ t → dist (S_SHK t ν) (S_SHK t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
      (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S_SHK t ν₀) atTop
        (𝓝 (normalizedRefSHK (expAbsMeasure a) hG)))) := by
  have : IsFiniteMeasure (expAbsMeasure a) := (expAbsMeasure_isFinite_and_openPos ha0).1
  have : (expAbsMeasure a).IsOpenPosMeasure := (expAbsMeasure_isFinite_and_openPos ha0).2
  have hconv := weightedNegPower_expAbs_stronglyGeodesicallyConvex_hk hqlo hqhi ha0 ha
  obtain ⟨S_HK, _, _, _, hmm_hk, hjko_hk, _⟩ :=
    weightedNegPower_global_hk_flow hqlo hqhi (expAbsMeasure a) hconv
  obtain ⟨S_SHK, _, _, _, hmm_shk, hjko_shk, _, _, _, hsub_contr, _, htend_bar, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi (expAbsMeasure a) hconv
  exact ⟨⟨S_HK, hmm_hk, hjko_hk⟩, ⟨S_SHK, hmm_shk, hjko_shk, hsub_contr, htend_bar⟩⟩

/-- [on actual measures] HK and SHK EVI flows for the smooth exponential family of E6 Theorem 1.3. -/
theorem weightedNegPower_expWeight_global_flows {q ε : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    haveI := expWeightMeasure_isFinite hε0
    (∃ S_HK : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ S_HK ∧
      FiniteEnergyMMFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 S_HK) ∧
    (∃ S_SHK : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ S_SHK ∧
      FiniteEnergyMMFlow (weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε)) 0 S_SHK) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hadm := admissibleWeight1D_smoothSqrt hqlo hqhi hε0 hε one_pos
  have heq_m : weightMeasure (fun x : ℝ ↦ Real.exp (-ε * Real.sqrt ((1 : ℝ) ^ 2 + x ^ 2))) =
      expWeightMeasure ε := by
    unfold weightMeasure expWeightMeasure
    simp only [one_pow]
  have : IsFiniteMeasure (weightMeasure (fun x : ℝ ↦ Real.exp (-ε * Real.sqrt ((1 : ℝ) ^ 2 + x ^ 2)))) :=
    weightMeasure_isFinite hadm.pos hadm.integrable
  have : IsFiniteMeasure (expWeightMeasure ε) := expWeightMeasure_isFinite hε0
  have hEqHK : weightedNegPowerEnergyHK hq0 hq1
      (weightMeasure (fun x : ℝ ↦ Real.exp (-ε * Real.sqrt ((1 : ℝ) ^ 2 + x ^ 2)))) =
      weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε) := by
    funext μ
    unfold weightedNegPowerEnergyHK
    simp only [← negPowerEnergy_eq_relaxedEnergy _ hq0 hq1, heq_m]
  have hEqSHK : weightedNegPowerEnergySHK hq0 hq1
      (weightMeasure (fun x : ℝ ↦ Real.exp (-ε * Real.sqrt ((1 : ℝ) ^ 2 + x ^ 2)))) =
      weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε) := by
    funext ν
    unfold weightedNegPowerEnergySHK
    exact congrFun hEqHK ν.toHKMeasure
  obtain ⟨⟨S_HK, hmm_hk, _⟩, ⟨S_SHK, hmm_shk, _⟩⟩ :=
    weightedNegPower_admissible_global_flows hqlo hqhi hadm
  rw [hEqHK] at hmm_hk
  rw [hEqSHK] at hmm_shk
  exact ⟨⟨S_HK, hmm_hk.flow, hmm_hk⟩, ⟨S_SHK, hmm_shk.flow, hmm_shk⟩⟩

/-- [on actual measures] At every positive time the HK total mass for the constructed smooth exponential family diverges as the weight parameter decreases to zero. -/
theorem expWeight_unconditional_hk_mass_tendsto_atTop {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    ∃ S_HK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → HKMeasure ℝ → HKMeasure ℝ,
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
        haveI := expWeightMeasure_isFinite hε0
        IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_HK ε hε0 hε)) ∧
      ∀ (μ₀ : HKMeasure ℝ) {t : ℝ}, 0 < t →
        Tendsto (fun ε : ℝ ↦
          if h : 0 < ε ∧ ε ≤ weighted1DSharpRate q then
            (((S_HK ε h.1 h.2 t μ₀).toFiniteMeasure : Measure ℝ) univ).toReal
          else 0) (𝓝[>] 0) atTop := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have ha_pos : 0 < weighted1DSharpRate q := (weighted1DSharpRate_pos_and_sq hqlo hqhi).1
  let S_HK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → HKMeasure ℝ → HKMeasure ℝ :=
    fun ε hε0 hε ↦ Classical.choose (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).1
  have hS_HK : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
      haveI := expWeightMeasure_isFinite hε0
      IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_HK ε hε0 hε) :=
    fun ε hε0 hε ↦ (Classical.choose_spec (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).1).1
  refine ⟨S_HK, hS_HK, fun μ₀ t ht ↦ ?_⟩
  let G := fun ε : ℝ ↦ ((expWeightMeasure ε) univ).toReal
  let M₀ := ((μ₀.toFiniteMeasure : Measure ℝ) univ).toReal
  let K := (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q))
  have hK : 0 < K := mul_pos (mul_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos (by positivity) _))
    (Real.rpow_pos_of_pos ht _)
  have hG : Tendsto G (𝓝[>] 0) atTop := expWeightMeasure_mass_tendsto_atTop
  have hlower : Tendsto (fun ε ↦ K * G ε ^ q + -(M₀ / (2 * t))) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop hK ((tendsto_rpow_atTop hq0).comp hG)).atTop_add tendsto_const_nhds
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [Ioo_mem_nhdsGT ha_pos, hG.eventually_ge_atTop 1,
    hlower.eventually_ge_atTop ((max 0 b) ^ q)] with ε hε hg hb
  have hcond : 0 < ε ∧ ε ≤ weighted1DSharpRate q := ⟨hε.1, hε.2.le⟩
  have : IsFiniteMeasure (expWeightMeasure ε) := expWeightMeasure_isFinite hε.1
  have hpos : 0 < G ε := zero_lt_one.trans_le hg
  have hfl := hS_HK ε hε.1 hε.2.le
  have hbound := hk_m_eps_mass_blowup_canonical hq0 hq1 (expWeightMeasure ε) hpos
    (hfl.solution μ₀ (mem_univ μ₀)) (hfl.startsAt μ₀ (mem_univ μ₀)) ht
  let M := (((S_HK ε hε.1 hε.2.le t μ₀).toFiniteMeasure : Measure ℝ) univ).toReal
  change K * G ε ^ q - M₀ / (2 * t * G ε ^ (1 - q)) ≤ M ^ q at hbound
  have hden : 2 * t ≤ 2 * t * G ε ^ (1 - q) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hg (sub_nonneg.mpr hq1.le))
  have herr := div_le_div_of_nonneg_left (show 0 ≤ M₀ from ENNReal.toReal_nonneg) (by positivity) hden
  have hpow : (max 0 b) ^ q ≤ M ^ q := by linarith
  simp only [hcond, and_self, ↓reduceDIte]
  exact (le_max_right 0 b).trans
    ((Real.rpow_le_rpow_iff (le_max_left 0 b) ENNReal.toReal_nonneg hq0).mp hpow)

/-- [on actual measures] At every positive time the SHK mass of any fixed bounded interval centred at zero vanishes along the smooth exponential family. -/
theorem expWeight_unconditional_shk_ball_mass_tendsto_zero {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    ∃ S_SHK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
        haveI := expWeightMeasure_isFinite hε0
        IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_SHK ε hε0 hε)) ∧
      ∀ (ν₀ : SHKMeasure ℝ) {t R : ℝ}, 0 < t → 0 < R →
        Tendsto (fun ε : ℝ ↦
          if h : 0 < ε ∧ ε ≤ weighted1DSharpRate q then
            (((S_SHK ε h.1 h.2 t ν₀).toProbabilityMeasure : Measure ℝ) (Icc (-R) R)).toReal
          else 0) (𝓝[>] 0) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have ha_pos : 0 < weighted1DSharpRate q := (weighted1DSharpRate_pos_and_sq hqlo hqhi).1
  let S_SHK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → SHKMeasure ℝ → SHKMeasure ℝ :=
    fun ε hε0 hε ↦ Classical.choose (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).2
  have hS_SHK : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
      haveI := expWeightMeasure_isFinite hε0
      IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_SHK ε hε0 hε) :=
    fun ε hε0 hε ↦ (Classical.choose_spec (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).2).1
  refine ⟨S_SHK, hS_SHK, fun ν₀ t R ht hR ↦ ?_⟩
  set C : ℝ := ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) / (q * (2 * Real.exp (-1)) ^ (1 - q))
  have hupper : Tendsto (fun ε : ℝ ↦ C * ε ^ (1 - q)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ C * ε ^ (1 - q)) :=
      continuous_const.mul (Real.continuous_rpow_const h1q.le)
    simpa [Real.zero_rpow h1q.ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  · filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos ha_pos)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le (min_le_left _ _)
    have hεa : ε ≤ weighted1DSharpRate q := (hε.2.trans_le (min_le_right _ _)).le
    have hcond : 0 < ε ∧ ε ≤ weighted1DSharpRate q := ⟨hε0, hεa⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have : IsFiniteMeasure (expWeightMeasure ε) := expWeightMeasure_isFinite hε0
    have hG_lo := (expWeightMeasure_toReal_bounds hε0).1
    have hG_pos : 0 < (expWeightMeasure ε univ).toReal := lt_of_lt_of_le (by positivity) hG_lo
    have hfl := hS_SHK ε hε0 hεa
    have hesc := shk_m_eps_mass_escape_canonical hq0 hq1 (expWeightMeasure ε) hG_pos
      (expWeightMeasure_le_volume hε0) (hfl.solution ν₀ (mem_univ ν₀))
      (hfl.startsAt ν₀ (mem_univ ν₀)) ht hR
    have hexp : Real.exp (-1) ≤ Real.exp (-ε) := Real.exp_le_exp.mpr (by linarith)
    have hG_ge : 2 * Real.exp (-1) / ε ≤ (expWeightMeasure ε univ).toReal :=
      (div_le_div_of_nonneg_right (by linarith) hε0.le).trans hG_lo
    have hpow_ge : (2 * Real.exp (-1) / ε) ^ (1 - q) ≤ ((expWeightMeasure ε univ).toReal) ^ (1 - q) :=
      Real.rpow_le_rpow (by positivity) hG_ge h1q.le
    have hden_ge : q * (2 * Real.exp (-1) / ε) ^ (1 - q) ≤
        q * ((expWeightMeasure ε univ).toReal) ^ (1 - q) :=
      mul_le_mul_of_nonneg_left hpow_ge hq0.le
    have hstep := div_le_div_of_nonneg_left
      (show 0 ≤ (2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t) by positivity)
      (mul_pos hq0 (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.exp (-1) / ε) _))
      hden_ge
    have hrew : ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) /
        (q * (2 * Real.exp (-1) / ε) ^ (1 - q)) = C * ε ^ (1 - q) := by
      dsimp only [C]
      rw [Real.div_rpow (by positivity) hε0.le]
      field_simp [hq0.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-1)) _).ne',
        (Real.rpow_pos_of_pos hε0 _).ne']
    linarith

end ConcreteUnconditionalFlows


/-! ## Global flows for distributional weights -/

/-- `[on actual measures]` **E6 Theorem 2.1(1)–(3) complete package for every
`DistributionalAdmissibleWeight1D q W` (`1/3 < q ≤ 1/2`):**
for `γ = exp (-W) · Leb`, establishes explicit local doubling (`LaM19` Def. 4.6), the Hölder
energy lower bound and nonpositivity, exact `HK` and `SHK` JKO step attainment for all `τ > 0`,
and global `FiniteEnergyMMFlow` on both spaces (with sublevel `(2 q b)`-contraction and
convergence to `bar γ` on `SHKMeasure ℝ`). -/
theorem weightedNegPower_distributional_global_flows {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    {W : ℝ → ℝ} (hW : DistributionalAdmissibleWeight1D q W) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
    haveI : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
    haveI : γ.IsOpenPosMeasure :=
      weightMeasure_isOpenPos (Real.continuous_exp.comp hW.lipschitz.choose_spec.continuous.neg)
        (fun _ ↦ Real.exp_pos _)
    have hG : 0 < (γ univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
    (∃ L : ℝ≥0, ∀ {M : ℝ}, 0 < M → ∀ (x : ℝ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ M →
      (γ (Metric.ball x r₂)).toReal / (γ (Metric.ball x r₁)).toReal ≤
        Real.exp (2 * (L : ℝ) * M) * (r₂ / r₁)) ∧
    (∀ μ : HKMeasure ℝ,
      -((γ univ).toReal ^ (1 - q) * ((μ.toFiniteMeasure : Measure ℝ) univ).toReal ^ q) ≤
        negPowerEnergy γ q μ ∧ negPowerEnergy γ q μ ≤ 0) ∧
    (∃ S_HK : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergyHK hq0 hq1 γ) 0 S_HK ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ μ₀ : HKMeasure ℝ,
        ∃ μ : HKMeasure ℝ, IsMMStep (weightedNegPowerEnergyHK hq0 hq1 γ) τ μ₀ μ) ∧
    (∃ S_SHK : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergySHK hq0 hq1 γ) 0 S_SHK ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ ν₀ : SHKMeasure ℝ,
        ∃ ν : SHKMeasure ℝ, IsMMStep (weightedNegPowerEnergySHK hq0 hq1 γ) τ ν₀ ν) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
        negPowerEnergy γ q ν.toHKMeasure ≤ -b → negPowerEnergy γ q η.toHKMeasure ≤ -b →
        ∀ t : ℝ, 0 ≤ t → dist (S_SHK t ν) (S_SHK t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
      (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S_SHK t ν₀) atTop (𝓝 (normalizedRefSHK γ hG)))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
  have : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
  have : γ.IsOpenPosMeasure :=
    weightMeasure_isOpenPos (Real.continuous_exp.comp hW.lipschitz.choose_spec.continuous.neg)
      (fun _ ↦ Real.exp_pos _)
  have hconv := (weightedNegPower_distributional_stronglyGeodesicallyConvex_hk hqlo hqhi hW).1
  obtain ⟨S_HK, _, _, _, hmm_hk, hjko_hk, _⟩ :=
    weightedNegPower_global_hk_flow hqlo hqhi γ hconv
  obtain ⟨S_SHK, _, _, _, hmm_shk, hjko_shk, _, _, _, hsub_contr, _, htend_bar, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi γ hconv
  refine ⟨⟨hW.lipschitz.choose, fun {M} hM x {r₁ r₂} hr₁ hr₁₂ hr₂ ↦
      (weightMeasure_expNeg_localDoubling hW.lipschitz.choose_spec hM x hr₁ hr₁₂ hr₂).2 hW.integrable⟩,
    fun μ ↦ ⟨negPowerEnergy_holder_lower γ hq0 hq1 μ, negPowerEnergy_nonpos γ q μ⟩,
    ⟨S_HK, hmm_hk, hjko_hk⟩, ⟨S_SHK, hmm_shk, hjko_shk, hsub_contr, htend_bar⟩⟩

/-- `[on actual measures]` **Concrete non-`C²` non-centered shifted exponential flows:**
for every `q ∈ (1/3, 1/2]`, `0 < a ≤ weighted1DSharpRate q`, and every center `c : ℝ`, the
shifted reference `γ = exp (-a |x - c|) · Leb` satisfies explicit local doubling with constant `a`,
exact `HK` and `SHK` JKO step attainment for all `τ > 0`, and global `FiniteEnergyMMFlow` on
both spaces (with sublevel `(2 q b)`-contraction and convergence to `bar γ` on `SHKMeasure ℝ`). -/
theorem weightedNegPower_shiftedExpAbs_global_flows {q a : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (ha0 : 0 < a) (ha : a ≤ weighted1DSharpRate q) (c : ℝ) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    let W : ℝ → ℝ := fun x ↦ a * |x - c|
    let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
    have hW := distributionalAdmissibleWeight1D_shiftedAbs hqlo hqhi ha0 ha c
    haveI : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
    haveI : γ.IsOpenPosMeasure :=
      weightMeasure_isOpenPos (Real.continuous_exp.comp hW.lipschitz.choose_spec.continuous.neg)
        (fun _ ↦ Real.exp_pos _)
    have hG : 0 < (γ univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
    (∀ {M : ℝ}, 0 < M → ∀ (x : ℝ) {r₁ r₂ : ℝ}, 0 < r₁ → r₁ ≤ r₂ → r₂ ≤ M →
      (γ (Metric.ball x r₂)).toReal / (γ (Metric.ball x r₁)).toReal ≤
        Real.exp (2 * a * M) * (r₂ / r₁)) ∧
    (∃ S_HK : ℝ → HKMeasure ℝ → HKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergyHK hq0 hq1 γ) 0 S_HK ∧
      ∀ {τ : ℝ}, 0 < τ → ∀ μ₀ : HKMeasure ℝ,
        ∃ μ : HKMeasure ℝ, IsMMStep (weightedNegPowerEnergyHK hq0 hq1 γ) τ μ₀ μ) ∧
    (∃ S_SHK : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      FiniteEnergyMMFlow (weightedNegPowerEnergySHK hq0 hq1 γ) 0 S_SHK ∧
      (∀ {τ : ℝ}, 0 < τ → ∀ ν₀ : SHKMeasure ℝ,
        ∃ ν : SHKMeasure ℝ, IsMMStep (weightedNegPowerEnergySHK hq0 hq1 γ) τ ν₀ ν) ∧
      (∀ {b : ℝ}, 0 < b → ∀ ν η : SHKMeasure ℝ,
        negPowerEnergy γ q ν.toHKMeasure ≤ -b → negPowerEnergy γ q η.toHKMeasure ≤ -b →
        ∀ t : ℝ, 0 ≤ t → dist (S_SHK t ν) (S_SHK t η) ≤ Real.exp (-(2 * q * b) * t) * dist ν η) ∧
      (∀ ν₀ : SHKMeasure ℝ, Tendsto (fun t : ℝ ↦ S_SHK t ν₀) atTop (𝓝 (normalizedRefSHK γ hG)))) := by
  have hW := distributionalAdmissibleWeight1D_shiftedAbs hqlo hqhi ha0 ha c
  have hlip : LipschitzWith ⟨a, ha0.le⟩ (fun x : ℝ ↦ a * |x - c|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left
      ((abs_abs_sub_abs_le_abs_sub (x - c) (y - c)).trans_eq (by ring_nf)) ha0.le
  obtain ⟨_, _, hHK, hSHK⟩ := weightedNegPower_distributional_global_flows hqlo hqhi hW
  exact ⟨fun {M} hM x {r₁ r₂} hr₁ hr₁₂ hr₂ ↦
    (weightMeasure_expNeg_localDoubling hlip hM x hr₁ hr₁₂ hr₂).2 hW.integrable, hHK, hSHK⟩


/-! ### Part II.2: 1D Radial Barrier `ψ(r) = -r^{2q} + q V^{1-q} r²`, Explicit `EVI_0` Flow, and Exact MM Convergence -/

private def barrierPsiReal (q V r : ℝ) : ℝ :=
  -(r ^ (2 * q)) + q * V ^ (1 - q) * r ^ 2

private def barrierPsi (q V r : ℝ) : EReal :=
  if 0 ≤ r then (barrierPsiReal q V r : EReal) else ⊤

private def barrierFlow (q V t r₀ : ℝ) : ℝ :=
  let γ₀ := 4 * q * (1 - q) * V ^ (1 - q)
  if t ≤ 0 then r₀
  else V ^ (-(1 / 2 : ℝ)) *
    (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ (1 / (2 * (1 - q)))

private theorem barrierPsiReal_hasDerivAt {q V r : ℝ} (_hq0 : 0 < q) (hr : 0 < r) :
    HasDerivAt (barrierPsiReal q V) (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) r := by
  have h1 := ((hasDerivAt_id' r).rpow_const (p := 2 * q) (Or.inl hr.ne')).fun_neg
  have h2 := ((hasDerivAt_pow 2 r).const_mul (q * V ^ (1 - q)))
  exact (h1.add h2).congr_deriv (by ring)

private theorem barrierPsiReal_deriv_strictMono {q V : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2)
    (hV : 0 < V) :
    StrictMonoOn (fun r : ℝ ↦ -2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : r₂ ^ (2 * q - 1) ≤ r₁ ^ (2 * q - 1) :=
    Real.rpow_le_rpow_of_nonpos hr₁ hlt.le (by linarith)
  have hV1q : 0 < V ^ (1 - q) := Real.rpow_pos_of_pos hV _
  have h2 : -2 * q * r₁ ^ (2 * q - 1) ≤ -2 * q * r₂ ^ (2 * q - 1) := by nlinarith
  have h3 : 2 * q * V ^ (1 - q) * r₁ < 2 * q * V ^ (1 - q) * r₂ :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  dsimp only
  linarith

private theorem barrierPsiReal_convexOn {q V : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) (hV : 0 < V) :
    ConvexOn ℝ (Ici 0) (barrierPsiReal q V) := by
  have h1 : ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ -(r ^ (2 * q))) :=
    (Real.concaveOn_rpow (by linarith : (0 : ℝ) ≤ 2 * q) (by linarith : 2 * q ≤ 1)).neg
  have h2 : ConvexOn ℝ (Ici 0) (fun r : ℝ ↦ r ^ 2) := convexOn_pow 2
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have c1 := h1.2 hx hy ha hb hab
  have c2 := h2.2 hx hy ha hb hab
  simp only [smul_eq_mul] at c1 c2 ⊢
  have hcoef : 0 ≤ q * V ^ (1 - q) := by positivity
  have c2' := mul_le_mul_of_nonneg_left c2 hcoef
  unfold barrierPsiReal
  linarith

private theorem barrierPsiReal_subgradient_le {q V r w : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2)
    (hV : 0 < V) (hr : 0 < r) (hw : 0 ≤ w) :
    (w - r) * (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) ≤
      barrierPsiReal q V w - barrierPsiReal q V r := by
  have hconv := barrierPsiReal_convexOn hq0 hqhi hV
  have hd := barrierPsiReal_hasDerivAt (V := V) hq0 hr
  have hslope : Tendsto (fun s : ℝ ↦ (barrierPsiReal q V (r + s * (w - r)) - barrierPsiReal q V r) / s)
      (𝓝[>] 0) (𝓝 ((w - r) * (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r))) := by
    have hcomp : HasDerivAt (fun s : ℝ ↦ barrierPsiReal q V (r + s * (w - r)))
        ((w - r) * (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r)) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ r + s * (w - r)) (w - r) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (w - r)).const_add r
      have hd0 : HasDerivAt (barrierPsiReal q V)
          (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) (r + 0 * (w - r)) := by
        simpa using hd
      exact (hd0.comp 0 hl).congr_deriv (mul_comm _ _)
    have h1 := hcomp.tendsto_slope_zero_right
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (barrierPsiReal q V (r + s * (w - r)) - barrierPsiReal q V r) / s ≤
        barrierPsiReal q V w - barrierPsiReal q V r := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have h1 := hconv.2 (mem_Ici.mpr hr.le) (mem_Ici.mpr hw)
      (show (0 : ℝ) ≤ 1 - s by linarith [hs.2]) hs.1.le (by ring)
    simp only [smul_eq_mul] at h1
    have hrew : (1 - s) * r + s * w = r + s * (w - r) := by ring
    rw [hrew] at h1
    rw [div_le_iff₀ hs.1]
    linarith
  exact le_of_tendsto hslope hle_ev

private theorem barrierPsi_props {q V : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) (hV : 0 < V) :
    NeverBot (barrierPsi q V) ∧
    LowerSemicontinuous (barrierPsi q V) ∧
    dom (barrierPsi q V) = Ici 0 ∧
    WeaklyGeodesicallyConvex (barrierPsi q V) 0 := by
  have hbot : NeverBot (barrierPsi q V) := fun r ↦ by
    unfold barrierPsi; split_ifs <;> simp
  have hdom : dom (barrierPsi q V) = Ici 0 := by
    ext r; simp only [dom, mem_ofPred_eq, barrierPsi, mem_Ici]
    split_ifs with hr <;> simp [hr]
  have hcont_real : ContinuousOn (barrierPsiReal q V) (Ici 0) := by
    unfold barrierPsiReal
    refine ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).neg).add
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hlsc : LowerSemicontinuous (barrierPsi q V) := by
    intro r y hy
    by_cases hr : 0 ≤ r
    · simp only [barrierPsi, hr, ↓reduceIte] at hy
      have hopen : IsOpen {z : ℝ | y < barrierPsi q V z} := by
        rw [isOpen_iff_mem_nhds]
        intro z hz
        by_cases hz0 : 0 ≤ z
        · simp only [mem_ofPred_eq, barrierPsi, hz0, ↓reduceIte] at hz
          obtain ⟨y', hy_lt, hy'_lt⟩ := exists_between hz
          induction y' with
          | bot => exact absurd hy_lt (not_lt_of_ge bot_le)
          | top => exact absurd hy'_lt (not_lt_of_ge le_top)
          | coe c =>
            have hc_lt : c < barrierPsiReal q V z := EReal.coe_lt_coe_iff.mp hy'_lt
            have hnhds := (hcont_real z hz0).tendsto.eventually (lt_mem_nhds hc_lt)
            rw [eventually_nhdsWithin_iff] at hnhds
            filter_upwards [hnhds] with u hu
            by_cases hu0 : 0 ≤ u
            · simp only [barrierPsi, hu0, ↓reduceIte]
              exact hy_lt.trans (EReal.coe_lt_coe_iff.mpr (hu hu0))
            · simp only [barrierPsi, hu0, ↓reduceIte]
              exact hy_lt.trans (EReal.coe_lt_top _)
        · have hneg : z < 0 := lt_of_not_ge hz0
          filter_upwards [gt_mem_nhds hneg] with u hu
          have hu0 : ¬ 0 ≤ u := not_le.mpr hu
          simp only [barrierPsi, hu0, ↓reduceIte]
          by_cases hyt : y = ⊤
          · subst hyt; exact absurd hy (not_lt_of_ge le_top)
          · exact lt_top_iff_ne_top.mpr hyt
      exact hopen.mem_nhds (by simp [barrierPsi, hr, hy])
    · have hneg : r < 0 := lt_of_not_ge hr
      filter_upwards [gt_mem_nhds hneg] with u hu
      have hu0 : ¬ 0 ≤ u := not_le.mpr hu
      simp only [barrierPsi, hr, hu0, ↓reduceIte] at hy ⊢
      exact hy
  have hconv : WeaklyGeodesicallyConvex (barrierPsi q V) 0 := by
    intro x hx y hy
    rw [hdom] at hx hy
    let σ : ℝ → ℝ := fun t ↦ (1 - t) * x + t * y
    have hgeod : IsGeodesic σ := ⟨fun s _ t _ ↦ by
      simp only [σ, Real.dist_eq, sub_zero, zero_mul, add_zero, zero_add, sub_self, one_mul]
      have h1 : (1 - s) * x + s * y - ((1 - t) * x + t * y) = (s - t) * (y - x) := by ring
      rw [h1, abs_mul, abs_sub_comm y x, abs_sub_comm s t]⟩
    refine ⟨σ, ⟨hgeod, by simp [σ], by simp [σ]⟩, ?_⟩
    intro a ha b hb _ _ θ hθ
    have hσ_nn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ σ t :=
      add_nonneg (mul_nonneg (by linarith [ht.2]) hx) (mul_nonneg ht.1 hy)
    have hmid : σ ((1 - θ) * a + θ * b) = (1 - θ) * σ a + θ * σ b := by dsimp only [σ]; ring
    have hmem : (1 - θ) * a + θ * b ∈ Icc (0 : ℝ) 1 :=
      ⟨add_nonneg (mul_nonneg (by linarith [hθ.2]) ha.1) (mul_nonneg hθ.1 hb.1),
        by nlinarith [ha.2, hb.2, hθ.1, hθ.2]⟩
    simp only [barrierPsi, hσ_nn a ha, hσ_nn b hb, hσ_nn _ hmem, ↓reduceIte,
      zero_div, zero_mul, sub_zero, EReal.toReal_coe, EReal.coe_le_coe_iff]
    rw [hmid]
    simpa [smul_eq_mul] using (barrierPsiReal_convexOn hq0 hqhi hV).2 (hσ_nn a ha) (hσ_nn b hb)
      (by linarith [hθ.2]) hθ.1 (by ring)
  exact ⟨hbot, hlsc, hdom, hconv⟩

/-- Explicit global `EVI_0` flow for `barrierPsi q V` on `Ici 0`. -/
private theorem barrierFlow_isEVIFlow {q V : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) (hV : 0 < V) :
    IsEVIFlow (barrierPsi q V) 0 (Ici 0) (barrierFlow q V) := by
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  let γ₀ : ℝ := 4 * q * (1 - q) * V ^ (1 - q)
  have hγ₀ : 0 < γ₀ := by positivity
  let p : ℝ := 1 / (2 * (1 - q))
  have hp_pos : 0 < p := by positivity
  have hw_pos (r₀ t : ℝ) (hr₀ : 0 ≤ r₀) (ht : 0 < t) :
      0 < 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t) := by
    have hexp_lt1 : Real.exp (-γ₀ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hw₀ : 0 ≤ (V * r₀ ^ 2) ^ (1 - q) := Real.rpow_nonneg (mul_nonneg hV.le (sq_nonneg _)) _
    have hsplit : 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t) =
        (1 - Real.exp (-γ₀ * t)) + (V * r₀ ^ 2) ^ (1 - q) * Real.exp (-γ₀ * t) := by ring
    rw [hsplit]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hexp_lt1) (mul_nonneg hw₀ (Real.exp_pos _).le)
  have hflow_pos (r₀ t : ℝ) (hr₀ : 0 ≤ r₀) (ht : 0 < t) : 0 < barrierFlow q V t r₀ := by
    unfold barrierFlow
    simp only [not_le.mpr ht, ↓reduceIte]
    exact mul_pos (Real.rpow_pos_of_pos hV _) (Real.rpow_pos_of_pos (hw_pos r₀ t hr₀ ht) _)
  have hflow_nn (r₀ t : ℝ) (hr₀ : 0 ≤ r₀) : 0 ≤ barrierFlow q V t r₀ := by
    by_cases ht : t ≤ 0
    · unfold barrierFlow; simp only [ht, ↓reduceIte]; exact hr₀
    · exact (hflow_pos r₀ t hr₀ (lt_of_not_ge ht)).le
  have hflow_ode (r₀ t : ℝ) (hr₀ : 0 ≤ r₀) (ht : 0 < t) :
      HasDerivAt (fun s ↦ barrierFlow q V s r₀)
        (-(-2 * q * barrierFlow q V t r₀ ^ (2 * q - 1) +
          2 * q * V ^ (1 - q) * barrierFlow q V t r₀)) t := by
    let w : ℝ → ℝ := fun s ↦ 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * s)
    let g : ℝ → ℝ := fun s ↦ V ^ (-(1 / 2 : ℝ)) * w s ^ p
    have hw_t : 0 < w t := hw_pos r₀ t hr₀ ht
    have hdw : HasDerivAt w (γ₀ * (1 - w t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ₀ * s)) (-γ₀ * Real.exp (-γ₀ * t)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ -γ₀ * s) (-γ₀) t := by
          simpa using (hasDerivAt_id' t).const_mul (-γ₀)
        simpa [mul_comm] using ha.exp
      have h2 := ((h1.const_mul (1 - (V * r₀ ^ 2) ^ (1 - q))).const_sub 1)
      exact h2.congr_deriv (by dsimp only [w]; ring)
    have hdg : HasDerivAt g (V ^ (-(1 / 2 : ℝ)) * (p * w t ^ (p - 1) * (γ₀ * (1 - w t)))) t :=
      ((hdw.rpow_const (p := p) (Or.inl hw_t.ne')).const_mul (V ^ (-(1 / 2 : ℝ)))).congr_deriv (by ring)
    have heq_ev : (fun s ↦ barrierFlow q V s r₀) =ᶠ[𝓝 t] g := by
      filter_upwards [lt_mem_nhds ht] with s hs
      unfold barrierFlow
      simp only [not_le.mpr hs, ↓reduceIte]; rfl
    have hdg' := hdg.congr_of_eventuallyEq heq_ev
    have hval_eq : barrierFlow q V t r₀ = V ^ (-(1 / 2 : ℝ)) * w t ^ p := by
      unfold barrierFlow; simp only [not_le.mpr ht, ↓reduceIte]; rfl
    refine hdg'.congr_deriv ?_
    rw [hval_eq]
    have hpγ : p * γ₀ = 2 * q * V ^ (1 - q) := by
      dsimp only [p, γ₀]; field_simp [h1q.ne']; ring
    have hV_pow1 : V ^ (-(1 / 2 : ℝ)) * V ^ (1 - q) = V ^ (1 / 2 - q) := by
      rw [← Real.rpow_add hV]; congr 1; ring
    have hV_pow2 : (V ^ (-(1 / 2 : ℝ))) ^ (2 * q - 1) = V ^ (1 / 2 - q) := by
      rw [← Real.rpow_mul hV.le]; congr 1; ring
    have hw_pow : (w t ^ p) ^ (2 * q - 1) = w t ^ (p - 1) := by
      rw [← Real.rpow_mul hw_t.le]
      congr 1; dsimp only [p]; field_simp [h1q.ne']; ring
    have hprod_pow : (V ^ (-(1 / 2 : ℝ)) * w t ^ p) ^ (2 * q - 1) = V ^ (1 / 2 - q) * w t ^ (p - 1) := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hV _).le (Real.rpow_pos_of_pos hw_t _).le,
        hV_pow2, hw_pow]
    have hL : V ^ (-(1 / 2 : ℝ)) * (p * w t ^ (p - 1) * (γ₀ * (1 - w t))) =
        2 * q * V ^ (1 / 2 - q) * (w t ^ (p - 1) - w t ^ p) := by
      have hw_mul : w t ^ (p - 1) * w t = w t ^ p := by
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hw_t, Real.rpow_one]
      calc V ^ (-(1 / 2 : ℝ)) * (p * w t ^ (p - 1) * (γ₀ * (1 - w t)))
          = V ^ (-(1 / 2 : ℝ)) * (p * γ₀) * (w t ^ (p - 1) - w t ^ (p - 1) * w t) := by ring
        _ = V ^ (-(1 / 2 : ℝ)) * (2 * q * V ^ (1 - q)) * (w t ^ (p - 1) - w t ^ p) := by
            rw [hpγ, hw_mul]
        _ = 2 * q * (V ^ (-(1 / 2 : ℝ)) * V ^ (1 - q)) * (w t ^ (p - 1) - w t ^ p) := by ring
        _ = 2 * q * V ^ (1 / 2 - q) * (w t ^ (p - 1) - w t ^ p) := by rw [hV_pow1]
    have hR : -(-2 * q * (V ^ (-(1 / 2 : ℝ)) * w t ^ p) ^ (2 * q - 1) +
        2 * q * V ^ (1 - q) * (V ^ (-(1 / 2 : ℝ)) * w t ^ p)) =
        2 * q * V ^ (1 / 2 - q) * (w t ^ (p - 1) - w t ^ p) := by
      rw [hprod_pow]
      calc -(-2 * q * (V ^ (1 / 2 - q) * w t ^ (p - 1)) +
              2 * q * V ^ (1 - q) * (V ^ (-(1 / 2 : ℝ)) * w t ^ p))
          = 2 * q * V ^ (1 / 2 - q) * w t ^ (p - 1) -
              2 * q * (V ^ (-(1 / 2 : ℝ)) * V ^ (1 - q)) * w t ^ p := by ring
        _ = 2 * q * V ^ (1 / 2 - q) * (w t ^ (p - 1) - w t ^ p) := by rw [hV_pow1]; ring
    rw [hL, hR]
  have hmaps : ∀ t : ℝ, 0 ≤ t → MapsTo (barrierFlow q V t) (Ici 0) (Ici 0) :=
    fun t _ r₀ hr₀ ↦ hflow_nn r₀ t hr₀
  have hzero : ∀ r₀ ∈ Ici (0 : ℝ), barrierFlow q V 0 r₀ = r₀ := fun r₀ _ ↦ by
    unfold barrierFlow; simp only [le_rfl, ↓reduceIte]
  have hsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ r₀ ∈ Ici (0 : ℝ),
      barrierFlow q V (s + t) r₀ = barrierFlow q V s (barrierFlow q V t r₀) := by
    intro s t hs ht r₀ hr₀
    rcases hs.eq_or_lt with rfl | hs_pos
    · rw [zero_add, hzero _ (hflow_nn r₀ t hr₀)]
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [add_zero, hzero r₀ hr₀]
    unfold barrierFlow
    simp only [not_le.mpr (add_pos hs_pos ht_pos), not_le.mpr hs_pos, not_le.mpr ht_pos, ↓reduceIte]
    congr 1
    congr 1
    have hwt : 0 < 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t) := hw_pos r₀ t hr₀ ht_pos
    have hsq : V * (V ^ (-(1 / 2 : ℝ)) * (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ p) ^ 2 =
        (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ (1 / (1 - q)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hV.le, ← Real.rpow_mul_natCast hwt.le]
      have hVcancel : V * V ^ (-(1 / 2 : ℝ) * (2 : ℕ)) = 1 := by
        norm_num; rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hV.ne'
      rw [← mul_assoc, hVcancel, one_mul]
      congr 1; dsimp only [p]; norm_num; field_simp [h1q.ne']
    have hpow_back : (V * (V ^ (-(1 / 2 : ℝ)) *
        (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ p) ^ 2) ^ (1 - q) =
        1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t) := by
      rw [hsq, ← Real.rpow_mul hwt.le, one_div_mul_cancel h1q.ne', Real.rpow_one]
    change 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * (s + t)) =
      1 - (1 - (V * (V ^ (-(1 / 2 : ℝ)) *
        (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ p) ^ 2) ^ (1 - q)) *
        Real.exp (-γ₀ * s)
    rw [hpow_back]
    have hexp : Real.exp (-γ₀ * (s + t)) = Real.exp (-γ₀ * t) * Real.exp (-γ₀ * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hcont_space : ∀ t : ℝ, 0 ≤ t → ContinuousOn (barrierFlow q V t) (Ici 0) := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact continuousOn_id.congr fun r₀ hr₀ ↦ hzero r₀ hr₀
    · refine ContinuousOn.congr ?_ (fun r₀ _ ↦ by unfold barrierFlow; simp only [not_le.mpr ht_pos, ↓reduceIte]; rfl)
      intro r₀ hr₀
      have h1 : ContinuousOn (fun r : ℝ ↦ 1 - (1 - (V * r ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) (Ici 0) := by
        refine continuousOn_const.sub ((continuousOn_const.sub ?_).mul continuousOn_const)
        exact (continuousOn_const.mul (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr h1q.le
      exact (continuousWithinAt_const.mul ((h1 r₀ hr₀).rpow_const (Or.inl (hw_pos r₀ t hr₀ ht_pos).ne')))
  have hstarts : ∀ r₀ ∈ Ici (0 : ℝ), StartsAt (fun t ↦ barrierFlow q V t r₀) r₀ := by
    intro r₀ hr₀
    have hlim_w : Tendsto (fun t : ℝ ↦ 1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t))
        (𝓝[>] 0) (𝓝 ((V * r₀ ^ 2) ^ (1 - q))) := by
      have h0 : Tendsto (fun t : ℝ ↦ -γ₀ * t) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ -γ₀ * t) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-γ₀ * t)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 1 - (V * r₀ ^ 2) ^ (1 - q))).mul h1)
      simpa using h2
    have hpow_r₀ : V ^ (-(1 / 2 : ℝ)) * ((V * r₀ ^ 2) ^ (1 - q)) ^ p = r₀ := by
      rw [← Real.rpow_mul (mul_nonneg hV.le (sq_nonneg _))]
      have hexp : (1 - q) * p = 1 / 2 := by dsimp only [p]; field_simp [h1q.ne']
      rw [hexp, Real.mul_rpow hV.le (sq_nonneg _), ← mul_assoc, ← Real.rpow_add hV,
        neg_add_cancel, Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr₀]
    have hlim_g : Tendsto (fun t : ℝ ↦ V ^ (-(1 / 2 : ℝ)) *
        (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ p) (𝓝[>] 0) (𝓝 r₀) := by
      have h1 : Tendsto (fun t : ℝ ↦ V ^ (-(1 / 2 : ℝ)) *
          (1 - (1 - (V * r₀ ^ 2) ^ (1 - q)) * Real.exp (-γ₀ * t)) ^ p)
          (𝓝[>] 0) (𝓝 (V ^ (-(1 / 2 : ℝ)) * ((V * r₀ ^ 2) ^ (1 - q)) ^ p)) :=
        tendsto_const_nhds.mul (((Real.continuous_rpow_const hp_pos.le).tendsto _).comp hlim_w)
      rwa [hpow_r₀] at h1
    refine hlim_g.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    unfold barrierFlow; simp only [not_le.mpr ht_pos, ↓reduceIte]; rfl
  have hsol : ∀ r₀ ∈ Ici (0 : ℝ), IsEVISolution (barrierPsi q V) 0 (fun t ↦ barrierFlow q V t r₀) := by
    intro r₀ hr₀
    have hdom := (barrierPsi_props hq0 hqhi hV).2.2.1
    have hcont_t : ContinuousOn (fun t ↦ barrierFlow q V t r₀) (Ioi 0) :=
      fun t ht ↦ (hflow_ode r₀ t hr₀ ht).continuousAt.continuousWithinAt
    refine ⟨fun t ht ↦ by rw [hdom]; exact hflow_nn r₀ t hr₀, hcont_t, ?_, ?_, Subset.rfl⟩
    · intro s t hs hst
      have hcont_psi : ContinuousOn (fun r ↦ (barrierPsi q V (barrierFlow q V r r₀)).toReal) (Icc s t) := by
        have h1 : ContinuousOn (fun r ↦ barrierPsiReal q V (barrierFlow q V r r₀)) (Icc s t) := by
          unfold barrierPsiReal
          have hu := hcont_t.mono (fun r (hr : r ∈ Icc s t) ↦ lt_of_lt_of_le hs hr.1)
          exact ((hu.rpow_const fun _ _ ↦ Or.inr (by linarith)).neg).add (continuousOn_const.mul (hu.pow 2))
        refine h1.congr fun r _ ↦ ?_
        simp only [barrierPsi, hflow_nn r₀ r hr₀, ↓reduceIte, EReal.toReal_coe]
      exact hcont_psi.intervalIntegrable_of_Icc hst
    · intro w hw s t hs hst
      rw [hdom] at hw
      unfold EVIInequality
      simp only [zero_div, zero_mul, add_zero, Real.dist_eq, sq_abs]
      let u : ℝ → ℝ := fun r ↦ barrierFlow q V r r₀
      have hF_deriv : ∀ r ∈ uIcc s t,
          HasDerivAt (fun x ↦ 1 / 2 * (u x - w) ^ 2)
            ((u r - w) * (-(-2 * q * u r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * u r))) r := by
        intro r hr
        rw [uIcc_of_le hst.le] at hr
        have hd := (hflow_ode r₀ r hr₀ (lt_of_lt_of_le hs hr.1)).sub_const w
        exact ((hd.fun_pow 2).const_mul (1 / 2)).congr_deriv (by ring)
      have hF'_cont : ContinuousOn (fun r ↦
          (u r - w) * (-(-2 * q * u r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * u r))) (Icc s t) := by
        have hu := hcont_t.mono (fun r (hr : r ∈ Icc s t) ↦ lt_of_lt_of_le hs hr.1)
        refine (hu.sub continuousOn_const).mul ?_
        refine (((continuousOn_const.mul
          (hu.rpow_const fun r (hr : r ∈ Icc s t) ↦ Or.inl (hflow_pos r₀ r hr₀ (lt_of_lt_of_le hs hr.1)).ne')).add
          (continuousOn_const.mul hu)).neg)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        (hF'_cont.intervalIntegrable_of_Icc hst.le)
      have hpsi_cont : ContinuousOn (fun r ↦ (barrierPsi q V (u r)).toReal) (Icc s t) := by
        have hu := hcont_t.mono (fun r (hr : r ∈ Icc s t) ↦ lt_of_lt_of_le hs hr.1)
        have h1 : ContinuousOn (fun r ↦ barrierPsiReal q V (u r)) (Icc s t) :=
          ((hu.rpow_const fun _ _ ↦ Or.inr (by linarith)).neg).add (continuousOn_const.mul (hu.pow 2))
        refine h1.congr fun r _ ↦ ?_
        dsimp only [u]; simp only [barrierPsi, hflow_nn r₀ r hr₀, ↓reduceIte, EReal.toReal_coe]
      rw [← hftc, ← intervalIntegral.integral_add (hF'_cont.intervalIntegrable_of_Icc hst.le)
          (hpsi_cont.intervalIntegrable_of_Icc hst.le)]
      have hconst : (t - s) * (barrierPsi q V w).toReal =
          ∫ _ in s..t, (barrierPsi q V w).toReal := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hst.le
        ((hF'_cont.intervalIntegrable_of_Icc hst.le).add (hpsi_cont.intervalIntegrable_of_Icc hst.le))
        intervalIntegrable_const fun r hr ↦ ?_
      have hw0 : 0 ≤ w := mem_Ici.mp hw
      have hpsi_u : (barrierPsi q V (u r)).toReal = barrierPsiReal q V (u r) := by
        dsimp only [u]; simp only [barrierPsi, hflow_nn r₀ r hr₀, ↓reduceIte, EReal.toReal_coe]
      have hpsi_w : (barrierPsi q V w).toReal = barrierPsiReal q V w := by
        simp only [barrierPsi, hw0, ↓reduceIte, EReal.toReal_coe]
      rw [hpsi_u, hpsi_w]
      have hsub := barrierPsiReal_subgradient_le hq0 hqhi hV
        (hflow_pos r₀ r hr₀ (lt_of_lt_of_le hs hr.1)) hw
      have hrew : (u r - w) * (-(-2 * q * u r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * u r)) =
          (w - u r) * (-2 * q * u r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * u r) := by ring
      linarith
  exact ⟨hmaps, hzero, hsemi, hcont_space, hsol, hstarts⟩

/-- Exact 1D proximal step for `barrierPsi q V` preserves `[0, V^{-1/2})` and gives the strict
step inequality needed by `shk_negPower_oneStep_lower_creation` and
`shk_negPower_oneStep_lower_positive`. -/
private theorem barrierPsi_exists_mmStep_lt_eq {q V τ r₀ : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2)
    (hV : 0 < V) (hτ : 0 < τ) (hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < V ^ (-(1 / 2 : ℝ))) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < V ^ (-(1 / 2 : ℝ)) ∧
      IsMMStep (barrierPsi q V) τ r₀ r₁ ∧
      ∀ r : ℝ, 0 < r → r < r₁ →
        -q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q) < 0 ∧
        r * (1 + 2 * τ * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q))) < r₀ := by
  let rstar : ℝ := V ^ (-(1 / 2 : ℝ))
  have hrstar_pos : 0 < rstar := Real.rpow_pos_of_pos hV _
  have hV_rstar : rstar ^ (2 * q - 1) = V ^ (1 - q) * rstar := by
    dsimp only [rstar]
    rw [← Real.rpow_mul hV.le, ← Real.rpow_add hV]
    congr 1; ring
  have hderiv_rstar : -2 * q * rstar ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * rstar = 0 := by
    rw [hV_rstar]; ring
  let f : ℝ → ℝ := fun r ↦ barrierPsiReal q V r + (r - r₀) ^ 2 / (2 * τ)
  have hf_cont : ContinuousOn f (Icc 0 rstar) := by
    unfold f barrierPsiReal
    refine (((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).neg).add
      (continuousOn_const.mul (continuousOn_id.pow 2))).add
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const (2 * τ))
  obtain ⟨r₁, hr₁_mem, hr₁_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hrstar_pos.le⟩ hf_cont
  -- `r₁` is a global minimizer on `[0, ∞)` since `f` increases on `[rstar, ∞)`
  have hf_ge_rstar : ∀ r : ℝ, rstar ≤ r → f rstar ≤ f r := by
    intro r hr
    have hpsi_le : barrierPsiReal q V rstar ≤ barrierPsiReal q V r := by
      have h1 := barrierPsiReal_subgradient_le hq0 hqhi hV hrstar_pos (hrstar_pos.le.trans hr)
      rw [hderiv_rstar, mul_zero] at h1
      linarith
    have hquad_le : (rstar - r₀) ^ 2 / (2 * τ) ≤ (r - r₀) ^ 2 / (2 * τ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    dsimp only [f]; linarith
  have hstep : IsMMStep (barrierPsi q V) τ r₀ r₁ := by
    intro z
    by_cases hz : 0 ≤ z
    · simp only [mmFunctional, barrierPsi, hr₁_mem.1, hz, ↓reduceIte, ← EReal.coe_add,
        EReal.coe_le_coe_iff, Real.dist_eq, sq_abs]
      have hsq1 : (r₀ - r₁) ^ 2 = (r₁ - r₀) ^ 2 := by ring
      have hsq2 : (r₀ - z) ^ 2 = (z - r₀) ^ 2 := by ring
      rw [hsq1, hsq2]
      by_cases hzr : z ≤ rstar
      · exact hr₁_min ⟨hz, hzr⟩
      · push Not at hzr
        have h1 : f r₁ ≤ f rstar := hr₁_min ⟨hrstar_pos.le, le_rfl⟩
        exact h1.trans (hf_ge_rstar z hzr.le)
    · simp only [mmFunctional, barrierPsi, hz, ↓reduceIte]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  -- `0 < r₁` (testing small `δ > 0`)
  have hr₁_pos : 0 < r₁ := by
    by_contra h0
    have hr₁_eq0 : r₁ = 0 := le_antisymm (le_of_not_gt h0) hr₁_mem.1
    let C : ℝ := q * V ^ (1 - q) + 1 / (2 * τ)
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (min rstar 1) (1 / (2 * C))
    have hδ_pos : 0 < δ := lt_min (lt_min hrstar_pos zero_lt_one) (by positivity)
    have hδ_le_rstar : δ ≤ rstar := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_leC : δ ≤ 1 / (2 * C) := min_le_right _ _
    have hδ_pow : δ ≤ δ ^ (2 * q) := by
      calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
        _ ≤ δ ^ (2 * q) := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 (by linarith)
    have hf0 : f 0 = r₀ ^ 2 / (2 * τ) := by
      dsimp only [f, barrierPsiReal]; rw [Real.zero_rpow (by linarith)]; ring
    have hfδ_lt : f δ < f 0 := by
      rw [hf0]
      dsimp only [f, barrierPsiReal]
      have h1 : (δ - r₀) ^ 2 / (2 * τ) - r₀ ^ 2 / (2 * τ) =
          δ ^ 2 / (2 * τ) - δ * r₀ / τ := by field_simp [hτ.ne']; ring
      have h2 : 0 ≤ δ * r₀ / τ := by positivity
      have h3 : C * δ ^ 2 ≤ δ / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hδ_leC (mul_nonneg hC_pos.le hδ_pos.le)
        have hR : C * δ * (1 / (2 * C)) = δ / 2 := by field_simp [hC_pos.ne']
        nlinarith
      have hCeq : q * V ^ (1 - q) * δ ^ 2 + δ ^ 2 / (2 * τ) = C * δ ^ 2 := by dsimp only [C]; ring
      linarith
    have hle : f r₁ ≤ f δ := hr₁_min ⟨hδ_pos.le, hδ_le_rstar⟩
    rw [hr₁_eq0] at hle
    linarith
  -- `r₁ < rstar` (derivative of `f` at `rstar` is `(rstar - r₀) / τ > 0`)
  have hr₁_lt : r₁ < rstar := by
    by_contra hge
    have hr₁_eq : r₁ = rstar := le_antisymm hr₁_mem.2 (le_of_not_gt hge)
    have hf_d : HasDerivAt f ((rstar - r₀) / τ) rstar := by
      have h1 := barrierPsiReal_hasDerivAt (V := V) hq0 hrstar_pos
      have h2 : HasDerivAt (fun r ↦ (r - r₀) ^ 2 / (2 * τ)) ((rstar - r₀) / τ) rstar := by
        have ha := (((hasDerivAt_id' rstar).sub_const r₀).fun_pow 2).div_const (2 * τ)
        exact ha.congr_deriv (by field_simp [hτ.ne']; ring)
      exact (h1.add h2).congr_deriv (by rw [hderiv_rstar, zero_add])
    have hpos_d : 0 < (rstar - r₀) / τ := div_pos (by linarith) hτ
    have hslope := hf_d.tendsto_slope_zero_left
    have hev := hslope.eventually (lt_mem_nhds hpos_d)
    have hsmall : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ioo (-rstar) 0 := Ioo_mem_nhdsLT (neg_lt_zero.mpr hrstar_pos)
    obtain ⟨s, ⟨hs_lo, hs_neg⟩, hs_pos⟩ := (hsmall.and hev).exists
    have hmem : rstar + s ∈ Icc 0 rstar := ⟨by linarith, by linarith⟩
    have hmin_s : f rstar ≤ f (rstar + s) := by
      have h := hr₁_min hmem
      rwa [hr₁_eq] at h
    simp only [smul_eq_mul] at hs_pos
    have hle0 : s⁻¹ * (f (rstar + s) - f rstar) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hs_neg.le) (sub_nonneg.mpr hmin_s)
    linarith
  -- First-order optimality `f'(r₁) = 0`
  have hf_d_r1 : HasDerivAt f
      ((-2 * q * r₁ ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r₁) + (r₁ - r₀) / τ) r₁ := by
    have h1 := barrierPsiReal_hasDerivAt (V := V) hq0 hr₁_pos
    have h2 : HasDerivAt (fun r ↦ (r - r₀) ^ 2 / (2 * τ)) ((r₁ - r₀) / τ) r₁ := by
      have ha := (((hasDerivAt_id' r₁).sub_const r₀).fun_pow 2).div_const (2 * τ)
      exact ha.congr_deriv (by field_simp [hτ.ne']; ring)
    exact h1.add h2
  have hloc_min : IsLocalMin f r₁ := by
    filter_upwards [Ioo_mem_nhds hr₁_pos hr₁_lt] with r hr
    exact hr₁_min ⟨hr.1.le, hr.2.le⟩
  have hzero_d : (-2 * q * r₁ ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r₁) + (r₁ - r₀) / τ = 0 :=
    hloc_min.hasDerivAt_eq_zero hf_d_r1
  have hr₁_eq_r₀ : r₁ + τ * (-2 * q * r₁ ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r₁) = r₀ := by
    have hmul := congrArg (fun z ↦ τ * z) hzero_d
    have hrew : τ * ((-2 * q * r₁ ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r₁) + (r₁ - r₀) / τ) =
        r₁ - r₀ + τ * (-2 * q * r₁ ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r₁) := by
      field_simp [hτ.ne']; ring
    linarith
  refine ⟨r₁, hr₁_pos, hr₁_lt, hstep, fun r hr_pos hr_lt ↦ ?_⟩
  have hr_pow : r * (r ^ 2) ^ (q - 1) = r ^ (2 * q - 1) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr_pos]
    congr 1; norm_num; ring
  have hsub_neg : -q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q) < 0 := by
    have h1 := barrierPsiReal_deriv_strictMono hq0 hqhi hV hr_pos hrstar_pos (hr_lt.trans hr₁_lt)
    dsimp only at h1
    rw [hderiv_rstar] at h1
    have h2 : -2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r =
        2 * r * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q)) := by
      calc -2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r
          = -2 * q * (r * (r ^ 2) ^ (q - 1)) + 2 * q * V ^ (1 - q) * r := by rw [hr_pow]
        _ = 2 * r * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q)) := by ring
    rw [h2] at h1
    exact neg_of_mul_neg_right h1 (by positivity)
  have hstep_lt : r * (1 + 2 * τ * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q))) < r₀ := by
    have h1 := barrierPsiReal_deriv_strictMono hq0 hqhi hV hr_pos hr₁_pos hr_lt
    have h2 : r * (1 + 2 * τ * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q))) =
        r + τ * (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) := by
      calc r * (1 + 2 * τ * (-q * (r ^ 2) ^ (q - 1) + q * V ^ (1 - q)))
          = r + τ * (-2 * q * (r * (r ^ 2) ^ (q - 1)) + 2 * q * V ^ (1 - q) * r) := by ring
        _ = r + τ * (-2 * q * r ^ (2 * q - 1) + 2 * q * V ^ (1 - q) * r) := by rw [hr_pow]
    rw [h2]
    nlinarith
  exact ⟨hsub_neg, hstep_lt⟩

/-! ### Part II.3: Lower Domination Closedness, Density Conversion, and Universal Floor `(2.3)` -/

/-- Portmanteau closedness of lower measure domination `c • γ ≤ ν` along converging `SHKMeasure ℝ`
sequences (with varying constants `c_k → c`). -/
private theorem shk_lower_domination_of_tendsto (γ : Measure ℝ) [IsFiniteMeasure γ]
    {ν_seq : ℕ → SHKMeasure ℝ} {ν : SHKMeasure ℝ} (hlim : Tendsto ν_seq atTop (𝓝 ν))
    {c_seq : ℕ → ℝ} {c : ℝ} (hc_lim : Tendsto c_seq atTop (𝓝 c))
    (hdom : ∀ k : ℕ, ENNReal.ofReal (c_seq k) • γ ≤ (ν_seq k).toProbabilityMeasure.toMeasure) :
    ENNReal.ofReal c • γ ≤ ν.toProbabilityMeasure.toMeasure := by
  have hp : Tendsto (fun k ↦ (ν_seq k).toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) :=
    (SHKMeasure.continuous_toProbabilityMeasure.tendsto ν).comp hlim
  have hclosed : ∀ F : Set ℝ, IsClosed F →
      (ENNReal.ofReal c • γ) F ≤ (ν.toProbabilityMeasure : Measure ℝ) F := by
    intro F hF
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hp hF
    have hlim_lhs : Tendsto (fun k ↦ ENNReal.ofReal (c_seq k) * γ F) atTop
        (𝓝 (ENNReal.ofReal c * γ F)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto c).comp hc_lim)
        (Or.inr (measure_ne_top γ F))
    have hle_seq : ∀ k : ℕ, ENNReal.ofReal (c_seq k) * γ F ≤
        ((ν_seq k).toProbabilityMeasure : Measure ℝ) F := fun k ↦ by
      simpa only [Measure.smul_apply, smul_eq_mul] using hdom k F
    have hlimsup_le : atTop.limsup (fun k ↦ ENNReal.ofReal (c_seq k) * γ F) ≤
        atTop.limsup (fun k ↦ ((ν_seq k).toProbabilityMeasure : Measure ℝ) F) :=
      Filter.limsup_le_limsup (Eventually.of_forall hle_seq)
    rw [hlim_lhs.limsup_eq] at hlimsup_le
    simpa only [Measure.smul_apply, smul_eq_mul] using hlimsup_le.trans hport
  have hfin_c : IsFiniteMeasure (ENNReal.ofReal c • γ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top γ univ)⟩
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ A)]
  refine iSup_le fun K ↦ iSup_le fun hKA ↦ iSup_le fun hK ↦ ?_
  exact (hclosed K hK).trans (measure_mono hKA)

/-- Lower measure domination `ENNReal.ofReal c • γ ≤ ν` implies `c ≤ measureDensity ν γ x` `γ`-a.e.
(valid even when `ν` has a nonzero singular part!). -/
private theorem ae_density_ge_of_smul_le {X : Type*} [MeasurableSpace X]
    (γ : Measure X) [IsFiniteMeasure γ] {ν : SHKMeasure X} {c : ℝ} (hc : 0 ≤ c)
    (hdom : ENNReal.ofReal c • γ ≤ ν.toProbabilityMeasure.toMeasure) :
    ∀ᵐ x ∂γ, c ≤ measureDensity ν.toHKMeasure γ x := by
  let μ := ν.toProbabilityMeasure.toMeasure
  have hmut : μ.singularPart γ ⟂ₘ γ := Measure.mutuallySingular_singularPart μ γ
  obtain ⟨T, hTm, hTs, hTγ⟩ := hmut
  have hdom_ac : ENNReal.ofReal c • γ ≤ γ.withDensity (μ.rnDeriv γ) := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    have h1 : (ENNReal.ofReal c • γ) s = (ENNReal.ofReal c • γ) (s ∩ T) := by
      simp only [Measure.smul_apply, smul_eq_mul]
      congr 1
      rw [← measure_inter_add_sdiff s hTm, show γ (s \ T) = 0 from
        measure_mono_null (fun x hx ↦ hx.2) hTγ, add_zero]
    have h2 : (ENNReal.ofReal c • γ) (s ∩ T) ≤ μ (s ∩ T) := hdom (s ∩ T)
    have h3 : μ (s ∩ T) = (γ.withDensity (μ.rnDeriv γ)) (s ∩ T) := by
      conv_lhs => rw [← μ.rnDeriv_add_singularPart γ]
      rw [Measure.add_apply, show (μ.singularPart γ) (s ∩ T) = 0 from
        measure_mono_null inter_subset_right hTs, add_zero]
    exact (h1.trans_le h2).trans (h3.le.trans (measure_mono inter_subset_left))
  -- Show `ENNReal.ofReal c ≤ μ.rnDeriv γ x` `γ`-a.e.
  have hRN_ge : ∀ᵐ x ∂γ, ENNReal.ofReal c ≤ μ.rnDeriv γ x := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · exact Eventually.of_forall fun _ ↦ by simp
    · have hnull_lt : ∀ ξ : ℝ≥0, (ξ : ℝ) < c → γ {x | μ.rnDeriv γ x ≤ (ξ : ℝ≥0∞)} = 0 := by
        intro ξ hξ
        let A := {x | μ.rnDeriv γ x ≤ (ξ : ℝ≥0∞)}
        have hA : MeasurableSet A := measurableSet_le (Measure.measurable_rnDeriv μ γ) measurable_const
        by_contra hpos
        have hγA_pos : 0 < (γ A).toReal := ENNReal.toReal_pos hpos (measure_ne_top γ A)
        have hlo : ENNReal.ofReal c * γ A ≤ ∫⁻ x in A, μ.rnDeriv γ x ∂γ := by
          simpa only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hA] using hdom_ac A
        have hhi : ∫⁻ x in A, μ.rnDeriv γ x ∂γ ≤ (ξ : ℝ≥0∞) * γ A := by
          calc ∫⁻ x in A, μ.rnDeriv γ x ∂γ
              ≤ ∫⁻ _ in A, (ξ : ℝ≥0∞) ∂γ := setLIntegral_mono' hA fun _ hx ↦ hx
            _ = (ξ : ℝ≥0∞) * γ A := setLIntegral_const A (ξ : ℝ≥0∞)
        have hle := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top γ A)) (hlo.trans hhi)
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.coe_toReal] at hle
        nlinarith
      have hsub : {x | ¬ ENNReal.ofReal c ≤ μ.rnDeriv γ x} ⊆
          ⋃ n : ℕ, {x | μ.rnDeriv γ x ≤ ENNReal.ofReal (c * (1 - 1 / ((n : ℝ) + 2)))} := by
        intro x hx
        simp only [mem_ofPred_eq, not_le] at hx
        have hlt_top : μ.rnDeriv γ x < ⊤ := hx.trans ENNReal.ofReal_lt_top
        have hreal_lt : (μ.rnDeriv γ x).toReal < c := by
          have := (ENNReal.toReal_lt_toReal hlt_top.ne ENNReal.ofReal_ne_top).mpr hx
          rwa [ENNReal.toReal_ofReal hc] at this
        obtain ⟨n, hn⟩ := exists_nat_gt (c / (c - (μ.rnDeriv γ x).toReal))
        refine mem_iUnion.mpr ⟨n, ?_⟩
        have hpos : 0 < c - (μ.rnDeriv γ x).toReal := by linarith
        have h1 : c / ((n : ℝ) + 2) < c - (μ.rnDeriv γ x).toReal := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 : c < (n : ℝ) * (c - (μ.rnDeriv γ x).toReal) := (div_lt_iff₀ hpos).mp hn
          nlinarith
        have hle_real : (μ.rnDeriv γ x).toReal ≤ c * (1 - 1 / ((n : ℝ) + 2)) := by
          have : c * (1 - 1 / ((n : ℝ) + 2)) = c - c / ((n : ℝ) + 2) := by ring
          linarith
        show μ.rnDeriv γ x ≤ ENNReal.ofReal (c * (1 - 1 / ((n : ℝ) + 2)))
        simpa only [ENNReal.ofReal_toReal hlt_top.ne] using ENNReal.ofReal_le_ofReal hle_real
      rw [ae_iff]
      refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
      have hnn : 0 ≤ c * (1 - 1 / ((n : ℝ) + 2)) :=
        mul_nonneg hc (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)))
      have hlt : c * (1 - 1 / ((n : ℝ) + 2)) < c := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      let qn : ℝ≥0 := ⟨c * (1 - 1 / ((n : ℝ) + 2)), hnn⟩
      have hcoe : ENNReal.ofReal (c * (1 - 1 / ((n : ℝ) + 2))) = (qn : ℝ≥0∞) :=
        ENNReal.ofReal_coe_nnreal (p := qn)
      rw [hcoe]
      exact hnull_lt qn hlt
  filter_upwards [hRN_ge, Measure.rnDeriv_lt_top μ γ] with x hx hlt
  have h1 := ENNReal.toReal_mono hlt.ne hx
  rwa [ENNReal.toReal_ofReal hc] at h1

/-- Density of `γ`-absolutely continuous probabilities inside `SHKMeasure ℝ` for any finite
open-positive Borel measure `γ` on `ℝ`. -/
private theorem dense_shk_ac (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure] :
    Dense {ν : SHKMeasure ℝ | ν.toProbabilityMeasure.toMeasure ≪ γ} := by
  rw [Metric.dense_iff]
  intro ν ε hε
  -- Truncate to a compact interval `[-R, R]`, then approximate on `[-R, R]` via open-positive `γ_R`
  have htend : Tendsto (fun R : ℝ ↦ shkExhaustionTail (fun x : ℝ ↦ |x|) R ν) atTop (𝓝 0) :=
    tendsto_hkExhaustionTail continuous_abs.measurable ν.toHKMeasure
  have hsmall : 0 < min (1 / 2 : ℝ) ((ε / (2 * Real.pi)) ^ 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨R, hR_ge1, hR_tail⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (gt_mem_nhds hsmall))).exists
  let K : Set ℝ := Icc (-R) R
  have hK_eq : hkExhaustionSet (fun x : ℝ ↦ |x|) R = K := by
    ext x; simp [hkExhaustionSet, K, abs_le]
  have hK_cl : IsClosed K := isClosed_Icc
  have htail_lt1 : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < 1 :=
    lt_trans (hR_tail.trans_le (min_le_left _ _)) (by norm_num)
  let ν_R : SHKMeasure ℝ := shkExhaustionTrunc continuous_abs.measurable (0 : ℝ) R ν
  have hdist1 : dist ν_R ν < ε / 2 := by
    have hto := shkExhaustionTrunc_toHKMeasure continuous_abs.measurable (0 : ℝ) R ν htail_lt1
    have hmass := shkExhaustionCut_mass continuous_abs.measurable R ν
    have hcut_dist := hkDistance_restrict_sq_le ν.toHKMeasure (isClosed_hkExhaustionSet continuous_abs R).measurableSet
    have htr := SHKMeasure.sphere.prelim_eq_truncSHK ν ν_R htail_lt1 hmass hcut_dist hto
    have hle_sqrt : dist ν_R ν ≤ Real.pi / 2 * Real.sqrt (shkExhaustionTail (fun x : ℝ ↦ |x|) R ν) := by
      rw [dist_comm]; exact htr.1.trans htr.2
    have hsq : dist ν_R ν ^ 2 ≤ (Real.pi / 2) ^ 2 * shkExhaustionTail (fun x : ℝ ↦ |x|) R ν := by
      have h3 := pow_le_pow_left₀ dist_nonneg hle_sqrt 2
      have hnn : 0 ≤ shkExhaustionTail (fun x : ℝ ↦ |x|) R ν :=
        hkExhaustionTail_nonneg (fun x : ℝ ↦ |x|) R ν.toHKMeasure
      rwa [mul_pow, Real.sq_sqrt hnn] at h3
    have h1 : dist ν_R ν ^ 2 < (ε / 2) ^ 2 := by
      have ha_lt : shkExhaustionTail (fun x : ℝ ↦ |x|) R ν < (ε / (2 * Real.pi)) ^ 2 :=
        hR_tail.trans_le (min_le_right _ _)
      have hmul := mul_lt_mul_of_pos_left ha_lt (show 0 < (Real.pi / 2) ^ 2 by positivity)
      have hrhs : (Real.pi / 2) ^ 2 * (ε / (2 * Real.pi)) ^ 2 = (ε / 4) ^ 2 := by
        field_simp [Real.pi_pos.ne']; ring
      rw [hrhs] at hmul
      have hle : (ε / 4) ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h2
  have hνR_mem : ν_R ∈ range (SHKMeasure.extend (s := K)) := by
    rw [SHKMeasure.range_extend hK_cl.measurableSet, ← hK_eq]
    exact shkExhaustionTrunc_mem continuous_abs.measurable (0 : ℝ) (by simp [hR_ge1.trans' zero_le_one]) ν
  obtain ⟨η, hη_eq⟩ := hνR_mem
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let γ_R : Measure K := γ.comap (Subtype.val : K → ℝ)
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
      simp only [a, b, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith [x.2.1], by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    have hsub : Ioo a b ⊆ Subtype.val '' U := fun y hy ↦ by
      have hyK : y ∈ K := ⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _ _)⟩
      refine ⟨⟨y, hyK⟩, hball ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hy.1],
        by linarith [lt_of_lt_of_le hy.2 (min_le_right _ _)]⟩
    have hγU : γ (Subtype.val '' U) = 0 := by
      rwa [Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ hK_emb.measurableSet_image.mpr hs) _ hU.measurableSet] at hzero
    exact isOpen_Ioo.measure_ne_zero γ (nonempty_Ioo.mpr hab) (measure_mono_null hsub hγU)
  have hE : IsEnergyDensity (negPow (1 / 2)) := isEnergyDensity_neg_rpow (by norm_num) (by norm_num)
  obtain ⟨z, hz_mem, hz_lim, _⟩ := cp_recovery_shk γ_R hE η
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hz_lim (ε / 2) (by positivity)
  obtain ⟨⟨j, hj⟩, _⟩ := hz_mem n
  let ζ : SHKMeasure ℝ := (z n).extend
  have hdist2 : dist ζ ν_R < ε / 2 := by
    rw [← hη_eq]
    simpa only [ζ, (SHKMeasure.isometry_extend (X := ℝ) hK_cl.measurableSet).dist_eq] using hn n le_rfl
  refine ⟨ζ, ?_, ?_⟩
  · rw [Metric.mem_ball]
    exact (dist_triangle ζ ν_R ν).trans_lt (by linarith)
  · obtain ⟨hac, _⟩ := hj
    refine Measure.AbsolutelyContinuous.mk fun s hs hγs ↦ ?_
    change ((z n).toProbabilityMeasure.toMeasure.map (Subtype.val : K → ℝ)) s = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hs]
    apply hac
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun t ht ↦ hK_emb.measurableSet_image.mpr ht) _ (continuous_subtype_val.measurable hs)]
    exact measure_mono_null (image_preimage_subset Subtype.val s) hγs

/-- `[on actual measures]` **E6 Theorem 2.1(4) — Universal pointwise density floor `(2.3)`:**
for every `q ∈ (1/3, 1/2]` and every finite open-positive Borel reference `γ` on `ℝ` such that
`negPowerEnergy γ q` is strongly geodesically `0`-convex on `(HKMeasure ℝ, HK)`, along any `SHK`
`EVI_0` flow `S` on `SHKMeasure ℝ`, with `G := (γ univ).toReal > 0` and
`γ₀ := 4 * q * (1 - q) * G ^ (1 - q) > 0`:
for every initial probability `ν₀ : SHKMeasure ℝ` (including singular measures) and every `t > 0`,
`ENNReal.ofReal (G⁻¹ * (1 - exp (-γ₀ * t)) ^ (1 / (1 - q))) • γ ≤ (S t ν₀).toProbabilityMeasure.toMeasure`
and
`∀ᵐ x ∂γ, G⁻¹ * (1 - exp (-γ₀ * t)) ^ (1 / (1 - q)) ≤ measureDensity (S t ν₀).toHKMeasure γ x`. -/
theorem shk_negPower_universal_density_floor {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0)
    {S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ}
    (hS : IsEVIFlow (weightedNegPowerEnergySHK (by linarith : 0 < q) (by linarith : q < 1) γ) 0 Set.univ S)
    (ν₀ : SHKMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    let G : ℝ := (γ univ).toReal
    let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
    let c_floor : ℝ := G⁻¹ * (1 - Real.exp (-γ₀ * t)) ^ (1 / (1 - q))
    ENNReal.ofReal c_floor • γ ≤ (S t ν₀).toProbabilityMeasure.toMeasure ∧
    ∀ᵐ x ∂γ, c_floor ≤ measureDensity (S t ν₀).toHKMeasure γ x := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hγ_ne : γ univ ≠ 0 := isOpen_univ.measure_ne_zero γ univ_nonempty
  let G : ℝ := (γ univ).toReal
  have hG : 0 < G := ENNReal.toReal_pos hγ_ne (measure_ne_top γ univ)
  let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
  have hγ₀ : 0 < γ₀ := by positivity
  let c_floor : ℝ := G⁻¹ * (1 - Real.exp (-γ₀ * t)) ^ (1 / (1 - q))
  have hc_floor_nn : 0 ≤ c_floor := by
    have h1 : 0 ≤ 1 - Real.exp (-γ₀ * t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    exact mul_nonneg (inv_nonneg.mpr hG.le) (Real.rpow_nonneg h1 _)
  let φ : SHKMeasure ℝ → EReal := weightedNegPowerEnergySHK hq0 hq1 γ
  have hφ_eq (z : SHKMeasure ℝ) : φ z = (negPowerEnergy γ q z.toHKMeasure : EReal) :=
    (negPowerEnergy_eq_relaxedEnergy γ hq0 hq1 z.toHKMeasure).symm
  -- Identify `S` with the canonical flow from `weightedNegPower_global_shk_flow`
  obtain ⟨S₀, hS₀, huniq₀, hcontr₀, hmm₀, hjko₀, _, _, _, _, _, _, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi γ hconv
  have hS_eq : ∀ z : SHKMeasure ℝ, S t z = S₀ t z := fun z ↦
    huniq₀ z (fun r ↦ S r z) (hS.solution z (mem_univ z)) (hS.startsAt z (mem_univ z)) t ht
  -- Step 1: Prove `ENNReal.ofReal c_floor • γ ≤ S₀ t μ₀` for every `μ₀ ≪ γ`
  have hfloor_ac : ∀ μ₀ : SHKMeasure ℝ, μ₀.toProbabilityMeasure.toMeasure ≪ γ →
      ENNReal.ofReal c_floor • γ ≤ (S₀ t μ₀).toProbabilityMeasure.toMeasure := by
    intro μ₀ hμ₀_ac
    -- Build exact SHK MM schemes `U k` and 1D barrier MM schemes `R k` with step `τ k = t / (k + 1)`
    let τ : ℕ → ℝ := fun k ↦ t / ((k : ℝ) + 1)
    have hτ_pos (k : ℕ) : 0 < τ k := div_pos ht (by positivity)
    have hex_U (k : ℕ) : ∃ U : ℕ → SHKMeasure ℝ, U 0 = μ₀ ∧ IsMMScheme φ (τ k) U := by
      have hex_step : ∀ z : SHKMeasure ℝ, ∃ w : SHKMeasure ℝ, IsMMStep φ (τ k) z w :=
        fun z ↦ hjko₀ (hτ_pos k) z
      choose next hnext using hex_step
      let U_seq : ℕ → SHKMeasure ℝ := fun n ↦ Nat.rec μ₀ (fun _ z ↦ next z) n
      have hU_mem : U_seq 0 ∈ dom φ := by
        change μ₀ ∈ dom φ
        rw [dom, mem_ofPred_eq, hφ_eq]
        exact EReal.coe_lt_top _
      have hU_step : ∀ n : ℕ, IsMMStep φ (τ k) (U_seq n) (U_seq (n + 1)) :=
        fun n ↦ hnext (U_seq n)
      exact ⟨U_seq, rfl, ⟨hU_mem, hU_step⟩⟩
    choose U hU₀ hU_scheme using hex_U
    -- Build exact 1D barrier MM scheme `R k` starting at `0` with `0 ≤ R k n < G^{-1/2}`
    let rstar : ℝ := G ^ (-(1 / 2 : ℝ))
    have hrstar_pos : 0 < rstar := Real.rpow_pos_of_pos hG _
    have hex_R (k : ℕ) : ∃ R : ℕ → ℝ, R 0 = 0 ∧ IsMMScheme (barrierPsi q G) (τ k) R ∧
        (∀ n : ℕ, 0 ≤ R n ∧ R n < rstar) ∧
        (∀ n : ℕ, 0 < R (n + 1) ∧ ∀ r : ℝ, 0 < r → r < R (n + 1) →
          -q * (r ^ 2) ^ (q - 1) + q * G ^ (1 - q) < 0 ∧
          r * (1 + 2 * τ k * (-q * (r ^ 2) ^ (q - 1) + q * G ^ (1 - q))) < R n) := by
      have hex_next : ∀ x : {r : ℝ // 0 ≤ r ∧ r < rstar},
          ∃ y : {r : ℝ // 0 ≤ r ∧ r < rstar},
            0 < y.1 ∧ IsMMStep (barrierPsi q G) (τ k) x.1 y.1 ∧
            ∀ r : ℝ, 0 < r → r < y.1 →
              -q * (r ^ 2) ^ (q - 1) + q * G ^ (1 - q) < 0 ∧
              r * (1 + 2 * τ k * (-q * (r ^ 2) ^ (q - 1) + q * G ^ (1 - q))) < x.1 := fun x ↦ by
        obtain ⟨r₁, hr₁_pos, hr₁_lt, hstep_r, hstrict_r⟩ :=
          barrierPsi_exists_mmStep_lt_eq hq0 hqhi hG (hτ_pos k) x.2.1 x.2.2
        exact ⟨⟨r₁, hr₁_pos.le, hr₁_lt⟩, hr₁_pos, hstep_r, hstrict_r⟩
      choose nxt hnxt_pos hnxt_step hnxt_strict using hex_next
      let seq : ℕ → {r : ℝ // 0 ≤ r ∧ r < rstar} :=
        fun n ↦ Nat.rec ⟨0, le_rfl, hrstar_pos⟩ (fun _ x ↦ nxt x) n
      have hR_mem : (seq 0).1 ∈ dom (barrierPsi q G) := by
        change (0 : ℝ) ∈ dom (barrierPsi q G)
        rw [(barrierPsi_props hq0 hqhi hG).2.2.1]; exact mem_Ici.mpr le_rfl
      have hR_step : ∀ n : ℕ, IsMMStep (barrierPsi q G) (τ k) (seq n).1 (seq (n + 1)).1 :=
        fun n ↦ hnxt_step (seq n)
      exact ⟨fun n ↦ (seq n).1, rfl, ⟨hR_mem, hR_step⟩,
        fun n ↦ (seq n).2, fun n ↦ ⟨hnxt_pos (seq n), hnxt_strict (seq n)⟩⟩
    choose R hR₀ hR_scheme hR_bnd hR_strict using hex_R
    -- Induction: for every `k` and `n`, `U k n ≪ γ` and `(R k n)^2 • γ ≤ U k n`
    have hind : ∀ k n : ℕ, (U k n).toProbabilityMeasure.toMeasure ≪ γ ∧
        ENNReal.ofReal ((R k n) ^ 2) • γ ≤ (U k n).toProbabilityMeasure.toMeasure := by
      intro k n
      induction n with
      | zero =>
        rw [hU₀ k, hR₀ k, sq, mul_zero, ENNReal.ofReal_zero, zero_smul]
        exact ⟨hμ₀_ac, Measure.zero_le _⟩
      | succ n ih =>
        obtain ⟨hac_n, hdom_n⟩ := ih
        have hstep_n : IsMMStep (fun z : SHKMeasure ℝ ↦ (negPowerEnergy γ q z.toHKMeasure : EReal))
            (τ k) (U k n) (U k (n + 1)) := by
          simpa only [← hφ_eq] using (hU_scheme k).step n
        have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
        have hstep_rel : IsMMStep (fun z : SHKMeasure ℝ ↦
            relaxedEnergy (negPow q) hE γ z.toHKMeasure
              (energyNegative_ne_top_of_finite_reference hE γ z.toHKMeasure))
            (τ k) (U k n) (U k (n + 1)) := by
          simpa only [← negPowerEnergy_eq_relaxedEnergy γ hq0 hq1] using hstep_n
        have hac_succ : (U k (n + 1)).toProbabilityMeasure.toMeasure ≪ γ :=
          cp_nouphill_ac_shk γ hE (hτ_pos k) (U k n) (U k (n + 1)) hac_n hstep_rel
        have hr_succ_pos : 0 < R k (n + 1) := (hR_strict k n).1
        -- Every `r < R k (n + 1)` gives `r^2 ≤ measureDensity (U k (n + 1)) γ` a.e.
        have hdens_lt : ∀ r : ℝ, 0 < r → r < R k (n + 1) →
            ∀ᵐ x ∂γ, r ^ 2 ≤ measureDensity (U k (n + 1)).toHKMeasure γ x := by
          intro r hr_pos hr_lt
          obtain ⟨hsub_r, hstr_r⟩ := (hR_strict k n).2 r hr_pos hr_lt
          have hrt_r2 : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr_pos.le
          rcases (hR_bnd k n).1.eq_or_lt with hRn0 | hRn_pos
          · rw [← hRn0] at hstr_r
            have h1_neg : 1 + 2 * τ k * (-q * (r ^ 2) ^ (q - 1) + q * G ^ (1 - q)) < 0 :=
              neg_of_mul_neg_right hstr_r hr_pos.le
            exact shk_negPower_oneStep_lower_creation γ hγ_ne hq0 hq1 (hτ_pos k) hstep_n
              (sq_pos_of_pos hr_pos) h1_neg
          · let c_min : ℝ≥0 := ⟨(R k n) ^ 2, sq_nonneg _⟩
            have hc_min_pos : 0 < (c_min : ℝ) := sq_pos_of_pos hRn_pos
            have hrt_c : Real.sqrt (c_min : ℝ) = R k n := Real.sqrt_sq hRn_pos.le
            have hdom_nn : c_min • γ ≤ (U k n).toProbabilityMeasure.toMeasure := by
              have hcoe : (c_min : ℝ≥0∞) = ENNReal.ofReal ((R k n) ^ 2) :=
                (ENNReal.ofReal_coe_nnreal (p := c_min)).symm
              refine Measure.le_iff.mpr fun s _ ↦ ?_
              have h1 := hdom_n s
              simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hcoe] at h1 ⊢
              exact h1
            exact (shk_negPower_oneStep_lower_positive γ hq0 hq1 (hτ_pos k) hac_n hstep_n
              hc_min_pos hdom_nn (sq_pos_of_pos hr_pos) hsub_r (by rwa [hrt_r2, hrt_c])).2
        -- Pass `r ↑ R k (n + 1)` along a countable sequence
        have hdens_succ : ∀ᵐ x ∂γ, (R k (n + 1)) ^ 2 ≤ measureDensity (U k (n + 1)).toHKMeasure γ x := by
          have hall : ∀ m : ℕ, ∀ᵐ x ∂γ,
              (R k (n + 1) * (1 - 1 / ((m : ℝ) + 2))) ^ 2 ≤
                measureDensity (U k (n + 1)).toHKMeasure γ x := fun m ↦ by
            have hfac_pos : 0 < 1 - 1 / ((m : ℝ) + 2) :=
              sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
            have hfac_lt1 : 1 - 1 / ((m : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
            exact hdens_lt _ (mul_pos hr_succ_pos hfac_pos) (mul_lt_of_lt_one_right hr_succ_pos hfac_lt1)
          filter_upwards [ae_all_iff.mpr hall] with x hx
          have hlim_m : Tendsto (fun m : ℕ ↦ (R k (n + 1) * (1 - 1 / ((m : ℝ) + 2))) ^ 2)
              atTop (𝓝 ((R k (n + 1)) ^ 2)) := by
            have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
              have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
              refine hbase.congr fun m ↦ ?_
              dsimp only [Function.comp_def]; push_cast; ring_nf
            have h1 : Tendsto (fun m : ℕ ↦ R k (n + 1) * (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 (R k (n + 1))) := by
              simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (R k (n + 1))
            exact h1.pow 2
          exact le_of_tendsto hlim_m (Eventually.of_forall hx)
        -- Convert a.e. density floor to measure domination `ENNReal.ofReal ((R k (n+1))^2) • γ ≤ U k (n+1)`
        have hdom_succ : ENNReal.ofReal ((R k (n + 1)) ^ 2) • γ ≤
            (U k (n + 1)).toProbabilityMeasure.toMeasure := by
          have hdecomp := (U k (n + 1)).toProbabilityMeasure.toMeasure.withDensity_rnDeriv_eq γ hac_succ
          rw [← hdecomp, ← withDensity_const]
          refine withDensity_mono ?_
          filter_upwards [hdens_succ, Measure.rnDeriv_lt_top (U k (n + 1)).toProbabilityMeasure.toMeasure γ]
            with x hx hlt
          rw [← ENNReal.ofReal_toReal hlt.ne]
          exact ENNReal.ofReal_le_ofReal hx
        exact ⟨hac_succ, hdom_succ⟩
    -- Evaluate at node `n = k + 1` (so `piecewiseConstant (τ k) _ t = _ (k + 1)`)
    have hceil_eq (k : ℕ) : ⌈t / τ k⌉₊ = k + 1 := by
      have hdiv : t / τ k = ((k : ℝ) + 1) := by dsimp only [τ]; field_simp [ht.ne']
      rw [hdiv, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, Nat.ceil_natCast]
    have hpc_U (k : ℕ) : piecewiseConstant (τ k) (U k) t = U k (k + 1) := by
      unfold piecewiseConstant
      rw [hceil_eq k]
    have hpc_R (k : ℕ) : piecewiseConstant (τ k) (R k) t = R k (k + 1) := by
      unfold piecewiseConstant
      rw [hceil_eq k]
    -- Convergence `U k (k + 1) → S₀ t μ₀` via `hmm₀.convergence`
    have hU_lim : Tendsto (fun k : ℕ ↦ U k (k + 1)) atTop (𝓝 (S₀ t μ₀)) := by
      have hμ₀_dom : μ₀ ∈ dom φ := by rw [dom, mem_ofPred_eq, hφ_eq]; exact EReal.coe_lt_top _
      obtain ⟨η_err, hη_lim, hη_bound⟩ := hmm₀.convergence μ₀ hμ₀_dom t ht.le
      have hτ_lim : Tendsto τ atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hτ_pos⟩
        simpa [τ, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
      have hη_zero : Tendsto (fun k : ℕ ↦ η_err (τ k)) atTop (𝓝 0) := by
        have h1 := hη_lim.comp hτ_lim
        have h2 : Tendsto (fun k : ℕ ↦ (τ k) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
          have hc : Continuous (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := Real.continuous_rpow_const (by norm_num)
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
            (hc.tendsto 0).comp (hτ_lim.mono_right nhdsWithin_le_nhds)
        have hprod := h2.mul h1
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards with k
        dsimp only [Function.comp_def]
        rw [← mul_assoc, ← Real.rpow_add (hτ_pos k), show (1 / 4 : ℝ) + -1 / 4 = 0 by ring,
          Real.rpow_zero, one_mul]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcut_pos : 0 < min (1 : ℝ) (1 / (12 * ell 0 + 1)) := by
        unfold ell; norm_num
      filter_upwards [(hτ_lim.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hcut_pos),
        hη_zero.eventually (gt_mem_nhds hε)] with k hk_cut hk_ε
      have hb := (hη_bound (τ k) (hτ_pos k) hk_cut.le (U k) (hU₀ k) (hU_scheme k) t ⟨ht.le, le_rfl⟩).1
      rw [hpc_U k] at hb
      exact hb.trans_lt hk_ε
    -- Convergence `(R k (k + 1))^2 → c_floor` via `finiteEnergy_mm_convergence` on `barrierPsi q G`
    have hR_lim : Tendsto (fun k : ℕ ↦ (R k (k + 1)) ^ 2) atTop (𝓝 c_floor) := by
      obtain ⟨hbot_b, hlsc_b, hdom_b, hconv_b⟩ := barrierPsi_props hq0 hqhi hG
      have hflow_b := barrierFlow_isEVIFlow hq0 hqhi hG
      have h0_dom : (0 : ℝ) ∈ dom (barrierPsi q G) := by rw [hdom_b]; exact mem_Ici.mpr le_rfl
      obtain ⟨η_err, hη_lim, hη_bound⟩ := Sec2.finiteEnergy_mm_convergence hbot_b hlsc_b le_rfl hconv_b
        hflow_b (by rw [hdom_b]) h0_dom ht.le
      have hτ_lim : Tendsto τ atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hτ_pos⟩
        simpa [τ, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
      have hη_zero : Tendsto (fun k : ℕ ↦ η_err (τ k)) atTop (𝓝 0) := by
        have h1 := hη_lim.comp hτ_lim
        have h2 : Tendsto (fun k : ℕ ↦ (τ k) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
          have hc : Continuous (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) := Real.continuous_rpow_const (by norm_num)
          simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
            (hc.tendsto 0).comp (hτ_lim.mono_right nhdsWithin_le_nhds)
        have hprod := h2.mul h1
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards with k
        dsimp only [Function.comp_def]
        rw [← mul_assoc, ← Real.rpow_add (hτ_pos k), show (1 / 4 : ℝ) + -1 / 4 = 0 by ring,
          Real.rpow_zero, one_mul]
      have hR_raw : Tendsto (fun k : ℕ ↦ R k (k + 1)) atTop (𝓝 (barrierFlow q G t 0)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hcut_pos : 0 < min (1 : ℝ) (1 / (12 * |(0 : ℝ)| + 1)) := by norm_num
        filter_upwards [(hτ_lim.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hcut_pos),
          hη_zero.eventually (gt_mem_nhds hε)] with k hk_cut hk_ε
        have hb := (hη_bound (τ k) (hτ_pos k) hk_cut.le (R k) (hR₀ k) (hR_scheme k) t ⟨ht.le, le_rfl⟩).1
        rw [hpc_R k] at hb
        exact hb.trans_lt hk_ε
      have hsq_eq : barrierFlow q G t 0 ^ 2 = c_floor := by
        unfold barrierFlow
        simp only [not_le.mpr ht, ↓reduceIte]
        simp only [zero_pow two_ne_zero, mul_zero, Real.zero_rpow h1q.ne', sub_zero, one_mul]
        have h1e_nn : 0 ≤ 1 - Real.exp (-γ₀ * t) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        rw [mul_pow, ← Real.rpow_mul_natCast hG.le, ← Real.rpow_mul_natCast h1e_nn]
        have hG_inv : G ^ (-(1 / 2 : ℝ) * (2 : ℕ)) = G⁻¹ := by norm_num; exact Real.rpow_neg_one G
        have hexp_eq : 1 / (2 * (1 - q)) * (2 : ℕ) = 1 / (1 - q) := by
          norm_num; field_simp [h1q.ne']
        rw [hG_inv, hexp_eq]
      rw [← hsq_eq]
      exact hR_raw.pow 2
    exact shk_lower_domination_of_tendsto γ hU_lim hR_lim fun k ↦ (hind k (k + 1)).2
  -- Step 2: Extend from `{μ₀ ≪ γ}` to arbitrary `ν₀ : SHKMeasure ℝ` via density + `0`-contraction
  have hfloor_all : ENNReal.ofReal c_floor • γ ≤ (S₀ t ν₀).toProbabilityMeasure.toMeasure := by
    have hex_seq : ∀ k : ℕ, ∃ μ : SHKMeasure ℝ,
        dist μ ν₀ < 1 / ((k : ℝ) + 1) ∧ μ.toProbabilityMeasure.toMeasure ≪ γ := fun k ↦ by
      obtain ⟨μ, hball, hac⟩ := Metric.dense_iff.mp (dense_shk_ac γ) ν₀ (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨μ, Metric.mem_ball.mp hball, hac⟩
    choose μ_seq hμ_dist hμ_ac using hex_seq
    have hS_lim : Tendsto (fun k : ℕ ↦ S₀ t (μ_seq k)) atTop (𝓝 (S₀ t ν₀)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with k hk
      exact (hcontr₀ (μ_seq k) ν₀ t ht.le).trans_lt ((hμ_dist k).trans hk)
    exact shk_lower_domination_of_tendsto γ hS_lim tendsto_const_nhds fun k ↦
      hfloor_ac (μ_seq k) (hμ_ac k)
  rw [hS_eq ν₀]
  exact ⟨hfloor_all, ae_density_ge_of_smul_le γ hc_floor_nn hfloor_all⟩

/-! ### Part II.4: Diagonal Hellinger Bound, All-Time `SHK` Convergence, and All-Time Contraction -/

/-- Diagonal Hellinger upper bound on `HK²(ν, bar γ)` for any probability `ν : SHKMeasure ℝ` and
finite open-positive reference `γ` (valid even when `ν` has a nonzero singular part). -/
private theorem hkDistance_sq_to_normalizedRef_le_hellinger (γ : Measure ℝ) [IsFiniteMeasure γ]
    {hG : 0 < (γ univ).toReal} (ν : SHKMeasure ℝ) :
    let G : ℝ := (γ univ).toReal
    let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
    hkDistance ν.toHKMeasure barγ.toHKMeasure ^ 2 ≤
      2 - 2 * ∫ x : ℝ, Real.sqrt (measureDensity ν.toHKMeasure γ x * G⁻¹) ∂γ := by
  intro G barγ
  let ref : HKMeasure ℝ := ⟨⟨γ, inferInstance⟩⟩
  let r := (Real.sqrt G⁻¹).toNNReal
  have hr : (r : ℝ) = Real.sqrt G⁻¹ := Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hr_sq : (r : ℝ) ^ 2 = G⁻¹ := hr ▸ Real.sq_sqrt (inv_nonneg.mpr hG.le)
  have hbar : ref.scaleRadius r = barγ.toHKMeasure := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change ((r ^ 2 : ℝ≥0) : ℝ≥0∞) • γ = (γ univ)⁻¹ • γ
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, hr_sq, ENNReal.ofReal_inv_of_pos hG,
      ENNReal.ofReal_toReal (measure_ne_top γ univ)]
  have hν : ((ν.toHKMeasure.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
    change ((ν.toProbabilityMeasure : Measure ℝ) univ).toReal = 1
    simp
  have hdist := hkDistance_sq_scaleRadius ref ν.toHKMeasure r 1
  rw [hbar, HKMeasure.scaleRadius_one, hkDistance_comm barγ.toHKMeasure ν.toHKMeasure,
    hν, NNReal.coe_one, one_pow, mul_one, mul_one] at hdist
  have hhell := hkDistance_sq_ref_le_hellinger γ ν.toHKMeasure
  change hkDistance ref ν.toHKMeasure ^ 2 ≤ G + _ - _ at hhell
  rw [hν] at hhell
  have hi : (∫ x : ℝ, Real.sqrt (measureDensity ν.toHKMeasure γ x * G⁻¹) ∂γ) =
      (∫ x : ℝ, Real.sqrt (measureDensity ν.toHKMeasure γ x) ∂γ) * (r : ℝ) := by
    rw [← integral_mul_const, hr]
    exact integral_congr_ae (ae_of_all _ fun x ↦ Real.sqrt_mul (measureDensity_nonneg _ _ x) _)
  rw [hi]
  change hkDistance ν.toHKMeasure barγ.toHKMeasure ^ 2 =
    (r : ℝ) * hkDistance ref ν.toHKMeasure ^ 2 + ((r : ℝ) ^ 2 - r) * G + _ at hdist
  have hmass : (r : ℝ) ^ 2 * G = 1 := hr_sq ▸ inv_mul_cancel₀ hG.ne'
  nlinarith only [hdist, hmass, mul_le_mul_of_nonneg_left hhell r.coe_nonneg]

/-- `[on actual measures]` **E6 Theorem 2.1(4) — All-time `SHK` convergence to `bar γ`:**
for `q ∈ (1/3, 1/2]` and any finite open-positive Borel reference `γ` on `ℝ` with strongly
geodesically `0`-convex `negPowerEnergy γ q` on `(HKMeasure ℝ, HK)`, along any `SHK`
`EVI_0` flow `S`, with `G := (γ univ).toReal`, `γ₀ := 4 * q * (1 - q) * G ^ (1 - q)`, and
`barγ := normalizedRefSHK γ hG`:
for every `ν₀ : SHKMeasure ℝ` and every `t ≥ 0`,
`dist (S t ν₀) barγ ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t)` and
`dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(γ₀ * t / 2))`. -/
theorem shk_negPower_allTime_convergence_to_bar {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0)
    {S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ}
    (hS : IsEVIFlow (weightedNegPowerEnergySHK (by linarith : 0 < q) (by linarith : q < 1) γ) 0 Set.univ S)
    (ν₀ : SHKMeasure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    have hG : 0 < (γ univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
    let γ₀ : ℝ := 4 * q * (1 - q) * (γ univ).toReal ^ (1 - q)
    let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
    dist (S t ν₀) barγ ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t) ∧
    dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(γ₀ * t / 2)) := by
  have hG : 0 < (γ univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
  let G : ℝ := (γ univ).toReal
  let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
  let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
  have hsq : dist (S t ν₀) barγ ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t) := by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [hS.map_zero ν₀ (mem_univ ν₀), mul_zero, Real.exp_zero, mul_one]
      have h1 := SHKMeasure.sphere.dist_le_pi_div_two ν₀ barγ
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      linarith
    · have h1q : 0 < 1 - q := by linarith
      have hγ₀ : 0 < γ₀ := by positivity
      have hfloor := (shk_negPower_universal_density_floor hqlo hqhi γ hconv hS ν₀ ht_pos).2
      have hhell := hkDistance_sq_to_normalizedRef_le_hellinger γ (hG := hG) (S t ν₀)
      let u : ℝ := 1 - Real.exp (-γ₀ * t)
      have hu_pos : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have hu_le1 : u ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
      have hsqrt_ge : ∀ᵐ x ∂γ, G⁻¹ * u ^ (1 / (2 * (1 - q))) ≤
          Real.sqrt (measureDensity (S t ν₀).toHKMeasure γ x * G⁻¹) := by
        filter_upwards [hfloor] with x hx
        have h1 : (G⁻¹ * u ^ (1 / (1 - q))) * G⁻¹ ≤ measureDensity (S t ν₀).toHKMeasure γ x * G⁻¹ :=
          mul_le_mul_of_nonneg_right hx (inv_nonneg.mpr hG.le)
        have h2 := Real.sqrt_le_sqrt h1
        have hL : Real.sqrt ((G⁻¹ * u ^ (1 / (1 - q))) * G⁻¹) = G⁻¹ * u ^ (1 / (2 * (1 - q))) := by
          rw [show (G⁻¹ * u ^ (1 / (1 - q))) * G⁻¹ = (G⁻¹) ^ 2 * u ^ (1 / (1 - q)) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hG.le),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le]
          congr 2; field_simp [h1q.ne']
        rwa [hL] at h2
      have hint_rt : Integrable (fun x : ℝ ↦ Real.sqrt (measureDensity (S t ν₀).toHKMeasure γ x * G⁻¹)) γ := by
        refine ((Measure.integrable_toReal_rnDeriv (μ := (S t ν₀).toHKMeasure.toFiniteMeasure.toMeasure) (ν := γ)).add
          (integrable_const G⁻¹)).mono'
          (((measureDensity_measurable (S t ν₀).toHKMeasure γ).mul measurable_const).sqrt).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sqrt_mul (measureDensity_nonneg _ _ _)]
        have ha := Real.sq_sqrt (measureDensity_nonneg (S t ν₀).toHKMeasure γ x)
        have hb := Real.sq_sqrt (inv_nonneg.mpr hG.le)
        change Real.sqrt (measureDensity (S t ν₀).toHKMeasure γ x) * Real.sqrt G⁻¹ ≤
          measureDensity (S t ν₀).toHKMeasure γ x + G⁻¹
        nlinarith [sq_nonneg (Real.sqrt (measureDensity (S t ν₀).toHKMeasure γ x) - Real.sqrt G⁻¹)]
      have hint_ge : u ^ (1 / (2 * (1 - q))) ≤
          ∫ x : ℝ, Real.sqrt (measureDensity (S t ν₀).toHKMeasure γ x * G⁻¹) ∂γ := by
        have hmono := integral_mono_ae (integrable_const _) hint_rt hsqrt_ge
        rw [integral_const, smul_eq_mul] at hmono
        have hGmul : G * (G⁻¹ * u ^ (1 / (2 * (1 - q)))) = u ^ (1 / (2 * (1 - q))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hG.ne', one_mul]
        simpa only [Measure.real, G, hGmul] using hmono
      have hexp_le1 : 1 / (2 * (1 - q)) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hu_pow_ge : u ≤ u ^ (1 / (2 * (1 - q))) := by
        calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          _ ≤ u ^ (1 / (2 * (1 - q))) := Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp_le1
      have hhk_le : hkDistance (S t ν₀).toHKMeasure barγ.toHKMeasure ^ 2 ≤ 2 * Real.exp (-γ₀ * t) := by
        have : 1 - u = Real.exp (-γ₀ * t) := by dsimp only [u]; ring
        linarith
      have hshk_to_hk := SHKMeasure.sphere.dist_le_mul_dist_toM (S t ν₀) barγ
      have hshk_sq := pow_le_pow_left₀ dist_nonneg hshk_to_hk 2
      have hconst_sq : (Real.pi / (2 * Real.sqrt 2)) ^ 2 = Real.pi ^ 2 / 8 := by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      rw [mul_pow, hconst_sq] at hshk_sq
      have hfin_mul : Real.pi ^ 2 / 8 * (2 * Real.exp (-γ₀ * t)) =
          (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t) := by ring
      calc dist (S t ν₀) barγ ^ 2
          ≤ Real.pi ^ 2 / 8 * hkDistance (S t ν₀).toHKMeasure barγ.toHKMeasure ^ 2 := hshk_sq
        _ ≤ Real.pi ^ 2 / 8 * (2 * Real.exp (-γ₀ * t)) :=
            mul_le_mul_of_nonneg_left hhk_le (by positivity)
        _ = (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t) := hfin_mul
  refine ⟨hsq, ?_⟩
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity),
    show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
    Real.sqrt_eq_rpow, ← Real.exp_mul] at hrt
  have hexp_half : -γ₀ * t * (1 / 2 : ℝ) = -(γ₀ * t / 2) := by ring
  rwa [hexp_half] at hrt

/-- `[on actual measures]` **E6 Theorem 2.1(4) — All-time pairwise `SHK` contraction (`E6.md:167`):**
for `q ∈ (1/3, 1/2]` and any finite open-positive Borel reference `γ` on `ℝ` with strongly
geodesically `0`-convex `negPowerEnergy γ q` on `(HKMeasure ℝ, HK)`, along any `SHK`
`EVI_0` flow `S`, with `G := (γ univ).toReal`, `γ₀ := 4 * q * (1 - q) * G ^ (1 - q)`, and
`k := 2 * q * G ^ (1 - q)`:
for every `ν, η : SHKMeasure ℝ` and every `0 ≤ s ≤ t`,
`dist (S t ν) (S t η) ≤ Real.exp (-k * (t - s) + (k / γ₀) * (Real.exp (-γ₀ * s) - Real.exp (-γ₀ * t))) * dist (S s ν) (S s η)`. -/
theorem shk_negPower_allTime_pairwise_contraction {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (γ : Measure ℝ) [IsFiniteMeasure γ] [γ.IsOpenPosMeasure]
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure ℝ ↦ (negPowerEnergy γ q μ : EReal)) 0)
    {S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ}
    (hS : IsEVIFlow (weightedNegPowerEnergySHK (by linarith : 0 < q) (by linarith : q < 1) γ) 0 Set.univ S)
    (ν η : SHKMeasure ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let G : ℝ := (γ univ).toReal
    let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
    let k : ℝ := 2 * q * G ^ (1 - q)
    dist (S t ν) (S t η) ≤
      Real.exp (-k * (t - s) + (k / γ₀) * (Real.exp (-γ₀ * s) - Real.exp (-γ₀ * t))) *
        dist (S s ν) (S s η) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hG : 0 < (γ univ).toReal :=
    ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
  let G : ℝ := (γ univ).toReal
  let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
  let k : ℝ := 2 * q * G ^ (1 - q)
  have hγ₀ : 0 < γ₀ := by positivity
  have hk_pos : 0 < k := by positivity
  obtain ⟨S₀, _, huniq₀, _, _, _, _, _, _, hsub_contr, _, _, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi γ hconv
  have hS_eq : ∀ z : SHKMeasure ℝ, ∀ r : ℝ, 0 < r → S r z = S₀ r z := fun z r hr ↦
    huniq₀ z (fun u ↦ S u z) (hS.solution z (mem_univ z)) (hS.startsAt z (mem_univ z)) r hr
  have hsub_S : ∀ {b : ℝ}, 0 < b → ∀ x y : SHKMeasure ℝ,
      negPowerEnergy γ q x.toHKMeasure ≤ -b → negPowerEnergy γ q y.toHKMeasure ≤ -b →
      ∀ δ : ℝ, 0 < δ → dist (S δ x) (S δ y) ≤ Real.exp (-(2 * q * b) * δ) * dist x y := by
    intro b hb x y hx hy δ hδ
    rw [hS_eq x δ hδ, hS_eq y δ hδ]
    exact hsub_contr hb x y hx hy δ hδ.le
  -- Energy upper bound at every positive time `r > 0` from `(2.3)`
  have henergy_r : ∀ (z : SHKMeasure ℝ) {r : ℝ}, 0 < r →
      negPowerEnergy γ q (S r z).toHKMeasure ≤ -(G ^ (1 - q) * (1 - Real.exp (-γ₀ * r))) := by
    intro z r hr
    have hfloor := (shk_negPower_universal_density_floor hqlo hqhi γ hconv hS z hr).2
    let u : ℝ := 1 - Real.exp (-γ₀ * r)
    have hu_pos : 0 < u := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hu_le1 : u ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
    have hq_exp : q / (1 - q) ≤ 1 := (div_le_one h1q).mpr (by linarith)
    have hu_ge : u ≤ u ^ (q / (1 - q)) := by
      calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ (q / (1 - q)) := Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hq_exp
    have hpt : ∀ᵐ x ∂γ, G⁻¹ ^ q * u ≤ measureDensity (S r z).toHKMeasure γ x ^ q := by
      filter_upwards [hfloor] with x hx
      have h1 := Real.rpow_le_rpow (by positivity) hx hq0.le
      rw [Real.mul_rpow (inv_nonneg.mpr hG.le) (Real.rpow_nonneg hu_pos.le _),
        ← Real.rpow_mul hu_pos.le, one_div_mul_eq_div] at h1
      exact (mul_le_mul_of_nonneg_left hu_ge (Real.rpow_nonneg (inv_nonneg.mpr hG.le) q)).trans h1
    have hmono := integral_mono_ae (integrable_const _) (integrable_negPowerMoment γ hq0 hq1 (S r z).toHKMeasure) hpt
    rw [integral_const, smul_eq_mul] at hmono
    have hG_pow : G * G⁻¹ ^ q = G ^ (1 - q) := by
      rw [Real.inv_rpow hG.le, ← div_eq_mul_inv]
      conv_lhs => arg 1; rw [← Real.rpow_one G]
      exact (Real.rpow_sub hG 1 q).symm
    have hL : (γ.real univ) * (G⁻¹ ^ q * u) = G ^ (1 - q) * u := by
      change G * (G⁻¹ ^ q * u) = G ^ (1 - q) * u
      rw [← mul_assoc, hG_pow]
    rw [hL] at hmono
    unfold negPowerEnergy
    linarith
  -- Step 1: Prove for `0 < s < t` by subdividing `[s, t]` into `N` equal subintervals
  have hpos_case : ∀ {s' t' : ℝ}, 0 < s' → s' < t' →
      dist (S t' ν) (S t' η) ≤
        Real.exp (-k * (t' - s') + (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t'))) *
          dist (S s' ν) (S s' η) := by
    intro s' t' hs' hst'
    have hN_bound : ∀ N : ℕ, 0 < N →
        let δ : ℝ := (t' - s') / (N : ℝ)
        dist (S t' ν) (S t' η) ≤
          Real.exp (-∑ j ∈ Finset.range N, k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ) *
            dist (S s' ν) (S s' η) := by
      intro N hN δ
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hδ_pos : 0 < δ := div_pos (by linarith) hN_pos
      have hind : ∀ m : ℕ, m ≤ N →
          dist (S (s' + (m : ℝ) * δ) ν) (S (s' + (m : ℝ) * δ) η) ≤
            Real.exp (-∑ j ∈ Finset.range m, k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ) *
              dist (S s' ν) (S s' η) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have hr_pos : 0 < s' + (m : ℝ) * δ := by positivity
          let r_m : ℝ := s' + (m : ℝ) * δ
          let b_m : ℝ := G ^ (1 - q) * (1 - Real.exp (-γ₀ * r_m))
          have hb_m_pos : 0 < b_m := mul_pos (Real.rpow_pos_of_pos hG _)
            (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)))
          have hstep_m := hsub_S hb_m_pos (S r_m ν) (S r_m η)
            (henergy_r ν hr_pos) (henergy_r η hr_pos) δ hδ_pos
          have hsemi_eq (z : SHKMeasure ℝ) :
              S (s' + ((m + 1 : ℕ) : ℝ) * δ) z = S δ (S r_m z) := by
            have ht_eq : s' + ((m + 1 : ℕ) : ℝ) * δ = δ + r_m := by
              dsimp only [r_m]; push_cast; ring
            rw [ht_eq]
            exact hS.semigroup δ r_m hδ_pos.le hr_pos.le z (mem_univ z)
          rw [hsemi_eq ν, hsemi_eq η]
          have h2qb : 2 * q * b_m = k * (1 - Real.exp (-γ₀ * r_m)) := by
            dsimp only [b_m, k]; ring
          rw [h2qb] at hstep_m
          have hih := ih (Nat.le_of_succ_le hm)
          calc dist (S δ (S r_m ν)) (S δ (S r_m η))
              ≤ Real.exp (-(k * (1 - Real.exp (-γ₀ * r_m))) * δ) * dist (S r_m ν) (S r_m η) := hstep_m
            _ ≤ Real.exp (-(k * (1 - Real.exp (-γ₀ * r_m))) * δ) *
                  (Real.exp (-∑ j ∈ Finset.range m, k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ) *
                    dist (S s' ν) (S s' η)) :=
                mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
            _ = Real.exp (-∑ j ∈ Finset.range (m + 1), k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ) *
                  dist (S s' ν) (S s' η) := by
                rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
                congr 2; dsimp only [r_m]; ring
      have hend : s' + (N : ℝ) * δ = t' := by dsimp only [δ]; field_simp [hN_pos.ne']; ring
      simpa only [hend] using hind N le_rfl
    -- Telescoping lower bound on the Riemann sum vs exact integral
    have hsum_lower : ∀ N : ℕ, 0 < N →
        let δ : ℝ := (t' - s') / (N : ℝ)
        k * (t' - s') - (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) - k * δ ≤
          ∑ j ∈ Finset.range N, k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ := by
      intro N hN δ
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hδ_pos : 0 < δ := div_pos (by linarith) hN_pos
      have hstep_int (j : ℕ) :
          (∫ r in (s' + (j : ℝ) * δ)..(s' + ((j + 1 : ℕ) : ℝ) * δ), (1 - Real.exp (-γ₀ * r))) -
            (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ ≤
          (Real.exp (-γ₀ * (s' + (j : ℝ) * δ)) - Real.exp (-γ₀ * (s' + ((j + 1 : ℕ) : ℝ) * δ))) * δ := by
        have hle : s' + (j : ℝ) * δ ≤ s' + ((j + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
        have hup : ∫ r in (s' + (j : ℝ) * δ)..(s' + ((j + 1 : ℕ) : ℝ) * δ), (1 - Real.exp (-γ₀ * r)) ≤
            ∫ _ in (s' + (j : ℝ) * δ)..(s' + ((j + 1 : ℕ) : ℝ) * δ),
              (1 - Real.exp (-γ₀ * (s' + ((j + 1 : ℕ) : ℝ) * δ))) := by
          refine intervalIntegral.integral_mono_on hle
            ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
            intervalIntegrable_const fun r hr ↦ ?_
          have hexp : Real.exp (-γ₀ * (s' + ((j + 1 : ℕ) : ℝ) * δ)) ≤ Real.exp (-γ₀ * r) :=
            Real.exp_le_exp.mpr (by nlinarith [hr.2])
          linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at hup
        have hlen : (s' + ((j + 1 : ℕ) : ℝ) * δ) - (s' + (j : ℝ) * δ) = δ := by push_cast; ring
        rw [hlen] at hup
        linarith
      have hsum_int :
          (∑ j ∈ Finset.range N,
            ∫ r in (s' + (j : ℝ) * δ)..(s' + ((j + 1 : ℕ) : ℝ) * δ), (1 - Real.exp (-γ₀ * r))) =
          ∫ r in s'..t', (1 - Real.exp (-γ₀ * r)) := by
        have hind_s : ∀ m : ℕ,
            (∑ j ∈ Finset.range m,
              ∫ r in (s' + (j : ℝ) * δ)..(s' + ((j + 1 : ℕ) : ℝ) * δ), (1 - Real.exp (-γ₀ * r))) =
            ∫ r in s'..(s' + (m : ℝ) * δ), (1 - Real.exp (-γ₀ * r)) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            exact intervalIntegral.integral_add_adjacent_intervals
              ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
              ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        have hend : s' + (N : ℝ) * δ = t' := by dsimp only [δ]; field_simp [hN_pos.ne']; ring
        simpa only [hend] using hind_s N
      have hsum_tel :
          (∑ j ∈ Finset.range N,
            (Real.exp (-γ₀ * (s' + (j : ℝ) * δ)) - Real.exp (-γ₀ * (s' + ((j + 1 : ℕ) : ℝ) * δ))) * δ) =
          (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) * δ := by
        have hind_t : ∀ m : ℕ,
            (∑ j ∈ Finset.range m,
              (Real.exp (-γ₀ * (s' + (j : ℝ) * δ)) - Real.exp (-γ₀ * (s' + ((j + 1 : ℕ) : ℝ) * δ))) * δ) =
            (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * (s' + (m : ℝ) * δ))) * δ := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ih]; ring
        have hend : s' + (N : ℝ) * δ = t' := by dsimp only [δ]; field_simp [hN_pos.ne']; ring
        simpa only [hend] using hind_t N
      have hFTC : ∫ r in s'..t', (1 - Real.exp (-γ₀ * r)) =
          (t' - s') - (1 / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) := by
        have hd : ∀ r ∈ uIcc s' t',
            HasDerivAt (fun x : ℝ ↦ x + (1 / γ₀) * Real.exp (-γ₀ * x)) (1 - Real.exp (-γ₀ * r)) r := by
          intro r _
          have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-γ₀ * x)) (-γ₀ * Real.exp (-γ₀ * r)) r := by
            have ha : HasDerivAt (fun x : ℝ ↦ -γ₀ * x) (-γ₀) r := by
              simpa using (hasDerivAt_id' r).const_mul (-γ₀)
            simpa [mul_comm] using ha.exp
          exact ((hasDerivAt_id' r).add (h1.const_mul (1 / γ₀))).congr_deriv (by
            field_simp [hγ₀.ne']; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
        ring
      have htot := Finset.sum_le_sum (s := Finset.range N) fun j _ ↦ hstep_int j
      rw [Finset.sum_sub_distrib, hsum_int, hsum_tel, hFTC] at htot
      have hexp_le1 : Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t') ≤ 1 := by
        have h1 : Real.exp (-γ₀ * s') ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have h2 : 0 ≤ Real.exp (-γ₀ * t') := (Real.exp_pos _).le
        linarith
      have hsum_k : ∑ j ∈ Finset.range N, k * (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ =
          k * ∑ j ∈ Finset.range N, (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum_k]
      have hmul_k := mul_le_mul_of_nonneg_left
        (show (t' - s') - (1 / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) - δ ≤
          ∑ j ∈ Finset.range N, (1 - Real.exp (-γ₀ * (s' + (j : ℝ) * δ))) * δ by nlinarith) hk_pos.le
      have hrew : k * ((t' - s') - (1 / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) - δ) =
          k * (t' - s') - (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) - k * δ := by
        ring
      linarith
    have hseq : ∀ n : ℕ,
        dist (S t' ν) (S t' η) ≤
          Real.exp (-k * (t' - s') + (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) +
            k * ((t' - s') / ((n : ℝ) + 1))) * dist (S s' ν) (S s' η) := by
      intro n
      have h1 := hN_bound (n + 1) (Nat.succ_pos n)
      have h2 := hsum_lower (n + 1) (Nat.succ_pos n)
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hcast] at h1 h2
      refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) dist_nonneg)
      linarith
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-k * (t' - s') + (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')) +
          k * ((t' - s') / ((n : ℝ) + 1))) * dist (S s' ν) (S s' η)) atTop
        (𝓝 (Real.exp (-k * (t' - s') + (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t'))) *
          dist (S s' ν) (S s' η))) := by
      have h0 : Tendsto (fun n : ℕ ↦ k * ((t' - s') / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.const_mul (k * (t' - s'))
        rw [mul_zero] at h2
        refine h2.congr fun n ↦ by ring
      have harg := (tendsto_const_nhds (x := -k * (t' - s') +
        (k / γ₀) * (Real.exp (-γ₀ * s') - Real.exp (-γ₀ * t')))).add h0
      rw [add_zero] at harg
      have hexp := (Real.continuous_exp.tendsto _).comp harg
      exact hexp.mul_const _
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall hseq)
  -- Step 2: Handle `s = t` and `s = 0 < t`
  rcases hst.eq_or_lt with rfl | hst_lt
  · simp
  rcases hs.eq_or_lt with rfl | hs_pos
  · -- Pass `s_n = t / (n + 2) ↓ 0` using `hS.startsAt`
    have hs_lim : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ div_pos hst_lt (by positivity)⟩
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hbase.congr fun n ↦ ?_
        dsimp only [Function.comp_def]; push_cast; ring_nf
      simpa [div_eq_mul_inv] using h0.const_mul t
    have hν_lim : Tendsto (fun n : ℕ ↦ S (t / ((n : ℝ) + 2)) ν) atTop (𝓝 ν) :=
      (hS.startsAt ν (mem_univ ν)).comp hs_lim
    have hη_lim : Tendsto (fun n : ℕ ↦ S (t / ((n : ℝ) + 2)) η) atTop (𝓝 η) :=
      (hS.startsAt η (mem_univ η)).comp hs_lim
    have hdist_lim : Tendsto (fun n : ℕ ↦ dist (S (t / ((n : ℝ) + 2)) ν) (S (t / ((n : ℝ) + 2)) η))
        atTop (𝓝 (dist (S 0 ν) (S 0 η))) := by
      rw [hS.map_zero ν (mem_univ ν), hS.map_zero η (mem_univ η)]
      exact hν_lim.dist hη_lim
    have hs_lim0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      hs_lim.mono_right nhdsWithin_le_nhds
    have hexp_lim : Tendsto (fun n : ℕ ↦
        Real.exp (-k * (t - t / ((n : ℝ) + 2)) +
          (k / γ₀) * (Real.exp (-γ₀ * (t / ((n : ℝ) + 2))) - Real.exp (-γ₀ * t)))) atTop
        (𝓝 (Real.exp (-k * (t - 0) + (k / γ₀) * (Real.exp (-γ₀ * 0) - Real.exp (-γ₀ * t))))) := by
      have hc : Continuous (fun r : ℝ ↦
          Real.exp (-k * (t - r) + (k / γ₀) * (Real.exp (-γ₀ * r) - Real.exp (-γ₀ * t)))) := by
        fun_prop
      exact (hc.tendsto 0).comp hs_lim0
    refine ge_of_tendsto (hexp_lim.mul hdist_lim) (Eventually.of_forall fun n ↦ ?_)
    have hs_pos_n : 0 < t / ((n : ℝ) + 2) := div_pos hst_lt (by positivity)
    have hs_lt_t : t / ((n : ℝ) + 2) < t := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hpos_case hs_pos_n hs_lt_t
  · exact hpos_case hs_pos hst_lt

/-- `[on actual measures]` **E6 Theorem 2.1(4) complete package for every
`DistributionalAdmissibleWeight1D q W` (`1/3 < q ≤ 1/2`):**
explicitly separated from §2(1)–(3) above; instantiates the universal pointwise density floor
`(2.3)`, all-time `SHK` convergence `dist (S t ν₀) barγ ^ 2 ≤ (π^2 / 4) * exp (-γ₀ * t)`, and
all-time pairwise contraction (`E6.md:167`) for the unique `SHK` `EVI_0` flow of
`γ = weightMeasure (fun x ↦ Real.exp (-W x))`. -/
theorem weightedNegPower_distributional_section2_part4 {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    {W : ℝ → ℝ} (hW : DistributionalAdmissibleWeight1D q W) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
    haveI : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
    haveI : γ.IsOpenPosMeasure :=
      weightMeasure_isOpenPos (Real.continuous_exp.comp hW.lipschitz.choose_spec.continuous.neg)
        (fun _ ↦ Real.exp_pos _)
    have hG : 0 < (γ univ).toReal :=
      ENNReal.toReal_pos (isOpen_univ.measure_ne_zero γ univ_nonempty) (measure_ne_top γ univ)
    let G : ℝ := (γ univ).toReal
    let γ₀ : ℝ := 4 * q * (1 - q) * G ^ (1 - q)
    let k : ℝ := 2 * q * G ^ (1 - q)
    let barγ : SHKMeasure ℝ := normalizedRefSHK γ hG
    ∃ S : ℝ → SHKMeasure ℝ → SHKMeasure ℝ,
      IsEVIFlow (weightedNegPowerEnergySHK hq0 hq1 γ) 0 Set.univ S ∧
      (∀ (ν₀ : SHKMeasure ℝ) {t : ℝ}, 0 < t →
        ENNReal.ofReal (G⁻¹ * (1 - Real.exp (-γ₀ * t)) ^ (1 / (1 - q))) • γ ≤
          (S t ν₀).toProbabilityMeasure.toMeasure ∧
        ∀ᵐ x ∂γ, G⁻¹ * (1 - Real.exp (-γ₀ * t)) ^ (1 / (1 - q)) ≤
          measureDensity (S t ν₀).toHKMeasure γ x) ∧
      (∀ (ν₀ : SHKMeasure ℝ) {t : ℝ}, 0 ≤ t →
        dist (S t ν₀) barγ ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.exp (-γ₀ * t) ∧
        dist (S t ν₀) barγ ≤ (Real.pi / 2) * Real.exp (-(γ₀ * t / 2))) ∧
      (∀ (ν η : SHKMeasure ℝ) {s t : ℝ}, 0 ≤ s → s ≤ t →
        dist (S t ν) (S t η) ≤
          Real.exp (-k * (t - s) + (k / γ₀) * (Real.exp (-γ₀ * s) - Real.exp (-γ₀ * t))) *
            dist (S s ν) (S s η)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  let γ : Measure ℝ := weightMeasure (fun x : ℝ ↦ Real.exp (-W x))
  have : IsFiniteMeasure γ := weightMeasure_isFinite (fun _ ↦ Real.exp_pos _) hW.integrable
  have : γ.IsOpenPosMeasure :=
    weightMeasure_isOpenPos (Real.continuous_exp.comp hW.lipschitz.choose_spec.continuous.neg)
      (fun _ ↦ Real.exp_pos _)
  have hconv := (weightedNegPower_distributional_stronglyGeodesicallyConvex_hk hqlo hqhi hW).1
  obtain ⟨S, hS, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    weightedNegPower_global_shk_flow hqlo hqhi γ hconv
  refine ⟨S, hS,
    fun ν₀ {t} ht ↦ shk_negPower_universal_density_floor hqlo hqhi γ hconv hS ν₀ ht,
    fun ν₀ {t} ht ↦ shk_negPower_allTime_convergence_to_bar hqlo hqhi γ hconv hS ν₀ ht,
    fun ν η {s t} hs hst ↦ shk_negPower_allTime_pairwise_contraction hqlo hqhi γ hconv hS ν η hs hst⟩

section ExpWeightVagueLimit

/-- Vague limit of `expWeightMeasure ε` to Lebesgue measure `volume` on `ℝ` against every
continuous compactly supported test function `f : ℝ → ℝ`. -/
private theorem tendsto_integral_expWeightMeasure {f : ℝ → ℝ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, f x ∂expWeightMeasure ε) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, f x ∂volume)) := by
  have hf_int : Integrable f volume := hf.integrable_of_hasCompactSupport hsupp
  have hrew : ∀ ε : ℝ, ∫ x : ℝ, f x ∂expWeightMeasure ε =
      ∫ x : ℝ, Real.exp (-ε * Real.sqrt (1 + x ^ 2)) * f x ∂volume := by
    intro ε
    unfold expWeightMeasure
    have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-ε * Real.sqrt (1 + x ^ 2)))) := by
      fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  simp_rw [hrew]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖f x‖) ?_ ?_
    hf_int.norm ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    exact ((Real.continuous_exp.comp (continuous_const.mul
      ((continuous_const.add (continuous_id.pow 2)).sqrt))).mul hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun x ↦ ?_
    have hε_pos : 0 < ε := hε
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_le1 : Real.exp (-ε * Real.sqrt (1 + x ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (1 + x ^ 2)])
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le1 (norm_nonneg (f x))
  · refine Eventually.of_forall fun x ↦ ?_
    have h0 : Tendsto (fun ε : ℝ ↦ -ε * Real.sqrt (1 + x ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ -ε * Real.sqrt (1 + x ^ 2)) :=
        continuous_id.neg.mul continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * Real.sqrt (1 + x ^ 2))) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    simpa only [one_mul] using h1.mul_const (f x)

/-- `[on actual measures]` **Zero-datum `HK` trajectory identification for `expWeightMeasure ε`:**
for every `q ∈ (0, 1/2]` and `ε > 0`, along any `HK` `EVI_0` flow `S` of the canonical energy
`weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)` on `Set.univ` and for every `t ≥ 0`,
`(S t ⟨0⟩).toFiniteMeasure.toMeasure = ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • expWeightMeasure ε`. -/
theorem expWeight_hk_zeroDatum_eq {q ε : ℝ} (hq0 : 0 < q) (hqhi : q ≤ 1 / 2) (hε0 : 0 < ε)
    {S : ℝ → HKMeasure ℝ → HKMeasure ℝ}
    (hS : haveI := expWeightMeasure_isFinite hε0
      IsEVIFlow (weightedNegPowerEnergyHK hq0 (by linarith : q < 1) (expWeightMeasure ε)) 0 Set.univ S)
    {t : ℝ} (ht : 0 ≤ t) :
    (S t ⟨0⟩).toFiniteMeasure.toMeasure =
      ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • expWeightMeasure ε := by
  have : IsFiniteMeasure (expWeightMeasure ε) := expWeightMeasure_isFinite hε0
  have hq1 : q < 1 := by linarith
  have hEq : weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε) =
      fun μ : HKMeasure ℝ ↦ (negPowerEnergy (expWeightMeasure ε) q μ : EReal) := by
    funext μ
    unfold weightedNegPowerEnergyHK
    exact (negPowerEnergy_eq_relaxedEnergy (expWeightMeasure ε) hq0 hq1 μ).symm
  rw [hEq] at hS
  exact (hk_negPower_zeroDatum_eq (expWeightMeasure ε) hq0 hqhi).2 S hS ht

/-- `[on actual measures]` **E6 Theorem 1.3 zero-initial-data `HK` trajectory and vague limit
(`q ∈ (1/3, 1/2]`):** constructs the global `HK` `EVI_0` flows `S_HK ε` for the smooth exponential
family `expWeightMeasure ε` (`0 < ε ≤ weighted1DSharpRate q`), identifies every zero-datum
trajectory as `ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • expWeightMeasure ε`,
and proves its vague limit
`∫ f d(S_HK ε t 0) → (4 * q * (1 - q) * t) ^ (1 / (1 - q)) * ∫ f dx` as `ε ↓ 0` for every
continuous compactly supported `f : ℝ → ℝ` and every `t ≥ 0`. -/
theorem expWeight_unconditional_hk_zeroDatum_vague_limit {q : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2) :
    have hq0 : 0 < q := by linarith
    have hq1 : q < 1 := by linarith
    ∃ S_HK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → HKMeasure ℝ → HKMeasure ℝ,
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
        haveI := expWeightMeasure_isFinite hε0
        IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_HK ε hε0 hε)) ∧
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q) {t : ℝ}, 0 ≤ t →
        (S_HK ε hε0 hε t ⟨0⟩).toFiniteMeasure.toMeasure =
          ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • expWeightMeasure ε) ∧
      (∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f → ∀ {t : ℝ}, 0 ≤ t →
        Tendsto (fun ε : ℝ ↦
          if h : 0 < ε ∧ ε ≤ weighted1DSharpRate q then
            ∫ x : ℝ, f x ∂(S_HK ε h.1 h.2 t ⟨0⟩).toFiniteMeasure.toMeasure
          else 0) (𝓝[>] 0)
          (𝓝 ((4 * q * (1 - q) * t) ^ (1 / (1 - q)) * ∫ x : ℝ, f x ∂volume))) := by
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have ha_pos : 0 < weighted1DSharpRate q := (weighted1DSharpRate_pos_and_sq hqlo hqhi).1
  let S_HK : (ε : ℝ) → 0 < ε → ε ≤ weighted1DSharpRate q → ℝ → HKMeasure ℝ → HKMeasure ℝ :=
    fun ε hε0 hε ↦ Classical.choose (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).1
  have hS_HK : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q),
      haveI := expWeightMeasure_isFinite hε0
      IsEVIFlow (weightedNegPowerEnergyHK hq0 hq1 (expWeightMeasure ε)) 0 Set.univ (S_HK ε hε0 hε) :=
    fun ε hε0 hε ↦ (Classical.choose_spec (weightedNegPower_expWeight_global_flows hqlo hqhi hε0 hε).1).1
  have htraj : ∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ weighted1DSharpRate q) {t : ℝ}, 0 ≤ t →
      (S_HK ε hε0 hε t ⟨0⟩).toFiniteMeasure.toMeasure =
        ENNReal.ofReal ((4 * q * (1 - q) * t) ^ (1 / (1 - q))) • expWeightMeasure ε :=
    fun ε hε0 hε {_t} ht ↦ expWeight_hk_zeroDatum_eq hq0 hqhi hε0 (hS_HK ε hε0 hε) ht
  refine ⟨S_HK, hS_HK, htraj, fun {f} hf hsupp {t} ht ↦ ?_⟩
  let c : ℝ := (4 * q * (1 - q) * t) ^ (1 / (1 - q))
  have h1q : 0 < 1 - q := by linarith
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hlim : Tendsto (fun ε : ℝ ↦ c * ∫ x : ℝ, f x ∂expWeightMeasure ε) (𝓝[>] 0)
      (𝓝 (c * ∫ x : ℝ, f x ∂volume)) :=
    (tendsto_integral_expWeightMeasure hf hsupp).const_mul c
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha_pos] with ε hε
  have hcond : 0 < ε ∧ ε ≤ weighted1DSharpRate q := ⟨hε.1, hε.2.le⟩
  simp only [hcond, and_self, ↓reduceDIte]
  rw [htraj ε hε.1 hε.2.le ht, integral_smul_measure, ENNReal.toReal_ofReal hc_nn, smul_eq_mul]

/-- `[on actual measures]` **E6 Theorem 1.3 zero-initial-data `HK` trajectory and vague limit at
`q = 1 / 2`:** constructs the global `HK` `EVI_0` flows `S_HK ε` for `expWeightMeasure ε`
(`0 < ε ≤ √2`), identifies `S_HK ε t ⟨0⟩ = ENNReal.ofReal (t ^ 2) • expWeightMeasure ε` for all
`t ≥ 0`, and proves the vague limit `∫ f d(S_HK ε t 0) → t ^ 2 * ∫ f dx` as `ε ↓ 0` for every
continuous compactly supported test function `f : ℝ → ℝ` and every `t ≥ 0`. -/
theorem expWeight_unconditional_hk_half_zeroDatum_vague_limit :
    ∃ S_HK : (ε : ℝ) → 0 < ε → ε ≤ Real.sqrt 2 → ℝ → HKMeasure ℝ → HKMeasure ℝ,
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.sqrt 2),
        haveI := expWeightMeasure_isFinite hε0
        IsEVIFlow
          (weightedNegPowerEnergyHK (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
            (expWeightMeasure ε)) 0 Set.univ (S_HK ε hε0 hε)) ∧
      (∀ (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ Real.sqrt 2) {t : ℝ}, 0 ≤ t →
        (S_HK ε hε0 hε t ⟨0⟩).toFiniteMeasure.toMeasure =
          ENNReal.ofReal (t ^ 2) • expWeightMeasure ε) ∧
      (∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f → ∀ {t : ℝ}, 0 ≤ t →
        Tendsto (fun ε : ℝ ↦
          if h : 0 < ε ∧ ε ≤ Real.sqrt 2 then
            ∫ x : ℝ, f x ∂(S_HK ε h.1 h.2 t ⟨0⟩).toFiniteMeasure.toMeasure
          else 0) (𝓝[>] 0)
          (𝓝 (t ^ 2 * ∫ x : ℝ, f x ∂volume))) := by
  obtain ⟨S_HK, hS_HK, htraj, hvague⟩ :=
    expWeight_unconditional_hk_zeroDatum_vague_limit (q := 1 / 2) (by norm_num) le_rfl
  have ha_eq : weighted1DSharpRate (1 / 2) = Real.sqrt 2 := weighted1DSharpRate_half
  have hpow (t : ℝ) : (4 * (1 / 2 : ℝ) * (1 - 1 / 2) * t) ^ (1 / (1 - (1 / 2 : ℝ))) = t ^ 2 := by
    norm_num
  refine ⟨fun ε hε0 hε ↦ S_HK ε hε0 (ha_eq.symm ▸ hε),
    fun ε hε0 hε ↦ hS_HK ε hε0 (ha_eq.symm ▸ hε),
    fun ε hε0 hε {t} ht ↦ by simpa only [hpow t] using htraj ε hε0 (ha_eq.symm ▸ hε) ht,
    fun {f} hf hsupp {t} ht ↦ ?_⟩
  have h := hvague hf hsupp ht
  rw [hpow t] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr zero_lt_two)] with ε hε
  have h1 : 0 < ε ∧ ε ≤ weighted1DSharpRate (1 / 2) := ⟨hε.1, ha_eq.symm ▸ hε.2.le⟩
  have h2 : 0 < ε ∧ ε ≤ Real.sqrt 2 := ⟨hε.1, hε.2.le⟩
  simp only [h1, h2, and_self, ↓reduceDIte]

end ExpWeightVagueLimit

end EVIPaper.E6
