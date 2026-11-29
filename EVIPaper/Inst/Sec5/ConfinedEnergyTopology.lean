module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Found.M.FiniteProkhorov
import Mathlib.Tactic

/-!
# Lower semicontinuity and compact sublevels of the confined energy

E6 Lemma 3.1(1). Bounded continuous truncations represent the energy as a
supremum of narrowly lower semicontinuous functionals. Coercivity of the
potential yields tightness on energy sublevels with a closed bound on mass.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.LSC
open scoped ENNReal NNReal BoundedContinuousFunction

section NarrowLSC

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]

/-- `[on actual measures]` **Lemma 3.1(1) (Narrow lower semicontinuity of `𝓔_{q, V}` on `FiniteMeasure X`).**
For every σ-finite reference `m` on a Borel pseudometric space `X`, `0 < q < 1`, continuous
potential `V : X → ℝ`, and offset `C0 : ℝ` with `W := V + C0 > 0` everywhere and
`W^{-(q/(1-q))} ∈ L¹(m)`: `μ ↦ confinedNegPowerEnergy m q V ⟨μ⟩` is narrowly lower semicontinuous
on `FiniteMeasure X`. -/
theorem lowerSemicontinuous_confinedNegPowerEnergy_narrow
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    LowerSemicontinuous (fun μ : FiniteMeasure X ↦ confinedNegPowerEnergy m q V ⟨μ⟩) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let W : X → ℝ := fun x ↦ V x + C0
  have hW_cont : Continuous W := hV.add continuous_const
  have hW_meas : Measurable W := hW_cont.measurable
  let b_q : ℝ := (1 - q) * q ^ (q / (1 - q))
  have hb_nn : 0 ≤ b_q := by dsimp only [b_q]; positivity
  let G : ℝ → ℝ := fun u ↦ u - u ^ q + b_q
  have hEneg := isEnergyDensity_neg_rpow hq0 hq1.le
  have hGcv : ConvexOn ℝ (Ici 0) G := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hneg := hEneg.convexOn.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hneg
    dsimp only [G]
    simp only [smul_eq_mul]
    nlinarith
  have hGc : ContinuousOn G (Ici 0) :=
    ((continuous_id.sub (Real.continuous_rpow_const hq0.le)).add continuous_const).continuousOn
  have hGnn : ∀ c : ℝ, 0 ≤ c → 0 ≤ G c := fun c hc ↦ by
    have hy := young_negPower_lower_bound hq0 hq1 zero_lt_one hc
    rw [Real.one_rpow, mul_one, one_mul] at hy
    dsimp only [G, b_q]
    linarith
  obtain ⟨p, qm, hmin⟩ := exists_minorants hGcv hGc hGnn
  have hslope_one : slopeHat p = 1 := by
    have hs := slopeHat_eq_slopeInf_sub hmin
    have hGsub : (fun c : ℝ ↦ G c - G 0) = fun c : ℝ ↦ c - c ^ q := by
      funext c
      dsimp only [G]
      rw [Real.zero_rpow hq0.ne']
      ring
    rw [hGsub, slopeInf_id_sub_rpow hq1] at hs
    exact EReal.coe_ennreal_injective (by simpa using hs)
  -- Bounded continuous truncations `w n x = min (W x) (n + 1)` and monotone ratios `φ n x = w n x / W x`
  let w : ℕ → X →ᵇ ℝ := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ min (W x) ((n : ℝ) + 1))
      (hW_cont.min continuous_const)
      ((n : ℝ) + 1)
      fun x ↦ by
        have hpos : 0 < min (W x) ((n : ℝ) + 1) := lt_min (hW_pos x) (by positivity)
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        exact min_le_right _ _
  have hw_apply (n : ℕ) (x : X) : w n x = min (W x) ((n : ℝ) + 1) := rfl
  have hw_pos (n : ℕ) (x : X) : 0 < w n x := lt_min (hW_pos x) (by positivity)
  have hw_nn (n : ℕ) (x : X) : 0 ≤ w n x := (hw_pos n x).le
  have hw_le_W (n : ℕ) (x : X) : w n x ≤ W x := min_le_left _ _
  have hw_mono (x : X) : Monotone fun n : ℕ ↦ w n x := fun n k hnk ↦
    min_le_min_left (W x) (by exact_mod_cast Nat.add_le_add_right hnk 1)
  have hw_sup (x : X) : ⨆ n : ℕ, ENNReal.ofReal (w n x) = ENNReal.ofReal (W x) := by
    apply le_antisymm
    · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hw_le_W n x)
    · obtain ⟨n, hn⟩ := exists_nat_ge (W x)
      refine le_trans ?_ (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (w k x)) n)
      have heq : w n x = W x := min_eq_left (by linarith)
      rw [heq]
  let φ : ℕ → X → ℝ := fun n x ↦ w n x / W x
  have hφ_meas (n : ℕ) : Measurable (φ n) := (w n).continuous.measurable.div hW_meas
  have hφ_pos (n : ℕ) (x : X) : 0 < φ n x := div_pos (hw_pos n x) (hW_pos x)
  have hφ_nn (n : ℕ) (x : X) : 0 ≤ φ n x := (hφ_pos n x).le
  have hφ_le_one (n : ℕ) (x : X) : φ n x ≤ 1 := (div_le_one (hW_pos x)).mpr (hw_le_W n x)
  have hφ_mul_W (n : ℕ) (x : X) : φ n x * W x = w n x := div_mul_cancel₀ _ (hW_pos x).ne'
  have hφ_mono (x : X) : Monotone fun n : ℕ ↦ φ n x := fun n k hnk ↦
    div_le_div_of_nonneg_right (hw_mono x hnk) (hW_pos x).le
  have hφ_sup (x : X) : ⨆ n : ℕ, ENNReal.ofReal (φ n x) = 1 := by
    apply le_antisymm
    · exact iSup_le fun n ↦ by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hφ_le_one n x)
    · obtain ⟨n, hn⟩ := exists_nat_ge (W x)
      refine le_trans ?_ (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (φ k x)) n)
      have heq : φ n x = 1 := by
        dsimp only [φ]
        rw [hw_apply, min_eq_left (by linarith), div_self (hW_pos x).ne']
      rw [heq, ENNReal.ofReal_one]
  -- Finite truncated reference measures `γ n := (φ n * W^{-q/(1-q)}) m`
  let γ : ℕ → Measure X := fun n ↦
    m.withDensity (fun x ↦ ENNReal.ofReal (φ n x * W x ^ (-(q / (1 - q)))))
  have hW_pow_lt_top : ∫⁻ x, ENNReal.ofReal (W x ^ (-(q / (1 - q)))) ∂m < ⊤ :=
    (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hW_pos x).le _)).mp hW_int.hasFiniteIntegral
  have hγ_fin : ∀ n : ℕ, IsFiniteMeasure (γ n) := fun n ↦ by
    refine isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt ?_ hW_pow_lt_top))
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hW_pos x).le _) (hφ_le_one n x)
  -- Pointwise nonnegative integrand `H μ x`
  let H : FiniteMeasure X → X → ℝ := fun μ x ↦
    W x * measureDensity ⟨μ⟩ m x - measureDensity ⟨μ⟩ m x ^ q + b_q * W x ^ (-(q / (1 - q)))
  have hH_nn (μ : FiniteMeasure X) (x : X) : 0 ≤ H μ x := by
    have hy := young_negPower_lower_bound hq0 hq1 (hW_pos x) (measureDensity_nonneg ⟨μ⟩ m x)
    dsimp only [H, b_q]
    linarith
  have hH_meas (μ : FiniteMeasure X) : Measurable (H μ) :=
    ((hW_meas.mul (measureDensity_measurable ⟨μ⟩ m)).sub
      ((measureDensity_measurable ⟨μ⟩ m).pow_const q)).add
      (measurable_const.mul (hW_meas.pow_const _))
  -- Pointwise scaling identity relating `G (W^{1/(1-q)} ρ)` and `H`
  have hG_scale (x : X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
      W x ^ (-(q / (1 - q))) * G (W x ^ (1 / (1 - q)) * ρ) =
        W x * ρ - ρ ^ q + b_q * W x ^ (-(q / (1 - q))) := by
    dsimp only [G]
    have hWx : 0 < W x := hW_pos x
    have hpow1 : W x ^ (-(q / (1 - q))) * W x ^ (1 / (1 - q)) = W x := by
      rw [← Real.rpow_add hWx]
      have hexp : -(q / (1 - q)) + 1 / (1 - q) = 1 := by field_simp [h1q.ne']; ring
      rw [hexp, Real.rpow_one]
    have hpowq : W x ^ (-(q / (1 - q))) * (W x ^ (1 / (1 - q)) * ρ) ^ q = ρ ^ q := by
      rw [Real.mul_rpow (Real.rpow_nonneg hWx.le _) hρ, ← Real.rpow_mul hWx.le,
        show 1 / (1 - q) * q = q / (1 - q) by ring, ← mul_assoc, ← Real.rpow_add hWx,
        neg_add_cancel, Real.rpow_zero, one_mul]
    calc
      W x ^ (-(q / (1 - q))) * (W x ^ (1 / (1 - q)) * ρ - (W x ^ (1 / (1 - q)) * ρ) ^ q + b_q)
          = (W x ^ (-(q / (1 - q))) * W x ^ (1 / (1 - q))) * ρ -
              W x ^ (-(q / (1 - q))) * (W x ^ (1 / (1 - q)) * ρ) ^ q +
              b_q * W x ^ (-(q / (1 - q))) := by ring
      _ = W x * ρ - ρ ^ q + b_q * W x ^ (-(q / (1 - q))) := by rw [hpow1, hpowq]
  -- Exact evaluation of `Fhat G (γ n) p (cut (w n) μ)`
  have hFhat_eval (n : ℕ) (μ : FiniteMeasure X) :
      Fhat G (γ n) p (cut (w n) μ : Measure X) =
        (∫⁻ x, ENNReal.ofReal (φ n x) * ENNReal.ofReal (H μ x) ∂m) +
          ∫⁻ x, ENNReal.ofReal (w n x) ∂((μ : Measure X).singularPart m) := by
    let ν : Measure X := (μ : Measure X)
    let ν_s : Measure X := ν.singularPart m
    let μ_n : Measure X := (cut (w n) μ : Measure X)
    let g_dens : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (W x ^ (1 / (1 - q))) * ν.rnDeriv m x
    have hg_meas : Measurable g_dens :=
      (hW_meas.pow_const _).ennreal_ofReal.mul (Measure.measurable_rnDeriv ν m)
    have hwn_meas : Measurable (fun x ↦ ENNReal.ofReal (w n x)) :=
      (w n).continuous.measurable.ennreal_ofReal
    have hγ_dens_meas : Measurable (fun x ↦ ENNReal.ofReal (φ n x * W x ^ (-(q / (1 - q))))) :=
      ((hφ_meas n).mul (hW_meas.pow_const _)).ennreal_ofReal
    have hsing : ν_s.withDensity (fun x ↦ ENNReal.ofReal (w n x)) ⟂ₘ γ n :=
      (Measure.mutuallySingular_singularPart ν m).mono_ac
        (withDensity_absolutelyContinuous _ _) (withDensity_absolutelyContinuous _ _)
    have hadd : μ_n =
        ν_s.withDensity (fun x ↦ ENNReal.ofReal (w n x)) + (γ n).withDensity g_dens := by
      have h1 : μ_n = ν.withDensity (fun x ↦ ENNReal.ofReal (w n x)) := cut_toMeasure (w n) μ
      rw [h1]
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add ν m]
      rw [withDensity_add_measure]
      congr 1
      rw [← withDensity_mul _ (Measure.measurable_rnDeriv ν m) hwn_meas,
        ← withDensity_mul _ hγ_dens_meas hg_meas]
      congr 1
      funext x
      dsimp only [g_dens]
      have hWx : 0 < W x := hW_pos x
      have hpow1 : W x ^ (-(q / (1 - q))) * W x ^ (1 / (1 - q)) = W x := by
        rw [← Real.rpow_add hWx]
        have hexp : -(q / (1 - q)) + 1 / (1 - q) = 1 := by field_simp [h1q.ne']; ring
        rw [hexp, Real.rpow_one]
      have hprod : ENNReal.ofReal (φ n x * W x ^ (-(q / (1 - q)))) *
          ENNReal.ofReal (W x ^ (1 / (1 - q))) = ENNReal.ofReal (w n x) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (hφ_nn n x) (Real.rpow_nonneg hWx.le _)),
          mul_assoc, hpow1, hφ_mul_W n x]
      calc
        ν.rnDeriv m x * ENNReal.ofReal (w n x)
            = ENNReal.ofReal (w n x) * ν.rnDeriv m x := mul_comm _ _
        _ = ENNReal.ofReal (φ n x * W x ^ (-(q / (1 - q)))) *
              (ENNReal.ofReal (W x ^ (1 / (1 - q))) * ν.rnDeriv m x) := by
            rw [← mul_assoc, hprod]
    have hsp : μ_n.singularPart (γ n) = ν_s.withDensity (fun x ↦ ENNReal.ofReal (w n x)) :=
      (Measure.eq_singularPart hg_meas hsing hadd).symm
    have hrn : g_dens =ᵐ[γ n] μ_n.rnDeriv (γ n) := Measure.eq_rnDeriv hg_meas hsing hadd
    have hrn_lt : ∀ᵐ x ∂(γ n), ν.rnDeriv m x < ⊤ :=
      (withDensity_absolutelyContinuous _ _) (Measure.rnDeriv_lt_top ν m)
    have hdens_eq : ∀ᵐ x ∂(γ n),
        dens μ_n (γ n) x = W x ^ (1 / (1 - q)) * measureDensity ⟨μ⟩ m x := by
      filter_upwards [hrn, hrn_lt] with x hx hlt
      change (μ_n.rnDeriv (γ n) x).toReal = W x ^ (1 / (1 - q)) * (ν.rnDeriv m x).toReal
      rw [← hx]
      dsimp only [g_dens]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (hW_pos x).le _)]
    unfold Fhat
    rw [hslope_one, one_mul, hsp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    congr 1
    have hcongr : ∫⁻ x, ENNReal.ofReal (G (dens μ_n (γ n) x)) ∂(γ n) =
        ∫⁻ x, ENNReal.ofReal (G (W x ^ (1 / (1 - q)) * measureDensity ⟨μ⟩ m x)) ∂(γ n) :=
      lintegral_congr_ae (hdens_eq.mono fun x hx ↦ by dsimp only; rw [hx])
    have hG_meas : Measurable (fun x ↦
        ENNReal.ofReal (G (W x ^ (1 / (1 - q)) * measureDensity ⟨μ⟩ m x))) := by
      have harg : Measurable (fun x ↦ W x ^ (1 / (1 - q)) * measureDensity ⟨μ⟩ m x) :=
        (hW_meas.pow_const _).mul (measureDensity_measurable ⟨μ⟩ m)
      have hG_m : Measurable G :=
        (measurable_id.sub (measurable_id.pow_const q)).add measurable_const
      exact (hG_m.comp harg).ennreal_ofReal
    rw [hcongr, lintegral_withDensity_eq_lintegral_mul m hγ_dens_meas hG_meas]
    refine lintegral_congr fun x ↦ ?_
    have hWx_nn : 0 ≤ W x ^ (-(q / (1 - q))) := Real.rpow_nonneg (hW_pos x).le _
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hφ_nn n x) hWx_nn),
      mul_assoc, hG_scale x (measureDensity_nonneg ⟨μ⟩ m x),
      ENNReal.ofReal_mul (hφ_nn n x)]
  -- Supremum over `n : ℕ` by Monotone Convergence
  have hiSup_eval (μ : FiniteMeasure X) :
      ⨆ n : ℕ, Fhat G (γ n) p (cut (w n) μ : Measure X) =
        (∫⁻ x, ENNReal.ofReal (H μ x) ∂m) +
          ∫⁻ x, ENNReal.ofReal (W x) ∂((μ : Measure X).singularPart m) := by
    simp_rw [hFhat_eval]
    have hm1 : Monotone fun n : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (φ n x) * ENNReal.ofReal (H μ x) ∂m :=
      fun n k hnk ↦ lintegral_mono fun x ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hφ_mono x hnk)) _
    have hm2 : Monotone fun n : ℕ ↦
        ∫⁻ x, ENNReal.ofReal (w n x) ∂((μ : Measure X).singularPart m) :=
      fun n k hnk ↦ lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hw_mono x hnk)
    rw [← ENNReal.iSup_add_iSup_of_monotone hm1 hm2]
    congr 1
    · have hmeas_n (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (φ n x) * ENNReal.ofReal (H μ x)) :=
        (hφ_meas n).ennreal_ofReal.mul (hH_meas μ).ennreal_ofReal
      rw [← lintegral_iSup hmeas_n
        (fun n k hnk x ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hφ_mono x hnk)) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.iSup_mul, hφ_sup x, one_mul]
    · rw [← lintegral_iSup
        (fun n ↦ (w n).continuous.measurable.ennreal_ofReal)
        (fun n k hnk x ↦ ENNReal.ofReal_le_ofReal (hw_mono x hnk))]
      exact lintegral_congr fun x ↦ hw_sup x
  -- Exact identity for `confinedNegPowerEnergy m q V ⟨μ⟩` in BOTH domain and off-domain cases
  let I_W : ℝ := ∫ x, W x ^ (-(q / (1 - q))) ∂m
  have hkey : ∀ μ : FiniteMeasure X,
      confinedNegPowerEnergy m q V ⟨μ⟩ =
        (((⨆ n : ℕ, Fhat G (γ n) p (cut (w n) μ : Measure X)) : ℝ≥0∞) : EReal) +
          ((-C0 * (μ.mass : ℝ) - b_q * I_W : ℝ) : EReal) := by
    intro μ
    rw [hiSup_eval μ]
    by_cases hV_int : Integrable V (μ : Measure X)
    · obtain ⟨hρq_int, _, _, _⟩ :=
        confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := ⟨μ⟩) hV_int
      have hW_int_μ : Integrable W (μ : Measure X) := hV_int.add (integrable_const C0)
      obtain ⟨hW_mul, hW_s, hW_split⟩ := integrable_measureDensity_split m ⟨μ⟩ hW_int_μ
      have hH_int : Integrable (H μ) m := (hW_mul.sub hρq_int).add (hW_int.const_mul b_q)
      have hl1 : ∫⁻ x, ENNReal.ofReal (H μ x) ∂m = ENNReal.ofReal (∫ x, H μ x ∂m) :=
        (ofReal_integral_eq_lintegral_ofReal hH_int (Eventually.of_forall (hH_nn μ))).symm
      have hl2 : ∫⁻ x, ENNReal.ofReal (W x) ∂((μ : Measure X).singularPart m) =
          ENNReal.ofReal (∫ x, W x ∂((μ : Measure X).singularPart m)) :=
        (ofReal_integral_eq_lintegral_ofReal hW_s (Eventually.of_forall fun x ↦ (hW_pos x).le)).symm
      have hH_val : ∫ x, H μ x ∂m =
          ∫ x, W x * measureDensity ⟨μ⟩ m x ∂m - ∫ x, measureDensity ⟨μ⟩ m x ^ q ∂m + b_q * I_W := by
        have hsub_int : Integrable (fun x ↦ W x * measureDensity ⟨μ⟩ m x -
            measureDensity ⟨μ⟩ m x ^ q) m := hW_mul.sub hρq_int
        have hbq_int : Integrable (fun x ↦ b_q * W x ^ (-(q / (1 - q)))) m :=
          hW_int.const_mul b_q
        dsimp only [H, I_W]
        rw [integral_add hsub_int hbq_int, integral_sub hW_mul hρq_int, integral_const_mul]
      have hW_eq_V : ∫ x, W x ∂(μ : Measure X) = ∫ x, V x ∂(μ : Measure X) + C0 * (μ.mass : ℝ) := by
        dsimp only [W]
        rw [integral_add hV_int (integrable_const C0), integral_const, smul_eq_mul, mul_comm]
        rfl
      have hsum_nn : 0 ≤ (∫ x, H μ x ∂m) + ∫ x, W x ∂((μ : Measure X).singularPart m) :=
        add_nonneg (integral_nonneg (hH_nn μ)) (integral_nonneg fun x ↦ (hW_pos x).le)
      rw [hl1, hl2, ← ENNReal.ofReal_add (integral_nonneg (hH_nn μ))
        (integral_nonneg fun x ↦ (hW_pos x).le),
        EReal.coe_ennreal_ofReal, max_eq_left hsum_nn, ← EReal.coe_add]
      unfold confinedNegPowerEnergy
      rw [ite_eq_left ⟨hV_int, hρq_int⟩]
      congr 1
      linarith
    · -- Off domain: `¬ Integrable V μ`, so `confinedNegPowerEnergy = ⊤` and the lintegral sum is `⊤`
      have hnot_dom : ¬ (Integrable V (μ : Measure X) ∧
          Integrable (fun x ↦ measureDensity ⟨μ⟩ m x ^ q) m) := fun h ↦ hV_int h.1
      have htop_lhs : confinedNegPowerEnergy m q V ⟨μ⟩ = ⊤ := by
        unfold confinedNegPowerEnergy
        exact ite_eq_right hnot_dom
      have hW_not_int : ¬ Integrable W (μ : Measure X) := fun hW_i ↦ by
        apply hV_int
        exact (hW_i.sub (integrable_const C0)).congr
          (Eventually.of_forall fun x ↦ by dsimp only [W, Pi.sub_apply]; ring)
      have hW_lint_top : ∫⁻ x, ENNReal.ofReal (W x) ∂(μ : Measure X) = ⊤ := by
        by_contra hne
        apply hW_not_int
        exact ⟨hW_cont.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (hW_pos x).le)).mpr
            (lt_top_iff_ne_top.mpr hne)⟩
      have hsum_top : (∫⁻ x, ENNReal.ofReal (H μ x) ∂m) +
          ∫⁻ x, ENNReal.ofReal (W x) ∂((μ : Measure X).singularPart m) = ⊤ := by
        by_contra hne
        have hH_lt : ∫⁻ x, ENNReal.ofReal (H μ x) ∂m < ⊤ :=
          lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mp hne).1
        have hS_lt : ∫⁻ x, ENNReal.ofReal (W x) ∂((μ : Measure X).singularPart m) < ⊤ :=
          lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mp hne).2
        have hAC_lt : ∫⁻ x, ENNReal.ofReal (W x) ∂(m.withDensity ((μ : Measure X).rnDeriv m)) < ⊤ := by
          rw [lintegral_withDensity_eq_lintegral_mul m (Measure.measurable_rnDeriv _ _)
            hW_meas.ennreal_ofReal]
          have hcongr : ∫⁻ x, ((μ : Measure X).rnDeriv m * fun x ↦ ENNReal.ofReal (W x)) x ∂m =
              ∫⁻ x, ENNReal.ofReal (W x * measureDensity ⟨μ⟩ m x) ∂m := by
            refine lintegral_congr_ae ?_
            filter_upwards [Measure.rnDeriv_lt_top (μ : Measure X) m] with x hlt
            change (μ : Measure X).rnDeriv m x * ENNReal.ofReal (W x) =
              ENNReal.ofReal (W x * ((μ : Measure X).rnDeriv m x).toReal)
            conv_lhs => rw [← ENNReal.ofReal_toReal hlt.ne]
            rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
          rw [hcongr]
          let c2 : ℝ := 2 * (1 - q) * (2 * q) ^ (q / (1 - q))
          have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
          have hle : ∫⁻ x, ENNReal.ofReal (W x * measureDensity ⟨μ⟩ m x) ∂m ≤
              2 * ∫⁻ x, ENNReal.ofReal (H μ x) ∂m +
                ENNReal.ofReal c2 * ∫⁻ x, ENNReal.ofReal (W x ^ (-(q / (1 - q)))) ∂m := by
            rw [← lintegral_const_mul _ (hH_meas μ).ennreal_ofReal,
              ← lintegral_const_mul _ (hW_meas.pow_const _).ennreal_ofReal,
              ← lintegral_add_left ((hH_meas μ).ennreal_ofReal.const_mul 2)]
            refine lintegral_mono fun x ↦ ?_
            have hy := young_negPower_coercivity_split (C0 := 0) hq0 hq1
              (by simpa [W] using hW_pos x) (measureDensity_nonneg ⟨μ⟩ m x)
            simp only [add_zero] at hy
            have hpt : W x * measureDensity ⟨μ⟩ m x ≤
                2 * H μ x + c2 * W x ^ (-(q / (1 - q))) := by
              have hbq_nn : 0 ≤ b_q * W x ^ (-(q / (1 - q))) :=
                mul_nonneg hb_nn (Real.rpow_nonneg (hW_pos x).le _)
              dsimp only [H, c2]
              linarith
            calc
              ENNReal.ofReal (W x * measureDensity ⟨μ⟩ m x)
                  ≤ ENNReal.ofReal (2 * H μ x + c2 * W x ^ (-(q / (1 - q)))) :=
                ENNReal.ofReal_le_ofReal hpt
              _ = ENNReal.ofReal (2 * H μ x) + ENNReal.ofReal (c2 * W x ^ (-(q / (1 - q)))) :=
                ENNReal.ofReal_add (mul_nonneg zero_le_two (hH_nn μ x))
                  (mul_nonneg hc2_nn (Real.rpow_nonneg (hW_pos x).le _))
              _ = 2 * ENNReal.ofReal (H μ x) +
                  ENNReal.ofReal c2 * ENNReal.ofReal (W x ^ (-(q / (1 - q)))) := by
                rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
                  ENNReal.ofReal_mul hc2_nn]
          exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hH_lt,
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_pow_lt_top⟩)
        have htot_lt : ∫⁻ x, ENNReal.ofReal (W x) ∂(μ : Measure X) < ⊤ := by
          conv_lhs => rw [← Measure.singularPart_add_rnDeriv (μ : Measure X) m]
          rw [lintegral_add_measure]
          exact ENNReal.add_lt_top.mpr ⟨hS_lt, hAC_lt⟩
        exact htot_lt.ne hW_lint_top
      rw [htop_lhs, hsum_top, EReal.coe_ennreal_top, EReal.top_add_coe]
  rw [funext hkey]
  have hlsc_sup : LowerSemicontinuous
      (fun μ : FiniteMeasure X ↦ ⨆ n : ℕ, Fhat G (γ n) p (cut (w n) μ : Measure X)) :=
    lowerSemicontinuous_iSup fun n ↦
      LowerSemicontinuous.comp (lowerSemicontinuous_Fhat (γ n) hmin) (continuous_cut (w n) (hw_nn n))
  refine LowerSemicontinuous.add'
    (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hlsc_sup
      fun _ _ hab ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hab)
    (continuous_coe_real_ereal.comp
      (((continuous_const.mul (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)).sub
        continuous_const))).lowerSemicontinuous
    fun μ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end NarrowLSC

/-- `[on actual measures]` **Lemma 3.1(1) (`HK` lower semicontinuity of `𝓔_{q, V}` on `(HKMeasure X, HK)`).** -/
theorem lowerSemicontinuous_confinedNegPowerEnergy_hk
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    LowerSemicontinuous (confinedNegPowerEnergy m q V) :=
  LowerSemicontinuous.comp
    (lowerSemicontinuous_confinedNegPowerEnergy_narrow m hq0 hq1 hV hW_pos hW_int)
    HKMeasure.continuous_toFiniteMeasure

/-! ## Part 3: Compactness of Closed Mass-Capped Sublevels under Confinement (`[on actual measures]`) -/

/-- `[on actual measures]` **Lemma 3.1(1) (Narrow compactness of closed mass-capped energy sublevels).**
Under `Tendsto V (cocompact X) atTop`, for every `c, M : ℝ`, the closed mass-capped energy sublevel
`{μ : FiniteMeasure X | confinedNegPowerEnergy m q V ⟨μ⟩ ≤ (c : EReal) ∧ (μ.mass : ℝ) ≤ M}`
is compact in the narrow topology on `FiniteMeasure X`. -/
theorem isCompact_confinedNegPowerEnergy_capped_sublevel_narrow
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop) (c M : ℝ) :
    IsCompact {μ : FiniteMeasure X |
      confinedNegPowerEnergy m q V ⟨μ⟩ ≤ (c : EReal) ∧ (μ.mass : ℝ) ≤ M} := by
  let S : Set (FiniteMeasure X) :=
    {μ : FiniteMeasure X | confinedNegPowerEnergy m q V ⟨μ⟩ ≤ (c : EReal) ∧ (μ.mass : ℝ) ≤ M}
  have hlsc := lowerSemicontinuous_confinedNegPowerEnergy_narrow m hq0 hq1 hV hW_pos hW_int
  have hS_closed : IsClosed S :=
    (hlsc.isClosed_preimage (c : EReal)).inter
      (isClosed_le (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass) continuous_const)
  have hmass : ∀ μ ∈ S, μ.mass ≤ M.toNNReal := fun μ hμ ↦ by
    change (μ.mass : ℝ) ≤ (M.toNNReal : ℝ)
    exact hμ.2.trans (Real.le_coe_toNNReal M)
  let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
  let E_cap : ℝ := max (2 * (c + |C0| * max M 0 + K0)) 1
  have hE_cap_pos : 0 < E_cap := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htight : IsTightMeasureSet (FiniteMeasure.toMeasure '' S) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ htop ▸ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    let A : ℝ := E_cap / ε.toReal
    have hA_pos : 0 < A := div_pos hE_cap_pos hε_pos
    have hmem : {x : X | A ≤ V x + C0} ∈ cocompact X :=
      (hconf.atTop_add tendsto_const_nhds) (Ici_mem_atTop A)
    obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hmem
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    have hdom : ⟨μ⟩ ∈ dom (confinedNegPowerEnergy m q V) :=
      lt_of_le_of_lt hμ.1 (EReal.coe_lt_top c)
    have hV_int : Integrable V (μ : Measure X) :=
      (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int ⟨μ⟩).mp hdom
    obtain ⟨_, _, _, hcoerc⟩ :=
      confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := ⟨μ⟩) hV_int
    have hE_le : (confinedNegPowerEnergy m q V ⟨μ⟩).toReal ≤ c := by
      have h1 := EReal.toReal_le_toReal hμ.1 (confinedNegPowerEnergy_ne_bot m q V ⟨μ⟩)
        (EReal.coe_ne_top c)
      simpa using h1
    have hC0_le : C0 * (μ : Measure X).real Set.univ ≤ |C0| * max M 0 := by
      have hmass_nn : 0 ≤ (μ : Measure X).real Set.univ := measureReal_nonneg
      have hmass_le : (μ : Measure X).real Set.univ ≤ max M 0 := by
        have h1 : (μ : Measure X).real Set.univ = (μ.mass : ℝ) := rfl
        rw [h1]
        exact hμ.2.trans (le_max_left M 0)
      calc
        C0 * (μ : Measure X).real Set.univ ≤ |C0| * (μ : Measure X).real Set.univ :=
          mul_le_mul_of_nonneg_right (le_abs_self C0) hmass_nn
        _ ≤ |C0| * max M 0 := mul_le_mul_of_nonneg_left hmass_le (abs_nonneg C0)
    have hW_bound : ∫ x, (V x + C0) ∂(μ : Measure X) ≤ E_cap := by
      have h1 : (1 / 2) * ∫ x, (V x + C0) ∂(μ : Measure X) ≤ c + |C0| * max M 0 + K0 := by
        dsimp only [K0]
        linarith
      exact (by linarith : ∫ x, (V x + C0) ∂(μ : Measure X) ≤ 2 * (c + |C0| * max M 0 + K0)).trans
        (le_max_left _ _)
    have hW_int_μ : Integrable (fun x ↦ V x + C0) (μ : Measure X) :=
      hV_int.add (integrable_const C0)
    have hmarkov : A * ((μ : Measure X) Kᶜ).toReal ≤ ∫ x, (V x + C0) ∂(μ : Measure X) := by
      have h1 : A * ((μ : Measure X) Kᶜ).toReal = ∫ _x in Kᶜ, A ∂(μ : Measure X) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [h1]
      calc
        ∫ _x in Kᶜ, A ∂(μ : Measure X)
            ≤ ∫ x in Kᶜ, (V x + C0) ∂(μ : Measure X) :=
          setIntegral_mono_on (integrable_const A).integrableOn hW_int_μ.integrableOn
            hK.isClosed.measurableSet.compl fun x hx ↦ hKsub hx
        _ ≤ ∫ x, (V x + C0) ∂(μ : Measure X) :=
          setIntegral_le_integral hW_int_μ (Eventually.of_forall fun x ↦ (hW_pos x).le)
    have hreal_le : ((μ : Measure X) Kᶜ).toReal ≤ ε.toReal := by
      have h1 : A * ((μ : Measure X) Kᶜ).toReal ≤ E_cap := hmarkov.trans hW_bound
      have h2 : (E_cap / ε.toReal) * ((μ : Measure X) Kᶜ).toReal ≤ E_cap := h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hε_pos] at h2
      exact le_of_mul_le_mul_left h2 hE_cap_pos
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp hreal_le
  have hcl : IsCompact (closure S) :=
    FiniteMeasureOps.isCompact_closure_of_mass_le_of_tight M.toNNReal hmass htight
  rwa [hS_closed.closure_eq] at hcl

/-- `[on actual measures]` **Lemma 3.1(1) (`HK` compactness of closed mass-capped energy sublevels).**
Under `Tendsto V (cocompact X) atTop`, for every `c, M : ℝ`, the closed mass-capped energy sublevel
`{μ : HKMeasure X | confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧ ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M}`
is compact in `(HKMeasure X, HK)`. -/
theorem isCompact_confinedNegPowerEnergy_capped_sublevel_hk
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop) (c M : ℝ) :
    IsCompact {μ : HKMeasure X |
      confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
        ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M} := by
  have hnar := isCompact_confinedNegPowerEnergy_capped_sublevel_narrow m hq0 hq1 hV hW_pos hW_int
    hconf c M
  have hpre : {μ : HKMeasure X |
        confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
          ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M} =
      HKMeasure.narrowHomeomorph ⁻¹' {μ : FiniteMeasure X |
        confinedNegPowerEnergy m q V ⟨μ⟩ ≤ (c : EReal) ∧ (μ.mass : ℝ) ≤ M} := by
    ext μ
    change (confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
      ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M) ↔
      (confinedNegPowerEnergy m q V ⟨μ.toFiniteMeasure⟩ ≤ (c : EReal) ∧
        (μ.toFiniteMeasure.mass : ℝ) ≤ M)
    have hmass : ((μ.toFiniteMeasure : Measure X) Set.univ).toReal =
        (μ.toFiniteMeasure.mass : ℝ) := by
      rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [hmass]
  rw [hpre]
  exact (HKMeasure.narrowHomeomorph (X := X)).isCompact_preimage.mpr hnar

/-- `[on actual measures]` **Lemma 3.1(1) (Relative compactness of any mass-bounded subset of a sublevel).** -/
theorem isCompact_closure_confinedNegPowerEnergy_sublevel_of_mass_bdd
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop) {T : Set (HKMeasure X)} {c M : ℝ}
    (hT : ∀ μ ∈ T, confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
      ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M) :
    IsCompact (closure T) :=
  (isCompact_confinedNegPowerEnergy_capped_sublevel_hk m hq0 hq1 hV hW_pos hW_int hconf c M).closure_of_subset
    hT

end EVIPaper.E6
