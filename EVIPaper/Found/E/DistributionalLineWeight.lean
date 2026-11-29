module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.WeightedLineCharacteristic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Distributional weight inequalities on the real line

Testing the second derivative of a power of the weight gives a smooth approximation
with multiplicative error controlled by the Lipschitz constant of the log-potential.
The result includes the translated exponential weights at the critical slope.
Proofs by antigravity. Equivalence with smooth compactly supported tests
and canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open scoped ENNReal NNReal ContDiff

/-- `[pointwise]` **Distributional admissible 1D log-potential for `negPow q`** (`E6.md` §2.1):
`W : ℝ → ℝ` is globally Lipschitz, `exp (-W) ∈ L¹(ℝ)`, and its power
`h := (exp (-W)) ^ ((1 - q) / (3 * q - 1))` satisfies the linear distributional inequality
`∫ h · φ'' ≤ ((4 - 6 * q) / (3 * q - 1)) * ∫ h · φ` for every nonnegative `φ ∈ C²_c(ℝ)`. -/
structure DistributionalAdmissibleWeight1D (q : ℝ) (W : ℝ → ℝ) : Prop where
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L W
  integrable : Integrable (fun x : ℝ ↦ Real.exp (-W x)) volume
  distributional_le : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
    ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * deriv (deriv φ) x ∂volume ≤
      ((4 - 6 * q) / (3 * q - 1)) *
        ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * φ x ∂volume

/-- Every compactly supported `C²` function vanishes along with its first derivative outside an
open interval `(c - R, c + R)`. -/
private theorem exists_radius_tsupport_subset_Ioo {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ)
    (c : ℝ) :
    ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Ioo (c - R) (c + R) ∧
      (∀ x : ℝ, x ∉ Ioo (c - R) (c + R) → φ x = 0 ∧ deriv φ x = 0 ∧ deriv (deriv φ) x = 0) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_ball c
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hsub : tsupport φ ⊆ Ioo (c - R) (c + R) := by
    intro x hx
    have hball : x ∈ Metric.ball c R₀ := hR₀ hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have hRle : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _)
    exact ⟨by linarith, by linarith⟩
  have hopen : IsOpen (Ioo (c - R) (c + R)) := isOpen_Ioo
  refine ⟨R, hR, hsub, fun x hx ↦ ?_⟩
  have hxnot : x ∉ tsupport φ := fun h ↦ hx (hsub h)
  have hev0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxnot
  have hφ0 : φ x = 0 := hev0.eq_of_nhds
  have hev1 : deriv φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hev0.eventuallyEq_nhds] with y hy
    simpa [deriv_const] using hy.deriv_eq
  have hφ1 : deriv φ x = 0 := hev1.eq_of_nhds
  have hφ2 : deriv (deriv φ) x = 0 := by
    simpa [deriv_const] using hev1.deriv_eq
  exact ⟨hφ0, hφ1, hφ2⟩

/-- Full-line integral of `f` supported inside `Ioo a b` equals the interval integral on `a..b`. -/
private theorem integral_eq_intervalIntegral_of_vanish_compl {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hvan : ∀ x : ℝ, x ∉ Ioo a b → f x = 0) :
    ∫ x : ℝ, f x ∂volume = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  apply hvan x
  intro hIoo
  exact hx ⟨hIoo.1, hIoo.2.le⟩

private theorem secondDeriv_test_le_of_pointwise {h φ : ℝ → ℝ} {κ : ℝ}
    (hh_cd : ContDiff ℝ 2 h) (hclass : ∀ x, deriv (deriv h) x ≤ κ * h x)
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∫ x, h x * deriv (deriv φ) x ≤ κ * ∫ x, h x * φ x := by
  obtain ⟨R, hR, _, hvan⟩ := exists_radius_tsupport_subset_Ioo hsupp 0
  have ha_le : -R ≤ R := by linarith
  have h0_eq : ∀ x : ℝ, x ∉ Ioo (-R) R → h x * deriv (deriv φ) x = 0 := fun x hx ↦ by
    have hv := (hvan x (by simpa using hx)).2.2
    rw [hv, mul_zero]
  have h1_eq : ∀ x : ℝ, x ∉ Ioo (-R) R → h x * φ x = 0 := fun x hx ↦ by
    have hv := (hvan x (by simpa using hx)).1
    rw [hv, mul_zero]
  rw [integral_eq_intervalIntegral_of_vanish_compl ha_le h0_eq,
    integral_eq_intervalIntegral_of_vanish_compl ha_le h1_eq]
  have hh_d1 : ∀ x : ℝ, HasDerivAt h (deriv h x) x :=
    fun x ↦ (hh_cd.differentiable (by decide) x).hasDerivAt
  have hh_d2 : ∀ x : ℝ, HasDerivAt (deriv h) (deriv (deriv h) x) x :=
    fun x ↦ ((hh_cd.contDiffAt.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hφ_d1 : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x ↦ (hφ.differentiable (by decide) x).hasDerivAt
  have hφ_d2 : ∀ x : ℝ, HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    fun x ↦ ((hφ.contDiffAt.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hh1_cont : Continuous (deriv h) := hh_cd.continuous_deriv (by decide)
  have hh2_cont : Continuous (deriv (deriv h)) := by
    have h1 : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.mp hh_cd).2.2
    exact h1.continuous_deriv (by decide)
  have hφ1_cont : Continuous (deriv φ) := hφ.continuous_deriv (by decide)
  have hφ2_cont : Continuous (deriv (deriv φ)) := by
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    exact h1.continuous_deriv (by decide)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (fun x _ ↦ hh_d1 x) (fun x _ ↦ hφ_d2 x)
    (hh1_cont.intervalIntegrable (-R) R) (hφ2_cont.intervalIntegrable (-R) R)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R) (b := R)
    (fun x _ ↦ hh_d2 x) (fun x _ ↦ hφ_d1 x)
    (hh2_cont.intervalIntegrable (-R) R) (hφ1_cont.intervalIntegrable (-R) R)
  have hR_not : R ∉ Ioo (0 - R) (0 + R) := by simp
  have hnegR_not : -R ∉ Ioo (0 - R) (0 + R) := by simp
  have hbd_R := hvan R hR_not
  have hbd_negR := hvan (-R) hnegR_not
  have hIBP : ∫ x in (-R)..R, h x * deriv (deriv φ) x = ∫ x in (-R)..R, deriv (deriv h) x * φ x := by
    rw [hibp1, hibp2, hbd_R.1, hbd_R.2.1, hbd_negR.1, hbd_negR.2.1]
    ring
  rw [hIBP, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ha_le
    ((hh2_cont.mul hφ.continuous).intervalIntegrable (-R) R)
    ((continuous_const.mul (hh_cd.continuous.mul hφ.continuous)).intervalIntegrable (-R) R) ?_
  intro x _
  have hle : deriv (deriv h) x ≤ κ * h x := hclass x
  calc deriv (deriv h) x * φ x ≤ (κ * h x) * φ x := mul_le_mul_of_nonneg_right hle (hφ_nn x)
    _ = κ * (h x * φ x) := by ring

/-- `[pointwise]` **Smooth log-potential inclusion:** every globally Lipschitz `W ∈ C²(ℝ)` with
`exp (-W) ∈ L¹(ℝ)` satisfying `(2.2)` pointwise satisfies `DistributionalAdmissibleWeight1D q W`. -/
theorem distributionalAdmissibleWeight1D_of_potential {q : ℝ} (hqlo : 1 / 3 < q) {W : ℝ → ℝ}
    (hlip : ∃ L : ℝ≥0, LipschitzWith L W) (hW : ContDiff ℝ 2 W)
    (hint : Integrable (fun x : ℝ ↦ Real.exp (-W x)) volume)
    (hineq : ∀ x : ℝ,
      (1 - q) ^ 2 * deriv W x ^ 2 ≤
        (4 - 6 * q + (1 - q) * deriv (deriv W) x) * (3 * q - 1)) :
    DistributionalAdmissibleWeight1D q W := by
  have hadm := admissibleWeight1D_of_potential hqlo hW hint hineq
  let β : ℝ := (1 - q) / (3 * q - 1)
  let κ : ℝ := (4 - 6 * q) / (3 * q - 1)
  let h : ℝ → ℝ := fun x ↦ Real.exp (-W x) ^ β
  have hh_cd : ContDiff ℝ 2 h := by
    have hpow : h = fun x ↦ Real.exp (-(β * W x)) := by
      ext x; dsimp only [h]; rw [← Real.exp_mul]; congr 1; ring
    rw [hpow]
    exact Real.contDiff_exp.comp (contDiff_const.mul hW).neg
  refine ⟨hlip, hint, fun φ hφ hsupp hφ_nn ↦ ?_⟩
  exact secondDeriv_test_le_of_pointwise hh_cd hadm.secondDeriv_le hφ hsupp hφ_nn

/-- The smooth bump before rescaling and normalizing its integral. -/
private def stdBump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem stdBump0_integral_pos : 0 < ∫ t : ℝ, stdBump0 t ∂volume := by
  have hint : Integrable stdBump0 volume :=
    stdBump0.continuous.integrable_of_hasCompactSupport stdBump0.hasCompactSupport
  have h1 : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ∂volume ≤ ∫ t : ℝ, stdBump0 t ∂volume := by
    calc ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ∂volume
        = ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), stdBump0 t ∂volume := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
          symm
          apply stdBump0.one_of_mem_closedBall
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
          change -((1 : ℝ) / 2) ≤ t ∧ t ≤ 1 / 2
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      _ ≤ ∫ t : ℝ, stdBump0 t ∂volume :=
          setIntegral_le_integral hint (Eventually.of_forall fun t ↦ stdBump0.nonneg)
  have hvol : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) ∂volume = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
    norm_num
  linarith

private def stdMollifier (ε : ℝ) (y : ℝ) : ℝ :=
  ε⁻¹ * ((∫ t : ℝ, stdBump0 t ∂volume)⁻¹ * stdBump0 (y / ε))

private theorem stdMollifier_props {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (stdMollifier ε) ∧
    HasCompactSupport (stdMollifier ε) ∧
    (∀ y : ℝ, 0 ≤ stdMollifier ε y) ∧
    (∀ y : ℝ, ε ≤ |y| → stdMollifier ε y = 0) ∧
    (∀ y : ℝ, ε < |y| → deriv (stdMollifier ε) y = 0 ∧ deriv (deriv (stdMollifier ε)) y = 0) ∧
    ∫ y : ℝ, stdMollifier ε y ∂volume = 1 := by
  have hIpos : 0 < ∫ t : ℝ, stdBump0 t ∂volume := stdBump0_integral_pos
  have hcd : ContDiff ℝ ∞ (stdMollifier ε) := by
    unfold stdMollifier
    exact contDiff_const.mul (contDiff_const.mul (stdBump0.contDiff.comp (contDiff_id.div_const ε)))
  have hnn : ∀ y : ℝ, 0 ≤ stdMollifier ε y := fun y ↦ by
    unfold stdMollifier
    exact mul_nonneg (inv_nonneg.mpr hε.le) (mul_nonneg (inv_nonneg.mpr hIpos.le) stdBump0.nonneg)
  have hzero : ∀ y : ℝ, ε ≤ |y| → stdMollifier ε y = 0 := fun y hy ↦ by
    unfold stdMollifier
    have h1 : stdBump0.rOut ≤ dist (y / ε) 0 := by
      change (1 : ℝ) ≤ dist (y / ε) 0
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε, one_le_div hε]
      exact hy
    rw [stdBump0.zero_of_le_dist h1, mul_zero, mul_zero]
  have hsupp : HasCompactSupport (stdMollifier ε) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
    intro y hy
    by_contra hnot
    have hge : ε ≤ |y| := by
      rw [mem_Icc] at hnot
      push Not at hnot
      by_cases h1 : -ε ≤ y
      · have h2 : ε < y := hnot h1
        rw [abs_of_pos (hε.trans h2)]; exact h2.le
      · push Not at h1
        rw [abs_of_neg (by linarith)]; linarith
    exact hy (hzero y hge)
  have hvan_d : ∀ y : ℝ, ε < |y| →
      deriv (stdMollifier ε) y = 0 ∧ deriv (deriv (stdMollifier ε)) y = 0 := fun y hy ↦ by
    have hopen : IsOpen {t : ℝ | ε < |t|} := isOpen_lt continuous_const continuous_abs
    have hev0 : stdMollifier ε =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen.mem_nhds hy] with t ht
      exact hzero t (le_of_lt ht)
    have hev1 : deriv (stdMollifier ε) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hev0.eventuallyEq_nhds] with t ht
      simpa [deriv_const] using ht.deriv_eq
    exact ⟨hev1.eq_of_nhds, by simpa [deriv_const] using hev1.deriv_eq⟩
  have hint : ∫ y : ℝ, stdMollifier ε y ∂volume = 1 := by
    unfold stdMollifier
    rw [integral_const_mul, integral_const_mul, Measure.integral_comp_div (fun t ↦ stdBump0 t) ε,
      abs_of_pos hε, smul_eq_mul]
    field_simp [hε.ne', hIpos.ne']
  exact ⟨hcd, hsupp, hnn, hzero, hvan_d, hint⟩

private theorem mollified_weight_of_smooth_tests {q : ℝ} (hqlo : 1 / 3 < q) (hq1 : q < 1)
    {W : ℝ → ℝ} (hint : Integrable (fun x ↦ Real.exp (-W x)) volume)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * deriv (deriv φ) x ≤
        ((4 - 6 * q) / (3 * q - 1)) *
          ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * φ x)
    {L : ℝ≥0} (hL : LipschitzWith L W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w_ε : ℝ → ℝ, AdmissibleWeight1D q w_ε ∧
      ∀ x : ℝ, Real.exp (-(L : ℝ) * ε) * Real.exp (-W x) ≤ w_ε x ∧
        w_ε x ≤ Real.exp ((L : ℝ) * ε) * Real.exp (-W x) := by
  have h3q : 0 < 3 * q - 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  let β : ℝ := (1 - q) / (3 * q - 1)
  have hβ_pos : 0 < β := div_pos h1q h3q
  let κ : ℝ := (4 - 6 * q) / (3 * q - 1)
  let w : ℝ → ℝ := fun x ↦ Real.exp (-W x)
  let h : ℝ → ℝ := fun x ↦ w x ^ β
  have hw_cont : Continuous w := Real.continuous_exp.comp hL.continuous.neg
  have hw_pos : ∀ x : ℝ, 0 < w x := fun _ ↦ Real.exp_pos _
  have hh_cont : Continuous h := hw_cont.rpow_const fun x ↦ Or.inl (hw_pos x).ne'
  have hh_pos : ∀ x : ℝ, 0 < h x := fun x ↦ Real.rpow_pos_of_pos (hw_pos x) β
  obtain ⟨hη_cd, hη_supp, hη_nn, hη_zero, hη_van_d, hη_int⟩ := stdMollifier_props hε
  let η : ℝ → ℝ := stdMollifier ε
  have hη1_cd : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη_cd).2
  have hη2_cd : ContDiff ℝ ∞ (deriv (deriv η)) := (contDiff_infty_iff_deriv.mp hη1_cd).2
  have hη_d1 : ∀ t : ℝ, HasDerivAt η (deriv η t) t :=
    fun t ↦ (hη_cd.differentiable (by decide) t).hasDerivAt
  have hη_d2 : ∀ t : ℝ, HasDerivAt (deriv η) (deriv (deriv η) t) t :=
    fun t ↦ (hη1_cd.differentiable (by decide) t).hasDerivAt
  have hη1_supp : HasCompactSupport (deriv η) := hη_supp.deriv
  have hη2_supp : HasCompactSupport (deriv (deriv η)) := hη1_supp.deriv
  obtain ⟨C1, hC1⟩ := hη1_supp.exists_bound_of_continuous hη1_cd.continuous
  obtain ⟨C2, hC2⟩ := hη2_supp.exists_bound_of_continuous hη2_cd.continuous
  let hε_fn : ℝ → ℝ := fun x ↦ ∫ y : ℝ, h y * η (x - y) ∂volume
  -- Uniform two-sided bound on `hε_fn` via `y ↦ x - y`
  have hhε_bounds : ∀ x : ℝ,
      Real.exp (-(β * (L : ℝ) * ε)) * h x ≤ hε_fn x ∧
        hε_fn x ≤ Real.exp (β * (L : ℝ) * ε) * h x := by
    intro x
    have hchange : hε_fn x = ∫ u : ℝ, h (x - u) * η u ∂volume := by
      dsimp only [hε_fn]
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y ↦ h y * η (x - y)) volume x).symm
    rw [hchange]
    have hint_η : Integrable η volume := hη_cd.continuous.integrable_of_hasCompactSupport hη_supp
    have hint_hu : Integrable (fun u : ℝ ↦ h (x - u) * η u) volume := by
      refine (hh_cont.comp (continuous_const.sub continuous_id) |>.mul hη_cd.continuous).integrable_of_hasCompactSupport ?_
      exact hη_supp.mul_left
    have hlo_pt : ∀ u : ℝ, Real.exp (-(β * (L : ℝ) * ε)) * h x * η u ≤ h (x - u) * η u := by
      intro u
      by_cases hu : ε ≤ |u|
      · dsimp only [η]; rw [hη_zero u hu, mul_zero, mul_zero]
      · push Not at hu
        have hlip := hL.dist_le_mul (x - u) x
        rw [Real.dist_eq, Real.dist_eq, show (x - u) - x = -u by ring, abs_neg] at hlip
        have hWdiff : |W (x - u) - W x| ≤ (L : ℝ) * ε :=
          hlip.trans (mul_le_mul_of_nonneg_left hu.le L.coe_nonneg)
        have hw_lo : Real.exp (-(L : ℝ) * ε) * w x ≤ w (x - u) := by
          dsimp only [w]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hWdiff).2])
        have hh_lo : Real.exp (-(β * (L : ℝ) * ε)) * h x ≤ h (x - u) := by
          have h1 := Real.rpow_le_rpow (by positivity) hw_lo hβ_pos.le
          rw [Real.mul_rpow (Real.exp_pos _).le (hw_pos x).le] at h1
          have hexp : Real.exp (-(L : ℝ) * ε) ^ β = Real.exp (-(β * (L : ℝ) * ε)) := by
            rw [← Real.exp_mul]; congr 1; ring
          rw [hexp] at h1
          exact h1
        exact mul_le_mul_of_nonneg_right hh_lo (hη_nn u)
    have hhi_pt : ∀ u : ℝ, h (x - u) * η u ≤ Real.exp (β * (L : ℝ) * ε) * h x * η u := by
      intro u
      by_cases hu : ε ≤ |u|
      · dsimp only [η]; rw [hη_zero u hu, mul_zero, mul_zero]
      · push Not at hu
        have hlip := hL.dist_le_mul (x - u) x
        rw [Real.dist_eq, Real.dist_eq, show (x - u) - x = -u by ring, abs_neg] at hlip
        have hWdiff : |W (x - u) - W x| ≤ (L : ℝ) * ε :=
          hlip.trans (mul_le_mul_of_nonneg_left hu.le L.coe_nonneg)
        have hw_hi : w (x - u) ≤ Real.exp ((L : ℝ) * ε) * w x := by
          dsimp only [w]
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hWdiff).1])
        have hh_hi : h (x - u) ≤ Real.exp (β * (L : ℝ) * ε) * h x := by
          have h1 := Real.rpow_le_rpow (hw_pos _).le hw_hi hβ_pos.le
          rw [Real.mul_rpow (Real.exp_pos _).le (hw_pos x).le] at h1
          have hexp : Real.exp ((L : ℝ) * ε) ^ β = Real.exp (β * (L : ℝ) * ε) := by
            rw [← Real.exp_mul]; congr 1; ring
          rw [hexp] at h1
          exact h1
        exact mul_le_mul_of_nonneg_right hh_hi (hη_nn u)
    constructor
    · calc Real.exp (-(β * (L : ℝ) * ε)) * h x
          = Real.exp (-(β * (L : ℝ) * ε)) * h x * ∫ u : ℝ, η u ∂volume := by rw [hη_int, mul_one]
        _ = ∫ u : ℝ, Real.exp (-(β * (L : ℝ) * ε)) * h x * η u ∂volume := by rw [integral_const_mul]
        _ ≤ ∫ u : ℝ, h (x - u) * η u ∂volume :=
            integral_mono (hint_η.const_mul _) hint_hu hlo_pt
    · calc ∫ u : ℝ, h (x - u) * η u ∂volume
          ≤ ∫ u : ℝ, Real.exp (β * (L : ℝ) * ε) * h x * η u ∂volume :=
            integral_mono hint_hu (hint_η.const_mul _) hhi_pt
        _ = Real.exp (β * (L : ℝ) * ε) * h x * ∫ u : ℝ, η u ∂volume := by rw [integral_const_mul]
        _ = Real.exp (β * (L : ℝ) * ε) * h x := by rw [hη_int, mul_one]
  -- Helper: locally bounded compact-interval dominating function on `ball x₀ 1`
  have hlocal_bound : ∀ (x₀ : ℝ) (g : ℝ → ℝ) (Cg : ℝ),
      (∀ t : ℝ, ‖g t‖ ≤ Cg) → (∀ t : ℝ, ε < |t| → g t = 0) →
      ∃ bnd : ℝ → ℝ, Integrable bnd volume ∧
        ∀ y : ℝ, ∀ x ∈ Metric.ball x₀ 1, ‖h y * g (x - y)‖ ≤ bnd y := by
    intro x₀ g Cg hCg hg_van
    let K : Set ℝ := Icc (x₀ - (1 + ε)) (x₀ + (1 + ε))
    obtain ⟨Mh, hMh⟩ := (isCompact_Icc (a := x₀ - (1 + ε)) (b := x₀ + (1 + ε))).exists_bound_of_continuousOn
      hh_cont.continuousOn
    refine ⟨K.indicator (fun _ ↦ max Mh 0 * max Cg 0),
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc,
      fun y x hx ↦ ?_⟩
    by_cases hyK : y ∈ K
    · rw [Set.indicator_of_mem hyK, norm_mul]
      exact mul_le_mul ((hMh y hyK).trans (le_max_left _ _))
        ((hCg (x - y)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    · rw [Set.indicator_of_notMem hyK]
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hgt : ε < |x - y| := by
        rw [mem_Icc] at hyK
        push Not at hyK
        have h1 : 1 + ε < |x₀ - y| := by
          by_cases hle : x₀ - (1 + ε) ≤ y
          · have h2 : x₀ + (1 + ε) < y := hyK hle
            rw [abs_of_neg (by linarith)]; linarith
          · push Not at hle
            rw [abs_of_pos (by linarith)]; linarith
        have htri : |x₀ - y| ≤ |x₀ - x| + |x - y| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x₀ - x) (x - y)
        rw [abs_sub_comm x₀ x] at htri
        linarith
      rw [hg_van (x - y) hgt, mul_zero, norm_zero]
  -- First derivative of `hε_fn`
  have hhε_d1 : ∀ x₀ : ℝ, HasDerivAt hε_fn (∫ y : ℝ, h y * deriv η (x₀ - y) ∂volume) x₀ := by
    intro x₀
    obtain ⟨bnd, hbnd_int, hbnd_le⟩ := hlocal_bound x₀ (deriv η) C1 hC1 (fun t ht ↦ (hη_van_d t ht).1)
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y : ℝ ↦ h y * η (x - y)) volume :=
      Eventually.of_forall fun x ↦
        (hh_cont.mul (hη_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (fun y : ℝ ↦ h y * η (x₀ - y)) volume := by
      refine (hh_cont.mul (hη_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      have hcomp : HasCompactSupport (fun y : ℝ ↦ η (x₀ - y)) := by
        simpa [Function.comp_def] using hη_supp.comp_homeomorph (Homeomorph.subLeft x₀)
      exact hcomp.mul_left
    have hF'_meas : AEStronglyMeasurable (fun y : ℝ ↦ h y * deriv η (x₀ - y)) volume :=
      (hh_cont.mul (hη1_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hdiff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1,
        HasDerivAt (fun t ↦ h y * η (t - y)) (h y * deriv η (x - y)) x :=
      Eventually.of_forall fun y x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ η (t - y)) (deriv η (x - y)) x := by
          simpa only [Function.comp_def, mul_one] using
            (hη_d1 (x - y)).comp x ((hasDerivAt_id' x).sub_const y)
        exact h1.const_mul (h y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
      hF_meas hF_int hF'_meas (Eventually.of_forall hbnd_le) hbnd_int hdiff).2
  have hderiv_hε : deriv hε_fn = fun x ↦ ∫ y : ℝ, h y * deriv η (x - y) ∂volume :=
    funext fun x ↦ (hhε_d1 x).deriv
  -- Second derivative of `hε_fn`
  have hhε_d2 : ∀ x₀ : ℝ,
      HasDerivAt (deriv hε_fn) (∫ y : ℝ, h y * deriv (deriv η) (x₀ - y) ∂volume) x₀ := by
    intro x₀
    rw [hderiv_hε]
    obtain ⟨bnd, hbnd_int, hbnd_le⟩ :=
      hlocal_bound x₀ (deriv (deriv η)) C2 hC2 (fun t ht ↦ (hη_van_d t ht).2)
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y : ℝ ↦ h y * deriv η (x - y)) volume :=
      Eventually.of_forall fun x ↦
        (hh_cont.mul (hη1_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (fun y : ℝ ↦ h y * deriv η (x₀ - y)) volume := by
      refine (hh_cont.mul (hη1_cd.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
      have hcomp : HasCompactSupport (fun y : ℝ ↦ deriv η (x₀ - y)) := by
        simpa [Function.comp_def] using hη1_supp.comp_homeomorph (Homeomorph.subLeft x₀)
      exact hcomp.mul_left
    have hF'_meas : AEStronglyMeasurable (fun y : ℝ ↦ h y * deriv (deriv η) (x₀ - y)) volume :=
      (hh_cont.mul (hη2_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hdiff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1,
        HasDerivAt (fun t ↦ h y * deriv η (t - y)) (h y * deriv (deriv η) (x - y)) x :=
      Eventually.of_forall fun y x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ deriv η (t - y)) (deriv (deriv η) (x - y)) x := by
          simpa only [Function.comp_def, mul_one] using
            (hη_d2 (x - y)).comp x ((hasDerivAt_id' x).sub_const y)
        exact h1.const_mul (h y)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
      hF_meas hF_int hF'_meas (Eventually.of_forall hbnd_le) hbnd_int hdiff).2
  have hderiv2_hε : deriv (deriv hε_fn) = fun x ↦ ∫ y : ℝ, h y * deriv (deriv η) (x - y) ∂volume :=
    funext fun x ↦ (hhε_d2 x).deriv
  -- Continuity of `deriv (deriv hε_fn)` via dominated convergence
  have hderiv2_cont : Continuous (deriv (deriv hε_fn)) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [hderiv2_hε]
    obtain ⟨bnd, hbnd_int, hbnd_le⟩ :=
      hlocal_bound x₀ (deriv (deriv η)) C2 hC2 (fun t ht ↦ (hη_van_d t ht).2)
    refine continuousAt_of_dominated (bound := bnd) ?_ ?_ hbnd_int ?_
    · exact Eventually.of_forall fun x ↦
        (hh_cont.mul (hη2_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      exact Eventually.of_forall fun y ↦ hbnd_le y x hx
    · exact Eventually.of_forall fun y ↦
        (continuous_const.mul (hη2_cd.continuous.comp (continuous_id.sub continuous_const))).continuousAt
  have hhε_cd : ContDiff ℝ 2 hε_fn := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hhε_d1 x).differentiableAt, by simp, ?_⟩
    exact contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hhε_d2 x).differentiableAt, hderiv2_cont⟩
  have hhε_pos : ∀ x : ℝ, 0 < hε_fn x := fun x ↦
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hh_pos x)) (hhε_bounds x).1
  -- Distributional inequality transferred to pointwise `deriv (deriv hε_fn) x ≤ κ * hε_fn x`
  have hhε_ineq : ∀ x : ℝ, deriv (deriv hε_fn) x ≤ κ * hε_fn x := by
    intro x
    let φ : ℝ → ℝ := fun y ↦ η (x - y)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      hη_cd.comp (contDiff_const.sub contDiff_id)
    have hφ_supp : HasCompactSupport φ := by
      simpa [φ, Function.comp_def] using hη_supp.comp_homeomorph (Homeomorph.subLeft x)
    have hφ_nn : ∀ y : ℝ, 0 ≤ φ y := fun y ↦ hη_nn (x - y)
    have hφ_d1 : deriv φ = fun y ↦ -deriv η (x - y) := by
      ext y
      have h1 : HasDerivAt φ (-deriv η (x - y)) y := by
        simpa only [Function.comp_def, mul_neg_one] using
          (hη_d1 (x - y)).comp y ((hasDerivAt_id y).const_sub x)
      exact h1.deriv
    have hφ_d2 : deriv (deriv φ) = fun y ↦ deriv (deriv η) (x - y) := by
      ext y
      rw [hφ_d1]
      have h1 : HasDerivAt (fun t : ℝ ↦ -deriv η (x - t)) (deriv (deriv η) (x - y)) y := by
        simpa only [Function.comp_def, mul_neg_one, neg_neg] using
          ((hη_d2 (x - y)).comp y ((hasDerivAt_id' y).const_sub x)).fun_neg
      exact h1.deriv
    have hdist := htest φ hφ_cd hφ_supp hφ_nn
    rw [hderiv2_hε]
    simpa only [hφ_d2, φ, h, w, β, κ, hε_fn] using hdist
  -- Define `w_ε = hε_fn ^ (1 / β)`
  let w_ε : ℝ → ℝ := fun x ↦ hε_fn x ^ (1 / β)
  have hwε_bounds : ∀ x : ℝ,
      Real.exp (-(L : ℝ) * ε) * w x ≤ w_ε x ∧ w_ε x ≤ Real.exp ((L : ℝ) * ε) * w x := by
    intro x
    have hinv_pos : 0 < 1 / β := div_pos zero_lt_one hβ_pos
    have hpow_h : h x ^ (1 / β) = w x := by
      dsimp only [h]
      rw [← Real.rpow_mul (hw_pos x).le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
    constructor
    · have h1 := Real.rpow_le_rpow (by positivity) (hhε_bounds x).1 hinv_pos.le
      rw [Real.mul_rpow (Real.exp_pos _).le (hh_pos x).le, ← Real.exp_mul, hpow_h] at h1
      have hexp : -(β * (L : ℝ) * ε) * (1 / β) = -(L : ℝ) * ε := by field_simp [hβ_pos.ne']
      rwa [hexp] at h1
    · have h1 := Real.rpow_le_rpow (hhε_pos x).le (hhε_bounds x).2 hinv_pos.le
      rw [Real.mul_rpow (Real.exp_pos _).le (hh_pos x).le, ← Real.exp_mul, hpow_h] at h1
      have hexp : β * (L : ℝ) * ε * (1 / β) = (L : ℝ) * ε := by field_simp [hβ_pos.ne']
      rwa [hexp] at h1
  have hwε_cd : ContDiff ℝ 2 w_ε :=
    contDiff_iff_contDiffAt.mpr fun x ↦
      (Real.contDiffAt_rpow_const (p := 1 / β) (Or.inl (hhε_pos x).ne')).comp x hhε_cd.contDiffAt
  have hwε_pos : ∀ x : ℝ, 0 < w_ε x := fun x ↦ Real.rpow_pos_of_pos (hhε_pos x) _
  have hwε_int : Integrable w_ε volume := by
    refine (hint.const_mul (Real.exp ((L : ℝ) * ε))).mono'
      hwε_cd.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hwε_pos x)]
    exact (hwε_bounds x).2
  have hwε_pow : (fun y : ℝ ↦ w_ε y ^ β) = hε_fn := by
    ext y
    dsimp only [w_ε]
    rw [← Real.rpow_mul (hhε_pos y).le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
  refine ⟨w_ε, ⟨hwε_cd, hwε_pos, hwε_int, fun x ↦ ?_⟩, hwε_bounds⟩
  change deriv (deriv (fun y ↦ w_ε y ^ β)) x ≤ κ * (w_ε x ^ β)
  rw [hwε_pow, show w_ε x ^ β = hε_fn x from congrFun hwε_pow x]
  exact hhε_ineq x

/-- `[pointwise]` **Mollification theorem for distributional admissible weights (`E6.md` §2.1):**
for `1/3 < q < 1`, every `DistributionalAdmissibleWeight1D q W` with Lipschitz constant `L`, and every
`ε > 0`, there exists `w_ε : ℝ → ℝ` satisfying `AdmissibleWeight1D q w_ε` and the uniform
two-sided comparison `exp (-L ε) * exp (-W x) ≤ w_ε x ≤ exp (L ε) * exp (-W x)` for all `x : ℝ`. -/
theorem distributionalWeight_mollified_admissible {q : ℝ} (hqlo : 1 / 3 < q) (hq1 : q < 1)
    {W : ℝ → ℝ} (hW : DistributionalAdmissibleWeight1D q W) {L : ℝ≥0} (hL : LipschitzWith L W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w_ε : ℝ → ℝ, AdmissibleWeight1D q w_ε ∧
      ∀ x : ℝ, Real.exp (-(L : ℝ) * ε) * Real.exp (-W x) ≤ w_ε x ∧
        w_ε x ≤ Real.exp ((L : ℝ) * ε) * Real.exp (-W x) := by
  exact mollified_weight_of_smooth_tests hqlo hq1 hW.integrable
    (fun φ hφ ↦ hW.distributional_le φ (hφ.of_le (by simp))) hL hε

/-- For a Lipschitz log-potential with integrable exponential and for 1/3 < q < 1,
the usual distributional inequality on smooth compactly supported nonnegative tests
is equivalent to the formulation on twice continuously differentiable tests. -/
theorem distributionalAdmissibleWeight1D_iff_smoothTests {q : ℝ} (hqlo : 1 / 3 < q)
    (hq1 : q < 1) {W : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L W)
    (hint : Integrable (fun x ↦ Real.exp (-W x)) volume) :
    DistributionalAdmissibleWeight1D q W ↔
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
      ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * deriv (deriv φ) x ≤
        ((4 - 6 * q) / (3 * q - 1)) *
          ∫ x : ℝ, Real.exp (-W x) ^ ((1 - q) / (3 * q - 1)) * φ x) := by
  refine ⟨fun h φ hφ ↦ h.distributional_le φ (hφ.of_le (by simp)), fun htest ↦ ?_⟩
  let β : ℝ := (1 - q) / (3 * q - 1)
  let κ : ℝ := (4 - 6 * q) / (3 * q - 1)
  have hβ : 0 < β := div_pos (sub_pos.mpr hq1) (by linarith)
  let w : ℝ → ℝ := fun x ↦ Real.exp (-W x)
  have hw : Continuous w := Real.continuous_exp.comp hL.continuous.neg
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose u hu hb using fun n ↦ mollified_weight_of_smooth_tests hqlo hq1 hint htest hL (hε n)
  have hexp (a : ℝ) (x : ℝ) :
      Tendsto (fun n ↦ Real.exp (a * ε n) * w x) atTop (𝓝 (w x)) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto (a * 0)).comp
        ((tendsto_const_nhds (x := a)).mul hlim)).mul_const (w x)
  have hu_lim (x : ℝ) : Tendsto (fun n ↦ u n x) atTop (𝓝 (w x)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hexp (-(L : ℝ)) x) (hexp (L : ℝ) x)
      (fun n ↦ (hb n x).1) (fun n ↦ (hb n x).2)
  have hu_le (n : ℕ) (x : ℝ) : u n x ≤ Real.exp (L : ℝ) * w x := by
    refine (hb n x).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos (-W x)).le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hε1 n) L.coe_nonneg
  have test_lim (g : ℝ → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
      Tendsto (fun n ↦ ∫ x, (u n x) ^ β * g x) atTop (𝓝 (∫ x, w x ^ β * g x)) := by
    let bound : ℝ → ℝ := fun x ↦ (Real.exp (L : ℝ) * w x) ^ β * |g x|
    have hc : Continuous bound :=
      ((continuous_const.mul hw).rpow_const (fun _ ↦ Or.inr hβ.le)).mul hg.abs
    apply tendsto_integral_of_dominated_convergence bound
    · intro n
      exact (((hu n).contDiff.continuous.rpow_const (fun _ ↦ Or.inr hβ.le)).mul hg).aestronglyMeasurable
    · exact hc.integrable_of_hasCompactSupport (hs.abs.mul_left)
    · intro n
      apply Eventually.of_forall
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ((hu n).pos x).le _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ((hu n).pos x).le (hu_le n x) hβ.le) (abs_nonneg _)
    · exact Eventually.of_forall fun x ↦ ((hu_lim x).rpow_const (Or.inr hβ.le)).mul_const (g x)
  refine ⟨⟨L, hL⟩, hint, fun φ hφ hs hnn ↦ ?_⟩
  have hd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hd2 : Continuous (deriv (deriv φ)) := hd1.continuous_deriv (by decide)
  apply le_of_tendsto_of_tendsto (test_lim _ hd2 hs.deriv.deriv)
    ((test_lim _ hφ.continuous hs).const_mul κ)
  apply Eventually.of_forall
  intro n
  have huβ : ContDiff ℝ 2 (fun x ↦ (u n x) ^ β) := contDiff_iff_contDiffAt.mpr fun x ↦
    (Real.contDiffAt_rpow_const (Or.inl ((hu n).pos x).ne')).comp x (hu n).contDiff.contDiffAt
  exact secondDeriv_test_le_of_pointwise huβ (hu n).secondDeriv_le hφ hs hnn

/-- `[pointwise]` **Non-`C²`, non-centered shifted exponential log-potential `W(x) = a * |x - c|`**
is distributionally admissible for every `q ∈ (1/3, 1/2]`, every `0 < a ≤ weighted1DSharpRate q`,
and every shift `c : ℝ`. -/
theorem distributionalAdmissibleWeight1D_shiftedAbs {q a : ℝ} (hqlo : 1 / 3 < q) (hqhi : q ≤ 1 / 2)
    (ha0 : 0 < a) (ha : a ≤ weighted1DSharpRate q) (c : ℝ) :
    DistributionalAdmissibleWeight1D q (fun x : ℝ ↦ a * |x - c|) := by
  have h3q : 0 < 3 * q - 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  let β : ℝ := (1 - q) / (3 * q - 1)
  have hβ_pos : 0 < β := div_pos h1q h3q
  let κ : ℝ := (4 - 6 * q) / (3 * q - 1)
  have hlip : LipschitzWith ⟨a, ha0.le⟩ (fun x : ℝ ↦ a * |x - c|) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left
      ((abs_abs_sub_abs_le_abs_sub (x - c) (y - c)).trans_eq (by ring_nf)) ha0.le
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(a * |x - c|))) volume := by
    have h1 := (integrable_exp_neg_mul_abs ha0).comp_sub_right c
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp [neg_mul]
  have hsq_le : (β * a) ^ 2 ≤ κ := by
    have ha_sq := (weighted1DSharpRate_pos_and_sq hqlo hqhi).2
    have h1 : (1 - q) ^ 2 * a ^ 2 ≤ (4 - 6 * q) * (3 * q - 1) := by
      have : a ^ 2 ≤ weighted1DSharpRate q ^ 2 := pow_le_pow_left₀ ha0.le ha 2
      nlinarith [sq_nonneg (1 - q)]
    have h2 : ((β * a) ^ 2) * (3 * q - 1) ^ 2 ≤ κ * (3 * q - 1) ^ 2 := by
      have hL : (β * a) ^ 2 * (3 * q - 1) ^ 2 = (1 - q) ^ 2 * a ^ 2 := by
        dsimp only [β]
        have h3ne : (3 * q - 1 : ℝ) ≠ 0 := h3q.ne'
        calc ((1 - q) / (3 * q - 1) * a) ^ 2 * (3 * q - 1) ^ 2
            = ((1 - q) / (3 * q - 1) * (3 * q - 1)) ^ 2 * a ^ 2 := by ring
          _ = (1 - q) ^ 2 * a ^ 2 := by rw [div_mul_cancel₀ _ h3ne]
      have hR : κ * (3 * q - 1) ^ 2 = (4 - 6 * q) * (3 * q - 1) := by
        dsimp only [κ]
        field_simp [h3q.ne']
      rw [hL, hR]; exact h1
    exact le_of_mul_le_mul_right h2 (sq_pos_of_pos h3q)
  refine ⟨⟨⟨a, ha0.le⟩, hlip⟩, hint, fun φ hφ hsupp hφ_nn ↦ ?_⟩
  let h : ℝ → ℝ := fun x ↦ Real.exp (-(a * |x - c|)) ^ β
  have hh_eq (x : ℝ) : h x = Real.exp (-(β * a * |x - c|)) := by
    dsimp only [h]; rw [← Real.exp_mul]; congr 1; ring
  obtain ⟨R, hR, _, hvan⟩ := exists_radius_tsupport_subset_Ioo hsupp c
  have h0_van : ∀ x : ℝ, x ∉ Ioo (c - R) (c + R) → h x * deriv (deriv φ) x = 0 := fun x hx ↦ by
    rw [(hvan x hx).2.2, mul_zero]
  have h1_van : ∀ x : ℝ, x ∉ Ioo (c - R) (c + R) → h x * φ x = 0 := fun x hx ↦ by
    rw [(hvan x hx).1, mul_zero]
  rw [integral_eq_intervalIntegral_of_vanish_compl (by linarith) h0_van,
    integral_eq_intervalIntegral_of_vanish_compl (by linarith) h1_van]
  have hφ_d1 : ∀ x : ℝ, HasDerivAt φ (deriv φ x) x :=
    fun x ↦ (hφ.differentiable (by decide) x).hasDerivAt
  have hφ_d2 : ∀ x : ℝ, HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    fun x ↦ ((hφ.contDiffAt.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hφ1_cont : Continuous (deriv φ) := hφ.continuous_deriv (by decide)
  have hφ2_cont : Continuous (deriv (deriv φ)) := by
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
    exact h1.continuous_deriv (by decide)
  have hh_cont : Continuous h := by
    have : h = fun x ↦ Real.exp (-(β * a * |x - c|)) := funext hh_eq
    rw [this]; fun_prop
  -- Split at `x = c`
  rw [← intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous (fun x ↦ h x * deriv (deriv φ) x) from hh_cont.mul hφ2_cont).intervalIntegrable (c - R) c)
        ((show Continuous (fun x ↦ h x * deriv (deriv φ) x) from hh_cont.mul hφ2_cont).intervalIntegrable c (c + R)),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous (fun x ↦ h x * φ x) from hh_cont.mul hφ.continuous).intervalIntegrable (c - R) c)
        ((show Continuous (fun x ↦ h x * φ x) from hh_cont.mul hφ.continuous).intervalIntegrable c (c + R))]
  let hL_fn : ℝ → ℝ := fun x ↦ Real.exp (β * a * (x - c))
  let hR_fn : ℝ → ℝ := fun x ↦ Real.exp (-(β * a * (x - c)))
  have hhL_eq : ∀ x ∈ uIcc (c - R) c, h x = hL_fn x := fun x hx ↦ by
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    rw [hh_eq, abs_of_nonpos (by linarith : x - c ≤ 0)]
    dsimp only [hL_fn]; congr 1; ring
  have hhR_eq : ∀ x ∈ uIcc c (c + R), h x = hR_fn x := fun x hx ↦ by
    rw [uIcc_of_le (by linarith), mem_Icc] at hx
    rw [hh_eq, abs_of_nonneg (by linarith : 0 ≤ x - c)]
  have hL_d1 : ∀ x : ℝ, HasDerivAt hL_fn ((β * a) * hL_fn x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ β * a * (y - c)) (β * a) x := by
      simpa using ((hasDerivAt_id x).sub_const c).const_mul (β * a)
    simpa [hL_fn, mul_comm] using h1.exp
  have hL_d2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (β * a) * hL_fn y) ((β * a) ^ 2 * hL_fn x) x :=
    fun x ↦ ((hL_d1 x).const_mul (β * a)).congr_deriv (by ring)
  have hR_d1 : ∀ x : ℝ, HasDerivAt hR_fn (-(β * a) * hR_fn x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(β * a * (y - c))) (-(β * a)) x := by
      simpa using (((hasDerivAt_id' x).sub_const c).const_mul (β * a)).fun_neg
    simpa [hR_fn, mul_comm] using h1.exp
  have hR_d2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(β * a) * hR_fn y) ((β * a) ^ 2 * hR_fn x) x :=
    fun x ↦ ((hR_d1 x).const_mul (-(β * a))).congr_deriv (by ring)
  have hL_cont : Continuous hL_fn := by dsimp only [hL_fn]; fun_prop
  have hR_cont : Continuous hR_fn := by dsimp only [hR_fn]; fun_prop
  have hbd_lo := hvan (c - R) (by simp)
  have hbd_hi := hvan (c + R) (by simp)
  -- Integration by parts on `[c - R, c]`
  have hleft : ∫ x in (c - R)..c, h x * deriv (deriv φ) x =
      deriv φ c - (β * a) * φ c + (β * a) ^ 2 * ∫ x in (c - R)..c, h x * φ x := by
    have hcongr1 : ∫ x in (c - R)..c, h x * deriv (deriv φ) x =
        ∫ x in (c - R)..c, hL_fn x * deriv (deriv φ) x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hhL_eq x hx]
    have hcongr2 : ∫ x in (c - R)..c, h x * φ x = ∫ x in (c - R)..c, hL_fn x * φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hhL_eq x hx]
    rw [hcongr1, hcongr2]
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c - R) (b := c)
      (fun x _ ↦ hL_d1 x) (fun x _ ↦ hφ_d2 x)
      ((continuous_const.mul hL_cont).intervalIntegrable _ _) (hφ2_cont.intervalIntegrable _ _)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c - R) (b := c)
      (fun x _ ↦ hL_d2 x) (fun x _ ↦ hφ_d1 x)
      ((continuous_const.mul hL_cont).intervalIntegrable _ _) (hφ1_cont.intervalIntegrable _ _)
    have hLc : hL_fn c = 1 := by simp [hL_fn]
    rw [hibp1, hibp2, hLc, hbd_lo.1, hbd_lo.2.1]
    have hpull : ∫ x in (c - R)..c, (β * a) ^ 2 * hL_fn x * φ x =
        (β * a) ^ 2 * ∫ x in (c - R)..c, hL_fn x * φ x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hpull]
    ring
  -- Integration by parts on `[c, c + R]`
  have hright : ∫ x in c..(c + R), h x * deriv (deriv φ) x =
      -deriv φ c - (β * a) * φ c + (β * a) ^ 2 * ∫ x in c..(c + R), h x * φ x := by
    have hcongr1 : ∫ x in c..(c + R), h x * deriv (deriv φ) x =
        ∫ x in c..(c + R), hR_fn x * deriv (deriv φ) x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hhR_eq x hx]
    have hcongr2 : ∫ x in c..(c + R), h x * φ x = ∫ x in c..(c + R), hR_fn x * φ x :=
      intervalIntegral.integral_congr fun x hx ↦ by rw [hhR_eq x hx]
    rw [hcongr1, hcongr2]
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := c + R)
      (fun x _ ↦ hR_d1 x) (fun x _ ↦ hφ_d2 x)
      ((continuous_const.mul hR_cont).intervalIntegrable _ _) (hφ2_cont.intervalIntegrable _ _)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := c + R)
      (fun x _ ↦ hR_d2 x) (fun x _ ↦ hφ_d1 x)
      ((continuous_const.mul hR_cont).intervalIntegrable _ _) (hφ1_cont.intervalIntegrable _ _)
    have hRc : hR_fn c = 1 := by simp [hR_fn]
    rw [hibp1, hibp2, hRc, hbd_hi.1, hbd_hi.2.1]
    have hpull : ∫ x in c..(c + R), (β * a) ^ 2 * hR_fn x * φ x =
        (β * a) ^ 2 * ∫ x in c..(c + R), hR_fn x * φ x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hpull]
    ring
  rw [hleft, hright]
  have hjump : 0 ≤ 2 * (β * a) * φ c := by
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hβ_pos.le ha0.le)) (hφ_nn c)
  have hint_nn : 0 ≤ (∫ x in (c - R)..c, h x * φ x) + ∫ x in c..(c + R), h x * φ x := by
    refine add_nonneg
      (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ mul_nonneg (by rw [hh_eq]; exact (Real.exp_pos _).le) (hφ_nn x))
      (intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ mul_nonneg (by rw [hh_eq]; exact (Real.exp_pos _).le) (hφ_nn x))
  have hmul_le : (β * a) ^ 2 * ((∫ x in (c - R)..c, h x * φ x) + ∫ x in c..(c + R), h x * φ x) ≤
      κ * ((∫ x in (c - R)..c, h x * φ x) + ∫ x in c..(c + R), h x * φ x) :=
    mul_le_mul_of_nonneg_right hsq_le hint_nn
  linarith

end EVIPaper.E6
