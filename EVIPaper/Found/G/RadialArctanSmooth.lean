module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.RadialArctanRegularity
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Tactic

/-!
# Smoothness at the origin of the radial arctangent

codex. In the open unit ball, the radial arctangent is a scalar power series in the
squared norm times the identity. Its derivative differs from the identity by an operator
whose norm is of order at most the squared radius, as used in LMS23 (4.59).
-/

@[expose] public section

namespace EVIPaper

open Filter Asymptotics
open scoped Topology ContDiff ENNReal

private noncomputable def radialArctanCoeff (n : ℕ) : ℝ := (-1) ^ n / (2 * (n : ℝ) + 1)

private noncomputable def radialArctanFactor : ℝ → ℝ :=
  FormalMultilinearSeries.ofScalarsSum radialArctanCoeff

private theorem analyticAt_radialArctanFactor : AnalyticAt ℝ radialArctanFactor 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ radialArctanCoeff
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 1
    intro n
    simp only [p, FormalMultilinearSeries.ofScalars_norm, radialArctanCoeff, norm_div,
      norm_pow, norm_neg, norm_one, one_pow, NNReal.coe_one, mul_one]
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).analyticAt

private theorem radialArctanFactor_zero : radialArctanFactor 0 = 1 := by
  simp [radialArctanFactor, radialArctanCoeff]

private theorem radialArctanFactor_sq {r : ℝ} (hr : r ≠ 0) (hsmall : ‖r‖ < 1) :
    radialArctanFactor (r ^ 2) = Real.arctan r / r := by
  rw [radialArctanFactor, FormalMultilinearSeries.ofScalars_sum_eq]
  apply HasSum.tsum_eq
  apply (Real.hasSum_arctan hsmall).div_const r |>.congr_fun
  intro n
  simp only [radialArctanCoeff, smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, pow_add, pow_one, pow_mul]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem radialArctan_eventuallyEq :
    (radialArctan : E → E) =ᶠ[𝓝 0] fun w ↦ radialArctanFactor (‖w‖ ^ 2) • w := by
  filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with w hw
  by_cases h : w = 0
  · simp [h]
  have hr : ‖‖w‖‖ < 1 := by simpa using hw
  rw [radialArctanFactor_sq (norm_ne_zero_iff.mpr h) hr]
  rfl

/-- The radial arctangent is smooth on the entire real inner-product space. -/
theorem contDiff_radialArctan : ContDiff ℝ ∞ (radialArctan : E → E) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : w = 0
  · subst w
    apply ContDiffAt.congr_of_eventuallyEq _ radialArctan_eventuallyEq
    have hfactor : ContDiffAt ℝ ∞ radialArctanFactor (‖(0 : E)‖ ^ 2) := by
      simpa using analyticAt_radialArctanFactor.contDiffAt (n := ∞)
    exact (hfactor.comp 0 (contDiff_norm_sq ℝ).contDiffAt).smul contDiffAt_id
  · have hnorm : ContDiffAt ℝ ∞ (norm : E → ℝ) w := contDiffAt_norm ℝ hw
    exact ((Real.contDiff_arctan.contDiffAt.comp w hnorm).div hnorm (norm_ne_zero_iff.mpr hw)).smul
      contDiffAt_id

private theorem hasFDerivAt_radialArctanModel (w : E)
    (hd : DifferentiableAt ℝ radialArctanFactor (‖w‖ ^ 2)) :
    HasFDerivAt (fun z : E ↦ radialArctanFactor (‖z‖ ^ 2) • z)
      (radialArctanFactor (‖w‖ ^ 2) • ContinuousLinearMap.id ℝ E +
       (deriv radialArctanFactor (‖w‖ ^ 2) • (2 • innerSL ℝ w)).smulRight w) w :=
  (hd.hasDerivAt.comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt).smul
    (hasFDerivAt_id w)

/-- The derivative at the origin preserves every vector. -/
theorem fderiv_radialArctan_zero :
    fderiv ℝ (radialArctan : E → E) 0 = ContinuousLinearMap.id ℝ E := by
  have hd : DifferentiableAt ℝ radialArctanFactor (‖(0 : E)‖ ^ 2) := by
    simpa using analyticAt_radialArctanFactor.differentiableAt
  rw [radialArctan_eventuallyEq.fderiv_eq, (hasFDerivAt_radialArctanModel 0 hd).fderiv]
  simp [radialArctanFactor_zero]

/-- The error in the differential at a small vector is quadratic in its norm. -/
theorem isBigO_fderiv_radialArctan_sub_id :
    (fun w : E ↦ fderiv ℝ (radialArctan : E → E) w - ContinuousLinearMap.id ℝ E)
      =O[𝓝 0] (fun w : E ↦ ‖w‖ ^ 2) := by
  have hQ : Tendsto (fun w : E ↦ ‖w‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using ((contDiff_norm_sq (E := E) (n := 1) ℝ).continuous.tendsto (0 : E))
  have ha := analyticAt_radialArctanFactor
  obtain ⟨C, hC⟩ := isBigO_iff.mp (ha.differentiableAt.isBigO_sub.comp_tendsto hQ)
  let K := ‖deriv radialArctanFactor 0‖ + 1
  have hK := (ha.deriv.continuousAt.norm.tendsto.comp hQ).eventually
    (gt_mem_nhds (show ‖deriv radialArctanFactor 0‖ < K from lt_add_one _))
  refine IsBigO.of_bound (C + 2 * K) ?_
  filter_upwards [radialArctan_eventuallyEq.fderiv (𝕜 := ℝ), hQ.eventually ha.eventually_analyticAt,
    hC, hK] with w heq hw hCw hKw
  let L := ContinuousLinearMap.id ℝ E
  let a := radialArctanFactor (‖w‖ ^ 2)
  let b := deriv radialArctanFactor (‖w‖ ^ 2)
  let R := (b • (2 • innerSL ℝ w)).smulRight w
  have ha' : ‖a - 1‖ ≤ C * ‖w‖ ^ 2 := by
    simpa [a, Function.comp_def, radialArctanFactor_zero] using hCw
  have hb : ‖b‖ ≤ K := hKw.le
  have hi : ‖2 • innerSL ℝ w‖ ≤ 2 * ‖w‖ := by
    simpa only [two_smul, two_mul, innerSL_apply_norm] using norm_add_le (innerSL ℝ w) (innerSL ℝ w)
  have hR : ‖R‖ ≤ 2 * K * ‖w‖ ^ 2 := by
    calc
      ‖R‖ = ‖b‖ * ‖2 • innerSL ℝ w‖ * ‖w‖ := by
        simp only [R, ContinuousLinearMap.norm_smulRight_apply, norm_smul]
      _ ≤ K * (2 * ‖w‖) * ‖w‖ := by gcongr
      _ = 2 * K * ‖w‖ ^ 2 := by ring
  rw [heq, (hasFDerivAt_radialArctanModel w hw.differentiableAt).fderiv]
  change ‖a • L + R - L‖ ≤ (C + 2 * K) * ‖‖w‖ ^ 2‖
  rw [show a • L + R - L = (a - 1) • L + R by rw [sub_smul, one_smul]; abel]
  calc
    ‖(a - 1) • L + R‖ ≤ ‖(a - 1) • L‖ + ‖R‖ := norm_add_le _ _
    _ ≤ ‖a - 1‖ + ‖R‖ := by
      rw [norm_smul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le) le_rfl
    _ ≤ C * ‖w‖ ^ 2 + 2 * K * ‖w‖ ^ 2 := add_le_add ha' hR
    _ = (C + 2 * K) * ‖‖w‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _)]; ring

end EVIPaper
