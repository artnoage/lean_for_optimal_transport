module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities
public import EVIPaper.Found.M.SeparatedBlocks
import Mathlib.Tactic

/-!
# A uniform upper density bound for shifted optimal LET plans on a closed ball

For a finite-dimensional real inner product space with Haar reference measure, the
outward derivative condition on the boundary lets an auxiliary transport map cover
the ball. Its Jacobian bound and the optimality conditions control the entire target
measure, including any singular part. The constants are uniform over bounded shifts
and all upper density levels above a fixed positive threshold.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal RealInnerProductSpace

section SmoothArctanAnd1D

/-! ### Part 1: `arctanScale`, `smoothArctan`, and Elementary 1D Calculus Helpers -/

private def arctanScale (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 + s * t ^ 2)⁻¹

private def arctanScaleDeriv (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -(t ^ 2 / (1 + s * t ^ 2) ^ 2)

private theorem arctanScale_zero : arctanScale 0 = 1 := by
  simp [arctanScale]

private theorem arctanScale_pos_le_one {s : ℝ} (hs : 0 ≤ s) :
    0 < arctanScale s ∧ arctanScale s ≤ 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + s * t ^ 2)⁻¹) (uIcc 0 1) := by
    intro t _
    have hpos : 0 < 1 + s * t ^ 2 := by positivity
    exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).inv₀
      hpos.ne' |>.continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + s * t ^ 2)⁻¹) volume 0 1 :=
    hcont.intervalIntegrable
  constructor
  · have hlow : (1 + s)⁻¹ ≤ arctanScale s := by
      have h1 : (1 + s)⁻¹ = ∫ _ in (0 : ℝ)..1, (1 + s)⁻¹ := by simp
      rw [h1]
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint ?_
      intro t ht
      have hden : 1 + s * t ^ 2 ≤ 1 + s := by
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [ht2, hs]
      exact inv_anti₀ (by positivity) hden
    exact lt_of_lt_of_le (by positivity) hlow
  · have h1 : (1 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp
    rw [arctanScale]
    conv_rhs => rw [h1]
    refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const ?_
    intro t _
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t, hs])

private theorem arctanScale_sq {r : ℝ} (hr : 0 < r) :
    arctanScale (r ^ 2) = Real.arctan r / r := by
  rw [eq_div_iff hr.ne', arctanScale]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (a := (0 : ℝ)) (b := (1 : ℝ)) hr.ne'
  simp only [mul_zero, mul_one] at hcomp
  have hfun : (fun t : ℝ ↦ (1 + (r * t) ^ 2)⁻¹) = fun t : ℝ ↦ (1 + r ^ 2 * t ^ 2)⁻¹ := by
    ext t; ring_nf
  rw [hfun] at hcomp
  rw [hcomp, smul_eq_mul, mul_comm (r⁻¹), mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / (1 + u ^ 2)) (uIcc 0 r) := by
    intro u _
    have hpos : 0 < 1 + u ^ 2 := by positivity
    exact (continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
      hpos.ne').continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ Real.hasDerivAt_arctan u) hcont.intervalIntegrable
  simpa only [one_div, Real.arctan_zero, sub_zero] using hftc

private theorem hasDerivAt_arctanScale {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt arctanScale (arctanScaleDeriv s) s := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ (1 + x * t ^ 2)⁻¹
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(t ^ 2 / (1 + x * t ^ 2) ^ 2)
  let s_nbhd : Set ℝ := Ioi (-(1 / 2 : ℝ))
  have hs_mem : s_nbhd ∈ 𝓝 s := isOpen_Ioi.mem_nhds (show -(1 / 2 : ℝ) < s by linarith)
  have hden_ge : ∀ x ∈ s_nbhd, ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ 1 + x * t ^ 2 := by
    intro x hx t ht
    have hx' : -(1 / 2 : ℝ) < x := hx
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith [sq_nonneg t]
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hs_mem] with x hx
    have hcont : ContinuousOn (F x) (Icc 0 1) := by
      intro t ht
      have hpos : (0 : ℝ) < 1 + x * t ^ 2 := lt_of_lt_of_le (by norm_num) (hden_ge x hx t ht)
      exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).inv₀
        hpos.ne' |>.continuousWithinAt
    have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (F s) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t _ ↦ ?_
    have hpos : 0 < 1 + s * t ^ 2 := by positivity
    exact (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).inv₀
      hpos.ne' |>.continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F' s) (Icc 0 1) := by
      intro t _
      have hpos : 0 < (1 + s * t ^ 2) ^ 2 := by positivity
      exact (((continuousAt_id.pow 2).div
        ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).pow 2)
        hpos.ne').neg).continuousWithinAt
    have hsub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ s_nbhd, ‖F' x t‖ ≤ (4 : ℝ) := by
    refine ae_of_all _ fun t ht x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hden := hden_ge x hx t ⟨ht.1.le, ht.2⟩
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hsq : (1 / 4 : ℝ) ≤ (1 + x * t ^ 2) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ s_nbhd, HasDerivAt (fun u ↦ F u t) (F' x t) x := by
    refine ae_of_all _ fun t ht x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hpos : (0 : ℝ) < 1 + x * t ^ 2 := lt_of_lt_of_le (by norm_num) (hden_ge x hx t ⟨ht.1.le, ht.2⟩)
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u * t ^ 2) (t ^ 2) x := by
      simpa using ((hasDerivAt_id x).mul_const (t ^ 2)).const_add (1 : ℝ)
    simpa only [F, F', neg_div] using hlin.fun_inv hpos.ne'
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_mem hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private theorem abs_arctanScaleDeriv_le_one {s : ℝ} (hs : 0 ≤ s) :
    |arctanScaleDeriv s| ≤ 1 := by
  have h1 : |∫ t in (0 : ℝ)..1, -(t ^ 2 / (1 + s * t ^ 2) ^ 2)| ≤
      ∫ t in (0 : ℝ)..1, |-(t ^ 2 / (1 + s * t ^ 2) ^ 2)| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hcont : ContinuousOn (fun t : ℝ ↦ |-(t ^ 2 / (1 + s * t ^ 2) ^ 2)|) (uIcc 0 1) := by
    intro t _
    have hpos : 0 < (1 + s * t ^ 2) ^ 2 := by positivity
    exact ((((continuousAt_id.pow 2).div
      ((continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))).pow 2)
      hpos.ne').neg).abs).continuousWithinAt
  have h2 : ∫ t in (0 : ℝ)..1, |-(t ^ 2 / (1 + s * t ^ 2) ^ 2)| ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable
      intervalIntegrable_const fun t ht ↦ ?_
    rw [abs_neg, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hden : 1 ≤ 1 + s * t ^ 2 := by nlinarith [sq_nonneg t, hs]
    nlinarith
  have h3 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  exact h1.trans (h2.trans_eq h3)

private theorem antitoneOn_Icc_of_hasDerivAt_nonpos {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Icc a b, f' t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hd t (interior_subset ht)).deriv]; exact hle t (interior_subset ht))

private theorem id_le_tan_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (hpi : x < Real.pi / 2) :
    x ≤ Real.tan x := by
  have hanti : AntitoneOn (fun t : ℝ ↦ t - Real.tan t) (Icc 0 x) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos (f' := fun t ↦ 1 - 1 / Real.cos t ^ 2) ?_ ?_
    · intro t ht
      have hcos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hpi⟩
      exact (hasDerivAt_id t).sub (Real.hasDerivAt_tan hcos.ne')
    · intro t ht
      have hcos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hpi⟩
      have hle1 : Real.cos t ^ 2 ≤ 1 := by
        nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
      have hge1 : 1 ≤ 1 / Real.cos t ^ 2 := (one_le_div (sq_pos_of_pos hcos)).mpr hle1
      linarith
  have h := hanti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [Real.tan_zero, sub_zero] at h
  linarith

section SmoothArctanSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def smoothArctan (z : E) : E :=
  arctanScale (‖z‖ ^ 2) • z

private theorem norm_smoothArctan (z : E) : ‖smoothArctan z‖ = Real.arctan ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [smoothArctan]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [smoothArctan, norm_smul, Real.norm_of_nonneg (arctanScale_pos_le_one (sq_nonneg _)).1.le,
      arctanScale_sq hpos, div_mul_cancel₀ _ hpos.ne']

private theorem cos_sq_norm_smoothArctan (z : E) :
    Real.cos ‖smoothArctan z‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
  rw [norm_smoothArctan, Real.cos_arctan, one_div, inv_pow, Real.sq_sqrt (by positivity)]

private theorem tan_div_norm_smul_smoothArctan {z : E} (hz : z ≠ 0) :
    (Real.tan ‖smoothArctan z‖ / ‖smoothArctan z‖) • smoothArctan z = z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hat_pos : 0 < Real.arctan ‖z‖ := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono hpos
  rw [norm_smoothArctan, Real.tan_arctan, smoothArctan, arctanScale_sq hpos, smul_smul]
  have hfac : (‖z‖ / Real.arctan ‖z‖) * (Real.arctan ‖z‖ / ‖z‖) = 1 := by
    field_simp [hpos.ne', hat_pos.ne']
  rw [hfac, one_smul]

private theorem hasFDerivAt_smoothArctan (z : E) :
    ∃ A : E →L[ℝ] E, HasFDerivAt smoothArctan A z ∧ ‖A‖ ≤ 1 + 2 * ‖z‖ ^ 2 := by
  have hnsq : HasFDerivAt (fun x : E ↦ ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hsc : HasFDerivAt (fun x : E ↦ arctanScale (‖x‖ ^ 2))
      ((arctanScaleDeriv (‖z‖ ^ 2)) • (2 • innerSL ℝ z)) z := by
    have h := (hasDerivAt_arctanScale (sq_nonneg ‖z‖)).comp_hasFDerivAt z hnsq
    exact h
  have hsmul := hsc.smul (hasFDerivAt_id z)
  let A : E →L[ℝ] E :=
    arctanScale (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      ((arctanScaleDeriv (‖z‖ ^ 2)) • (2 • innerSL ℝ z)).smulRight z
  refine ⟨A, ?_, ?_⟩
  · exact hsmul
  · refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun v ↦ ?_
    have h1 : |arctanScale (‖z‖ ^ 2)| ≤ 1 := by
      have hp := arctanScale_pos_le_one (sq_nonneg ‖z‖)
      rw [abs_of_pos hp.1]; exact hp.2
    have h2 : |arctanScaleDeriv (‖z‖ ^ 2)| ≤ 1 := abs_arctanScaleDeriv_le_one (sq_nonneg ‖z‖)
    calc ‖A v‖
        = ‖arctanScale (‖z‖ ^ 2) • v +
            ((arctanScaleDeriv (‖z‖ ^ 2) * (2 * ⟪z, v⟫)) • z)‖ := by
          simp only [A, add_apply, ContinuousLinearMap.smulRight_apply,
            smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
            ContinuousLinearMap.id_apply]
      _ ≤ ‖arctanScale (‖z‖ ^ 2) • v‖ +
            ‖(arctanScaleDeriv (‖z‖ ^ 2) * (2 * ⟪z, v⟫)) • z‖ := norm_add_le _ _
      _ = |arctanScale (‖z‖ ^ 2)| * ‖v‖ +
            |arctanScaleDeriv (‖z‖ ^ 2)| * (2 * |⟪z, v⟫|) * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * ‖v‖ + 1 * (2 * (‖z‖ * ‖v‖)) * ‖z‖ := by
          have hcs : |⟪z, v⟫| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
          have hmul1 : |arctanScaleDeriv (‖z‖ ^ 2)| * (2 * |⟪z, v⟫|) * ‖z‖ ≤
              1 * (2 * (‖z‖ * ‖v‖)) * ‖z‖ := by
            gcongr
          have hmul2 : |arctanScale (‖z‖ ^ 2)| * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
          linarith
      _ = (1 + 2 * ‖z‖ ^ 2) * ‖v‖ := by ring

/-! ### Part 2: Pure 1D Contact Optimality on a Convex Segment -/

/-- Along any segment `γ(t) = y + t (z - y)`, if `a = smoothArctan f_y` satisfies the
first-order condition `w'(0)/w(0) = 2 ⟪f_y, z - y⟫` and `(log w)'' ≥ -2 ‖z - y‖²`, then
`t ↦ hopfLaxCos ‖(y + a) - γ(t)‖ ^ 2 / w (γ t)` achieves its maximum at `t = 0`. -/
private theorem contact_log_cos_sub_le
    {y z f_y : E} {w : E → ℝ} {φ' φ'' : ℝ → ℝ}
    (ha_lt : ‖smoothArctan f_y‖ < Real.pi / 2)
    (hw_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w (y + t • (z - y)))
    (hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ w (y + s • (z - y))) (φ' t) t)
    (hφ'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t)
    (hfo : φ' 0 / w y = 2 * ⟪f_y, z - y⟫)
    (hcurv : ∀ t ∈ Icc (0 : ℝ) 1,
      -2 * ‖z - y‖ ^ 2 ≤ (φ'' t * w (y + t • (z - y)) - φ' t ^ 2) / w (y + t • (z - y)) ^ 2) :
    hopfLaxCos (dist (y + smoothArctan f_y) z) ^ 2 / w z ≤
      hopfLaxCos (dist (y + smoothArctan f_y) y) ^ 2 / w y := by
  let a : E := smoothArctan f_y
  let v : E := z - y
  have hwy_pos : 0 < w y := by simpa only [zero_smul, add_zero] using hw_pos 0 ⟨le_rfl, zero_le_one⟩
  have hwz_pos : 0 < w z := by
    have h := hw_pos 1 ⟨zero_le_one, le_rfl⟩
    simpa only [one_smul, add_sub_cancel] using h
  rcases eq_or_ne v 0 with hv0 | hv_ne
  · have hyz : z = y := sub_eq_zero.mp hv0
    subst hyz; exact le_rfl
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  by_cases hfar : Real.pi / 2 ≤ dist (y + a) z
  · have hzero : hopfLaxCos (dist (y + a) z) = 0 := by
      rw [hopfLaxCos, min_eq_right hfar, Real.cos_pi_div_two]
    rw [hzero, sq, zero_mul, zero_div]
    exact div_nonneg (sq_nonneg _) hwy_pos.le
  push Not at hfar
  have hdist_y : dist (y + a) y = ‖a‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hdist_z : dist (y + a) z = ‖a - v‖ := by
    rw [dist_eq_norm]; congr 1; dsimp only [v]; abel
  have hnorm_seg : ∀ t ∈ Icc (0 : ℝ) 1, ‖a - t • v‖ < Real.pi / 2 := by
    intro t ht
    have hsplit : a - t • v = (1 - t) • a + t • (a - v) := by module
    have hle : ‖a - t • v‖ ≤ (1 - t) * ‖a‖ + t * ‖a - v‖ := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
    have hlt1 : ‖a‖ < Real.pi / 2 := ha_lt
    have hlt2 : ‖a - v‖ < Real.pi / 2 := hdist_z ▸ hfar
    have hcomb : (1 - t) * ‖a‖ + t * ‖a - v‖ < (1 - t) * (Real.pi / 2) + t * (Real.pi / 2) := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · linarith
      · rcases ht.2.eq_or_lt with rfl | ht_lt1
        · linarith
        · nlinarith
    linarith
  have hcos_seg : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos ‖a - t • v‖ := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (a - t • v), Real.pi_pos], hnorm_seg t ht⟩
  let h₁ : ℝ → ℝ := fun t ↦ 2 * Real.log (Real.cos ‖a - t • v‖)
  let h₂ : ℝ → ℝ := fun t ↦ Real.log (w (y + t • v))
  let h₂' : ℝ → ℝ := fun t ↦ φ' t / w (y + t • v)
  let h₂'' : ℝ → ℝ := fun t ↦
    (φ'' t * w (y + t • v) - φ' t ^ 2) / w (y + t • v) ^ 2
  have hh₂' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h₂ (h₂' t) t := fun t ht ↦
    (hφ' t ht).log (hw_pos t ht).ne'
  have hh₂'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h₂' (h₂'' t) t := fun t ht ↦ by
    have h := (hφ'' t ht).fun_div (hφ' t ht) (hw_pos t ht).ne'
    simpa only [h₂'', sq] using h
  -- Construct `h₁', h₁''` on `[0, 1]` matching `h₁' 0 = 2 * ⟪f_y, v⟫` and `h₁'' ≤ -2 ‖v‖²`
  have hh₁_exists : ∃ h₁' h₁'' : ℝ → ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h₁ (h₁' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h₁' (h₁'' t) t) ∧
      h₁' 0 = 2 * ⟪f_y, v⟫ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h₁'' t ≤ -2 * ‖v‖ ^ 2) := by
    by_cases hcol : ∃ c : ℝ, a = c • v
    · rcases hcol with ⟨c, hac⟩
      let u : ℝ → ℝ := fun t ↦ (c - t) * ‖v‖
      have hnorm_u : ∀ t : ℝ, ‖a - t • v‖ = |u t| := fun t ↦ by
        rw [hac, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hv_pos]
      have hcos_u : ∀ t : ℝ, Real.cos ‖a - t • v‖ = Real.cos (u t) := fun t ↦ by
        rw [hnorm_u t, Real.cos_abs]
      have hcos_u_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.cos (u t) := fun t ht ↦ by
        rw [← hcos_u t]; exact hcos_seg t ht
      refine ⟨fun t ↦ 2 * Real.tan (u t) * ‖v‖,
        fun t ↦ -2 * ‖v‖ ^ 2 / Real.cos (u t) ^ 2, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have hu : HasDerivAt u (-‖v‖) t := by
          simpa only [id_eq, zero_sub, neg_mul, one_mul] using
            ((hasDerivAt_const t c).fun_sub (hasDerivAt_id t)).mul_const ‖v‖
        have hcos_d : HasDerivAt (fun s ↦ Real.cos (u s)) (-Real.sin (u t) * (-‖v‖)) t :=
          (Real.hasDerivAt_cos (u t)).comp t hu
        have hlog_d := hcos_d.log (hcos_u_pos t ht).ne'
        have h2d := hlog_d.const_mul (2 : ℝ)
        have hfun : h₁ = fun s ↦ 2 * Real.log (Real.cos (u s)) := by
          funext s; simp only [h₁, hcos_u]
        rw [hfun]
        convert h2d using 1
        dsimp only; rw [Real.tan_eq_sin_div_cos]; ring
      · intro t ht
        have hu : HasDerivAt u (-‖v‖) t := by
          simpa only [id_eq, zero_sub, neg_mul, one_mul] using
            ((hasDerivAt_const t c).fun_sub (hasDerivAt_id t)).mul_const ‖v‖
        have htan_d : HasDerivAt (fun s ↦ Real.tan (u s)) ((1 / Real.cos (u t) ^ 2) * (-‖v‖)) t :=
          (Real.hasDerivAt_tan (hcos_u_pos t ht).ne').comp t hu
        convert (htan_d.const_mul (2 : ℝ)).mul_const ‖v‖ using 1
        ring
      · rcases eq_or_ne f_y 0 with rfl | hfy_ne
        · have ha0 : a = 0 := by simp [a, smoothArctan]
          have hc0 : c = 0 := by
            have : c • v = 0 := hac.symm.trans ha0
            exact (smul_eq_zero.mp this).resolve_right hv_ne
          simp [u, hc0]
        · have ha_ne : a ≠ 0 := by
            intro h0
            have hn : ‖a‖ = 0 := by rw [h0, norm_zero]
            rw [norm_smoothArctan] at hn
            have hat_pos : 0 < Real.arctan ‖f_y‖ := by
              rw [← Real.arctan_zero]; exact Real.arctan_strictMono (norm_pos_iff.mpr hfy_ne)
            linarith
          have hc_ne : c ≠ 0 := by
            intro hc0; exact ha_ne (by rw [hac, hc0, zero_smul])
          have hnorm_a : ‖a‖ = |c| * ‖v‖ := by
            rw [hac, norm_smul, Real.norm_eq_abs]
          have hfy_eq : f_y = (Real.tan ‖a‖ / ‖a‖) • a :=
            (tan_div_norm_smul_smoothArctan hfy_ne).symm
          have hinner : ⟪f_y, v⟫ = (Real.tan ‖a‖ / |c|) * c * ‖v‖ := by
            have h1 : ⟪a, v⟫ = c * ‖v‖ ^ 2 := by
              rw [hac, inner_smul_left, real_inner_self_eq_norm_sq]; simp
            rw [hfy_eq, inner_smul_left, h1, hnorm_a]
            simp only [conj_trivial]
            field_simp [hv_pos.ne', (abs_pos.mpr hc_ne).ne']
          have htan_u0 : Real.tan (u 0) = (c / |c|) * Real.tan ‖a‖ := by
            dsimp only [u]; rw [sub_zero]
            rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
            · rw [abs_of_neg hc_neg, hnorm_a, abs_of_neg hc_neg]
              have heq : c * ‖v‖ = -((-c) * ‖v‖) := by ring
              rw [heq, Real.tan_neg]
              field_simp [hc_neg.ne]
            · rw [abs_of_pos hc_pos, hnorm_a, abs_of_pos hc_pos]
              field_simp [hc_pos.ne']
          dsimp only; rw [htan_u0, hinner]; ring
      · intro t ht
        have hcos_pos := hcos_u_pos t ht
        have hcos_sq_le : Real.cos (u t) ^ 2 ≤ 1 := by
          nlinarith [Real.cos_le_one (u t), Real.neg_one_le_cos (u t)]
        have hge1 : 1 ≤ 1 / Real.cos (u t) ^ 2 := (one_le_div (sq_pos_of_pos hcos_pos)).mpr hcos_sq_le
        have hmul : 2 * ‖v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 * (1 / Real.cos (u t) ^ 2) := by
          have := mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤ 2 * ‖v‖ ^ 2)
          linarith
        have heq : -2 * ‖v‖ ^ 2 / Real.cos (u t) ^ 2 = -(2 * ‖v‖ ^ 2 * (1 / Real.cos (u t) ^ 2)) := by
          ring
        linarith
    · -- Non-collinear case: `a - t • v ≠ 0` for EVERY `t : ℝ`
      have hne_all : ∀ t : ℝ, a - t • v ≠ 0 := fun t h0 ↦
        hcol ⟨t, sub_eq_zero.mp h0⟩
      let q : ℝ → ℝ := fun t ↦ ‖a‖ ^ 2 - 2 * t * ⟪a, v⟫ + t ^ 2 * ‖v‖ ^ 2
      let q' : ℝ → ℝ := fun t ↦ -2 * ⟪a, v⟫ + 2 * t * ‖v‖ ^ 2
      have hq_eq : ∀ t : ℝ, q t = ‖a - t • v‖ ^ 2 := fun t ↦ by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [q]; ring
      have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
        rw [hq_eq t]; exact sq_pos_of_pos (norm_pos_iff.mpr (hne_all t))
      let r : ℝ → ℝ := fun t ↦ Real.sqrt (q t)
      have hr_eq : ∀ t : ℝ, r t = ‖a - t • v‖ := fun t ↦ by
        dsimp only [r]; rw [hq_eq t, Real.sqrt_sq (norm_nonneg _)]
      have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ Real.sqrt_pos.mpr (hq_pos t)
      let r' : ℝ → ℝ := fun t ↦ q' t / (2 * r t)
      let r'' : ℝ → ℝ := fun t ↦ (‖v‖ ^ 2 - r' t ^ 2) / r t
      have hq_d : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ ‖a‖ ^ 2 - 2 * s * ⟪a, v⟫) (-2 * ⟪a, v⟫) t := by
          simpa only [id_eq, zero_sub, mul_one, neg_mul] using
            (hasDerivAt_const t (‖a‖ ^ 2)).fun_sub
              (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const ⟪a, v⟫)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖v‖ ^ 2) (2 * t * ‖v‖ ^ 2) t := by
          simpa only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] using
            ((hasDerivAt_id t).fun_pow 2).mul_const (‖v‖ ^ 2)
        exact h1.fun_add h2
      have hq'_d : ∀ t : ℝ, HasDerivAt q' (2 * ‖v‖ ^ 2) t := fun t ↦ by
        simpa only [id_eq, mul_one] using
          (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (‖v‖ ^ 2)).const_add (-2 * ⟪a, v⟫)
      have hr_d : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ (hq_d t).sqrt (hq_pos t).ne'
      have hr'_d : ∀ t : ℝ, HasDerivAt r' (r'' t) t := fun t ↦ by
        have h2r_pos : 0 < 2 * r t := mul_pos two_pos (hr_pos t)
        have h := (hq'_d t).fun_div ((hr_d t).const_mul (2 : ℝ)) h2r_pos.ne'
        convert h using 1
        have hq'r : q' t = 2 * r t * r' t := by
          dsimp only [r']; field_simp [(hr_pos t).ne']
        dsimp only [r'']
        rw [hq'r]
        field_simp [(hr_pos t).ne']
      have hr'_sq_le : ∀ t : ℝ, r' t ^ 2 ≤ ‖v‖ ^ 2 := fun t ↦ by
        have hq'in : q' t = -2 * ⟪a - t • v, v⟫ := by
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
          simp only [conj_trivial, q']; ring
        have h2r_pos : 0 < 2 * r t := mul_pos two_pos (hr_pos t)
        have habs : |r' t| ≤ ‖v‖ := by
          dsimp only [r']
          rw [hq'in, abs_div, abs_of_pos h2r_pos,
            abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            div_le_iff₀ h2r_pos, hr_eq t]
          have hcs := abs_real_inner_le_norm (a - t • v) v
          linarith
        nlinarith [sq_abs (r' t), abs_nonneg (r' t), norm_nonneg v]
      refine ⟨fun t ↦ -2 * Real.tan (r t) * r' t,
        fun t ↦ -2 * (r' t ^ 2 / Real.cos (r t) ^ 2) - 2 * Real.tan (r t) * r'' t,
        ?_, ?_, ?_, ?_⟩
      · intro t ht
        have hcos_pos : 0 < Real.cos (r t) := by rw [hr_eq t]; exact hcos_seg t ht
        have hcos_d : HasDerivAt (fun s ↦ Real.cos (r s)) (-Real.sin (r t) * r' t) t :=
          (Real.hasDerivAt_cos (r t)).comp t (hr_d t)
        have hlog_d := hcos_d.log hcos_pos.ne'
        have h2d := hlog_d.const_mul (2 : ℝ)
        have hfun : h₁ = fun s ↦ 2 * Real.log (Real.cos (r s)) := by
          funext s; simp only [h₁, hr_eq]
        rw [hfun]
        convert h2d using 1
        dsimp only; rw [Real.tan_eq_sin_div_cos]; ring
      · intro t ht
        have hcos_pos : 0 < Real.cos (r t) := by rw [hr_eq t]; exact hcos_seg t ht
        have htan_d : HasDerivAt (fun s ↦ Real.tan (r s)) ((1 / Real.cos (r t) ^ 2) * r' t) t :=
          (Real.hasDerivAt_tan hcos_pos.ne').comp t (hr_d t)
        have hprod := (htan_d.const_mul (-2 : ℝ)).fun_mul (hr'_d t)
        convert hprod using 1
        ring
      · have ha_ne : a ≠ 0 := by simpa only [zero_smul, sub_zero] using hne_all 0
        have hfy_ne : f_y ≠ 0 := by
          intro h0; exact ha_ne (by simp [a, smoothArctan, h0])
        have hr0 : r 0 = ‖a‖ := by rw [hr_eq 0, zero_smul, sub_zero]
        have hr'0 : r' 0 = -⟪a, v⟫ / ‖a‖ := by
          dsimp only [r', q']; rw [hr0]; ring
        dsimp only; rw [hr0, hr'0]
        have hfy_eq : f_y = (Real.tan ‖a‖ / ‖a‖) • a :=
          (tan_div_norm_smul_smoothArctan hfy_ne).symm
        rw [hfy_eq, inner_smul_left]
        simp only [conj_trivial]
        ring
      · intro t ht
        have hrt_pos : 0 < r t := hr_pos t
        have hrt_lt : r t < Real.pi / 2 := by rw [hr_eq t]; exact hnorm_seg t ht
        have hcos_pos : 0 < Real.cos (r t) := by rw [hr_eq t]; exact hcos_seg t ht
        have htan_ge : r t ≤ Real.tan (r t) := id_le_tan_of_mem_Ico hrt_pos.le hrt_lt
        have hr''_nn : 0 ≤ r'' t := div_nonneg (sub_nonneg.mpr (hr'_sq_le t)) hrt_pos.le
        have h1 : r t * r'' t ≤ Real.tan (r t) * r'' t :=
          mul_le_mul_of_nonneg_right htan_ge hr''_nn
        have h2 : r t * r'' t = ‖v‖ ^ 2 - r' t ^ 2 := by
          dsimp only [r'']; exact mul_div_cancel₀ _ hrt_pos.ne'
        have hcos_sq_le : Real.cos (r t) ^ 2 ≤ 1 := by
          nlinarith [Real.cos_le_one (r t), Real.neg_one_le_cos (r t)]
        have h3 : r' t ^ 2 ≤ r' t ^ 2 / Real.cos (r t) ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hcos_pos)]
          exact mul_le_of_le_one_right (sq_nonneg _) hcos_sq_le
        linarith
  obtain ⟨h₁', h₁'', hh₁', hh₁'', hh₁'0, hh₁''_le⟩ := hh₁_exists
  let g : ℝ → ℝ := fun t ↦ h₁ t - h₂ t
  let g' : ℝ → ℝ := fun t ↦ h₁' t - h₂' t
  have hg'_anti : AntitoneOn g' (Icc 0 1) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos (fun t ht ↦ (hh₁'' t ht).fun_sub (hh₂'' t ht)) fun t ht ↦ by
      linarith [hh₁''_le t ht, hcurv t ht]
  have hg'0 : g' 0 = 0 := by
    dsimp only [g', h₂']
    rw [zero_smul, add_zero, hh₁'0, hfo, sub_self]
  have hg'_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0 := fun t ht ↦ by
    have := hg'_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
    linarith
  have hg_anti : AntitoneOn g (Icc 0 1) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos (fun t ht ↦ (hh₁' t ht).fun_sub (hh₂' t ht)) hg'_nonpos
  have hg1_le_g0 : g 1 ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hexp := Real.exp_le_exp.mpr hg1_le_g0
  have hcos_y_pos : 0 < Real.cos ‖a‖ := by
    simpa only [zero_smul, sub_zero] using hcos_seg 0 ⟨le_rfl, zero_le_one⟩
  have hcos_z_pos : 0 < Real.cos ‖a - v‖ := by
    simpa only [one_smul] using hcos_seg 1 ⟨zero_le_one, le_rfl⟩
  have hexp0 : Real.exp (g 0) = Real.cos ‖a‖ ^ 2 / w y := by
    dsimp only [g, h₁, h₂]
    rw [zero_smul, sub_zero, add_zero, Real.exp_sub, Real.exp_log hwy_pos,
      show (2 : ℝ) * Real.log (Real.cos ‖a‖) = Real.log (Real.cos ‖a‖ ^ 2) by
        rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hcos_y_pos)]
  have hexp1 : Real.exp (g 1) = Real.cos ‖a - v‖ ^ 2 / w z := by
    dsimp only [g, h₁, h₂]
    rw [one_smul, show y + v = z by dsimp only [v]; abel, Real.exp_sub, Real.exp_log hwz_pos,
      show (2 : ℝ) * Real.log (Real.cos ‖a - v‖) = Real.log (Real.cos ‖a - v‖ ^ 2) by
        rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hcos_z_pos)]
  rw [hexp0, hexp1] at hexp
  have hhl_y : hopfLaxCos (dist (y + a) y) = Real.cos ‖a‖ := by
    rw [hopfLaxCos, hdist_y, min_eq_left ha_lt.le]
  have hhl_z : hopfLaxCos (dist (y + a) z) = Real.cos ‖a - v‖ := by
    rw [hopfLaxCos, hdist_z, min_eq_left (hdist_z ▸ hfar).le]
  rwa [hhl_y, hhl_z]

end SmoothArctanSpace

end SmoothArctanAnd1D

section ClosedBallGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Part 3: Riesz Gradient, Determinant Bound, and Closed-Ball Image Surjectivity -/

private def gradV (V : E → ℝ) (y : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ V y)

private theorem inner_gradV (V : E → ℝ) (y v : E) :
    ⟪gradV V y, v⟫ = fderiv ℝ V y v :=
  InnerProductSpace.toDual_symm_apply

private theorem norm_gradV (V : E → ℝ) (y : E) :
    ‖gradV V y‖ = ‖fderiv ℝ V y‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ V y)

private def detConst (d : ℕ) : ℝ :=
  (d.factorial : ℝ) + (d : ℝ) * (2 : ℝ) ^ d + (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d)

private theorem detConst_nonneg (d : ℕ) : 0 ≤ detConst d := by
  dsimp only [detConst]; positivity

private theorem one_add_pow_le_one_add_mul {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (d : ℕ) :
    (1 + δ) ^ d ≤ 1 + ((d : ℝ) * (2 : ℝ) ^ d) * δ := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : (1 + δ) ^ (k + 1) = (1 + δ) ^ k + δ * (1 + δ) ^ k := by ring
    have h2 : (1 + δ) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h3 : (1 + δ) ^ (k + 1) ≤ 1 + ((k : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k) * δ := by
      rw [h1]; nlinarith [ih, h2, hδ0]
    have h4 : (k : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
      push_cast; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    nlinarith [h3, h4, hδ0]

/-- Quantitative perturbation bound `|det T| ≤ 1 + detConst(dim E) * δ` whenever
`‖T - id‖ ≤ δ ≤ 1`. -/
private theorem abs_det_le_of_norm_sub_id_le {T : E →L[ℝ] E} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hT : ‖T - ContinuousLinearMap.id ℝ E‖ ≤ δ) :
    |(T : E →ₗ[ℝ] E).det| ≤ 1 + detConst (Module.finrank ℝ E) * δ := by
  let d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis (T : E →ₗ[ℝ] E)
  let R : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis ((T - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hdet : (T : E →ₗ[ℝ] E).det = A.det := (LinearMap.det_toMatrix b.toBasis (T : E →ₗ[ℝ] E)).symm
  have hA_eq : A = 1 + R := by
    have hlin : (T : E →ₗ[ℝ] E) = LinearMap.id +
        ((T - ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      ext x; simp
    dsimp only [A, R]
    rw [hlin, map_add, LinearMap.toMatrix_id]
  have hR_le : ∀ i j : Fin d, |R i j| ≤ δ := by
    intro i j
    have hij : R i j = ⟪b i, (T - ContinuousLinearMap.id ℝ E) (b j)⟫ := by
      dsimp only [R]
      rw [LinearMap.toMatrix_apply]
      exact b.repr_apply_apply ((T - ContinuousLinearMap.id ℝ E) (b j)) i
    rw [hij]
    calc |⟪b i, (T - ContinuousLinearMap.id ℝ E) (b j)⟫|
        ≤ ‖b i‖ * ‖(T - ContinuousLinearMap.id ℝ E) (b j)‖ := abs_real_inner_le_norm _ _
      _ = ‖(T - ContinuousLinearMap.id ℝ E) (b j)‖ := by rw [b.orthonormal.1 i, one_mul]
      _ ≤ ‖T - ContinuousLinearMap.id ℝ E‖ * ‖b j‖ := (T - ContinuousLinearMap.id ℝ E).le_opNorm _
      _ = ‖T - ContinuousLinearMap.id ℝ E‖ := by rw [b.orthonormal.1 j, mul_one]
      _ ≤ δ := hT
  have hA_entry_le : ∀ i j : Fin d, |A i j| ≤ 1 + δ := by
    intro i j
    rw [hA_eq, Matrix.add_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hR_le i j))
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hA_off_le : ∀ i j : Fin d, i ≠ j → |A i j| ≤ δ := by
    intro i j hij
    rw [hA_eq, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add]
    exact hR_le i j
  have htri : |A.det| ≤ ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, |A (σ i) i| := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
  have hterm_id : ∏ i : Fin d, |A ((1 : Equiv.Perm (Fin d)) i) i| ≤ (1 + δ) ^ d := by
    calc ∏ i : Fin d, |A i i| ≤ ∏ _i : Fin d, (1 + δ) := by
          gcongr with i _; exact hA_entry_le i i
      _ = (1 + δ) ^ d := by simp
  have hterm_ne : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
      ∏ i : Fin d, |A (σ i) i| ≤ δ * (1 + δ) ^ d := by
    intro σ hσ
    have hex : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |A (σ i) i|) (Finset.mem_univ i₀)]
    have h1 : |A (σ i₀) i₀| ≤ δ := hA_off_le (σ i₀) i₀ hi₀
    have h2 : ∏ i ∈ Finset.univ.erase i₀, |A (σ i) i| ≤ (1 + δ) ^ d := by
      calc ∏ i ∈ Finset.univ.erase i₀, |A (σ i) i|
          ≤ ∏ _i ∈ Finset.univ.erase i₀, (1 + δ) := by
            gcongr with i _; exact hA_entry_le (σ i) i
        _ = (1 + δ) ^ (Finset.univ.erase i₀).card := by simp
        _ ≤ (1 + δ) ^ d := pow_le_pow_right₀ (by linarith) (by
            have := Finset.card_le_card (Finset.erase_subset i₀ (Finset.univ : Finset (Fin d)))
            simp)
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hδ0
  have hsum_le : ∑ σ : Equiv.Perm (Fin d), ∏ i : Fin d, |A (σ i) i| ≤
      (1 + δ) ^ d + (d.factorial : ℝ) * (δ * (1 + δ) ^ d) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
    refine add_le_add hterm_id ?_
    calc ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), ∏ i : Fin d, |A (σ i) i|
        ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), (δ * (1 + δ) ^ d) :=
          Finset.sum_le_sum fun σ hσ ↦ hterm_ne σ (Finset.ne_of_mem_erase hσ)
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin d))).card : ℝ) * (δ * (1 + δ) ^ d) := by
          simp
      _ ≤ (d.factorial : ℝ) * (δ * (1 + δ) ^ d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.univ.erase (1 : Equiv.Perm (Fin d))).card ≤
              (Finset.univ : Finset (Equiv.Perm (Fin d))).card :=
            Finset.card_le_card (Finset.erase_subset _ _)
          have hfac : (Finset.univ : Finset (Equiv.Perm (Fin d))).card = d.factorial := by
            simp [Fintype.card_perm]
          exact_mod_cast hcard.trans_eq hfac
  have hpow := one_add_pow_le_one_add_mul hδ0 hδ1 d
  rw [hdet]
  calc |A.det|
      ≤ (1 + δ) ^ d + (d.factorial : ℝ) * (δ * (1 + δ) ^ d) := htri.trans hsum_le
    _ = (1 + (d.factorial : ℝ) * δ) * (1 + δ) ^ d := by ring
    _ ≤ (1 + (d.factorial : ℝ) * δ) * (1 + ((d : ℝ) * (2 : ℝ) ^ d) * δ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 1 + ((d.factorial : ℝ) + (d : ℝ) * (2 : ℝ) ^ d +
          (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) * δ) * δ := by ring
    _ ≤ 1 + detConst d * δ := by
        dsimp only [detConst]
        have hδ_le : (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) * δ ≤
            (d.factorial : ℝ) * ((d : ℝ) * (2 : ℝ) ^ d) :=
          mul_le_of_le_one_right (by positivity) hδ1
        nlinarith [hδ0]

/-- If `H` is differentiable on `B = Metric.closedBall x₀ R` (`0 < R`) with `‖DH - I‖ ≤ 1 / 2`,
`‖H x₀ - x₀‖ < R`, and `‖H y - x₀‖ ≥ R` on `Metric.sphere x₀ R`, then `H` is injective on `B`
and its image `H '' B` covers `B`. -/
private theorem closedBall_subset_image_of_sub_id_le
    {x₀ : E} {R : ℝ} (hR : 0 < R) {H : E → E} {DH : E → E →L[ℝ] E}
    (hH_diff : ∀ y ∈ Metric.closedBall x₀ R, HasFDerivAt H (DH y) y)
    (hDH_le : ∀ y ∈ Metric.closedBall x₀ R, ‖DH y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2)
    (hx₀_in : ‖H x₀ - x₀‖ < R)
    (hsphere : ∀ y ∈ Metric.sphere x₀ R, R ≤ ‖H y - x₀‖) :
    InjOn H (Metric.closedBall x₀ R) ∧ Metric.closedBall x₀ R ⊆ H '' Metric.closedBall x₀ R := by
  let B : Set E := Metric.closedBall x₀ R
  by_cases hsub : Subsingleton E
  · refine ⟨fun y₁ _ y₂ _ _ ↦ Subsingleton.elim y₁ y₂, fun y _ ↦ ?_⟩
    exact ⟨x₀, Metric.mem_closedBall_self hR.le, Subsingleton.elim _ _⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hlip : LipschitzOnWith (1 / 2 : ℝ≥0) (fun y ↦ H y - y) B := by
    refine (convex_closedBall x₀ R).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy ↦ ((hH_diff y hy).sub (hasFDerivAt_id y)).hasFDerivWithinAt) fun y hy ↦ ?_
    change (‖DH y - ContinuousLinearMap.id ℝ E‖ : ℝ) ≤ (1 / 2 : ℝ≥0)
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hDH_le y hy
  have happrox_B : ApproximatesLinearOn H
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) B (1 / 2 : ℝ≥0) := by
    intro y₁ hy₁ y₂ hy₂
    have h := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
    rw [dist_eq_norm, dist_eq_norm] at h
    have heq : H y₁ - H y₂ - (y₁ - y₂) = (H y₁ - y₁) - (H y₂ - y₂) := by abel
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply, heq] using h
  have hN_inv : (1 / 2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    have hn : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
      apply NNReal.coe_injective
      change ‖ContinuousLinearMap.id ℝ E‖ = 1
      exact ContinuousLinearMap.norm_id
    rw [hn, inv_one]
    norm_num
  have hinj : InjOn H B := happrox_B.injOn (Or.inr hN_inv)
  refine ⟨hinj, ?_⟩
  let U₀ : Set E := Metric.ball x₀ R
  have happrox_U : ApproximatesLinearOn H
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) U₀ (1 / 2 : ℝ≥0) :=
    happrox_B.mono_set Metric.ball_subset_closedBall
  have hopen_img : IsOpen (H '' U₀) := by
    simpa only [ApproximatesLinearOn.toOpenPartialHomeomorph_target] using
      (happrox_U.toOpenPartialHomeomorph H U₀ (Or.inr hN_inv) Metric.isOpen_ball).open_target
  have hH_cont : ContinuousOn H B := fun y hy ↦ (hH_diff y hy).continuousAt.continuousWithinAt
  have hclosed_img : IsClosed (H '' B) :=
    ((isCompact_closedBall x₀ R).image_of_continuousOn hH_cont).isClosed
  have hcover : U₀ ⊆ (H '' U₀) ∪ (H '' B)ᶜ := by
    intro x hx
    by_cases hxB : x ∈ H '' B
    · left
      rcases hxB with ⟨y, hyB, rfl⟩
      have hy_not_sph : y ∉ Metric.sphere x₀ R := fun hys ↦ by
        have h1 : R ≤ ‖H y - x₀‖ := hsphere y hys
        have h2 : ‖H y - x₀‖ < R := by simpa only [U₀, Metric.mem_ball, dist_eq_norm] using hx
        linarith
      have hyU : y ∈ U₀ := by
        have hle : dist y x₀ ≤ R := hyB
        have hne : dist y x₀ ≠ R := hy_not_sph
        exact lt_of_le_of_ne hle hne
      exact ⟨y, hyU, rfl⟩
    · exact Or.inr hxB
  have hdisj : Disjoint (H '' U₀) (H '' B)ᶜ :=
    Disjoint.mono_left (image_mono Metric.ball_subset_closedBall) disjoint_compl_right
  have hne : (U₀ ∩ (H '' U₀)).Nonempty :=
    ⟨H x₀, by simpa only [U₀, Metric.mem_ball, dist_eq_norm] using hx₀_in,
      ⟨x₀, Metric.mem_ball_self hR, rfl⟩⟩
  have hU_sub : U₀ ⊆ H '' U₀ := by
    have hpre : IsPreconnected U₀ := (convex_ball x₀ R).isPreconnected
    exact hpre.subset_left_of_subset_union hopen_img hclosed_img.isOpen_compl hdisj hcover hne
  have hU_sub_B : U₀ ⊆ H '' B := hU_sub.trans (image_mono Metric.ball_subset_closedBall)
  calc Metric.closedBall x₀ R = closure U₀ := (closure_ball x₀ hR.ne').symm
    _ ⊆ H '' B := closure_minimal hU_sub_B hclosed_img

/-- Fréchet derivative bound for the auxiliary map `H(y) = y + smoothArctan ((τ' / w y) • gradV V y)`
on `B := Metric.closedBall x₀ R`. -/
private theorem closedBall_auxMap_deriv
    {x₀ : E} {R : ℝ} {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 2 V U)
    {M₁ M₂ τ' c₀ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hτ' : 0 < τ') (hτ'1 : τ' ≤ 1)
    (hV1_bdd : ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ V y‖ ≤ M₁)
    (hV2_bdd : ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ M₂)
    (hw_half : ∀ y ∈ Metric.closedBall x₀ R, 1 / 2 ≤ 1 + 2 * τ' * (V y - c₀))
    (hM₁τ : 2 * M₁ * τ' ≤ 1 / 2) :
    let B : Set E := Metric.closedBall x₀ R
    let w : E → ℝ := fun y ↦ 1 + 2 * τ' * (V y - c₀)
    let f : E → E := fun y ↦ (τ' / w y) • gradV V y
    let H : E → E := fun y ↦ y + smoothArctan (f y)
    ∀ y ∈ B, ∃ DH : E →L[ℝ] E,
      HasFDerivAt H DH y ∧ ‖DH - ContinuousLinearMap.id ℝ E‖ ≤ 3 * (2 * M₂ + 8 * M₁ ^ 2) * τ' := by
  intro B w f H y hy
  have hV1_cd : ContDiffOn ℝ 1 (fderiv ℝ V) U := hV.fderiv_of_isOpen hU (by norm_num)
  have hyU : y ∈ U := hBU hy
  have hwy_half : 1 / 2 ≤ w y := hw_half y hy
  have hwy_pos : 0 < w y := lt_of_lt_of_le (by norm_num) hwy_half
  have hV_d : HasFDerivAt V (fderiv ℝ V y) y :=
    ((hV.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
  have hV1_d : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) y) y :=
    ((hV1_cd.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
  have hw_d : HasFDerivAt w ((2 * τ') • fderiv ℝ V y) y := by
    have h1 : HasFDerivAt (fun z ↦ V z - c₀) (fderiv ℝ V y) y := hV_d.sub_const _
    simpa only [w] using (h1.const_mul (2 * τ')).const_add (1 : ℝ)
  have hcoeff_d : HasFDerivAt (fun z ↦ τ' / w z)
      ((-(2 * τ' ^ 2 / w y ^ 2)) • fderiv ℝ V y) y := by
    have hinv := (hasDerivAt_inv hwy_pos.ne').comp_hasFDerivAt y hw_d
    have hmul := hinv.const_mul τ'
    have hfun : (fun z ↦ τ' / w z) = fun z ↦ τ' * ((fun t : ℝ ↦ t⁻¹) ∘ w) z := by
      funext z; exact div_eq_mul_inv _ _
    rw [hfun]
    convert hmul using 1
    ext v
    change (-(2 * τ' ^ 2 / w y ^ 2)) * fderiv ℝ V y v =
      τ' * (-(w y ^ 2)⁻¹ * (2 * τ' * fderiv ℝ V y v))
    rw [div_eq_mul_inv]
    ring
  let Riesz : (E →L[ℝ] ℝ) →L[ℝ] E :=
    { toFun := (InnerProductSpace.toDual ℝ E).symm
      map_add' := fun L₁ L₂ ↦ map_add (InnerProductSpace.toDual ℝ E).symm L₁ L₂
      map_smul' := fun c L ↦ by
        simpa only [RingHom.id_apply, starRingEnd_apply, star_trivial] using
          map_smulₛₗ (InnerProductSpace.toDual ℝ E).symm c L
      cont := (InnerProductSpace.toDual ℝ E).symm.continuous }
  have hgrad_d : HasFDerivAt (gradV V) (Riesz.comp (fderiv ℝ (fderiv ℝ V) y)) y :=
    Riesz.hasFDerivAt.comp y hV1_d
  set Df : E →L[ℝ] E :=
    (τ' / w y) • (Riesz.comp (fderiv ℝ (fderiv ℝ V) y)) +
    ((-(2 * τ' ^ 2 / w y ^ 2)) • fderiv ℝ V y).smulRight (gradV V y)
  have hf_d : HasFDerivAt f Df y := hcoeff_d.smul hgrad_d
  have hDf_norm : ‖Df‖ ≤ (2 * M₂ + 8 * M₁ ^ 2) * τ' := by
    refine ContinuousLinearMap.opNorm_le_bound Df (by positivity) fun v ↦ ?_
    have hw2 : (1 / 4 : ℝ) ≤ w y ^ 2 := by nlinarith
    have hcoef1 : 2 * τ' ^ 2 / w y ^ 2 ≤ 8 * τ' ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hwy_pos)]; nlinarith [sq_nonneg τ']
    have hcoef2 : τ' / w y ≤ 2 * τ' := by
      rw [div_le_iff₀ hwy_pos]; nlinarith [hwy_half, hτ']
    have hterm1 : ‖((-(2 * τ' ^ 2 / w y ^ 2)) * fderiv ℝ V y v) • gradV V y‖ ≤
        8 * M₁ ^ 2 * τ' * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (div_nonneg (by positivity) (sq_nonneg _)), norm_gradV]
      have h1 : |fderiv ℝ V y v| ≤ M₁ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using
          ((fderiv ℝ V y).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hV1_bdd y hy) (norm_nonneg v))
      have h2 : (2 * τ' ^ 2 / w y ^ 2) * |fderiv ℝ V y v| * ‖fderiv ℝ V y‖ ≤
          (8 * τ' ^ 2) * (M₁ * ‖v‖) * M₁ := by
        gcongr; exact hV1_bdd y hy
      have h3 : (8 * τ' ^ 2) * (M₁ * ‖v‖) * M₁ = (8 * M₁ ^ 2 * τ' * ‖v‖) * τ' := by ring
      have h4 : (8 * M₁ ^ 2 * τ' * ‖v‖) * τ' ≤ 8 * M₁ ^ 2 * τ' * ‖v‖ :=
        mul_le_of_le_one_right (by positivity) hτ'1
      linarith
    have hterm2 : ‖(τ' / w y) •
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ V) y v))‖ ≤
        2 * M₂ * τ' * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ'.le hwy_pos.le),
        (InnerProductSpace.toDual ℝ E).symm.norm_map]
      have h1 : ‖fderiv ℝ (fderiv ℝ V) y v‖ ≤ M₂ * ‖v‖ :=
        ((fderiv ℝ (fderiv ℝ V) y).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hV2_bdd y hy) (norm_nonneg v))
      have h2 : (τ' / w y) * ‖fderiv ℝ (fderiv ℝ V) y v‖ ≤ (2 * τ') * (M₂ * ‖v‖) := by gcongr
      linarith
    calc ‖Df v‖
        = ‖(τ' / w y) • ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ V) y v)) +
            ((-(2 * τ' ^ 2 / w y ^ 2)) * fderiv ℝ V y v) • gradV V y‖ := rfl
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 * M₂ * τ' * ‖v‖ + 8 * M₁ ^ 2 * τ' * ‖v‖ := add_le_add hterm2 hterm1
      _ = ((2 * M₂ + 8 * M₁ ^ 2) * τ') * ‖v‖ := by ring
  have hf_norm : ‖f y‖ ≤ 2 * M₁ * τ' := by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ'.le hwy_pos.le), norm_gradV]
    have hinv : τ' / w y ≤ 2 * τ' := by
      rw [div_le_iff₀ hwy_pos]; nlinarith [hwy_half, hτ']
    exact (mul_le_mul hinv (hV1_bdd y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨A, hA_d, hA_norm⟩ := hasFDerivAt_smoothArctan (f y)
  have hA_le3 : ‖A‖ ≤ 3 := by
    have hf1 : ‖f y‖ ≤ 1 := hf_norm.trans (by linarith)
    have hf2 : ‖f y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (f y)]
    linarith
  refine ⟨ContinuousLinearMap.id ℝ E + A.comp Df, (hasFDerivAt_id y).add (hA_d.comp y hf_d), ?_⟩
  rw [add_sub_cancel_left]
  calc ‖A.comp Df‖ ≤ ‖A‖ * ‖Df‖ := ContinuousLinearMap.opNorm_comp_le A Df
    _ ≤ 3 * ((2 * M₂ + 8 * M₁ ^ 2) * τ') := mul_le_mul hA_le3 hDf_norm (norm_nonneg _) (by norm_num)
    _ = 3 * (2 * M₂ + 8 * M₁ ^ 2) * τ' := by ring

/-- Global contact optimality on `B := Metric.closedBall x₀ R` for the auxiliary map
`H(y) = y + smoothArctan ((τ' / w y) • gradV V y)`. -/
private theorem closedBall_auxMap_contact
    {x₀ : E} {R : ℝ} {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {V : E → ℝ} (hV : ContDiffOn ℝ 2 V U)
    {M₁ M₂ τ' c₀ : ℝ} (hM₂ : 0 ≤ M₂) (hτ' : 0 < τ') (hτ'1 : τ' ≤ 1)
    (hV1_bdd : ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ V y‖ ≤ M₁)
    (hV2_bdd : ∀ y ∈ Metric.closedBall x₀ R, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ M₂)
    (hw_half : ∀ y ∈ Metric.closedBall x₀ R, 1 / 2 ≤ 1 + 2 * τ' * (V y - c₀))
    (hM₁τ : 2 * M₁ * τ' ≤ 1 / 2)
    (hCfτ : (2 * M₂ + 8 * M₁ ^ 2) * τ' ≤ 1) :
    let B : Set E := Metric.closedBall x₀ R
    let w : E → ℝ := fun y ↦ 1 + 2 * τ' * (V y - c₀)
    let H : E → E := fun y ↦ y + smoothArctan ((τ' / w y) • gradV V y)
    ∀ y ∈ B, ∀ z ∈ B,
      hopfLaxCos (dist (H y) z) ^ 2 / w z ≤ hopfLaxCos (dist (H y) y) ^ 2 / w y := by
  intro B w H y hy z hz
  have hV1_cd : ContDiffOn ℝ 1 (fderiv ℝ V) U := hV.fderiv_of_isOpen hU (by norm_num)
  have hw_pos : ∀ p ∈ B, 0 < w p := fun p hp ↦ lt_of_lt_of_le (by norm_num) (hw_half p hp)
  let f_y : E := (τ' / w y) • gradV V y
  have hfy_norm : ‖f_y‖ ≤ 2 * M₁ * τ' := by
    dsimp only [f_y]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ'.le (hw_pos y hy).le), norm_gradV]
    have hinv : τ' / w y ≤ 2 * τ' := by
      rw [div_le_iff₀ (hw_pos y hy)]; nlinarith [hw_half y hy, hτ']
    exact (mul_le_mul hinv (hV1_bdd y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ha_lt : ‖smoothArctan f_y‖ < Real.pi / 2 := by
    rw [norm_smoothArctan]
    have hfy_lt1 : ‖f_y‖ < 1 := lt_of_le_of_lt hfy_norm (by linarith)
    exact (Real.arctan_strictMono hfy_lt1).trans
      (by rw [Real.arctan_one]; linarith [Real.pi_pos])
  let v : E := z - y
  have hseg_B : ∀ t ∈ Icc (0 : ℝ) 1, y + t • v ∈ B := fun t ht ↦ by
    have heq : y + t • v = (1 - t) • y + t • z := by module
    rw [heq]
    exact (convex_closedBall x₀ R) hy hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ' : ℝ → ℝ := fun t ↦ 2 * τ' * fderiv ℝ V (y + t • v) v
  let φ'' : ℝ → ℝ := fun t ↦ 2 * τ' * fderiv ℝ (fderiv ℝ V) (y + t • v) v v
  have hγ_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ y + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hφ'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ w (y + s • v)) (φ' t) t := fun t ht ↦ by
    have hVt : HasFDerivAt V (fderiv ℝ V (y + t • v)) (y + t • v) :=
      ((hV.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hBU (hseg_B t ht)))).hasFDerivAt
    have hcomp := hVt.comp_hasDerivAt t (hγ_d t)
    change HasDerivAt (fun s : ℝ ↦ V (y + s • v)) (fderiv ℝ V (y + t • v) v) t at hcomp
    exact ((hcomp.sub_const c₀).const_mul (2 * τ')).const_add (1 : ℝ)
  have hφ''_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hV1t : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) (y + t • v)) (y + t • v) :=
      ((hV1_cd.differentiableOn (by norm_num)).differentiableAt
        (hU.mem_nhds (hBU (hseg_B t ht)))).hasFDerivAt
    have hcomp := hV1t.comp_hasDerivAt t (hγ_d t)
    have heval := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
    change HasDerivAt (fun s : ℝ ↦ fderiv ℝ V (y + s • v) v)
      (fderiv ℝ (fderiv ℝ V) (y + t • v) v v) t at heval
    exact heval.const_mul (2 * τ')
  have hfo : φ' 0 / w y = 2 * ⟪f_y, v⟫ := by
    dsimp only [φ', f_y]
    rw [zero_smul, add_zero, inner_smul_left, inner_gradV]
    simp only [conj_trivial]; ring
  have hcurv : ∀ t ∈ Icc (0 : ℝ) 1,
      -2 * ‖v‖ ^ 2 ≤ (φ'' t * w (y + t • v) - φ' t ^ 2) / w (y + t • v) ^ 2 := fun t ht ↦ by
    have hB_t := hseg_B t ht
    have hwt : 1 / 2 ≤ w (y + t • v) := hw_half (y + t • v) hB_t
    have hwt_pos := hw_pos (y + t • v) hB_t
    have h1 : |φ' t| ≤ 2 * τ' * M₁ * ‖v‖ := by
      dsimp only [φ']
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * τ')]
      have hle : |fderiv ℝ V (y + t • v) v| ≤ M₁ * ‖v‖ := by
        simpa only [Real.norm_eq_abs] using
          ((fderiv ℝ V (y + t • v)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hV1_bdd _ hB_t) (norm_nonneg v))
      nlinarith [hτ']
    have h2 : |φ'' t| ≤ 2 * τ' * M₂ * ‖v‖ ^ 2 := by
      dsimp only [φ'']
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * τ')]
      have hle1 : ‖fderiv ℝ (fderiv ℝ V) (y + t • v) v‖ ≤ M₂ * ‖v‖ :=
        ((fderiv ℝ (fderiv ℝ V) (y + t • v)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hV2_bdd _ hB_t) (norm_nonneg v))
      have hle2 : |fderiv ℝ (fderiv ℝ V) (y + t • v) v v| ≤ M₂ * ‖v‖ ^ 2 := by
        have h := (fderiv ℝ (fderiv ℝ V) (y + t • v) v).le_opNorm v
        rw [Real.norm_eq_abs] at h
        calc |fderiv ℝ (fderiv ℝ V) (y + t • v) v v|
            ≤ ‖fderiv ℝ (fderiv ℝ V) (y + t • v) v‖ * ‖v‖ := h
          _ ≤ (M₂ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg v)
          _ = M₂ * ‖v‖ ^ 2 := by ring
      nlinarith [hτ']
    have hφ'_sq : φ' t ^ 2 ≤ 4 * τ' ^ 2 * M₁ ^ 2 * ‖v‖ ^ 2 := by
      have hsq : |φ' t| ^ 2 ≤ (2 * τ' * M₁ * ‖v‖) ^ 2 := by nlinarith [abs_nonneg (φ' t), h1]
      rw [sq_abs] at hsq
      linarith
    have hnum_ge : -(2 * τ' * M₂ * ‖v‖ ^ 2) * w (y + t • v) - 4 * τ' ^ 2 * M₁ ^ 2 * ‖v‖ ^ 2 ≤
        φ'' t * w (y + t • v) - φ' t ^ 2 := by
      have hlo := (abs_le.mp h2).1
      have hm := mul_le_mul_of_nonneg_right hlo hwt_pos.le
      linarith
    rw [le_div_iff₀ (sq_pos_of_pos hwt_pos)]
    have hq1 : 4 * τ' ^ 2 * M₁ ^ 2 ≤ 4 * τ' * M₁ ^ 2 := by
      have : τ' ^ 2 ≤ τ' := by nlinarith [hτ', hτ'1]
      nlinarith [sq_nonneg M₁]
    have hw_le_2w2 : w (y + t • v) ≤ 2 * w (y + t • v) ^ 2 := by nlinarith
    have hhalf_le_2w2 : (1 / 2 : ℝ) ≤ 2 * w (y + t • v) ^ 2 := by nlinarith
    have hbound_C : 2 * τ' * M₂ * w (y + t • v) + 4 * τ' ^ 2 * M₁ ^ 2 ≤
        2 * w (y + t • v) ^ 2 := by
      have ht1 : 2 * τ' * M₂ * w (y + t • v) ≤ (2 * M₂ * τ') * (2 * w (y + t • v) ^ 2) := by
        have hnn : 0 ≤ 2 * M₂ * τ' := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hw_le_2w2 hnn]
      have ht2 : 4 * τ' ^ 2 * M₁ ^ 2 ≤ (8 * M₁ ^ 2 * τ') * (2 * w (y + t • v) ^ 2) := by
        have hnn : 0 ≤ 8 * M₁ ^ 2 * τ' := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hhalf_le_2w2 hnn, hq1]
      have hsum : (2 * M₂ * τ' + 8 * M₁ ^ 2 * τ') * (2 * w (y + t • v) ^ 2) ≤
          1 * (2 * w (y + t • v) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      linarith
    nlinarith [hnum_ge, hbound_C, sq_nonneg ‖v‖]
  exact contact_log_cos_sub_le ha_lt (fun t ht ↦ hw_pos _ (hseg_B t ht))
    hφ'_d hφ''_d hfo hcurv

/-- Continuous inverse on `B := Metric.closedBall x₀ R` for a continuous injective map `H`
whose image covers `B`. -/
private theorem closedBall_auxMap_inv {x₀ : E} {R : ℝ} {H : E → E}
    (hH_cont : Continuous (fun y : Metric.closedBall x₀ R ↦ H y.1))
    (hH_inj : InjOn H (Metric.closedBall x₀ R))
    (hH_surj : Metric.closedBall x₀ R ⊆ H '' Metric.closedBall x₀ R) :
    ∃ H_inv : Metric.closedBall x₀ R → Metric.closedBall x₀ R,
      Continuous H_inv ∧
      (∀ x : Metric.closedBall x₀ R, H (H_inv x).1 = x.1) ∧
      (∀ y : Metric.closedBall x₀ R, ∀ hyH : H y.1 ∈ Metric.closedBall x₀ R,
        H_inv ⟨H y.1, hyH⟩ = y) := by
  let B : Set E := Metric.closedBall x₀ R
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  let S_B : Set B := {y : B | H y.1 ∈ B}
  have hSB_closed : IsClosed S_B := Metric.isClosed_closedBall.preimage hH_cont
  let _ : CompactSpace S_B := isCompact_iff_compactSpace.mp hSB_closed.isCompact
  let e_to : S_B → B := fun y ↦ ⟨H y.1.1, y.2⟩
  have he_cont : Continuous e_to := (hH_cont.comp continuous_subtype_val).subtype_mk _
  have he_bij : Function.Bijective e_to := by
    constructor
    · intro y₁ y₂ heq
      apply Subtype.ext; apply Subtype.ext
      exact hH_inj y₁.1.2 y₂.1.2 (congrArg Subtype.val heq)
    · intro x
      obtain ⟨y, hyB, hyH⟩ := hH_surj x.2
      exact ⟨⟨⟨y, hyB⟩, show H y ∈ B from hyH.symm ▸ x.2⟩, Subtype.ext hyH⟩
  let e_homeo : S_B ≃ₜ B :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e_to he_bij) he_cont
  refine ⟨fun x ↦ (e_homeo.symm x).1, continuous_subtype_val.comp e_homeo.symm.continuous, ?_, ?_⟩
  · intro x
    exact congrArg Subtype.val (e_homeo.apply_symm_apply x)
  · intro y hyH
    apply Subtype.ext
    exact hH_inj (e_homeo.symm ⟨H y.1, hyH⟩).1.2 y.2
      (congrArg Subtype.val (e_homeo.apply_symm_apply ⟨H y.1, hyH⟩))

/-- Complete geometric package for the shifted auxiliary map on `B := Metric.closedBall x₀ R`:
produces uniform constants `(C_star, τ_star)` and, for every `(τ', Λ, M)` in range, the map `H`,
its Fréchet derivative `DH`, its continuous inverse `H_inv : B → B`, and the continuous contact
factor `uhat : B → ℝ` satisfying the Jacobian-weighted cap inequality. -/
private theorem closedBall_auxMap_package
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q M₀ L : ℝ} {V : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM₀ : 0 < M₀) (hL : 0 ≤ L)
    (hV : ContDiffOn ℝ 2 V U)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)) :
    let B : Set E := Metric.closedBall x₀ R
    ∃ C_star τ_star : ℝ, 0 ≤ C_star ∧ 0 < τ_star ∧ C_star * τ_star ≤ 1 / 2 ∧
      ∀ {τ' Λ M : ℝ}, 0 < τ' → τ' ≤ τ_star → |Λ| ≤ L → M₀ ≤ M →
        let w : E → ℝ := fun y ↦ 1 + 2 * τ' * (V y - q * M ^ (q - 1) - Λ)
        ∃ (H : E → E) (DH : E → E →L[ℝ] E) (H_inv : B → B) (uhat : B → ℝ),
          (∀ y ∈ B, 0 < w y ∧ w y ≤ 2) ∧
          (∀ y ∈ B, HasFDerivAt H (DH y) y) ∧
          InjOn H B ∧
          Continuous (fun y : B ↦ H y.1) ∧
          (∀ x : B, H (H_inv x).1 = x.1) ∧
          (∀ y : B, ∀ hyH : H y.1 ∈ B, H_inv ⟨H y.1, hyH⟩ = y) ∧
          Continuous uhat ∧
          (∀ x : B, 0 < uhat x) ∧
          (∀ x z : B, hopfLaxCos (dist x z) ^ 2 ≤ uhat x * w z.1) ∧
          (∀ y : B, ∀ hyH : H y.1 ∈ B,
            hopfLaxCos (dist (⟨H y.1, hyH⟩ : B) y) ^ 2 = uhat ⟨H y.1, hyH⟩ * w y.1) ∧
          (∀ y : B, ∀ hyH : H y.1 ∈ B,
            (1 - C_star * τ') * |(DH y.1 : E →ₗ[ℝ] E).det| * uhat ⟨H y.1, hyH⟩ ≤ w y.1) := by
  intro B
  have hB_comp : IsCompact B := isCompact_closedBall x₀ R
  have hV_cont : ContinuousOn V B := hV.continuousOn.mono hBU
  have hV1_cd : ContDiffOn ℝ 1 (fderiv ℝ V) U := hV.fderiv_of_isOpen hU (by norm_num)
  have hV1_cont := hV1_cd.continuousOn.mono hBU
  have hV2_cd : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ V)) U := hV1_cd.fderiv_of_isOpen hU (by norm_num)
  have hV2_cont := hV2_cd.continuousOn.mono hBU
  obtain ⟨M_V, hMV_nn, hV_bdd⟩ : ∃ M_V : ℝ, 0 ≤ M_V ∧ ∀ y ∈ B, |V y| ≤ M_V := by
    obtain ⟨M_V_raw, h⟩ := hB_comp.bddAbove_image (continuous_abs.comp_continuousOn hV_cont)
    exact ⟨max M_V_raw 0, le_max_right _ _, fun y hy ↦ (h ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M₁, hM₁_nn, hV1_bdd⟩ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ y ∈ B, ‖fderiv ℝ V y‖ ≤ M₁ := by
    obtain ⟨M₁_raw, h⟩ := hB_comp.bddAbove_image hV1_cont.norm
    exact ⟨max M₁_raw 0, le_max_right _ _, fun y hy ↦ (h ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M₂, hM₂_nn, hV2_bdd⟩ : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ y ∈ B, ‖fderiv ℝ (fderiv ℝ V) y‖ ≤ M₂ := by
    obtain ⟨M₂_raw, h⟩ := hB_comp.bddAbove_image
      ((continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).comp_continuousOn hV2_cont)
    exact ⟨max M₂_raw 0, le_max_right _ _, fun y hy ↦ (h ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩
  let K_pot : ℝ := M_V + q * M₀ ^ (q - 1) + L
  let C₂ : ℝ := 2 * K_pot
  let C_f : ℝ := 2 * M₂ + 8 * M₁ ^ 2
  let C₁ : ℝ := 3 * C_f
  let C₃ : ℝ := detConst (Module.finrank ℝ E) * C₁
  let C_star : ℝ := C₃ + 2 * C₂
  have hK_nn : 0 ≤ K_pot := by dsimp only [K_pot]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₃_nn : 0 ≤ C₃ := mul_nonneg (detConst_nonneg _) hC₁_nn
  have hCs_nn : 0 ≤ C_star := by dsimp only [C_star]; positivity
  let τ_star : ℝ :=
    min 1 (min (1 / (4 * C₂ + 1)) (min (1 / (4 * M₁ + 1)) (min (R / (4 * M₁ + 1))
      (min (1 / (2 * C₁ + 1)) (min (1 / (C_f + 1)) (1 / (2 * C_star + 1)))))))
  have hτ_star_pos : 0 < τ_star := by
    dsimp only [τ_star]
    refine lt_min one_pos (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hτ_1 : τ_star ≤ 1 := min_le_left _ _
  have hτ_C₂ : τ_star ≤ 1 / (4 * C₂ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_M₁ : τ_star ≤ 1 / (4 * M₁ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_R : τ_star ≤ R / (4 * M₁ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_C₁ : τ_star ≤ 1 / (2 * C₁ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hτ_Cf : τ_star ≤ 1 / (C_f + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hτ_Cs : τ_star ≤ 1 / (2 * C_star + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hCsτ : C_star * τ_star ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C_star + 1)).mp hτ_Cs
    nlinarith only [h, hτ_star_pos]
  refine ⟨C_star, τ_star, hCs_nn, hτ_star_pos, hCsτ, ?_⟩
  intro τ' Λ M hτ'_pos hτ'_le hΛ_le hM_ge w
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀ hM_ge
  have hτ'_1 : τ' ≤ 1 := hτ'_le.trans hτ_1
  have hC₂τ : C₂ * τ' ≤ 1 / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * C₂ + 1)).mp (hτ'_le.trans hτ_C₂)
    nlinarith only [h, hτ'_pos]
  have hM₁τ : 2 * M₁ * τ' ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * M₁ + 1)).mp (hτ'_le.trans hτ_M₁)
    nlinarith only [h, hτ'_pos]
  have hM₁τ_R : 2 * M₁ * τ' < R := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * M₁ + 1)).mp (hτ'_le.trans hτ_R)
    nlinarith only [h, hR, hτ'_pos]
  have hC₁τ : C₁ * τ' ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C₁ + 1)).mp (hτ'_le.trans hτ_C₁)
    nlinarith only [h, hτ'_pos]
  have hCfτ : C_f * τ' ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < C_f + 1)).mp (hτ'_le.trans hτ_Cf)
    nlinarith only [h, hτ'_pos]
  have hCsτ' : C_star * τ' ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hτ'_le hCs_nn).trans hCsτ
  let c₀ : ℝ := q * M ^ (q - 1) + Λ
  have hw_eq : w = fun y ↦ 1 + 2 * τ' * (V y - c₀) := by
    funext y; dsimp only [w, c₀]; ring
  let f : E → E := fun y ↦ (τ' / w y) • gradV V y
  let H : E → E := fun y ↦ y + smoothArctan (f y)
  have hMq_le : q * M ^ (q - 1) ≤ q * M₀ ^ (q - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM₀ hM_ge (by linarith only [hq1])) hq0.le
  have hMq_pos : 0 < q * M ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos hM_pos _)
  have hw_diff_le : ∀ y ∈ B, |w y - 1| ≤ C₂ * τ' := fun y hy ↦ by
    have h1 : |V y - q * M ^ (q - 1) - Λ| ≤ K_pot := by
      have ha1 := abs_sub (V y - q * M ^ (q - 1)) Λ
      have ha2 := abs_sub (V y) (q * M ^ (q - 1))
      rw [abs_of_pos hMq_pos] at ha2
      dsimp only [K_pot]
      linarith only [ha1, ha2, hV_bdd y hy, hMq_le, hΛ_le]
    dsimp only [w, C₂]
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hτ'_pos]
    nlinarith only [h1, hτ'_pos]
  have hw_bounds : ∀ y ∈ B, 1 - C₂ * τ' ≤ w y ∧ 1 / 2 ≤ w y ∧ w y ≤ 2 := fun y hy ↦ by
    have h := abs_le.mp (hw_diff_le y hy)
    exact ⟨by linarith only [h.1], by linarith only [h.1, hC₂τ], by linarith only [h.2, hC₂τ]⟩
  have hw_pos : ∀ y ∈ B, 0 < w y := fun y hy ↦ lt_of_lt_of_le (by norm_num) (hw_bounds y hy).2.1
  have hf_norm : ∀ y ∈ B, ‖f y‖ ≤ 2 * M₁ * τ' := fun y hy ↦ by
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ'_pos.le (hw_pos y hy).le), norm_gradV]
    have hinv : τ' / w y ≤ 2 * τ' := by
      rw [div_le_iff₀ (hw_pos y hy)]
      nlinarith only [(hw_bounds y hy).2.1, hτ'_pos]
    exact (mul_le_mul hinv (hV1_bdd y hy) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hH_deriv_exists := closedBall_auxMap_deriv (c₀ := c₀) hU hBU hV hM₁_nn hM₂_nn hτ'_pos hτ'_1
    hV1_bdd hV2_bdd (fun y hy ↦ by rw [← congrFun hw_eq y]; exact (hw_bounds y hy).2.1) hM₁τ
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  obtain ⟨DH, hH_diff, hDH_sub⟩ :
      ∃ DH : E → E →L[ℝ] E,
        (∀ y ∈ B, HasFDerivAt H (DH y) y) ∧
        (∀ y ∈ B, ‖DH y - ContinuousLinearMap.id ℝ E‖ ≤ C₁ * τ') := by
    refine ⟨fun y ↦ if hy : y ∈ B then (hH_deriv_exists y hy).choose else 0, ?_, ?_⟩
    · intro y hy
      simp only [hy, ↓reduceDIte]
      have hspec := (hH_deriv_exists y hy).choose_spec.1
      have hH_eq : H = fun z ↦ z + smoothArctan ((τ' / (1 + 2 * τ' * (V z - c₀))) • gradV V z) := by
        funext z; dsimp only [H, f]; rw [hw_eq]
      rwa [hH_eq]
    · intro y hy
      simp only [hy, ↓reduceDIte]
      simpa only [C₁, C_f, mul_assoc] using (hH_deriv_exists y hy).choose_spec.2
  have hx₀_in : ‖H x₀ - x₀‖ < R := by
    have hx₀_B : x₀ ∈ B := Metric.mem_closedBall_self hR.le
    have hsub : H x₀ - x₀ = smoothArctan (f x₀) := by dsimp only [H]; abel
    rw [hsub, smoothArctan, norm_smul,
      Real.norm_of_nonneg (arctanScale_pos_le_one (sq_nonneg _)).1.le]
    have h1 : arctanScale (‖f x₀‖ ^ 2) * ‖f x₀‖ ≤ 1 * ‖f x₀‖ :=
      mul_le_mul_of_nonneg_right (arctanScale_pos_le_one (sq_nonneg _)).2 (norm_nonneg _)
    linarith only [h1, hf_norm x₀ hx₀_B, hM₁τ_R]
  have hsphere : ∀ y ∈ Metric.sphere x₀ R, R ≤ ‖H y - x₀‖ := by
    intro y hy
    have hyB : y ∈ B := Metric.sphere_subset_closedBall hy
    have hnorm_y : ‖y - x₀‖ = R := by simpa only [Metric.mem_sphere, dist_eq_norm] using hy
    let c : ℝ := arctanScale (‖f y‖ ^ 2) * (τ' / w y)
    have hc_pos : 0 < c :=
      mul_pos (arctanScale_pos_le_one (sq_nonneg _)).1 (div_pos hτ'_pos (hw_pos y hyB))
    have hHy : H y - x₀ = (y - x₀) + c • gradV V y := by
      dsimp only [H, smoothArctan, f, c]; rw [smul_smul]; abel
    have hsq : R ^ 2 ≤ ‖H y - x₀‖ ^ 2 := by
      rw [hHy, norm_add_sq_real, hnorm_y, inner_smul_right, real_inner_comm (gradV V y),
        inner_gradV]
      have hout : 0 ≤ fderiv ℝ V y (y - x₀) := hV_out y hy
      nlinarith only [hc_pos, hout, sq_nonneg ‖c • gradV V y‖]
    nlinarith only [hsq, norm_nonneg (H y - x₀), hR]
  obtain ⟨hH_inj, hH_surj⟩ := closedBall_subset_image_of_sub_id_le hR hH_diff
    (fun y hy ↦ (hDH_sub y hy).trans hC₁τ) hx₀_in hsphere
  have hdet_le : ∀ y ∈ B, |(DH y : E →ₗ[ℝ] E).det| ≤ 1 + C₃ * τ' := fun y hy ↦ by
    have h := abs_det_le_of_norm_sub_id_le (by positivity : 0 ≤ C₁ * τ')
      (by linarith only [hC₁τ] : C₁ * τ' ≤ 1) (hDH_sub y hy)
    simpa only [C₃, mul_assoc] using h
  have hH_cont_B : Continuous (fun y : B ↦ H y.1) :=
    continuousOn_iff_continuous_domRestrict.mp (fun y hy ↦ (hH_diff y hy).continuousAt.continuousWithinAt)
  obtain ⟨H_inv, hH_inv_cont, hH_inv_eq, hH_inv_left⟩ :=
    closedBall_auxMap_inv hH_cont_B hH_inj hH_surj
  let uhat : B → ℝ := fun x ↦ hopfLaxCos (dist x (H_inv x)) ^ 2 / w (H_inv x).1
  have huhat_cont : Continuous uhat := by
    have h1 : Continuous (fun x : B ↦ hopfLaxCos (dist x (H_inv x)) ^ 2) :=
      (Real.continuous_cos.comp ((continuous_id.dist hH_inv_cont).min continuous_const)).pow 2
    have h2 : Continuous (fun x : B ↦ w (H_inv x).1) :=
      continuous_const.add (continuous_const.mul
        (((continuousOn_iff_continuous_domRestrict.mp hV_cont).comp hH_inv_cont).sub continuous_const
          |>.sub continuous_const))
    exact h1.div h2 fun x ↦ (hw_pos (H_inv x).1 (H_inv x).2).ne'
  have hcontact_aux : ∀ y ∈ B, ∀ z ∈ B,
      hopfLaxCos (dist (H y) z) ^ 2 / w z ≤ hopfLaxCos (dist (H y) y) ^ 2 / w y := by
    have h := closedBall_auxMap_contact (c₀ := c₀) hU hBU hV hM₂_nn hτ'_pos hτ'_1
      hV1_bdd hV2_bdd (fun y hy ↦ by rw [← congrFun hw_eq y]; exact (hw_bounds y hy).2.1) hM₁τ hCfτ
    intro y hy z hz
    have h1 := h y hy z hz
    simpa only [H, f, hw_eq] using h1
  have huhat_le_prod : ∀ x z : B, hopfLaxCos (dist x z) ^ 2 ≤ uhat x * w z.1 := fun x z ↦ by
    have h := hcontact_aux (H_inv x).1 (H_inv x).2 z.1 z.2
    rw [hH_inv_eq x] at h
    exact (div_le_iff₀ (hw_pos z.1 z.2)).mp h
  have huhat_at_Hy : ∀ y : B, ∀ hyH : H y.1 ∈ B,
      uhat ⟨H y.1, hyH⟩ = w y.1 / (w y.1 ^ 2 + (τ' * ‖gradV V y.1‖) ^ 2) ∧
      0 < uhat ⟨H y.1, hyH⟩ := by
    intro y hyH
    have hinv := hH_inv_left y hyH
    have hdist : dist (⟨H y.1, hyH⟩ : B) y = ‖smoothArctan (f y.1)‖ := by
      change dist (H y.1) y.1 = ‖smoothArctan (f y.1)‖
      rw [dist_eq_norm]; dsimp only [H]; rw [add_sub_cancel_left]
    have ha_lt : ‖smoothArctan (f y.1)‖ < Real.pi / 2 := by
      rw [norm_smoothArctan]
      have hfy_lt1 : ‖f y.1‖ < 1 := lt_of_le_of_lt (hf_norm y.1 y.2) (by linarith only [hM₁τ])
      exact (Real.arctan_strictMono hfy_lt1).trans
        (by rw [Real.arctan_one]; linarith only [Real.pi_pos])
    have hcos : hopfLaxCos (dist (⟨H y.1, hyH⟩ : B) y) ^ 2 = (1 + ‖f y.1‖ ^ 2)⁻¹ := by
      rw [hopfLaxCos, hdist, min_eq_left ha_lt.le, cos_sq_norm_smoothArctan]
    have hfn : ‖f y.1‖ ^ 2 = (τ' * ‖gradV V y.1‖) ^ 2 / w y.1 ^ 2 := by
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hτ'_pos.le (hw_pos y.1 y.2).le),
        mul_pow, div_pow]
      ring
    have hwy : 0 < w y.1 := hw_pos y.1 y.2
    have h1_eq : 1 + (τ' * ‖gradV V y.1‖) ^ 2 / w y.1 ^ 2 =
        (w y.1 ^ 2 + (τ' * ‖gradV V y.1‖) ^ 2) / w y.1 ^ 2 := by
      rw [add_div, div_self (sq_pos_of_pos hwy).ne']
    have hval : uhat ⟨H y.1, hyH⟩ = w y.1 / (w y.1 ^ 2 + (τ' * ‖gradV V y.1‖) ^ 2) := by
      dsimp only [uhat]
      rw [hinv, hcos, hfn, h1_eq, inv_div, div_div, sq, mul_div_mul_right _ _ hwy.ne']
    exact ⟨hval, by rw [hval]; positivity⟩
  have huhat_pos : ∀ x : B, 0 < uhat x := fun x ↦ by
    have h1 : x = ⟨H (H_inv x).1, (hH_inv_eq x).symm ▸ x.2⟩ := Subtype.ext (hH_inv_eq x).symm
    rw [h1]; exact (huhat_at_Hy (H_inv x) ((hH_inv_eq x).symm ▸ x.2)).2
  have huhat_eq_Hy : ∀ y : B, ∀ hyH : H y.1 ∈ B,
      hopfLaxCos (dist (⟨H y.1, hyH⟩ : B) y) ^ 2 = uhat ⟨H y.1, hyH⟩ * w y.1 := fun y hyH ↦ by
    dsimp only [uhat]
    rw [hH_inv_left y hyH, div_mul_cancel₀ _ (hw_pos y.1 y.2).ne']
  have hjac_cap : ∀ y : B, ∀ hyH : H y.1 ∈ B,
      (1 - C_star * τ') * |(DH y.1 : E →ₗ[ℝ] E).det| * uhat ⟨H y.1, hyH⟩ ≤ w y.1 := by
    intro y hyH
    have hwy := hw_pos y.1 y.2
    have hwy_ge : 1 - C₂ * τ' ≤ w y.1 := (hw_bounds y.1 y.2).1
    have h1C₂_pos : 0 < 1 - C₂ * τ' := by linarith only [hC₂τ]
    have hu_eq := (huhat_at_Hy y hyH).1
    have hu_le : uhat ⟨H y.1, hyH⟩ ≤ 1 / w y.1 := by
      rw [hu_eq, div_le_div_iff₀ (by positivity) hwy]
      nlinarith only [sq_nonneg (τ' * ‖gradV V y.1‖)]
    have hprod_le : (1 - C_star * τ') * (1 + C₃ * τ') ≤ (1 - C₂ * τ') ^ 2 := by
      dsimp only [C_star]
      have hdiff : (1 - C₂ * τ') ^ 2 - (1 - (C₃ + 2 * C₂) * τ') * (1 + C₃ * τ') =
          (C₂ ^ 2 + (C₃ + 2 * C₂) * C₃) * τ' ^ 2 := by ring
      have hnn : 0 ≤ (C₂ ^ 2 + (C₃ + 2 * C₂) * C₃) * τ' ^ 2 := by positivity
      linarith only [hdiff, hnn]
    have hprod_w : (1 - C_star * τ') * |(DH y.1 : E →ₗ[ℝ] E).det| ≤ w y.1 ^ 2 := by
      have h1 : (1 - C_star * τ') * |(DH y.1 : E →ₗ[ℝ] E).det| ≤
          (1 - C_star * τ') * (1 + C₃ * τ') :=
        mul_le_mul_of_nonneg_left (hdet_le y.1 y.2) (by linarith only [hCsτ'])
      have h2 : (1 - C₂ * τ') ^ 2 ≤ w y.1 ^ 2 := by nlinarith only [h1C₂_pos, hwy_ge]
      linarith only [h1, hprod_le, h2]
    calc (1 - C_star * τ') * |(DH y.1 : E →ₗ[ℝ] E).det| * uhat ⟨H y.1, hyH⟩
        ≤ w y.1 ^ 2 * (1 / w y.1) :=
          mul_le_mul hprod_w hu_le (huhat_pos _).le (sq_nonneg _)
      _ = w y.1 := by rw [mul_one_div, sq, mul_div_cancel_right₀ _ hwy.ne']
  exact ⟨H, DH, H_inv, uhat, fun y hy ↦ ⟨hw_pos y hy, (hw_bounds y hy).2.2⟩,
    hH_diff, hH_inj, hH_cont_B, hH_inv_eq, hH_inv_left, huhat_cont, huhat_pos,
    huhat_le_prod, huhat_eq_Hy, hjac_cap⟩

end ClosedBallGeometry

section ShiftedUpperCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Part 4: Shared Geometric Shifted Auxiliary-Plan Upper Cap (`|Λ| ≤ L`, `M ≥ M₀ > 0`) -/

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem setLIntegral_comap_subtype_eq
    (m : Measure E) {B : Set E} (hB : MeasurableSet B)
    {A : Set B} (hA : MeasurableSet A) (g_B : B → ℝ≥0∞) (g_E : E → ℝ≥0∞)
    (hg : ∀ y : B, g_E y.1 = g_B y) :
    ∫⁻ x in A, g_B x ∂(m.comap (Subtype.val : B → E)) =
      ∫⁻ x in (Subtype.val : B → E) '' A, g_E x ∂m := by
  let A_E : Set E := (Subtype.val : B → E) '' A
  have he : MeasurableEmbedding (Subtype.val : B → E) := MeasurableEmbedding.subtype_coe hB
  have hA_E : MeasurableSet A_E := he.measurableSet_image.mpr hA
  have hA_sub : A_E ⊆ B := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hmap : (m.comap (Subtype.val : B → E)).map (Subtype.val : B → E) = m.restrict B :=
    map_comap_subtype_coe hB m
  have h1 : ∫⁻ x, A_E.indicator g_E x ∂(m.restrict B) =
      ∫⁻ x : B, A_E.indicator g_E x.1 ∂(m.comap (Subtype.val : B → E)) := by
    rw [← hmap]; exact he.lintegral_map (A_E.indicator g_E)
  have hlhs : ∫⁻ x, A_E.indicator g_E x ∂(m.restrict B) = ∫⁻ x in A_E, g_E x ∂m := by
    rw [← lintegral_indicator hB, Set.indicator_indicator, Set.inter_eq_right.mpr hA_sub,
      lintegral_indicator hA_E]
  have hrhs : ∫⁻ x : B, A_E.indicator g_E x.1 ∂(m.comap (Subtype.val : B → E)) =
      ∫⁻ x in A, g_B x ∂(m.comap (Subtype.val : B → E)) := by
    rw [← lintegral_indicator hA]
    congr 1; funext x
    by_cases hx : x ∈ A
    · have hxE : x.1 ∈ A_E := ⟨x, hx, rfl⟩
      rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hx, hg x]
    · have hxE : x.1 ∉ A_E := by
        rintro ⟨y, hy, hyx⟩; exact hx (Subtype.ext hyx ▸ hy)
      rw [Set.indicator_of_notMem hxE, Set.indicator_of_notMem hx]
  exact (hrhs.symm.trans h1.symm).trans hlhs

/-- `[on actual measures]` **Shared closed-ball shifted auxiliary-plan upper cap
(`E6.md` §3.2 & §4.4bis Step 4):**
on any closed ball `B := Metric.closedBall x₀ R` (`0 < R`) contained in an open set `U`
in a finite-dimensional real inner product space `E` with Haar reference `m`, given
`0 < q < 1`, `M₀ > 0`, `L ≥ 0`, and `V` `C²` on `U` with outward boundary normal
`∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)`, there exist uniform constants
`C_* ≥ 0` and `τ_* > 0` (with `C_* * τ_* ≤ 1 / 2`) such that for EVERY `0 < τ' ≤ τ_*`,
EVERY shift `|Λ| ≤ L`, EVERY cap level `M ≥ M₀`, EVERY `μ₀, μ₁ : FiniteMeasure B` with
`m_B ≪ μ₁`, and EVERY optimal ordinary LET plan `γ` between `μ₀` and `μ₁` satisfying
`(γ.snd.rnDeriv μ₁ y).toReal = 1 + 2 τ' (V y.1 - q (m_B.rnDeriv μ₁ y).toReal ^ (1 - q) - Λ)`
`μ₁`-a.e., the source bound `μ₀ ≤ (1 - C_* τ') M • m_B` implies the full-measure target bound
`μ₁ ≤ M • m_B` (in particular `μ₁ ≪ m_B` and `ρ₁ ≤ M` `m_B`-a.e.).

Specializes at `Λ = 0` (`L = 0`, `τ' = τ`) to `HKStepUpperCap` and at `Λ = Λ₁`
(`τ' = τ * shkSinc θ₁ ≤ τ`) to the spherical `SHKDensityHorizon`. -/
theorem confinedNegPowerEnergy_closedBall_shifted_upperCap
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q M₀ L : ℝ} {V : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM₀ : 0 < M₀) (hL : 0 ≤ L)
    (hV : ContDiffOn ℝ 2 V U)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)) :
    let B : Set E := Metric.closedBall x₀ R
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    ∃ C_star τ_star : ℝ, 0 ≤ C_star ∧ 0 < τ_star ∧ C_star * τ_star ≤ 1 / 2 ∧
      ∀ {τ' Λ M : ℝ} {μ₀ μ₁ : FiniteMeasure B}
        (γ : OrdinaryPlan μ₀ μ₁),
        0 < τ' → τ' ≤ τ_star → |Λ| ≤ L → M₀ ≤ M →
        m_B ≪ (μ₁ : Measure B) →
        (∀ η : OrdinaryPlan μ₀ μ₁, objective μ₀ μ₁ γ.1 ≤ objective μ₀ μ₁ η.1) →
        (∀ᵐ y ∂(μ₁ : Measure B),
          (γ.1.toMeasure.snd.rnDeriv (μ₁ : Measure B) y).toReal =
            1 + 2 * τ' * (V y.1 - q * (m_B.rnDeriv (μ₁ : Measure B) y).toReal ^ (1 - q) - Λ)) →
        (μ₀ : Measure B) ≤ ENNReal.ofReal ((1 - C_star * τ') * M) • m_B →
        (μ₁ : Measure B) ≤ ENNReal.ofReal M • m_B := by
  intro B m_B
  have hB_comp : IsCompact B := isCompact_closedBall x₀ R
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB_comp
  have : IsFiniteMeasure m_B := finiteMeasure_comap_compact m hB_comp
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hV_cont : ContinuousOn V B := hV.continuousOn.mono hBU
  obtain ⟨C_star, τ_star, hCs_nn, hτ_star_pos, hCsτ, hpkg⟩ :=
    closedBall_auxMap_package x₀ hR hU hBU hq0 hq1 hM₀ hL hV hV_out
  refine ⟨C_star, τ_star, hCs_nn, hτ_star_pos, hCsτ, ?_⟩
  intro τ' Λ M μ₀ μ₁ γ hτ'_pos hτ'_le hΛ_le hM_ge hm_ac hγ_min hEL_μ₁ hμ₀_le
  have : (γ.1 : Measure (B × B)).fst.HaveLebesgueDecomposition (μ₀ : Measure B) := by
    have : IsFiniteMeasure (γ.1 : Measure (B × B)).fst := Measure.isFiniteMeasure_map _ Prod.fst
    exact Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have : (γ.1 : Measure (B × B)).snd.HaveLebesgueDecomposition (μ₁ : Measure B) := by
    have : IsFiniteMeasure (γ.1 : Measure (B × B)).snd := Measure.isFiniteMeasure_map _ Prod.snd
    exact Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀ hM_ge
  have hCsτ' : C_star * τ' ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hτ'_le hCs_nn).trans hCsτ
  let w : E → ℝ := fun y ↦ 1 + 2 * τ' * (V y - q * M ^ (q - 1) - Λ)
  obtain ⟨H, DH, H_inv, uhat, hw_bnd, hH_diff, hH_inj, hH_cont_B, hH_inv_eq, _hH_inv_left,
      huhat_cont, huhat_pos, huhat_le_prod, huhat_eq_Hy, hjac_cap⟩ :=
    hpkg hτ'_pos hτ'_le hΛ_le hM_ge
  have hw_pos : ∀ y ∈ B, 0 < w y := fun y hy ↦ (hw_bnd y hy).1
  -- LET optimizer contact sets and `ℝ≥0∞` marginal comparison
  obtain ⟨A₀, A₁, hA₀, hA₁, hprod, hγ_ae⟩ := exists_optimal_density_sets γ hγ_min
  let μ₀M : Measure B := (μ₀ : Measure B)
  let μ₁M : Measure B := (μ₁ : Measure B)
  let u : B → ℝ := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ₀M x).toReal
  let v : B → ℝ := fun y ↦ (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal
  let d : B → ℝ := fun y ↦ (m_B.rnDeriv μ₁M y).toReal
  have hu_meas : Measurable u := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hv_meas : Measurable v := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hwB_meas : Measurable (fun y : B ↦ w y.1) :=
    (continuous_const.add (continuous_const.mul
      (((continuousOn_iff_continuous_domRestrict.mp hV_cont).sub continuous_const).sub
        continuous_const))).measurable
  let A_lt : Set B := {x | x ∈ A₀ ∧ u x < uhat x}
  let B_gt : Set B := {y | y ∈ A₁ ∧ w y.1 < v y}
  have hAlt_meas : MeasurableSet A_lt :=
    hA₀.measurableSet.inter (measurableSet_lt hu_meas huhat_cont.measurable)
  have hBgt_meas : MeasurableSet B_gt :=
    hA₁.measurableSet.inter (measurableSet_lt hwB_meas hv_meas)
  -- Step A: `γ (A_ltᶜ ×ˢ B_gt) = 0`, hence `γ.snd B_gt ≤ γ.fst A_lt`
  have htrap : γ.1.toMeasure (A_ltᶜ ×ˢ B_gt) = 0 := by
    have hae : ∀ᵐ z ∂γ.1.toMeasure, z ∉ A_ltᶜ ×ˢ B_gt := by
      filter_upwards [hγ_ae] with z ⟨hxA₀, hyA₁, hprod_eq⟩ ⟨hx_notA, hyB⟩
      have hprod_real : u z.1 * v z.2 = hopfLaxCos (dist z.1 z.2) ^ 2 := by
        have hto := congrArg ENNReal.toReal hprod_eq
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hto
      have hle : u z.1 * v z.2 ≤ uhat z.1 * w z.2.1 :=
        hprod_real.le.trans (huhat_le_prod z.1 z.2)
      have hux_lt : u z.1 < uhat z.1 := by
        by_contra hge; push Not at hge
        have h1 : uhat z.1 * w z.2.1 < uhat z.1 * v z.2 :=
          mul_lt_mul_of_pos_left hyB.2 (huhat_pos z.1)
        have h2 : uhat z.1 * v z.2 ≤ u z.1 * v z.2 :=
          mul_le_mul_of_nonneg_right hge (lt_trans (hw_pos z.2.1 z.2.2) hyB.2).le
        linarith
      exact hx_notA ⟨hxA₀, hux_lt⟩
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hae
  have hγ_le : γ.1.toMeasure.snd B_gt ≤ γ.1.toMeasure.fst A_lt := by
    rw [Measure.snd_apply hBgt_meas, Measure.fst_apply hAlt_meas]
    have hpre1 : Prod.snd ⁻¹' B_gt = (A_lt ×ˢ B_gt) ∪ (A_ltᶜ ×ˢ B_gt) := by
      ext ⟨x, y⟩; simp; tauto
    have hpre2 : A_lt ×ˢ B_gt ⊆ Prod.fst ⁻¹' A_lt := fun _ h ↦ h.1
    rw [hpre1]
    calc γ.1.toMeasure ((A_lt ×ˢ B_gt) ∪ (A_ltᶜ ×ˢ B_gt))
        ≤ γ.1.toMeasure (A_lt ×ˢ B_gt) + γ.1.toMeasure (A_ltᶜ ×ˢ B_gt) := measure_union_le _ _
      _ = γ.1.toMeasure (A_lt ×ˢ B_gt) := by rw [htrap, add_zero]
      _ ≤ γ.1.toMeasure (Prod.fst ⁻¹' A_lt) := measure_mono hpre2
  -- Step B: `γ.fst A_lt ≤ ENNReal.ofReal ((1 - C_star * τ') * M) * ∫⁻ x in A_lt, ofReal (uhat x) ∂m_B`
  have hstepB : γ.1.toMeasure.fst A_lt ≤
      ENNReal.ofReal ((1 - C_star * τ') * M) * ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂m_B := by
    rw [← Measure.setLIntegral_rnDeriv γ.2.1]
    have h1 : ∫⁻ x in A_lt, γ.1.toMeasure.fst.rnDeriv μ₀M x ∂μ₀M ≤
        ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂μ₀M := by
      refine setLIntegral_mono_ae' hAlt_meas ?_
      filter_upwards [Measure.rnDeriv_lt_top γ.1.toMeasure.fst μ₀M] with x hfin hxA
      rw [← ENNReal.ofReal_toReal hfin.ne]
      exact ENNReal.ofReal_le_ofReal hxA.2.le
    have h2 : ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂μ₀M ≤
        ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂(ENNReal.ofReal ((1 - C_star * τ') * M) • m_B) :=
      lintegral_mono' (Measure.restrict_mono le_rfl hμ₀_le) le_rfl
    have h3 : ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂(ENNReal.ofReal ((1 - C_star * τ') * M) • m_B) =
        ENNReal.ofReal ((1 - C_star * τ') * M) * ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂m_B := by
      rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    exact h1.trans (h2.trans_eq h3)
  -- Step C: Change of variables `x = H y` on `E` via `lintegral_image_eq_lintegral_abs_det_fderiv_mul`
  let A_E : Set E := (Subtype.val : B → E) '' A_lt
  let P_B : Set B := {y : B | ∃ hyH : H y.1 ∈ B, (⟨H y.1, hyH⟩ : B) ∈ A_lt}
  let P_E : Set E := (Subtype.val : B → E) '' P_B
  have hPB_eq : P_B = (fun y : B ↦ H y.1) ⁻¹' A_E := by
    ext y; constructor
    · rintro ⟨hyH, hmem⟩; exact ⟨⟨H y.1, hyH⟩, hmem, rfl⟩
    · rintro ⟨x, hxA, hxy⟩
      have hxy' : x.1 = H y.1 := hxy
      exact ⟨show H y.1 ∈ B from hxy' ▸ x.2, by convert hxA using 1; exact Subtype.ext hxy'.symm⟩
  have hAE_meas : MeasurableSet A_E := (MeasurableEmbedding.subtype_coe hB_meas).measurableSet_image.mpr hAlt_meas
  have hPB_meas : MeasurableSet P_B := hPB_eq ▸ hAE_meas.preimage hH_cont_B.measurable
  have hPE_meas : MeasurableSet P_E := (MeasurableEmbedding.subtype_coe hB_meas).measurableSet_image.mpr hPB_meas
  have hH_PE_eq : H '' P_E = A_E := by
    ext x; constructor
    · rintro ⟨_, ⟨y, ⟨hyH, hmem⟩, rfl⟩, rfl⟩
      exact ⟨⟨H y.1, hyH⟩, hmem, rfl⟩
    · rintro ⟨z, hzA, rfl⟩
      refine ⟨(H_inv z).1, ⟨H_inv z, ?_, rfl⟩, hH_inv_eq z⟩
      exact ⟨(hH_inv_eq z).symm ▸ z.2, by convert hzA using 1; exact Subtype.ext (hH_inv_eq z)⟩
  have hPE_sub_B : P_E ⊆ B := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hPB_sub_Bgt : P_B ∩ A₁ ⊆ B_gt := by
    rintro y ⟨⟨hyH, hyAlt⟩, hyA₁⟩
    refine ⟨hyA₁, ?_⟩
    let x : B := ⟨H y.1, hyH⟩
    have hprod_le := hprod x hyAlt.1 y hyA₁
    have hux_fin : γ.1.toMeasure.fst.rnDeriv μ₀M x ≠ ⊤ := hA₀.finite x hyAlt.1
    have hvy_fin : γ.1.toMeasure.snd.rnDeriv μ₁M y ≠ ⊤ := hA₁.finite y hyA₁
    have hprod_real : hopfLaxCos (dist x y) ^ 2 ≤ u x * v y := by
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hux_fin hvy_fin) hprod_le
      rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul] at hto
    have haux_eq : hopfLaxCos (dist x y) ^ 2 = uhat x * w y.1 := huhat_eq_Hy y hyH
    have hux_lt : u x < uhat x := hyAlt.2
    have hux_nn : 0 ≤ u x := ENNReal.toReal_nonneg
    have hwy_pos := hw_pos y.1 y.2
    by_contra hle; push Not at hle
    have h1 : u x * v y ≤ u x * w y.1 := mul_le_mul_of_nonneg_left hle hux_nn
    have h2 : u x * w y.1 < uhat x * w y.1 := mul_lt_mul_of_pos_right hux_lt hwy_pos
    linarith
  let _ : DecidablePred (· ∈ B) := Classical.decPred _
  let uhat_E : E → ℝ≥0∞ := fun x ↦ if hx : x ∈ B then ENNReal.ofReal (uhat ⟨x, hx⟩) else 0
  have hstepC : ENNReal.ofReal ((1 - C_star * τ') * M) * ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂m_B ≤
      ∫⁻ y in B_gt, ENNReal.ofReal (M * w y.1) ∂m_B := by
    have hconv1 : ∫⁻ x in A_lt, ENNReal.ofReal (uhat x) ∂m_B = ∫⁻ x in A_E, uhat_E x ∂m :=
      setLIntegral_comap_subtype_eq m hB_meas hAlt_meas _ uhat_E
        (fun y ↦ by simp only [uhat_E, y.2, ↓reduceDIte, Subtype.coe_eta])
    rw [hconv1, ← hH_PE_eq,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul m hPE_meas
        (fun y hy ↦ (hH_diff y (hPE_sub_B hy)).hasFDerivWithinAt)
        (hH_inj.mono hPE_sub_B) uhat_E,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt : ∫⁻ y in P_E,
        ENNReal.ofReal ((1 - C_star * τ') * M) * (ENNReal.ofReal |(DH y : E →ₗ[ℝ] E).det| * uhat_E (H y)) ∂m ≤
        ∫⁻ y in P_E, ENNReal.ofReal (M * w y) ∂m := by
      refine setLIntegral_mono_ae' hPE_meas (ae_of_all _ fun y hyPE ↦ ?_)
      rcases hyPE with ⟨yb, ⟨hyH, _⟩, rfl⟩
      have huE : uhat_E (H yb.1) = ENNReal.ofReal (uhat ⟨H yb.1, hyH⟩) := by
        simp only [uhat_E, hyH, ↓reduceDIte]
      rw [huE, ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (by linarith only [hCsτ']) hM_pos.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcap := hjac_cap yb hyH
      have hmul := mul_le_mul_of_nonneg_left hcap hM_pos.le
      linarith only [hmul]
    have hconv2 : ∫⁻ y in P_E, ENNReal.ofReal (M * w y) ∂m =
        ∫⁻ y in P_B, ENNReal.ofReal (M * w y.1) ∂m_B :=
      (setLIntegral_comap_subtype_eq m hB_meas hPB_meas _ (fun y ↦ ENNReal.ofReal (M * w y))
        (fun _ ↦ rfl)).symm
    have hm_A1c : m_B A₁ᶜ = 0 := hm_ac hA₁.conull
    have hPB_Bgt : ∫⁻ y in P_B, ENNReal.ofReal (M * w y.1) ∂m_B ≤
        ∫⁻ y in B_gt, ENNReal.ofReal (M * w y.1) ∂m_B := by
      have hsub_ae : P_B ≤ᵐ[m_B] B_gt := by
        filter_upwards [mem_ae_iff.mpr hm_A1c] with y hyA₁ hyP
        exact hPB_sub_Bgt ⟨hyP, hyA₁⟩
      exact lintegral_mono' (Measure.restrict_mono_ae hsub_ae) le_rfl
    exact hpt.trans (hconv2.le.trans hPB_Bgt)
  -- Step D: Combine `∫⁻_{B_gt} v dμ₁ ≤ ∫⁻_{B_gt} M * w * d dμ₁` to prove `μ₁ B_gt = 0`
  have hmain_lint : ∫⁻ y in B_gt, γ.1.toMeasure.snd.rnDeriv μ₁M y ∂μ₁M ≤
      ∫⁻ y in B_gt, m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) ∂μ₁M := by
    have hlhs : ∫⁻ y in B_gt, γ.1.toMeasure.snd.rnDeriv μ₁M y ∂μ₁M = γ.1.toMeasure.snd B_gt :=
      Measure.setLIntegral_rnDeriv γ.2.2 _
    have hrhs : ∫⁻ y in B_gt, ENNReal.ofReal (M * w y.1) ∂m_B =
        ∫⁻ y in B_gt, m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) ∂μ₁M := by
      have hm_eq : m_B = μ₁M.withDensity (m_B.rnDeriv μ₁M) := (Measure.withDensity_rnDeriv_eq m_B μ₁M hm_ac).symm
      conv_lhs => rw [hm_eq]
      rw [restrict_withDensity hBgt_meas,
        lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv _ _).aemeasurable
          (hwB_meas.const_mul M).ennreal_ofReal.aemeasurable]
      rfl
    rw [hlhs, ← hrhs]
    exact hγ_le.trans (hstepB.trans hstepC)
  have hμ₁_Bgt : μ₁M B_gt = 0 := by
    have hfin_rhs : ∫⁻ y in B_gt, m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) ∂μ₁M < ⊤ := by
      have hm_eq : m_B = μ₁M.withDensity (m_B.rnDeriv μ₁M) := (Measure.withDensity_rnDeriv_eq m_B μ₁M hm_ac).symm
      have hrhs : ∫⁻ y in B_gt, m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) ∂μ₁M =
          ∫⁻ y in B_gt, ENNReal.ofReal (M * w y.1) ∂m_B := by
        conv_rhs => rw [hm_eq]
        rw [restrict_withDensity hBgt_meas,
          lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv _ _).aemeasurable
            (hwB_meas.const_mul M).ennreal_ofReal.aemeasurable]
        rfl
      rw [hrhs]
      calc ∫⁻ y in B_gt, ENNReal.ofReal (M * w y.1) ∂m_B
          ≤ ∫⁻ _ in B_gt, ENNReal.ofReal (M * 2) ∂m_B :=
            setLIntegral_mono_ae' hBgt_meas (ae_of_all _ fun y _ ↦
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw_bnd y.1 y.2).2 hM_pos.le))
        _ = ENNReal.ofReal (M * 2) * m_B B_gt := setLIntegral_const _ _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hfin_lhs : ∫⁻ y in B_gt, γ.1.toMeasure.snd.rnDeriv μ₁M y ∂μ₁M < ⊤ :=
      lt_of_le_of_lt hmain_lint hfin_rhs
    have hstrict_ae : ∀ᵐ y ∂μ₁M.restrict B_gt,
        m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) < γ.1.toMeasure.snd.rnDeriv μ₁M y := by
      refine (ae_restrict_iff' hBgt_meas).mpr ?_
      filter_upwards [hEL_μ₁, Measure.rnDeriv_lt_top m_B μ₁M,
        Measure.rnDeriv_lt_top γ.1.toMeasure.snd μ₁M] with y hEL hd_lt hv_lt hyB
      have hwy_pos : 0 < w y.1 := hw_pos y.1 y.2
      have hvy_gt : w y.1 < v y := hyB.2
      have hdpow_lt : d y ^ (1 - q) < M ^ (q - 1) := by
        have h : 1 + 2 * τ' * (V y.1 - q * M ^ (q - 1) - Λ) <
            1 + 2 * τ' * (V y.1 - q * d y ^ (1 - q) - Λ) := by
          simpa only [v, d, w, μ₁M, hEL] using hvy_gt
        have hpos : 0 < 2 * τ' * q := by positivity
        nlinarith only [h, hpos]
      have hd_lt_inv : d y < M⁻¹ := by
        have hMinv : M ^ (q - 1) = (M⁻¹) ^ (1 - q) := by
          rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]; congr 1; ring
        rw [hMinv] at hdpow_lt
        have h := Real.rpow_lt_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hdpow_lt
          (by positivity : 0 < 1 / (1 - q))
        rwa [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul (inv_nonneg.mpr hM_pos.le),
          mul_one_div_cancel h1q_pos.ne', Real.rpow_one, Real.rpow_one] at h
      have hMd_lt1 : M * d y < 1 := by
        have h := mul_lt_mul_of_pos_left hd_lt_inv hM_pos
        rwa [mul_inv_cancel₀ hM_pos.ne'] at h
      have hreal_lt : d y * (M * w y.1) < v y := by
        have h1 : d y * (M * w y.1) = (M * d y) * w y.1 := by ring
        rw [h1]
        nlinarith [hwy_pos, hvy_gt, hMd_lt1]
      rw [← ENNReal.ofReal_toReal hd_lt.ne, ← ENNReal.ofReal_toReal hv_lt.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_lt_ofReal_iff (hwy_pos.trans hvy_gt) |>.mpr hreal_lt
    let f1 : B → ℝ := fun y ↦ (m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1)).toReal
    let f2 : B → ℝ := fun y ↦ (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal
    have hf1_int : IntegrableOn f1 B_gt μ₁M :=
      integrable_toReal_of_lintegral_ne_top
        ((Measure.measurable_rnDeriv _ _).mul (hwB_meas.const_mul M).ennreal_ofReal).aemeasurable
        hfin_rhs.ne
    have hf2_int : IntegrableOn f2 B_gt μ₁M :=
      integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable hfin_lhs.ne
    have hf_lt : ∀ᵐ y ∂μ₁M.restrict B_gt, f1 y < f2 y := by
      filter_upwards [hstrict_ae, ae_restrict_of_ae (Measure.rnDeriv_lt_top γ.1.toMeasure.snd μ₁M)]
        with y hlt hv_lt
      exact (ENNReal.toReal_lt_toReal (lt_trans hlt hv_lt).ne hv_lt.ne).mpr hlt
    have hint_le : ∫ y in B_gt, (f2 y - f1 y) ∂μ₁M ≤ 0 := by
      have h1 : (∫⁻ y in B_gt, γ.1.toMeasure.snd.rnDeriv μ₁M y ∂μ₁M).toReal = ∫ y in B_gt, f2 y ∂μ₁M :=
        (integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
          (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))).symm
      have h2 : (∫⁻ y in B_gt, m_B.rnDeriv μ₁M y * ENNReal.ofReal (M * w y.1) ∂μ₁M).toReal =
          ∫ y in B_gt, f1 y ∂μ₁M :=
        (integral_toReal
          ((Measure.measurable_rnDeriv _ _).mul (hwB_meas.const_mul M).ennreal_ofReal).aemeasurable
          (ae_restrict_of_ae ((Measure.rnDeriv_lt_top m_B μ₁M).mono fun y hy ↦
            ENNReal.mul_lt_top hy ENNReal.ofReal_lt_top))).symm
      have hto := ENNReal.toReal_mono hfin_rhs.ne hmain_lint
      rw [h1, h2] at hto
      rw [integral_sub hf2_int hf1_int]; linarith
    have hdiff_nn : 0 ≤ᵐ[μ₁M.restrict B_gt] fun y ↦ f2 y - f1 y :=
      hf_lt.mono fun _ h ↦ sub_nonneg.mpr h.le
    have hint_eq0 : ∫ y in B_gt, (f2 y - f1 y) ∂μ₁M = 0 :=
      le_antisymm hint_le (integral_nonneg_of_ae hdiff_nn)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hf2_int.sub hf1_int)).mp hint_eq0
    have hfalse : ∀ᵐ y ∂μ₁M.restrict B_gt, False := by
      filter_upwards [hf_lt, hae0] with y hlt heq
      change f2 y - f1 y = 0 at heq; linarith
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
  -- Step E: `μ₁M B_gt = 0` gives `M⁻¹ ≤ m_B.rnDeriv μ₁M` `μ₁M`-a.e., hence `μ₁M ≤ ofReal M • m_B`
  have hd_ge_ae : ∀ᵐ y ∂μ₁M, ENNReal.ofReal M⁻¹ ≤ m_B.rnDeriv μ₁M y := by
    filter_upwards [hEL_μ₁, mem_ae_iff.mpr hA₁.conull, compl_mem_ae_iff.mpr hμ₁_Bgt,
      Measure.rnDeriv_lt_top m_B μ₁M] with y hEL hyA₁ hyNotB hd_lt
    have hv_le : v y ≤ w y.1 := by
      by_contra hgt; push Not at hgt; exact hyNotB ⟨hyA₁, hgt⟩
    have hdpow_ge : M ^ (q - 1) ≤ d y ^ (1 - q) := by
      have h : 1 + 2 * τ' * (V y.1 - q * d y ^ (1 - q) - Λ) ≤
          1 + 2 * τ' * (V y.1 - q * M ^ (q - 1) - Λ) := by
        simpa only [v, d, w, μ₁M, hEL] using hv_le
      have hpos : 0 < 2 * τ' * q := by positivity
      nlinarith only [h, hpos]
    have hd_ge : M⁻¹ ≤ d y := by
      have hMinv : M ^ (q - 1) = (M⁻¹) ^ (1 - q) := by
        rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]; congr 1; ring
      rw [hMinv] at hdpow_ge
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hM_pos.le) _) hdpow_ge
        (by positivity : 0 ≤ 1 / (1 - q))
      rwa [← Real.rpow_mul (inv_nonneg.mpr hM_pos.le), ← Real.rpow_mul ENNReal.toReal_nonneg,
        mul_one_div_cancel h1q_pos.ne', Real.rpow_one, Real.rpow_one] at h
    rw [← ENNReal.ofReal_toReal hd_lt.ne]
    exact ENNReal.ofReal_le_ofReal hd_ge
  refine Measure.le_iff.mpr fun T hTm ↦ ?_
  have hm_eq : m_B = μ₁M.withDensity (m_B.rnDeriv μ₁M) :=
    (Measure.withDensity_rnDeriv_eq m_B μ₁M hm_ac).symm
  have hlow : ENNReal.ofReal M⁻¹ * μ₁M T ≤ m_B T := by
    rw [hm_eq, withDensity_apply _ hTm]
    calc ENNReal.ofReal M⁻¹ * μ₁M T
        = ∫⁻ _ in T, ENNReal.ofReal M⁻¹ ∂μ₁M := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in T, m_B.rnDeriv μ₁M y ∂μ₁M :=
          setLIntegral_mono_ae' hTm (hd_ge_ae.mono fun _ h _ ↦ h)
  have hmul := mul_le_mul_right hlow (ENNReal.ofReal M)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hM_pos.le, mul_inv_cancel₀ hM_pos.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `[pointwise]` Outward radial derivative `0 ≤ fderiv ℝ V x x` for the smooth power potential
`V(x) = α + β (1 + ‖x‖²)^{p/2}` (`0 ≤ β`, `0 ≤ p`) at every `x : E`. -/
theorem smoothPowerPotential_outward_normal {α β p : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ p) (x : E) :
    0 ≤ fderiv ℝ (fun y : E ↦ α + β * (1 + ‖y‖ ^ 2) ^ (p / 2)) x x := by
  have hfd : HasFDerivAt (fun y : E ↦ α + β * (1 + ‖y‖ ^ 2) ^ (p / 2))
      ((β * p * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1)) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (p / 2)) ((p / 2) * (1 + ‖x‖ ^ 2) ^ (p / 2 - 1))
        (1 + ‖x‖ ^ 2) := by
      have h := Real.hasDerivAt_rpow_const (x := 1 + ‖x‖ ^ 2) (p := p / 2) (Or.inl (by positivity))
      simpa only [mul_one] using h
    have hcomp := ((hrpow.comp_hasFDerivAt x h1).const_mul β).const_add α
    change HasFDerivAt (fun y : E ↦ α + β * (1 + ‖y‖ ^ 2) ^ (p / 2)) _ x at hcomp
    convert hcomp using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hfd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  positivity

end ShiftedUpperCap

end EVIPaper.E6
