module

public import CurvatureSign.GraphCones.ConeSpace
public import CurvatureSign.GraphCones.EquilateralRealization
public import CurvatureSign.GraphCones.Subdivision
public import CurvatureSign.Metric.StepCredits
public import EVIPaper.Found.G.PhysicalConeRadialLaw

/-!
# Model tripod chords, local geodesic uniqueness, and AGS transfer on graph cones

Builds the shared geometric engine for the three link joint-comparison results in
Section `s:link`:
1. Shifted energy `ψ = φ - (λ/2) r²` via the exact radial-square identity `radius_sq_on_segment`.
2. Exact CAT(0) squared-distance inequality on a tripod cone `C(Tripod(s_*, θ_x, θ_w))` in both
   the planar-sector regime (`θ_x + θ_w < π`) and the apex-crossing regime (`θ_x + θ_w ≥ π`).
3. Short-geodesic uniqueness on any `FiniteMetricLink Γ` and on `PhysicalCone Γ` away from `apex`.
4. Longest-common-prefix local isometry `ρ : [-θ_x, θ_w] → Γ` for any two geodesics from a common
   basepoint in `FiniteMetricLink Γ`.
5. Global convexity from local convexity on `[0, 1]`, and transfer from shifted-energy convexity
   along a model chord to `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Topology Filter EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone
open MetricFlows

/-! ### Section 1: Shifted energy `φ - (λ/2) r²` -/

section ShiftedEnergy

variable {Γ : Type*}

/-- Shifted energy `ψ(y) = φ(y) - (λ/2) radius(y)²`. -/
noncomputable def shiftEnergy (φ : PhysicalCone Γ → EReal) (lam : ℝ) (y : PhysicalCone Γ) : EReal :=
  φ y + ((-(lam / 2 * radius y ^ 2) : ℝ) : EReal)

theorem shiftEnergy_neverBot {φ : PhysicalCone Γ → EReal} (hbot : NeverBot φ) (lam : ℝ) :
    NeverBot (shiftEnergy φ lam) := fun y ↦
  EReal.add_ne_bot_iff.mpr ⟨hbot y, EReal.coe_ne_bot _⟩

theorem shiftEnergy_mem_dom {φ : PhysicalCone Γ → EReal} {lam : ℝ} {y : PhysicalCone Γ} :
    y ∈ dom (shiftEnergy φ lam) ↔ y ∈ dom φ := by
  simp only [mem_dom, shiftEnergy, add_coe_lt_top_iff]

theorem shiftEnergy_toReal {φ : PhysicalCone Γ → EReal} (hbot : NeverBot φ) {lam : ℝ}
    {y : PhysicalCone Γ} (hy : y ∈ dom φ) :
    (shiftEnergy φ lam y).toReal = (φ y).toReal - lam / 2 * radius y ^ 2 := by
  have h1 : φ y = ((φ y).toReal : EReal) := (EReal.coe_toReal hy.ne (hbot y)).symm
  unfold shiftEnergy
  conv_lhs => rw [h1]
  rw [← EReal.coe_add, EReal.toReal_coe]
  ring

variable [MetricSpace Γ]

theorem shiftEnergy_lsc {φ : PhysicalCone Γ → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (lam : ℝ) :
    LowerSemicontinuous (shiftEnergy φ lam) := by
  intro y₀ c hc
  have hcont : Continuous (fun y : PhysicalCone Γ ↦ lam / 2 * radius y ^ 2) := by
    have hr : Continuous (radius : PhysicalCone Γ → ℝ) := lipschitzWith_radius.continuous
    fun_prop
  set r₀ := lam / 2 * radius y₀ ^ 2
  cases c with
  | bot =>
    exact Filter.Eventually.of_forall fun y ↦
      lt_of_le_of_ne bot_le (shiftEnergy_neverBot hbot lam y).symm
  | top =>
    exact (not_top_lt hc).elim
  | coe a =>
    have hlt : ((a + r₀ : ℝ) : EReal) < φ y₀ := by
      cases hφ : φ y₀ with
      | bot => exact (hbot y₀ hφ).elim
      | top => exact EReal.coe_lt_top _
      | coe b =>
        simp only [shiftEnergy, hφ, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc ⊢
        dsimp only [r₀]
        linarith only [hc]
    obtain ⟨b, hb1, hb2⟩ : ∃ b : ℝ, a + r₀ < b ∧ (b : EReal) < φ y₀ := by
      cases hφ : φ y₀ with
      | bot => exact (hbot y₀ hφ).elim
      | top => exact ⟨a + r₀ + 1, by linarith, EReal.coe_lt_top _⟩
      | coe v =>
        rw [hφ, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(a + r₀ + v) / 2, by linarith, by rw [EReal.coe_lt_coe_iff]; linarith⟩
    have h1 : ∀ᶠ y in 𝓝 y₀, (b : EReal) < φ y := hlsc y₀ b hb2
    have h2 : ∀ᶠ y in 𝓝 y₀, lam / 2 * radius y ^ 2 < b - a :=
      hcont.continuousAt.eventually (Iio_mem_nhds (by dsimp only [r₀] at hb1; linarith only [hb1]))
    filter_upwards [h1, h2] with y hy1 hy2
    cases hφy : φ y with
    | bot => exact (hbot y hφy).elim
    | top =>
      rw [shiftEnergy, hφy, EReal.top_add_coe]
      exact EReal.coe_lt_top _
    | coe v =>
      rw [hφy, EReal.coe_lt_coe_iff] at hy1
      simp only [shiftEnergy, hφy, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith only [hy1, hy2]

/-- Shifting `φ` by `-(λ/2) r²` turns weak geodesic `λ`-convexity into weak geodesic `0`-convexity. -/
theorem shiftEnergy_msConvex {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hconv : MSConvex φ lam) :
    MSConvex (shiftEnergy φ lam) 0 := by
  intro x hx y hy
  obtain ⟨γ, hγ, hcv⟩ := hconv x (shiftEnergy_mem_dom.mp hx) y (shiftEnergy_mem_dom.mp hy)
  refine ⟨γ, hγ, fun hx' hy' t ht ↦ ?_⟩
  have hx0 : γ 0 ∈ dom φ := shiftEnergy_mem_dom.mp hx'
  have hy1 : γ 1 ∈ dom φ := shiftEnergy_mem_dom.mp hy'
  have hφ := hcv hx0 hy1 t ht
  have hrad := radius_sq_on_segment hγ.1 ht
  have hγt_lt : φ (γ t) < ⊤ := lt_of_le_of_lt hφ (EReal.coe_lt_top _)
  rw [← EReal.coe_toReal hγt_lt.ne (hbot (γ t)), EReal.coe_le_coe_iff] at hφ
  rw [← EReal.coe_toReal (shiftEnergy_mem_dom.mpr hγt_lt).ne (shiftEnergy_neverBot hbot lam (γ t)),
    EReal.coe_le_coe_iff, shiftEnergy_toReal hbot hγt_lt,
    shiftEnergy_toReal hbot hx0, shiftEnergy_toReal hbot hy1]
  rw [hrad]
  simp only [zero_div, zero_mul, sub_zero]
  nlinarith

end ShiftedEnergy

/-! ### Section 2: Model Tripod CAT(0) inequalities -/

section ModelCAT0

/-- The cross term `-r_a * ‖z‖ * cos (min π (s_* + |z.arg|))` in the squared distance from
an anchor `(r_a, leg₀(s_*))` on the stem of a tripod to a point `z` in the planar sector. -/
noncomputable def modelCross (r_a s_star : ℝ) (z : ℂ) : ℝ :=
  -r_a * ‖z‖ * cos (min π (s_star + |z.arg|))

private theorem modelCross_ge_linear {r_a s_star : ℝ} (hra : 0 ≤ r_a) (hs0 : 0 ≤ s_star)
    (z : ℂ) {ψ : ℝ} (hψ_lo : π - s_star ≤ |ψ|) (hψ_hi : |ψ| ≤ π) :
    r_a * (z.re * cos ψ + z.im * sin ψ) ≤ modelCross r_a s_star z := by
  by_cases hz : z = 0
  · subst hz
    simp [modelCross]
  have hlin : z.re * cos ψ + z.im * sin ψ = ‖z‖ * cos (z.arg - ψ) := by
    have hre : z.re = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have him : z.im = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
    rw [hre, him, cos_sub]
    ring
  rw [hlin, modelCross]
  have hnorm : 0 ≤ r_a * ‖z‖ := mul_nonneg hra (norm_nonneg z)
  have hmul : r_a * (‖z‖ * cos (z.arg - ψ)) = (r_a * ‖z‖) * cos (z.arg - ψ) := by ring
  have hmul2 : -r_a * ‖z‖ * cos (min π (s_star + |z.arg|)) =
      (r_a * ‖z‖) * (-cos (min π (s_star + |z.arg|))) := by ring
  rw [hmul, hmul2]
  apply mul_le_mul_of_nonneg_left _ hnorm
  by_cases hbig : π ≤ s_star + |z.arg|
  · rw [min_eq_left hbig, cos_pi, neg_neg]
    exact cos_le_one _
  · push Not at hbig
    rw [min_eq_right hbig.le, ← cos_pi_sub]
    set u₀ := π - s_star - |z.arg|
    have hu₀_pos : 0 < u₀ := by dsimp [u₀]; linarith only [hbig]
    have hu₀_le : u₀ ≤ π := by dsimp [u₀]; linarith only [hs0, abs_nonneg z.arg]
    have harg_le : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    have hkey : cos (z.arg - ψ) ≤ cos u₀ := by
      -- Reduce to the wrapped angle `α ∈ [0, π]` with `cos α = cos (z.arg - ψ)` and `u₀ ≤ α`
      have hdiff_le : |z.arg - ψ| ≤ 2 * π := by
        calc |z.arg - ψ| ≤ |z.arg| + |ψ| := abs_sub _ _
          _ ≤ π + π := add_le_add harg_le hψ_hi
          _ = 2 * π := by ring
      by_cases hleπ : |z.arg - ψ| ≤ π
      · rw [← cos_abs (z.arg - ψ)]
        apply cos_le_cos_of_nonneg_of_le_pi hu₀_pos.le hleπ
        have htri : |ψ| - |z.arg| ≤ |z.arg - ψ| := by
          have := abs_sub_abs_le_abs_sub ψ z.arg
          rwa [abs_sub_comm] at this
        dsimp [u₀]
        linarith only [hψ_lo, htri]
      · push Not at hleπ
        have hwrap : cos (z.arg - ψ) = cos (2 * π - |z.arg - ψ|) := by
          rw [← cos_abs (z.arg - ψ), cos_two_pi_sub]
        rw [hwrap]
        have hwa_nn : 0 ≤ 2 * π - |z.arg - ψ| := by linarith only [hdiff_le]
        have hwa_le : 2 * π - |z.arg - ψ| ≤ π := by linarith only [hleπ]
        apply cos_le_cos_of_nonneg_of_le_pi hu₀_pos.le hwa_le
        have htri : |z.arg - ψ| ≤ |z.arg| + |ψ| := abs_sub _ _
        dsimp [u₀]
        linarith only [htri, hψ_hi, hs0]
    have hu₀_eq : π - (s_star + |z.arg|) = u₀ := by dsimp [u₀]; ring
    rwa [hu₀_eq]

private theorem modelCross_exists_support {r_a s_star : ℝ} (hs0 : 0 ≤ s_star) (hsπ : s_star ≤ π)
    (z : ℂ) :
    ∃ ψ : ℝ, π - s_star ≤ |ψ| ∧ |ψ| ≤ π ∧
      r_a * (z.re * cos ψ + z.im * sin ψ) = modelCross r_a s_star z := by
  by_cases hz : z = 0
  · refine ⟨π, by rw [abs_of_pos pi_pos]; linarith only [hs0], by rw [abs_of_pos pi_pos], ?_⟩
    subst hz; simp [modelCross]
  have hlin (ψ : ℝ) : z.re * cos ψ + z.im * sin ψ = ‖z‖ * cos (z.arg - ψ) := by
    have hre : z.re = ‖z‖ * cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have him : z.im = ‖z‖ * sin z.arg := (Complex.norm_mul_sin_arg z).symm
    rw [hre, him, cos_sub]; ring
  have harg_le : |z.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  by_cases hbig : π ≤ s_star + |z.arg|
  · refine ⟨z.arg, by linarith only [hbig], harg_le, ?_⟩
    rw [hlin, sub_self, cos_zero, mul_one, modelCross, min_eq_left hbig, cos_pi]
    ring
  · push Not at hbig
    by_cases hpos : 0 ≤ z.arg
    · refine ⟨π - s_star, by rw [abs_of_nonneg (by linarith only [hsπ])],
        by rw [abs_of_nonneg (by linarith only [hsπ])]; linarith only [hs0], ?_⟩
      rw [hlin, modelCross, min_eq_right hbig.le, abs_of_nonneg hpos]
      have hc : cos (z.arg - (π - s_star)) = -cos (s_star + z.arg) := by
        rw [show z.arg - (π - s_star) = (s_star + z.arg) - π by ring, cos_sub_pi]
      rw [hc]; ring
    · push Not at hpos
      refine ⟨-(π - s_star), by rw [abs_neg, abs_of_nonneg (by linarith only [hsπ])],
        by rw [abs_neg, abs_of_nonneg (by linarith only [hsπ])]; linarith only [hs0], ?_⟩
      rw [hlin, modelCross, min_eq_right hbig.le, abs_of_neg hpos]
      have hc : cos (z.arg - -(π - s_star)) = -cos (s_star + -z.arg) := by
        rw [show z.arg - -(π - s_star) = π - (s_star + -z.arg) by ring, cos_pi_sub]
      rw [hc]; ring

/-- `modelCross r_a s_*` is globally convex on `ℂ`. -/
theorem modelCross_convex {r_a s_star : ℝ} (hra : 0 ≤ r_a) (hs0 : 0 ≤ s_star)
    (z₀ z₁ : ℂ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    modelCross r_a s_star ((1 - t) • z₀ + t • z₁) ≤
      (1 - t) * modelCross r_a s_star z₀ + t * modelCross r_a s_star z₁ := by
  by_cases hsπ : s_star ≤ π
  · set z := (1 - t) • z₀ + t • z₁
    obtain ⟨ψ, hlo, hhi, heq⟩ := modelCross_exists_support hs0 hsπ z
    have h0 := modelCross_ge_linear hra hs0 z₀ hlo hhi
    have h1 := modelCross_ge_linear hra hs0 z₁ hlo hhi
    have hlin : r_a * (z.re * cos ψ + z.im * sin ψ) =
        (1 - t) * (r_a * (z₀.re * cos ψ + z₀.im * sin ψ)) +
          t * (r_a * (z₁.re * cos ψ + z₁.im * sin ψ)) := by
      simp only [z, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [← heq, hlin]
    nlinarith [ht.1, ht.2]
  · push Not at hsπ
    have hval (w : ℂ) : modelCross r_a s_star w = r_a * ‖w‖ := by
      unfold modelCross
      rw [min_eq_left (by linarith only [hsπ, abs_nonneg w.arg]), cos_pi]
      ring
    rw [hval, hval, hval]
    have htri : ‖(1 - t) • z₀ + t • z₁‖ ≤ (1 - t) * ‖z₀‖ + t * ‖z₁‖ := by
      calc ‖(1 - t) • z₀ + t • z₁‖
          ≤ ‖(1 - t) • z₀‖ + ‖t • z₁‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₀‖ + t * ‖z₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
    nlinarith [hra, htri]

/-- **Planar-sector CAT(0) inequality on the tripod cone:** for any anchor radius `r_a ≥ 0`,
stem length `s_* ≥ 0`, and planar endpoints `z₀, z₁ : ℂ`, the squared tripod-cone distance
satisfies the exact 1-convexity bound along `z(t) = (1 - t) • z₀ + t • z₁`. -/
theorem cone_model_cat0_sector {r_a s_star : ℝ} (hra : 0 ≤ r_a) (hs0 : 0 ≤ s_star)
    (z₀ z₁ : ℂ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(1 - t) • z₀ + t • z₁‖ ^ 2 + r_a ^ 2 +
        2 * modelCross r_a s_star ((1 - t) • z₀ + t • z₁) ≤
      (1 - t) * (‖z₀‖ ^ 2 + r_a ^ 2 + 2 * modelCross r_a s_star z₀) +
        t * (‖z₁‖ ^ 2 + r_a ^ 2 + 2 * modelCross r_a s_star z₁) -
        t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
  have hnorm_id : ‖(1 - t) • z₀ + t • z₁‖ ^ 2 =
      (1 - t) * ‖z₀‖ ^ 2 + t * ‖z₁‖ ^ 2 - t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hmc := modelCross_convex hra hs0 z₀ z₁ ht
  linarith only [hnorm_id, hmc]

/-- **Apex-crossing CAT(0) inequality on the tripod cone:** when `θ_x + θ_w ≥ π`, the radial
chord `x → apex → w` parametrized by `q(t) = (1 - t) * (-r_x) + t * r_w` satisfies the
exact CAT(0) squared-distance inequality with endpoint distance `r_x + r_w`. -/
theorem cone_model_cat0_apex {r_a r_x r_w s_star θ_x θ_w : ℝ}
    (hra : 0 ≤ r_a) (hrx : 0 ≤ r_x) (hrw : 0 ≤ r_w) (hs0 : 0 ≤ s_star)
    (hπ : π ≤ θ_x + θ_w) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let q := (1 - t) * (-r_x) + t * r_w
    let rad := |q|
    let ang := if q ≤ 0 then s_star + θ_x else s_star + θ_w
    rad ^ 2 + r_a ^ 2 - 2 * rad * r_a * cos (min π ang) ≤
      (1 - t) * (r_x ^ 2 + r_a ^ 2 - 2 * r_x * r_a * cos (min π (s_star + θ_x))) +
        t * (r_w ^ 2 + r_a ^ 2 - 2 * r_w * r_a * cos (min π (s_star + θ_w))) -
        t * (1 - t) * (r_x + r_w) ^ 2 := by
  intro q rad ang
  have hcos_sum : cos (min π (s_star + θ_x)) + cos (min π (s_star + θ_w)) ≤ 0 := by
    by_cases hx : π ≤ s_star + θ_x
    · rw [min_eq_left hx, cos_pi]
      linarith only [cos_le_one (min π (s_star + θ_w))]
    · by_cases hw : π ≤ s_star + θ_w
      · rw [min_eq_left hw, cos_pi]
        linarith only [cos_le_one (min π (s_star + θ_x))]
      · push Not at hx hw
        rw [min_eq_right hx.le, min_eq_right hw.le]
        have hle : π - (s_star + θ_x) ≤ s_star + θ_w := by linarith only [hπ, hs0]
        have h1 := cos_le_cos_of_nonneg_of_le_pi (by linarith only [hx]) hw.le hle
        rw [cos_pi_sub] at h1
        linarith only [h1]
  have hq_sq : rad ^ 2 = (1 - t) * r_x ^ 2 + t * r_w ^ 2 - t * (1 - t) * (r_x + r_w) ^ 2 := by
    simp only [rad, sq_abs, q]; ring
  have hcross : -rad * cos (min π ang) ≤
      (1 - t) * (-r_x * cos (min π (s_star + θ_x))) +
        t * (-r_w * cos (min π (s_star + θ_w))) := by
    by_cases hq : q ≤ 0
    · have hrad : rad = -q := abs_of_nonpos hq
      have hang : ang = s_star + θ_x := ite_eq_left hq
      rw [hrad, hang]
      have hqt : -q = (1 - t) * r_x - t * r_w := by simp only [q]; ring
      rw [hqt]
      have : 0 ≤ t * r_w := mul_nonneg ht.1 hrw
      nlinarith [hcos_sum, this]
    · push Not at hq
      have hrad : rad = q := abs_of_pos hq
      have hang : ang = s_star + θ_w := ite_eq_right hq.not_ge
      rw [hrad, hang]
      have hqt : q = t * r_w - (1 - t) * r_x := by simp only [q]; ring
      rw [hqt]
      have : 0 ≤ (1 - t) * r_x := mul_nonneg (sub_nonneg.mpr ht.2) hrx
      nlinarith [hcos_sum, this]
  nlinarith [hq_sq, hcross, hra]

end ModelCAT0

/-! ### Section 3: Short-geodesic uniqueness on `FiniteMetricLink` and `PhysicalCone` -/

section ShortGeodesicUniqueness

variable {Γ : Type*} [MetricSpace Γ]

/-- Every finite metric link has a positive radius `δ > 0` (`δ < π / 2`) below which:
1. any closed ball of radius `< δ` contains at most one vertex of `G`;
2. every pair of points at distance `< δ` is joined by a unique geodesic in `Γ`. -/
theorem FiniteMetricLink.exists_short_unique_radius (G : FiniteMetricLink Γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < π / 2 ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → 2 * δ ≤ dist u v) ∧
      (∀ i : G.Edge, 2 * δ ≤ (G.edge i).length) := by
  classical
  have : Finite G.Edge := G.finite
  have : Fintype G.Edge := Fintype.ofFinite G.Edge
  let V := G.vertices_finite.toFinset
  have hV_mem (x : Γ) : x ∈ V ↔ x ∈ G.vertices := G.vertices_finite.mem_toFinset
  let edgeLengths : Finset ℝ := Finset.univ.image (fun i : G.Edge ↦ (G.edge i).length)
  let vertDists : Finset ℝ :=
    ((V ×ˢ V).filter (fun p : Γ × Γ ↦ p.1 ≠ p.2)).image (fun p ↦ dist p.1 p.2)
  let d_edge : ℝ := if h : edgeLengths.Nonempty then edgeLengths.min' h else 1
  let d_vert : ℝ := if h : vertDists.Nonempty then vertDists.min' h else 1
  have hd_edge_pos : 0 < d_edge := by
    dsimp only [d_edge]
    split_ifs with h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem edgeLengths h)
      rw [← hi]; exact (G.edge i).positive
    · exact zero_lt_one
  have hd_vert_pos : 0 < d_vert := by
    dsimp only [d_vert]
    split_ifs with h
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (Finset.min'_mem vertDists h)
      rw [← hpe]
      exact dist_pos.mpr (Finset.mem_filter.mp hp).2
    · exact zero_lt_one
  let δ := min (min (d_edge / 2) (d_vert / 2)) (π / 4)
  refine ⟨δ, lt_min (lt_min (half_pos hd_edge_pos) (half_pos hd_vert_pos)) (by positivity),
    lt_of_le_of_lt (min_le_right _ _) (by linarith only [pi_pos]), ?_, ?_⟩
  · intro u hu v hv hne
    have hmem : dist u v ∈ vertDists := by
      refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hV_mem u).mpr hu, (hV_mem v).mpr hv⟩, hne⟩, rfl⟩
    have hne_vd : vertDists.Nonempty := ⟨_, hmem⟩
    have hle : d_vert ≤ dist u v := by
      dsimp only [d_vert]
      rw [dite_eq_left hne_vd]
      exact Finset.min'_le _ _ hmem
    have hδ : δ ≤ d_vert / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hle, hδ]
  · intro i
    have hmem : (G.edge i).length ∈ edgeLengths :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    have hne_el : edgeLengths.Nonempty := ⟨_, hmem⟩
    have hle : d_edge ≤ (G.edge i).length := by
      dsimp only [d_edge]
      rw [dite_eq_left hne_el]
      exact Finset.min'_le _ _ hmem
    have hδ : δ ≤ d_edge / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [hle, hδ]

private theorem geodesic_unique_in_edge {E : LinkEdge Γ} {γ₁ γ₂ : ℝ → Γ} {p q : Γ}
    (hγ₁ : IsGeodesicBetween γ₁ p q) (hγ₂ : IsGeodesicBetween γ₂ p q)
    (hsub₁ : ∀ t ∈ Icc 0 1, γ₁ t ∈ E.points) (hsub₂ : ∀ t ∈ Icc 0 1, γ₂ t ∈ E.points) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  intro t ht
  obtain ⟨s₀, hs₀, hp⟩ := hsub₁ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨s₁, hs₁, hq⟩ := hsub₁ 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, hu₁, hγ₁t⟩ := hsub₁ t ht
  obtain ⟨u₂, hu₂, hγ₂t⟩ := hsub₂ t ht
  rw [hγ₁.2.1] at hp
  rw [hγ₁.2.2] at hq
  have hd01 : dist p q = |s₀ - s₁| := by rw [← hp, ← hq, E.arclength s₀ hs₀ s₁ hs₁]
  have h1a : |s₀ - u₁| = t * |s₀ - s₁| := by
    rw [← E.arclength s₀ hs₀ u₁ hu₁, hp, hγ₁t, ← hγ₁.2.1, hγ₁.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht,
      hγ₁.2.1, hγ₁.2.2, hd01, abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
  have h1b : |u₁ - s₁| = (1 - t) * |s₀ - s₁| := by
    rw [← E.arclength u₁ hu₁ s₁ hs₁, hγ₁t, hq, ← hγ₁.2.2, hγ₁.1.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩,
      hγ₁.2.1, hγ₁.2.2, hd01, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h2a : |s₀ - u₂| = t * |s₀ - s₁| := by
    rw [← E.arclength s₀ hs₀ u₂ hu₂, hp, hγ₂t, ← hγ₂.2.1, hγ₂.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht,
      hγ₂.2.1, hγ₂.2.2, hd01, abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
  have h2b : |u₂ - s₁| = (1 - t) * |s₀ - s₁| := by
    rw [← E.arclength u₂ hu₂ s₁ hs₁, hγ₂t, hq, ← hγ₂.2.2, hγ₂.1.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩,
      hγ₂.2.1, hγ₂.2.2, hd01, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hu_eq (u : ℝ) (ha : |s₀ - u| = t * |s₀ - s₁|) (hb : |u - s₁| = (1 - t) * |s₀ - s₁|) :
      u = (1 - t) * s₀ + t * s₁ := by
    rcases le_total s₀ s₁ with hle | hle
    · have h01 : |s₀ - s₁| = s₁ - s₀ := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      rw [h01] at ha hb
      have hle1 : u - s₀ ≤ t * (s₁ - s₀) := by linarith only [le_abs_self (u - s₀), abs_sub_comm s₀ u, ha]
      have hle2 : s₁ - u ≤ (1 - t) * (s₁ - s₀) := by linarith only [le_abs_self (s₁ - u), abs_sub_comm u s₁, hb]
      linarith only [hle1, hle2]
    · have h01 : |s₀ - s₁| = s₀ - s₁ := abs_of_nonneg (sub_nonneg.mpr hle)
      rw [h01] at ha hb
      have hle1 : s₀ - u ≤ t * (s₀ - s₁) := (le_abs_self _).trans_eq ha
      have hle2 : u - s₁ ≤ (1 - t) * (s₀ - s₁) := (le_abs_self _).trans_eq hb
      linarith only [hle1, hle2]
  rw [← hγ₁t, ← hγ₂t, hu_eq u₁ h1a h1b, hu_eq u₂ h2a h2b]

private theorem geodesic_stays_in_edge_of_unique_vertex (G : FiniteMetricLink Γ) {δ : ℝ}
    (hvert : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → 2 * δ ≤ dist u v)
    {p q : Γ} (hdist : dist p q < δ) {i : G.Edge}
    (hp : p ∈ (G.edge i).points) (hq : q ∈ (G.edge i).points)
    {γ : ℝ → Γ} (hγ : IsGeodesicBetween γ p q) :
    ∀ t ∈ Icc 0 1, γ t ∈ (G.edge i).points := by
  intro t ht
  by_contra hnot
  have ht_pos : 0 < t := by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (hnot (hγ.2.1.symm ▸ hp)).elim
    · exact h
  have ht_lt : t < 1 := by
    rcases ht.2.eq_or_lt with rfl | h
    · exact (hnot (hγ.2.2.symm ▸ hq)).elim
    · exact h
  -- `γ t` lies outside `(G.edge i).points`; since `γ` starts and ends in `(G.edge i).points`,
  -- it lies in some other edge or vertex, so look at its edge or vertex:
  have hv_unique : ∀ v₁ ∈ G.vertices, ∀ v₂ ∈ G.vertices,
      dist p v₁ < δ → dist p v₂ < δ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ h1 h2
    by_contra hne
    have := hvert v₁ hv₁ v₂ hv₂ hne
    linarith only [this, h1, h2, dist_triangle_left v₁ v₂ p]
  have hγ_ball (s : ℝ) (hs : s ∈ Icc 0 1) : dist p (γ s) < δ := by
    rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ s hs, hγ.2.1, hγ.2.2,
      abs_of_nonneg (sub_nonneg.mpr hs.1), sub_zero]
    have : s * dist p q ≤ 1 * dist p q := mul_le_mul_of_nonneg_right hs.2 dist_nonneg
    linarith only [this, hdist]
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨dist p q, dist_nonneg⟩) fun a ha b hb ↦ by
      rw [hγ.1.dist_eq a ha b hb, hγ.2.1, hγ.2.2, Real.dist_eq, abs_sub_comm]
      exact le_of_eq (mul_comm _ _)).continuousOn
  rcases G.cover (γ t) with hv | ⟨j, hj⟩
  · -- `γ t` is a vertex not in `(G.edge i).points`!
    -- Wait: then `γ t` is NOT an endpoint of `i`, so on `[0, t]` `γ` leaves `(G.edge i).points`?
    -- If `p ∈ interiorPoints i`, `G.edge_exit` gives an endpoint `v₀ ∈ G.vertices` at some `s ∈ [0, t]`,
    -- contradicting `hv_unique` since `v₀ ∈ (G.edge i).points` while `γ t ∉ (G.edge i).points`!
    -- If `p` is an endpoint of `i`, `p ∈ G.vertices` and `p ≠ γ t`, directly contradicting `hv_unique`!
    rcases (G.edge i).cases_mem hp with rfl | rfl | hp_int
    · exact hnot (hv_unique _ (G.ends i).1 _ hv (by simpa using dist_nonneg.trans_lt hdist) (hγ_ball t ht) ▸ hp)
    · exact hnot (hv_unique _ (G.ends i).2 _ hv (by simpa using dist_nonneg.trans_lt hdist) (hγ_ball t ht) ▸ hp)
    · let α : ℝ → Γ := fun u ↦ γ (u * t)
      have hα_cont : ContinuousOn α (Icc 0 1) :=
        hγ_cont.comp (by fun_prop) fun u hu ↦
          ⟨mul_nonneg hu.1 ht.1, (mul_le_mul_of_nonneg_right hu.2 ht.1).trans (by linarith only [ht.2])⟩
      obtain ⟨u, hu, hu_end⟩ := G.edge_exit i hα_cont
        (by simpa [α, hγ.2.1] using hp_int) (by simpa [α] using hnot)
      have hu_mem : u * t ∈ Icc 0 1 :=
        ⟨mul_nonneg hu.1 ht.1, (mul_le_mul_of_nonneg_right hu.2 ht.1).trans (by linarith only [ht.2])⟩
      have hv_end : α u ∈ G.vertices := by
        rcases hu_end with h | h <;> rw [h]
        · exact (G.ends i).1
        · exact (G.ends i).2
      have heq := hv_unique (α u) hv_end (γ t) hv (hγ_ball (u * t) hu_mem) (hγ_ball t ht)
      rw [← heq] at hnot
      rcases hu_end with h | h
      · exact hnot (h ▸ ⟨0, ⟨le_rfl, (G.edge i).positive.le⟩, rfl⟩)
      · exact hnot (h ▸ ⟨(G.edge i).length, ⟨(G.edge i).positive.le, le_rfl⟩, rfl⟩)
  · -- `γ t ∈ (G.edge j).interiorPoints` with `j ≠ i`
    have hji : j ≠ i := fun h ↦ hnot (h ▸ (G.edge j).interior_subset hj)
    have hnot_p : p ∉ (G.edge j).points ∨ p ∈ G.vertices := by
      rcases (G.edge i).cases_mem hp with rfl | rfl | hp_int
      · exact Or.inr (G.ends i).1
      · exact Or.inr (G.ends i).2
      · left; intro hpj
        rcases (G.edge j).cases_mem hpj with h | h | hpj_int
        · exact Set.disjoint_left.mp (G.no_vertex i) (h ▸ (G.ends j).1) hp_int
        · exact Set.disjoint_left.mp (G.no_vertex i) (h ▸ (G.ends j).2) hp_int
        · exact Set.disjoint_left.mp (G.disjoint i j hji.symm) hp_int hpj_int
    have hnot_q : q ∉ (G.edge j).points ∨ q ∈ G.vertices := by
      rcases (G.edge i).cases_mem hq with rfl | rfl | hq_int
      · exact Or.inr (G.ends i).1
      · exact Or.inr (G.ends i).2
      · left; intro hqj
        rcases (G.edge j).cases_mem hqj with h | h | hqj_int
        · exact Set.disjoint_left.mp (G.no_vertex i) (h ▸ (G.ends j).1) hq_int
        · exact Set.disjoint_left.mp (G.no_vertex i) (h ▸ (G.ends j).2) hq_int
        · exact Set.disjoint_left.mp (G.disjoint i j hji.symm) hq_int hqj_int
    -- Find a vertex at some `s₁ ∈ [0, t)` and a vertex at some `s₂ ∈ (t, 1]`!
    have hex1 : ∃ s₁ ∈ Ico 0 t, γ s₁ ∈ G.vertices := by
      rcases hnot_p with hp_out | hp_v
      · let α : ℝ → Γ := fun u ↦ γ ((1 - u) * t)
        have hα_cont : ContinuousOn α (Icc 0 1) :=
          hγ_cont.comp (by fun_prop) fun u hu ↦
            ⟨mul_nonneg (sub_nonneg.mpr hu.2) ht.1,
              (mul_le_mul_of_nonneg_right (sub_le_self _ hu.1) ht.1).trans (by linarith only [ht.2])⟩
        obtain ⟨u, hu, hu_end⟩ := G.edge_exit j hα_cont (by simpa [α] using hj)
          (by simpa [α, hγ.2.1] using hp_out)
        have hv_u : α u ∈ G.vertices := by
          rcases hu_end with h | h
          · exact h ▸ (G.ends j).1
          · exact h ▸ (G.ends j).2
        have hu_pos : 0 < u := by
          rcases hu.1.eq_or_lt with rfl | h
          · exact (Set.disjoint_left.mp (G.no_vertex j) (by simpa [α] using hv_u) hj).elim
          · exact h
        exact ⟨(1 - u) * t, ⟨mul_nonneg (sub_nonneg.mpr hu.2) ht.1, by nlinarith⟩, hv_u⟩
      · exact ⟨0, ⟨le_rfl, ht_pos⟩, hγ.2.1.symm ▸ hp_v⟩
    have hex2 : ∃ s₂ ∈ Ioc t 1, γ s₂ ∈ G.vertices := by
      rcases hnot_q with hq_out | hq_v
      · let β : ℝ → Γ := fun u ↦ γ (t + u * (1 - t))
        have hβ_cont : ContinuousOn β (Icc 0 1) :=
          hγ_cont.comp (by fun_prop) fun u hu ↦
            ⟨by nlinarith [ht.1, ht.2, hu.1], by nlinarith [ht.1, ht.2, hu.2]⟩
        obtain ⟨u, hu, hu_end⟩ := G.edge_exit j hβ_cont (by simpa [β] using hj)
          (by simpa [β, hγ.2.2] using hq_out)
        have hv_u : β u ∈ G.vertices := by
          rcases hu_end with h | h
          · exact h ▸ (G.ends j).1
          · exact h ▸ (G.ends j).2
        have hu_pos : 0 < u := by
          rcases hu.1.eq_or_lt with rfl | h
          · exact (Set.disjoint_left.mp (G.no_vertex j) (by simpa [β] using hv_u) hj).elim
          · exact h
        exact ⟨t + u * (1 - t), ⟨by nlinarith [ht_lt, hu_pos], by nlinarith [ht_lt, hu.2]⟩, hv_u⟩
      · exact ⟨1, ⟨ht_lt, le_rfl⟩, hγ.2.2.symm ▸ hq_v⟩
    obtain ⟨s₁, hs₁, hv₁⟩ := hex1
    obtain ⟨s₂, hs₂, hv₂⟩ := hex2
    have hs₁_mem : s₁ ∈ Icc 0 1 := ⟨hs₁.1, hs₁.2.le.trans ht.2⟩
    have hs₂_mem : s₂ ∈ Icc 0 1 := ⟨ht.1.trans hs₂.1.le, hs₂.2⟩
    have heq := hv_unique (γ s₁) hv₁ (γ s₂) hv₂ (hγ_ball s₁ hs₁_mem) (hγ_ball s₂ hs₂_mem)
    have h0 : dist (γ s₁) (γ s₂) = 0 := by rw [heq, dist_self]
    rw [hγ.1.dist_eq s₁ hs₁_mem s₂ hs₂_mem, hγ.2.1, hγ.2.2] at h0
    have hlt : s₁ < s₂ := hs₁.2.trans hs₂.1
    have hpq_ne : dist p q ≠ 0 := by
      intro hz
      have hpq : p = q := dist_eq_zero.mp hz
      have hγt_eq : γ t = p := by
        have := hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
        rw [hγ.2.1, hγ.2.2, hz, mul_zero] at this
        exact (dist_eq_zero.mp this).symm
      exact hnot (hγt_eq ▸ hp)
    have : |s₂ - s₁| * dist p q > 0 :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne')) (lt_of_le_of_ne dist_nonneg hpq_ne.symm)
    linarith only [h0, this]

/-- **Short-geodesic uniqueness in `FiniteMetricLink Γ`:** if `dist p q < δ` (with `δ` from
`exists_short_unique_radius`), then every two geodesics from `p` to `q` coincide on `[0, 1]`. -/
theorem FiniteMetricLink.short_geodesic_unique (G : FiniteMetricLink Γ) {δ : ℝ}
    (hvert : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → 2 * δ ≤ dist u v)
    {p q : Γ} (hdist : dist p q < δ)
    {γ₁ γ₂ : ℝ → Γ} (hγ₁ : IsGeodesicBetween γ₁ p q) (hγ₂ : IsGeodesicBetween γ₂ p q) :
    EqOn γ₁ γ₂ (Icc 0 1) := by
  by_cases hpq : p = q
  · subst hpq
    intro t ht
    have h1 : γ₁ t = p := by
      have := hγ₁.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
      rw [hγ₁.2.1, hγ₁.2.2, dist_self, mul_zero] at this
      exact (dist_eq_zero.mp this).symm
    have h2 : γ₂ t = p := by
      have := hγ₂.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
      rw [hγ₂.2.1, hγ₂.2.2, dist_self, mul_zero] at this
      exact (dist_eq_zero.mp this).symm
    rw [h1, h2]
  by_cases hsame : ∃ i : G.Edge, p ∈ (G.edge i).points ∧ q ∈ (G.edge i).points
  · obtain ⟨i, hp, hq⟩ := hsame
    exact geodesic_unique_in_edge hγ₁ hγ₂
      (geodesic_stays_in_edge_of_unique_vertex G hvert hdist hp hq hγ₁)
      (geodesic_stays_in_edge_of_unique_vertex G hvert hdist hp hq hγ₂)
  · -- `p ≠ q` and they do not share any closed edge.
    have hpq_pos : 0 < dist p q := dist_pos.mpr hpq
    have hδ_pos : 0 < δ := hpq_pos.trans hdist
    have hv_unique : ∀ v₁ ∈ G.vertices, ∀ v₂ ∈ G.vertices,
        dist p v₁ < δ → dist p v₂ < δ → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ h1 h2
      by_contra hne
      have := hvert v₁ hv₁ v₂ hv₂ hne
      linarith only [this, h1, h2, dist_triangle_left v₁ v₂ p]
    -- Show `p` and `q` lie in interiors of distinct edges `i` and `j`, with a shared unique vertex `v`.
    have hcont (γ : ℝ → Γ) (hγ : IsGeodesicBetween γ p q) : ContinuousOn γ (Icc 0 1) :=
      (LipschitzOnWith.of_dist_le_mul (K := ⟨dist p q, dist_nonneg⟩) fun a ha b hb ↦ by
        rw [hγ.1.dist_eq a ha b hb, hγ.2.1, hγ.2.2, Real.dist_eq, abs_sub_comm]
        exact le_of_eq (mul_comm _ _)).continuousOn
    have hball (γ : ℝ → Γ) (hγ : IsGeodesicBetween γ p q) (s : ℝ) (hs : s ∈ Icc 0 1) :
        dist p (γ s) < δ := by
      rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ s hs, hγ.2.1, hγ.2.2,
        abs_of_nonneg (sub_nonneg.mpr hs.1), sub_zero]
      have : s * dist p q ≤ 1 * dist p q := mul_le_mul_of_nonneg_right hs.2 dist_nonneg
      linarith only [this, hdist]
    have hp_not_v : p ∉ G.vertices := by
      intro hpv
      rcases G.cover q with hqv | ⟨j, hqj⟩
      · exact hpq (hv_unique p hpv q hqv (by simpa using hδ_pos) hdist)
      · -- `q` is in edge `j`, and `p` is a vertex not on edge `j` (by `hsame`)
        have hp_not_j : p ∉ (G.edge j).points := fun hpj ↦
          hsame ⟨j, hpj, (G.edge j).interior_subset hqj⟩
        let rev : ℝ → Γ := fun u ↦ γ₁ (1 - u)
        have hrev_cont : ContinuousOn rev (Icc 0 1) :=
          (hcont γ₁ hγ₁).comp (by fun_prop) fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
        obtain ⟨u, hu, hu_end⟩ := G.edge_exit j hrev_cont
          (by simpa [rev, hγ₁.2.2] using hqj) (by simpa [rev, hγ₁.2.1] using hp_not_j)
        have hv_end : rev u ∈ G.vertices := by
          rcases hu_end with h | h
          · exact h ▸ (G.ends j).1
          · exact h ▸ (G.ends j).2
        have h1u : 1 - u ∈ Icc 0 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
        have heq := hv_unique p hpv (rev u) hv_end (by simpa using hδ_pos) (hball γ₁ hγ₁ (1 - u) h1u)
        rw [← heq] at hu_end
        rcases hu_end with h | h
        · exact hp_not_j (h ▸ ⟨0, ⟨le_rfl, (G.edge j).positive.le⟩, rfl⟩)
        · exact hp_not_j (h ▸ ⟨(G.edge j).length, ⟨(G.edge j).positive.le, le_rfl⟩, rfl⟩)
    have hq_not_v : q ∉ G.vertices := by
      intro hqv
      rcases G.cover p with hpv | ⟨i, hpi⟩
      · exact hp_not_v hpv
      · have hq_not_i : q ∉ (G.edge i).points := fun hqi ↦
          hsame ⟨i, (G.edge i).interior_subset hpi, hqi⟩
        obtain ⟨u, hu, hu_end⟩ := G.edge_exit i (hcont γ₁ hγ₁)
          (by simpa [hγ₁.2.1] using hpi) (by simpa [hγ₁.2.2] using hq_not_i)
        have hv_end : γ₁ u ∈ G.vertices := by
          rcases hu_end with h | h
          · exact h ▸ (G.ends i).1
          · exact h ▸ (G.ends i).2
        have heq := hv_unique (γ₁ u) hv_end q hqv (hball γ₁ hγ₁ u hu) hdist
        rw [heq] at hu_end
        rcases hu_end with h | h
        · exact hq_not_i (h ▸ ⟨0, ⟨le_rfl, (G.edge i).positive.le⟩, rfl⟩)
        · exact hq_not_i (h ▸ ⟨(G.edge i).length, ⟨(G.edge i).positive.le, le_rfl⟩, rfl⟩)
    obtain ⟨i, hpi⟩ := (G.cover p).resolve_left hp_not_v
    obtain ⟨j, hqj⟩ := (G.cover q).resolve_left hq_not_v
    have hq_not_i : q ∉ (G.edge i).points := fun hqi ↦
      hsame ⟨i, (G.edge i).interior_subset hpi, hqi⟩
    have hp_not_j : p ∉ (G.edge j).points := fun hpj ↦
      hsame ⟨j, hpj, (G.edge j).interior_subset hqj⟩
    -- Every geodesic `γ` from `p` to `q` hits a vertex `v` in `G.edge i ∩ G.edge j` at `t_* = dist p v / dist p q`.
    have hex_hit (γ : ℝ → Γ) (hγ : IsGeodesicBetween γ p q) :
        ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ G.vertices ∧ γ t ∈ (G.edge i).points := by
      obtain ⟨t, ht, h_end⟩ := G.edge_exit i (hcont γ hγ)
        (by simpa [hγ.2.1] using hpi) (by simpa [hγ.2.2] using hq_not_i)
      rcases h_end with h | h
      · exact ⟨t, ht, h ▸ (G.ends i).1, h ▸ ⟨0, ⟨le_rfl, (G.edge i).positive.le⟩, rfl⟩⟩
      · exact ⟨t, ht, h ▸ (G.ends i).2, h ▸ ⟨(G.edge i).length, ⟨(G.edge i).positive.le, le_rfl⟩, rfl⟩⟩
    obtain ⟨t₁, ht₁, hv₁, hv₁i⟩ := hex_hit γ₁ hγ₁
    obtain ⟨t₂, ht₂, hv₂, _⟩ := hex_hit γ₂ hγ₂
    set v := γ₁ t₁
    have hv_eq : γ₂ t₂ = v := hv_unique (γ₂ t₂) hv₂ v hv₁ (hball γ₂ hγ₂ t₂ ht₂) (hball γ₁ hγ₁ t₁ ht₁)
    -- Also `v ∈ (G.edge j).points` by exiting `j` backwards along `γ₁`
    have hv_j : v ∈ (G.edge j).points := by
      let rev : ℝ → Γ := fun u ↦ γ₁ (1 - u)
      have hrev_cont : ContinuousOn rev (Icc 0 1) :=
        (hcont γ₁ hγ₁).comp (by fun_prop) fun u hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
      obtain ⟨u, hu, hu_end⟩ := G.edge_exit j hrev_cont
        (by simpa [rev, hγ₁.2.2] using hqj) (by simpa [rev, hγ₁.2.1] using hp_not_j)
      have hv_end : rev u ∈ G.vertices := by
        rcases hu_end with h | h
        · exact h ▸ (G.ends j).1
        · exact h ▸ (G.ends j).2
      have h1u : 1 - u ∈ Icc 0 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
      have heq := hv_unique v hv₁ (rev u) hv_end (hball γ₁ hγ₁ t₁ ht₁) (hball γ₁ hγ₁ (1 - u) h1u)
      rw [heq]
      rcases hu_end with h | h
      · exact h ▸ ⟨0, ⟨le_rfl, (G.edge j).positive.le⟩, rfl⟩
      · exact h ▸ ⟨(G.edge j).length, ⟨(G.edge j).positive.le, le_rfl⟩, rfl⟩
    have ht₁_eq : t₁ = dist p v / dist p q := by
      have hd := hγ₁.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t₁ ht₁
      rw [hγ₁.2.1, hγ₁.2.2, abs_of_nonneg (sub_nonneg.mpr ht₁.1), sub_zero] at hd
      exact (eq_div_iff hpq_pos.ne').mpr hd.symm
    have ht₂_eq : t₂ = dist p v / dist p q := by
      have hd := hγ₂.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t₂ ht₂
      rw [hγ₂.2.1, hγ₂.2.2, hv_eq, abs_of_nonneg (sub_nonneg.mpr ht₂.1), sub_zero] at hd
      exact (eq_div_iff hpq_pos.ne').mpr hd.symm
    have ht_eq : t₁ = t₂ := ht₁_eq.trans ht₂_eq.symm
    subst ht_eq
    have ht₁_pos : 0 < t₁ := by
      rcases ht₁.1.eq_or_lt with h0 | hpos
      · exfalso; apply hp_not_v
        have : p = v := by rw [← hγ₁.2.1, h0]
        exact this ▸ hv₁
      · exact hpos
    have ht₁_lt : t₁ < 1 := by
      rcases ht₁.2.eq_or_lt with h1 | hlt
      · exfalso; apply hq_not_v
        have : q = v := by rw [← hγ₁.2.2, ← h1]
        exact this ▸ hv₁
      · exact hlt
    -- Split `[0, 1]` at `t₁`: on `[0, t₁]` both geodesics go `p → v` in edge `i`;
    -- on `[t₁, 1]` both go `v → q` in edge `j`.
    have hleft : EqOn (fun u ↦ γ₁ (u * t₁)) (fun u ↦ γ₂ (u * t₁)) (Icc 0 1) := by
      have hgeod (γ : ℝ → Γ) (hγ : IsGeodesicBetween γ p q) (hvt : γ t₁ = v) :
          IsGeodesicBetween (fun u ↦ γ (u * t₁)) p v := by
        refine ⟨⟨fun a ha b hb ↦ ?_⟩, by simpa using hγ.2.1, by simpa using hvt⟩
        have ha' : a * t₁ ∈ Icc 0 1 := ⟨mul_nonneg ha.1 ht₁.1, (mul_le_mul_of_nonneg_right ha.2 ht₁.1).trans (by linarith only [ht₁.2])⟩
        have hb' : b * t₁ ∈ Icc 0 1 := ⟨mul_nonneg hb.1 ht₁.1, (mul_le_mul_of_nonneg_right hb.2 ht₁.1).trans (by linarith only [ht₁.2])⟩
        rw [hγ.1.dist_eq (a * t₁) ha' (b * t₁) hb', ← sub_mul, abs_mul, abs_of_pos ht₁_pos,
          mul_assoc]
        congr 1
        have h0t := hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t₁ ht₁
        rw [abs_of_nonneg (sub_nonneg.mpr ht₁.1), sub_zero] at h0t
        simpa only [zero_mul, one_mul] using h0t.symm
      have hpv_lt : dist p v < δ := hball γ₁ hγ₁ t₁ ht₁
      exact geodesic_unique_in_edge (hgeod γ₁ hγ₁ rfl) (hgeod γ₂ hγ₂ hv_eq)
        (geodesic_stays_in_edge_of_unique_vertex G hvert hpv_lt ((G.edge i).interior_subset hpi) hv₁i (hgeod γ₁ hγ₁ rfl))
        (geodesic_stays_in_edge_of_unique_vertex G hvert hpv_lt ((G.edge i).interior_subset hpi) hv₁i (hgeod γ₂ hγ₂ hv_eq))
    have hright : EqOn (fun u ↦ γ₁ (t₁ + u * (1 - t₁))) (fun u ↦ γ₂ (t₁ + u * (1 - t₁))) (Icc 0 1) := by
      have hgeod (γ : ℝ → Γ) (hγ : IsGeodesicBetween γ p q) (hvt : γ t₁ = v) :
          IsGeodesicBetween (fun u ↦ γ (t₁ + u * (1 - t₁))) v q := by
        refine ⟨⟨fun a ha b hb ↦ ?_⟩, by simpa using hvt, by simpa [add_sub_cancel] using hγ.2.2⟩
        have ha' : t₁ + a * (1 - t₁) ∈ Icc 0 1 := ⟨by nlinarith [ht₁.1, ht₁.2, ha.1], by nlinarith [ht₁.1, ht₁.2, ha.2]⟩
        have hb' : t₁ + b * (1 - t₁) ∈ Icc 0 1 := ⟨by nlinarith [ht₁.1, ht₁.2, hb.1], by nlinarith [ht₁.1, ht₁.2, hb.2]⟩
        rw [hγ.1.dist_eq _ ha' _ hb',
          show t₁ + b * (1 - t₁) - (t₁ + a * (1 - t₁)) = (b - a) * (1 - t₁) by ring,
          abs_mul, abs_of_pos (sub_pos.mpr ht₁_lt), mul_assoc]
        congr 1
        have ht1 := hγ.1.dist_eq t₁ ht₁ 1 ⟨zero_le_one, le_rfl⟩
        rw [abs_of_nonneg (sub_nonneg.mpr ht₁.2)] at ht1
        simpa only [zero_mul, add_zero, one_mul, add_sub_cancel] using ht1.symm
      have hvq_lt : dist v q < δ := by
        have ht1 := hγ₁.1.dist_eq t₁ ht₁ 1 ⟨zero_le_one, le_rfl⟩
        rw [hγ₁.2.1, hγ₁.2.2, abs_of_nonneg (sub_nonneg.mpr ht₁.2)] at ht1
        have : (1 - t₁) * dist p q ≤ 1 * dist p q := mul_le_mul_of_nonneg_right (sub_le_self _ ht₁.1) dist_nonneg
        linarith only [ht1, this, hdist]
      exact geodesic_unique_in_edge (hgeod γ₁ hγ₁ rfl) (hgeod γ₂ hγ₂ hv_eq)
        (geodesic_stays_in_edge_of_unique_vertex G hvert hvq_lt hv_j ((G.edge j).interior_subset hqj) (hgeod γ₁ hγ₁ rfl))
        (geodesic_stays_in_edge_of_unique_vertex G hvert hvq_lt hv_j ((G.edge j).interior_subset hqj) (hgeod γ₂ hγ₂ hv_eq))
    intro t ht
    rcases le_total t t₁ with hle | hge
    · have hu : t / t₁ ∈ Icc 0 1 := ⟨div_nonneg ht.1 ht₁_pos.le, (div_le_one ht₁_pos).mpr hle⟩
      simpa only [div_mul_cancel₀ t ht₁_pos.ne'] using hleft hu
    · have hu : (t - t₁) / (1 - t₁) ∈ Icc 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr ht₁_lt).le,
          (div_le_one (sub_pos.mpr ht₁_lt)).mpr (by linarith only [ht.2])⟩
      simpa only [div_mul_cancel₀ (t - t₁) (sub_pos.mpr ht₁_lt).ne', add_sub_cancel] using hright hu

/-- On a single ray of `PhysicalCone Γ`, every geodesic between two positive-radius points
`rayPoint u r₀` and `rayPoint u r₁` is the radial segment `t ↦ rayPoint u ((1 - t) * r₀ + t * r₁)`. -/
theorem cone_ray_geodesic_unique {u : Γ} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ (rayPoint u r₀) (rayPoint u r₁)) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = rayPoint u ((1 - t) * r₀ + t * r₁) := by
  intro t ht
  set r := (1 - t) * r₀ + t * r₁
  have hr_pos : 0 < r := by
    rcases ht.1.eq_or_lt with rfl | h0 <;> nlinarith [ht.2, hr₀, hr₁]
  have hd01 : dist (rayPoint u r₀) (rayPoint u r₁) = |r₀ - r₁| := by
    simpa only [rayPoint, radius_unitLift, mul_one] using
      dist_scale_same_point hr₀.le hr₁.le (unitLift u)
  have hrad_sq := radius_sq_on_segment hγ.1 ht
  rw [hγ.2.1, hγ.2.2, hd01] at hrad_sq
  have hr0_eq : radius (rayPoint u r₀) = r₀ := by
    simpa only [rayPoint, radius_unitLift, mul_one] using radius_scale hr₀.le (unitLift u)
  have hr1_eq : radius (rayPoint u r₁) = r₁ := by
    simpa only [rayPoint, radius_unitLift, mul_one] using radius_scale hr₁.le (unitLift u)
  rw [hr0_eq, hr1_eq, sq_abs] at hrad_sq
  have hr_eq : radius (γ t) = r := by
    apply (sq_eq_sq₀ (radius_nonneg _) hr_pos.le).mp
    rw [hrad_sq]; dsimp [r]; ring
  have hd0t : dist (rayPoint u r₀) (γ t) = |r₀ - r| := by
    rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht, hγ.2.1, hγ.2.2, hd01,
      abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
    have hdiff : r₀ - r = t * (r₀ - r₁) := by dsimp [r]; ring
    rw [hdiff, abs_mul, abs_of_nonneg ht.1]
  let θ := baseWithDefault u (γ t)
  have hq_eq : γ t = rayPoint θ (radius (γ t)) := (rayPoint_coords u (γ t)).symm
  have hsq : dist (rayPoint u r₀) (γ t) ^ 2 = (r₀ - r) ^ 2 := by rw [hd0t, sq_abs]
  have hcone : dist (rayPoint u r₀) (γ t) ^ 2 =
      r₀ ^ 2 + r ^ 2 - 2 * r₀ * r * cos (min π (dist u θ)) := by
    conv_lhs => rw [hq_eq, hr_eq]
    exact dist_sq_rayPoint u θ hr₀.le hr_pos.le
  have hcos1 : cos (min π (dist u θ)) = 1 := by
    have hpos : 0 < 2 * r₀ * r := by positivity
    nlinarith [hsq, hcone]
  have hmin0 : min π (dist u θ) = 0 :=
    strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
      ⟨le_rfl, pi_pos.le⟩ (hcos1.trans cos_zero.symm)
  have hd_uθ : dist u θ = 0 := by
    rcases le_total π (dist u θ) with h | h
    · rw [min_eq_left h] at hmin0; linarith only [hmin0, pi_pos]
    · rwa [min_eq_right h] at hmin0
  have hθ_eq : θ = u := (dist_eq_zero.mp hd_uθ).symm
  rw [hq_eq, hr_eq, hθ_eq]

/-- **Short-geodesic uniqueness in `PhysicalCone Γ` away from `apex`:**
Given a local-isometry arc `ρ : [a, b] → Γ` with `0 < b - a < δ` (`δ < π / 2` from
`exists_short_unique_radius`), if two positive-radius points `z₀, z₁` in the planar sector
have `‖z₀ - z₁‖ < min ‖z₀‖ ‖z₁‖ / 2`, then EVERY cone geodesic between their cone images
coincides on `[0, 1]` with the projected planar straight segment! -/
theorem cone_short_geodesic_unique (G : FiniteMetricLink Γ) {δ : ℝ}
    (hδ_lt : δ < π / 2)
    (hvert : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, u ≠ v → 2 * δ ≤ dist u v)
    {a b : ℝ} (hab : a < b) (hba : b - a < δ)
    {ρ : ℝ → Γ} (hρ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (ρ u) (ρ v) = |u - v|)
    {u₀ u₁ r₀ r₁ : ℝ} (hu₀ : u₀ ∈ Icc a b) (hu₁ : u₁ ∈ Icc a b)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hclose : dist (rayPoint (ρ u₀) r₀) (rayPoint (ρ u₁) r₁) < min r₀ r₁ / 2)
    {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ (rayPoint (ρ u₀) r₀) (rayPoint (ρ u₁) r₁)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • polar (u₀ - a) r₀ + t • polar (u₁ - a) r₁
      γ t = rayPoint (ρ (a + z.arg)) ‖z‖ := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_lt_π : b - a < π := by linarith only [hba, hδ_lt, pi_pos]
  let z₀ := polar (u₀ - a) r₀
  let z₁ := polar (u₁ - a) r₁
  have hz₀_mem : z₀ ∈ closedSector (b - a) :=
    polar_mem_closedSector hba_lt_π.le hr₀.le ⟨sub_nonneg.mpr hu₀.1, sub_le_sub_right hu₀.2 a⟩
  have hz₁_mem : z₁ ∈ closedSector (b - a) :=
    polar_mem_closedSector hba_lt_π.le hr₁.le ⟨sub_nonneg.mpr hu₁.1, sub_le_sub_right hu₁.2 a⟩
  have hchart_dist (w₁ w₂ : ℂ) (hw₁ : w₁ ∈ closedSector (b - a)) (hw₂ : w₂ ∈ closedSector (b - a)) :
      dist (rayPoint (ρ (a + w₁.arg)) ‖w₁‖) (rayPoint (ρ (a + w₂.arg)) ‖w₂‖) = ‖w₁ - w₂‖ := by
    by_cases h0 : w₁ = 0 ∨ w₂ = 0
    · rcases h0 with rfl | rfl
      · simp [rayPoint, dist_apex_left, radius_scale (norm_nonneg _), radius_unitLift]
      · simp [rayPoint, dist_apex_right, radius_scale (norm_nonneg _), radius_unitLift]
    push Not at h0
    have ha1 : w₁.arg ∈ Icc 0 (b - a) := arg_mem_of_mem_closedSector hba_pos hw₁
    have ha2 : w₂.arg ∈ Icc 0 (b - a) := arg_mem_of_mem_closedSector hba_pos hw₂
    have hm1 : a + w₁.arg ∈ Icc a b := ⟨by linarith only [ha1.1], by linarith only [ha1.2]⟩
    have hm2 : a + w₂.arg ∈ Icc a b := ⟨by linarith only [ha2.1], by linarith only [ha2.2]⟩
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _), hρ _ hm1 _ hm2,
      show a + w₁.arg - (a + w₂.arg) = w₁.arg - w₂.arg by ring,
      min_eq_right (abs_le.mpr ⟨by linarith only [ha1.1, ha2.2, hba_lt_π],
        by linarith only [ha1.2, ha2.1, hba_lt_π]⟩), cos_abs]
    have hp := dist_polar_sq w₁.arg w₂.arg ‖w₁‖ ‖w₂‖
    rw [← eq_polar_arg_norm w₁, ← eq_polar_arg_norm w₂, dist_eq_norm] at hp
    exact hp.symm
  have hz₀_eq : rayPoint (ρ (a + z₀.arg)) ‖z₀‖ = rayPoint (ρ u₀) r₀ := by
    rw [norm_polar _ hr₀.le, arg_polar hr₀ (sub_nonneg.mpr hu₀.1)
      ((sub_le_sub_right hu₀.2 a).trans hba_lt_π.le), add_sub_cancel]
  have hz₁_eq : rayPoint (ρ (a + z₁.arg)) ‖z₁‖ = rayPoint (ρ u₁) r₁ := by
    rw [norm_polar _ hr₁.le, arg_polar hr₁ (sub_nonneg.mpr hu₁.1)
      ((sub_le_sub_right hu₁.2 a).trans hba_lt_π.le), add_sub_cancel]
  have hd_eq : dist (rayPoint (ρ u₀) r₀) (rayPoint (ρ u₁) r₁) = ‖z₀ - z₁‖ := by
    rw [← hz₀_eq, ← hz₁_eq, hchart_dist z₀ z₁ hz₀_mem hz₁_mem]
  intro t ht
  dsimp only
  set z := (1 - t) • z₀ + t • z₁
  have hz_mem : z ∈ closedSector (b - a) :=
    convex_closedSector (b - a) hz₀_mem hz₁_mem (sub_nonneg.mpr ht.2) ht.1 (by ring)
  set p₀ := rayPoint (ρ u₀) r₀
  set p₁ := rayPoint (ρ u₁) r₁
  set q := γ t
  have hrad_q_lo : min r₀ r₁ / 2 < radius q := by
    have htri : radius p₀ - dist p₀ q ≤ radius q := by
      have := dist_triangle apex q p₀
      rw [dist_apex_left, dist_apex_left, dist_comm q p₀] at this
      linarith only [this]
    have hrp₀ : radius p₀ = r₀ := by
      simpa only [p₀, rayPoint, radius_unitLift, mul_one] using radius_scale hr₀.le (unitLift (ρ u₀))
    have hdist_q : dist p₀ q ≤ dist p₀ p₁ := by
      rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht, hγ.2.1, hγ.2.2,
        abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
      exact (mul_le_mul_of_nonneg_right ht.2 dist_nonneg).trans_eq (one_mul _)
    have hmin_le : min r₀ r₁ ≤ r₀ := min_le_left _ _
    linarith only [htri, hrp₀, hdist_q, hclose, hmin_le]
  have hrq_pos : 0 < radius q := lt_trans (half_pos (lt_min hr₀ hr₁)) hrad_q_lo
  let o : Γ := ρ u₀
  let θ := baseWithDefault o q
  have hq_eq : q = rayPoint θ (radius q) := (rayPoint_coords o q).symm
  have hq_dist (v : Γ) (r : ℝ) (hr : 0 ≤ r) :
      dist (rayPoint v r) q ^ 2 = r ^ 2 + radius q ^ 2 - 2 * r * radius q * cos (min π (dist v θ)) := by
    conv_lhs => rw [hq_eq]
    exact dist_sq_rayPoint v θ hr hrq_pos.le
  have hd0q : dist p₀ q = t * dist p₀ p₁ := by
    rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht, hγ.2.1, hγ.2.2,
      abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
  have hdq1 : dist q p₁ = (1 - t) * dist p₀ p₁ := by
    rw [← hγ.2.2, hγ.1.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩, hγ.2.1, hγ.2.2,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
  -- Bound both angular distances `d₁ = dist (ρ u₀) θ` and `d₂ = dist θ (ρ u₁)` by `< π / 3`.
  have hang_lt (u : ℝ) (r : ℝ) (hr : 0 < r) (hmin : min r₀ r₁ ≤ r)
      (hd_le : dist (rayPoint (ρ u) r) q ≤ dist p₀ p₁) :
      min π (dist (ρ u) θ) < π / 3 := by
    have hsq : dist (rayPoint (ρ u) r) q ^ 2 =
        (r - radius q) ^ 2 + 2 * r * radius q * (1 - cos (min π (dist (ρ u) θ))) := by
      rw [hq_dist (ρ u) r hr.le]; ring
    have hlt_sq : dist (rayPoint (ρ u) r) q ^ 2 < (min r₀ r₁ / 2) ^ 2 :=
      pow_lt_pow_left₀ (lt_of_le_of_lt hd_le hclose) dist_nonneg (by norm_num)
    have h1m : 1 - cos (min π (dist (ρ u) θ)) < 1 / 2 := by
      have hm_pos : 0 < min r₀ r₁ := lt_min hr₀ hr₁
      have hprod : min r₀ r₁ * (min r₀ r₁ / 2) < r * radius q :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmin (half_pos hm_pos).le)
          (mul_lt_mul_of_pos_left hrad_q_lo hr)
      have hprod2 : (min r₀ r₁ / 2) ^ 2 ≤ r * radius q / 2 := by nlinarith only [hprod]
      have h2 : 2 * r * radius q * (1 - cos (min π (dist (ρ u) θ))) < (min r₀ r₁ / 2) ^ 2 := by
        nlinarith only [sq_nonneg (r - radius q), hsq, hlt_sq]
      nlinarith only [hprod2, h2]
    have hcos_gt : cos (π / 3) < cos (min π (dist (ρ u) θ)) := by
      rw [cos_pi_div_three]; linarith only [h1m]
    by_contra hge
    push Not at hge
    have hle := cos_le_cos_of_nonneg_of_le_pi (by positivity) (min_le_left π _) hge
    linarith only [hcos_gt, hle]
  have hd1_lt : min π (dist (ρ u₀) θ) < π / 3 :=
    hang_lt u₀ r₀ hr₀ (min_le_left _ _) (by rw [hd0q]; exact (mul_le_mul_of_nonneg_right ht.2 dist_nonneg).trans_eq (one_mul _))
  have hd2_lt : min π (dist (ρ u₁) θ) < π / 3 :=
    hang_lt u₁ r₁ hr₁ (min_le_right _ _) (by rw [dist_comm, hdq1]; exact (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) dist_nonneg).trans_eq (one_mul _))
  have hd1_eq : dist (ρ u₀) θ < π / 3 := by
    by_contra hge
    have : π / 3 ≤ min π (dist (ρ u₀) θ) := le_min (by linarith only [pi_pos]) (le_of_not_gt hge)
    linarith only [hd1_lt, this]
  have hd2_eq : dist (ρ u₁) θ < π / 3 := by
    by_contra hge
    have : π / 3 ≤ min π (dist (ρ u₁) θ) := le_min (by linarith only [pi_pos]) (le_of_not_gt hge)
    linarith only [hd2_lt, this]
  -- Realize `(p₀, q, p₁)` in `ℂ` as `w₀ = polar 0 r₀`, `w_q = polar d₁ (radius q)`, `w₁ = polar (d₁ + d₂) r₁`
  set d₁ := dist (ρ u₀) θ
  set d₂ := dist (ρ u₁) θ
  set d := dist (ρ u₀) (ρ u₁)
  have hd_le_sum : d ≤ d₁ + d₂ := by
    simpa only [d, d₁, d₂, dist_comm (ρ u₁) θ] using dist_triangle (ρ u₀) θ (ρ u₁)
  have hsum_lt_π : d₁ + d₂ < π := by linarith only [hd1_eq, hd2_eq, pi_pos]
  have hd_lt_π : d < π := lt_of_le_of_lt hd_le_sum hsum_lt_π
  let w₀ := polar 0 r₀
  let wq := polar d₁ (radius q)
  let w₁ := polar (d₁ + d₂) r₁
  have hdw0q : ‖w₀ - wq‖ = dist p₀ q := by
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [← dist_eq_norm, dist_polar_sq, zero_sub, cos_neg, hq_dist (ρ u₀) r₀ hr₀.le,
      min_eq_right (by linarith only [hd1_eq, pi_pos])]
  have hdwq1 : ‖wq - w₁‖ = dist q p₁ := by
    apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
    rw [← dist_eq_norm, dist_polar_sq, show d₁ - (d₁ + d₂) = -d₂ by ring, cos_neg,
      dist_comm q p₁, hq_dist (ρ u₁) r₁ hr₁.le, min_eq_right (by linarith only [hd2_eq, pi_pos])]
    ring
  have hdw01_ge : dist p₀ p₁ ≤ ‖w₀ - w₁‖ := by
    apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [← dist_eq_norm, dist_polar_sq, zero_sub, cos_neg, dist_sq_rayPoint _ _ hr₀.le hr₁.le,
      min_eq_right hd_lt_π.le]
    have hcos : cos (d₁ + d₂) ≤ cos d :=
      cos_le_cos_of_nonneg_of_le_pi dist_nonneg hsum_lt_π.le hd_le_sum
    nlinarith only [mul_pos hr₀ hr₁, hcos]
  have hdw01_le : ‖w₀ - w₁‖ ≤ dist p₀ p₁ := by
    calc ‖w₀ - w₁‖ ≤ ‖w₀ - wq‖ + ‖wq - w₁‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (w₀ - wq) (wq - w₁)
      _ = dist p₀ q + dist q p₁ := by rw [hdw0q, hdwq1]
      _ = dist p₀ p₁ := by rw [hd0q, hdq1]; ring
  have hdw01_eq : ‖w₀ - w₁‖ = dist p₀ p₁ := le_antisymm hdw01_le hdw01_ge
  -- Therefore `d₁ + d₂ = d`!
  have hsum_eq : d₁ + d₂ = d := by
    have hsq : ‖w₀ - w₁‖ ^ 2 = dist p₀ p₁ ^ 2 := congrArg (· ^ 2) hdw01_eq
    rw [← dist_eq_norm, dist_polar_sq, zero_sub, cos_neg, dist_sq_rayPoint _ _ hr₀.le hr₁.le,
      min_eq_right hd_lt_π.le] at hsq
    have hcos_eq : cos (d₁ + d₂) = cos d := by
      have hpos : 0 < 2 * r₀ * r₁ := by positivity
      nlinarith only [hsq, hpos]
    exact strictAntiOn_cos.injOn ⟨add_nonneg dist_nonneg dist_nonneg, hsum_lt_π.le⟩
      ⟨dist_nonneg, hd_lt_π.le⟩ hcos_eq
  -- And in `ℂ`, `wq = (1 - t) • w₀ + t • w₁` (equality in parallelogram/triangle identity)!
  have hwq_eq : wq = (1 - t) • w₀ + t • w₁ := by
    have hpar : ‖wq - ((1 - t) • w₀ + t • w₁)‖ ^ 2 =
        (1 - t) * ‖w₀ - wq‖ ^ 2 + t * ‖wq - w₁‖ ^ 2 - t * (1 - t) * ‖w₀ - w₁‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hdw0q, hdwq1, hdw01_eq, hd0q, hdq1] at hpar
    have h0 : ‖wq - ((1 - t) • w₀ + t • w₁)‖ ^ 2 = 0 := by linarith only [hpar]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- Identify `radius q = ‖z‖` and `d₁ = |a + z.arg - u₀|`, then use `short_geodesic_unique`!
  have hd_u : d = |u₀ - u₁| := hρ u₀ hu₀ u₁ hu₁
  have hz_rot_norm : ‖z‖ = ‖wq‖ := by
    have hz_sq : ‖z‖ ^ 2 = (1 - t) * r₀ ^ 2 + t * r₁ ^ 2 - t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
      have hnorm_id : ‖(1 - t) • z₀ + t • z₁‖ ^ 2 =
          (1 - t) * ‖z₀‖ ^ 2 + t * ‖z₁‖ ^ 2 - t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      simpa only [z₀, z₁, norm_polar _ hr₀.le, norm_polar _ hr₁.le] using hnorm_id
    have hw_sq : ‖wq‖ ^ 2 = (1 - t) * r₀ ^ 2 + t * r₁ ^ 2 - t * (1 - t) * ‖w₀ - w₁‖ ^ 2 := by
      rw [hwq_eq]
      have hnorm_id : ‖(1 - t) • w₀ + t • w₁‖ ^ 2 =
          (1 - t) * ‖w₀‖ ^ 2 + t * ‖w₁‖ ^ 2 - t * (1 - t) * ‖w₀ - w₁‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      simpa only [w₀, w₁, norm_polar _ hr₀.le, norm_polar _ hr₁.le] using hnorm_id
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hz_sq, hw_sq, hdw01_eq, hd_eq]
  have hrad_eq : radius q = ‖z‖ := by
    rw [hz_rot_norm, norm_polar _ hrq_pos.le]
  have hz_pos : 0 < ‖z‖ := hrad_eq ▸ hrq_pos
  -- Show `θ = ρ (a + z.arg)` using `short_geodesic_unique` on the unique geodesic from `ρ u₀` to `ρ u₁`!
  have hθ_eq : θ = ρ (a + z.arg) := by
    have hzz0 : dist (rayPoint (ρ u₀) r₀) (rayPoint (ρ (a + z.arg)) ‖z‖) = dist p₀ q := by
      have hz0' : rayPoint (ρ (a + z₀.arg)) ‖z₀‖ = rayPoint (ρ u₀) r₀ := hz₀_eq
      rw [← hz0', hchart_dist z₀ z hz₀_mem hz_mem, hd0q, hd_eq]
      have : z₀ - z = t • (z₀ - z₁) := by simp only [z]; module
      rw [this, norm_smul, Real.norm_of_nonneg ht.1]
    have hzz1 : dist (rayPoint (ρ (a + z.arg)) ‖z‖) (rayPoint (ρ u₁) r₁) = dist q p₁ := by
      have hz1' : rayPoint (ρ (a + z₁.arg)) ‖z₁‖ = rayPoint (ρ u₁) r₁ := hz₁_eq
      rw [← hz1', hchart_dist z z₁ hz_mem hz₁_mem, hdq1, hd_eq]
      have : z - z₁ = (1 - t) • (z₀ - z₁) := by simp only [z]; module
      rw [this, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    have hz_arg_mem : a + z.arg ∈ Icc a b := by
      have hm := arg_mem_of_mem_closedSector hba_pos hz_mem
      exact ⟨by linarith only [hm.1], by linarith only [hm.2]⟩
    have hd1_z : dist (ρ u₀) (ρ (a + z.arg)) = d₁ := by
      have hsq : dist (rayPoint (ρ u₀) r₀) (rayPoint (ρ (a + z.arg)) ‖z‖) ^ 2 = dist p₀ q ^ 2 :=
        congrArg (· ^ 2) hzz0
      rw [dist_sq_rayPoint _ _ hr₀.le hz_pos.le, hq_dist (ρ u₀) r₀ hr₀.le, hrad_eq] at hsq
      have hcos_eq : cos (min π (dist (ρ u₀) (ρ (a + z.arg)))) = cos (min π d₁) := by
        have hpos : 0 < 2 * r₀ * ‖z‖ := by positivity
        nlinarith only [hsq, hpos]
      have h1 : min π (dist (ρ u₀) (ρ (a + z.arg))) = min π d₁ :=
        strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
          ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩ hcos_eq
      have hlt_z : dist (ρ u₀) (ρ (a + z.arg)) < π := by
        rw [hρ u₀ hu₀ _ hz_arg_mem]
        exact (abs_le.mpr ⟨by linarith only [hu₀.1, hz_arg_mem.2],
          by linarith only [hu₀.2, hz_arg_mem.1]⟩).trans_lt hba_lt_π
      rw [min_eq_right hlt_z.le, min_eq_right (by linarith only [hd1_eq, pi_pos])] at h1
      exact h1
    by_cases hd0 : d = 0
    · have hd10 : d₁ = 0 := by linarith only [hsum_eq, hd0, dist_nonneg (x := ρ u₀) (y := θ), dist_nonneg (x := ρ u₁) (y := θ)]
      have h1 : θ = ρ u₀ := (dist_eq_zero.mp hd10).symm
      have h2 : ρ (a + z.arg) = ρ u₀ := (dist_eq_zero.mp (hd1_z.trans hd10)).symm
      rw [h1, h2]
    · have hd_pos : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hd_lt_δ : d < δ := by
        rw [hd_u]
        exact (abs_le.mpr ⟨by linarith only [hu₀.1, hu₁.2], by linarith only [hu₀.2, hu₁.1]⟩).trans_lt hba
      obtain ⟨α₁, hα₁, hα₁_hit⟩ :=
        exists_geodesic_through_of_dist_add G.geodesic (by simpa only [d, d₁, d₂, dist_comm (ρ u₁) θ] using hsum_eq)
      let α₂ : ℝ → Γ := fun s ↦ ρ ((1 - s) * u₀ + s * u₁)
      have hα₂ : IsGeodesicBetween α₂ (ρ u₀) (ρ u₁) := by
        refine ⟨⟨fun s hs s' hs' ↦ ?_⟩, by simp [α₂], by simp [α₂]⟩
        have hm (x : ℝ) (hx : x ∈ Icc 0 1) : (1 - x) * u₀ + x * u₁ ∈ Icc a b :=
          ⟨by nlinarith only [hx.1, hx.2, hu₀.1, hu₁.1], by nlinarith only [hx.1, hx.2, hu₀.2, hu₁.2]⟩
        simp only [α₂, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
        rw [hρ _ (hm s hs) _ (hm s' hs'), hρ u₀ hu₀ u₁ hu₁,
          show (1 - s) * u₀ + s * u₁ - ((1 - s') * u₀ + s' * u₁) = (s' - s) * (u₀ - u₁) by ring,
          abs_mul]
      have heq_α := G.short_geodesic_unique hvert hd_lt_δ hα₁ hα₂
      have hs_mem : d₁ / d ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hd_pos.le,
        (div_le_one hd_pos).mpr (by linarith only [hsum_eq, dist_nonneg (x := ρ u₁) (y := θ)])⟩
      have hθ_on_ρ : θ = α₂ (d₁ / d) := hα₁_hit.symm.trans (heq_α hs_mem)
      have hd2_z : dist (ρ (a + z.arg)) (ρ u₁) = d₂ := by
        have hsq : dist (rayPoint (ρ (a + z.arg)) ‖z‖) (rayPoint (ρ u₁) r₁) ^ 2 = dist q p₁ ^ 2 :=
          congrArg (· ^ 2) hzz1
        rw [dist_sq_rayPoint _ _ hz_pos.le hr₁.le, dist_comm q p₁, hq_dist (ρ u₁) r₁ hr₁.le,
          hrad_eq] at hsq
        have hcos_eq : cos (min π (dist (ρ (a + z.arg)) (ρ u₁))) = cos (min π d₂) := by
          have hpos : 0 < 2 * ‖z‖ * r₁ := by positivity
          nlinarith only [hsq, hpos]
        have h1 : min π (dist (ρ (a + z.arg)) (ρ u₁)) = min π d₂ :=
          strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
            ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩ hcos_eq
        have hlt_z : dist (ρ (a + z.arg)) (ρ u₁) < π := by
          rw [hρ _ hz_arg_mem u₁ hu₁]
          exact (abs_le.mpr ⟨by linarith only [hz_arg_mem.1, hu₁.2],
            by linarith only [hz_arg_mem.2, hu₁.1]⟩).trans_lt hba_lt_π
        rw [min_eq_right hlt_z.le, min_eq_right (by linarith only [hd2_eq, pi_pos])] at h1
        exact h1
      obtain ⟨α₃, hα₃, hα₃_hit⟩ :=
        exists_geodesic_through_of_dist_add (p := ρ u₀) (q := ρ (a + z.arg)) (r := ρ u₁)
          G.geodesic (by rw [hd1_z, hd2_z, hsum_eq])
      have heq_α3 := G.short_geodesic_unique hvert hd_lt_δ hα₃ hα₂
      have hz_on_ρ : ρ (a + z.arg) = α₂ (d₁ / d) := by
        have hparam : dist (ρ u₀) (ρ (a + z.arg)) / dist (ρ u₀) (ρ u₁) = d₁ / d := by
          rw [hd1_z]
        rw [← hparam]
        exact hα₃_hit.symm.trans (heq_α3 (hparam.symm ▸ hs_mem))
      rw [hθ_on_ρ, hz_on_ρ]
  rw [hq_eq, hrad_eq, hθ_eq]

end ShortGeodesicUniqueness

/-! ### Section 4: Longest-common-prefix local isometry & local-to-global convexity -/

section LocalIsometryAndConvexity

variable {Γ : Type*} [MetricSpace Γ]

/-- The joined arc of two geodesics `η_x, η_w` after their common prefix of length `s_star`. -/
noncomputable def joinedArc (η_x η_w : ℝ → Γ) (s_star u : ℝ) : Γ :=
  if u ≤ 0 then η_x (s_star - u) else η_w (s_star + u)

/-- Given two unit-speed geodesics `η_x : [0, L_x] → Γ` and `η_w : [0, L_w] → Γ` with the same
starting point `η_x 0 = η_w 0`, let `s_*` be their longest common prefix length and let
`ρ = joinedArc η_x η_w s_*`.
Then `ρ` is a **local isometry** on `[-(L_x - s_*), L_w - s_*]`! -/
theorem FiniteMetricLink.localIsometry_longest_prefix (G : FiniteMetricLink Γ)
    {L_x L_w : ℝ} (hLx : 0 ≤ L_x) (hLw : 0 ≤ L_w)
    {η_x η_w : ℝ → Γ}
    (hηx : ∀ s ∈ Icc 0 L_x, ∀ t ∈ Icc 0 L_x, dist (η_x s) (η_x t) = |s - t|)
    (hηw : ∀ s ∈ Icc 0 L_w, ∀ t ∈ Icc 0 L_w, dist (η_w s) (η_w t) = |s - t|)
    (hstart : η_x 0 = η_w 0) :
    ∃ s_star : ℝ, s_star ∈ Icc 0 (min L_x L_w) ∧
      (∀ t ∈ Icc 0 s_star, η_x t = η_w t) ∧
      (∀ u ∈ Icc (-(L_x - s_star)) (L_w - s_star),
        ∃ ε > 0, ∀ u₁ ∈ Icc (-(L_x - s_star)) (L_w - s_star) ∩ Ioo (u - ε) (u + ε),
          ∀ u₂ ∈ Icc (-(L_x - s_star)) (L_w - s_star) ∩ Ioo (u - ε) (u + ε),
            dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) = |u₁ - u₂|) ∧
      (∀ u ∈ Icc (-(L_x - s_star)) (L_w - s_star),
        dist (η_x 0) (joinedArc η_x η_w s_star u) ≤ s_star + |u|) ∧
      (∀ u₁ ∈ Icc (-(L_x - s_star)) (L_w - s_star),
        ∀ u₂ ∈ Icc (-(L_x - s_star)) (L_w - s_star),
          dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) ≤ |u₁ - u₂|) := by
  let S : Set ℝ := {s ∈ Icc 0 (min L_x L_w) | ∀ t ∈ Icc 0 s, η_x t = η_w t}
  have h0S : 0 ∈ S := ⟨⟨le_rfl, le_min hLx hLw⟩, fun t ht ↦ by
    have : t = 0 := le_antisymm ht.2 ht.1; exact this ▸ hstart⟩
  have hS_bdd : BddAbove S := ⟨min L_x L_w, fun s hs ↦ hs.1.2⟩
  let s_star := sSup S
  have hs_lo : 0 ≤ s_star := le_csSup hS_bdd h0S
  have hs_hi : s_star ≤ min L_x L_w := csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2
  have hs_Lx : s_star ≤ L_x := hs_hi.trans (min_le_left _ _)
  have hs_Lw : s_star ≤ L_w := hs_hi.trans (min_le_right _ _)
  -- Continuity of `η_x` and `η_w` on their domains
  have hcont_x : ContinuousOn η_x (Icc 0 L_x) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb ↦ by
      simp [hηx a ha b hb, Real.dist_eq]).continuousOn
  have hcont_w : ContinuousOn η_w (Icc 0 L_w) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb ↦ by
      simp [hηw a ha b hb, Real.dist_eq]).continuousOn
  have hagree : ∀ t ∈ Icc 0 s_star, η_x t = η_w t := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · -- `t = s_star`: approximate from below in `S` by continuity
      by_contra hne
      have hpos : 0 < dist (η_x s_star) (η_w s_star) := dist_pos.mpr hne
      obtain ⟨s, hsS, hs_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩
        (show s_star - dist (η_x s_star) (η_w s_star) / 3 < s_star by linarith only [hpos])
      have hs_le : s ≤ s_star := le_csSup hS_bdd hsS
      have hxs : η_x s = η_w s := hsS.2 s ⟨hsS.1.1, le_rfl⟩
      have hx_d : dist (η_x s_star) (η_x s) = s_star - s := by
        rw [hηx s_star ⟨hs_lo, hs_Lx⟩ s ⟨hsS.1.1, hs_le.trans hs_Lx⟩, abs_of_nonneg (sub_nonneg.mpr hs_le)]
      have hw_d : dist (η_w s) (η_w s_star) = s_star - s := by
        rw [hηw s ⟨hsS.1.1, hs_le.trans hs_Lw⟩ s_star ⟨hs_lo, hs_Lw⟩, abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub]
      have htri := dist_triangle (η_x s_star) (η_x s) (η_w s_star)
      rw [hx_d, hxs, hw_d] at htri
      linarith only [htri, hs_gt, hpos]
    · obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
      exact hsS.2 t ⟨ht.1, hts.le⟩
  have hρ_zero : joinedArc η_x η_w s_star 0 = η_x s_star := by simp [joinedArc]
  have hρ_zero_w : joinedArc η_x η_w s_star 0 = η_w s_star := hρ_zero.trans (hagree s_star ⟨hs_lo, le_rfl⟩)
  have hρ_nonpos (u : ℝ) (hu : u ≤ 0) : joinedArc η_x η_w s_star u = η_x (s_star - u) := by
    simp [joinedArc, hu]
  have hρ_nonneg (u : ℝ) (hu : 0 ≤ u) : joinedArc η_x η_w s_star u = η_w (s_star + u) := by
    rcases hu.eq_or_lt with rfl | hpos
    · simpa only [add_zero] using hρ_zero_w
    · simp [joinedArc, hpos.not_ge]
  refine ⟨s_star, ⟨hs_lo, hs_hi⟩, hagree, ?_, ?_, ?_⟩
  · -- Local isometry at every `u ∈ [-(L_x - s_star), L_w - s_star]`
    intro u hu
    rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
    · refine ⟨-u, neg_pos.mpr hu_neg, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
      have h1_le : u₁ ≤ 0 := by linarith only [hu₁.2.2]
      have h2_le : u₂ ≤ 0 := by linarith only [hu₂.2.2]
      rw [hρ_nonpos u₁ h1_le, hρ_nonpos u₂ h2_le,
        hηx (s_star - u₁) ⟨by linarith only [hs_lo, h1_le], by linarith only [hu₁.1.1]⟩
            (s_star - u₂) ⟨by linarith only [hs_lo, h2_le], by linarith only [hu₂.1.1]⟩,
        show s_star - u₁ - (s_star - u₂) = -(u₁ - u₂) by ring, abs_neg]
    · -- The junction `u = 0`!
      obtain ⟨δ, hδ_pos, _, hvert, hedge⟩ := G.exists_short_unique_radius
      -- Handle degenerate cases where `s_star = L_x` or `s_star = L_w`
      by_cases hLx_eq : L_x - s_star = 0
      · refine ⟨1, zero_lt_one, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        have h1 : 0 ≤ u₁ := by linarith only [hu₁.1.1, hLx_eq]
        have h2 : 0 ≤ u₂ := by linarith only [hu₂.1.1, hLx_eq]
        rw [hρ_nonneg u₁ h1, hρ_nonneg u₂ h2,
          hηw (s_star + u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.1.2]⟩
              (s_star + u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1.2]⟩,
          add_sub_add_left_eq_sub]
      by_cases hLw_eq : L_w - s_star = 0
      · refine ⟨1, zero_lt_one, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        have h1 : u₁ ≤ 0 := by linarith only [hu₁.1.2, hLw_eq]
        have h2 : u₂ ≤ 0 := by linarith only [hu₂.1.2, hLw_eq]
        rw [hρ_nonpos u₁ h1, hρ_nonpos u₂ h2,
          hηx (s_star - u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.1.1]⟩
              (s_star - u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1.1]⟩,
          show s_star - u₁ - (s_star - u₂) = -(u₁ - u₂) by ring, abs_neg]
      have hLx_rem : 0 < L_x - s_star := lt_of_le_of_ne (sub_nonneg.mpr hs_Lx) (Ne.symm hLx_eq)
      have hLw_rem : 0 < L_w - s_star := lt_of_le_of_ne (sub_nonneg.mpr hs_Lw) (Ne.symm hLw_eq)
      set p := η_x s_star
      have hp_w : η_w s_star = p := (hagree s_star ⟨hs_lo, le_rfl⟩).symm
      -- Key maximality fact: no `ε > 0` can satisfy `∀ t ∈ [0, ε], η_x (s_* + t) = η_w (s_* + t)`
      have hmax : ∀ ε > 0, ε ≤ min (L_x - s_star) (L_w - s_star) →
          ∃ t ∈ Ioc 0 ε, η_x (s_star + t) ≠ η_w (s_star + t) := by
        intro ε hε hε_le
        by_contra h
        push Not at h
        have hmem : s_star + ε ∈ S := by
          refine ⟨⟨by linarith only [hs_lo, hε], le_min (by linarith only [hε_le, min_le_left (L_x - s_star) (L_w - s_star)])
            (by linarith only [hε_le, min_le_right (L_x - s_star) (L_w - s_star)])⟩, fun t ht ↦ ?_⟩
          rcases le_total t s_star with hle | hge
          · exact hagree t ⟨ht.1, hle⟩
          · rcases hge.eq_or_lt with rfl | hgt
            · exact hagree s_star ⟨hs_lo, le_rfl⟩
            · have := h (t - s_star) ⟨sub_pos.mpr hgt, by linarith only [ht.2]⟩
              simpa only [add_sub_cancel] using this
        have := le_csSup hS_bdd hmem
        linarith only [this, hε]
      rcases G.cover p with hp_v | ⟨i, hpi⟩
      · -- `p` is a vertex of `G`!
        let ε := min (δ / 3) (min (L_x - s_star) (L_w - s_star))
        have hε_pos : 0 < ε := lt_min (by positivity) (lt_min hLx_rem hLw_rem)
        have hε_δ : 3 * ε ≤ δ := by have : ε ≤ δ / 3 := min_le_left _ _; linarith
        have hε_Lx : s_star + ε ≤ L_x := by
          have : ε ≤ L_x - s_star := (min_le_right _ _).trans (min_le_left _ _); linarith
        have hε_Lw : s_star + ε ≤ L_w := by
          have : ε ≤ L_w - s_star := (min_le_right _ _).trans (min_le_right _ _); linarith
        have hex_edge (η : ℝ → Γ) {L : ℝ} (hsL : s_star + ε ≤ L) (hη0 : η s_star = p)
            (hη : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, dist (η a) (η b) = |a - b|) :
            ∃ i₀ : G.Edge, (∀ t ∈ Ioc 0 ε, η (s_star + t) ∈ (G.edge i₀).interiorPoints) ∧
              (p = (G.edge i₀).arc 0 ∨ p = (G.edge i₀).arc (G.edge i₀).length) := by
          have hno_v (t : ℝ) (ht : t ∈ Ioc 0 ε) : η (s_star + t) ∉ G.vertices := by
            intro hv
            have hd := hη (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
              s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
            rw [hη0, add_sub_cancel_left, abs_of_pos ht.1] at hd
            have hne : η (s_star + t) ≠ p := fun heq ↦ by rw [heq, dist_self] at hd; linarith only [hd, ht.1]
            have h2 := hvert _ hv _ hp_v hne
            linarith only [h2, hd, ht.2, hε_δ, hε_pos]
          obtain ⟨i₀, hi₀⟩ := (G.cover (η (s_star + ε))).resolve_left (hno_v ε ⟨hε_pos, le_rfl⟩)
          have hstay : ∀ t ∈ Ioc 0 ε, η (s_star + t) ∈ (G.edge i₀).interiorPoints := by
            intro t ht
            by_contra hnot
            have hnot_pts : η (s_star + t) ∉ (G.edge i₀).points := by
              intro hpts
              rcases (G.edge i₀).cases_mem hpts with h | h | hint
              · exact hno_v t ht (h ▸ (G.ends i₀).1)
              · exact hno_v t ht (h ▸ (G.ends i₀).2)
              · exact hnot hint
            have hcont_seg : ContinuousOn (fun u ↦ η (s_star + ((1 - u) * ε + u * t))) (Icc 0 1) := by
              apply (LipschitzOnWith.of_dist_le_mul (K := ⟨ε, hε_pos.le⟩) fun a ha b hb ↦ ?_).continuousOn
              have ha' : s_star + ((1 - a) * ε + a * t) ∈ Icc 0 L :=
                ⟨by nlinarith [hs_lo, ha.1, ha.2, hε_pos, ht.1], by nlinarith [hsL, ha.1, ha.2, ht.2]⟩
              have hb' : s_star + ((1 - b) * ε + b * t) ∈ Icc 0 L :=
                ⟨by nlinarith [hs_lo, hb.1, hb.2, hε_pos, ht.1], by nlinarith [hsL, hb.1, hb.2, ht.2]⟩
              rw [hη _ ha' _ hb', Real.dist_eq,
                show s_star + ((1 - a) * ε + a * t) - (s_star + ((1 - b) * ε + b * t)) = (a - b) * (t - ε) by ring,
                abs_mul]
              have hle : |t - ε| ≤ ε := by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith only [ht.1]
              change |a - b| * |t - ε| ≤ ε * |a - b|
              rw [mul_comm ε]
              exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
            obtain ⟨u, hu, hu_end⟩ := G.edge_exit i₀ hcont_seg
              (by simpa using hi₀) (by simpa using hnot_pts)
            have ht_u : (1 - u) * ε + u * t ∈ Ioc 0 ε :=
              ⟨by rcases hu.1.eq_or_lt with rfl | hu0 <;> nlinarith [hu.2, hε_pos, ht.1],
               by nlinarith [hu.1, hu.2, ht.2]⟩
            rcases hu_end with h | h
            · exact hno_v _ ht_u (h ▸ (G.ends i₀).1)
            · exact hno_v _ ht_u (h ▸ (G.ends i₀).2)
          have hp_end : p = (G.edge i₀).arc 0 ∨ p = (G.edge i₀).arc (G.edge i₀).length := by
            have hpts : p ∈ (G.edge i₀).points := by
              have hlim : Tendsto (fun n : ℕ ↦ η (s_star + ε / ((n : ℝ) + 1))) atTop (𝓝 p) := by
                rw [Metric.tendsto_atTop]
                intro r hr
                obtain ⟨N, hN⟩ := exists_nat_gt (ε / r)
                refine ⟨N, fun n hn ↦ ?_⟩
                have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                have ht_le : ε / ((n : ℝ) + 1) ≤ ε :=
                  div_le_self hε_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                rw [← hη0, hη (s_star + ε / ((n : ℝ) + 1))
                  ⟨by linarith only [hs_lo, div_pos hε_pos hpos_n], by linarith only [ht_le, hsL]⟩
                  s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩,
                  add_sub_cancel_left, abs_of_pos (div_pos hε_pos hpos_n)]
                rw [div_lt_iff₀ hpos_n]
                have hN' : ε / r < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
                exact (div_lt_iff₀ hr).mp hN' |> fun h ↦ by linarith only [h]
              exact (G.edge i₀).compact.isClosed.mem_of_tendsto hlim <|
                Filter.Eventually.of_forall fun n ↦
                  (G.edge i₀).interior_subset (hstay _ ⟨div_pos hε_pos (by positivity),
                    div_le_self hε_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
            rcases (G.edge i₀).cases_mem hpts with h | h | hint
            · exact Or.inl h
            · exact Or.inr h
            · exact (Set.disjoint_left.mp (G.no_vertex i₀) hp_v hint).elim
          exact ⟨i₀, hstay, hp_end⟩
        obtain ⟨i₁, hi₁, hp_end₁⟩ := hex_edge η_x hε_Lx rfl hηx
        obtain ⟨i₂, hi₂, _⟩ := hex_edge η_w hε_Lw hp_w hηw
        have hi_ne : i₁ ≠ i₂ := by
          intro heq
          subst heq
          obtain ⟨t, ht, hne⟩ := hmax ε hε_pos (min_le_right _ _)
          obtain ⟨s₁, hs₁, h1⟩ := hi₁ t ht
          obtain ⟨s₂, hs₂, h2⟩ := hi₂ t ht
          have hd1 : dist p (η_x (s_star + t)) = t := by
            rw [hηx s_star ⟨hs_lo, hs_Lx⟩ (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hε_Lx]⟩,
              show s_star - (s_star + t) = -t by ring, abs_neg, abs_of_pos ht.1]
          have hd2 : dist p (η_w (s_star + t)) = t := by
            rw [← hp_w, hηw s_star ⟨hs_lo, hs_Lw⟩ (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hε_Lw]⟩,
              show s_star - (s_star + t) = -t by ring, abs_neg, abs_of_pos ht.1]
          rcases hp_end₁ with hp0 | hpL
          · rw [hp0, ← h1, (G.edge i₁).arclength 0 ⟨le_rfl, (G.edge i₁).positive.le⟩ s₁ (Ioo_subset_Icc_self hs₁),
              zero_sub, abs_neg, abs_of_pos hs₁.1] at hd1
            rw [hp0, ← h2, (G.edge i₁).arclength 0 ⟨le_rfl, (G.edge i₁).positive.le⟩ s₂ (Ioo_subset_Icc_self hs₂),
              zero_sub, abs_neg, abs_of_pos hs₂.1] at hd2
            exact hne (by rw [← h1, ← h2, hd1, hd2])
          · rw [hpL, ← h1, (G.edge i₁).arclength _ ⟨(G.edge i₁).positive.le, le_rfl⟩ s₁ (Ioo_subset_Icc_self hs₁),
              abs_of_pos (sub_pos.mpr hs₁.2)] at hd1
            rw [hpL, ← h2, (G.edge i₁).arclength _ ⟨(G.edge i₁).positive.le, le_rfl⟩ s₂ (Ioo_subset_Icc_self hs₂),
              abs_of_pos (sub_pos.mpr hs₂.2)] at hd2
            have hs_eq : s₁ = s₂ := by linarith only [hd1, hd2]
            exact hne (by rw [← h1, ← h2, hs_eq])
        refine ⟨ε, hε_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
        · simpa only [dist_comm, abs_sub_comm] using this u₂ hu₂ u₁ hu₁ (le_of_not_ge hle)
        by_cases h2 : u₂ ≤ 0
        · rw [hρ_nonpos u₁ (hle.trans h2), hρ_nonpos u₂ h2,
            hηx (s_star - u₁) ⟨by linarith only [hs_lo, hle, h2], by linarith only [hu₁.1.1]⟩
                (s_star - u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1.1]⟩,
            show s_star - u₁ - (s_star - u₂) = -(u₁ - u₂) by ring, abs_neg]
        · push Not at h2
          by_cases h1 : 0 ≤ u₁
          · rw [hρ_nonneg u₁ h1, hρ_nonneg u₂ h2.le,
              hηw (s_star + u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.1.2]⟩
                  (s_star + u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1.2]⟩,
              add_sub_add_left_eq_sub]
          · push Not at h1
            -- `u₁ ∈ (-ε, 0)` in `edge i₁`, `u₂ ∈ (0, ε)` in `edge i₂`: any geodesic exits `i₁` at `p`!
            have h1_mem : -u₁ ∈ Ioc 0 ε := ⟨neg_pos.mpr h1, by linarith only [hu₁.2.1]⟩
            have h2_mem : u₂ ∈ Ioc 0 ε := ⟨h2, by linarith only [hu₂.2.2]⟩
            have hρ1_int : joinedArc η_x η_w s_star u₁ ∈ (G.edge i₁).interiorPoints := by
              rw [hρ_nonpos u₁ h1.le, show s_star - u₁ = s_star + (-u₁) by ring]
              exact hi₁ (-u₁) h1_mem
            have hρ2_int : joinedArc η_x η_w s_star u₂ ∈ (G.edge i₂).interiorPoints := by
              rw [hρ_nonneg u₂ h2.le]
              exact hi₂ u₂ h2_mem
            have hρ2_not : joinedArc η_x η_w s_star u₂ ∉ (G.edge i₁).points := by
              intro hpts
              rcases (G.edge i₁).cases_mem hpts with h | h | hint
              · exact Set.disjoint_left.mp (G.no_vertex i₂) (h ▸ (G.ends i₁).1) hρ2_int
              · exact Set.disjoint_left.mp (G.no_vertex i₂) (h ▸ (G.ends i₁).2) hρ2_int
              · exact Set.disjoint_left.mp (G.disjoint i₁ i₂ hi_ne) hint hρ2_int
            obtain ⟨γ, hγ⟩ := G.geodesic.exists_geodesic (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂)
            have hγ_cont : ContinuousOn γ (Icc 0 1) :=
              (LipschitzOnWith.of_dist_le_mul (K := ⟨dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂), dist_nonneg⟩) fun a ha b hb ↦ by
                rw [hγ.1.dist_eq a ha b hb, hγ.2.1, hγ.2.2, Real.dist_eq, abs_sub_comm]
                exact le_of_eq (mul_comm _ _)).continuousOn
            obtain ⟨t, ht, ht_end⟩ := G.edge_exit i₁ hγ_cont
              (by simpa [hγ.2.1] using hρ1_int) (by simpa [hγ.2.2] using hρ2_not)
            have hvt : γ t ∈ G.vertices := by
              rcases ht_end with h | h
              · exact h ▸ (G.ends i₁).1
              · exact h ▸ (G.ends i₁).2
            have hd1p : dist (joinedArc η_x η_w s_star u₁) p = -u₁ := by
              rw [hρ_nonpos u₁ h1.le, hηx (s_star - u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.1.1]⟩
                s_star ⟨hs_lo, hs_Lx⟩, show s_star - u₁ - s_star = -u₁ by ring, abs_of_pos (neg_pos.mpr h1)]
            have hd2p : dist p (joinedArc η_x η_w s_star u₂) = u₂ := by
              rw [← hp_w, hρ_nonneg u₂ h2.le, hηw s_star ⟨hs_lo, hs_Lw⟩
                (s_star + u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1.2]⟩,
                show s_star - (s_star + u₂) = -u₂ by ring, abs_neg, abs_of_pos h2]
            have hγt_eq_p : γ t = p := by
              by_contra hne
              have h2δ := hvert (γ t) hvt p hp_v hne
              have hd_12 : dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) ≤ (-u₁) + u₂ := by
                calc dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂)
                    ≤ dist (joinedArc η_x η_w s_star u₁) p + dist p (joinedArc η_x η_w s_star u₂) := dist_triangle _ _ _
                  _ = (-u₁) + u₂ := by rw [hd1p, hd2p]
              have hd_1t : dist (joinedArc η_x η_w s_star u₁) (γ t) ≤ dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) := by
                rw [← hγ.2.1, hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht, hγ.2.1, hγ.2.2,
                  abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero]
                exact (mul_le_mul_of_nonneg_right ht.2 dist_nonneg).trans_eq (one_mul _)
              have htri := dist_triangle (γ t) (joinedArc η_x η_w s_star u₁) p
              rw [dist_comm (γ t) (joinedArc η_x η_w s_star u₁)] at htri
              linarith only [h2δ, htri, hd_1t, hd_12, hd1p, h1_mem.2, h2_mem.2, hε_δ, hε_pos]
            have hge : (-u₁) + u₂ ≤ dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) := by
              have h1 := hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
              have h2' := hγ.1.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩
              rw [hγ.2.1, hγ.2.2, hγt_eq_p, hd1p, abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at h1
              rw [hγ.2.1, hγ.2.2, hγt_eq_p, hd2p, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h2'
              linarith only [h1, h2']
            have hle' : dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) ≤ (-u₁) + u₂ := by
              calc dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂)
                  ≤ dist (joinedArc η_x η_w s_star u₁) p + dist p (joinedArc η_x η_w s_star u₂) := dist_triangle _ _ _
                _ = (-u₁) + u₂ := by rw [hd1p, hd2p]
            have habs : |u₁ - u₂| = (-u₁) + u₂ := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
            linarith only [hge, hle', habs]
      · -- `p ∈ (G.edge i).interiorPoints`!
        obtain ⟨t_p, ht_p, hp_arc⟩ := hpi
        let ε := min (min t_p ((G.edge i).length - t_p) / 2) (min (L_x - s_star) (L_w - s_star))
        have hε_pos : 0 < ε := lt_min (half_pos (lt_min ht_p.1 (sub_pos.mpr ht_p.2))) (lt_min hLx_rem hLw_rem)
        have hε_hi : t_p + ε < (G.edge i).length := by
          have h1 : ε ≤ ((G.edge i).length - t_p) / 2 :=
            (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          linarith only [h1, ht_p.2]
        have hε_lo' : 0 < t_p - ε := by
          have h1 : ε ≤ t_p / 2 :=
            (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          linarith only [h1, ht_p.1]
        have hε_Lx : s_star + ε ≤ L_x := by
          have : ε ≤ L_x - s_star := (min_le_right _ _).trans (min_le_left _ _); linarith
        have hε_Lw : s_star + ε ≤ L_w := by
          have : ε ≤ L_w - s_star := (min_le_right _ _).trans (min_le_right _ _); linarith
        -- Helper: any unit-speed geodesic starting at `p` for time `ε` equals `arc (t_p + σ * t)` with `σ = ±1`!
        have hex_sign (η : ℝ → Γ) {L : ℝ} (hsL : s_star + ε ≤ L) (hη0 : η s_star = p)
            (hη : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, dist (η a) (η b) = |a - b|) :
            ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
              ∀ t ∈ Icc 0 ε, η (s_star + t) = (G.edge i).arc (t_p + σ * t) := by
          have hstay (t : ℝ) (ht : t ∈ Icc 0 ε) : η (s_star + t) ∈ (G.edge i).interiorPoints := by
            by_contra hnot
            have hnot_pts : η (s_star + t) ∉ (G.edge i).points := by
              intro hpts
              rcases (G.edge i).cases_mem hpts with h | h | hint
              · have hd := hη s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
                  (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
                rw [hη0, ← hp_arc, h, (G.edge i).arclength t_p (Ioo_subset_Icc_self ht_p) 0 ⟨le_rfl, (G.edge i).positive.le⟩,
                  sub_zero, abs_of_pos ht_p.1, show s_star - (s_star + t) = -t by ring, abs_neg,
                  abs_of_nonneg ht.1] at hd
                linarith only [hd, ht.2, hε_lo']
              · have hd := hη s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
                  (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
                rw [hη0, ← hp_arc, h, (G.edge i).arclength t_p (Ioo_subset_Icc_self ht_p) _ ⟨(G.edge i).positive.le, le_rfl⟩,
                  abs_of_nonpos (sub_nonpos.mpr ht_p.2.le), show s_star - (s_star + t) = -t by ring,
                  abs_neg, abs_of_nonneg ht.1] at hd
                linarith only [hd, ht.2, hε_hi]
              · exact hnot hint
            have hcont_seg : ContinuousOn (fun u ↦ η (s_star + u * t)) (Icc 0 1) := by
              apply (LipschitzOnWith.of_dist_le_mul (K := ⟨t, ht.1⟩) fun a ha b hb ↦ ?_).continuousOn
              have ha' : s_star + a * t ∈ Icc 0 L :=
                ⟨by nlinarith [hs_lo, ha.1, ht.1], by nlinarith [hsL, ha.2, ht.1, ht.2]⟩
              have hb' : s_star + b * t ∈ Icc 0 L :=
                ⟨by nlinarith [hs_lo, hb.1, ht.1], by nlinarith [hsL, hb.2, ht.1, ht.2]⟩
              rw [hη _ ha' _ hb', Real.dist_eq,
                show s_star + a * t - (s_star + b * t) = (a - b) * t by ring,
                abs_mul, abs_of_nonneg ht.1, mul_comm]
              exact le_rfl
            obtain ⟨u, hu, hu_end⟩ := G.edge_exit i hcont_seg
              (by rw [zero_mul, add_zero, hη0]; exact ⟨t_p, ht_p, hp_arc⟩)
              (by simpa using hnot_pts)
            have hd := hη s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
              (s_star + u * t) ⟨by nlinarith [hs_lo, hu.1, ht.1], by nlinarith [hsL, hu.2, ht.1, ht.2]⟩
            rw [hη0, ← hp_arc, show s_star - (s_star + u * t) = -(u * t) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg hu.1 ht.1)] at hd
            have hut_le : u * t ≤ ε := by nlinarith [hu.2, ht.1, ht.2]
            rcases hu_end with h | h
            · rw [h, (G.edge i).arclength t_p (Ioo_subset_Icc_self ht_p) 0 ⟨le_rfl, (G.edge i).positive.le⟩,
                sub_zero, abs_of_pos ht_p.1] at hd
              linarith only [hd, hut_le, hε_lo']
            · rw [h, (G.edge i).arclength t_p (Ioo_subset_Icc_self ht_p) _ ⟨(G.edge i).positive.le, le_rfl⟩,
                abs_of_nonpos (sub_nonpos.mpr ht_p.2.le)] at hd
              linarith only [hd, hut_le, hε_hi]
          -- Determine the sign `σ ∈ {1, -1}` from `t = ε`!
          obtain ⟨s_ε, hs_ε, hε_arc⟩ := hstay ε ⟨hε_pos.le, le_rfl⟩
          have hd_ε : |s_ε - t_p| = ε := by
            have hd := hη (s_star + ε) ⟨by linarith only [hs_lo, hε_pos], hsL⟩
              s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
            rw [hη0, ← hp_arc, ← hε_arc,
              (G.edge i).arclength s_ε (Ioo_subset_Icc_self hs_ε) t_p (Ioo_subset_Icc_self ht_p),
              add_sub_cancel_left, abs_of_pos hε_pos] at hd
            exact hd
          have hsign : s_ε = t_p + ε ∨ s_ε = t_p - ε := by
            rcases abs_cases (s_ε - t_p) with ⟨h1, _⟩ | ⟨h1, _⟩
            · left; linarith only [h1, hd_ε]
            · right; linarith only [h1, hd_ε]
          rcases hsign with hs_eq | hs_eq
          · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
            obtain ⟨s_t, hs_t, ht_arc⟩ := hstay t ht
            have hd1 : |s_t - t_p| = t := by
              have hd := hη (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
                s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
              rw [hη0, ← hp_arc, ← ht_arc,
                (G.edge i).arclength s_t (Ioo_subset_Icc_self hs_t) t_p (Ioo_subset_Icc_self ht_p),
                add_sub_cancel_left, abs_of_nonneg ht.1] at hd
              exact hd
            have hd2 : |s_t - (t_p + ε)| = ε - t := by
              have hd := hη (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
                (s_star + ε) ⟨by linarith only [hs_lo, hε_pos], hsL⟩
              rw [← ht_arc, ← hε_arc, hs_eq,
                (G.edge i).arclength s_t (Ioo_subset_Icc_self hs_t) (t_p + ε) (by rw [← hs_eq]; exact Ioo_subset_Icc_self hs_ε),
                show s_star + t - (s_star + ε) = -(ε - t) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd
              exact hd
            have hst_eq : s_t = t_p + 1 * t := by
              have hle1 := le_abs_self (s_t - t_p)
              have hle2 := le_abs_self ((t_p + ε) - s_t)
              rw [abs_sub_comm] at hle2
              linarith only [hle1, hle2, hd1, hd2]
            rw [← ht_arc, hst_eq]
          · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
            obtain ⟨s_t, hs_t, ht_arc⟩ := hstay t ht
            have hd1 : |t_p - s_t| = t := by
              have hd := hη s_star ⟨hs_lo, by linarith only [hε_pos, hsL]⟩
                (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
              rw [hη0, ← hp_arc, ← ht_arc,
                (G.edge i).arclength t_p (Ioo_subset_Icc_self ht_p) s_t (Ioo_subset_Icc_self hs_t),
                show s_star - (s_star + t) = -t by ring, abs_neg, abs_of_nonneg ht.1] at hd
              exact hd
            have hd2 : |s_t - (t_p - ε)| = ε - t := by
              have hd := hη (s_star + t) ⟨by linarith only [hs_lo, ht.1], by linarith only [ht.2, hsL]⟩
                (s_star + ε) ⟨by linarith only [hs_lo, hε_pos], hsL⟩
              rw [← ht_arc, ← hε_arc, hs_eq,
                (G.edge i).arclength s_t (Ioo_subset_Icc_self hs_t) (t_p - ε) (by rw [← hs_eq]; exact Ioo_subset_Icc_self hs_ε),
                show s_star + t - (s_star + ε) = -(ε - t) by ring, abs_neg,
                abs_of_nonneg (sub_nonneg.mpr ht.2)] at hd
              exact hd
            have hst_eq : s_t = t_p + (-1) * t := by
              have hle1 := le_abs_self (t_p - s_t)
              have hle2 := le_abs_self (s_t - (t_p - ε))
              linarith only [hle1, hle2, hd1, hd2]
            rw [← ht_arc, hst_eq]
        obtain ⟨σ_x, hσx, hηx_arc⟩ := hex_sign η_x hε_Lx rfl hηx
        obtain ⟨σ_w, hσw, hηw_arc⟩ := hex_sign η_w hε_Lw hp_w hηw
        have hσ_opp : σ_x = -σ_w := by
          rcases hσx with rfl | rfl <;> rcases hσw with rfl | rfl
          · obtain ⟨t, ht, hne⟩ := hmax ε hε_pos (min_le_right _ _)
            exact (hne (by rw [hηx_arc t ⟨ht.1.le, ht.2⟩, hηw_arc t ⟨ht.1.le, ht.2⟩])).elim
          · norm_num
          · norm_num
          · obtain ⟨t, ht, hne⟩ := hmax ε hε_pos (min_le_right _ _)
            exact (hne (by rw [hηx_arc t ⟨ht.1.le, ht.2⟩, hηw_arc t ⟨ht.1.le, ht.2⟩])).elim
        refine ⟨ε, hε_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        have hρ_eq (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : joinedArc η_x η_w s_star v = (G.edge i).arc (t_p + σ_w * v) := by
          by_cases hv0 : v ≤ 0
          · rw [hρ_nonpos v hv0, show s_star - v = s_star + (-v) by ring,
              hηx_arc (-v) ⟨neg_nonneg.mpr hv0, by linarith only [hv.1]⟩, hσ_opp]
            congr 1; ring
          · push Not at hv0
            rw [hρ_nonneg v hv0.le, hηw_arc v ⟨hv0.le, hv.2.le⟩]
        have hmem_i (v : ℝ) (hv : v ∈ Ioo (-ε) ε) : t_p + σ_w * v ∈ Icc 0 (G.edge i).length := by
          rcases hσw with rfl | rfl <;> exact ⟨by linarith only [hv.1, hv.2, hε_lo'], by linarith only [hv.1, hv.2, hε_hi]⟩
        have hu₁' : u₁ ∈ Ioo (-ε) ε := by simpa only [zero_sub, zero_add] using hu₁.2
        have hu₂' : u₂ ∈ Ioo (-ε) ε := by simpa only [zero_sub, zero_add] using hu₂.2
        rw [hρ_eq u₁ hu₁', hρ_eq u₂ hu₂', (G.edge i).arclength _ (hmem_i u₁ hu₁') _ (hmem_i u₂ hu₂'),
          show t_p + σ_w * u₁ - (t_p + σ_w * u₂) = σ_w * (u₁ - u₂) by ring, abs_mul]
        rcases hσw with rfl | rfl <;> simp
    · refine ⟨u, hu_pos, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
      have h1_ge : 0 ≤ u₁ := by linarith only [hu₁.2.1]
      have h2_ge : 0 ≤ u₂ := by linarith only [hu₂.2.1]
      rw [hρ_nonneg u₁ h1_ge, hρ_nonneg u₂ h2_ge,
        hηw (s_star + u₁) ⟨by linarith only [hs_lo, h1_ge], by linarith only [hu₁.1.2]⟩
            (s_star + u₂) ⟨by linarith only [hs_lo, h2_ge], by linarith only [hu₂.1.2]⟩,
        add_sub_add_left_eq_sub]
  · -- `dist (η_x 0) (ρ u) ≤ s_star + |u|`
    intro u hu
    by_cases hle : u ≤ 0
    · rw [hρ_nonpos u hle, abs_of_nonpos hle,
        hηx 0 ⟨le_rfl, hLx⟩ (s_star - u) ⟨by linarith only [hs_lo, hle], by linarith only [hu.1]⟩,
        zero_sub, abs_neg, abs_of_nonneg (by linarith only [hs_lo, hle])]
      linarith
    · push Not at hle
      rw [hρ_nonneg u hle.le, abs_of_pos hle, hstart,
        hηw 0 ⟨le_rfl, hLw⟩ (s_star + u) ⟨by linarith only [hs_lo, hle], by linarith only [hu.2]⟩,
        zero_sub, abs_neg, abs_of_nonneg (by linarith only [hs_lo, hle])]
  · -- 1-Lipschitzness of `ρ`
    intro u₁ hu₁ u₂ hu₂
    wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
    · simpa only [dist_comm, abs_sub_comm] using this u₂ hu₂ u₁ hu₁ (le_of_not_ge hle)
    by_cases h2 : u₂ ≤ 0
    · rw [hρ_nonpos u₁ (hle.trans h2), hρ_nonpos u₂ h2,
        hηx (s_star - u₁) ⟨by linarith only [hs_lo, hle, h2], by linarith only [hu₁.1]⟩
            (s_star - u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.1]⟩,
        show s_star - u₁ - (s_star - u₂) = -(u₁ - u₂) by ring, abs_neg]
    · push Not at h2
      by_cases h1 : u₁ ≤ 0
      · calc dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂)
            ≤ dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star 0) +
              dist (joinedArc η_x η_w s_star 0) (joinedArc η_x η_w s_star u₂) := dist_triangle _ _ _
          _ = (-u₁) + u₂ := by
              rw [hρ_nonpos u₁ h1, hρ_zero, hρ_nonneg u₂ h2.le,
                hηx (s_star - u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.1]⟩
                    s_star ⟨hs_lo, hs_Lx⟩,
                hagree s_star ⟨hs_lo, le_rfl⟩,
                hηw s_star ⟨hs_lo, hs_Lw⟩
                    (s_star + u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.2]⟩,
                show s_star - u₁ - s_star = -u₁ by ring,
                show s_star - (s_star + u₂) = -u₂ by ring,
                abs_of_nonneg (by linarith only [h1]), abs_neg, abs_of_pos h2]
          _ = |u₁ - u₂| := by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · push Not at h1
        rw [hρ_nonneg u₁ h1.le, hρ_nonneg u₂ h2.le,
          hηw (s_star + u₁) ⟨by linarith only [hs_lo, h1], by linarith only [hu₁.2]⟩
              (s_star + u₂) ⟨by linarith only [hs_lo, h2], by linarith only [hu₂.2]⟩,
          add_sub_add_left_eq_sub]

/-- **Local-to-global convexity on `[0, 1]`:** a real-valued function that is convex on a
neighborhood of every point in `[0, 1]` is globally convex on `[0, 1]`. -/
theorem convexOn_of_locally_convexOn {g : ℝ → ℝ}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ConvexOn ℝ (Icc 0 1 ∩ Ioo (t - ε) (t + ε)) g) :
    ConvexOn ℝ (Icc 0 1) g := by
  -- Use the Lebesgue number lemma on compact `Icc 0 1` to get a uniform scale `η > 0`
  choose ε hε_pos hε_conv using fun t : Icc (0 : ℝ) 1 ↦ hloc t.1 t.2
  have hcover : (Icc (0 : ℝ) 1) ⊆ ⋃ t : Icc (0 : ℝ) 1, Ioo (t.1 - ε t) (t.1 + ε t) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith only [hε_pos ⟨x, hx⟩], by linarith only [hε_pos ⟨x, hx⟩]⟩
  obtain ⟨η, hη_pos, hη_le⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun t : Icc (0 : ℝ) 1 ↦ isOpen_Ioo) hcover
  -- Secant slope monotonicity for any triple `u < v < w` in `[0, 1]` with `w - u < η`
  have htriple {u v w : ℝ} (hu : u ∈ Icc 0 1) (hw : w ∈ Icc 0 1)
      (huv : u < v) (hvw : v < w) (hspan : w - u < η) :
      (g v - g u) / (v - u) ≤ (g w - g v) / (w - v) := by
    obtain ⟨t, ht_sub⟩ := hη_le u hu
    have hu_in : u ∈ Icc 0 1 ∩ Ioo (t.1 - ε t) (t.1 + ε t) :=
      ⟨hu, ht_sub (Metric.mem_ball_self hη_pos)⟩
    have hw_in : w ∈ Icc 0 1 ∩ Ioo (t.1 - ε t) (t.1 + ε t) :=
      ⟨hw, ht_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; exact hspan)⟩
    have hθ_nn : 0 ≤ (v - u) / (w - u) := div_nonneg (by linarith) (by linarith)
    have h1θ_nn : 0 ≤ (w - v) / (w - u) := div_nonneg (by linarith) (by linarith)
    have hsum : (w - v) / (w - u) + (v - u) / (w - u) = 1 := by field_simp [show w - u ≠ 0 by linarith]; ring
    have hv_eq : ((w - v) / (w - u)) • u + ((v - u) / (w - u)) • w = v := by
      simp only [smul_eq_mul]; field_simp [show w - u ≠ 0 by linarith]; ring
    have hcv := (hε_conv t).2 hu_in hw_in h1θ_nn hθ_nn hsum
    rw [hv_eq] at hcv
    simp only [smul_eq_mul] at hcv
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hwu : 0 < w - u := by linarith
    have hcv' : (w - u) * g v ≤ (w - v) * g u + (v - u) * g w := by
      have := mul_le_mul_of_nonneg_left hcv hwu.le
      field_simp [hwu.ne'] at this
      linarith only [this]
    nlinarith [hcv']
  -- Prove global secant-slope monotonicity for ANY `x < y < z` in `[0, 1]` via uniform grid
  have hglobal {x y z : ℝ} (hx : x ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hxy : x < y) (hyz : y < z) :
      (g y - g x) / (y - x) ≤ (g z - g y) / (z - y) := by
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt (2 * (y - x) / η)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * (z - y) / η)
    let m₁ : ℕ := M₁ + 1
    let m₂ : ℕ := M₂ + 1
    have hm₁_pos : (0 : ℝ) < m₁ := by positivity
    have hm₂_pos : (0 : ℝ) < m₂ := by positivity
    let d₁ := (y - x) / m₁
    let d₂ := (z - y) / m₂
    have hd₁_pos : 0 < d₁ := div_pos (by linarith) hm₁_pos
    have hd₂_pos : 0 < d₂ := div_pos (by linarith) hm₂_pos
    have hd₁_lt : d₁ < η / 2 := by
      rw [div_lt_div_iff₀ hm₁_pos (by norm_num)]
      have h1 : 2 * (y - x) / η < (m₁ : ℝ) := lt_of_lt_of_le hM₁ (by exact_mod_cast Nat.le_succ M₁)
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith only [this]
    have hd₂_lt : d₂ < η / 2 := by
      rw [div_lt_div_iff₀ hm₂_pos (by norm_num)]
      have h1 : 2 * (z - y) / η < (m₂ : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast Nat.le_succ M₂)
      have := (div_lt_iff₀ hη_pos).mp h1
      linarith only [this]
    let u : ℕ → ℝ := fun k ↦ if k ≤ m₁ then x + k * d₁ else y + (k - m₁) * d₂
    have hu_mem (k : ℕ) (hk : k ≤ m₁ + m₂) : u k ∈ Icc 0 1 := by
      dsimp only [u]
      split_ifs with h1
      · have hle : (k : ℝ) * d₁ ≤ y - x := by
          have : (k : ℝ) ≤ m₁ := by exact_mod_cast h1
          have := mul_le_mul_of_nonneg_right this hd₁_pos.le
          rwa [mul_div_cancel₀ _ hm₁_pos.ne'] at this
        exact ⟨by nlinarith [hx.1, hd₁_pos], by linarith only [hle, hyz, hz.2]⟩
      · have hk_gt : (m₁ : ℝ) < k := by exact_mod_cast Nat.lt_of_not_ge h1
        have hk_le : (k : ℝ) - m₁ ≤ m₂ := by
          have : (k : ℝ) ≤ m₁ + m₂ := by exact_mod_cast hk
          linarith
        have hle : ((k : ℝ) - m₁) * d₂ ≤ z - y := by
          have := mul_le_mul_of_nonneg_right hk_le hd₂_pos.le
          rwa [mul_div_cancel₀ _ hm₂_pos.ne'] at this
        exact ⟨by nlinarith [hx.1, hxy, hd₂_pos, hk_gt], by linarith only [hle, hz.2]⟩
    have hu_m1 : u m₁ = y := by
      simp only [u, le_refl, ↓reduceIte, d₁, mul_div_cancel₀ _ hm₁_pos.ne', add_sub_cancel]
    have hu_step (k : ℕ) (hk : k < m₁ + m₂) :
        0 < u (k + 1) - u k ∧ u (k + 1) - u k < η / 2 := by
      by_cases h1 : k + 1 ≤ m₁
      · have hk1 : k ≤ m₁ := Nat.le_of_succ_le h1
        simp only [u, ite_eq_left h1, ite_eq_left hk1]
        have hdiff : x + ((k + 1 : ℕ) : ℝ) * d₁ - (x + (k : ℝ) * d₁) = d₁ := by push_cast; ring
        rw [hdiff]; exact ⟨hd₁_pos, hd₁_lt⟩
      · by_cases h2 : k = m₁
        · subst h2
          have hnot : ¬(m₁ + 1 ≤ m₁) := by omega
          simp only [u, ite_eq_right hnot, ite_eq_left (le_refl m₁)]
          have hdiff : y + (((m₁ + 1 : ℕ) : ℝ) - (m₁ : ℝ)) * d₂ - (x + (m₁ : ℝ) * d₁) = d₂ := by
            have : x + (m₁ : ℝ) * d₁ = y := by simp [d₁, mul_div_cancel₀ _ hm₁_pos.ne']
            rw [this]; push_cast; ring
          rw [hdiff]; exact ⟨hd₂_pos, hd₂_lt⟩
        · have hnot1 : ¬(k ≤ m₁) := by omega
          simp only [u, ite_eq_right h1, ite_eq_right hnot1]
          have hdiff : y + (((k + 1 : ℕ) : ℝ) - (m₁ : ℝ)) * d₂ - (y + ((k : ℝ) - (m₁ : ℝ)) * d₂) = d₂ := by
            push_cast; ring
          rw [hdiff]; exact ⟨hd₂_pos, hd₂_lt⟩
    -- Adjacent secant slopes are nondecreasing!
    let S (k : ℕ) : ℝ := (g (u (k + 1)) - g (u k)) / (u (k + 1) - u k)
    have hS_step (k : ℕ) (hk : k + 1 < m₁ + m₂) : S k ≤ S (k + 1) := by
      have hs1 := hu_step k (by omega)
      have hs2 := hu_step (k + 1) hk
      exact htriple (hu_mem k (by omega)) (hu_mem (k + 2) (by omega))
        (by linarith only [hs1.1]) (by linarith only [hs2.1]) (by linarith only [hs1.2, hs2.2])
    have hS_mono : ∀ i j : ℕ, i ≤ j → j < m₁ + m₂ → S i ≤ S j := by
      intro i j hij hj
      induction hij with
      | refl => exact le_rfl
      | @step k hik ih => exact (ih (by omega)).trans (hS_step k hj)
    -- Bound `(g y - g x) / (y - x) ≤ S (m₁ - 1) ≤ S m₁ ≤ (g z - g y) / (z - y)`!
    have hleft_sum : g y - g x ≤ S (m₁ - 1) * (y - x) := by
      have htel : ∀ k ≤ m₁, g (u k) - g x ≤ S (m₁ - 1) * (u k - x) := by
        intro k hk
        induction k with
        | zero => simp [u]
        | succ k ih =>
          have hstep_pos := (hu_step k (by omega)).1
          have hSk : S k ≤ S (m₁ - 1) := hS_mono k (m₁ - 1) (by omega) (by omega)
          have hinc : g (u (k + 1)) - g (u k) ≤ S (m₁ - 1) * (u (k + 1) - u k) := by
            have := mul_le_mul_of_nonneg_right hSk hstep_pos.le
            rwa [div_mul_cancel₀ _ hstep_pos.ne'] at this
          linarith only [ih (by omega), hinc]
      simpa only [hu_m1] using htel m₁ le_rfl
    have hright_sum : S m₁ * (z - y) ≤ g z - g y := by
      have hu_end : u (m₁ + m₂) = z := by
        have hnot : ¬(m₁ + m₂ ≤ m₁) := by omega
        simp only [u, ite_eq_right hnot, Nat.cast_add, add_sub_cancel_left, d₂,
          mul_div_cancel₀ _ hm₂_pos.ne', add_sub_cancel]
      have htel : ∀ j ≤ m₂, S m₁ * (u (m₁ + j) - y) ≤ g (u (m₁ + j)) - g y := by
        intro j hj
        induction j with
        | zero => simp [hu_m1]
        | succ j ih =>
          have hstep_pos := (hu_step (m₁ + j) (by omega)).1
          have hSk : S m₁ ≤ S (m₁ + j) := hS_mono m₁ (m₁ + j) (by omega) (by omega)
          have hinc : S m₁ * (u (m₁ + j + 1) - u (m₁ + j)) ≤ g (u (m₁ + j + 1)) - g (u (m₁ + j)) := by
            have := mul_le_mul_of_nonneg_right hSk hstep_pos.le
            rwa [div_mul_cancel₀ _ hstep_pos.ne'] at this
          have hadd : m₁ + (j + 1) = m₁ + j + 1 := by omega
          rw [hadd]
          linarith only [ih (by omega), hinc]
      simpa only [hu_end] using htel m₂ le_rfl
    have hmid : S (m₁ - 1) ≤ S m₁ := hS_mono (m₁ - 1) m₁ (by omega) (by omega)
    have h1 : (g y - g x) / (y - x) ≤ S (m₁ - 1) := (div_le_iff₀ (by linarith)).mpr hleft_sum
    have h2 : S m₁ ≤ (g z - g y) / (z - y) := (le_div_iff₀ (by linarith)).mpr hright_sum
    linarith only [h1, hmid, h2]
  refine ⟨convex_Icc 0 1, fun x hx z hz a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith only [hab]
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith only [hab]
    subst ha1; simp
  rcases lt_trichotomy x z with hlt | rfl | hgt
  · have h1 : a * x + b * z - x = b * (z - x) := by
      have ha1 : a - 1 = -b := by linarith only [hab]
      calc a * x + b * z - x = (a - 1) * x + b * z := by ring
        _ = (-b) * x + b * z := by rw [ha1]
        _ = b * (z - x) := by ring
    have h2 : z - (a * x + b * z) = a * (z - x) := by
      have hb1 : 1 - b = a := by linarith only [hab]
      calc z - (a * x + b * z) = (1 - b) * z - a * x := by ring
        _ = a * z - a * x := by rw [hb1]
        _ = a * (z - x) := by ring
    have hy1 : x < a * x + b * z := by nlinarith [h1, hb_pos, hlt]
    have hy2 : a * x + b * z < z := by nlinarith [h2, ha_pos, hlt]
    have hs := hglobal hx hz hy1 hy2
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
    rw [h1, h2] at hs
    have hpos : 0 < z - x := by linarith
    have hmul : (g (a * x + b * z) - g x) * a ≤ (g z - g (a * x + b * z)) * b := by
      nlinarith [hs, hpos]
    have hsum_g : (a + b) * g (a * x + b * z) ≤ a * g x + b * g z := by linarith only [hmul]
    rwa [hab, one_mul] at hsum_g
  · rw [show a * x + b * x = (a + b) * x by ring, hab, one_mul,
      show a * g x + b * g x = (a + b) * g x by ring, hab, one_mul]
  · have h1 : a * x + b * z - z = a * (x - z) := by
      have hb1 : b - 1 = -a := by linarith only [hab]
      calc a * x + b * z - z = a * x + (b - 1) * z := by ring
        _ = a * x + (-a) * z := by rw [hb1]
        _ = a * (x - z) := by ring
    have h2 : x - (a * x + b * z) = b * (x - z) := by
      have ha1 : 1 - a = b := by linarith only [hab]
      calc x - (a * x + b * z) = (1 - a) * x - b * z := by ring
        _ = b * x - b * z := by rw [ha1]
        _ = b * (x - z) := by ring
    have hy1 : z < a * x + b * z := by nlinarith [h1, ha_pos, hgt]
    have hy2 : a * x + b * z < x := by nlinarith [h2, hb_pos, hgt]
    have hs := hglobal hz hx hy1 hy2
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hs
    rw [h1, h2] at hs
    have hpos : 0 < x - z := by linarith
    have hmul : (g (a * x + b * z) - g z) * b ≤ (g x - g (a * x + b * z)) * a := by
      nlinarith [hs, hpos]
    have hsum_g : (a + b) * g (a * x + b * z) ≤ a * g x + b * g z := by linarith only [hmul]
    rwa [hab, one_mul] at hsum_g

/-- **Master AGS transfer lemma:** given `φ : PhysicalCone Γ → EReal` (`NeverBot φ`),
endpoints `x, w ∈ dom φ`, anchor `a`, and a curve `γ : ℝ → PhysicalCone Γ` with `γ 0 = x`,
`γ 1 = w`, and a model endpoint distance `D ≥ dist x w`, if for every `t ∈ [0, 1]`:
1. `radius (γ t) ^ 2 = (1 - t) * radius x ^ 2 + t * radius w ^ 2 - t * (1 - t) * D ^ 2`,
2. `dist a (γ t) ^ 2 ≤ (1 - t) * dist a x ^ 2 + t * dist a w ^ 2 - t * (1 - t) * D ^ 2`,
3. `shiftEnergy φ lam (γ t) ≤ ((1 - t) * (shiftEnergy φ lam x).toReal + t * (shiftEnergy φ lam w).toReal : ℝ)`,
then `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1 / τ + lam} a x w` holds! -/
theorem jointComparison_of_model_bounds {φ : PhysicalCone Γ → EReal} (hbot : NeverBot φ)
    {lam D : ℝ} {a x w : PhysicalCone Γ} (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (hD : dist x w ≤ D) {γ : ℝ → PhysicalCone Γ} (h0 : γ 0 = x) (h1 : γ 1 = w)
    (hrad : ∀ t ∈ Icc (0 : ℝ) 1,
      radius (γ t) ^ 2 = (1 - t) * radius x ^ 2 + t * radius w ^ 2 - t * (1 - t) * D ^ 2)
    (hcat : ∀ t ∈ Icc (0 : ℝ) 1,
      dist a (γ t) ^ 2 ≤ (1 - t) * dist a x ^ 2 + t * dist a w ^ 2 - t * (1 - t) * D ^ 2)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1,
      shiftEnergy φ lam (γ t) ≤
        (((1 - t) * (shiftEnergy φ lam x).toReal + t * (shiftEnergy φ lam w).toReal : ℝ) : EReal)) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  refine ⟨γ, h0, h1, fun τ ⟨hτ, hmod⟩ _ _ t ht ↦ ?_⟩
  rw [h0, h1]
  have hψt := hψ t ht
  have hγ_dom : γ t ∈ dom φ :=
    shiftEnergy_mem_dom.mp (lt_of_le_of_lt hψt (EReal.coe_lt_top _))
  rw [← EReal.coe_toReal (shiftEnergy_mem_dom.mpr hγ_dom).ne (shiftEnergy_neverBot hbot lam (γ t)),
    EReal.coe_le_coe_iff, shiftEnergy_toReal hbot hγ_dom,
    shiftEnergy_toReal hbot hx, shiftEnergy_toReal hbot hw] at hψt
  have hobj (y : PhysicalCone Γ) (hy : y ∈ dom φ) :
      mmFunctional φ τ a y = (((φ y).toReal + dist a y ^ 2 / (2 * τ) : ℝ) : EReal) := by
    rw [mmFunctional, EReal.coe_add, EReal.coe_toReal hy.ne (hbot y)]
  rw [hobj (γ t) hγ_dom, hobj x hx, hobj w hw, EReal.toReal_coe, EReal.toReal_coe,
    EReal.coe_le_coe_iff]
  have hr := hrad t ht
  have hc := hcat t ht
  have hDsq : dist x w ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hD 2
  have h2τ : 0 < 2 * τ := by positivity
  have hc_div : dist a (γ t) ^ 2 / (2 * τ) ≤
      (1 - t) * (dist a x ^ 2 / (2 * τ)) + t * (dist a w ^ 2 / (2 * τ)) -
        t * (1 - t) * D ^ 2 / (2 * τ) := by
    have := div_le_div_of_nonneg_right hc h2τ.le
    linarith only [this, show ((1 - t) * dist a x ^ 2 + t * dist a w ^ 2 - t * (1 - t) * D ^ 2) / (2 * τ) =
      (1 - t) * (dist a x ^ 2 / (2 * τ)) + t * (dist a w ^ 2 / (2 * τ)) - t * (1 - t) * D ^ 2 / (2 * τ) by ring]
  have hφt : (φ (γ t)).toReal ≤
      (1 - t) * (φ x).toReal + t * (φ w).toReal - (lam / 2) * t * (1 - t) * D ^ 2 := by
    rw [hr] at hψt
    linarith only [hψt]
  have ht1t : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hcoeff : ((1 / τ + lam) / 2) * t * (1 - t) * dist x w ^ 2 ≤
      ((1 / τ + lam) / 2) * t * (1 - t) * D ^ 2 := by
    have hnn : 0 ≤ ((1 / τ + lam) / 2) * t * (1 - t) := by nlinarith [hmod, ht1t]
    nlinarith [hDsq, hnn]
  have hident : (lam / 2) * t * (1 - t) * D ^ 2 + t * (1 - t) * D ^ 2 / (2 * τ) =
      ((1 / τ + lam) / 2) * t * (1 - t) * D ^ 2 := by
    field_simp [hτ.ne']; ring
  linarith only [hφt, hc_div, hident, hcoeff]

end LocalIsometryAndConvexity

end CurvatureSign.GraphCone
