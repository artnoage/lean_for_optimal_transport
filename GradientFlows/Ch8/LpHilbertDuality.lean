module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Uniform convexity and Riesz representation for Hilbert-valued `Lᵖ` spaces

For a real inner product space `X`, any measure `μ`, and `1 < p < ∞`:

* `clarkson_pointwise_ge_two` and `bcl_pointwise_le_two`: the pointwise Clarkson (`p ≥ 2`) and
  Ball–Carlen–Lieb (`1 < p ≤ 2`) inequalities in `X`.
* `reverse_minkowski_integral`: reverse Minkowski inequality for `0 < r ≤ 1`, proved directly from
  concavity of `t ↦ t ^ r`.
* `clarkson_Lp_ge_two`, `bcl_Lp_le_two`, and `uniformConvexSpace_Lp`: `UniformConvexSpace (Lp X p μ)`.
* `existsUnique_norm_eq_iInf_of_isClosed_convex` and `existsUnique_dist_eq_iInf_of_isClosed_convex`:
  existence and uniqueness of the minimal-norm / closest point in a nonempty closed convex subset of
  a complete uniformly convex Banach space.
* `hasDerivAt_norm_add_smul_rpow` and `hasDerivAt_lp_norm_rpow`: Gateaux derivative of `‖·‖_p ^ p`
  in `Lp X p μ`, plus the first-order optimality characterization
  `norm_le_iff_integral_inner_eq_zero`.
* `lpHilbertDualEquiv`: isometric Riesz representation `Lp X p μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp X q μ)`
  for Hölder conjugate `1 < p, q < ∞` and complete `X`, proved directly from uniform convexity and
  the Gateaux derivative without Radon–Nikodym.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Auxiliary concavity/convexity inequalities for real powers -/

section RealPowerInequalities

/-- Concavity of `x ↦ x ^ r` on `[0, ∞)` for `0 < r ≤ 1`. -/
theorem concaveOn_rpow_Ici {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ r) := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [Real.rpow_one]
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hconc_Ioi : ConcaveOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
      refine concaveOn_of_deriv2_nonpos (convex_Ioi 0)
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
        (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (interior_subset ht)))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Ioi] at ht
        have hderiv : ∀ u ∈ Ioi (0 : ℝ), deriv (fun s : ℝ ↦ s ^ r) u = r * u ^ (r - 1) :=
          fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
        exact ((((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl (ne_of_gt ht))).const_mul r).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds ht) hderiv)).differentiableAt).differentiableWithinAt
      · rw [interior_Ioi] at ht
        have hderiv : ∀ u ∈ Ioi (0 : ℝ), deriv (fun s : ℝ ↦ s ^ r) u = r * u ^ (r - 1) :=
          fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
        have hd2 : HasDerivAt (deriv (fun s : ℝ ↦ s ^ r)) (r * ((r - 1) * t ^ (r - 1 - 1))) t :=
          ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl (ne_of_gt ht))).const_mul r).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds ht) hderiv)
        rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
        have hpos : 0 ≤ t ^ (r - 1 - 1) := Real.rpow_nonneg (le_of_lt ht) _
        have hneg : r * (r - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)
        nlinarith
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hx_pos
    · rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hy_pos
      · simp [Real.zero_rpow hr0.ne']
      · rw [Real.zero_rpow hr0.ne', mul_zero, zero_add, zero_add,
          Real.mul_rpow hb hy_pos.le]
        have hbr : b ≤ b ^ r := by
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · simp [Real.zero_rpow hr0.ne']
          · exact Real.self_le_rpow_of_le_one hb (by linarith) hr1
        exact mul_le_mul_of_nonneg_right hbr (Real.rpow_nonneg hy_pos.le r)
    · rcases eq_or_lt_of_le (mem_Ici.1 hy) with rfl | hy_pos
      · rw [Real.zero_rpow hr0.ne', mul_zero, add_zero, add_zero,
          Real.mul_rpow ha hx_pos.le]
        have har : a ≤ a ^ r := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp [Real.zero_rpow hr0.ne']
          · exact Real.self_le_rpow_of_le_one ha (by linarith) hr1
        exact mul_le_mul_of_nonneg_right har (Real.rpow_nonneg hx_pos.le r)
      · exact hconc_Ioi.2 hx_pos hy_pos ha hb hab

/-- Bernoulli's upper bound `(1 + x) ^ r ≤ 1 + r * x` for `x ≥ 0` and `0 < r ≤ 1`. -/
theorem rpow_one_add_le_one_add_mul {r x : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hx : 0 ≤ x) :
    (1 + x) ^ r ≤ 1 + r * x := by
  set g : ℝ → ℝ := fun t ↦ 1 + r * t - (1 + t) ^ r
  have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (r * (1 - (1 + t) ^ (r - 1))) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [mem_Ici.1 ht]
    have d1 : HasDerivAt (fun u : ℝ ↦ 1 + r * u) (r * 1) t :=
      ((hasDerivAt_id t).const_mul r).const_add 1
    have d2 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ r) (r * (1 + t) ^ (r - 1) * 1) t :=
      (Real.hasDerivAt_rpow_const (Or.inl h1t.ne')).comp t ((hasDerivAt_id t).const_add 1)
    convert d1.sub d2 using 1
    ring
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := mem_Ici.1 (interior_subset ht)
        have hle1 : (1 + t) ^ (r - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        nlinarith)
  have h0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := h0 ▸ hg_mono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  dsimp only [g] at hgx
  linarith

/-- Convexity of `x ↦ x ^ s` on `(0, ∞)` for `s ≤ 0`. -/
theorem convexOn_rpow_Ioi_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ s) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0)
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (interior_subset ht)))).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ioi] at ht
    have hderiv : ∀ u ∈ Ioi (0 : ℝ), deriv (fun y : ℝ ↦ y ^ s) u = s * u ^ (s - 1) :=
      fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
    exact ((((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt ht))).const_mul s).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) hderiv)).differentiableAt).differentiableWithinAt
  · rw [interior_Ioi] at ht
    have hderiv : ∀ u ∈ Ioi (0 : ℝ), deriv (fun y : ℝ ↦ y ^ s) u = s * u ^ (s - 1) :=
      fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))).deriv
    have hd2 : HasDerivAt (deriv (fun y : ℝ ↦ y ^ s)) (s * ((s - 1) * t ^ (s - 1 - 1))) t :=
      ((Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl (ne_of_gt ht))).const_mul s).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) hderiv)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
    have hpos : 0 ≤ t ^ (s - 1 - 1) := Real.rpow_nonneg (le_of_lt ht) _
    have hnn : 0 ≤ s * (s - 1) := mul_nonneg_of_nonpos_of_nonpos hs (by linarith)
    nlinarith

/-- One-dimensional Ball–Carlen–Lieb inequality for `1 < p ≤ 2` and `t ∈ [0, 1]`:
`(1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2`. -/
theorem bcl_one_dim {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ ((1 + t) ^ p + (1 - t) ^ p) / 2 := by
  have hp0 : 0 < p := by linarith
  have h1 : (1 + (p - 1) * t ^ 2) ^ (p / 2) ≤ 1 + (p * (p - 1) / 2) * t ^ 2 := by
    have h := rpow_one_add_le_one_add_mul (r := p / 2) (x := (p - 1) * t ^ 2)
      (by linarith) (by linarith) (by positivity)
    linarith
  refine h1.trans ?_
  -- Show `h(s) = ((1 + s)^p + (1 - s)^p)/2 - 1 - (p(p-1)/2) s^2 ≥ 0` on `[0, 1]`
  set h : ℝ → ℝ := fun s ↦ ((1 + s) ^ p + (1 - s) ^ p) / 2 - 1 - (p * (p - 1) / 2) * s ^ 2
  set h' : ℝ → ℝ := fun s ↦ p / 2 * ((1 + s) ^ (p - 1) - (1 - s) ^ (p - 1)) - p * (p - 1) * s
  set h'' : ℝ → ℝ := fun s ↦ p * (p - 1) / 2 * ((1 + s) ^ (p - 2) + (1 - s) ^ (p - 2) - 2)
  have hh_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt h (h' s) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2]
    have d1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) (p * (1 + s) ^ (p - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1p.ne')).comp s ((hasDerivAt_id s).const_add 1)
    have d2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ p) (p * (1 - s) ^ (p - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1m.ne')).comp s ((hasDerivAt_id s).const_sub 1)
    have d3 : HasDerivAt (fun u : ℝ ↦ (p * (p - 1) / 2) * u ^ 2)
        ((p * (p - 1) / 2) * (2 * s ^ (2 - 1))) s :=
      (hasDerivAt_pow 2 s).const_mul _
    have d := (((d1.add d2).div_const 2).sub_const 1).sub d3
    convert d using 1
    dsimp only [h']
    ring
  have hh'_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt h' (h'' s) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith [hs.2]
    have d1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (p - 1)) ((p - 1) * (1 + s) ^ (p - 1 - 1) * 1) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1p.ne')).comp s ((hasDerivAt_id s).const_add 1)
    have d2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (p - 1)) ((p - 1) * (1 - s) ^ (p - 1 - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1m.ne')).comp s ((hasDerivAt_id s).const_sub 1)
    have d3 : HasDerivAt (fun u : ℝ ↦ p * (p - 1) * u) (p * (p - 1) * 1) s :=
      (hasDerivAt_id s).const_mul _
    have d := ((d1.sub d2).const_mul (p / 2)).sub d3
    convert d using 1
    dsimp only [h'']
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  have hh''_nn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ h'' s := by
    intro s hs
    have hconv := convexOn_rpow_Ioi_of_nonpos (s := p - 2) (by linarith)
    have hmid := hconv.2 (mem_Ioi.2 (by linarith [hs.1] : (0 : ℝ) < 1 + s))
      (mem_Ioi.2 (by linarith [hs.2] : (0 : ℝ) < 1 - s))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have h1eq : (1 / 2 : ℝ) * (1 + s) + 1 / 2 * (1 - s) = 1 := by ring
    rw [h1eq, Real.one_rpow] at hmid
    dsimp only [h'']
    have hfac : 0 ≤ p * (p - 1) / 2 := by positivity
    nlinarith
  have hh'_mono : MonotoneOn h' (Ico (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (fun s hs ↦ (hh'_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh'_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hh''_nn s (interior_subset hs))
  have hh'_nn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ h' s := by
    intro s hs
    have h0 : h' 0 = 0 := by simp [h']
    rw [← h0]
    exact hh'_mono ⟨le_rfl, zero_lt_one⟩ hs hs.1
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := by
    dsimp only [h]
    refine (((ContinuousOn.add
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le)
      ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr hp0.le)).div_const 2).sub
      continuousOn_const).sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
  have hh_mono : MonotoneOn h (Icc (0 : ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hh_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hh_deriv s ⟨hs.1.le, hs.2⟩).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact hh'_nn s ⟨hs.1.le, hs.2⟩)
  have h0 : h 0 = 0 := by simp [h]
  have ht_ge : 0 ≤ h t := by
    rw [← h0]
    exact hh_mono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [h] at ht_ge
  linarith

/-- Superadditivity of `x ↦ x ^ r` on `[0, ∞)` for `r ≥ 1`: `u ^ r + v ^ r ≤ (u + v) ^ r`. -/
theorem rpow_add_rpow_le_add_rpow {r u v : ℝ} (hr : 1 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ r + v ^ r ≤ (u + v) ^ r := by
  have hr0 : 0 < r := by linarith
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    simp [hu0, hv0, Real.zero_rpow hr0.ne']
  · have h1 : (u / (u + v)) ^ r ≤ u / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hu hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr
    have h2 : (v / (u + v)) ^ r ≤ v / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hv hpos.le) (div_le_one_of_le₀ (by linarith) hpos.le) hr
    rw [Real.div_rpow hu hpos.le] at h1
    rw [Real.div_rpow hv hpos.le] at h2
    have hsum : u ^ r / (u + v) ^ r + v ^ r / (u + v) ^ r ≤ 1 := by
      have : u / (u + v) + v / (u + v) = 1 := by field_simp [hpos.ne']
      linarith
    rw [← add_div, div_le_one (Real.rpow_pos_of_pos hpos r)] at hsum
    exact hsum

end RealPowerInequalities

/-! ### Pointwise Clarkson and Ball–Carlen–Lieb inequalities in inner product spaces -/

section PointwiseHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Pointwise Clarkson inequality (`p ≥ 2`)** in a real inner product space:
`‖(a + b) / 2‖ ^ p + ‖(a - b) / 2‖ ^ p ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2`. -/
theorem clarkson_pointwise_ge_two {p : ℝ} (hp : 2 ≤ p) (a b : X) :
    ‖(2⁻¹ : ℝ) • (a + b)‖ ^ p + ‖(2⁻¹ : ℝ) • (a - b)‖ ^ p ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2 := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have hsq : ∀ x : X, ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := fun x ↦ by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat]
    ring_nf
  have hpara : ‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 + ‖(2⁻¹ : ℝ) • (a - b)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow, mul_pow]
    have hp_law := parallelogram_law_with_norm ℝ a b
    linarith
  rw [hsq, hsq, hsq, hsq]
  calc
    (‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2) ^ (p / 2) + (‖(2⁻¹ : ℝ) • (a - b)‖ ^ 2) ^ (p / 2)
        ≤ (‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 + ‖(2⁻¹ : ℝ) • (a - b)‖ ^ 2) ^ (p / 2) :=
          rpow_add_rpow_le_add_rpow hp2 (sq_nonneg _) (sq_nonneg _)
    _ = ((1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2) ^ (p / 2) := by
          rw [hpara]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2) ^ (p / 2) + (1 / 2 : ℝ) * (‖b‖ ^ 2) ^ (p / 2) :=
          (convexOn_rpow hp2).2 (sq_nonneg _) (sq_nonneg _) (by norm_num) (by norm_num) (by norm_num)
    _ = ((‖a‖ ^ 2) ^ (p / 2) + (‖b‖ ^ 2) ^ (p / 2)) / 2 := by ring

/-- **Pointwise Ball–Carlen–Lieb inequality (`1 < p ≤ 2`)** in a real inner product space:
`(‖(a + b) / 2‖ ^ 2 + (p - 1) * ‖(a - b) / 2‖ ^ 2) ^ (p / 2) ≤ (‖a‖ ^ p + ‖b‖ ^ p) / 2`. -/
theorem bcl_pointwise_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (a b : X) :
    (‖(2⁻¹ : ℝ) • (a + b)‖ ^ 2 + (p - 1) * ‖(2⁻¹ : ℝ) • (a - b)‖ ^ 2) ^ (p / 2) ≤
      (‖a‖ ^ p + ‖b‖ ^ p) / 2 := by
  -- Set `x = (a + b)/2`, `y = (a - b)/2`, so `a = x + y`, `b = x - y`.
  set x : X := (2⁻¹ : ℝ) • (a + b)
  set y : X := (2⁻¹ : ℝ) • (a - b)
  have ha : a = x + y := by
    simp only [x, y, ← smul_add]
    have : a + b + (a - b) = (2 : ℝ) • a := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  have hb : b = x - y := by
    simp only [x, y, ← smul_sub]
    have : a + b - (a - b) = (2 : ℝ) • b := by rw [two_smul]; abel
    rw [this, smul_smul]; norm_num
  rw [ha, hb]
  -- Core case `‖u‖ ≥ ‖v‖`:
  have hcore : ∀ u v : X, ‖v‖ ≤ ‖u‖ →
      (‖u‖ ^ 2 + (p - 1) * ‖v‖ ^ 2) ^ (p / 2) ≤ (‖u + v‖ ^ p + ‖u - v‖ ^ p) / 2 := by
    intro u v hvu
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · have hv0 : ‖v‖ = 0 := le_antisymm (hvu.trans hu0.symm.le) (norm_nonneg v)
      have hu : u = 0 := norm_eq_zero.1 hu0.symm
      have hv : v = 0 := norm_eq_zero.1 hv0
      simp [hu, hv, Real.zero_rpow (by linarith : p / 2 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    · set r := ‖u‖
      set s := ‖v‖ / r
      have hs0 : 0 ≤ s := div_nonneg (norm_nonneg v) hu_pos.le
      have hs1 : s ≤ 1 := (div_le_one hu_pos).2 hvu
      have hsr : s * r = ‖v‖ := div_mul_cancel₀ _ hu_pos.ne'
      have hinner : |⟪u, v⟫| ≤ r * ‖v‖ := abs_real_inner_le_norm u v
      set c := ⟪u, v⟫ / (r ^ 2)
      have hc_le : |c| ≤ s := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
        calc |⟪u, v⟫| / r ^ 2 ≤ (r * ‖v‖) / r ^ 2 := div_le_div_of_nonneg_right hinner (sq_nonneg r)
          _ = s := by dsimp only [s]; field_simp [hu_pos.ne']
      have hr_ne : r ≠ 0 := hu_pos.ne'
      have hsq_p : ‖u + v‖ ^ 2 = r ^ 2 * (1 + s ^ 2 + 2 * c) := by
        rw [norm_add_sq_real]
        have hr_eq : ‖u‖ = r := rfl
        rw [hr_eq]
        dsimp only [s, c]
        field_simp [hr_ne]
        ring
      have hsq_m : ‖u - v‖ ^ 2 = r ^ 2 * (1 + s ^ 2 - 2 * c) := by
        rw [norm_sub_sq_real]
        have hr_eq : ‖u‖ = r := rfl
        rw [hr_eq]
        dsimp only [s, c]
        field_simp [hr_ne]
        ring
      have h1 : 0 ≤ 1 + s ^ 2 + 2 * c := by
        nlinarith [sq_nonneg (1 - s), abs_le.1 hc_le]
      have h2 : 0 ≤ 1 + s ^ 2 - 2 * c := by
        nlinarith [sq_nonneg (1 - s), abs_le.1 hc_le]
      -- By concavity of `z ↦ z ^ (p / 2)`, `((1+s^2+2c)^(p/2) + (1+s^2-2c)^(p/2))/2 ≥ ((1+s)^p + (1-s)^p)/2`.
      have hconc := concaveOn_rpow_Ici (r := p / 2) (by linarith) (by linarith)
      have hcs : ((1 + s) ^ p + (1 - s) ^ p) / 2 ≤
          ((1 + s ^ 2 + 2 * c) ^ (p / 2) + (1 + s ^ 2 - 2 * c) ^ (p / 2)) / 2 := by
        rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
        · have hc0 : c = 0 := abs_nonpos_iff.1 (hc_le.trans hs_zero.symm.le)
          simp [← hs_zero, hc0]
        · set lam1 := (s + c) / (2 * s)
          set lam2 := (s - c) / (2 * s)
          have hlam1 : 0 ≤ lam1 := div_nonneg (by linarith [(abs_le.1 hc_le).1]) (by linarith)
          have hlam2 : 0 ≤ lam2 := div_nonneg (by linarith [(abs_le.1 hc_le).2]) (by linarith)
          have hlamsum : lam1 + lam2 = 1 := by dsimp only [lam1, lam2]; field_simp [hs_pos.ne']; ring
          have ha_eq : lam1 * (1 + s) ^ 2 + lam2 * (1 - s) ^ 2 = 1 + s ^ 2 + 2 * c := by
            dsimp only [lam1, lam2]; field_simp [hs_pos.ne']; ring
          have hb_eq : lam2 * (1 + s) ^ 2 + lam1 * (1 - s) ^ 2 = 1 + s ^ 2 - 2 * c := by
            dsimp only [lam1, lam2]; field_simp [hs_pos.ne']; ring
          have hc1 := hconc.2 (sq_nonneg (1 + s)) (sq_nonneg (1 - s)) hlam1 hlam2 hlamsum
          have hc2 := hconc.2 (sq_nonneg (1 + s)) (sq_nonneg (1 - s)) hlam2 hlam1 (by linarith)
          simp only [smul_eq_mul] at hc1 hc2
          rw [ha_eq] at hc1
          rw [hb_eq] at hc2
          have hpow1 : ((1 + s) ^ 2) ^ (p / 2) = (1 + s) ^ p := by
            rw [← Real.rpow_natCast (1 + s) 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat]; ring_nf
          have hpow2 : ((1 - s) ^ 2) ^ (p / 2) = (1 - s) ^ p := by
            rw [← Real.rpow_natCast (1 - s) 2, ← Real.rpow_mul (by linarith), Nat.cast_ofNat]; ring_nf
          rw [hpow1, hpow2] at hc1 hc2
          have hsum := add_le_add hc1 hc2
          have hlhs : lam1 * (1 + s) ^ p + lam2 * (1 - s) ^ p + (lam2 * (1 + s) ^ p + lam1 * (1 - s) ^ p) =
              (1 + s) ^ p + (1 - s) ^ p := by
            calc _ = (lam1 + lam2) * (1 + s) ^ p + (lam1 + lam2) * (1 - s) ^ p := by ring
              _ = (1 + s) ^ p + (1 - s) ^ p := by rw [hlamsum, one_mul, one_mul]
          linarith
      have hbcl := (bcl_one_dim hp1 hp2 hs0 hs1).trans hcs
      have hrp : 0 ≤ r ^ p := Real.rpow_nonneg hu_pos.le p
      have hmul := mul_le_mul_of_nonneg_left hbcl hrp
      have hpow_r : (r ^ 2) ^ (p / 2) = r ^ p := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hu_pos.le, Nat.cast_ofNat]; ring_nf
      have hlhs : r ^ p * (1 + (p - 1) * s ^ 2) ^ (p / 2) =
          (‖u‖ ^ 2 + (p - 1) * ‖v‖ ^ 2) ^ (p / 2) := by
        rw [← hpow_r, ← Real.mul_rpow (sq_nonneg r) (by positivity)]
        congr 1
        have hr_eq : ‖u‖ = r := rfl
        rw [hr_eq]
        dsimp only [s]
        field_simp [hr_ne]
      have hrhs1 : r ^ p * (1 + s ^ 2 + 2 * c) ^ (p / 2) = ‖u + v‖ ^ p := by
        rw [← hpow_r, ← Real.mul_rpow (sq_nonneg r) h1, ← hsq_p,
          ← Real.rpow_natCast ‖u + v‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        ring_nf
      have hrhs2 : r ^ p * (1 + s ^ 2 - 2 * c) ^ (p / 2) = ‖u - v‖ ^ p := by
        rw [← hpow_r, ← Real.mul_rpow (sq_nonneg r) h2, ← hsq_m,
          ← Real.rpow_natCast ‖u - v‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
        ring_nf
      linarith
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact hcore x y hyx
  · have hswap := hcore y x hxy
    have hnorm_sym : ‖y + x‖ ^ p + ‖y - x‖ ^ p = ‖x + y‖ ^ p + ‖x - y‖ ^ p := by
      rw [add_comm y x, norm_sub_rev y x]
    rw [hnorm_sym] at hswap
    have hle : ‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 + (p - 1) * ‖x‖ ^ 2 := by
      have hsq_le : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxy 2
      nlinarith
    exact (Real.rpow_le_rpow (by positivity) hle (by linarith)).trans hswap

end PointwiseHilbert

/-! ### Reverse Minkowski inequality for `0 < r ≤ 1` -/

section ReverseMinkowski

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Reverse Minkowski inequality** for `0 < r ≤ 1` and nonnegative functions `u, v`:
`(∫ u ^ r) ^ (1 / r) + (∫ v ^ r) ^ (1 / r) ≤ (∫ (u + v) ^ r) ^ (1 / r)`. -/
theorem reverse_minkowski_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {u v : α → ℝ} (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) (hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hur : Integrable (fun x ↦ u x ^ r) μ) (hvr : Integrable (fun x ↦ v x ^ r) μ)
    (huvr : Integrable (fun x ↦ (u x + v x) ^ r) μ) :
    (∫ x, u x ^ r ∂μ) ^ (1 / r) + (∫ x, v x ^ r ∂μ) ^ (1 / r) ≤
      (∫ x, (u x + v x) ^ r ∂μ) ^ (1 / r) := by
  have hIu_nn : 0 ≤ ∫ x, u x ^ r ∂μ :=
    integral_nonneg_of_ae (hu_nn.mono fun x hx ↦ Real.rpow_nonneg hx r)
  have hIv_nn : 0 ≤ ∫ x, v x ^ r ∂μ :=
    integral_nonneg_of_ae (hv_nn.mono fun x hx ↦ Real.rpow_nonneg hx r)
  set A := (∫ x, u x ^ r ∂μ) ^ (1 / r)
  set B := (∫ x, v x ^ r ∂μ) ^ (1 / r)
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIu_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIv_nn _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · rw [← hA0, zero_add]
    refine Real.rpow_le_rpow hIv_nn (integral_mono_ae hvr huvr ?_) (one_div_nonneg.2 hr0.le)
    filter_upwards [hu_nn, hv_nn] with x hux hvx
    exact Real.rpow_le_rpow hvx (by linarith) hr0.le
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · rw [← hB0, add_zero]
    refine Real.rpow_le_rpow hIu_nn (integral_mono_ae hur huvr ?_) (one_div_nonneg.2 hr0.le)
    filter_upwards [hu_nn, hv_nn] with x hux hvx
    exact Real.rpow_le_rpow hux (by linarith) hr0.le
  -- Both `A > 0` and `B > 0`: use concavity of `t ↦ t ^ r` with `λ = A / (A + B)`.
  have hAB : 0 < A + B := add_pos hA_pos hB_pos
  set lam := A / (A + B)
  have hlam0 : 0 < lam := div_pos hA_pos hAB
  have h1lam0 : 0 < 1 - lam := by
    have : 1 - lam = B / (A + B) := by dsimp only [lam]; field_simp [hAB.ne']; ring
    rw [this]; exact div_pos hB_pos hAB
  have h1lam_eq : 1 - lam = B / (A + B) := by dsimp only [lam]; field_simp [hAB.ne']; ring
  have hconc := concaveOn_rpow_Ici hr0 hr1
  have hpt : ∀ᵐ x ∂μ, lam ^ (1 - r) * u x ^ r + (1 - lam) ^ (1 - r) * v x ^ r ≤ (u x + v x) ^ r := by
    filter_upwards [hu_nn, hv_nn] with x hux hvx
    have hc := hconc.2 (div_nonneg hux hlam0.le) (div_nonneg hvx h1lam0.le)
      hlam0.le h1lam0.le (by ring)
    simp only [smul_eq_mul] at hc
    rw [mul_div_cancel₀ _ hlam0.ne', mul_div_cancel₀ _ h1lam0.ne'] at hc
    have ht1 : lam * (u x / lam) ^ r = lam ^ (1 - r) * u x ^ r := by
      rw [Real.div_rpow hux hlam0.le, Real.rpow_sub hlam0, Real.rpow_one]
      ring
    have ht2 : (1 - lam) * (v x / (1 - lam)) ^ r = (1 - lam) ^ (1 - r) * v x ^ r := by
      rw [Real.div_rpow hvx h1lam0.le, Real.rpow_sub h1lam0, Real.rpow_one]
      ring
    linarith
  have hint := integral_mono_ae ((hur.const_mul _).add (hvr.const_mul _)) huvr hpt
  simp only [Pi.add_apply] at hint
  rw [integral_add (f := fun x ↦ lam ^ (1 - r) * u x ^ r) (g := fun x ↦ (1 - lam) ^ (1 - r) * v x ^ r)
    (hur.const_mul _) (hvr.const_mul _), integral_const_mul, integral_const_mul] at hint
  have hAr : ∫ x, u x ^ r ∂μ = A ^ r := by
    dsimp only [A]; rw [← Real.rpow_mul hIu_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hBr : ∫ x, v x ^ r ∂μ = B ^ r := by
    dsimp only [B]; rw [← Real.rpow_mul hIv_nn, one_div_mul_cancel hr0.ne', Real.rpow_one]
  rw [hAr, hBr] at hint
  have hlhs : lam ^ (1 - r) * A ^ r + (1 - lam) ^ (1 - r) * B ^ r = (A + B) ^ r := by
    rw [h1lam_eq]
    dsimp only [lam]
    rw [Real.div_rpow hA_pos.le hAB.le, Real.div_rpow hB_pos.le hAB.le,
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← Real.rpow_add hA_pos, ← Real.rpow_add hB_pos, sub_add_cancel,
      Real.rpow_one, Real.rpow_one, ← add_div,
      div_eq_iff (Real.rpow_pos_of_pos hAB _).ne', ← Real.rpow_add hAB, add_sub_cancel,
      Real.rpow_one]
  rw [hlhs] at hint
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hAB.le r) hint (one_div_nonneg.2 hr0.le)
  rwa [← Real.rpow_mul hAB.le, mul_one_div_cancel hr0.ne', Real.rpow_one] at hfinal

end ReverseMinkowski

/-! ### Uniform convexity of `Lp X p μ` for Hilbert-valued functions -/

section UniformConvexLp

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

omit [InnerProductSpace ℝ X] in
lemma integrable_norm_rpow_of_memLp {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : α → X} (hf : MemLp f p μ) :
    Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ :=
  hf.integrable_norm_rpow hp0 hp_top

omit [InnerProductSpace ℝ X] in
lemma lp_norm_rpow_eq_integral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (f : Lp X p μ) :
    ‖f‖ ^ p.toReal = ∫ x, ‖f x‖ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hint := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp f)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]

/-- **Clarkson's inequality in `Lp X p μ`** (`p ≥ 2`). -/
theorem clarkson_Lp_ge_two {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) (f g : Lp X p μ) :
    ‖(2⁻¹ : ℝ) • (f + g)‖ ^ p.toReal + ‖(2⁻¹ : ℝ) • (f - g)‖ ^ p.toReal ≤
      (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2 := by
  have hp0 : p ≠ 0 := by
    intro h; subst h; norm_num at hp2
  have hp2_real : 2 ≤ p.toReal := by
    have h := ENNReal.toReal_mono hp_top hp2
    simpa using h
  rw [lp_norm_rpow_eq_integral hp0 hp_top, lp_norm_rpow_eq_integral hp0 hp_top,
    lp_norm_rpow_eq_integral hp0 hp_top, lp_norm_rpow_eq_integral hp0 hp_top]
  have h1 := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp ((2⁻¹ : ℝ) • (f + g)))
  have h2 := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp ((2⁻¹ : ℝ) • (f - g)))
  have hf := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp f)
  have hg := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp g)
  rw [← integral_add h1 h2, ← integral_add hf hg, ← integral_div]
  refine integral_mono_ae (h1.add h2) ((hf.add hg).div_const 2) ?_
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℝ) (f + g), Lp.coeFn_add f g,
    Lp.coeFn_smul (2⁻¹ : ℝ) (f - g), Lp.coeFn_sub f g] with x hsm1 hadd hsm2 hsub
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply] at hsm1 hadd hsm2 hsub
  rw [hsm1, hadd, hsm2, hsub]
  exact clarkson_pointwise_ge_two hp2_real (f x) (g x)

/-- **Ball–Carlen–Lieb inequality in `Lp X p μ`** (`1 < p ≤ 2`). -/
theorem bcl_Lp_le_two {p : ℝ≥0∞} (hp1 : 1 < p) (hp2 : p ≤ 2) (f g : Lp X p μ) :
    ‖(2⁻¹ : ℝ) • (f + g)‖ ^ 2 + (p.toReal - 1) * ‖(2⁻¹ : ℝ) • (f - g)‖ ^ 2 ≤
      ((‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2) ^ (2 / p.toReal) := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1_real : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    simpa using h
  have hp2_real : p.toReal ≤ 2 := by
    have h := ENNReal.toReal_mono (by norm_num) hp2
    simpa using h
  set r := p.toReal / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r ≤ 1 := by dsimp only [r]; linarith
  have h1r : 1 / r = 2 / p.toReal := by dsimp only [r]; field_simp
  set u : α → ℝ := fun x ↦ ‖((2⁻¹ : ℝ) • (f + g)) x‖ ^ 2
  set v : α → ℝ := fun x ↦ (p.toReal - 1) * ‖((2⁻¹ : ℝ) • (f - g)) x‖ ^ 2
  have hur : Integrable (fun x ↦ u x ^ r) μ := by
    have h := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp ((2⁻¹ : ℝ) • (f + g)))
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [u, r]
    rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    ring_nf
  have hvr : Integrable (fun x ↦ v x ^ r) μ := by
    have h := (integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp ((2⁻¹ : ℝ) • (f - g)))).const_mul
      ((p.toReal - 1) ^ r)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [v, r]
    rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← Real.rpow_natCast ‖_‖ 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    ring_nf
  have hf := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp f)
  have hg := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp g)
  have hpt : ∀ᵐ x ∂μ, (u x + v x) ^ r ≤ (‖f x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) / 2 := by
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℝ) (f + g), Lp.coeFn_add f g,
      Lp.coeFn_smul (2⁻¹ : ℝ) (f - g), Lp.coeFn_sub f g] with x hsm1 hadd hsm2 hsub
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply] at hsm1 hadd hsm2 hsub
    dsimp only [u, v, r]
    rw [hsm1, hadd, hsm2, hsub]
    exact bcl_pointwise_le_two hp1_real hp2_real (f x) (g x)
  have huv_meas : AEStronglyMeasurable (fun x ↦ (u x + v x) ^ r) μ := by
    have hu_m : AEStronglyMeasurable u μ :=
      (Lp.aestronglyMeasurable ((2⁻¹ : ℝ) • (f + g))).norm.pow 2
    have hv_m : AEStronglyMeasurable v μ :=
      ((Lp.aestronglyMeasurable ((2⁻¹ : ℝ) • (f - g))).norm.pow 2).const_mul _
    exact (continuous_id.rpow_const fun _ ↦ Or.inr hr0.le).comp_aestronglyMeasurable (hu_m.add hv_m)
  have huvr : Integrable (fun x ↦ (u x + v x) ^ r) μ :=
    ((hf.add hg).div_const 2).mono' huv_meas (hpt.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by dsimp only [u, v]; positivity) r)]
      exact hx)
  have hrev := reverse_minkowski_integral hr0 hr1
    (Eventually.of_forall fun x ↦ by dsimp only [u]; positivity)
    (Eventually.of_forall fun x ↦ by dsimp only [v]; positivity)
    hur hvr huvr
  have hIu : (∫ x, u x ^ r ∂μ) ^ (1 / r) = ‖(2⁻¹ : ℝ) • (f + g)‖ ^ 2 := by
    have heq : ∫ x, u x ^ r ∂μ = ‖(2⁻¹ : ℝ) • (f + g)‖ ^ p.toReal := by
      rw [lp_norm_rpow_eq_integral hp0 hp_top]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u, r]
      rw [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      ring_nf
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    rw [heq, h1r, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith : p.toReal ≠ 0),
      Real.rpow_two]
  have hIv : (∫ x, v x ^ r ∂μ) ^ (1 / r) = (p.toReal - 1) * ‖(2⁻¹ : ℝ) • (f - g)‖ ^ 2 := by
    have heq : ∫ x, v x ^ r ∂μ = (p.toReal - 1) ^ r * ‖(2⁻¹ : ℝ) • (f - g)‖ ^ p.toReal := by
      rw [lp_norm_rpow_eq_integral hp0 hp_top, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [v, r]
      rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← Real.rpow_natCast ‖_‖ 2,
        ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      ring_nf
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    rw [heq, Real.mul_rpow (Real.rpow_nonneg (by linarith) r) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (by linarith), mul_one_div_cancel hr0.ne', Real.rpow_one,
      h1r, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ (by linarith : p.toReal ≠ 0),
      Real.rpow_two]
  rw [hIu, hIv, h1r] at hrev
  refine hrev.trans ?_
  have hint_le : ∫ x, (u x + v x) ^ r ∂μ ≤ (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2 := by
    rw [lp_norm_rpow_eq_integral hp0 hp_top, lp_norm_rpow_eq_integral hp0 hp_top,
      ← integral_add hf hg, ← integral_div]
    exact integral_mono_ae huvr ((hf.add hg).div_const 2) hpt
  have hnn : 0 ≤ ∫ x, (u x + v x) ^ r ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (by dsimp only [u, v]; positivity) r
  exact Real.rpow_le_rpow hnn hint_le (by positivity)

/-- **`Lp X p μ` is uniformly convex** for any real inner product space `X`, any measure `μ`,
and `1 < p < ∞`. -/
theorem uniformConvexSpace_Lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    UniformConvexSpace (Lp X p μ) := by
  have hp1_real : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    simpa using h
  refine ⟨fun ε hε ↦ ?_⟩
  rcases le_or_gt (2 : ℝ≥0∞) p with hp2 | hp2
  · -- `p ≥ 2`: from `clarkson_Lp_ge_two`, `‖(x+y)/2‖^p ≤ 1 - (min (ε/2) 1)^p`
    set c : ℝ := min (ε / 2) 1
    have hc_pos : 0 < c := lt_min (half_pos hε) one_pos
    have hc_le : c ≤ 1 := min_le_right _ _
    set δ : ℝ := 2 * (1 - (1 - (c / 2) ^ p.toReal) ^ (1 / p.toReal))
    have hc2_lt : (c / 2) ^ p.toReal < 1 :=
      Real.rpow_lt_one (by positivity) (by linarith) (by linarith)
    have h1c_pos : 0 < 1 - (c / 2) ^ p.toReal := by linarith
    have h1c_lt : (1 - (c / 2) ^ p.toReal) ^ (1 / p.toReal) < 1 :=
      Real.rpow_lt_one h1c_pos.le (by linarith [Real.rpow_pos_of_pos (half_pos hc_pos) p.toReal])
        (by positivity)
    refine ⟨δ, by dsimp only [δ]; linarith, fun x hx y hy hxy ↦ ?_⟩
    have hcl := clarkson_Lp_ge_two hp2 hp_top x y
    rw [hx, hy, Real.one_rpow] at hcl
    have hdiff : c / 2 ≤ ‖(2⁻¹ : ℝ) • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have hcε : c ≤ ε / 2 := min_le_left _ _
      linarith
    have hdiff_p : (c / 2) ^ p.toReal ≤ ‖(2⁻¹ : ℝ) • (x - y)‖ ^ p.toReal :=
      Real.rpow_le_rpow (by positivity) hdiff (by linarith)
    have hsum_p : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ p.toReal ≤ 1 - (c / 2) ^ p.toReal := by linarith
    have hsum : ‖(2⁻¹ : ℝ) • (x + y)‖ ≤ (1 - (c / 2) ^ p.toReal) ^ (1 / p.toReal) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsum_p
        (one_div_nonneg.2 (by linarith : 0 ≤ p.toReal))
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by linarith : p.toReal ≠ 0),
        Real.rpow_one] at h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hsum
    dsimp only [δ]
    linarith
  · -- `1 < p < 2`: from `bcl_Lp_le_two`, `‖(x+y)/2‖^2 + (p - 1) ‖(x-y)/2‖^2 ≤ 1`
    set c : ℝ := min (ε / 2) 1
    have hc_pos : 0 < c := lt_min (half_pos hε) one_pos
    have hc_le : c ≤ 1 := min_le_right _ _
    have hp2_real : p.toReal ≤ 2 := by
      have h := ENNReal.toReal_mono (by norm_num) hp2.le
      simpa using h
    have hterm_pos : 0 < (p.toReal - 1) * (c / 2) ^ 2 := by positivity
    have hterm_lt : (p.toReal - 1) * (c / 2) ^ 2 < 1 := by
      have h1 : p.toReal - 1 ≤ 1 := by linarith
      have h2 : (c / 2) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    set δ : ℝ := 2 * (1 - Real.sqrt (1 - (p.toReal - 1) * (c / 2) ^ 2))
    have hsqrt_lt : Real.sqrt (1 - (p.toReal - 1) * (c / 2) ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith
    refine ⟨δ, by dsimp only [δ]; linarith, fun x hx y hy hxy ↦ ?_⟩
    have hbcl := bcl_Lp_le_two hp1 hp2.le x y
    rw [hx, hy, Real.one_rpow, show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.one_rpow] at hbcl
    have hdiff : c / 2 ≤ ‖(2⁻¹ : ℝ) • (x - y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      have hcε : c ≤ ε / 2 := min_le_left _ _
      linarith
    have hdiff_sq : (c / 2) ^ 2 ≤ ‖(2⁻¹ : ℝ) • (x - y)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hsum_sq : ‖(2⁻¹ : ℝ) • (x + y)‖ ^ 2 ≤ 1 - (p.toReal - 1) * (c / 2) ^ 2 := by
      nlinarith
    have hsum : ‖(2⁻¹ : ℝ) • (x + y)‖ ≤ Real.sqrt (1 - (p.toReal - 1) * (c / 2) ^ 2) :=
      Real.le_sqrt_of_sq_le hsum_sq
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hsum
    dsimp only [δ]
    linarith

end UniformConvexLp

/-! ### Minimal-norm projection in complete uniformly convex spaces -/

section UniformConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [UniformConvexSpace E]

/-- Every nonempty closed convex subset of a complete uniformly convex Banach space contains a
unique element of minimal norm. -/
theorem existsUnique_norm_eq_iInf_of_isClosed_convex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    ∃! x₀ ∈ C, ∀ y ∈ C, ‖x₀‖ ≤ ‖y‖ := by
  set d : ℝ := sInf (norm '' C)
  have hbdd : BddBelow (norm '' C) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y⟩
  have hne_im : (norm '' C).Nonempty := hC_ne.image _
  have hd_le : ∀ y ∈ C, d ≤ ‖y‖ := fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
  have hd_nn : 0 ≤ d := le_csInf hne_im (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg y)
  have hex : ∀ n : ℕ, ∃ x ∈ C, ‖x‖ < d + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨r, ⟨x, hx, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne_im (lt_add_of_pos_right d (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨x, hx, hlt⟩
  choose x hx_mem hx_lt using hex
  have hCauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hm1 : ‖x m‖ < ε / 2 := (hx_lt m).trans_le (by
        rw [← hd0, zero_add]
        exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)).trans hN.le)
      have hn1 : ‖x n‖ < ε / 2 := (hx_lt n).trans_le (by
        rw [← hd0, zero_add]
        exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
      rw [dist_eq_norm]
      calc ‖x m - x n‖ ≤ ‖x m‖ + ‖x n‖ := norm_sub_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hm1 hn1
        _ = ε := by ring
    · obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E (div_pos hε (by linarith : 0 < d + 1))
      set η : ℝ := min 1 (δ * d / 4)
      have hη_pos : 0 < η := lt_min one_pos (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη_pos
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      by_contra hge
      push Not at hge
      rw [dist_eq_norm] at hge
      have hR_pos : 0 < d + η := by linarith
      have hR_le : d + η ≤ d + 1 := by linarith [min_le_left (1 : ℝ) (δ * d / 4)]
      have hxm : ‖(d + η)⁻¹ • x m‖ ≤ 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
        have hle_nat : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hm 1
        have h1 : 1 / ((m : ℝ) + 1) ≤ η :=
          (one_div_le_one_div_of_le (by positivity) hle_nat).trans hN.le
        linarith [hx_lt m]
      have hxn : ‖(d + η)⁻¹ • x n‖ ≤ 1 := by
        rw [norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_le_iff₀ hR_pos, mul_one]
        have hle_nat : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
        have h1 : 1 / ((n : ℝ) + 1) ≤ η :=
          (one_div_le_one_div_of_le (by positivity) hle_nat).trans hN.le
        linarith [hx_lt n]
      have hdiff : ε / (d + 1) ≤ ‖(d + η)⁻¹ • x m - (d + η)⁻¹ • x n‖ := by
        rw [← smul_sub, norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le), inv_mul_eq_div]
        calc ε / (d + 1) ≤ ε / (d + η) := div_le_div_of_nonneg_left hε.le hR_pos hR_le
          _ ≤ ‖x m - x n‖ / (d + η) := div_le_div_of_nonneg_right hge hR_pos.le
      have hsum := huc hxm hxn hdiff
      rw [← smul_add, norm_smul_of_nonneg (inv_nonneg.2 hR_pos.le),
        inv_mul_le_iff₀ hR_pos] at hsum
      have hmid_mem : (2⁻¹ : ℝ) • x m + (2⁻¹ : ℝ) • x n ∈ C :=
        hC_conv (hx_mem m) (hx_mem n) (by norm_num) (by norm_num) (by norm_num)
      have hmid_ge : d ≤ ‖(2⁻¹ : ℝ) • (x m + x n)‖ := by
        rw [smul_add]; exact hd_le _ hmid_mem
      rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hmid_ge
      have hη_le : η ≤ δ * d / 4 := min_le_right _ _
      have hδ_le : δ ≤ 2 := by
        have h0 : 0 ≤ ‖(d + η)⁻¹ • x m + (d + η)⁻¹ • x n‖ := norm_nonneg _
        have := huc hxm hxn hdiff
        linarith
      nlinarith
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hx₀_mem : x₀ ∈ C := hC_closed.mem_of_tendsto hx₀ (Eventually.of_forall hx_mem)
  have hx₀_norm : ‖x₀‖ = d := by
    refine le_antisymm ?_ (hd_le x₀ hx₀_mem)
    have hlim : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_add d
      rwa [add_zero] at h2
    exact le_of_tendsto_of_tendsto hx₀.norm hlim (Eventually.of_forall fun n ↦ (hx_lt n).le)
  refine ⟨x₀, ⟨hx₀_mem, fun y hy ↦ hx₀_norm ▸ hd_le y hy⟩, ?_⟩
  rintro y ⟨hy_mem, hy_min⟩
  have hy_norm : ‖y‖ = d := le_antisymm (hx₀_norm ▸ hy_min x₀ hx₀_mem) (hd_le y hy_mem)
  by_contra hne
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hx0 : x₀ = 0 := norm_eq_zero.1 (hx₀_norm.trans hd0.symm)
    have hy0 : y = 0 := norm_eq_zero.1 (hy_norm.trans hd0.symm)
    exact hne (hy0.trans hx0.symm)
  · have hpos : 0 < ‖y - x₀‖ := norm_sub_pos_iff.2 hne
    obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_mul_sub E hpos d
    have hsum := huc hy_norm.le hx₀_norm.le le_rfl
    have hmid : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • x₀ ∈ C :=
      hC_conv hy_mem hx₀_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_ge : d ≤ ‖(2⁻¹ : ℝ) • (y + x₀)‖ := by rw [smul_add]; exact hd_le _ hmid
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hmid_ge
    linarith

/-- Closest point projection onto a nonempty closed convex subset of a complete uniformly convex
Banach space. -/
theorem existsUnique_dist_eq_iInf_of_isClosed_convex {C : Set E}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (v : E) :
    ∃! x₀ ∈ C, ∀ y ∈ C, ‖v - x₀‖ ≤ ‖v - y‖ := by
  let S : Set E := (fun x ↦ v - x) '' C
  have hS_ne : S.Nonempty := hC_ne.image _
  have hS_closed : IsClosed S := by
    have heq : S = (fun z ↦ v - z) ⁻¹' C := by
      ext z
      simp only [S, mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [sub_sub_cancel]
      · intro hz; exact ⟨v - z, hz, sub_sub_cancel v z⟩
    rw [heq]
    exact hC_closed.preimage (continuous_const.sub continuous_id)
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hC_conv hx hy ha hb hab, ?_⟩
    have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
    calc v - (a • x + b • y)
        = (a • v + b • v) - (a • x + b • y) := by rw [hv]
      _ = a • (v - x) + b • (v - y) := by rw [smul_sub, smul_sub]; abel
  obtain ⟨z₀, ⟨⟨x₀, hx₀, rfl⟩, hz₀_min⟩, hz₀_uniq⟩ :=
    existsUnique_norm_eq_iInf_of_isClosed_convex hS_ne hS_closed hS_conv
  refine ⟨x₀, ⟨hx₀, fun y hy ↦ hz₀_min (v - y) ⟨y, hy, rfl⟩⟩, ?_⟩
  rintro y ⟨hy_mem, hy_min⟩
  have hzeq : v - y = v - x₀ := hz₀_uniq (v - y) ⟨⟨y, hy_mem, rfl⟩, by
    rintro _ ⟨w, hw, rfl⟩; exact hy_min w hw⟩
  exact sub_right_injective hzeq

end UniformConvexProjection

/-! ### Gateaux derivative of `‖·‖_p ^ p` and isometric Riesz representation -/

section GateauxAndRiesz

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pointwise derivative of `s ↦ ‖a + s • b‖ ^ p` for `1 < p` at every `t : ℝ` (including where
`a + t • b = 0`). -/
theorem hasDerivAt_norm_add_smul_rpow {p : ℝ} (hp : 1 < p) (a b : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖a + s • b‖ ^ p)
      (p * ⟪‖a + t • b‖ ^ (p - 2) • (a + t • b), b⟫) t := by
  by_cases h0 : a + t • b = 0
  · rw [h0, smul_zero, inner_zero_left, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have heq : (fun h : ℝ ↦ ‖a + (t + h) • b‖ ^ p - ‖a + t • b‖ ^ p - (0 : ℝ)) =
        fun h : ℝ ↦ |h| ^ p * ‖b‖ ^ p := by
      funext h
      have h1 : a + (t + h) • b = h • b := by
        rw [add_smul, ← add_assoc, h0, zero_add]
      rw [h1, h0, norm_zero, Real.zero_rpow (by linarith), sub_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg h) (norm_nonneg b)]
    simp only [smul_zero, heq]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    by_cases hb : ‖b‖ = 0
    · refine Eventually.of_forall fun h ↦ ?_
      rw [hb, Real.zero_rpow (by linarith), mul_zero, norm_zero]
      exact mul_nonneg hc.le (norm_nonneg h)
    · have hbp : 0 < ‖b‖ ^ p := Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb)) p
      set δ : ℝ := (c / ‖b‖ ^ p) ^ (1 / (p - 1))
      have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hc hbp) _
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg h) p) hbp.le),
        Real.norm_eq_abs]
      rcases eq_or_lt_of_le (abs_nonneg h) with habs0 | habs_pos
      · rw [← habs0, Real.zero_rpow (by linarith), zero_mul, mul_zero]
      · have hle : |h| ^ (p - 1) ≤ c / ‖b‖ ^ p := by
          have h1 := Real.rpow_le_rpow habs_pos.le hh.le (by linarith : 0 ≤ p - 1)
          dsimp only [δ] at h1
          rwa [← Real.rpow_mul (div_pos hc hbp).le, one_div_mul_cancel (by linarith : p - 1 ≠ 0),
            Real.rpow_one] at h1
        have hmul : |h| ^ (p - 1) * ‖b‖ ^ p ≤ c := (le_div_iff₀ hbp).1 hle
        calc |h| ^ p * ‖b‖ ^ p = |h| * (|h| ^ (p - 1) * ‖b‖ ^ p) := by
              rw [← mul_assoc, ← Real.rpow_one_add' (abs_nonneg h) (by linarith : 1 + (p - 1) ≠ 0)]
              ring_nf
          _ ≤ |h| * c := mul_le_mul_of_nonneg_left hmul habs_pos.le
          _ = c * |h| := mul_comm _ _
  · have hpos : 0 < ‖a + t • b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h0)
    have hsq_deriv : HasDerivAt (fun s : ℝ ↦ ‖a + s • b‖ ^ 2) (2 * ⟪a + t • b, b⟫) t := by
      have heq : (fun s : ℝ ↦ ‖a + s • b‖ ^ 2) = fun s ↦ ‖a‖ ^ 2 + 2 * ⟪a, b⟫ * s + ‖b‖ ^ 2 * s ^ 2 := by
        funext s
        rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right]
        ring
      rw [heq]
      have hd1 : HasDerivAt (fun s : ℝ ↦ ‖a‖ ^ 2 + 2 * ⟪a, b⟫ * s) (2 * ⟪a, b⟫ * 1) t :=
        ((hasDerivAt_id t).const_mul (2 * ⟪a, b⟫)).const_add (‖a‖ ^ 2)
      have hd2 : HasDerivAt (fun s : ℝ ↦ ‖b‖ ^ 2 * s ^ 2) (‖b‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul (‖b‖ ^ 2)
      have hd := hd1.add hd2
      convert hd using 1
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      ring
    have hrpow : HasDerivAt (fun s : ℝ ↦ (‖a + s • b‖ ^ 2) ^ (p / 2))
        ((p / 2) * (‖a + t • b‖ ^ 2) ^ (p / 2 - 1) * (2 * ⟪a + t • b, b⟫)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hpos.ne')) hsq_deriv
    have hfun : (fun s : ℝ ↦ (‖a + s • b‖ ^ 2) ^ (p / 2)) = fun s : ℝ ↦ ‖a + s • b‖ ^ p := by
      funext s
      rw [← Real.rpow_natCast ‖a + s • b‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
      ring_nf
    rw [hfun] at hrpow
    convert hrpow using 1
    rw [inner_smul_left, RCLike.conj_to_real, ← Real.rpow_natCast ‖a + t • b‖ 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]
    have hexp : (2 : ℝ) * (p / 2 - 1) = p - 2 := by ring
    rw [hexp]
    ring

/-- Pointwise subgradient inequality for `‖·‖ ^ p / p` (`1 < p`):
`‖v‖ ^ p / p - ‖u‖ ^ p / p ≥ ⟪‖u‖ ^ (p - 2) • u, v - u⟫`. -/
theorem norm_rpow_sub_ge_inner {p : ℝ} (hp : 1 < p) (u v : X) :
    ⟪‖u‖ ^ (p - 2) • u, v - u⟫ ≤ (‖v‖ ^ p - ‖u‖ ^ p) / p := by
  have hp0 : 0 < p := by linarith
  -- Use `ConvexOn.slope_mono` / `ConvexOn.rightDeriv_le_slope` on `f(s) = ‖u + s • (v - u)‖ ^ p`.
  set f : ℝ → ℝ := fun s ↦ ‖u + s • (v - u)‖ ^ p
  have hconv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, f]
    have hlin : u + (a * s + b * t) • (v - u) = a • (u + s • (v - u)) + b • (u + t • (v - u)) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
      have hu : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
      calc u + ((a * s) • (v - u) + (b * t) • (v - u))
          = (a • u + b • u) + ((a * s) • (v - u) + (b * t) • (v - u)) := by rw [hu]
        _ = a • u + (a * s) • (v - u) + (b • u + (b * t) • (v - u)) := by abel
    rw [hlin]
    have htri : ‖a • (u + s • (v - u)) + b • (u + t • (v - u))‖ ≤
        a * ‖u + s • (v - u)‖ + b * ‖u + t • (v - u)‖ := by
      calc _ ≤ ‖a • (u + s • (v - u))‖ + ‖b • (u + t • (v - u))‖ := norm_add_le _ _
        _ = a * ‖u + s • (v - u)‖ + b * ‖u + t • (v - u)‖ := by
            rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
    calc ‖a • (u + s • (v - u)) + b • (u + t • (v - u))‖ ^ p
        ≤ (a * ‖u + s • (v - u)‖ + b * ‖u + t • (v - u)‖) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      _ ≤ a * ‖u + s • (v - u)‖ ^ p + b * ‖u + t • (v - u)‖ ^ p :=
          (convexOn_rpow hp.le).2 (norm_nonneg _) (norm_nonneg _) ha hb hab
  have hd : HasDerivAt f (p * ⟪‖u‖ ^ (p - 2) • u, v - u⟫) 0 := by
    simpa only [f, zero_smul, add_zero] using hasDerivAt_norm_add_smul_rpow hp u (v - u) 0
  have hslope_le : ∀ s ∈ Ioi (0 : ℝ), s ≤ 1 → slope f 0 s ≤ slope f 0 1 := fun s hs hs1 ↦ by
    rw [slope_def_field, slope_def_field]
    exact hconv.secant_mono (mem_univ 0) (mem_univ s) (mem_univ 1) hs.ne' one_ne_zero hs1
  have htend : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 (p * ⟪‖u‖ ^ (p - 2) • u, v - u⟫)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.1 (hd.hasDerivWithinAt (s := Ioi 0)))
    rwa [sdiff_singleton_eq_self (by simp)] at h
  have hle : p * ⟪‖u‖ ^ (p - 2) • u, v - u⟫ ≤ slope f 0 1 :=
    le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s hs ↦ hslope_le s hs.1 hs.2.le)
  rw [slope_def_field, sub_zero, div_one] at hle
  dsimp only [f] at hle
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at hle
  rw [le_div_iff₀ hp0]
  linarith

/-- **Gateaux derivative of `‖·‖_p ^ p` in `Lp X p μ`** (`1 < p < ∞`). -/
theorem hasDerivAt_lp_norm_rpow {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (f g : Lp X p μ) :
    Integrable (fun x ↦ p.toReal * ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫) μ ∧
    HasDerivAt (fun s : ℝ ↦ ‖f + s • g‖ ^ p.toReal)
      (p.toReal * ∫ x, ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫ ∂μ) 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1_real : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    simpa using h
  have hp0_real : 0 < p.toReal := by linarith
  -- Express `‖f + s • g‖ ^ p` as `∫ ‖f x + s • g x‖ ^ p ∂μ`
  have hfun : (fun s : ℝ ↦ ‖f + s • g‖ ^ p.toReal) = fun s : ℝ ↦ ∫ x, ‖f x + s • g x‖ ^ p.toReal ∂μ := by
    funext s
    rw [lp_norm_rpow_eq_integral hp0 hp_top]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f (s • g), Lp.coeFn_smul s g] with x hadd hsm
    simp only [Pi.add_apply, Pi.smul_apply] at hadd hsm
    rw [hadd, hsm]
  rw [hfun]
  -- Dominating integrable bound on `s ∈ (-1, 1)`
  have hf_int := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp f)
  have hg_int := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp g)
  set bound : α → ℝ := fun x ↦ p.toReal * (2 ^ (p.toReal - 1) * (‖f x‖ ^ p.toReal + ‖g x‖ ^ p.toReal))
  have hbound_int : Integrable bound μ :=
    ((hf_int.add hg_int).const_mul _).const_mul _
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ ‖f x + s • g x‖ ^ p.toReal) μ := fun s ↦
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0_real.le).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).add ((Lp.aestronglyMeasurable g).const_smul s)).norm
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ p.toReal * ⟪‖f x + (0 : ℝ) • g x‖ ^ (p.toReal - 2) • (f x + (0 : ℝ) • g x), g x⟫) μ := by
    have hsm : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (p.toReal - 2) • f x) μ := by
      have h1 : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (p.toReal - 2)) μ :=
        ((measurable_id.pow_const (p.toReal - 2)).comp_aemeasurable
          (Lp.aestronglyMeasurable f).norm.aemeasurable).aestronglyMeasurable
      exact h1.smul (Lp.aestronglyMeasurable f)
    have hinner : AEStronglyMeasurable (fun x ↦ ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫) μ :=
      continuous_inner.comp_aestronglyMeasurable (hsm.prodMk (Lp.aestronglyMeasurable g))
    simpa only [zero_smul, add_zero] using hinner.const_mul p.toReal
  have hF_bound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖p.toReal * ⟪‖f x + s • g x‖ ^ (p.toReal - 2) • (f x + s • g x), g x⟫‖ ≤ bound x := by
    refine Eventually.of_forall fun x s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [norm_mul, Real.norm_of_nonneg hp0_real.le]
    have hdu_norm : ‖‖f x + s • g x‖ ^ (p.toReal - 2) • (f x + s • g x)‖ =
        ‖f x + s • g x‖ ^ (p.toReal - 1) := by
      by_cases hz : f x + s • g x = 0
      · simp [hz, Real.zero_rpow (by linarith : p.toReal - 1 ≠ 0)]
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one (norm_pos_iff.2 hz).ne', show p.toReal - 2 + 1 = p.toReal - 1 by ring]
    have hcs : ‖⟪‖f x + s • g x‖ ^ (p.toReal - 2) • (f x + s • g x), g x⟫‖ ≤
        ‖f x + s • g x‖ ^ (p.toReal - 1) * ‖g x‖ := by
      rw [Real.norm_eq_abs, ← hdu_norm]
      exact abs_real_inner_le_norm _ _
    have hsum_le : ‖f x + s • g x‖ ≤ ‖f x‖ + ‖g x‖ := by
      calc ‖f x + s • g x‖ ≤ ‖f x‖ + ‖s • g x‖ := norm_add_le _ _
        _ = ‖f x‖ + |s| * ‖g x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖f x‖ + 1 * ‖g x‖ := by gcongr
        _ = ‖f x‖ + ‖g x‖ := by rw [one_mul]
    have hprod : ‖f x + s • g x‖ ^ (p.toReal - 1) * ‖g x‖ ≤ (‖f x‖ + ‖g x‖) ^ p.toReal := by
      calc ‖f x + s • g x‖ ^ (p.toReal - 1) * ‖g x‖
          ≤ (‖f x‖ + ‖g x‖) ^ (p.toReal - 1) * (‖f x‖ + ‖g x‖) := by
            refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hsum_le (by linarith))
              (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
        _ = (‖f x‖ + ‖g x‖) ^ p.toReal := by
            rcases eq_or_lt_of_le (add_nonneg (norm_nonneg (f x)) (norm_nonneg (g x))) with h0 | hpos
            · rw [← h0, mul_zero, Real.zero_rpow hp0_real.ne']
            · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    have hpow_add : (‖f x‖ + ‖g x‖) ^ p.toReal ≤
        2 ^ (p.toReal - 1) * (‖f x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) := by
      have hconv := (convexOn_rpow hp1_real.le).2 (norm_nonneg (f x)) (norm_nonneg (g x))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have h1 : (1 / 2 : ℝ) * ‖f x‖ + 1 / 2 * ‖g x‖ = (‖f x‖ + ‖g x‖) / 2 := by ring
      rw [h1, Real.div_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)] at hconv
      have h2p : (0 : ℝ) < 2 ^ p.toReal := Real.rpow_pos_of_pos two_pos _
      rw [div_le_iff₀ h2p] at hconv
      have h2eq : 2 ^ p.toReal * (1 / 2 : ℝ) = 2 ^ (p.toReal - 1) := by
        rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
      calc (‖f x‖ + ‖g x‖) ^ p.toReal
          ≤ (1 / 2 * ‖f x‖ ^ p.toReal + 1 / 2 * ‖g x‖ ^ p.toReal) * 2 ^ p.toReal := hconv
        _ = (2 ^ p.toReal * (1 / 2)) * (‖f x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) := by ring
        _ = 2 ^ (p.toReal - 1) * (‖f x‖ ^ p.toReal + ‖g x‖ ^ p.toReal) := by rw [h2eq]
    dsimp only [bound]
    exact mul_le_mul_of_nonneg_left (hcs.trans (hprod.trans hpow_add)) hp0_real.le
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall hF_meas)
    (by simpa only [zero_smul, add_zero] using hf_int)
    hF'_meas hF_bound hbound_int
    (Eventually.of_forall fun x s _ ↦ hasDerivAt_norm_add_smul_rpow hp1_real (f x) (g x) s)
  simp only [zero_smul, add_zero] at hmain
  rw [integral_const_mul] at hmain
  exact hmain

/-- First-order optimality condition in `Lp X p μ` (`1 < p < ∞`):
`(∀ t : ℝ, ‖f‖ ≤ ‖f + t • g‖) ↔ ∫ x, ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫ ∂μ = 0`. -/
theorem forall_norm_le_add_smul_iff_integral_inner_eq_zero {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (f g : Lp X p μ) :
    (∀ t : ℝ, ‖f‖ ≤ ‖f + t • g‖) ↔
      ∫ x, ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫ ∂μ = 0 := by
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp1_real : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp1
    simpa using h
  have hp0_real : 0 < p.toReal := by linarith
  obtain ⟨hint_mul, hderiv⟩ := hasDerivAt_lp_norm_rpow hp1 hp_top f g
  constructor
  · intro hmin
    have hismin : IsLocalMin (fun s : ℝ ↦ ‖f + s • g‖ ^ p.toReal) 0 := by
      refine Filter.Eventually.of_forall fun s ↦ ?_
      change ‖f + (0 : ℝ) • g‖ ^ p.toReal ≤ ‖f + s • g‖ ^ p.toReal
      rw [zero_smul, add_zero]
      exact Real.rpow_le_rpow (norm_nonneg f) (hmin s) hp0_real.le
    have hd0 : p.toReal * ∫ x, ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫ ∂μ = 0 := by
      have := hismin.deriv_eq_zero
      rwa [hderiv.deriv] at this
    exact (mul_eq_zero.1 hd0).resolve_left hp0_real.ne'
  · intro hzero t
    have hpt : ∀ x : α, ⟪‖f x‖ ^ (p.toReal - 2) • f x, t • g x⟫ ≤
        (‖f x + t • g x‖ ^ p.toReal - ‖f x‖ ^ p.toReal) / p.toReal := fun x ↦ by
      simpa only [add_sub_cancel_left] using norm_rpow_sub_ge_inner hp1_real (f x) (f x + t • g x)
    have hint_inner : Integrable (fun x ↦ ⟪‖f x‖ ^ (p.toReal - 2) • f x, g x⟫) μ := by
      have h := hint_mul.div_const p.toReal
      refine h.congr (Eventually.of_forall fun x ↦ ?_)
      simp [mul_div_cancel_left₀ _ hp0_real.ne']
    have hf_int := integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp f)
    have hftg_int : Integrable (fun x ↦ ‖f x + t • g x‖ ^ p.toReal) μ := by
      refine (integrable_norm_rpow_of_memLp hp0 hp_top (Lp.memLp (f + t • g))).congr ?_
      filter_upwards [Lp.coeFn_add f (t • g), Lp.coeFn_smul t g] with x hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply] at hadd hsm
      rw [hadd, hsm]
    have hint_le := integral_mono (hint_inner.const_mul t |>.congr (Eventually.of_forall fun x ↦ by
      rw [inner_smul_right])) ((hftg_int.sub hf_int).div_const p.toReal) hpt
    have hlhs_zero : ∫ x, ⟪‖f x‖ ^ (p.toReal - 2) • f x, t • g x⟫ ∂μ = 0 := by
      simp_rw [inner_smul_right]
      rw [integral_const_mul, hzero, mul_zero]
    simp only [Pi.sub_apply] at hint_le
    rw [hlhs_zero, integral_div,
      integral_sub (f := fun x ↦ ‖f x + t • g x‖ ^ p.toReal) (g := fun x ↦ ‖f x‖ ^ p.toReal)
        hftg_int hf_int] at hint_le
    have hnorm_ftg : ∫ x, ‖f x + t • g x‖ ^ p.toReal ∂μ = ‖f + t • g‖ ^ p.toReal := by
      rw [lp_norm_rpow_eq_integral hp0 hp_top]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add f (t • g), Lp.coeFn_smul t g] with x hadd hsm
      simp only [Pi.add_apply, Pi.smul_apply] at hadd hsm
      rw [hadd, hsm]
    rw [hnorm_ftg, ← lp_norm_rpow_eq_integral hp0 hp_top f, div_nonneg_iff] at hint_le
    have hpow_le : ‖f‖ ^ p.toReal ≤ ‖f + t • g‖ ^ p.toReal := by
      rcases hint_le with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    exact (Real.rpow_le_rpow_iff (norm_nonneg f) (norm_nonneg _) hp0_real).1 hpow_le

/-- The pointwise duality map `x ↦ ‖f x‖ ^ (q - 2) • f x` maps `Lp X q μ` into `Lp X p μ` for
Hölder conjugate `1 < p, q < ∞`. -/
theorem memLp_duality_of_memLp {p q : ℝ≥0∞} [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (f : Lp X q μ) :
    MemLp (fun x ↦ ‖f x‖ ^ (q.toReal - 2) • f x) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq1 : 1 < q := by
    refine lt_of_le_of_ne hpq.symm.one_le ?_
    intro hqeq
    have hinv := hpq.inv_add_inv_eq_one
    rw [← hqeq, inv_one] at hinv
    have hp_inv0 : p⁻¹ = 0 := by
      have h1 : 1 + p⁻¹ = 1 + 0 := by rw [add_comm, add_zero]; exact hinv
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
    exact hp_top (ENNReal.inv_eq_zero.1 hp_inv0)
  have hq_top : q ≠ ⊤ := by
    intro h
    have hinv := hpq.inv_add_inv_eq_one
    rw [h, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
    exact hp1.ne' hinv
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (q.toReal - 2) • f x) μ := by
    have h1 : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ (q.toReal - 2)) μ :=
      ((measurable_id.pow_const (q.toReal - 2)).comp_aemeasurable
        (Lp.aestronglyMeasurable f).norm.aemeasurable).aestronglyMeasurable
    exact h1.smul (Lp.aestronglyMeasurable f)
  rw [MemLp, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hmeas]
  have hq_fin : eLpNorm f q μ < ⊤ := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top (Lp.aestronglyMeasurable f)] at hq_fin
  have hpt : ∀ x, ‖‖f x‖ ^ (q.toReal - 2) • f x‖ₑ ^ p.toReal = ‖f x‖ₑ ^ q.toReal := fun x ↦ by
    by_cases hz : f x = 0
    · simp [hz, ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top),
        ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hq0 hq_top)]
    · have hnorm : ‖‖f x‖ ^ (q.toReal - 2) • f x‖ = ‖f x‖ ^ (q.toReal - 1) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_add_one (norm_pos_iff.2 hz).ne', show q.toReal - 2 + 1 = q.toReal - 1 by ring]
      rw [← ofReal_norm, hnorm,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul (norm_nonneg _),
        show (q.toReal - 1) * p.toReal = q.toReal by
          have := hconj.symm.sub_one_mul_conj
          linarith,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  simp_rw [hpt]
  have hlint_lt : ∫⁻ x, ‖f x‖ₑ ^ q.toReal ∂μ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hq0 hq_top))] at hq_fin
    exact lt_irrefl ⊤ hq_fin
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ENNReal.toReal_nonneg) hlint_lt.ne

/-- **Isometric Riesz representation for Hilbert-valued `L^q` spaces** (`1 < p, q < ∞`,
`p.HolderConjugate q`, `[CompleteSpace X]`):
`Lp X p μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp X q μ)`, sending `w` to `g ↦ ∫ x, ⟪w x, g x⟫ ∂μ`. -/
noncomputable def lpHilbertDualEquiv [CompleteSpace X] {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Lp X p μ ≃ₗᵢ[ℝ] StrongDual ℝ (Lp X q μ) := by
  have hq1 : 1 < q := by
    refine lt_of_le_of_ne hpq.symm.one_le ?_
    intro hqeq
    have hinv := hpq.inv_add_inv_eq_one
    rw [← hqeq, inv_one] at hinv
    have : p⁻¹ = 0 := by
      have h1 : 1 + p⁻¹ = 1 + 0 := by rw [add_comm, add_zero]; exact hinv
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h1
    exact hp_top (ENNReal.inv_eq_zero.1 this)
  have hq_top : q ≠ ⊤ := by
    intro h
    have hinv := hpq.inv_add_inv_eq_one
    rw [h, ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hinv
    exact hp1.ne' hinv
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hconj : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp1_real : 1 < p.toReal := hconj.lt
  have hq1_real : 1 < q.toReal := hconj.symm.lt
  letI : UniformConvexSpace (Lp X q μ) := uniformConvexSpace_Lp hq1 hq_top
  let Φ : Lp X p μ →L[ℝ] StrongDual ℝ (Lp X q μ) := (innerSL ℝ).lpPairing μ p q
  have hΦ_apply : ∀ (w : Lp X p μ) (g : Lp X q μ), Φ w g = ∫ x, ⟪w x, g x⟫ ∂μ := fun w g ↦
    (innerSL ℝ).lpPairing_eq_integral w g
  have hΦ_le : ∀ w : Lp X p μ, ‖Φ w‖ ≤ ‖w‖ := fun w ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun g ↦ ?_
    rw [hΦ_apply]
    have hholder : ‖(innerSL ℝ).holder 1 w g‖ ≤ ‖innerSL ℝ‖ * ‖w‖ * ‖g‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le (innerSL ℝ) w g
    have hB : ‖(innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [one_mul]
      exact abs_real_inner_le_norm u v
    have hint_le : ‖∫ x, ⟪w x, g x⟫ ∂μ‖ ≤ ‖(innerSL ℝ).holder 1 w g‖ := by
      have heq : ∫ x, ⟪w x, g x⟫ ∂μ = ∫ x, ((innerSL ℝ).holder 1 w g) x ∂μ :=
        integral_congr_ae (((innerSL ℝ).coeFn_holder w g).symm)
      rw [heq]
      calc ‖∫ x, ((innerSL ℝ).holder 1 w g) x ∂μ‖
          ≤ ∫ x, ‖((innerSL ℝ).holder 1 w g) x‖ ∂μ := norm_integral_le_integral_norm _
        _ = ‖(innerSL ℝ).holder 1 w g‖ := by
            have h := lp_norm_rpow_eq_integral (p := 1) one_ne_zero ENNReal.one_ne_top
              ((innerSL ℝ).holder 1 w g)
            simpa using h.symm
    have hmul : ‖innerSL ℝ‖ * ‖w‖ * ‖g‖ ≤ 1 * ‖w‖ * ‖g‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg w)) (norm_nonneg g)
    linarith
  have hΦ_iso : ∀ w : Lp X p μ, ‖Φ w‖ = ‖w‖ := fun w ↦ by
    refine le_antisymm (hΦ_le w) ?_
    by_cases hw : w = 0
    · rw [hw, norm_zero]
      exact ContinuousLinearMap.opNorm_nonneg _
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let g_mem : MemLp (fun x ↦ ‖w x‖ ^ (p.toReal - 2) • w x) q μ :=
        memLp_duality_of_memLp hq1 hq_top w
      let g : Lp X q μ := g_mem.toLp _
      have hg_norm : ‖g‖ ^ q.toReal = ‖w‖ ^ p.toReal := by
        rw [lp_norm_rpow_eq_integral hq0 hq_top, lp_norm_rpow_eq_integral hp0 hp_top]
        refine integral_congr_ae ?_
        filter_upwards [g_mem.coeFn_toLp] with x hx
        rw [hx]
        by_cases hz : w x = 0
        · simp [hz, Real.zero_rpow (by linarith : q.toReal ≠ 0),
            Real.zero_rpow (by linarith : p.toReal ≠ 0)]
        · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_add_one (norm_pos_iff.2 hz).ne', show p.toReal - 2 + 1 = p.toReal - 1 by ring,
            ← Real.rpow_mul (norm_nonneg _), hconj.sub_one_mul_conj]
      have hpair : Φ w g = ‖w‖ ^ p.toReal := by
        rw [hΦ_apply, lp_norm_rpow_eq_integral hp0 hp_top]
        refine integral_congr_ae ?_
        filter_upwards [g_mem.coeFn_toLp] with x hx
        rw [hx, inner_smul_right, real_inner_self_eq_norm_sq]
        by_cases hz : w x = 0
        · simp [hz, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
        · rw [← Real.rpow_natCast ‖w x‖ 2, ← Real.rpow_add (norm_pos_iff.2 hz), Nat.cast_ofNat]
          ring_nf
      have hbound : ‖w‖ ^ p.toReal ≤ ‖Φ w‖ * ‖g‖ := by
        have h1 := (Φ w).le_opNorm g
        rw [hpair, Real.norm_of_nonneg (Real.rpow_nonneg hw_pos.le _)] at h1
        exact h1
      have hg_eq : ‖g‖ = ‖w‖ ^ (p.toReal - 1) := by
        have h1 := congrArg (fun r : ℝ ↦ r ^ (1 / q.toReal)) hg_norm
        rw [← Real.rpow_mul (norm_nonneg g), mul_one_div_cancel (by linarith : q.toReal ≠ 0),
          Real.rpow_one, ← Real.rpow_mul hw_pos.le] at h1
        rw [h1]
        congr 1
        have := hconj.inv_add_inv_eq_one
        field_simp [(by linarith : p.toReal ≠ 0), (by linarith : q.toReal ≠ 0)] at this ⊢
        linarith
      rw [hg_eq] at hbound
      have hw_p : ‖w‖ ^ p.toReal = ‖w‖ * ‖w‖ ^ (p.toReal - 1) := by
        rw [← Real.rpow_one_add' hw_pos.le (by linarith : 1 + (p.toReal - 1) ≠ 0)]
        ring_nf
      rw [hw_p] at hbound
      exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hw_pos _)
  have hΦ_surj : Function.Surjective Φ := by
    intro Λ
    by_cases hΛ : Λ = 0
    · exact ⟨0, by simp [hΛ]⟩
    · have hH_ne : ({g : Lp X q μ | Λ g = 1}).Nonempty := by
        have hex : ∃ g : Lp X q μ, Λ g ≠ 0 := by
          by_contra h; push Not at h; exact hΛ (ContinuousLinearMap.ext h)
        obtain ⟨g, hg⟩ := hex
        exact ⟨(Λ g)⁻¹ • g, by simp [map_smul, inv_mul_cancel₀ hg]⟩
      have hH_closed : IsClosed {g : Lp X q μ | Λ g = 1} :=
        isClosed_eq Λ.continuous continuous_const
      have hH_conv : Convex ℝ {g : Lp X q μ | Λ g = 1} := by
        intro g₁ hg₁ g₂ hg₂ a b _ _ hab
        simp only [mem_ofPred_eq] at hg₁ hg₂ ⊢
        rw [map_add, map_smul, map_smul, hg₁, hg₂, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]
      obtain ⟨g₀, ⟨hg₀_mem, hg₀_min⟩, -⟩ :=
        existsUnique_norm_eq_iInf_of_isClosed_convex hH_ne hH_closed hH_conv
      simp only [mem_ofPred_eq] at hg₀_mem
      have hg₀_ne : g₀ ≠ 0 := fun h ↦ by simp [h] at hg₀_mem
      have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.2 hg₀_ne
      have hker : ∀ h : Lp X q μ, Λ h = 0 →
          ∫ x, ⟪‖g₀ x‖ ^ (q.toReal - 2) • g₀ x, h x⟫ ∂μ = 0 := by
        intro h hh
        rw [← forall_norm_le_add_smul_iff_integral_inner_eq_zero hq1 hq_top]
        intro t
        refine hg₀_min (g₀ + t • h) ?_
        simp [map_add, map_smul, hg₀_mem, hh]
      let w_mem : MemLp (fun x ↦ ‖g₀ x‖ ^ (q.toReal - 2) • g₀ x) p μ :=
        memLp_duality_of_memLp hp1 hp_top g₀
      let w₀ : Lp X p μ := w_mem.toLp _
      refine ⟨(‖g₀‖ ^ q.toReal)⁻¹ • w₀, ?_⟩
      ext g
      have hdecomp : Λ (g - Λ g • g₀) = 0 := by
        simp [map_sub, map_smul, hg₀_mem]
      have h0 := hker (g - Λ g • g₀) hdecomp
      have hw₀_pair : ∀ u : Lp X q μ, Φ w₀ u = ∫ x, ⟪‖g₀ x‖ ^ (q.toReal - 2) • g₀ x, u x⟫ ∂μ :=
        fun u ↦ by
          rw [hΦ_apply]
          refine integral_congr_ae ?_
          filter_upwards [w_mem.coeFn_toLp] with x hx
          rw [hx]
      have hΦ_sub : Φ w₀ (g - Λ g • g₀) = 0 := by rw [hw₀_pair, h0]
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hΦ_sub
      have hΦ_self : Φ w₀ g₀ = ‖g₀‖ ^ q.toReal := by
        rw [hw₀_pair, lp_norm_rpow_eq_integral hq0 hq_top]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        by_cases hz : g₀ x = 0
        · simp [hz, Real.zero_rpow (by linarith : q.toReal ≠ 0)]
        · rw [← Real.rpow_natCast ‖g₀ x‖ 2, ← Real.rpow_add (norm_pos_iff.2 hz), Nat.cast_ofNat]
          ring_nf
      rw [map_smul, smul_apply, smul_eq_mul, hΦ_sub, hΦ_self,
        mul_comm (Λ g), ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hg₀_pos q.toReal).ne',
        one_mul]
  let Φ_iso : Lp X p μ →ₗᵢ[ℝ] StrongDual ℝ (Lp X q μ) :=
    { toLinearMap := Φ.toLinearMap
      norm_map' := hΦ_iso }
  exact LinearIsometryEquiv.ofSurjective Φ_iso hΦ_surj

@[simp]
theorem lpHilbertDualEquiv_apply [CompleteSpace X] {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (w : Lp X p μ) (g : Lp X q μ) :
    lpHilbertDualEquiv (X := X) (μ := μ) (p := p) (q := q) hp1 hp_top w g =
      ∫ x, ⟪w x, g x⟫ ∂μ :=
  (innerSL ℝ).lpPairing_eq_integral w g

/-- Existential/uniqueness form of Riesz representation on `Lp X q μ`: every continuous linear
functional on `Lp X q μ` (`1 < p, q < ∞` conjugate) is represented by a unique `w ∈ Lp X p μ`
with `‖w‖ = ‖Λ‖`. -/
theorem existsUnique_integral_inner_eq [CompleteSpace X] {p q : ℝ≥0∞}
    [hpq : p.HolderConjugate q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (Λ : StrongDual ℝ (Lp X q μ)) :
    ∃! w : Lp X p μ, (∀ g : Lp X q μ, Λ g = ∫ x, ⟪w x, g x⟫ ∂μ) ∧ ‖w‖ = ‖Λ‖ := by
  let e := lpHilbertDualEquiv (X := X) (μ := μ) (p := p) (q := q) hp1 hp_top
  refine ⟨e.symm Λ, ⟨fun g ↦ ?_, ?_⟩, ?_⟩
  · have h := congrArg (fun f : StrongDual ℝ (Lp X q μ) ↦ f g) (e.apply_symm_apply Λ)
    simpa only [e, lpHilbertDualEquiv_apply] using h.symm
  · exact e.symm.norm_map Λ
  · rintro w ⟨hw, -⟩
    have heq : e w = Λ := by
      ext g
      rw [lpHilbertDualEquiv_apply, hw g]
    exact e.injective (heq.trans (e.apply_symm_apply Λ).symm)

end GateauxAndRiesz

end GradientFlows
