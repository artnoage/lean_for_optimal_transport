module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch5.ConvexResolvent
public import GradientFlows.Ch5.AleksandrovTaylor
public import GradientFlows.Ch5.Aleksandrov
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Hessian coercivity and determinant positivity for strongly convex functions

Part (D) of `AGS-5.5.4` (Theorem 5.5.4, p. 131 of Ambrosio, Gigli and Savaré, *Gradient Flows*,
second edition, 2008): if `g : E → ℝ` is `m`-strongly convex (`StrongConvexOn univ m g`, `m > 0`),
then `∂g` is `m`-strongly monotone, every derivative `H` of `∇g` on `D(∇g)` (or of any subgradient
selection, or any Hessian in a second-order Taylor expansion) satisfies `m ‖v‖² ≤ ⟪H v, v⟫`,
hence `|det H| > 0`, and when `H` is symmetric, `m ^ (dim E) ≤ det H` (so `det H > 0`).

## Main theorems
* `GradientFlows.HasSubgradientAt.strong_ineq_of_strongConvexOn` —
  `g x + ⟪p, y - x⟫ + (m / 2) * ‖y - x‖ ^ 2 ≤ g y`.
* `GradientFlows.HasSubgradientAt.strong_monotone_of_strongConvexOn`,
  `GradientFlows.gradient_strong_monotone_of_strongConvexOn` —
  `m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪p₁ - p₂, x₁ - x₂⟫`.
* `GradientFlows.inner_hessian_ge_of_hasFDerivAt_subgradient`,
  `GradientFlows.inner_hessian_ge_of_isLittleO_taylor`,
  `GradientFlows.inner_hessian_ge_of_hasFDerivWithinAt_gradient` —
  coercivity `m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫`.
* `GradientFlows.abs_det_pos_of_coercive`,
  `GradientFlows.pow_finrank_le_det_of_isSymmetric_of_coercive`,
  `GradientFlows.det_pos_of_isSymmetric_of_coercive` — linear-algebraic determinant bounds.
* `GradientFlows.abs_det_pos_of_hasFDerivWithinAt_gradient_of_strongConvexOn`,
  `GradientFlows.pow_finrank_le_det_of_hasFDerivAt_subgradient_of_strongConvexOn`,
  `GradientFlows.det_pos_of_hasFDerivAt_subgradient_of_strongConvexOn` — `|det ∇²g| > 0`
  and `m ^ (dim E) ≤ det ∇²g` for strongly convex functions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped RealInnerProductSpace

namespace GradientFlows

/-! ### Section 1: Strong subgradient inequality, strong monotonicity, and coercivity -/

section StrongConvexBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an `m`-strongly convex function `g : E → ℝ`, every subgradient `p ∈ ∂g(x)` satisfies
the quadratic lower bound `g x + ⟪p, y - x⟫ + (m / 2) * ‖y - x‖² ≤ g y`. -/
theorem HasSubgradientAt.strong_ineq_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) {p x : E} (hp : HasSubgradientAt g p x) (y : E) :
    g x + ⟪p, y - x⟫ + (m / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ g y := by
  have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪p, y - x⟫ + (1 - t) * (m / 2 : ℝ) * ‖y - x‖ ^ 2 ≤ g y - g x := by
    rintro t ⟨ht0, ht1⟩
    have hconv := hg.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hsub := hp (x + t • (y - x))
    simp only [add_sub_cancel_left, inner_smul_right] at hsub
    rw [hcomb, norm_sub_rev] at hconv
    simp only [smul_eq_mul] at hconv
    have hineq : t * (⟪p, y - x⟫ + (1 - t) * (m / 2 : ℝ) * ‖y - x‖ ^ 2) ≤ t * (g y - g x) := by
      nlinarith
    exact le_of_mul_le_mul_left hineq ht0
  have hlim : Tendsto (fun t : ℝ => ⟪p, y - x⟫ + (1 - t) * (m / 2 : ℝ) * ‖y - x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (⟪p, y - x⟫ + (m / 2 : ℝ) * ‖y - x‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ => ⟪p, y - x⟫ + (1 - t) * (m / 2 : ℝ) * ‖y - x‖ ^ 2) := by
      fun_prop
    simpa using (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi (0 : ℝ))).tendsto
  have hle := le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hstep)
  linarith

/-- Strong monotonicity of `∂g` for an `m`-strongly convex function:
`m * ‖x₁ - x₂‖² ≤ ⟪p₁ - p₂, x₁ - x₂⟫`. -/
theorem HasSubgradientAt.strong_monotone_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) {p₁ p₂ x₁ x₂ : E}
    (h₁ : HasSubgradientAt g p₁ x₁) (h₂ : HasSubgradientAt g p₂ x₂) :
    m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪p₁ - p₂, x₁ - x₂⟫ := by
  have h12 := h₁.strong_ineq_of_strongConvexOn hg x₂
  have h21 := h₂.strong_ineq_of_strongConvexOn hg x₁
  rw [norm_sub_rev] at h12
  have heq : ⟪p₁ - p₂, x₁ - x₂⟫ = -(⟪p₁, x₂ - x₁⟫ + ⟪p₂, x₁ - x₂⟫) := by
    rw [inner_sub_left, ← neg_sub x₁ x₂, inner_neg_right]
    ring
  linarith

/-- Strong monotonicity of `∇g` on `D(∇g)` for an `m`-strongly convex function (`0 ≤ m`). -/
theorem gradient_strong_monotone_of_strongConvexOn [CompleteSpace E] {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 ≤ m) {x₁ x₂ : E}
    (h₁ : DifferentiableAt ℝ g x₁) (h₂ : DifferentiableAt ℝ g x₂) :
    m * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient g x₁ - gradient g x₂, x₁ - x₂⟫ := by
  have hg_conv : ConvexOn ℝ univ g := hg.convexOn (fun r => by positivity)
  exact (hasSubgradientAt_gradient hg_conv h₁).strong_monotone_of_strongConvexOn hg
    (hasSubgradientAt_gradient hg_conv h₂)

/-- Coercivity of the Hessian `H` from any differentiable subgradient selection `p` of an
`m`-strongly convex function: `m * ‖v‖² ≤ ⟪H v, v⟫`. -/
theorem inner_hessian_ge_of_hasFDerivAt_subgradient {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) {p : E → E} (hs : ∀ y, HasSubgradientAt g (p y) y)
    {H : E →L[ℝ] E} {x : E} (hd : HasFDerivAt p H x) (v : E) :
    m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
  have hd0 : HasFDerivAt p H ((fun t : ℝ => x + t • v) 0) := by simpa using hd
  have hcomp := (hd0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  have hslope : Tendsto (fun t : ℝ => t⁻¹ • (p (x + t • v) - p x)) (𝓝[>] (0 : ℝ)) (𝓝 (H v)) := by
    have h := hcomp.tendsto_slope_zero_right
    simpa [slope_def_field] using h
  have hinner_lim : Tendsto (fun t : ℝ => ⟪t⁻¹ • (p (x + t • v) - p x), v⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪H v, v⟫) :=
    hslope.inner tendsto_const_nhds
  have hbound : ∀ t : ℝ, 0 < t → m * ‖v‖ ^ 2 ≤ ⟪t⁻¹ • (p (x + t • v) - p x), v⟫ := by
    intro t ht
    have hmono := (hs (x + t • v)).strong_monotone_of_strongConvexOn hg (hs x)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
      inner_smul_right, real_inner_smul_left] at hmono ⊢
    have hdiv : t * (m * ‖v‖ ^ 2) ≤ ⟪p (x + t • v) - p x, v⟫ := by
      have : t * (t * (m * ‖v‖ ^ 2)) ≤ t * ⟪p (x + t • v) - p x, v⟫ := by nlinarith
      exact le_of_mul_le_mul_left this ht
    calc m * ‖v‖ ^ 2 = t⁻¹ * (t * (m * ‖v‖ ^ 2)) := by field_simp [ht.ne']
      _ ≤ t⁻¹ * ⟪p (x + t • v) - p x, v⟫ := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr ht.le)
  exact ge_of_tendsto hinner_lim (eventually_nhdsWithin_of_forall fun t ht => hbound t ht)

/-- Coercivity of the Hessian `H` directly from a second-order Taylor expansion `(5.5.4)` of an
`m`-strongly convex function: `m * ‖v‖² ≤ ⟪H v, v⟫`. -/
theorem inner_hessian_ge_of_isLittleO_taylor {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) {p x : E} (hp : HasSubgradientAt g p x)
    {H : E →L[ℝ] E}
    (htaylor : (fun y ↦ g y - g x - ⟪p, y - x⟫ - ⟪H (y - x), y - x⟫ / 2)
      =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2) (v : E) :
    m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  by_cases hv : v = 0
  · simp [hv]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  suffices h : ∀ ε > 0, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ + 2 * ε * ‖v‖ ^ 2 by
    by_contra hlt
    push Not at hlt
    set ε := (m * ‖v‖ ^ 2 - ⟪H v, v⟫) / (4 * ‖v‖ ^ 2)
    have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
    have h1 := h ε hε
    have h2 : 2 * ε * ‖v‖ ^ 2 = (m * ‖v‖ ^ 2 - ⟪H v, v⟫) / 2 := by
      dsimp [ε]; field_simp [hvn.ne']; ring
    linarith
  intro ε hε
  obtain ⟨r, hr, hbound⟩ := Metric.eventually_nhds_iff.mp (htaylor.bound hε)
  set t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := div_pos hr (by positivity)
  have hdist : dist (x + t • v) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hvn.ne']
    linarith
  have hrem := hbound hdist
  simp only [add_sub_cancel_left, Real.norm_eq_abs,
    map_smul, real_inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow] at hrem
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 * ‖v‖ ^ 2)] at hrem
  have hsub := hp.strong_ineq_of_strongConvexOn hg (x + t • v)
  simp only [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow] at hsub
  have hup := (abs_le.mp hrem).2
  have hineq : t ^ 2 * (m * ‖v‖ ^ 2) ≤ t ^ 2 * (⟪H v, v⟫ + 2 * ε * ‖v‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hineq (sq_pos_of_pos ht)

end StrongConvexBasic

/-! ### Section 2: Finite-dimensional coercivity on `D(∇g)` and determinant positivity -/

section FiniteDimDeterminant

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **AGS p. 131**: for an `m`-strongly convex function (`0 ≤ m`) on a finite-dimensional real
inner product space, if `∇g` is differentiable within `D(∇g)` at `x` with derivative `H`, then
`m * ‖v‖² ≤ ⟪H v, v⟫` for every `v : E`. -/
theorem inner_hessian_ge_of_hasFDerivWithinAt_gradient {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 ≤ m) {x : E} (hx : DifferentiableAt ℝ g x)
    {H : E →L[ℝ] E}
    (hH : HasFDerivWithinAt (gradient g) H {y : E | DifferentiableAt ℝ g y} x) (v : E) :
    m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hg_conv : ConvexOn ℝ univ g := hg.convexOn (fun r => by positivity)
  have hae : ∀ᵐ y ∂μ, DifferentiableAt ℝ g y := ConvexOn.ae_differentiableAt μ hg_conv
  -- For every `n`, pick `y n ∈ D(∇g)` within `1 / (n + 1)²` of `x + (1 / (n + 1)) • v`.
  have hex : ∀ n : ℕ, ∃ y : E, DifferentiableAt ℝ g y ∧
      dist y (x + (1 / ((n : ℝ) + 1)) • v) < 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    have hmeas_ball : μ (Metric.ball (x + (1 / ((n : ℝ) + 1)) • v) (1 / ((n : ℝ) + 1) ^ 2)) ≠ 0 :=
      (Metric.measure_ball_pos μ _ hpos).ne'
    have hcompl : μ ({y : E | DifferentiableAt ℝ g y}ᶜ) = 0 := by
      simpa [ae_iff, Set.compl_def] using hae
    have hne : (Metric.ball (x + (1 / ((n : ℝ) + 1)) • v) (1 / ((n : ℝ) + 1) ^ 2) ∩
        {y : E | DifferentiableAt ℝ g y}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Metric.ball (x + (1 / ((n : ℝ) + 1)) • v) (1 / ((n : ℝ) + 1) ^ 2) ⊆
          {y : E | DifferentiableAt ℝ g y}ᶜ := by
        intro z hz hzd
        exact Set.eq_empty_iff_forall_notMem.mp hempty z ⟨hz, hzd⟩
      exact hmeas_ball (measure_mono_null hsub hcompl)
    obtain ⟨y, hy_ball, hy_diff⟩ := hne
    exact ⟨y, hy_diff, Metric.mem_ball.mp hy_ball⟩
  choose y hy_diff hy_dist using hex
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_tend : Tendsto t atTop (𝓝 (0 : ℝ)) := by
    simpa [t, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- Scaled direction `w n = (t n)⁻¹ • (y n - x) → v`.
  let w : ℕ → E := fun n => (t n)⁻¹ • (y n - x)
  have hw_tend : Tendsto w atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht_tend
    have heq : w n - v = (t n)⁻¹ • (y n - (x + t n • v)) := by
      dsimp [w]
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ (ht_pos n).ne']
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    have hlt : ‖y n - (x + t n • v)‖ < (t n) ^ 2 := by
      simpa [dist_eq_norm, t, one_div, inv_pow] using hy_dist n
    calc (t n)⁻¹ * ‖y n - (x + t n • v)‖ ≤ (t n)⁻¹ * (t n) ^ 2 :=
          mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr (ht_pos n).le)
      _ = t n := by field_simp [(ht_pos n).ne']
  have hy_tend : Tendsto y atTop (𝓝[{z : E | DifferentiableAt ℝ g z}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hy_diff⟩
    have h0 : Tendsto (fun n => x + t n • w n) atTop (𝓝 (x + (0 : ℝ) • v)) :=
      tendsto_const_nhds.add (ht_tend.smul hw_tend)
    have hfun : (fun n => x + t n • w n) = y := by
      funext n; dsimp [w]
      rw [smul_inv_smul₀ (ht_pos n).ne', add_sub_cancel]
    simpa [hfun] using h0
  -- From `HasFDerivWithinAt`: `(t n)⁻¹ • (∇g (y n) - ∇g x) → H v`.
  have hgrad_tend : Tendsto (fun n => (t n)⁻¹ • (gradient g (y n) - gradient g x))
      atTop (𝓝 (H v)) := by
    have hlo : (fun z => gradient g z - gradient g x - H (z - x)) =o[𝓝[{z : E | DifferentiableAt ℝ g z}] x]
        fun z => z - x := hH.isLittleO
    have hcomp := hlo.comp_tendsto hy_tend
    have hrem : Tendsto (fun n => (t n)⁻¹ • (gradient g (y n) - gradient g x - H (y n - x)))
        atTop (𝓝 (0 : E)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hq' : Tendsto (fun n => ‖gradient g (y n) - gradient g x - H (y n - x)‖ / ‖y n - x‖)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hcomp.bound (half_pos hε)] with n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
        by_cases h0 : ‖y n - x‖ = 0
        · simp [h0, hε]
        · have hpos : 0 < ‖y n - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          exact ((div_le_iff₀ hpos).mpr hn).trans_lt (half_lt_self hε)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hq'.mul hw_tend.norm)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
      by_cases h0 : ‖y n - x‖ = 0
      · have hyx : y n = x := sub_eq_zero.mp (norm_eq_zero.mp h0)
        simp [hyx]
      · have hwn : ‖w n‖ = (t n)⁻¹ * ‖y n - x‖ := by
          dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
        rw [hwn]
        have hpos : 0 < ‖y n - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have : ‖gradient g (y n) - gradient g x - H (y n - x)‖ / ‖y n - x‖ * ((t n)⁻¹ * ‖y n - x‖) =
            (t n)⁻¹ * ‖gradient g (y n) - gradient g x - H (y n - x)‖ := by
          field_simp [hpos.ne']
        rw [← map_sub]
        exact le_of_eq this.symm
    have hHw : Tendsto (fun n => H (w n)) atTop (𝓝 (H v)) :=
      H.continuous.continuousAt.tendsto.comp hw_tend
    have hadd := hrem.add hHw
    simp only [zero_add] at hadd
    refine hadd.congr fun n => ?_
    dsimp [w]
    rw [map_smul, ← smul_add, sub_add_cancel]
  have hleft : Tendsto (fun n => m * ‖w n‖ ^ 2) atTop (𝓝 (m * ‖v‖ ^ 2)) :=
    tendsto_const_nhds.mul (hw_tend.norm.pow 2)
  have hright : Tendsto (fun n => ⟪(t n)⁻¹ • (gradient g (y n) - gradient g x), w n⟫)
      atTop (𝓝 ⟪H v, v⟫) :=
    hgrad_tend.inner hw_tend
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n => ?_)
  have hmono := gradient_strong_monotone_of_strongConvexOn hg hm (hy_diff n) hx
  dsimp [w]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le), mul_pow,
    real_inner_smul_left, inner_smul_right]
  have hpos : 0 ≤ ((t n)⁻¹) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hmono hpos
  linarith

/-- Any coercive linear operator `H : E →L[ℝ] E` (`∀ v, m ‖v‖² ≤ ⟪H v, v⟫`, `0 < m`) on a
finite-dimensional real inner product space is invertible, hence `0 < |det H|`. -/
theorem abs_det_pos_of_coercive {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hcoerc : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) :
    0 < |LinearMap.det H.toLinearMap| := by
  have hinj : Function.Injective H.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have h0 : H v = 0 := hv
    have hle := hcoerc v
    rw [h0, inner_zero_left] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hbij : Function.Bijective H.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective H.toLinearMap hbij
  have hcomp : LinearMap.det (e.symm.toLinearMap.comp H.toLinearMap) = 1 := by
    have h1 : e.symm.toLinearMap.comp H.toLinearMap = LinearMap.id := by
      ext v; exact e.symm_apply_apply v
    rw [h1, LinearMap.det_id]
  rw [LinearMap.det_comp] at hcomp
  exact abs_pos.mpr (right_ne_zero_of_mul_eq_one hcomp)

/-- For a symmetric coercive operator `H : E →L[ℝ] E` (`∀ v, m ‖v‖² ≤ ⟪H v, v⟫`, `0 ≤ m`),
every eigenvalue is at least `m`, hence `m ^ (dim E) ≤ det H`. -/
theorem pow_finrank_le_det_of_isSymmetric_of_coercive {H : E →L[ℝ] E} {m : ℝ} (hm : 0 ≤ m)
    (hsym : H.toLinearMap.IsSymmetric) (hcoerc : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) :
    m ^ Module.finrank ℝ E ≤ LinearMap.det H.toLinearMap := by
  let b := hsym.eigenvectorBasis rfl
  let ev := hsym.eigenvalues rfl
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis H.toLinearMap = Matrix.diagonal ev := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, OrthonormalBasis.coe_toBasis]
    have happ : H.toLinearMap (b j) = ev j • b j := hsym.apply_eigenvectorBasis rfl j
    rw [happ, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hrepr : b.toBasis.repr (b j) i = if i = j then 1 else 0 := by
      simp [← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    rw [hrepr]
    split_ifs with h
    · subst h; simp
    · simp
  have hdet : LinearMap.det H.toLinearMap = ∏ i : Fin (Module.finrank ℝ E), ev i := by
    rw [← LinearMap.det_toMatrix b.toBasis, hmat, Matrix.det_diagonal]
  rw [hdet]
  have hev_ge : ∀ i : Fin (Module.finrank ℝ E), m ≤ ev i := by
    intro i
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have happ : H (b i) = ev i • b i := hsym.apply_eigenvectorBasis rfl i
    have h1 := hcoerc (b i)
    rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm] at h1
    linarith
  calc m ^ Module.finrank ℝ E = ∏ _i : Fin (Module.finrank ℝ E), m := by
        simp [Finset.prod_const]
    _ ≤ ∏ i : Fin (Module.finrank ℝ E), ev i := by
        gcongr with i
        exact hev_ge i

/-- For a symmetric coercive operator `H : E →L[ℝ] E` (`0 < m`), `0 < det H`. -/
theorem det_pos_of_isSymmetric_of_coercive {H : E →L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hsym : H.toLinearMap.IsSymmetric) (hcoerc : ∀ v : E, m * ‖v‖ ^ 2 ≤ ⟪H v, v⟫) :
    0 < LinearMap.det H.toLinearMap :=
  lt_of_lt_of_le (pow_pos hm _)
    (pow_finrank_le_det_of_isSymmetric_of_coercive hm.le hsym hcoerc)

/-- **AGS Theorem 5.5.4 (p. 131), strong/uniform convexity**: if `g : E → ℝ` is `m`-strongly
convex (`0 < m`), then `|det ∇²g(x)| > 0` at every point `x` where `∇g` is differentiable within
its domain `D(∇g)`. -/
theorem abs_det_pos_of_hasFDerivWithinAt_gradient_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 < m) {x : E} (hx : DifferentiableAt ℝ g x)
    {H : E →L[ℝ] E}
    (hH : HasFDerivWithinAt (gradient g) H {y : E | DifferentiableAt ℝ g y} x) :
    0 < |LinearMap.det H.toLinearMap| :=
  abs_det_pos_of_coercive hm (inner_hessian_ge_of_hasFDerivWithinAt_gradient hg hm.le hx hH)

/-- If `g : E → ℝ` is `m`-strongly convex (`0 ≤ m`) and a subgradient selection `p` has derivative
`H` at `x`, then `m ^ (dim E) ≤ det H`. -/
theorem pow_finrank_le_det_of_hasFDerivAt_subgradient_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 ≤ m) {p : E → E}
    (hs : ∀ y, HasSubgradientAt g (p y) y) {H : E →L[ℝ] E} {x : E} (hd : HasFDerivAt p H x) :
    m ^ Module.finrank ℝ E ≤ LinearMap.det H.toLinearMap :=
  pow_finrank_le_det_of_isSymmetric_of_coercive hm
    (isSymmetric_of_hasFDerivAt_subgradient hs hd)
    (inner_hessian_ge_of_hasFDerivAt_subgradient hg hs hd)

/-- If `g : E → ℝ` is `m`-strongly convex (`0 < m`) and a subgradient selection `p` has derivative
`H` at `x`, then `0 < det H` (and in particular `0 < |det H|`). -/
theorem det_pos_of_hasFDerivAt_subgradient_of_strongConvexOn {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 < m) {p : E → E}
    (hs : ∀ y, HasSubgradientAt g (p y) y) {H : E →L[ℝ] E} {x : E} (hd : HasFDerivAt p H x) :
    0 < LinearMap.det H.toLinearMap :=
  lt_of_lt_of_le (pow_pos hm _)
    (pow_finrank_le_det_of_hasFDerivAt_subgradient_of_strongConvexOn hg hm.le hs hd)

/-- **AGS Theorem 5.5.4 (Aleksandrov) for strongly convex functions**: if `g : E → ℝ` is
`m`-strongly convex (`0 < m`), then at `μ`-a.e. `x` all conclusions of `aleksandrov` hold together
with `m ^ (dim E) ≤ det H`, `0 < det H`, and `0 < |det H|`. -/
theorem aleksandrov_of_strongConvexOn [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ} {m : ℝ}
    (hg : StrongConvexOn univ m g) (hm : 0 < m) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x ∧ ∃ H : E →L[ℝ] E, H.toLinearMap.IsSymmetric ∧
      HasFDerivWithinAt (gradient g) H {y | DifferentiableAt ℝ g y} x ∧
      (∀ s : E → E, (∀ y, HasSubgradientAt g (s y) y) → HasFDerivAt s H x) ∧
      (fun y ↦ g y - g x - ⟪gradient g x, y - x⟫ - ⟪H (y - x), y - x⟫ / 2)
        =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) ∧
      m ^ Module.finrank ℝ E ≤ LinearMap.det H.toLinearMap ∧
      0 < LinearMap.det H.toLinearMap ∧
      0 < |LinearMap.det H.toLinearMap| := by
  have hg_conv : ConvexOn ℝ univ g := hg.convexOn (fun r => by positivity)
  filter_upwards [aleksandrov μ hg_conv] with x ⟨hgx, H, hsym, hW, hsel, htaylor⟩
  have hdet_ge : m ^ Module.finrank ℝ E ≤ LinearMap.det H.toLinearMap :=
    pow_finrank_le_det_of_hasFDerivAt_subgradient_of_strongConvexOn hg hm.le
      (hasSubgradientAt_convexSubgrad hg_conv) (hsel _ (hasSubgradientAt_convexSubgrad hg_conv))
  have hdet_pos : 0 < LinearMap.det H.toLinearMap := lt_of_lt_of_le (pow_pos hm _) hdet_ge
  exact ⟨hgx, H, hsym, hW, hsel, htaylor, hdet_ge, hdet_pos, abs_pos.mpr hdet_pos.ne'⟩

end FiniteDimDeterminant

end GradientFlows
