module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch5.ApproxDiff
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Approximate second-order expansion (AGS Definition 6.2.6)

Formalisation of `AGS-6.2.6` (Definition 6.2.6 and `(6.2.4)`, p. 142 of Ambrosio, Gigli and Savaré,
*Gradient Flows*, second edition, 2008) on a finite-dimensional real inner product space `E` with
an additive Haar measure `μ`.

A function `φ : E → ℝ` has an approximate second-order expansion `(a, b, A)` at `x` if `A` is
symmetric and there exists a set `S` of `μ`-density `1` at `x` (`HasDensity μ Sᶜ x 0`) such that
`(φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) = o(‖y - x‖²)` as `y → x` within `S \ {x}`.
The factor `1/2` in the quadratic term makes `A = ∇̃²φ(x)` the true approximate Hessian, matching
Aleksandrov's expansion `(5.5.4)` and the Hessian inequalities in Theorem 6.2.7.

## Main definitions
* `GradientFlows.HasApproxSecondOrderAt` — approximate second-order expansion `(a, b, A)` at `x`.
* `GradientFlows.ApproxSecondOrderAt`, `GradientFlows.approxHessian` — existence predicate and
  unique approximate Hessian `∇̃²φ(x)`.

## Main theorems
* `GradientFlows.exists_seq_tendsto_direction_of_hasDensity_compl_zero` — every nonzero direction
  `v` is approached by `(tₙ)⁻¹ • (yₙ - x)` with `yₙ ∈ S \ {x}` whenever `S` has density `1` at `x`.
* `GradientFlows.hasApproxSecondOrderAt_iff_tendsto` — equivalence with the quotient limit `(6.2.4)`.
* `GradientFlows.HasApproxSecondOrderAt.hasApproxLimitAt`,
  `GradientFlows.HasApproxSecondOrderAt.hasApproxFDerivAt`,
  `GradientFlows.HasApproxSecondOrderAt.unique` — `a = φ̃(x)`, `b = ∇̃φ(x)`, and `A = ∇̃²φ(x)` are
  uniquely determined.
* `GradientFlows.HasApproxSecondOrderAt.min_principle_of_eventually_ge`,
  `GradientFlows.HasApproxSecondOrderAt.min_principle_of_isLocalMin` — at a minimum (`φ x = a`),
  `b = 0` and `A ≥ 0`.
* `GradientFlows.hasApproxSecondOrderAt_of_isLittleO`,
  `GradientFlows.HasApproxSecondOrderAt.congr_of_hasDensity_zero`,
  `GradientFlows.HasApproxSecondOrderAt.add`, `GradientFlows.HasApproxSecondOrderAt.sub`,
  `GradientFlows.HasApproxSecondOrderAt.neg`, `GradientFlows.HasApproxSecondOrderAt.smul`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Asymptotics
open scoped ENNReal RealInnerProductSpace

namespace GradientFlows

section ApproxSecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Geometric density lemma: if `S` has density `1` at `x` (`HasDensity μ Sᶜ x 0`), then for any
nonzero direction `v : E` there exist scales `tₙ > 0` (`tₙ → 0`) and points `yₙ ∈ S \ {x}` such
that `(tₙ)⁻¹ • (yₙ - x) → v` (and in particular `yₙ → x`). -/
theorem exists_seq_tendsto_direction_of_hasDensity_compl_zero {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} {x v : E} (hS : HasDensity μ Sᶜ x 0) (hv : v ≠ 0) :
    ∃ (t : ℕ → ℝ) (y : ℕ → E),
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, y n ∈ S \ {x}) ∧
      Tendsto (fun n => (t n)⁻¹ • (y n - x)) atTop (𝓝 v) := by
  set c : ℝ := ‖v‖
  have hc : 0 < c := norm_pos_iff.mpr hv
  -- For each `n`, pick `r n ∈ (0, 1/(n+1)]` and `y n ∈ closedBall (x + r n • v) (δ n * r n) ∩ S`.
  have hstep : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / ((n : ℝ) + 1) ∧
      ∃ y ∈ S \ {x}, ‖r⁻¹ • (y - x) - v‖ ≤ c / (2 * ((n : ℝ) + 2)) := by
    intro n
    set δ : ℝ := c / (2 * ((n : ℝ) + 2))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : δ < c / 2 := by
      dsimp [δ]
      have h1 : (2 : ℝ) < 2 * ((n : ℝ) + 2) := by linarith
      exact div_lt_div_of_pos_left hc two_pos h1
    set q : ℝ≥0∞ := ENNReal.ofReal (δ / (c + δ)) ^ Module.finrank ℝ E
    have hq_pos : 0 < q := by
      dsimp [q]
      exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (div_pos hδ_pos (by linarith))) _
    have hev := hS.eventually (gt_mem_nhds hq_pos)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    set r : ℝ := min (1 / ((n : ℝ) + 1)) (ρ / (2 * (c + δ)))
    have hr_pos : 0 < r := lt_min (by positivity) (div_pos hρ (by positivity))
    have hr_le : r ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    set R : ℝ := (c + δ) * r
    have hR_pos : 0 < R := mul_pos (by linarith) hr_pos
    have hR_lt : R < ρ := by
      have hr2 : r ≤ ρ / (2 * (c + δ)) := min_le_right _ _
      have hmul : (c + δ) * r ≤ ρ / 2 := by
        calc (c + δ) * r ≤ (c + δ) * (ρ / (2 * (c + δ))) :=
              mul_le_mul_of_nonneg_left hr2 (by linarith)
          _ = ρ / 2 := by field_simp [show c + δ ≠ 0 by linarith]
      linarith
    have hdens_lt : μ (Sᶜ ∩ closedBall x R) / μ (closedBall x R) < q :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos]; exact hR_lt) hR_pos
    have hsub : closedBall (x + r • v) (δ * r) ⊆ closedBall x R := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      have h1 : y - x = (y - (x + r • v)) + r • v := by abel
      rw [h1]
      calc ‖(y - (x + r • v)) + r • v‖ ≤ ‖y - (x + r • v)‖ + ‖r • v‖ := norm_add_le _ _
        _ ≤ δ * r + r * c := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
            exact add_le_add hy (le_refl _)
        _ = R := by dsimp [R]; ring
    have hmeas_ratio : μ (closedBall (x + r • v) (δ * r)) = q * μ (closedBall x R) := by
      rw [Measure.addHaar_closedBall' μ (x + r • v) (mul_nonneg hδ_pos.le hr_pos.le),
        Measure.addHaar_closedBall' μ x hR_pos.le, ← mul_assoc]
      congr 1
      have hdiv : δ * r = (δ / (c + δ)) * R := by
        dsimp [R]; field_simp [show c + δ ≠ 0 by linarith]
      rw [hdiv, mul_pow, ENNReal.ofReal_mul (pow_nonneg (div_nonneg hδ_pos.le (by linarith)) _),
        ENNReal.ofReal_pow (div_nonneg hδ_pos.le (by linarith))]
    have hV0 : μ (closedBall x R) ≠ 0 := (measure_closedBall_pos μ x hR_pos).ne'
    have hVt : μ (closedBall x R) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hSc_lt : μ (Sᶜ ∩ closedBall x R) < μ (closedBall (x + r • v) (δ * r)) := by
      rw [hmeas_ratio]
      exact (ENNReal.div_lt_iff (Or.inl hV0) (Or.inl hVt)).mp hdens_lt
    have hex_y : ∃ y ∈ closedBall (x + r • v) (δ * r), y ∈ S := by
      by_contra hnone
      push Not at hnone
      have hle : μ (closedBall (x + r • v) (δ * r)) ≤ μ (Sᶜ ∩ closedBall x R) :=
        measure_mono fun y hy => ⟨hnone y hy, hsub hy⟩
      exact not_lt_of_ge hle hSc_lt
    obtain ⟨y, hy_ball, hyS⟩ := hex_y
    rw [mem_closedBall, dist_eq_norm] at hy_ball
    have hy_ne : y ≠ x := by
      intro hxy
      rw [hxy] at hy_ball
      have heq : x - (x + r • v) = -(r • v) := by abel
      rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le] at hy_ball
      nlinarith
    have hnorm_diff : ‖r⁻¹ • (y - x) - v‖ ≤ δ := by
      have heq : r⁻¹ • (y - x) - v = r⁻¹ • (y - (x + r • v)) := by
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hr_pos.ne']
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      calc r⁻¹ * ‖y - (x + r • v)‖ ≤ r⁻¹ * (δ * r) :=
            mul_le_mul_of_nonneg_left hy_ball (inv_nonneg.mpr hr_pos.le)
        _ = δ := by field_simp [hr_pos.ne']
    exact ⟨r, hr_pos, hr_le, y, ⟨hyS, hy_ne⟩, hnorm_diff⟩
  choose t ht_pos ht_le y hy_mem hy_bound using hstep
  refine ⟨t, y, ht_pos, ?_, hy_mem, ?_⟩
  · refine squeeze_zero (fun n => (ht_pos n).le) ht_le ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hy_bound ?_
    have h0 : Tendsto (fun n : ℕ => c / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (c / 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
          (tendsto_const_div_atTop_nhds_zero_nat (c / 2)).comp (tendsto_add_atTop_nat 2)
      refine h1.congr fun n => ?_
      rw [div_div]
    exact h0

/-- **AGS Definition 6.2.6 (p. 142, corrected factor `1/2` in `(6.2.4)`)**:
`φ : E → ℝ` has an approximate second-order expansion `(a, b, A)` at `x` with respect to `μ` if
`A` is symmetric and there exists a set `S` of `μ`-density `1` at `x` (`HasDensity μ Sᶜ x 0`)
such that `φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2 = o(‖y - x‖²)` as `y → x` within `S`.
When `Nontrivial E`, `μ {x} = 0`, so `S` may be taken disjoint from `{x}` without changing density;
using `𝓝[S] x` also ensures the definition is non-vacuous in dimension `0`. -/
def HasApproxSecondOrderAt (μ : Measure E) (φ : E → ℝ) (a : ℝ) (b : E)
    (A : E →L[ℝ] E) (x : E) : Prop :=
  A.toLinearMap.IsSymmetric ∧
  ∃ S : Set E, HasDensity μ Sᶜ x 0 ∧
    (fun y ↦ φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2)
      =o[𝓝[S] x] fun y ↦ ‖y - x‖ ^ 2

/-- Equivalence of `HasApproxSecondOrderAt` with the explicit quotient limit `(6.2.4)` on
nontrivial finite-dimensional spaces:
`(φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) / ‖y - x‖² → 0` as `y → x` within `S \ {x}`. -/
theorem hasApproxSecondOrderAt_iff_tendsto [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E} :
    HasApproxSecondOrderAt μ φ a b A x ↔
      A.toLinearMap.IsSymmetric ∧
      ∃ S : Set E, HasDensity μ Sᶜ x 0 ∧
        Tendsto (fun y => (φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) / ‖y - x‖ ^ 2)
          (𝓝[S \ {x}] x) (𝓝 0) := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨S, hS, hlo⟩
    exact ⟨S, hS, (hlo.mono (nhdsWithin_mono x sdiff_subset)).tendsto_div_nhds_zero⟩
  · rintro ⟨S, hS, htend⟩
    refine ⟨S \ {x}, ?_, ?_⟩
    · have hcompl : (S \ {x})ᶜ = Sᶜ ∪ {x} := by rw [Set.sdiff_eq, Set.compl_inter, compl_compl]
      rw [hcompl]
      exact hasDensity_zero_union hS (hasDensity_zero_of_measure_zero (measure_singleton x))
    · rw [isLittleO_iff]
      intro ε hε
      have hev := htend.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
      filter_upwards [hev, self_mem_nhdsWithin] with y hy hyS
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sq_nonneg ‖y - x‖)] at hy
      have hne : y ≠ x := hyS.2
      have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)]
      exact ((div_lt_iff₀ hpos).mp hy).le

/-- **AGS Definition 6.2.6**: if `φ` has approximate second-order expansion `(a, b, A)` at `x`,
then `a` is the approximate limit `φ̃(x)`. -/
theorem HasApproxSecondOrderAt.hasApproxLimitAt {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ a b A x) :
    HasApproxLimitAt μ φ a x := by
  obtain ⟨-, S, hS, hlo⟩ := h
  rw [hasApproxLimitAt_iff_hasDensity_zero]
  intro ε hε
  have h1 := hlo.bound zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨r₁, hr₁, hball⟩ := h1
  set M : ℝ := ‖b‖ + ‖A‖ / 2 + 1
  have hM : 0 < M := by positivity
  set r : ℝ := min (min r₁ 1) (ε / (2 * M))
  have hr : 0 < r := lt_min (lt_min hr₁ zero_lt_one) (div_pos hε (by positivity))
  have hsub_ev : {y | ε < dist (φ y) a} ∩ ball x r ⊆ Sᶜ := by
    intro y ⟨hy_far, hy_ball⟩ hyS
    have hdist_r₁ : dist y x < r₁ :=
      (Metric.mem_ball.mp hy_ball).trans_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hdist_1 : ‖y - x‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact ((Metric.mem_ball.mp hy_ball).trans_le
        (le_trans (min_le_left _ _) (min_le_right _ _))).le
    have hdist_eps : ‖y - x‖ < ε / (2 * M) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hy_ball).trans_le (min_le_right _ _)
    have hrem := hball hdist_r₁ hyS
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), one_mul] at hrem
    have hb : |⟪b, y - x⟫| ≤ ‖b‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
    have hA : |⟪A (y - x), y - x⟫| ≤ ‖A‖ * ‖y - x‖ ^ 2 := by
      calc |⟪A (y - x), y - x⟫| ≤ ‖A (y - x)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖y - x‖ ^ 2 := by ring
    have hsq : ‖y - x‖ ^ 2 ≤ ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    have htot : |φ y - a| ≤ M * ‖y - x‖ := by
      have htri : |φ y - a| ≤ |φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2| +
          |⟪b, y - x⟫| + |⟪A (y - x), y - x⟫| / 2 := by
        have : φ y - a = (φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) +
            ⟪b, y - x⟫ + ⟪A (y - x), y - x⟫ / 2 := by ring
        have h1 := abs_add_le
          ((φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) + ⟪b, y - x⟫)
          (⟪A (y - x), y - x⟫ / 2)
        have h2 := abs_add_le
          (φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) ⟪b, y - x⟫
        rw [← this, abs_div, abs_two] at h1
        linarith
      have hM_eq : M * ‖y - x‖ = ‖b‖ * ‖y - x‖ + (‖A‖ / 2 + 1) * ‖y - x‖ := by dsimp [M]; ring
      nlinarith [norm_nonneg b, norm_nonneg A]
    have hlt_eps : |φ y - a| < ε := by
      have hmul : M * ‖y - x‖ < ε / 2 := by
        calc M * ‖y - x‖ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist_eps hM
          _ = ε / 2 := by field_simp [hM.ne']
      linarith
    simp only [mem_ofPred_eq, Real.dist_eq] at hy_far
    linarith
  have hsub_ev' : HasDensity μ ({y | ε < dist (φ y) a} ∩ ball x r) x 0 :=
    hasDensity_zero_mono hsub_ev hS
  refine (hasDensity_congr_of_eventuallyEq ?_).mpr hsub_ev'
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  simp [hy]

/-- **AGS Definition 6.2.6**: if `φ` has approximate second-order expansion `(a, b, A)` at `x`,
then `toDual ℝ E b` is the approximate differential `∇̃φ(x)`. -/
theorem HasApproxSecondOrderAt.hasApproxFDerivAt {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ a b A x) :
    HasApproxFDerivAt μ φ a (InnerProductSpace.toDual ℝ E b) x := by
  obtain ⟨-, S, hS, hlo⟩ := h
  rw [hasApproxFDerivAt_iff_hasDensity_zero]
  intro ε hε
  have h1 := hlo.bound zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨r₁, hr₁, hball⟩ := h1
  set M : ℝ := ‖A‖ / 2 + 1
  have hM : 0 < M := by positivity
  set r : ℝ := min r₁ (ε / (2 * M))
  have hr : 0 < r := lt_min hr₁ (div_pos hε (by positivity))
  have hsub_ev : {y | ε * ‖y - x‖ < ‖φ y - a - (InnerProductSpace.toDual ℝ E b) (y - x)‖} ∩
      ball x r ⊆ Sᶜ := by
    intro y ⟨hy_far, hy_ball⟩ hyS
    have hdist_r₁ : dist y x < r₁ :=
      (Metric.mem_ball.mp hy_ball).trans_le (min_le_left _ _)
    have hdist_eps : ‖y - x‖ < ε / (2 * M) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hy_ball).trans_le (min_le_right _ _)
    have hrem := hball hdist_r₁ hyS
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖), one_mul] at hrem
    have hA : |⟪A (y - x), y - x⟫| ≤ ‖A‖ * ‖y - x‖ ^ 2 := by
      calc |⟪A (y - x), y - x⟫| ≤ ‖A (y - x)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A‖ * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖y - x‖ ^ 2 := by ring
    have htot : |φ y - a - ⟪b, y - x⟫| ≤ M * ‖y - x‖ ^ 2 := by
      have heq : φ y - a - ⟪b, y - x⟫ =
          (φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) + ⟪A (y - x), y - x⟫ / 2 := by ring
      have htri : |φ y - a - ⟪b, y - x⟫| ≤
          |φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2| + |⟪A (y - x), y - x⟫| / 2 := by
        rw [heq]; simpa [abs_div, abs_two] using abs_add_le
          (φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2) (⟪A (y - x), y - x⟫ / 2)
      have hM_eq : M * ‖y - x‖ ^ 2 = (‖A‖ / 2) * ‖y - x‖ ^ 2 + ‖y - x‖ ^ 2 := by dsimp [M]; ring
      nlinarith [norm_nonneg A, sq_nonneg ‖y - x‖]
    simp only [mem_ofPred_eq, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs] at hy_far
    by_cases hyx : y = x
    · subst hyx
      simp only [sub_self, norm_zero, mul_zero, zero_pow two_ne_zero] at hy_far htot
      linarith
    · have hn_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hlt : M * ‖y - x‖ ^ 2 < ε * ‖y - x‖ := by
        have h1 : M * ‖y - x‖ < ε / 2 := by
          calc M * ‖y - x‖ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist_eps hM
            _ = ε / 2 := by field_simp [hM.ne']
        nlinarith
      linarith
  have hsub_ev' : HasDensity μ
      ({y | ε * ‖y - x‖ < ‖φ y - a - (InnerProductSpace.toDual ℝ E b) (y - x)‖} ∩ ball x r) x 0 :=
    hasDensity_zero_mono hsub_ev hS
  refine (hasDensity_congr_of_eventuallyEq ?_).mpr hsub_ev'
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  simp [hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Helper: a symmetric continuous linear map with vanishing quadratic form is zero. -/
private theorem eq_zero_of_isSymmetric_of_inner_eq_zero {A : E →L[ℝ] E}
    (hA : A.toLinearMap.IsSymmetric) (hq : ∀ v : E, ⟪A v, v⟫ = 0) : A = 0 := by
  ext u
  have hinner : ∀ v : E, ⟪A u, v⟫ = 0 := fun v => by
    have h1 := hq (u + v)
    have h2 := hq u
    have h3 := hq v
    simp only [map_add, inner_add_left, inner_add_right] at h1
    have hsym : ⟪A v, u⟫ = ⟪A u, v⟫ := by rw [real_inner_comm]; exact (hA u v).symm
    linarith
  have h0 : ‖A u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hinner (A u)]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- **AGS Definition 6.2.6 (uniqueness)**: `(a, b, A)` in an approximate second-order expansion is
uniquely determined (`a = φ̃(x)`, `b = ∇̃φ(x)`, `A = ∇̃²φ(x)`). -/
theorem HasApproxSecondOrderAt.unique {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a₁ a₂ : ℝ} {b₁ b₂ : E} {A₁ A₂ : E →L[ℝ] E} {x : E}
    (h₁ : HasApproxSecondOrderAt μ φ a₁ b₁ A₁ x)
    (h₂ : HasApproxSecondOrderAt μ φ a₂ b₂ A₂ x) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ A₁ = A₂ := by
  have ha : a₁ = a₂ := h₁.hasApproxLimitAt.unique h₂.hasApproxLimitAt
  have hb : b₁ = b₂ :=
    (InnerProductSpace.toDual ℝ E).injective (h₁.hasApproxFDerivAt.unique h₂.hasApproxFDerivAt)
  subst ha hb
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨hA₁_sym, S₁, hS₁, hlo₁⟩ := h₁
  obtain ⟨hA₂_sym, S₂, hS₂, hlo₂⟩ := h₂
  set S : Set E := S₁ ∩ S₂
  have hS : HasDensity μ Sᶜ x 0 := by
    rw [Set.compl_inter]
    exact hasDensity_zero_union hS₁ hS₂
  have hlo_diff : (fun y => ⟪(A₁ - A₂) (y - x), y - x⟫ / 2) =o[𝓝[S] x]
      fun y => ‖y - x‖ ^ 2 := by
    have hdiff := (hlo₂.mono (nhdsWithin_mono x inter_subset_right)).sub
      (hlo₁.mono (nhdsWithin_mono x inter_subset_left))
    refine hdiff.congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
    simp only [sub_apply, inner_sub_left]
    ring
  have hsym_diff : (A₁ - A₂).toLinearMap.IsSymmetric := fun u v => by
    simp only [ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply, inner_sub_left,
      inner_sub_right]
    rw [hA₁_sym u v, hA₂_sym u v]
  have hq : ∀ v : E, ⟪(A₁ - A₂) v, v⟫ = 0 := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨t, y, ht_pos, ht_tend, hy_mem, hy_dir⟩ :=
      exists_seq_tendsto_direction_of_hasDensity_compl_zero hS hv
    have hy_tend : Tendsto y atTop (𝓝[S] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => (hy_mem n).1⟩
      have h0 : Tendsto (fun n => x + t n • ((t n)⁻¹ • (y n - x))) atTop (𝓝 (x + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (ht_tend.smul hy_dir)
      have heq : (fun n => x + t n • ((t n)⁻¹ • (y n - x))) = y := by
        funext n; rw [smul_inv_smul₀ (ht_pos n).ne', add_sub_cancel]
      simpa [heq] using h0
    have hcomp := (hlo_diff.tendsto_div_nhds_zero).comp hy_tend
    have hnorm_tend : Tendsto (fun n => ‖(t n)⁻¹ • (y n - x)‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) :=
      hy_dir.norm.pow 2
    have hprod_lim : Tendsto (fun n =>
        (⟪(A₁ - A₂) (y n - x), y n - x⟫ / 2 / ‖y n - x‖ ^ 2) * ‖(t n)⁻¹ • (y n - x)‖ ^ 2)
        atTop (𝓝 (0 * ‖v‖ ^ 2)) := hcomp.mul hnorm_tend
    have hval_lim : Tendsto (fun n => ⟪(A₁ - A₂) ((t n)⁻¹ • (y n - x)),
        (t n)⁻¹ • (y n - x)⟫ / 2) atTop (𝓝 (⟪(A₁ - A₂) v, v⟫ / 2)) :=
      (((A₁ - A₂).continuous.continuousAt.tendsto.comp hy_dir).inner hy_dir).div_const 2
    have hcongr : ∀ n,
        (⟪(A₁ - A₂) (y n - x), y n - x⟫ / 2 / ‖y n - x‖ ^ 2) * ‖(t n)⁻¹ • (y n - x)‖ ^ 2 =
        ⟪(A₁ - A₂) ((t n)⁻¹ • (y n - x)), (t n)⁻¹ • (y n - x)⟫ / 2 := fun n => by
      have hy_ne : ‖y n - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_mem n).2)
      rw [map_smul, real_inner_smul_left, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le), mul_pow]
      field_simp [hy_ne]
    have hlim_eq : ⟪(A₁ - A₂) v, v⟫ / 2 = 0 := by
      have h1 := hprod_lim.congr hcongr
      rw [zero_mul] at h1
      exact tendsto_nhds_unique hval_lim h1
    linarith
  exact sub_eq_zero.mp (eq_zero_of_isSymmetric_of_inner_eq_zero hsym_diff hq)

/-- Predicate asserting that `φ` admits an approximate second-order expansion at `x`. -/
def ApproxSecondOrderAt (μ : Measure E) (φ : E → ℝ) (x : E) : Prop :=
  ∃ (a : ℝ) (b : E) (A : E →L[ℝ] E), HasApproxSecondOrderAt μ φ a b A x

/-- The unique approximate Hessian `∇̃²φ(x)` when `ApproxSecondOrderAt μ φ x` holds (and `0`
otherwise). -/
noncomputable def approxHessian (μ : Measure E) (φ : E → ℝ) (x : E) : E →L[ℝ] E := by
  classical
  exact if h : ApproxSecondOrderAt μ φ x then h.choose_spec.choose_spec.choose else 0

/-- At a point with approximate second-order expansion `(a, b, A)`, `approxHessian μ φ x = A`. -/
theorem HasApproxSecondOrderAt.approxHessian_eq {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ a b A x) :
    approxHessian μ φ x = A := by
  classical
  have hex : ApproxSecondOrderAt μ φ x := ⟨a, b, A, h⟩
  simp only [approxHessian, dite_eq_left hex]
  exact (hex.choose_spec.choose_spec.choose_spec.unique h).2.2

/-- **AGS Definition 6.2.6 (minimum principle, general density-1 form)**:
if `φ` has approximate second-order expansion `(a, b, A)` at `x` and `a ≤ φ y` eventually along
some set `S₀` of density `1` at `x`, then `b = 0` and `A ≥ 0` (`∀ v, 0 ≤ ⟪A v, v⟫`). -/
theorem HasApproxSecondOrderAt.min_principle_of_eventually_ge {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ a b A x)
    {S₀ : Set E} (hS₀ : HasDensity μ S₀ᶜ x 0)
    (hmin : ∀ᶠ y in 𝓝[S₀ \ {x}] x, a ≤ φ y) :
    b = 0 ∧ ∀ v : E, 0 ≤ ⟪A v, v⟫ := by
  obtain ⟨-, S₁, hS₁, hlo⟩ := h
  set S : Set E := S₁ ∩ S₀
  have hS : HasDensity μ Sᶜ x 0 := by
    rw [Set.compl_inter]; exact hasDensity_zero_union hS₁ hS₀
  have hsub1 : S \ {x} ⊆ S₁ := fun _ ⟨⟨h1, _⟩, _⟩ => h1
  have hsub0 : S \ {x} ⊆ S₀ \ {x} := fun _ ⟨⟨_, h0⟩, hne⟩ => ⟨h0, hne⟩
  have hloS := hlo.mono (nhdsWithin_mono x hsub1)
  have hminS := hmin.filter_mono (nhdsWithin_mono x hsub0)
  -- First show `0 ≤ ⟪b, v⟫` for every `v ≠ 0`, hence `b = 0`.
  have hb_nonneg : ∀ v : E, 0 ≤ ⟪b, v⟫ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨t, y, ht_pos, ht_tend, hy_mem, hy_dir⟩ :=
      exists_seq_tendsto_direction_of_hasDensity_compl_zero hS hv
    have hy_tend : Tendsto y atTop (𝓝[S \ {x}] x) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hy_mem⟩
      have h0 : Tendsto (fun n => x + t n • ((t n)⁻¹ • (y n - x))) atTop (𝓝 (x + (0 : ℝ) • v)) :=
        tendsto_const_nhds.add (ht_tend.smul hy_dir)
      have heq : (fun n => x + t n • ((t n)⁻¹ • (y n - x))) = y := by
        funext n; rw [smul_inv_smul₀ (ht_pos n).ne', add_sub_cancel]
      simpa [heq] using h0
    -- `(φ (y n) - a) / t n → ⟪b, v⟫` and is eventually `≥ 0`.
    have hrem : Tendsto (fun n =>
        (φ (y n) - a - ⟪b, y n - x⟫ - ⟪A (y n - x), y n - x⟫ / 2) / t n) atTop (𝓝 0) := by
      have hq := (hloS.tendsto_div_nhds_zero).comp hy_tend
      have hmul : Tendsto (fun n =>
          ((φ (y n) - a - ⟪b, y n - x⟫ - ⟪A (y n - x), y n - x⟫ / 2) / ‖y n - x‖ ^ 2) *
          (t n * ‖(t n)⁻¹ • (y n - x)‖ ^ 2)) atTop (𝓝 (0 * (0 * ‖v‖ ^ 2))) :=
        hq.mul (ht_tend.mul (hy_dir.norm.pow 2))
      rw [zero_mul] at hmul
      refine hmul.congr fun n => ?_
      have hy_ne : ‖y n - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_mem n).2)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le), mul_pow]
      field_simp [hy_ne, (ht_pos n).ne']
    have hquad : Tendsto (fun n => (⟪A (y n - x), y n - x⟫ / 2) / t n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n =>
          t n * (⟪A ((t n)⁻¹ • (y n - x)), (t n)⁻¹ • (y n - x)⟫ / 2))
          atTop (𝓝 (0 * (⟪A v, v⟫ / 2))) :=
        ht_tend.mul (((A.continuous.continuousAt.tendsto.comp hy_dir).inner hy_dir).div_const 2)
      rw [zero_mul] at h1
      refine h1.congr fun n => ?_
      rw [map_smul, real_inner_smul_left, inner_smul_right]
      field_simp [(ht_pos n).ne']
    have hlin : Tendsto (fun n => ⟪b, y n - x⟫ / t n) atTop (𝓝 ⟪b, v⟫) := by
      have h1 : Tendsto (fun n => ⟪b, (t n)⁻¹ • (y n - x)⟫) atTop (𝓝 ⟪b, v⟫) :=
        tendsto_const_nhds.inner hy_dir
      refine h1.congr fun n => ?_
      rw [inner_smul_right, div_eq_inv_mul]
    have hsum : Tendsto (fun n => (φ (y n) - a) / t n) atTop (𝓝 ⟪b, v⟫) := by
      have h1 := (hrem.add hlin).add hquad
      rw [zero_add, add_zero] at h1
      refine h1.congr fun n => ?_
      ring
    have hev_ge : ∀ᶠ n in atTop, 0 ≤ (φ (y n) - a) / t n := by
      filter_upwards [hy_tend.eventually hminS] with n hn
      exact div_nonneg (sub_nonneg.mpr hn) (ht_pos n).le
    exact ge_of_tendsto hsum hev_ge
  have hb0 : b = 0 := by
    have h0 : ‖b‖ ^ 2 ≤ 0 := by
      have hneg := hb_nonneg (-b)
      rw [inner_neg_right, real_inner_self_eq_norm_sq] at hneg
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  refine ⟨hb0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨t, y, ht_pos, ht_tend, hy_mem, hy_dir⟩ :=
    exists_seq_tendsto_direction_of_hasDensity_compl_zero hS hv
  have hy_tend : Tendsto y atTop (𝓝[S \ {x}] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hy_mem⟩
    have h0 : Tendsto (fun n => x + t n • ((t n)⁻¹ • (y n - x))) atTop (𝓝 (x + (0 : ℝ) • v)) :=
      tendsto_const_nhds.add (ht_tend.smul hy_dir)
    have heq : (fun n => x + t n • ((t n)⁻¹ • (y n - x))) = y := by
      funext n; rw [smul_inv_smul₀ (ht_pos n).ne', add_sub_cancel]
    simpa [heq] using h0
  -- With `b = 0`, `(φ (y n) - a) / (t n)² → ⟪A v, v⟫ / 2` and is eventually `≥ 0`.
  have hrem : Tendsto (fun n =>
      (φ (y n) - a - ⟪A (y n - x), y n - x⟫ / 2) / (t n) ^ 2) atTop (𝓝 0) := by
    have hq := (hloS.tendsto_div_nhds_zero).comp hy_tend
    have hmul : Tendsto (fun n =>
        ((φ (y n) - a - ⟪b, y n - x⟫ - ⟪A (y n - x), y n - x⟫ / 2) / ‖y n - x‖ ^ 2) *
        ‖(t n)⁻¹ • (y n - x)‖ ^ 2) atTop (𝓝 (0 * ‖v‖ ^ 2)) :=
      hq.mul (hy_dir.norm.pow 2)
    rw [zero_mul] at hmul
    refine hmul.congr fun n => ?_
    have hy_ne : ‖y n - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_mem n).2)
    rw [hb0, inner_zero_left, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le), mul_pow]
    field_simp [hy_ne, (ht_pos n).ne']
  have hquad : Tendsto (fun n => (⟪A (y n - x), y n - x⟫ / 2) / (t n) ^ 2)
      atTop (𝓝 (⟪A v, v⟫ / 2)) := by
    have h1 : Tendsto (fun n =>
        ⟪A ((t n)⁻¹ • (y n - x)), (t n)⁻¹ • (y n - x)⟫ / 2) atTop (𝓝 (⟪A v, v⟫ / 2)) :=
      (((A.continuous.continuousAt.tendsto.comp hy_dir).inner hy_dir).div_const 2)
    refine h1.congr fun n => ?_
    rw [map_smul, real_inner_smul_left, inner_smul_right]
    field_simp [(ht_pos n).ne']
  have hsum : Tendsto (fun n => (φ (y n) - a) / (t n) ^ 2) atTop (𝓝 (⟪A v, v⟫ / 2)) := by
    have h1 := hrem.add hquad
    rw [zero_add] at h1
    refine h1.congr fun n => ?_
    ring
  have hev_ge : ∀ᶠ n in atTop, 0 ≤ (φ (y n) - a) / (t n) ^ 2 := by
    filter_upwards [hy_tend.eventually hminS] with n hn
    exact div_nonneg (sub_nonneg.mpr hn) (sq_nonneg _)
  have hge_half : 0 ≤ ⟪A v, v⟫ / 2 := ge_of_tendsto hsum hev_ge
  linarith

/-- **AGS Definition 6.2.6 (minimum principle for a local minimum)**:
if `φ` has approximate second-order expansion `(φ x, b, A)` at a local minimum `x` (`IsLocalMin φ x`),
then `b = 0` and `A ≥ 0` (`∀ v, 0 ≤ ⟪A v, v⟫`). -/
theorem HasApproxSecondOrderAt.min_principle_of_isLocalMin {μ : Measure E} [μ.IsAddHaarMeasure]
    {φ : E → ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ (φ x) b A x) (hmin : IsLocalMin φ x) :
    b = 0 ∧ ∀ v : E, 0 ≤ ⟪A v, v⟫ :=
  h.min_principle_of_eventually_ge (S₀ := univ) (by simp [hasDensity_empty])
    (hmin.filter_mono nhdsWithin_le_nhds)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A classical second-order Taylor expansion gives an approximate second-order expansion
(with `S = univ`). -/
theorem hasApproxSecondOrderAt_of_isLittleO {μ : Measure E}
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (hA : A.toLinearMap.IsSymmetric)
    (htaylor : (fun y ↦ φ y - a - ⟪b, y - x⟫ - ⟪A (y - x), y - x⟫ / 2)
      =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2) :
    HasApproxSecondOrderAt μ φ a b A x :=
  ⟨hA, univ, by simp [hasDensity_empty], htaylor.mono nhdsWithin_le_nhds⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Locality of approximate second-order expansions: if `φ` agrees with `ψ` off a set of density
`0` at `x`, then `φ` and `ψ` share the same approximate second-order expansion at `x`. -/
theorem HasApproxSecondOrderAt.congr_of_hasDensity_zero {μ : Measure E}
    {φ ψ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (hψ : HasApproxSecondOrderAt μ ψ a b A x)
    (heq : HasDensity μ {y | φ y ≠ ψ y} x 0) :
    HasApproxSecondOrderAt μ φ a b A x := by
  obtain ⟨hA, S, hS, hlo⟩ := hψ
  set S' : Set E := S ∩ {y | φ y = ψ y}
  refine ⟨hA, S', ?_, ?_⟩
  · have hcompl : S'ᶜ = Sᶜ ∪ {y | φ y ≠ ψ y} := by rw [Set.compl_inter]; rfl
    rw [hcompl]
    exact hasDensity_zero_union hS heq
  · refine (hlo.mono (nhdsWithin_mono x inter_subset_left)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hφψ : φ y = ψ y := hy.2
    rw [hφψ]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Sum of two approximate second-order expansions. -/
theorem HasApproxSecondOrderAt.add {μ : Measure E}
    {φ₁ φ₂ : E → ℝ} {a₁ a₂ : ℝ} {b₁ b₂ : E} {A₁ A₂ : E →L[ℝ] E} {x : E}
    (h₁ : HasApproxSecondOrderAt μ φ₁ a₁ b₁ A₁ x)
    (h₂ : HasApproxSecondOrderAt μ φ₂ a₂ b₂ A₂ x) :
    HasApproxSecondOrderAt μ (fun y => φ₁ y + φ₂ y) (a₁ + a₂) (b₁ + b₂) (A₁ + A₂) x := by
  obtain ⟨hA₁, S₁, hS₁, hlo₁⟩ := h₁
  obtain ⟨hA₂, S₂, hS₂, hlo₂⟩ := h₂
  refine ⟨fun u v => by
    simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_apply, inner_add_left,
      inner_add_right]
    rw [hA₁ u v, hA₂ u v], S₁ ∩ S₂, ?_, ?_⟩
  · rw [Set.compl_inter]; exact hasDensity_zero_union hS₁ hS₂
  · have h1 := hlo₁.mono (nhdsWithin_mono x (inter_subset_left (s := S₁) (t := S₂)))
    have h2 := hlo₂.mono (nhdsWithin_mono x (inter_subset_right (s := S₁) (t := S₂)))
    refine (h1.add h2).congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
    simp only [add_apply, inner_add_left]
    ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Negation of an approximate second-order expansion. -/
theorem HasApproxSecondOrderAt.neg {μ : Measure E}
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E}
    (h : HasApproxSecondOrderAt μ φ a b A x) :
    HasApproxSecondOrderAt μ (fun y => -φ y) (-a) (-b) (-A) x := by
  obtain ⟨hA, S, hS, hlo⟩ := h
  refine ⟨fun u v => by
    simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, inner_neg_left,
      inner_neg_right]
    rw [hA u v], S, hS, ?_⟩
  refine hlo.neg_left.congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
  simp only [neg_apply, inner_neg_left]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Difference of two approximate second-order expansions. -/
theorem HasApproxSecondOrderAt.sub {μ : Measure E}
    {φ₁ φ₂ : E → ℝ} {a₁ a₂ : ℝ} {b₁ b₂ : E} {A₁ A₂ : E →L[ℝ] E} {x : E}
    (h₁ : HasApproxSecondOrderAt μ φ₁ a₁ b₁ A₁ x)
    (h₂ : HasApproxSecondOrderAt μ φ₂ a₂ b₂ A₂ x) :
    HasApproxSecondOrderAt μ (fun y => φ₁ y - φ₂ y) (a₁ - a₂) (b₁ - b₂) (A₁ - A₂) x := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Scalar multiple of an approximate second-order expansion. -/
theorem HasApproxSecondOrderAt.smul {μ : Measure E}
    {φ : E → ℝ} {a : ℝ} {b : E} {A : E →L[ℝ] E} {x : E} (c : ℝ)
    (h : HasApproxSecondOrderAt μ φ a b A x) :
    HasApproxSecondOrderAt μ (fun y => c * φ y) (c * a) (c • b) (c • A) x := by
  obtain ⟨hA, S, hS, hlo⟩ := h
  refine ⟨fun u v => by
    simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, real_inner_smul_left,
      inner_smul_right]
    rw [hA u v], S, hS, ?_⟩
  refine (hlo.const_mul_left c).congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
  simp only [smul_apply, real_inner_smul_left]
  ring

end ApproxSecondOrder

end GradientFlows
