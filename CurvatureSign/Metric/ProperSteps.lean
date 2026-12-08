module

public import CurvatureSign.Metric.RelaxedStep

/-!
# Exact minimizing movements in a proper metric space

A quadratic lower bound gives one mesh threshold for every finite-energy
anchor. Closed-ball compactness then gives an exact step and permits indefinite
iteration without any initial slope assumption.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] [ProperSpace X] {φ : X → EReal} {lam : ℝ}

/-- Every sufficiently small mesh has an exact proximal minimizer at every
finite-energy anchor. The threshold is uniform in the anchor. -/
theorem exists_exact_step_small_of_proper (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hconv : MSConvex φ lam) (hdom : (dom φ).Nonempty) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ a ∈ dom φ, ∃ z, IsMMStep φ τ a z := by
  obtain ⟨x₀, hx₀⟩ := hdom
  obtain ⟨A,B,hA,hB,_,hminor⟩ := exists_quadratic_lower_bound hbot hlsc hconv hx₀
  have den : 0 < 4*B+2 := by linarith
  refine ⟨1/(4*B+2), by positivity, fun τ hτ hsmall a ha ↦ ?_⟩
  have coef : 2*B+1 ≤ 1/(2*τ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ den] at hsmall
    linarith
  let M := A+2*B*dist a x₀^2
  have hM : 0 ≤ M := add_nonneg hA (by positivity)
  have bound (z : X) : ((dist a z^2 - M : ℝ) : EReal) ≤ mmFunctional φ τ a z := by
    have H := dist_triangle z a x₀
    rw [dist_comm z a] at H
    have sq : dist z x₀^2 ≤ 2*dist a z^2+2*dist a x₀^2 := by
      nlinarith only [pow_le_pow_left₀ dist_nonneg H 2, sq_nonneg (dist a z-dist a x₀)]
    unfold mmFunctional
    refine le_trans ?_ (add_le_add (hminor z) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [M]
    rw [div_eq_mul_inv, ← one_div]
    linarith only [mul_le_mul_of_nonneg_left sq hB, mul_le_mul_of_nonneg_right coef (sq_nonneg (dist a z))]
  let R := |(φ a).toReal| + M + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let K := Metric.closedBall a R
  have hak : a ∈ K := Metric.mem_closedBall_self hR
  obtain ⟨z,_,hz⟩ := ((lowerSemicontinuous_mmFunctional hlsc τ a).lowerSemicontinuousOn K).exists_isMinOn
    ⟨a,hak⟩ (isCompact_closedBall a R)
  refine ⟨z,fun y ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact hz hy
  have hd : R < dist a y := by simpa only [K, Metric.mem_closedBall, dist_comm y a, not_le] using hy
  have hd₁ : 1 ≤ dist a y := by dsimp [R] at hd; linarith only [hd,hM,abs_nonneg (φ a).toReal]
  have dy := mul_le_mul_of_nonneg_right hd₁ (dist_nonneg (x := a) (y := y))
  have hφ : (φ a).toReal ≤ dist a y^2 - M := by
    dsimp [R] at hd
    linarith only [le_abs_self (φ a).toReal, hd, dy, hd₁]
  apply (hz hak).trans
  rw [mmFunctional_self, ← coe_toReal_of_mem_dom hbot ha]
  exact (EReal.coe_le_coe_iff.mpr hφ).trans (bound y)

/-- Every finite-energy starting point admits an entire exact minimizing
movement scheme at every mesh below the same positive threshold. -/
theorem exists_exact_scheme_small_of_proper (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hconv : MSConvex φ lam) (hdom : (dom φ).Nonempty) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ a ∈ dom φ,
      ∃ U : ℕ → X, U 0 = a ∧ IsMMScheme φ τ U := by
  obtain ⟨τ₀, hτ₀, H⟩ := exists_exact_step_small_of_proper hbot hlsc hconv hdom
  refine ⟨τ₀,hτ₀,fun τ hτ hsmall a ha ↦ ?_⟩
  have next (x : dom φ) : ∃ y : dom φ, IsMMStep φ τ x y := by
    obtain ⟨y,hy⟩ := H τ hτ hsmall x x.property
    exact ⟨⟨y,hy.mem_dom hτ x.property⟩,hy⟩
  choose J hJ using next
  let U (n : ℕ) := (J^[n]) (⟨a,ha⟩ : dom φ)
  refine ⟨fun n ↦ (U n : X),rfl,ha,fun n ↦ ?_⟩
  simpa only [U, Function.iterate_succ_apply'] using hJ (U n)

end CurvatureSign

