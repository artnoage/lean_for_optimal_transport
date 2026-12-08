module

public import CurvatureSign.Metric.RelaxedEstimates

/-!
# Estimates along a grid with bounded relaxation

The same relaxation bound can be used at every node, also when the chosen steps have smaller
relaxation parameters. The step size bound is uniform over this choice.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {τ ρ ℓ : ℝ} {U : ℕ → X}

/-- A sequence starting at finite energy and satisfying both relaxed step inequalities. -/
structure IsRelaxedMMScheme (φ : X → EReal) (τ ρ : ℝ) (U : ℕ → X) : Prop where
  init_mem_dom : U 0 ∈ dom φ
  step : ∀ n, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1))

namespace IsRelaxedMMScheme

theorem mem_dom (h : IsRelaxedMMScheme φ τ ρ U) (hτ : 0 < τ) (n : ℕ) : U n ∈ dom φ := by
  induction n with
  | zero => exact h.init_mem_dom
  | succ n ih => exact (h.step n).mem_dom hτ ih

theorem slope_fin (h : IsRelaxedMMScheme φ τ ρ U) (hbot : NeverBot φ) (hτ : 0 < τ)
    (hρ : 0 ≤ ρ) (hfin : metricSlope φ (U 0) < ⊤) (n : ℕ) : metricSlope φ (U n) < ⊤ := by
  cases n with
  | zero => exact hfin
  | succ n => exact ((h.step n).slope_le hbot hτ hρ (h.mem_dom hτ n)).trans_lt (EReal.coe_lt_top _)

/-- A horizon-uniform bound for every step from finite initial slope. -/
theorem dist_le_exp (h : IsRelaxedMMScheme φ τ ρ U) (hbot : NeverBot φ) (hτ : 0 < τ)
    (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hsmall : (ℓ + ρ) * τ ≤ 1 / 2)
    (hfin : metricSlope φ (U 0) < ⊤) (n : ℕ) :
    dist (U n) (U (n + 1)) ≤ τ * Real.exp (2 * (ℓ + ρ) * ((n + 1 : ℕ) * τ)) * slopeR φ (U 0) := by
  let q := 1 - (ℓ + ρ) * τ
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have each (i : ℕ) : q * max (dist (U i) (U (i + 1)) / τ) (slopeR φ (U (i + 1)))
      ≤ slopeR φ (U i) := by
    obtain ⟨γ, hγ, hc⟩ := hw _ (h.mem_dom hτ i) _ (h.mem_dom hτ (i + 1))
    exact (h.step i).speed_slope hbot hτ hℓ hρ (by linarith) (h.mem_dom hτ i)
      (h.slope_fin hbot hτ hρ hfin i) hγ hc
  have hs (i : ℕ) : q ^ i * slopeR φ (U i) ≤ slopeR φ (U 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := (mul_le_mul_of_nonneg_left (le_max_right _ _) hq).trans (each i)
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hq i)).trans ih
  have hh := (mul_le_mul_of_nonneg_left (le_max_left _ _) hq).trans (each n)
  have hd := (mul_le_mul_of_nonneg_left hh (pow_nonneg hq n)).trans (hs n)
  rw [← mul_assoc, ← pow_succ, ← mul_div_assoc, div_le_iff₀ hτ] at hd
  let E := Real.exp (2 * (ℓ + ρ) * ((n + 1 : ℕ) * τ))
  have he : 1 ≤ q ^ (n + 1) * E := by
    dsimp [q, E]
    rw [show 2 * (ℓ + ρ) * ((n + 1 : ℕ) * τ) = (n + 1 : ℕ) * (2 * ((ℓ + ρ) * τ)) by ring,
      Real.exp_nat_mul]
    exact one_le_one_sub_pow_mul_exp_pow (mul_nonneg (add_nonneg hℓ hρ) hτ.le) hsmall _
  change _ ≤ τ * E * _
  nlinarith only [mul_le_mul_of_nonneg_right he (dist_nonneg (x := U n) (y := U (n + 1))),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ E from (Real.exp_pos _).le)]

end IsRelaxedMMScheme

end CurvatureSign
