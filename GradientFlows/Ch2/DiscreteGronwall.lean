module

/- Written by codex. -/

public import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.Linarith

/-!
# An implicit weighted discrete Grönwall inequality

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Lemma 3.2.4,
p. 68, estimates a sequence when the weighted sum in its recurrence includes the current term.
-/

@[expose] public section

namespace GradientFlows

open Finset

/-- **AGS Lemma 3.2.4**, equations (3.2.13)–(3.2.14). The first term has index zero.
The hypotheses need only hold through the target index, and any uniform upper bound
`m < 1` for the step coefficients suffices. The exponent uses only the preceding steps. -/
theorem discrete_gronwall_implicit {a τ : ℕ → ℝ} {A α m : ℝ} {n : ℕ}
    (hA : 0 ≤ A) (hα : 0 ≤ α) (hm : m < 1)
    (ha : ∀ i ≤ n, 0 ≤ a i) (hτ : ∀ i ≤ n, 0 ≤ τ i)
    (hstep : ∀ i ≤ n, α * τ i ≤ m)
    (hrec : ∀ i ≤ n, a i ≤ A + α * ∑ j ∈ range (i + 1), τ j * a j) :
    a n ≤ A / (1 - m) * Real.exp (α / (1 - m) * ∑ i ∈ range n, τ i) := by
  have hm' : 0 < 1 - m := sub_pos.mpr hm
  let β := α / (1 - m)
  have hβ : 0 ≤ β := div_nonneg hα hm'.le
  let v (k : ℕ) := (A + α * ∑ j ∈ range k, τ j * a j) / (1 - m)
  have hmajor (i : ℕ) (hi : i ≤ n) : a i ≤ v i := by
    apply (le_div_iff₀ hm').mpr
    have hr := hrec i hi
    rw [sum_range_succ] at hr
    have hw := mul_le_mul_of_nonneg_right (hstep i hi) (ha i hi)
    nlinarith only [hr, hw]
  have hnext (i : ℕ) (hi : i < n) : v (i + 1) ≤ (1 + β * τ i) * v i := by
    calc
      v (i + 1) = v i + β * τ i * a i := by
        simp only [v, β, sum_range_succ, div_eq_mul_inv]
        ring
      _ ≤ v i + β * τ i * v i :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hmajor i hi.le)
          (mul_nonneg hβ (hτ i hi.le))) _
      _ = (1 + β * τ i) * v i := by ring
  -- Extend the finite recurrence constantly after its last step.
  let u (i : ℕ) := v (min i n)
  let c (i : ℕ) := if i < n then β * τ i else 0
  have hu₀ : u 0 = A / (1 - m) := by simp [u, v]
  have hu (i : ℕ) (_ : 0 ≤ i) : u (i + 1) ≤ (1 + c i) * u i + 0 := by
    by_cases hi : i < n
    · simpa [u, c, hi, min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)] using hnext i hi
    · have hni : n ≤ i := le_of_not_gt hi
      simp [u, c, hi, min_eq_right hni, min_eq_right (hni.trans (Nat.le_succ i))]
  have hc (i : ℕ) (_ : 0 ≤ i) : 0 ≤ c i := by
    by_cases hi : i < n
    · simpa [c, hi] using mul_nonneg hβ (hτ i hi.le)
    · simp [c, hi]
  have hsum : ∑ i ∈ range n, c i = β * ∑ i ∈ range n, τ i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi ↦ by simp [c, mem_range.mp hi]
  have hbound := discrete_gronwall (u := u) (b := fun _ ↦ 0) (c := c)
    (hu₀ ▸ div_nonneg hA hm'.le) hu hc (fun _ _ ↦ le_rfl) (Nat.zero_le n)
  apply (hmajor n le_rfl).trans
  simpa only [u, min_self, Nat.Ico_zero_eq_range, sum_const_zero, add_zero, hu₀, hsum] using hbound

end GradientFlows
