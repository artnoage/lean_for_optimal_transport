module

public import GradientFlows.Ch4.ErrorEstimates

/-!
# First-order distance bounds at the grid times

The sharp nonnegative-modulus bound and a uniform first-order estimate
on every bounded time interval follow from AGS Theorems 4.0.7 and 4.0.9.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Topology GradientFlows EVIPaper EVIPaper.Sec2

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {lam : ℝ}

/-- The sharp distance bound at every node for a nonnegative modulus.
The partition can have unequal step sizes. -/
theorem sharp_grid_rate (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hc : HasConvexMMFunctionalAllBases φ lam) {x : X} (hx : x ∈ dom φ)
    (hf : metricSlope φ x ≠ ⊤) {u : ℝ → X} (hu : IsMM inferInstance φ 2 x u) (hu₀ : u 0 = x)
    {P : Partition} {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (h₀ : U 0 = x) (n : ℕ) :
    dist (U n) (u (P.t n)) ≤ P.mesh*(metricSlope φ x).toReal/Real.sqrt 2 := by
  have B := hU.dist_sq_le_slope_of_isMM hlam hlsc hnb hc hx hf hu hu₀ h₀ n
  have hs := EReal.toReal_nonneg (metricSlope_nonneg φ x)
  apply (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg P.mesh_pos.le hs) (Real.sqrt_nonneg _))).mp
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [B]

/-- On each bounded time interval, one constant and one positive mesh
threshold work for all partitions, all exact schemes and all nodes. -/
theorem first_order_grid_rate (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hc : HasConvexMMFunctionalAllBases φ lam) {x : X} (hx : x ∈ dom φ)
    (hf : metricSlope φ x ≠ ⊤) {u : ℝ → X} (hu : IsMM inferInstance φ 2 x u) (hu₀ : u 0 = x)
    (T : ℝ) (hT : 0 ≤ T) : ∃ δ > 0, ∃ A ≥ 0, ∀ (P : Partition) (U : ℕ → X),
      P.mesh ≤ δ → IsDiscreteSolution φ 2 P U → U 0 = x → ∀ n, P.t n ≤ T →
        dist (U n) (u (P.t n)) ≤ A*P.mesh := by
  let s := (metricSlope φ x).toReal
  have hs : 0 ≤ s := EReal.toReal_nonneg (metricSlope_nonneg φ x)
  have hr : 0 < Real.sqrt 2 := by positivity
  rcases le_or_gt 0 lam with h|h
  · refine ⟨1,zero_lt_one,s/Real.sqrt 2,div_nonneg hs hr.le,?_⟩
    intro P U _ hU h₀ n _
    exact (sharp_grid_rate h hlsc hnb hc hx hf hu hu₀ hU h₀ n).trans_eq (by dsimp [s]; ring)
  · let A := 2*(1+2*|lam| * T) * s / Real.sqrt 2 * Real.exp (2*|lam| * T)
    have hpos : 0 < -lam := neg_pos.mpr h
    refine ⟨(1/2)/(-lam),div_pos (by norm_num) hpos,A,by dsimp [A]; positivity,?_⟩
    intro P U hδ hU h₀ n hn
    have small : -lam*P.mesh ≤ 1/2 := by simpa only [mul_comm] using (le_div_iff₀ hpos).mp hδ
    have den : (1/2:ℝ) ≤ 1+lam*P.mesh := by linarith only [small]
    have hm : 0 < 1+lam*P.mesh := lt_of_lt_of_le (by norm_num) den
    have tn := P.t_nonneg n
    have fac : (1+2*|lam| * P.t n)/(1+lam*P.mesh) ≤ 2*(1+2*|lam| * T) := by
      apply (div_le_iff₀ hm).mpr
      have nb : 0 ≤ 2*(1+2*|lam| * T) := by positivity
      have B := mul_le_mul_of_nonneg_left den nb
      have D := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*|lam|)
      linarith only [B,D]
    have ex : Real.exp (-lamTau lam P*P.t n) ≤ Real.exp (2*|lam| * T) := by
      apply Real.exp_le_exp.mpr
      have E := mul_le_mul_of_nonneg_right (neg_le_neg (two_mul_le_lamTau h.le small)) tn
      have D := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*|lam| by positivity)
      rw [abs_of_neg h] at D ⊢
      linarith only [E,D]
    have grid := hU.dist_le_slope_of_neg h hm hlsc hnb hc hx hf hu hu₀ h₀ n
    have pay := mul_le_mul_of_nonneg_right fac (div_nonneg P.mesh_pos.le hr.le)
    have pay' := mul_le_mul_of_nonneg_right pay hs
    have hmpos := P.mesh_pos
    have nb : 0 ≤ 2*(1+2*|lam| * T)*(P.mesh/Real.sqrt 2)*s := by positivity
    apply grid.trans ((mul_le_mul pay' ex (Real.exp_pos _).le nb).trans_eq ?_)
    dsimp [A]
    ring

end CurvatureSign.Transport

