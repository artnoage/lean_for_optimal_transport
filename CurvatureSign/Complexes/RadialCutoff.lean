module

public import CurvatureSign.Complexes.ChartTransfer
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Smooth cutoffs of the squared radius

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real
open scoped NNReal ContDiff

variable {X : Type*} [MetricSpace X] {r : ℝ}

/-- On nonnegative squared radii the bump equals one through `(2*r)^2`
and vanishes from `(3*r)^2` onward. -/
def squaredRadiusBump (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := (2*r)^2
  rOut := (3*r)^2
  rIn_pos := by positivity
  rIn_lt_rOut := by nlinarith only [sq_pos_of_pos hr]

theorem squaredRadiusBump_one (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 2*r) :
    squaredRadiusBump hr (s^2) = 1 := by
  apply (squaredRadiusBump hr).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hs h 2

private theorem bump_zero (hr : 0 < r) {s : ℝ} (h : (3*r)^2 ≤ s^2) :
    squaredRadiusBump hr (s^2) = 0 := by
  apply (squaredRadiusBump hr).zero_of_le_dist
  rwa [Real.dist_0_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem squaredRadiusBump_zero (hr : 0 < r) {s : ℝ} (h : 3*r ≤ s) :
    squaredRadiusBump hr (s^2) = 0 :=
  bump_zero hr (pow_le_pow_left₀ (by positivity) h 2)

/-- The profile as a function of distance is globally Lipschitz, including
distances beyond the support where squaring alone has unbounded derivative. -/
theorem squaredRadiusBump_lipschitz (hr : 0 < r) :
    ∃ C : ℝ≥0, LipschitzWith C (fun s : ℝ ↦ squaredRadiusBump hr (s^2)) := by
  have hc : HasCompactSupport (fun s : ℝ ↦ squaredRadiusBump hr (s^2)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(3*r)) (b := 3*r)) fun s hs ↦ ?_
    rcases lt_or_ge s (-(3*r)) with h | h
    · apply bump_zero hr
      have hh := pow_le_pow_left₀ (show 0 ≤ 3*r by positivity) (show 3*r ≤ -s by linarith) 2
      simpa only [neg_sq] using hh
    · exact squaredRadiusBump_zero hr (le_of_not_ge fun h' ↦ hs ⟨h,h'⟩)
  exact ContDiff.lipschitzWith_of_hasCompactSupport hc
    ((squaredRadiusBump hr).contDiff.comp (contDiff_id.pow 2) : ContDiff ℝ 1 _) one_ne_zero

/-- Multiply the chart potential by the smooth bump of the squared distance.
Values of `V` outside the outer radius have no effect. -/
noncomputable def radialChartCutoff (hr : 0 < r) (o : X) (V : X → ℝ) (x : X) : ℝ :=
  squaredRadiusBump hr (dist x o ^ 2) * V x

theorem radialChartCutoff_agrees (hr : 0 < r) (o : X) (V : X → ℝ) :
    EqOn (radialChartCutoff hr o V) V (Metric.closedBall o (2*r)) := by
  intro x hx
  simp only [radialChartCutoff, squaredRadiusBump_one hr dist_nonneg
    (Metric.mem_closedBall.mp hx), one_mul]

theorem radialChartCutoff_zero (hr : 0 < r) (o : X) (V : X → ℝ) {x : X} (hx : 3*r ≤ dist x o) :
    radialChartCutoff hr o V x = 0 := by
  rw [radialChartCutoff, squaredRadiusBump_zero hr hx, zero_mul]

/-- Uniform bound for a real Lipschitz potential on a ball in terms of its center value. -/
theorem lipschitzOn_ball_abs_bound {R : ℝ} (hR : 0 < R) {o : X} {V : X → ℝ} {L : ℝ≥0}
    (hV : LipschitzOnWith L V (Metric.ball o R)) {x : X} (hx : x ∈ Metric.ball o R) :
    |V x| ≤ |V o| + (L:ℝ)*R := by
  have H := hV.dist_le_mul x hx o (Metric.mem_ball_self hR)
  rw [Real.dist_eq] at H
  calc |V x| = |(V x-V o) + V o| := by rw [sub_add_cancel]
       _ ≤ |V x-V o| + |V o| := abs_add_le _ _
       _ ≤ _ := by linarith only [H, mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hx).le L.coe_nonneg]

/-- Lipschitz regularity on the open support ball suffices for global
Lipschitz regularity of the zero extension. -/
theorem radialChartCutoff_lipschitz (hr : 0 < r) (o : X) {V : X → ℝ} {L : ℝ≥0}
    (hV : LipschitzOnWith L V (Metric.ball o (3*r))) :
    ∃ K : ℝ≥0, LipschitzWith K (radialChartCutoff hr o V) := by
  obtain ⟨C,hC⟩ := squaredRadiusBump_lipschitz hr
  let χ (x : X) := squaredRadiusBump hr (dist x o ^ 2)
  let M := |V o| + (L:ℝ)*(3*r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hχ (x y : X) : |χ x - χ y| ≤ (C:ℝ)*dist x y := by
    have H := hC.dist_le_mul (dist x o) (dist y o)
    rw [Real.dist_eq, Real.dist_eq] at H
    exact H.trans (mul_le_mul_of_nonneg_left (abs_dist_sub_le x y o) C.coe_nonneg)
  have hbound {y : X} (hy : y ∈ Metric.ball o (3*r)) : |V y| ≤ M :=
    lipschitzOn_ball_abs_bound (by positivity) hV hy
  let K : ℝ≥0 := ⟨(L:ℝ)+M*C, by positivity⟩
  have hK {x y : X} : M*((C:ℝ)*dist x y) ≤ (K:ℝ)*dist x y := by
    change M*((C:ℝ)*dist x y) ≤ ((L:ℝ)+M*C)*dist x y
    linarith only [mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))]
  have hin {x y : X} (hx : x ∈ Metric.ball o (3*r)) (hy : y ∈ Metric.ball o (3*r)) :
      |χ x * V x - χ y * V y| ≤ (K:ℝ)*dist x y := by
    have HV := hV.dist_le_mul x hx y hy
    rw [Real.dist_eq] at HV
    have hunit : |χ x| ≤ 1 := by
      rw [abs_of_nonneg (squaredRadiusBump hr).nonneg]
      exact (squaredRadiusBump hr).le_one
    calc
      _ = |χ x * (V x-V y) + V y * (χ x-χ y)| := by congr 1; ring
      _ ≤ |χ x * (V x-V y)| + |V y * (χ x-χ y)| := abs_add_le _ _
      _ ≤ 1*((L:ℝ)*dist x y) + M*((C:ℝ)*dist x y) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hunit HV (abs_nonneg _) zero_le_one)
          (mul_le_mul (hbound hy) (hχ x y) (abs_nonneg _) hM)
      _ = (K:ℝ)*dist x y := by change _ = ((L:ℝ)+M*C)*dist x y; ring
  have hout {x y : X} (hx : x ∉ Metric.ball o (3*r)) (hy : y ∈ Metric.ball o (3*r)) :
      dist (radialChartCutoff hr o V x) (radialChartCutoff hr o V y) ≤ (K:ℝ)*dist x y := by
    have hz : χ x = 0 := squaredRadiusBump_zero hr (le_of_not_gt hx)
    have H := mul_le_mul (hbound hy) (hχ x y) (abs_nonneg _) hM
    change dist (χ x * V x) (χ y * V y) ≤ _
    rw [hz, zero_mul, Real.dist_eq, zero_sub, abs_neg, abs_mul, mul_comm (|χ y|)]
    simpa only [hz, zero_sub, abs_neg] using H.trans hK
  refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  by_cases hx : x ∈ Metric.ball o (3*r) <;> by_cases hy : y ∈ Metric.ball o (3*r)
  · exact hin hx hy
  · simpa only [dist_comm] using hout hy hx
  · exact hout hx hy
  · rw [radialChartCutoff_zero hr o V (le_of_not_gt hx),
      radialChartCutoff_zero hr o V (le_of_not_gt hy), dist_self]
    positivity

end CurvatureSign
