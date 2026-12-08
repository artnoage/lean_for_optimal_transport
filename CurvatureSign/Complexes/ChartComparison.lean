module

public import CurvatureSign.Complexes.WeightedRemainder

/-!
# Comparing with a full observer using one centered graph chart and its cutoff

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- Geometric and cutoff inputs for a single cover center of Theorem `t:compact-complex`.
The cutoff agrees on the inner ball with the potential of this very chart. -/
structure GraphChartCutoff (o : X) (Γ : Type*) [MetricSpace Γ] where
  r : ℝ≥0
  r_pos : 0 < r
  link : GraphCone.FiniteMetricLink Γ
  edges_short : ∀ j, (link.edge j).length < π
  chart : Metric.ball o (12*(r:ℝ)) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*(r:ℝ))
  centered : (chart ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) r_pos)⟩).val = apex
  cutoff : X → ℝ
  agrees : EqOn cutoff (link.pullbackChartPotential chart) (Metric.ball o (2*(r:ℝ)))
  L : ℝ≥0
  K : ℝ≥0
  lipschitz : LipschitzWith L cutoff
  semiconvex : ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
    cutoff (γ u) ≤ (1-u)*cutoff (γ 0) + u*cutoff (γ 1) +
      (K:ℝ)/2*u*(1-u)*dist (γ 0) (γ 1)^2

/-- Combine the one-step estimate on the shortened observer with the actual
weighted remainder. The conclusion uses the original observer and the full B. -/
theorem comparison_of_chart_remainder {a x b w : X} {ξ η : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w)
    {c : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) {B V : X → ℝ} {s A L K Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hlocal : Fsq (η c) b - Fsq (η c) x - s*(V a+V b-2*V x) ≤
      upProd ξ (fun u ↦ η (c*u)) + A*Δ + dist x b^2/2)
    (hrem : let H := fun p ↦ B p - c⁻¹*s*V p
      H a+H b-2*H x ≥ -(L*Δ) - K/2*(dist x a^2+dist x b^2)) :
    Fsq w b-Fsq w x-(B a+B b-2*B x) ≤ upProd ξ η +
      (max A (1/2)/c + max L (K/2))*(Δ+dist x a^2+dist x b^2) := by
  let W (p : X) := s*V p
  apply comparison_of_short_observer (B := B) (V := W) hξ hη hc
  · have hturn := mul_le_mul_of_nonneg_right (le_max_left A (1/2)) hΔ
    have hstep := mul_le_mul_of_nonneg_right (le_max_right A (1/2)) (sq_nonneg (dist x b))
    have hnon := mul_nonneg (show 0 ≤ max A (1/2) by positivity) (sq_nonneg (dist x a))
    dsimp only [W]
    linarith only [hlocal, hturn, hstep, hnon]
  · have hturn := mul_le_mul_of_nonneg_right (le_max_left L (K/2)) hΔ
    have hstep := mul_le_mul_of_nonneg_right (le_max_right L (K/2))
      (add_nonneg (sq_nonneg (dist x a)) (sq_nonneg (dist x b)))
    dsimp only at hrem
    dsimp only [W]
    rw [div_eq_mul_inv _ c]
    linarith only [hrem, hturn, hstep]

end CurvatureSign
