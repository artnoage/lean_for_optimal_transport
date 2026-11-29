module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.TransportGrowth

/-! Author: codex. Ball comparison for two weighted images of the same measure. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

/-- A bound on squared growth and on displacement transfers mass from a ball in one
weighted image to an enlarged ball in another. The source need not be finite, and no
positivity assumption on the ball radius or the displacement constant is required. -/
theorem transportGrowthMeasure_ball_le_mul {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] (μ : Measure Ω)
    {T S : Ω → X} {p q : Ω → ℝ≥0} {C : ℝ≥0} {D : ℝ}
    (hT : Measurable T) (hS : Measurable S)
    (hweight : ∀ᵐ x ∂μ, (p x : ℝ≥0∞) ^ 2 ≤ C * (q x : ℝ≥0∞) ^ 2)
    (hmove : ∀ᵐ x ∂μ, dist (T x) (S x) ≤ D) (y : X) (ρ : ℝ) :
    transportGrowthMeasure μ T p (Metric.ball y ρ) ≤
      C * transportGrowthMeasure μ S q (Metric.ball y (ρ + D)) := by
  rw [transportGrowthMeasure, Measure.map_apply hT measurableSet_ball,
    withDensity_apply _ (hT measurableSet_ball),
    transportGrowthMeasure, Measure.map_apply hS measurableSet_ball,
    withDensity_apply _ (hS measurableSet_ball),
    ← lintegral_indicator (hT measurableSet_ball),
    ← lintegral_indicator (hS measurableSet_ball),
    ← lintegral_const_mul' (C : ℝ≥0∞) _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hweight, hmove] with x hx hd
  by_cases hxB : T x ∈ Metric.ball y ρ
  · have hsB : S x ∈ Metric.ball y (ρ + D) := by
      have hh := dist_triangle (S x) (T x) y
      rw [dist_comm (S x) (T x)] at hh
      exact Metric.mem_ball.mpr (by linarith [Metric.mem_ball.mp hxB])
    rw [indicator_of_mem (show x ∈ T ⁻¹' Metric.ball y ρ from hxB),
      indicator_of_mem (show x ∈ S ⁻¹' Metric.ball y (ρ + D) from hsB)]
    exact hx
  · rw [indicator_of_notMem (show x ∉ T ⁻¹' Metric.ball y ρ from hxB)]
    exact zero_le

end EVIPaper
