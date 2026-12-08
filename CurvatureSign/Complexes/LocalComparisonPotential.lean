module

public import CurvatureSign.Complexes.ChartComparison

/-!
# Local comparison potentials on a finite cover

The cover-center potential uses only the geodesics of the original space.
A separate intrinsic cone chart at the moving node supplies its remainder.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- Local comparison on the 4r-ball and a global semiconvex cutoff agreeing
with the convex comparison potential throughout the 2r-ball. -/
structure LocalComparisonPotential (o : X) where
  r : ℝ≥0
  r_pos : 0 < r
  V : X → ℝ
  cutoff : X → ℝ
  agrees : EqOn cutoff V (Metric.ball o (2*(r:ℝ)))
  L : ℝ≥0
  K : ℝ≥0
  lipschitz : LipschitzWith L cutoff
  semiconvex : ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
    cutoff (γ u) ≤ (1-u)*cutoff (γ 0) + u*cutoff (γ 1) +
      (K:ℝ)/2*u*(1-u)*dist (γ 0) (γ 1)^2
  convex : ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) (Metric.ball o (2*(r:ℝ))) →
    ∀ t ∈ Icc (0:ℝ) 1, V (γ t) ≤ (1-t)*V (γ 0) + t*V (γ 1)
  error : ℝ
  comparison : ∀ {a x b w : X} {ξ ζ η : ℝ → X}, IsGeodesicBetween ξ x a →
    IsGeodesicBetween ζ x b → IsGeodesicBetween η x w →
    a ∈ Metric.ball o (4*(r:ℝ)) → x ∈ Metric.ball o (4*(r:ℝ)) →
    b ∈ Metric.ball o (4*(r:ℝ)) → w ∈ Metric.ball o (4*(r:ℝ)) →
    Fsq w b-Fsq w x-dist w o*(V a+V b-2*V x) ≤
      upProd ξ η + error*sqrt (DeltaSq ξ ζ) + dist x b^2/2

/-- An onto centered graph chart is one source of local comparison potentials. -/
noncomputable def GraphChartCutoff.toLocalComparisonPotential {o : X} {Γ : Type*} [MetricSpace Γ]
    (A : GraphChartCutoff o Γ) : LocalComparisonPotential o where
  r := A.r
  r_pos := A.r_pos
  V := A.link.pullbackChartPotential A.chart
  cutoff := A.cutoff
  agrees := A.agrees
  L := A.L
  K := A.K
  lipschitz := A.lipschitz
  semiconvex := A.semiconvex
  convex := (A.link.pullbackChartPotential_remainder_inputs A.edges_short (r := (A.r:ℝ)) A.r_pos
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 12) A.r.coe_nonneg) A.chart).choose_spec.2
  error := 4*(A.r:ℝ)*(3+A.link.coefficient*A.link.profileBound)
  comparison := A.link.pullbackChartPotential_comparison A.chart A.edges_short
    (mul_pos (by norm_num) A.r_pos) A.centered (by linarith only [A.r.coe_nonneg])

end CurvatureSign

