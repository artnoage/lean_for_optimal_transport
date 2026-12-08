module

public import CurvatureSign.GraphCones.ThetaMinimizers
public import CurvatureSign.GraphCones.ConeSpace

/-!
# Geodesic arms at the theta arrival node

At a metric midpoint any geodesics toward the two endpoints have zero turn.
The node used for the theta arrival test is such a midpoint.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5

/-- In a metric space, the turn at a midpoint is zero for every choice of the
two endpoint geodesics, even if a segment admits several parametrized geodesics. -/
theorem zero_turn_at_midpoint {X : Type*} [MetricSpace X] {a x b : X} {ξ ζ : ℝ → X}
    (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hbal : dist x a = dist x b) (hstraight : dist a b = dist x a + dist x b) :
    DeltaSq ξ ζ = 0 := by
  have hprod : upProd ξ ζ = -(dist x a * dist x b) := by
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_dbl_mem] with p hp
    obtain ⟨s,t⟩ := p
    obtain ⟨hs,ht⟩ := hp
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    have h₀ := hξ.1.dist_zero_left hs'
    have h₁ := hζ.1.dist_zero_left ht'
    have k₀ := hξ.1.dist_one_right hs'
    have k₁ := hζ.1.dist_one_right ht'
    rw [hξ.2.1,hξ.2.2] at h₀ k₀
    rw [hζ.2.1,hζ.2.2] at h₁ k₁
    have upper := dist_triangle (ξ s) x (ζ t)
    rw [dist_comm (ξ s) x,h₀,h₁] at upper
    have lower := dist_triangle a (ξ s) b
    rw [dist_comm a (ξ s),k₀,hstraight] at lower
    have k := dist_triangle (ξ s) (ζ t) b
    rw [k₁] at k
    have exactDist : dist (ξ s) (ζ t) = s * dist x a + t * dist x b := by linarith only [upper,lower,k]
    change _ = Theta ξ ζ s t
    rw [Theta, hξ.2.1,hζ.2.1,h₀,h₁,exactDist,eq_div_iff (mul_pos (mul_pos (by norm_num) hs.1) ht.1).ne']
    ring
  rw [DeltaSq, hξ.2.1,hξ.2.2,hζ.2.1,hζ.2.2,hprod,hbal]
  ring

namespace GraphCone.ThetaBook

open Real EVIPaper.Sec3

variable (T : ThetaBook)

theorem dist_chartPoint_parallel (i : Fin T.m) {k a b : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (T.chartPoint i k a) (T.chartPoint i k b) = |a-b| := by
  rw [chartPoint,chartPoint,(T.edge i).dist_chart T.short.le (T.vector_mem hk ha) (T.vector_mem hk hb)]
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, vector, sq_abs]
  linear_combination (a-b)^2 * sin_sq_add_cos_sq T.β

/-- These are the predecessor and the continuing point on the same low page
as the exact minimizer. Each arm has length τ and every pair has zero turn. -/
theorem arrival_arms (i : Fin T.m) {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ) :
    let a := T.anchor (τ*ε)
    let x := T.chartPoint i (τ*ε) τ
    let b := T.chartPoint i (τ*ε) (2*τ)
    dist x a = τ ∧ dist x b = τ ∧
      (∃ ξ ζ : ℝ → T.Cone, IsGeodesicBetween ξ x a ∧ IsGeodesicBetween ζ x b) ∧
      ∀ ξ ζ : ℝ → T.Cone, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b → DeltaSq ξ ζ = 0 := by
  dsimp only
  let k := τ*ε
  have hk : 0 ≤ k := mul_nonneg hτ.le hε
  have h₂ : 0 ≤ 2*τ := by positivity
  have ha : dist (T.chartPoint i k τ) (T.anchor k) = τ := by
    rw [← T.chartPoint_anchor i hk,T.dist_chartPoint_parallel i hk hτ.le le_rfl,sub_zero,abs_of_pos hτ]
  have hb : dist (T.chartPoint i k τ) (T.chartPoint i k (2*τ)) = τ := by
    rw [T.dist_chartPoint_parallel i hk hτ.le h₂,show τ-2*τ = -τ by ring,abs_neg,abs_of_pos hτ]
  have hab : dist (T.anchor k) (T.chartPoint i k (2*τ)) = 2*τ := by
    rw [← T.chartPoint_anchor i hk,T.dist_chartPoint_parallel i hk le_rfl h₂,zero_sub,abs_neg,abs_of_nonneg h₂]
  have geod := T.graph.finiteMetricLink.cone_geodesic
  obtain ⟨ξ,hξ⟩ := geod.exists_geodesic (T.chartPoint i k τ) (T.anchor k)
  obtain ⟨ζ,hζ⟩ := geod.exists_geodesic (T.chartPoint i k τ) (T.chartPoint i k (2*τ))
  refine ⟨ha,hb,⟨ξ,ζ,hξ,hζ⟩,fun ξ ζ hξ hζ ↦ zero_turn_at_midpoint hξ hζ (ha.trans hb.symm) ?_⟩
  rw [ha,hb,hab]
  ring

end GraphCone.ThetaBook
end CurvatureSign
