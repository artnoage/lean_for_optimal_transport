module

public import CurvatureSign.Complexes.GraphChartConstruction

/-!
# Local comparison from an isometrically embedded graph-cone chart

The intrinsic cone provides the radial cutoff estimate. Its apex-preserving
isometric embedding in a graph cone supplies convexity and the three-arm bound.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X Λ Γ : Type*} [MetricSpace X] [MetricSpace Λ] [MetricSpace Γ] {o : X}

/-- A centered intrinsic cone ball whose cone embeds isometrically and
apex-preservingly into a short-edge graph cone supplies a local comparison
potential for every prescribed triple of arms. -/
theorem exists_localComparisonPotential_of_coneEmbedding (r : ℝ≥0) (hr : 0 < r)
    (e : Metric.ball o (12*(r:ℝ)) ≃ᵢ Metric.ball (apex : PhysicalCone Λ) (12*(r:ℝ)))
    (ho : (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex)
    {Φ : PhysicalCone Λ → PhysicalCone Γ} (hΦ : Isometry Φ) (hapex : Φ apex = apex)
    (G : GraphCone.FiniteMetricLink Γ) (short : ∀ i, (G.edge i).length < π) :
    Nonempty (LocalComparisonPotential o) := by
  let f := Φ ∘ coneChartMap e
  let V := G.chartPotential ∘ f
  have hr' : 0 < (r:ℝ) := hr
  have hR : 0 < 12*(r:ℝ) := by positivity
  have hi (p : X) (hp : p ∈ Metric.ball o (12*(r:ℝ))) (q : X)
      (hq : q ∈ Metric.ball o (12*(r:ℝ))) : dist (f p) (f q) = dist p q :=
    (hΦ.dist_eq _ _).trans (coneChartMap_dist e p hp q hq)
  have f₀ : f o = apex := (congrArg Φ (coneChartMap_center e hR ho)).trans hapex
  have sub : Metric.ball o (4*(r:ℝ)) ⊆ Metric.ball o (12*(r:ℝ)) :=
    Metric.ball_subset_ball (by linarith)
  have convex {a b : X} {γ : ℝ → X} (hg : IsGeodesicBetween γ a b)
      (ha : a ∈ Metric.ball o (4*(r:ℝ))) (hb : b ∈ Metric.ball o (4*(r:ℝ))) :
      ConvexOn ℝ (Icc 0 1) (fun u ↦ V (γ u)) := by
    have inside := (chord_in_double_ball hg ha hb).mono_right
      (Metric.ball_subset_ball (show 2*(4*(r:ℝ)) ≤ 12*(r:ℝ) by linarith))
    exact G.chartPotential_convex short (chart_geodesic hi hg inside).1
  obtain ⟨L,hL⟩ := G.chartPotential_lipschitz short
  have lip : LipschitzOnWith L V (Metric.ball o (4*(r:ℝ))) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro p hp q hq
    simpa only [V,Function.comp_apply,hi p (sub hp) q (sub hq)] using hL.dist_le_mul (f p) (f q)
  obtain ⟨C,K,hC,hK⟩ := conical_radial_cutoff_bounds hr' e ho lip (by
    intro a b γ hγ ha hb
    have half : 0 ≤ (1/2:ℝ) := by norm_num
    have h := (convex hγ ha hb).2 zero_mem_unit one_mem_unit half half (by norm_num)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,hγ.2.1,hγ.2.2] at h
    linarith only [h])
  refine ⟨{
    r := r, r_pos := hr, V := V, cutoff := radialChartCutoff hr' o V
    agrees := (radialChartCutoff_agrees hr' o V).mono Metric.ball_subset_closedBall
    L := C, K := K, lipschitz := hC, semiconvex := hK
    convex := ?_, error := 4*(r:ℝ)*(3+G.coefficient*G.profileBound), comparison := ?_ }⟩
  · intro γ hg inside t ht
    have grow : Metric.ball o (2*(r:ℝ)) ⊆ Metric.ball o (4*(r:ℝ)) :=
      Metric.ball_subset_ball (by linarith)
    have h := convex (show IsGeodesicBetween γ (γ 0) (γ 1) from ⟨hg,rfl,rfl⟩)
      (grow (inside zero_mem_unit)) (grow (inside one_mem_unit))
    simpa only [smul_eq_mul,mul_zero,mul_one,zero_add] using
      h.2 zero_mem_unit one_mem_unit (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  · exact G.comparison_in_isometric_coordinates hi short hR f₀ (s := 4*(r:ℝ)) (by linarith)

end CurvatureSign

