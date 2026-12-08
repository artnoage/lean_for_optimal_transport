module

public import CurvatureSign.Complexes.CutoffSemiconvexity
public import CurvatureSign.Complexes.FiniteChartGeneration

/-!
# Constructing the cutoff of a centered cone chart

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X Γ : Type*} [MetricSpace X] [MetricSpace Γ] {o : X} {r : ℝ}

/-- The product midpoint estimate uses the sign of the cutoff at the midpoint,
a uniform bound for the potential, and the two first differences. -/
private theorem product_midpoint {A B C v w z E M P L d : ℝ}
    (hC : 0 ≤ C) (hz : z ≤ (v+w)/2) (hm : |C-(A+B)/2| ≤ E*d^2)
    (hM : |(v+w)/2| ≤ M) (hEn : 0 ≤ E*d^2)
    (hP : |A-B| ≤ P*d) (hL : |v-w| ≤ L*d) (hPd : 0 ≤ P*d) :
    C*z ≤ (A*v+B*w)/2 + (E*M+P*L/4)*d^2 := by
  have err := mul_le_mul hm hM (abs_nonneg _) hEn
  have cross := mul_le_mul hP hL (abs_nonneg _) hPd
  rw [← abs_mul] at err cross
  have herr := (le_abs_self _).trans err
  have hcross := (neg_abs_le _).trans' (neg_le_neg cross)
  linarith only [mul_le_mul_of_nonneg_left hz hC,herr,hcross]

/-- The ambient squared radius satisfies the exact cone midpoint law for
each prescribed chord with endpoints in the 4r-ball. -/
private theorem chart_squared_radius_midpoint (hr : 0 < r)
    (e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*r))
    (ho : (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex)
    {a b : X} {γ : ℝ → X} (hγ : IsGeodesicBetween γ a b)
    (ha : a ∈ Metric.ball o (4*r)) (hb : b ∈ Metric.ball o (4*r)) :
    dist (γ (1/2)) o^2 = (dist a o^2+dist b o^2)/2 - dist a b^2/4 := by
  have hR : 0 < 12*r := by positivity
  have sub : Metric.ball o (4*r) ⊆ Metric.ball o (12*r) := Metric.ball_subset_ball (by linarith)
  have hS := (chord_in_double_ball hγ ha hb).mono_right
    (Metric.ball_subset_ball (show 2*(4*r) ≤ 12*r by linarith))
  have hg := chart_geodesic (coneChartMap_dist e) hγ hS
  have half : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have H := radius_sq_on_segment hg.1 half
  rw [hg.2.1,hg.2.2,coneChartMap_dist e a (sub ha) b (sub hb)] at H
  simp only [Function.comp_apply,coneChartMap_radius e hR ho (hS half),
    coneChartMap_radius e hR ho (sub ha),coneChartMap_radius e hR ho (sub hb)] at H
  linarith only [H]

/-- A Lipschitz, midpoint-convex chart potential on the 4r-ball has a globally
Lipschitz and geodesically semiconvex cutoff. The metric link can be arbitrary. -/
theorem conical_radial_cutoff_bounds (hr : 0 < r)
    (e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*r))
    (ho : (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex)
    {V : X → ℝ} {L : ℝ≥0} (hV : LipschitzOnWith L V (Metric.ball o (4*r)))
    (hcv : ∀ {a b : X} {γ : ℝ → X}, IsGeodesicBetween γ a b →
      a ∈ Metric.ball o (4*r) → b ∈ Metric.ball o (4*r) → V (γ (1/2)) ≤ (V a+V b)/2) :
    ∃ C K : ℝ≥0, LipschitzWith C (radialChartCutoff hr o V) ∧
      ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
        radialChartCutoff hr o V (γ u) ≤
          (1-u)*radialChartCutoff hr o V (γ 0)+u*radialChartCutoff hr o V (γ 1)+
            (K:ℝ)/2*u*(1-u)*dist (γ 0) (γ 1)^2 := by
  obtain ⟨C,hC⟩ := radialChartCutoff_lipschitz hr o (hV.mono (Metric.ball_subset_ball (by linarith)))
  obtain ⟨E,hE⟩ := squaredRadiusBump_chord_defect hr
  obtain ⟨P,hP⟩ := squaredRadiusBump_lipschitz hr
  let M := |V o| + (L:ℝ)*(4*r)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let K : ℝ≥0 := ⟨8*((E:ℝ)*M+(P:ℝ)*L/4), by positivity⟩
  refine ⟨C,K,hC,fun {γ} hg u hu ↦ cutoff_semiconvex_of_midpoints hr hC.continuous
    (fun x ↦ radialChartCutoff_zero hr o V (x := x)) ?_ hg u hu⟩
  intro a b σ hσ ha hb
  have hdef := hE dist_nonneg dist_nonneg (Metric.mem_ball.mp ha).le (Metric.mem_ball.mp hb).le
    (abs_dist_sub_le a b o) (chart_squared_radius_midpoint hr e ho hσ ha hb)
  have hfirst := hP.dist_le_mul (dist a o) (dist b o)
  rw [Real.dist_eq,Real.dist_eq] at hfirst
  have hchi := hfirst.trans (mul_le_mul_of_nonneg_left (abs_dist_sub_le a b o) P.coe_nonneg)
  have hpot := hV.dist_le_mul a ha b hb
  rw [Real.dist_eq] at hpot
  have havg : |(V a+V b)/2| ≤ M := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_iff₀ (by norm_num)]
    linarith only [abs_add_le (V a) (V b),
      lipschitzOn_ball_abs_bound (by positivity) hV ha,
      lipschitzOn_ball_abs_bound (by positivity) hV hb, show M = |V o|+(L:ℝ)*(4*r) from rfl]
  have H := product_midpoint (squaredRadiusBump hr).nonneg (hcv hσ ha hb) hdef havg
    (by positivity) hchi hpot (by positivity)
  change _ ≤ (_+_)/2+(8*((E:ℝ)*M+(P:ℝ)*L/4))/8*dist a b^2
  simpa only [radialChartCutoff, mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0)] using H

namespace GraphCone.FiniteMetricLink

/-- All analytic cutoff fields for the very chart that defines the link potential. -/
theorem radialChartCutoff_bounds (G : FiniteMetricLink Γ) (hr : 0 < r)
    (e : Metric.ball o (12*r) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*r))
    (ho : (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex)
    (hshort : ∀ i, (G.edge i).length < π) :
    ∃ C K : ℝ≥0, LipschitzWith C (radialChartCutoff hr o (G.pullbackChartPotential e)) ∧
      ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
        let U := radialChartCutoff hr o (G.pullbackChartPotential e)
        U (γ u) ≤ (1-u)*U (γ 0)+u*U (γ 1)+(K:ℝ)/2*u*(1-u)*dist (γ 0) (γ 1)^2 := by
  obtain ⟨L,hL⟩ := G.pullbackChartPotential_lipschitz e hshort
  apply conical_radial_cutoff_bounds hr e ho (hL.mono (Metric.ball_subset_ball (by linarith)))
  intro a b γ hγ ha hb
  have cv := G.pullbackChartPotential_convex e hshort (s := 4*r) (by linarith) hγ ha hb
  have hh : 0 ≤ (1/2:ℝ) := by norm_num
  have H := cv.2 zero_mem_unit one_mem_unit hh hh (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hγ.2.1, hγ.2.2] at H
  linarith only [H]

end GraphCone.FiniteMetricLink

/-- A centered chart modeled on a connected finite short-edge graph supplies
the `GraphChartCutoff` data, with the radial cutoff and its proved bounds. -/
noncomputable def GraphChartCutoff.ofCenteredChart (r : ℝ≥0) (hr : 0 < r)
    (G : GraphCone.FiniteMetricLink Γ) (hshort : ∀ i, (G.edge i).length < π)
    (e : Metric.ball o (12*(r:ℝ)) ≃ᵢ Metric.ball (apex : PhysicalCone Γ) (12*(r:ℝ)))
    (ho : (e ⟨o, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩).val = apex) :
    GraphChartCutoff o Γ :=
  let H := G.radialChartCutoff_bounds hr e ho hshort
  { r := r, r_pos := hr, link := G, edges_short := hshort, chart := e, centered := ho
    cutoff := radialChartCutoff hr o (G.pullbackChartPotential e)
    agrees := (radialChartCutoff_agrees hr o _).mono Metric.ball_subset_closedBall
    L := H.choose, K := H.choose_spec.choose
    lipschitz := H.choose_spec.choose_spec.1
    semiconvex := H.choose_spec.choose_spec.2 }

/-- Compact base generation under pointwise centered connected graph charts.
The analytic cutoff bounds follow from the chart geometry. -/
theorem compact_centered_graph_chart_generation [CompactSpace X]
    {Λ : X → Type*} [∀ x, MetricSpace (Λ x)] (r : X → ℝ≥0) (hr : ∀ x, 0 < r x)
    (G : ∀ x, GraphCone.FiniteMetricLink (Λ x)) (hshort : ∀ x i, ((G x).edge i).length < π)
    (e : ∀ x, Metric.ball x (12*(r x:ℝ)) ≃ᵢ Metric.ball (apex : PhysicalCone (Λ x)) (12*(r x:ℝ)))
    (ho : ∀ x, (e x ⟨x, Metric.mem_ball_self (mul_pos (by norm_num) (hr x))⟩).val = apex)
    (g : GeodesicSpace X) {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U :=
  compact_graph_chart_generation
    (fun x ↦ GraphChartCutoff.ofCenteredChart (r x) (hr x) (G x) (hshort x) (e x) (ho x))
    g hbot hdom hlsc hφ

end CurvatureSign
