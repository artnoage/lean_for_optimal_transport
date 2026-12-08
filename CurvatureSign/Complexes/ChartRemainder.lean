module

public import CurvatureSign.Complexes.ChartLocalization

/-!
# Observer-uniform bounds for the finite sum defining a chart remainder

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- On the active chart the weight of the uncut convex term is T(Rᵢ−s) and
the other cutoff weights are fixed. Bounds using the upper weights hold
simultaneously for all choices of the observer. -/
theorem finite_uniform_chart_bounds {ι : Type*} (F : Finset ι) {S : Set X}
    (U : ι → X → ℝ) (cap L : ι → ℝ≥0) (K : ι → ℝ) (hK : ∀ i ∈ F, 0 ≤ K i)
    (hlip : ∀ i ∈ F, LipschitzOnWith (L i) (U i) S)
    (hsem : ∀ i ∈ F, ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
      ∀ t ∈ Icc (0:ℝ) 1, U i (γ t) ≤ (1-t)*U i (γ 0) + t*U i (γ 1) +
        K i/2*t*(1-t)*dist (γ 0) (γ 1)^2)
    (c : ι → ℝ≥0) (hc : ∀ i ∈ F, c i ≤ cap i) (H : X → ℝ)
    (hH : ∀ p ∈ S, H p = ∑ i ∈ F, c i * U i p) :
    LipschitzOnWith (∑ i ∈ F, cap i*L i) H S ∧
      ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
        EndpointInequality (fun p ↦ (H p : EReal)) (-(∑ i ∈ F, (cap i : ℝ)*K i)) γ := by
  constructor
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, hH x hx, hH y hy, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ F).trans
    simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (c i).coe_nonneg]
    have h := (hlip i hi).dist_le_mul x hx y hy
    rw [Real.dist_eq] at h
    simpa only [mul_assoc] using mul_le_mul (show (c i : ℝ) ≤ cap i from hc i hi) h
      (abs_nonneg _) (cap i).coe_nonneg
  · intro γ hg hS _ _ t ht
    simp only [EReal.toReal_coe, EReal.coe_le_coe_iff, neg_div, neg_mul, sub_neg_eq_add]
    rw [hH _ (hS ht), hH _ (hS zero_mem_unit), hH _ (hS one_mem_unit)]
    let E := t*(1-t)*dist (γ 0) (γ 1)^2/2
    have hE : 0 ≤ E := div_nonneg
      (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)) (by norm_num)
    have each (i) (hi : i ∈ F) : (c i : ℝ)*U i (γ t) ≤
        (1-t)*((c i : ℝ)*U i (γ 0)) + t*((c i : ℝ)*U i (γ 1)) + ((cap i : ℝ)*K i)*E := by
      have h := mul_le_mul_of_nonneg_left (hsem i hi hg hS t ht) (c i).coe_nonneg
      have hweight := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show (c i : ℝ) ≤ cap i from hc i hi) (hK i hi)) hE
      dsimp only [E] at hweight ⊢
      linarith only [h, hweight]
    apply (Finset.sum_le_sum each).trans_eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
    dsimp only [E]
    ring

/-- A cone chart at the node supplies the sampled midpoint, so uniform
Lipschitz and semiconvex bounds on the ambient chart give the remainder
inequality for the two full prescribed arms. -/
theorem conical_chart_remainder {Γ : Type*} [MetricSpace Γ] (g : GeodesicSpace X)
    {x a b : X} {R : ℝ} (hR : 0 < R)
    (e : Metric.ball x R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hcenter : (e ⟨x, Metric.mem_ball_self hR⟩).val = apex)
    {S : Set X} (hsub : Metric.ball x R ⊆ S) {H : X → ℝ} {L : ℝ≥0} {K : ℝ}
    (hlip : LipschitzOnWith L H S) (hK : 0 ≤ K)
    (hsem : ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
      EndpointInequality (fun p ↦ (H p : EReal)) (-K) γ)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hξS : MapsTo ξ (Icc 0 1) S) (hζS : MapsTo ζ (Icc 0 1) S) :
    -(L*sqrt (DeltaSq ξ ζ)) - K/2*(dist x a^2+dist x b^2) ≤ H a + H b - 2*H x := by
  obtain ⟨ε,hε,β,hβ,hβR,hm⟩ := conical_chart_sample_midpoint g hR e hcenter hξ hζ
  have hβS : MapsTo β (Icc 0 1) S := fun _ ht ↦ hsub (hβR ht)
  exact semiconvex_remainder_at_node hlip hK hξ hζ hε hβ (hsub (Metric.mem_ball_self hR))
    (hβS (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)) hm.le
    (hsem hξ.1 hξS) (hsem hζ.1 hζS) (hsem hβ.1 hβS)

end CurvatureSign
