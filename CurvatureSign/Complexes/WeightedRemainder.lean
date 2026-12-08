module

public import CurvatureSign.Complexes.ChartRestriction

/-!
# The finite chart potential and its weighted second difference

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X] {ι : Type*}

/-- The global function B with the chosen coefficient for each cutoff. -/
noncomputable def finiteChartPotential (F : Finset ι) (cap : ι → ℝ≥0) (U : ι → X → ℝ) (p : X) : ℝ :=
  ∑ j ∈ F, (cap j : ℝ)*U j p

theorem finiteChartPotential_lipschitz (F : Finset ι) (cap L : ι → ℝ≥0) (U : ι → X → ℝ)
    (hL : ∀ j ∈ F, LipschitzWith (L j) (U j)) :
    LipschitzWith (∑ j ∈ F, cap j*L j) (finiteChartPotential F cap U) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq, finiteChartPotential, finiteChartPotential, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ F).trans
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_sub, abs_mul, abs_of_nonneg (cap j).coe_nonneg, ← Real.dist_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hL j hj).dist_le_mul p q) (cap j).coe_nonneg

/-- On the 2r-ball, subtracting the observer's weight from T·4r gives the real
coefficient T·4r−t·d(z,o) with a nonnegative value, including t=T. -/
theorem chart_observer_weight {o z : X} (r T t : ℝ≥0) (ht : t ≤ T)
    (hz : z ∈ Metric.ball o (2*(r:ℝ))) :
    t*nndist z o ≤ T*(4*r) ∧
      ((T*(4*r) - t*nndist z o : ℝ≥0) : ℝ) = (T:ℝ)*(4*(r:ℝ)) - (t:ℝ)*dist z o := by
  have hd : nndist z o ≤ 4*r := by
    change dist z o ≤ ((4*r : ℝ≥0) : ℝ)
    push_cast
    linarith only [Metric.mem_ball.mp hz, r.coe_nonneg]
  have h := mul_le_mul ht hd zero_le zero_le
  refine ⟨h, ?_⟩
  simp only [NNReal.coe_sub h, NNReal.coe_mul, NNReal.coe_ofNat, coe_nndist]

/-- On the active ball Uᵢ agrees with its uncut convex potential V. Subtracting
αV from B changes exactly the i-th coefficient. The uniform semiconvexity sum
omits that convex term, including when its new coefficient vanishes. -/
theorem active_chart_remainder_bounds [DecidableEq ι] (F : Finset ι) {i : ι} (hi : i ∈ F)
    (cap L : ι → ℝ≥0) (K : ι → ℝ) (hK : ∀ j ∈ F, 0 ≤ K j)
    (U : ι → X → ℝ) {S : Set X} {V : X → ℝ} (hV : EqOn (U i) V S)
    (hlip : ∀ j ∈ F, LipschitzOnWith (L j) (U j) S)
    (hconv : ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
      ∀ t ∈ Icc (0:ℝ) 1, V (γ t) ≤ (1-t)*V (γ 0) + t*V (γ 1))
    (hsem : ∀ j ∈ F, j ≠ i → ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
      ∀ t ∈ Icc (0:ℝ) 1, U j (γ t) ≤ (1-t)*U j (γ 0) + t*U j (γ 1) +
        K j/2*t*(1-t)*dist (γ 0) (γ 1)^2)
    (α : ℝ≥0) (hα : α ≤ cap i) :
    let H := fun p ↦ finiteChartPotential F cap U p - (α:ℝ)*V p
    LipschitzOnWith (∑ j ∈ F, cap j*L j) H S ∧
      ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) S →
        EndpointInequality (fun p ↦ (H p : EReal)) (-(∑ j ∈ F.erase i, (cap j : ℝ)*K j)) γ := by
  let c (j : ι) := if j = i then cap i - α else cap j
  let k (j : ι) := if j = i then (0 : ℝ) else K j
  have hc (j) (_ : j ∈ F) : c j ≤ cap j := by
    by_cases hj : j = i
    · subst j
      simpa only [c, ite_eq_left rfl] using tsub_le_self (a := cap i) (b := α)
    · simp [c, hj]
  have hk (j) (hj : j ∈ F) : 0 ≤ k j := by
    by_cases he : j = i <;> simp [k, he, hK j hj]
  have HE (j) (hj : j ∈ F) {γ : ℝ → X} (hg : IsGeodesic γ) (hS : MapsTo γ (Icc 0 1) S)
      (t : ℝ) (ht : t ∈ Icc 0 1) :
      U j (γ t) ≤ (1-t)*U j (γ 0) + t*U j (γ 1) + k j/2*t*(1-t)*dist (γ 0) (γ 1)^2 := by
    by_cases he : j = i
    · subst j
      simpa only [k, ite_eq_left rfl, zero_div, zero_mul, add_zero, hV (hS ht),
        hV (hS zero_mem_unit), hV (hS one_mem_unit)] using hconv hg hS t ht
    · simpa only [k, ite_eq_right he] using hsem j hj he hg hS t ht
  have repr (p : X) (hp : p ∈ S) :
      finiteChartPotential F cap U p - (α:ℝ)*V p = ∑ j ∈ F, (c j : ℝ)*U j p := by
    have tail_eq : ∑ j ∈ F.erase i, (c j : ℝ)*U j p = ∑ j ∈ F.erase i, (cap j : ℝ)*U j p := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [c, ite_eq_right (Finset.ne_of_mem_erase hj)]
    rw [finiteChartPotential, ← Finset.add_sum_erase F (fun j ↦ (cap j : ℝ)*U j p) hi,
      ← Finset.add_sum_erase F (fun j ↦ (c j : ℝ)*U j p) hi, tail_eq, hV hp]
    simp only [c, ite_eq_left rfl, NNReal.coe_sub hα]
    ring
  have sum_k : ∑ j ∈ F, (cap j : ℝ)*k j = ∑ j ∈ F.erase i, (cap j : ℝ)*K j := by
    rw [← Finset.add_sum_erase F (fun j ↦ (cap j : ℝ)*k j) hi]
    simp only [k, ite_eq_left rfl, mul_zero, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  obtain ⟨hL,hE⟩ := finite_uniform_chart_bounds F U cap L k hk hlip HE c hc _ repr
  rw [sum_k] at hE
  exact ⟨hL,hE⟩

/-- A locally convex summand whose cutoff agrees on the active ball gives a
weighted remainder using the intrinsic cone chart at the moving node. -/
theorem weighted_remainder_of_local_convexity {Λ : Type*} [MetricSpace Λ] [DecidableEq ι]
    (g : GeodesicSpace X) (F : Finset ι) {i : ι} (hi : i ∈ F)
    (r T t : ℝ≥0) (hr : 0 < r) (ht : t ≤ T) (cap L : ι → ℝ≥0) (hcap : cap i = T*(4*r))
    (K : ι → ℝ) (hK : ∀ j ∈ F, 0 ≤ K j) (U : ι → X → ℝ)
    {o x a b z : X} {Q : ℝ}
    (hQ : 0 < Q) (ex : Metric.ball x Q ≃ᵢ Metric.ball (apex : PhysicalCone Λ) Q)
    (hx₀ : (ex ⟨x, Metric.mem_ball_self hQ⟩).val = apex) (hx : x ∈ Metric.ball o (r:ℝ))
    (hz : z ∈ Metric.ball o (2*(r:ℝ)))
    {V : X → ℝ} (hV : EqOn (U i) V (Metric.ball o (2*(r:ℝ))))
    (hconv : ∀ {γ : ℝ → X}, IsGeodesic γ → MapsTo γ (Icc 0 1) (Metric.ball o (2*(r:ℝ))) →
      ∀ u ∈ Icc (0:ℝ) 1, V (γ u) ≤ (1-u)*V (γ 0)+u*V (γ 1))
    (hlip : ∀ j ∈ F, LipschitzWith (L j) (U j))
    (hsem : ∀ j ∈ F, j ≠ i → ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
      U j (γ u) ≤ (1-u)*U j (γ 0) + u*U j (γ 1) + K j/2*u*(1-u)*dist (γ 0) (γ 1)^2)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (ha : dist x a ≤ (r:ℝ)) (hb : dist x b ≤ (r:ℝ)) :
    let H := fun p ↦ finiteChartPotential F cap U p - (t:ℝ)*dist z o*V p
    H a + H b - 2*H x ≥ -((∑ j ∈ F, cap j*L j : ℝ≥0)*sqrt (DeltaSq ξ ζ)) -
      (∑ j ∈ F.erase i, (cap j:ℝ)*K j)/2*(dist x a^2+dist x b^2) := by
  have hα : t*nndist z o ≤ cap i := hcap.symm ▸ (chart_observer_weight r T t ht hz).1
  obtain ⟨hL,hE⟩ := active_chart_remainder_bounds F hi cap L K hK U hV
    (fun j hj ↦ (hlip j hj).lipschitzOnWith) hconv
    (fun j hj hji {_} hg _ ↦ hsem j hj hji hg) (t*nndist z o) hα
  have hbound : 0 ≤ ∑ j ∈ F.erase i, (cap j:ℝ)*K j := Finset.sum_nonneg fun j hj ↦
    mul_nonneg (cap j).coe_nonneg (hK j (Finset.mem_of_mem_erase hj))
  simpa only [NNReal.coe_mul, coe_nndist] using
    conical_chart_remainder_in_cover g hQ ex hx₀ hr hx hL hbound hE hξ hζ ha hb
/-- For steps inside one connected-link cover chart, combine its uncut potential
with the other cutoffs and use the independently centered cone chart at the node.
Both error coefficients are independent of the observer and the shortening ratio. -/
theorem GraphCone.FiniteMetricLink.weighted_remainder_at_node
    {Γ Λ : Type*} [MetricSpace Γ] [MetricSpace Λ] [DecidableEq ι]
    (G : GraphCone.FiniteMetricLink Γ) (hshort : ∀ j, (G.edge j).length < π)
    (g : GeodesicSpace X) (F : Finset ι) {i : ι} (hi : i ∈ F)
    (r T t : ℝ≥0) (hr : 0 < r) (ht : t ≤ T) (cap L : ι → ℝ≥0) (hcap : cap i = T*(4*r))
    (K : ι → ℝ) (hK : ∀ j ∈ F, 0 ≤ K j) (U : ι → X → ℝ)
    {o x a b z : X} {R Q : ℝ} (hR : 4*(r:ℝ) ≤ R)
    (e : Metric.ball o R ≃ᵢ Metric.ball (apex : PhysicalCone Γ) R)
    (hQ : 0 < Q) (ex : Metric.ball x Q ≃ᵢ Metric.ball (apex : PhysicalCone Λ) Q)
    (hx₀ : (ex ⟨x, Metric.mem_ball_self hQ⟩).val = apex) (hx : x ∈ Metric.ball o (r:ℝ))
    (hz : z ∈ Metric.ball o (2*(r:ℝ)))
    (hV : EqOn (U i) (G.pullbackChartPotential e) (Metric.ball o (2*(r:ℝ))))
    (hlip : ∀ j ∈ F, LipschitzWith (L j) (U j))
    (hsem : ∀ j ∈ F, j ≠ i → ∀ {γ : ℝ → X}, IsGeodesic γ → ∀ u ∈ Icc (0:ℝ) 1,
      U j (γ u) ≤ (1-u)*U j (γ 0) + u*U j (γ 1) + K j/2*u*(1-u)*dist (γ 0) (γ 1)^2)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (ha : dist x a ≤ (r:ℝ)) (hb : dist x b ≤ (r:ℝ)) :
    let H := fun p ↦ finiteChartPotential F cap U p - (t:ℝ)*dist z o*G.pullbackChartPotential e p
    H a + H b - 2*H x ≥ -((∑ j ∈ F, cap j*L j : ℝ≥0)*sqrt (DeltaSq ξ ζ)) -
      (∑ j ∈ F.erase i, (cap j:ℝ)*K j)/2*(dist x a^2+dist x b^2) := by
  have hr' : 0 < (r:ℝ) := hr
  obtain ⟨_,_,hconv⟩ := G.pullbackChartPotential_remainder_inputs hshort hr' hR e
  exact weighted_remainder_of_local_convexity g F hi r T t hr ht cap L hcap K hK U
    hQ ex hx₀ hx hz hV hconv hlip hsem hξ hζ ha hb


end CurvatureSign
