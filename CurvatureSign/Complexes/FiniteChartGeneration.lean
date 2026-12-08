module

public import CurvatureSign.Complexes.LocalComparisonPotential

/-!
# A single comparison potential from a finite cover by graph charts

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {X : Type*} [MetricSpace X]

/-- Assemble the comparison on a bounded geodesic base. Charts at moving nodes
may have arbitrary metric links. Each finite cover center supplies
a local convex comparison potential and a global cutoff. Every choice of the three ambient arms is allowed. -/
theorem finite_local_commonPotential {ι : Type*}
    {o : ι → X} (A : ∀ i, LocalComparisonPotential (o i)) (F : Finset ι)
    (cover : ∀ x : X, ∃ i ∈ F, x ∈ Metric.ball (o i) ((A i).r:ℝ))
    {D δ : ℝ} (hD : 0 ≤ D) (diam : ∀ x y : X, dist x y ≤ D) (hδ : 0 < δ)
    (step : ∀ i ∈ F, δ ≤ ((A i).r:ℝ)) (g : GeodesicSpace X)
    {Λ : X → Type*} [∀ x, MetricSpace (Λ x)]
    (node : ∀ x : X, ∃ Q : ℝ, ∃ hQ : 0 < Q,
      ∃ e : Metric.ball x Q ≃ᵢ Metric.ball (apex : PhysicalCone (Λ x)) Q,
        (e ⟨x, Metric.mem_ball_self hQ⟩).val = apex) :
    let T := (max 1 (D/δ)).toNNReal
    let cap := fun i ↦ T*(4*(A i).r)
    let B := finiteChartPotential F cap (fun i ↦ (A i).cutoff)
    ∃ C : ℝ≥0, CommonPotentialBound B C ∧ LipschitzWith (∑ i ∈ F, cap i*(A i).L) B := by
  classical
  let T := (max 1 (D/δ)).toNNReal
  let c := (T:ℝ)⁻¹
  let cap (i : ι) := T*(4*(A i).r)
  let L (i : ι) := (A i).L
  let K (i : ι) : ℝ := (A i).K
  let U (i : ι) := (A i).cutoff
  let B := finiteChartPotential F cap U
  let LF := ∑ j ∈ F, cap j*L j
  let otherK (i : ι) := ∑ j ∈ F.erase i, (cap j:ℝ)*K j
  let chartError (i : ι) := (A i).error
  let shortError (i : ι) := max (chartError i) (1/2)/c + max (LF:ℝ) (otherK i/2)
  let Cshort := F.sup (fun i ↦ (shortError i).toNNReal)
  have lips : LipschitzWith LF B :=
    finiteChartPotential_lipschitz F cap L U (fun j _ ↦ (A j).lipschitz)
  change ∃ C : ℝ≥0, CommonPotentialBound B C ∧ LipschitzWith LF B
  refine ⟨⟨max (Cshort:ℝ) ((2*D^2+2*LF*D)/δ^2), Cshort.coe_nonneg.trans (le_max_left _ _)⟩,
    commonPotentialBound_of_short hD diam lips hδ ?_, lips⟩
  have hT : (T:ℝ) = max 1 (D/δ) := Real.coe_toNNReal _ (zero_le_one.trans (le_max_left _ _))
  have hc : c ∈ Ioc (0:ℝ) 1 := by simpa only [c,hT] using (uniform_short_observer hδ diam).1
  intro a x b w ξ ζ η hξ hζ hη ha hb
  obtain ⟨i,hi,hx⟩ := cover x
  obtain ⟨Q,hQ,ex,hcenter⟩ := node x
  have hz : IsGeodesicBetween (fun u ↦ η (c*u)) x (η c) ∧ dist x (η c) ≤ δ := by
    simpa only [c,hT] using (uniform_short_observer hδ diam).2 hη
  have hr : 0 < ((A i).r:ℝ) := (A i).r_pos
  have inner {p : X} (hp : dist x p ≤ δ) : p ∈ Metric.ball (o i) (2*((A i).r:ℝ)) := by
    apply Metric.mem_ball.mpr
    have h := dist_triangle p x (o i)
    rw [dist_comm p x] at h
    linarith only [h, hp, step i hi, Metric.mem_ball.mp hx]
  have larger : Metric.ball (o i) (2*((A i).r:ℝ)) ⊆ Metric.ball (o i) (4*((A i).r:ℝ)) :=
    Metric.ball_subset_ball (by linarith)
  have hx4 : x ∈ Metric.ball (o i) (4*((A i).r:ℝ)) := Metric.ball_subset_ball (by linarith) hx
  have hlocal := (A i).comparison hξ hζ hz.1 (larger (inner ha)) hx4
    (larger (inner hb)) (larger (inner hz.2))
  have hrem := weighted_remainder_of_local_convexity g F hi
    (A i).r T T (A i).r_pos le_rfl cap L rfl K (fun j _ ↦ (A j).K.coe_nonneg) U
    hQ ex hcenter hx (inner hz.2) (A i).agrees (A i).convex
    (fun j _ ↦ (A j).lipschitz) (fun j _ _ {_} ↦ (A j).semiconvex)
    hξ hζ (ha.trans (step i hi)) (hb.trans (step i hi))
  have H := comparison_of_chart_remainder (B := B) (V := (A i).V)
    (s := dist (η c) (o i)) (A := chartError i) (L := (LF:ℝ)) (K := otherK i)
    hξ hη hc (sqrt_nonneg (DeltaSq ξ ζ)) hlocal (by simpa only [c, inv_inv] using hrem)
  have hiC : shortError i ≤ (Cshort:ℝ) := (Real.le_coe_toNNReal _).trans
    (show ((shortError i).toNNReal : ℝ) ≤ Cshort from Finset.le_sup (f := fun j ↦ (shortError j).toNNReal) hi)
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hiC (by positivity)))

/-- Assemble the comparison on a bounded geodesic base. Charts at moving nodes
may have arbitrary metric links. Only the finite cover centers need the graph
comparison and cutoff data. Every choice of the three ambient arms is allowed. -/
theorem finite_graph_chart_commonPotential {ι : Type*} {Γ : ι → Type*} [∀ i, MetricSpace (Γ i)]
    {o : ι → X} (A : ∀ i, GraphChartCutoff (o i) (Γ i)) (F : Finset ι)
    (cover : ∀ x : X, ∃ i ∈ F, x ∈ Metric.ball (o i) ((A i).r:ℝ))
    {D δ : ℝ} (hD : 0 ≤ D) (diam : ∀ x y : X, dist x y ≤ D) (hδ : 0 < δ)
    (step : ∀ i ∈ F, δ ≤ ((A i).r:ℝ)) (g : GeodesicSpace X)
    {Λ : X → Type*} [∀ x, MetricSpace (Λ x)]
    (node : ∀ x : X, ∃ Q : ℝ, ∃ hQ : 0 < Q,
      ∃ e : Metric.ball x Q ≃ᵢ Metric.ball (apex : PhysicalCone (Λ x)) Q,
        (e ⟨x, Metric.mem_ball_self hQ⟩).val = apex) :
    let T := (max 1 (D/δ)).toNNReal
    let cap := fun i ↦ T*(4*(A i).r)
    let B := finiteChartPotential F cap (fun i ↦ (A i).cutoff)
    ∃ C : ℝ≥0, CommonPotentialBound B C ∧ LipschitzWith (∑ i ∈ F, cap i*(A i).L) B :=
  finite_local_commonPotential (Λ := Λ) (fun i ↦ (A i).toLocalComparisonPotential)
    F cover hD diam hδ step g node

/-- Compactness chooses the cover and a positive mesh cutoff. A pointwise family
of local comparison potentials and intrinsic node charts gives one global Lipschitz B. -/
theorem compact_local_commonPotential [CompactSpace X]
    (A : ∀ x : X, LocalComparisonPotential x) (g : GeodesicSpace X)
    {Λ : X → Type*} [∀ x, MetricSpace (Λ x)]
    (node : ∀ x : X, ∃ Q : ℝ, ∃ hQ : 0 < Q,
      ∃ e : Metric.ball x Q ≃ᵢ Metric.ball (apex : PhysicalCone (Λ x)) Q,
        (e ⟨x, Metric.mem_ball_self hQ⟩).val = apex) :
    ∃ (B : X → ℝ) (L C : ℝ≥0), LipschitzWith L B ∧ CommonPotentialBound B C := by
  classical
  obtain ⟨F,δ,hδ,hradius,hcover⟩ := finite_chart_cover (fun x ↦ ((A x).r:ℝ)) (fun x ↦ (A x).r_pos)
  let D := Metric.diam (univ : Set X)
  have diam (x y : X) : dist x y ≤ D :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
  have cover (x : X) : ∃ o ∈ F, x ∈ Metric.ball o ((A o).r:ℝ) :=
    let ⟨o,ho,hx,_⟩ := hcover x
    ⟨o,ho,hx⟩
  have step (o : X) (ho : o ∈ F) : δ ≤ ((A o).r:ℝ) := by
    linarith only [hradius o ho, (A o).r.coe_nonneg]
  obtain ⟨C,hB,hL⟩ := finite_local_commonPotential (o := id) (Λ := Λ) A F cover
    (show 0 ≤ D from Metric.diam_nonneg) diam hδ step g node
  exact ⟨_,_,C,hL,hB⟩

/-- Compactness chooses the cover and a positive mesh cutoff. A pointwise family
of centered graph charts with verified cutoffs gives one global Lipschitz B. -/
theorem compact_graph_chart_commonPotential [CompactSpace X]
    {Γ : X → Type*} [∀ x, MetricSpace (Γ x)] (A : ∀ x, GraphChartCutoff x (Γ x))
    (g : GeodesicSpace X) :
    ∃ (B : X → ℝ) (L C : ℝ≥0), LipschitzWith L B ∧ CommonPotentialBound B C :=
  compact_local_commonPotential (Λ := Γ) (fun x ↦ (A x).toLocalComparisonPotential) g (fun x ↦
    ⟨12*((A x).r:ℝ), mul_pos (by norm_num) (A x).r_pos, (A x).chart, (A x).centered⟩)

/-- Base-space conclusion of Theorem `t:compact-complex` under the centered connected-link chart
and cutoff inputs. Compactness supplies exact schemes for every positive mesh. -/
theorem compact_graph_chart_generation [CompactSpace X]
    {Γ : X → Type*} [∀ x, MetricSpace (Γ x)] (A : ∀ x, GraphChartCutoff x (Γ x))
    (g : GeodesicSpace X) {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ h U := by
  obtain ⟨_,_,C,hL,hB⟩ := compact_graph_chart_commonPotential A g
  exact hB.compact_generation g C.coe_nonneg hL hbot hdom hlsc hφ

end CurvatureSign
