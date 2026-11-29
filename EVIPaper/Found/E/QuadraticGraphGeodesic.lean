module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticGraphMidpoint
public import EVIPaper.Found.E.QuadraticGraphOptimality
import Mathlib.Tactic

/-! codex. The optimal physical plan, exact distance, optimizer classification and every
geodesic midpoint of the quadratic test measures in Appendix B, Proposition B.5(3–4). -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Set Metric Real
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A total subtype representative of the initial quadratic map. On its physical
source ball it agrees with the prescribed ambient transport whenever the image lies in Ω. -/
noncomputable def graphEndpointMap (Ω : Set E) (M : E →L[ℝ] E) (α : ℝ) (x : E) (r : ℝ) :
    Ω → Ω :=
  let S := transport M α 0 x
  CalibratedGraph.subtypeMap Ω (closedBall x r ∩ S ⁻¹' Ω) S (fun _ hy ↦ hy.2)

theorem graphEndpointMap_coe {Ω : Set E} (M : E →L[ℝ] E) (α : ℝ) (x : E) (r : ℝ)
    (hMap : MapsTo (transport M α 0 x) (closedBall x r) Ω)
    (y : Ω) (hy : (y : E) ∈ closedBall x r) :
    (graphEndpointMap Ω M α x r y : E) = transport M α 0 x y := by
  exact CalibratedGraph.subtypeMap_coe_of_mem
    (Ω := Ω) (S := transport M α 0 x) (x := y)
    (K := closedBall x r ∩ transport M α 0 x ⁻¹' Ω) (fun _ h ↦ h.2) ⟨hy, hMap hy⟩

theorem measurable_graphEndpointMap [MeasurableSpace E] [BorelSpace E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (M : E →L[ℝ] E) (α : ℝ) (x : E) (r : ℝ) :
    Measurable (graphEndpointMap Ω M α x r) := by
  have mS := (contDiff_transport M α (s := 0) (by simp) x).continuous.measurable
  exact CalibratedGraph.measurable_subtypeMap (fun _ h ↦ h.2)
    (Metric.isClosed_closedBall.measurableSet.inter (mS hΩ)) mS

private theorem geodesic_half_of_hk_midpoints {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] {μ ν m : HKMeasure X}
    (hmid : ∀ z, hkDistance μ z = hkDistance μ ν / 2 → hkDistance z ν = hkDistance μ ν / 2 → z = m)
    {γ : ℝ → HKMeasure X} (hγ : Sec2.IsGeodesicBetween γ μ ν) : γ (1 / 2) = m := by
  have ht : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  apply hmid
  · have h := hγ.1.dist_zero_left ht
    simp only [hγ.2.1, hγ.2.2, HKMeasure.dist_eq_hkDistance] at h
    linarith
  · have h := hγ.1.dist_one_right ht
    simp only [hγ.2.1, hγ.2.2, HKMeasure.dist_eq_hkDistance] at h
    linarith


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The quadratic moving measure with amplitude ε, together with its stationary reservoir. -/
noncomputable def graphWithReservoir (σ : Measure E) [σ.IsAddHaarMeasure] (Ω : Set E)
    (M : E →L[ℝ] E) (α c : ℝ) (x : E) (r : ℝ) (η : FiniteMeasure Ω) (ε : ℝ≥0)
    (s : ℝ) : HKMeasure Ω :=
  ⟨η + ε • (graphMeasure σ Ω M α c s x r).toFiniteMeasure⟩

/-- The explicit physical plan for the quadratic graph and the stationary measure. -/
noncomputable def graphEndpointPlan (σ : Measure E) [σ.IsAddHaarMeasure] (Ω : Set E)
    (M : E →L[ℝ] E) (α c : ℝ) (x : E) (r : ℝ) (η : FiniteMeasure Ω) (ε : ℝ≥0) :
    FiniteMeasure (PhysicalCone Ω × PhysicalCone Ω) :=
  calibratedGraphPlan η (graphMeasure σ Ω M α c 1 x r).toFiniteMeasure ε
    (graphEndpointMap Ω M α x r) (fun y : Ω ↦ (√(growthSq M α 0 ((y : E) - x))).toNNReal)

/-- The physical plan, its full equality classification, and rigidity at time one-half
for the actual quadratic test measures of Appendix B, Proposition B.5(3–4). -/
def GraphConclusions (σ : Measure E) [σ.IsAddHaarMeasure] (Ω : Set E) [CompleteSpace Ω]
    (M : E →L[ℝ] E) (α c : ℝ) (x : E) (r : ℝ) (η : FiniteMeasure Ω) (ε : ℝ≥0)
    (V : Set Ω) (o : Ω) : Prop :=
  let Γ := graphWithReservoir σ Ω M α c x r η ε
  let plan := graphEndpointPlan σ Ω M α c x r η ε
  let T := graphEndpointMap Ω M α x r
  let w (y : Ω) := (√(growthSq M α 0 ((y : E) - x))).toNNReal
  AdmissiblePlan (Γ 0) (Γ 1) plan ∧ conePlanCost plan = hkCostInf (Γ 0) (Γ 1) ∧
    hkDistance (Γ 0) (Γ 1) ^ 2 = (ε : ℝ) * c *
      ∫ y in closedBall x r, (scale M α (y - x) - 1) ^ 2 +
        scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2 ∂σ ∧
    (∀ q, AdmissiblePlan (Γ 0) (Γ 1) q → conePlanCost q = hkCostInf (Γ 0) (Γ 1) →
      ∀ᵐ z ∂q.toMeasure, CalibratedGraphPair o V (Subtype.val ⁻¹' closedBall x r) T w z) ∧
    (∀ z, hkDistance (Γ 0) z = hkDistance (Γ 0) (Γ 1) / 2 →
      hkDistance z (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2 → z = Γ (1 / 2)) ∧
    ∀ γ : ℝ → HKMeasure Ω, Sec2.IsGeodesicBetween γ (Γ 0) (Γ 1) → γ (1 / 2) = Γ (1 / 2)

/-- codex. Exact distance and midpoint at a strict positive cross-block separation. -/
theorem graph_conclusions_of_short_separation (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsClosed Ω)
    (o : Ω) (M : E →L[ℝ] E) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c : ℝ) (hc : 0 ≤ c) (x : E) (r : ℝ) (hrπ : 9 * r < 2 * π)
    (hKΩ : closedBall x r ⊆ Ω) (hinj : InjOn (transport M α 0 x) (closedBall x r))
    (hT₀ : MapsTo (transport M α 0 x) (closedBall x r) Ω)
    (hTₘ : MapsTo (transport M α (1 / 2) x) (closedBall x r) Ω)
    (η : FiniteMeasure Ω) (ε : ℝ≥0) (V : Set Ω) (mV : MeasurableSet V)
    (hη : ∀ᵐ y ∂η.toMeasure, y ∈ V)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (hLπ : L₀ ≤ π/2)
    (hsepU : ∀ p : Ω, (p : E) ∈ transport M α 0 x '' closedBall x r →
      ∀ z ∈ V, L₀ ≤ dist p z)
    (hsepK : ∀ p : Ω, (p : E) ∈ closedBall x r → ∀ z ∈ V, L₀ ≤ dist p z)
    (hcal : ∀ u ∈ closedBall x r,
      cos L₀ < √(cos (dist (transport M α 0 x u) u) ^ 2 / scale M α (u-x)) ∧
      cos L₀ < √(scale M α (u-x))) :
    letI := hΩ.completeSpace_coe
    GraphConclusions σ Ω M α c x r η ε V o := by
  let _ := hΩ.completeSpace_coe
  let T := graphEndpointMap Ω M α x r
  have hT := graphEndpointMap_coe M α x r hT₀
  obtain ⟨had, hopt, hcost, hgraph⟩ := graph_optimal_of_short_separation σ hΩ o M hsymm hM α c hc x r hrπ hKΩ hinj
    T (measurable_graphEndpointMap hΩ.measurableSet M α x r) hT η ε V mV hη hL₀ hLπ hsepU hsepK hcal
  let Γ := graphWithReservoir σ Ω M α c x r η ε
  have hdis : Disjoint V ((Subtype.val : Ω → E) ⁻¹' closedBall x r) := by
    refine Set.disjoint_left.mpr fun y hy hK ↦ ?_
    have hh := hsepK y hK y hy
    rw [dist_self] at hh
    exact hL₀.not_ge hh
  have hmid (z : HKMeasure Ω) (h₀ : hkDistance (Γ 0) z = hkDistance (Γ 0) (Γ 1) / 2)
      (h₁ : hkDistance z (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2) : z = Γ (1 / 2) :=
    hk_midpoint_eq_weightedImageOn M α x o σ η (graphMeasure σ Ω M α c 1 x r).toFiniteMeasure
      (graphMeasure σ Ω M α c 0 x r).toFiniteMeasure ε hc hΩ.measurableSet measurableSet_closedBall
      hKΩ hdis hT (fun y _ ↦ Real.coe_toNNReal _ (sqrt_nonneg _)) hTₘ
      (graphWeight_integrableOn σ M α c (1 / 2) x r) (graphMeasure_end_toMeasure σ hΩ.measurableSet
        M α c x r) hη hgraph h₀ h₁
  exact ⟨had, hopt, hcost, hgraph, hmid, fun _ hγ ↦ geodesic_half_of_hk_midpoints hmid hγ⟩

/-- The compact-ball calibration and the separation of the two local carriers from V
give the full optimality and midpoint conclusions. All geometric maps and measures
are explicit, including on closed nonconvex subdomains. -/
theorem graph_conclusions (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsClosed Ω)
    (o : Ω) (M : E →L[ℝ] E) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c : ℝ) (hc : 0 ≤ c) (x : E) (r : ℝ) (hrπ : 9 * r < 2 * π)
    (hKΩ : closedBall x r ⊆ Ω) (hinj : InjOn (transport M α 0 x) (closedBall x r))
    (hT₀ : MapsTo (transport M α 0 x) (closedBall x r) Ω)
    (hTₘ : MapsTo (transport M α (1 / 2) x) (closedBall x r) Ω)
    (η : FiniteMeasure Ω) (ε : ℝ≥0) (V : Set Ω) (mV : MeasurableSet V)
    (hη : ∀ᵐ y ∂η.toMeasure, y ∈ V)
    (hsepU : ∀ p : Ω, (p : E) ∈ transport M α 0 x '' closedBall x r →
      ∀ z ∈ V, π / 2 ≤ dist p z)
    (hsepK : ∀ p : Ω, (p : E) ∈ closedBall x r → ∀ z ∈ V, π / 2 ≤ dist p z) :
    letI := hΩ.completeSpace_coe
    GraphConclusions σ Ω M α c x r η ε V o := by
  exact graph_conclusions_of_short_separation σ hΩ o M hsymm hM α c hc x r hrπ hKΩ hinj hT₀ hTₘ
    η ε V mV hη pi_div_two_pos le_rfl hsepU hsepK (fun u _ ↦ strict_calibration_at_cutoff M α x u)

end EVIPaper.QuadraticTest
