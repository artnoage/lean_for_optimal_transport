module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.QuadraticGraphGeodesic
public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Found.E.Subdomain
import Mathlib.Tactic

/-! codex. The explicit quadratic midpoint realizes both half-distances on its
closed physical domain. The proof uses a Euclidean geodesic for the moving block
and the exact endpoint cost in the presence of the stationary measure. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open MeasureTheory Set Metric Real
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem graphMeasure_extend_toMeasure (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (M : E →L[ℝ] E) (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : E) (r : ℝ) (hT : MapsTo (transport M α s x) (closedBall x r) Ω) :
    (graphMeasure σ Ω M α c s x r).extend.toFiniteMeasure.toMeasure =
      CalibratedGraph.weightedImage σ (closedBall x r) (transport M α s x)
        (fun y ↦ c * growthSq M α s (y - x)) := by
  let K := closedBall x r
  let ν := CalibratedGraph.weightedImage σ K (transport M α s x) (fun y ↦ c * growthSq M α s (y-x))
  change (ν.comap (Subtype.val : Ω → E)).map Subtype.val = ν
  rw [map_comap_subtype_coe hΩ]
  apply Measure.restrict_eq_self_of_ae_mem
  have hμ : ∀ᵐ y ∂(σ.restrict K).withDensity
      (fun y ↦ ENNReal.ofReal (c * growthSq M α s (y - x))), y ∈ K :=
    (ae_restrict_mem (μ := σ) measurableSet_closedBall).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_map_iff (p := fun y ↦ y ∈ Ω) (contDiff_transport M α hs x).continuous.measurable.aemeasurable
    hΩ).mpr (hμ.mono fun _ hy ↦ hT hy)

private theorem pure_graph_extend_eq_univ (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (M : E →L[ℝ] E) (α c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : E) (r : ℝ) (ε : ℝ≥0) (hT : MapsTo (transport M α s x) (closedBall x r) Ω) :
    (graphWithReservoir σ Ω M α c x r 0 ε s).extend =
      (graphWithReservoir σ univ M α c x r 0 ε s).extend := by
  have he := (graphMeasure_extend_toMeasure σ hΩ M α c hs x r hT).trans
    (graphMeasure_extend_toMeasure σ MeasurableSet.univ M α c hs x r (mapsTo_univ _ _)).symm
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change (Measure.map (Subtype.val : Ω → E) (0 + ε • (graphMeasure σ Ω M α c s x r).toFiniteMeasure).toMeasure) =
    Measure.map (Subtype.val : ↥(univ : Set E) → E) (0 + ε •
      (graphMeasure σ univ M α c s x r).toFiniteMeasure).toMeasure
  simp only [zero_add, FiniteMeasure.toMeasure_smul, Measure.map_smul ε measurable_subtype_coe.aemeasurable]
  exact congrArg (ε • ·) he

private theorem hkDistance_add_stationary_le {X : Type*} [MeasurableSpace X] [MetricSpace X]
    (η a b : FiniteMeasure X) : hkDistance ⟨η + a⟩ ⟨η + b⟩ ≤ hkDistance ⟨a⟩ ⟨b⟩ := by
  apply (sq_le_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp
  simpa only [hkDistance_self, zero_pow two_ne_zero, zero_add] using
    hkDistance_sq_add_le (⟨η⟩ : HKMeasure X) ⟨η⟩ ⟨a⟩ ⟨b⟩

private theorem adjacent_le_univ (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (M : E →L[ℝ] E) (α c : ℝ) (x : E) (r : ℝ) (η : FiniteMeasure Ω)
    (ε : ℝ≥0) {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
    (hS : MapsTo (transport M α s x) (closedBall x r) Ω)
    (hT : MapsTo (transport M α t x) (closedBall x r) Ω) :
    hkDistance (graphWithReservoir σ Ω M α c x r η ε s) (graphWithReservoir σ Ω M α c x r η ε t) ≤
      hkDistance (graphWithReservoir σ univ M α c x r 0 ε s) (graphWithReservoir σ univ M α c x r 0 ε t) := by
  let A := graphWithReservoir σ Ω M α c x r 0 ε
  let B := graphWithReservoir σ univ M α c x r 0 ε
  calc
    _ ≤ hkDistance (A s) (A t) := by
      simpa only [A, graphWithReservoir, zero_add] using hkDistance_add_stationary_le η
        (ε • (graphMeasure σ Ω M α c s x r).toFiniteMeasure)
        (ε • (graphMeasure σ Ω M α c t x r).toFiniteMeasure)
    _ = hkDistance (A s).extend (A t).extend := (hkDistance_extend hΩ _ _).symm
    _ = hkDistance (B s).extend (B t).extend := congrArg₂ hkDistance
      (pure_graph_extend_eq_univ σ hΩ M α c hs x r ε hS) (pure_graph_extend_eq_univ σ hΩ M α c ht x r ε hT)
    _ = _ := hkDistance_extend MeasurableSet.univ _ _


/-- The quadratic test midpoint has both half-distances. For the moving block the
ambient Euclidean HK geodesic realizes the prescribed midpoint. Its three measures
are supported on Ω, so extension by zero preserves both distances. The exact endpoint
cost and the triangle inequality give equality after adding the reservoir. -/
theorem GraphConclusions.midpoint_realized (σ : Measure E) [σ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsClosed Ω) (o : Ω) (M : E →L[ℝ] E)
    (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4) (α c : ℝ) (hc : 0 ≤ c)
    (x : E) (r : ℝ) (hrπ : 9 * r < 2 * π) (hKΩ : closedBall x r ⊆ Ω)
    (hinj : InjOn (transport M α 0 x) (closedBall x r))
    (hT₀ : MapsTo (transport M α 0 x) (closedBall x r) Ω)
    (hTₘ : MapsTo (transport M α (1 / 2) x) (closedBall x r) Ω)
    (η : FiniteMeasure Ω) (ε : ℝ≥0) (V : Set Ω)
    (hG : letI := hΩ.completeSpace_coe; GraphConclusions σ Ω M α c x r η ε V o) :
    let Γ := graphWithReservoir σ Ω M α c x r η ε
    hkDistance (Γ 0) (Γ (1 / 2)) = hkDistance (Γ 0) (Γ 1) / 2 ∧
      hkDistance (Γ (1 / 2)) (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2 := by
  let _ := hΩ.completeSpace_coe
  let U : Set E := univ
  have hU : IsClosed U := isClosed_univ
  let _ := hU.completeSpace_coe
  let u : U := ⟨x, mem_univ _⟩
  let Γ := graphWithReservoir σ Ω M α c x r η ε
  let B := graphWithReservoir σ U M α c x r 0 ε
  have hfull : GraphConclusions σ U M α c x r 0 ε ∅ u := by
    apply graph_conclusions σ hU u M hsymm hM α c hc x r hrπ (subset_univ _) hinj
      (mapsTo_univ _ _) (mapsTo_univ _ _) 0 ε ∅ MeasurableSet.empty
    · simp
    · simp
    · simp
  have hspace : Sec2.GeodesicSpace (HKMeasure U) :=
    hk_geodesicSpace_closed_convex hU (convex_univ (𝕜 := ℝ))
  obtain ⟨γ, hγ⟩ := hspace.exists_geodesic (B 0) (B 1)
  have he : γ (1 / 2) = B (1 / 2) := hfull.2.2.2.2.2 γ hγ
  have hh : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hL := hγ.1.dist_zero_left hh
  have hR := hγ.1.dist_one_right hh
  simp only [he, hγ.2.1, hγ.2.2, HKMeasure.dist_eq_hkDistance] at hL hR
  have hD : hkDistance (B 0) (B 1) = hkDistance (Γ 0) (Γ 1) :=
    (sq_eq_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp (hfull.2.2.1.trans hG.2.2.1.symm)
  rw [hD] at hL hR
  have hT₁ : MapsTo (transport M α 1 x) (closedBall x r) Ω := fun y hy ↦ by
    simpa only [transport_end] using hKΩ hy
  have h₀ : hkDistance (Γ 0) (Γ (1 / 2)) ≤ hkDistance (B 0) (B (1 / 2)) :=
    adjacent_le_univ σ hΩ.measurableSet M α c x r η ε (by simp) hh hT₀ hTₘ
  have h₁ : hkDistance (Γ (1 / 2)) (Γ 1) ≤ hkDistance (B (1 / 2)) (B 1) :=
    adjacent_le_univ σ hΩ.measurableSet M α c x r η ε hh (by simp) hTₘ hT₁
  have htri := hkDistance_triangle (Γ 0) (Γ (1 / 2)) (Γ 1)
  change hkDistance (Γ 0) (Γ (1 / 2)) = _ ∧ hkDistance (Γ (1 / 2)) (Γ 1) = _
  constructor <;> linarith only [hL, hR, h₀, h₁, htri]

/-- Under the same geometric and support hypotheses as the calibrated plan, the explicit
midpoint realizes the HK distance on the closed subdomain, including zero endpoints. -/
theorem graph_midpoint_realized (σ : Measure E) [σ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsClosed Ω)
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
    let Γ := graphWithReservoir σ Ω M α c x r η ε
    hkDistance (Γ 0) (Γ (1 / 2)) = hkDistance (Γ 0) (Γ 1) / 2 ∧
      hkDistance (Γ (1 / 2)) (Γ 1) = hkDistance (Γ 0) (Γ 1) / 2 :=
  GraphConclusions.midpoint_realized σ hΩ o M hsymm hM α c hc x r hrπ hKΩ hinj hT₀ hTₘ η ε V
    (graph_conclusions σ hΩ o M hsymm hM α c hc x r hrπ hKΩ hinj hT₀ hTₘ η ε V mV hη hsepU hsepK)

end EVIPaper.QuadraticTest
