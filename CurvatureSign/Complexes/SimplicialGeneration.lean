module

public import CurvatureSign.Complexes.AngularGraphModel
public import CurvatureSign.Complexes.EmbeddedGraphChart
public import CurvatureSign.Complexes.SimplicialWassersteinGeneration

/-!
# Generation on all finite Euclidean complexes of dimension at most two

The intrinsic cone chart exists at every point. The graph-cone embedding
produces a potential even for disconnected links and isolated directions.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows
open scoped NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- One Lipschitz comparison potential works for every observer and every
prescribed triple of geodesics on the entire intrinsic realization. -/
theorem intrinsic_commonPotential :
    ∃ (B : K.Point → ℝ) (L C : ℝ≥0), LipschitzWith L B ∧ CommonPotentialBound B C := by
  classical
  choose r hr e ho using (fun o ↦ K.exists_intrinsic_cone_chart o)
  have localPotential (o : K.Point) : Nonempty (LocalComparisonPotential o) := by
    obtain ⟨M⟩ := K.exists_angularGraphModel o
    exact exists_localComparisonPotential_of_coneEmbedding ⟨r o,(hr o).le⟩ (hr o) (e o) (ho o)
      M.isometry_coneEmbedding M.coneEmbedding_apex M.graph M.short
  exact compact_local_commonPotential (Λ := K.AngularLink) (fun o ↦ (localPotential o).some)
    K.geodesicRealization (fun o ↦ ⟨12*r o, mul_pos (by norm_num) (hr o), e o, ho o⟩)

/-- Theorem `t:compact-complex` on the intrinsic base, including exact steps for each positive mesh.
Endpoint λ-convexity suffices and follows from weak geodesic λ-convexity. -/
theorem intrinsic_generation {φ : K.Point → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → K.Point, U 0 = x ∧ IsMMScheme φ h U := by
  obtain ⟨B,L,C,hL,H⟩ := K.intrinsic_commonPotential
  exact H.compact_generation K.geodesicRealization C.coe_nonneg hL hbot hdom hlsc hφ

/-- Theorem `t:compact-complex` on quadratic Wasserstein space over the intrinsic base, with
exact schemes from every finite-energy initial measure for each positive mesh. -/
theorem intrinsic_wasserstein_generation {φ : Wasserstein K.Point 2 → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → Wasserstein K.Point 2, U 0 = x ∧ IsMMScheme φ h U := by
  obtain ⟨o⟩ := hdom.choose.toProbabilityMeasure.nonempty
  obtain ⟨B,L,C,hL,H⟩ := K.intrinsic_commonPotential
  exact CommonPotentialBound.wasserstein_generation o K.geodesicRealization H C.coe_nonneg hL
    hbot hdom hlsc hφ

end CurvatureSign.FiniteEuclideanComplex

