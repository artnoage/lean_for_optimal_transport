module

public import CurvatureSign.Complexes.SimplicialComponentGraph
public import CurvatureSign.Complexes.SimplicialWasserstein
public import CurvatureSign.Complexes.WassersteinTransfer

/-!
# Wasserstein generation on finite complexes with connected nonempty links

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped NNReal

variable {V : Type*} [Fintype V] {K : FiniteEuclideanComplex V}

/-- Connected nonempty links give a single Lipschitz common potential on the
entire realized complex, valid for every prescribed triple of arms. -/
theorem connected_link_commonPotential
    (links : ∀ o : K.Point, ∃ u₀ : K.UnitDirection o, ∀ u, K.InSameAngularComponent u₀ u) :
    ∃ (B : K.Point → ℝ) (L C : ℝ≥0), LipschitzWith L B ∧ CommonPotentialBound B C := by
  choose v conn using links
  choose r hr e ho using (fun o ↦ K.exists_cone_chart_of_single_component (v o) (conn o))
  choose G _hv short using (fun o ↦ K.exists_short_component_link (v o) Real.pi_pos)
  exact compact_graph_chart_commonPotential (Γ := fun o ↦ K.AngularComponent (v o))
    (fun o ↦ GraphChartCutoff.ofCenteredChart ⟨r o,(hr o).le⟩ (hr o) (G o) (short o) (e o) (ho o))
    K.geodesicRealization

/-- Wasserstein EVI generation and exact-step minimizing movements on the
realization of a nonempty finite Euclidean complex of dimension at most two
whose link at each point is nonempty and connected. -/
theorem connected_link_wasserstein_generation [Nonempty V]
    (links : ∀ o : K.Point, ∃ u₀ : K.UnitDirection o, ∀ u, K.InSameAngularComponent u₀ u)
    {φ : Wasserstein K.Point 2 → EReal} {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty)
    (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
    ∀ x ∈ dom φ, ∀ h : ℝ, 0 < h → ∃ U : ℕ → Wasserstein K.Point 2, U 0 = x ∧ IsMMScheme φ h U := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨B,L,C,hL,H⟩ := connected_link_commonPotential links
  exact CommonPotentialBound.wasserstein_generation (K.vertex v) K.geodesicRealization H C.coe_nonneg
    hL hbot hdom hlsc hφ

end CurvatureSign.FiniteEuclideanComplex
