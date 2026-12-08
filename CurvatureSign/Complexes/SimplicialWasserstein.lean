module

public import CurvatureSign.Complexes.IntrinsicSimplexGeodesic
public import CurvatureSign.Complexes.WassersteinGeodesic

/-!
# Compact Wasserstein geometry of the intrinsic simplicial realization

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open MeasureTheory GradientFlows EVIPaper.Sec2
open scoped NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

noncomputable instance measurableRealization : MeasurableSpace K.Point := borel K.Point

instance borelRealization : BorelSpace K.Point := ⟨rfl⟩

/-- On the nonempty, realized complex the order-two Wasserstein space is
compact and geodesic. Integration preserves a Lipschitz bound for every base potential. -/
theorem wassersteinRealization [Nonempty V] :
    CompactSpace (Wasserstein K.Point 2) ∧ GeodesicSpace (Wasserstein K.Point 2) ∧
      ∀ {B : K.Point → ℝ} {L : ℝ≥0}, LipschitzWith L B → LipschitzWith L (wassersteinPotential B) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨compact_wasserstein_two (K.vertex v),compact_wasserstein_geodesic K.geodesicRealization,
    fun hB ↦ wassersteinPotential_lipschitz hB⟩

end CurvatureSign.FiniteEuclideanComplex
