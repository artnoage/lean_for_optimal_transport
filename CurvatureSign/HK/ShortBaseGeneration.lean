module

public import CurvatureSign.HK.CompactQuadraticGrowth
public import CurvatureSign.HK.SubdomainPatches
public import CurvatureSign.Metric.GenerationConclusions
public import CurvatureSign.Metric.ProperSteps

/-!
# Proposition p:hk on short compact convex Euclidean bases

The radial split generates an EVI flow for every proper lower semicontinuous
weakly geodesically convex energy, with the convergence and rate of the
spatial generation theorem. Compactness of closed HK balls gives exact
schemes from every finite-energy initial measure.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

/-- Proposition p:hk. The flow, convergence of every admissible discrete
prefix, and the finite-slope rate hold. A single positive mesh threshold
gives entire exact schemes from every finite-energy initial measure. -/
theorem short_base_generation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [hΩ : IsClosed Ω]
    (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hconv : Convex ℝ Ω) (hπ : Metric.diam Ω < π/2)
    {φ : HKMeasure Ω → EReal} {lam : ℝ} (hbot : NeverBot φ) (hdom : (dom φ).Nonempty)
    (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam) :
    (∃ S, MovementConclusions φ lam S) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ a ∈ dom φ,
        ∃ U : ℕ → HKMeasure Ω, U 0 = a ∧ IsMMScheme φ τ U := by
  let : CompactSpace Ω := isCompact_iff_compactSpace.mp hcomp
  let : ProperSpace (HKMeasure Ω) := hk_proper_of_compact_base
  exact ⟨spatial_generation ⟨inferInstance, hk_geodesicSpace_closed_convex hΩ hconv, hbot, hdom, hlsc, hφ⟩
      (subdomain_spatialPatches hne hcomp hconv hπ φ lam),
    exists_exact_scheme_small_of_proper hbot hlsc hφ hdom⟩

end CurvatureSign.HK

