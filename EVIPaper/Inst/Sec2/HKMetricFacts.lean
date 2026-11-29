module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Found.E.LETScaling
public import EVIPaper.Sec2.MeasureGeometry

/-! codex. Proposition 2.4 on closed convex domains, including the ordinary optimum,
the metric and narrow topology, scaling, and the mass identity along every geodesic. -/

@[expose] public section
namespace EVIPaper.Sec2

open MeasureTheory LogEntropyTransport Set TopologicalSpace
open scoped NNReal

/-- Proposition 2.4 for actual finite measures. A closed convex subset of a complete
second-countable real normed space suffices for every displayed clause. -/
theorem prelim_HKfacts_closed_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {K : Set E} (hK : IsClosed K)
    (hcv : Convex ℝ K) :
    letI := hK.completeSpace_coe
    let mass := fun μ : HKMeasure K ↦ (μ.toFiniteMeasure.toMeasure univ).toReal
    (∀ μ ν : FiniteMeasure K, ∃ γ : OrdinaryPlan μ ν,
      objective μ ν γ.1 = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) ∧
      ∀ π : FiniteMeasure (K × K), objective μ ν γ.1 ≤ objective μ ν π) ∧
    CompleteSpace (HKMeasure K) ∧ SeparableSpace (HKMeasure K) ∧ GeodesicSpace (HKMeasure K) ∧
    (inferInstance : TopologicalSpace (HKMeasure K)) = HKMeasure.narrowTopology ∧
    (∀ μ₀ μ₁ ν₀ ν₁ : HKMeasure K,
      hkDistance ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ^ 2 ≤
        hkDistance μ₀ μ₁ ^ 2 + hkDistance ν₀ ν₁ ^ 2) ∧
    (∀ μ ν : HKMeasure K, (Real.sqrt (mass μ) - Real.sqrt (mass ν)) ^ 2 ≤ hkDistance μ ν ^ 2 ∧
      hkDistance μ ν ^ 2 ≤ mass μ + mass ν ∧ hkDistance μ ⟨0⟩ ^ 2 = mass μ) ∧
    (∀ (μ ν : HKMeasure K) (r s : ℝ≥0),
      hkDistance (μ.scaleRadius r) (ν.scaleRadius s) ^ 2 = (r : ℝ) * s * hkDistance μ ν ^ 2 +
        ((r : ℝ) ^ 2 - r * (s : ℝ)) * mass μ + ((s : ℝ) ^ 2 - r * (s : ℝ)) * mass ν) ∧
    (∀ (μ ν : FiniteMeasure K) (γ : FiniteMeasure (K × K)),
      (∀ π, objective μ ν γ ≤ objective μ ν π) → ∀ (r s : ℝ≥0) π,
      objective (r ^ 2 • μ) (s ^ 2 • ν) ((r * s) • γ) ≤ objective (r ^ 2 • μ) (s ^ 2 • ν) π) ∧
    (∀ (γ : ℝ → HKMeasure K), IsGeodesic γ → ∀ t ∈ Icc (0 : ℝ) 1,
      mass (γ t) = (1 - t) * mass (γ 0) + t * mass (γ 1) -
        t * (1 - t) * hkDistance (γ 0) (γ 1) ^ 2) := by
  let _ := hK.completeSpace_coe
  exact ⟨exists_ordinaryPlan_minimizes, inferInstance, inferInstance,
    hk_geodesicSpace_closed_convex hK hcv, HKMeasure.metricTopology_eq_narrowTopology,
    hkDistance_sq_add_le, fun μ ν ↦ ⟨sqrt_mass_sub_sq_le_hkDistance_sq μ ν,
      hkDistance_sq_le_mass_add μ ν, hkDistance_zero_right_sq μ⟩,
    hkDistance_sq_scaleRadius, fun _ _ _ h ↦ minimizes_scale h,
    fun _ h _ ht ↦ prelim_eq_mass_measures h ht⟩

end EVIPaper.Sec2
