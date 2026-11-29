module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxRestrictionCost
public import EVIPaper.Found.E.HopfLaxRestrictionDual
public import EVIPaper.Found.E.HopfLaxGeodesicDuality
public import EVIPaper.Found.G.GeodesicEnergyExtension

/-! codex. The geodesic assertion in LMS23 Theorem 5.4 (R3.3). The initial
measure may be any finite Borel measure concentrated on the interior contact set. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open HKMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The characteristic weighted images are a constant-speed HK geodesic on the closed
interval. Its squared speed is the integral of the characteristic energy at the base time. -/
theorem hopfLaxRestriction_isGeodesic {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) (ν : HKMeasure E)
    (hν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v) :
    let μ := hopfLaxRestrictionMeasure hs hs' hu ν
    Sec2.IsGeodesic μ ∧ hkDistance (μ 0) (μ 1) ^ 2 =
      ∫ x, (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2)
        ∂ν.toFiniteMeasure.toMeasure := by
  intro μ
  rw [← dist_eq_hkDistance]
  apply Sec2.isGeodesic_of_dist_sq_bounds
  · exact integral_nonneg fun x ↦ by positivity
  · intro a ha b hb
    rw [dist_eq_hkDistance]
    exact hkDistance_sq_hopfLaxRestriction_le hs hs' ha hb hu hls hus huv hν
  · intro a b ha hab hb
    rw [dist_eq_hkDistance]
    exact hopfLaxRestriction_dual_lower hs hs' ha hab hb hu huv ν hν

namespace LogEntropyTransport

variable {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- The support hypothesis in the published Theorem 5.4 suffices for every tight
optimal pair of a given geodesic, including geodesics with a zero endpoint. -/
theorem IsTightOptimalDualPair.characteristic_isGeodesic_of_support
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) (ν : HKMeasure E)
    (hsupp : ν.toFiniteMeasure.toMeasure.support ⊆ (γ s).toFiniteMeasure.toMeasure.support) :
    Sec2.IsGeodesic (hopfLaxRestrictionMeasure hs hs'
      (fun x ↦ half_floor_le_dualSourcePotential_one (f x)) ν) := by
  have hsν : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ ν.toFiniteMeasure.toMeasure.support :=
    ν.toFiniteMeasure.toMeasure.support_mem_ae
  have hν := hsν.mono fun _ hx ↦ h.support_subset_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩ (hsupp hx)
  have hpair := ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  exact (hopfLaxRestriction_isGeodesic hs hs' _
    (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) hpair ν hν).1

/-- Restricting the measure at an interior time and transporting that restriction
by the original characteristics gives the geodesic used in the splitting argument. -/
theorem IsTightOptimalDualPair.characteristic_isGeodesic_restrict
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) (P : Set E) :
    Sec2.IsGeodesic (hopfLaxRestrictionMeasure hs hs'
      (fun x ↦ half_floor_le_dualSourcePotential_one (f x)) ⟨(γ s).toFiniteMeasure.restrict P⟩) :=
  h.characteristic_isGeodesic_of_support hγ hs hs' _ (Measure.support_mono Measure.restrict_le_self)

end LogEntropyTransport

end EVIPaper
