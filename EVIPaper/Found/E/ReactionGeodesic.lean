module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FarCut
public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.G.GeodesicCriterion

/-! Author: codex. Pure reaction geodesics between separated finite measures. -/

@[expose] public section

namespace EVIPaper.HKMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A sum of two finite measures with squared radius coefficients. -/
noncomputable def radialMixture (μ ν : HKMeasure X) (a b : ℝ≥0) : HKMeasure X :=
  ⟨(μ.scaleRadius a).toFiniteMeasure + (ν.scaleRadius b).toFiniteMeasure⟩

@[simp] theorem radialMixture_one_zero (μ ν : HKMeasure X) : radialMixture μ ν 1 0 = μ := by
  simp [radialMixture, scaleRadius]

@[simp] theorem radialMixture_zero_one (μ ν : HKMeasure X) : radialMixture μ ν 0 1 = ν := by
  simp [radialMixture, scaleRadius]

/-- The path with coefficients (1−t)² and t² on the unit interval. -/
noncomputable def reactionCurve (μ ν : HKMeasure X) (t : ℝ) : HKMeasure X :=
  radialMixture μ ν (1 - t).toNNReal t.toNNReal

@[simp] theorem reactionCurve_zero (μ ν : HKMeasure X) : reactionCurve μ ν 0 = μ := by
  simp [reactionCurve]

@[simp] theorem reactionCurve_one (μ ν : HKMeasure X) : reactionCurve μ ν 1 = ν := by
  simp [reactionCurve]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Adding the two same-ray plans bounds the squared HK cost by a weighted Euclidean cost. -/
theorem hkDistance_sq_radialMixture_le (μ ν : HKMeasure X) (a b c d : ℝ≥0) :
    hkDistance (radialMixture μ ν a b) (radialMixture μ ν c d) ^ 2 ≤
      ((a : ℝ) - c) ^ 2 * ((μ.toFiniteMeasure : Measure X) univ).toReal +
      ((b : ℝ) - d) ^ 2 * ((ν.toFiniteMeasure : Measure X) univ).toReal := by
  simpa only [radialMixture, hkDistance_scaleRadius_same, mul_pow, sq_abs,
    Real.sq_sqrt ENNReal.toReal_nonneg] using
    hkDistance_sq_add_le (μ.scaleRadius a) (μ.scaleRadius c) (ν.scaleRadius b) (ν.scaleRadius d)

variable [CompleteSpace X]

/-- The pure reaction path is a constant-speed geodesic whenever the endpoint cost
equals the sum of the masses. Zero endpoints are allowed. -/
theorem isGeodesicBetween_reactionCurve_of_sq (μ ν : HKMeasure X)
    (he : hkDistance μ ν ^ 2 =
      ((μ.toFiniteMeasure : Measure X) univ).toReal + ((ν.toFiniteMeasure : Measure X) univ).toReal) :
    Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν := by
  refine ⟨Sec2.IsGeodesic.of_dist_le ?_, reactionCurve_zero μ ν, reactionCurve_one μ ν⟩
  intro s hs t ht
  rw [reactionCurve_zero, reactionCurve_one, dist_eq_hkDistance, dist_eq_hkDistance]
  apply (sq_le_sq₀ (hkDistance_nonneg _ _) (mul_nonneg (abs_nonneg _) (hkDistance_nonneg _ _))).mp
  have h := hkDistance_sq_radialMixture_le μ ν (1 - s).toNNReal s.toNNReal (1 - t).toNNReal t.toNNReal
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2), Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1] at h
  rw [mul_pow, sq_abs, he]
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- Measurable carriers at distance at least π/2 admit the explicit HK reaction geodesic. -/
theorem isGeodesicBetween_reactionCurve_of_separated {S F : Set X}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0) :
    Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν :=
  isGeodesicBetween_reactionCurve_of_sq μ ν (hkDistance_sq_of_separated hS hF hsep μ ν hμ hν)

end EVIPaper.HKMeasure
