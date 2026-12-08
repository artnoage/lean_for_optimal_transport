module

public import CurvatureSign.HK.MeasureComparison
public import CurvatureSign.Metric.Spatial
public import EVIPaper.Sec2.MeasureGeometry
import EVIPaper.Found.E.Subdomain

/-!
# The radial split on a short Euclidean subdomain

Extension by zero sends each prescribed intrinsic HK geodesic to an ambient
one and preserves the mass radius. Restriction to its subintervals gives the
chordwise convexity and semiconcavity in Proposition p:hk.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.Sec2 MetricFlows

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- The outgoing term in the radial split. -/
noncomputable def radialRemainder (D : ℝ) (ν μ : HKMeasure X) : ℝ :=
  Fsq ν μ - radialCorrection D ν μ

theorem radialCorrection_convexOn (D : ℝ) (ν : HKMeasure X) {γ : ℝ → HKMeasure X}
    (hγ : IsGeodesic γ) : ConvexOn ℝ (Icc 0 1) (fun t ↦ radialCorrection D ν (γ t)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro a ha b hb u v hu hv huv
  have huv' : u = 1-v := by linarith
  subst u
  have H := radialCorrection_geodesic_convex D ν (hγ.reparam ha hb) (t := v) ⟨hv, by linarith⟩
  have e : a + v * (b-a) = (1-v)*a + v*b := by ring
  simpa only [zero_mul, add_zero, one_mul, add_sub_cancel, add_sub_cancel_left, e, smul_eq_mul] using H

private theorem massRadius_extend {Y : Type*} [MeasurableSpace Y] {U : Set Y} (x : HKMeasure U) :
    massRadius x.extend.toFiniteMeasure = massRadius x.toFiniteMeasure := by
  unfold massRadius HKMeasure.extend
  simp only [measureReal_def, FiniteMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe
    MeasurableSet.univ, preimage_univ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [hΩ : IsClosed Ω]

/-- The three-time comparison along each prescribed intrinsic HK geodesic
on a nonempty closed subdomain of a finite-dimensional real inner-product
space. A uniform pairwise distance bound below π/2 suffices. -/
theorem subdomain_observer_interpolation (hne : Ω.Nonempty) {D : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ D) {γ : ℝ → HKMeasure Ω} (hγ : IsGeodesic γ)
    (ν : HKMeasure Ω) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t)*radialRemainder D ν (γ 0) + t*radialRemainder D ν (γ 1) ≤
      radialRemainder D ν (γ t) + t*(1-t)*dist (γ 0) (γ 1)^2/2 := by
  obtain ⟨o, ho⟩ := hne
  let δ := fun s : ℝ ↦ (γ s).extend
  have hi := HKMeasure.isometry_extend hΩ.measurableSet
  have hg : IsGeodesic δ := by
    refine ⟨fun s hs u hu ↦ ?_⟩
    change dist (γ s).extend (γ u).extend = |u-s| * dist (γ 0).extend (γ 1).extend
    rw [hi.dist_eq, hi.dist_eq]
    exact hγ.dist_eq s hs u hu
  have supp (x : HKMeasure Ω) : x.extend.toFiniteMeasure.toMeasure.support ⊆ Ω := by
    apply Measure.support_subset_of_isClosed hΩ
    have hx : x.extend ∈ range (HKMeasure.extend (s := Ω)) := ⟨x, rfl⟩
    rwa [HKMeasure.range_extend hΩ.measurableSet] at hx
  have H := measure_observer_interpolation hg ν.extend hΩ.measurableSet ho hD hπ diam ht
    (supp _) (supp _) (supp _) (supp _)
  simp only [δ, hkDistance_extend hΩ.measurableSet, radialCorrection, massRadius_extend] at H
  unfold radialRemainder Fsq radialCorrection
  simp only [HKMeasure.dist_eq_hkDistance]
  linarith only [H]

/-- The two curvature bounds of the spatial split in Proposition p:hk. On a
compact short base the incoming correction is convex and the remainder is
1-semiconcave, including at the zero measure, on every ordinary HK geodesic. -/
theorem subdomain_radial_split (hne : Ω.Nonempty) (hcomp : IsCompact Ω) (hπ : Metric.diam Ω < π/2)
    (ν : HKMeasure Ω) {γ : ℝ → HKMeasure Ω} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ radialCorrection (Metric.diam Ω) ν (γ t)) ∧
    ConcaveOn ℝ (Icc 0 1) (fun t ↦ radialRemainder (Metric.diam Ω) ν (γ t) -
      chordQuadratic 1 γ * t^2) := by
  refine ⟨radialCorrection_convexOn _ _ hγ, convex_Icc 0 1, ?_⟩
  intro a ha b hb u v hu hv huv
  have huv' : u = 1-v := by linarith
  subst u
  have H := subdomain_observer_interpolation hne Metric.diam_nonneg hπ
    (fun _ hx _ hy ↦ Metric.dist_le_diam_of_mem hcomp.isBounded hx hy) (hγ.reparam ha hb) ν
    (t := v) ⟨hv, by linarith⟩
  have e₁ : a + 1 * (b-a) = b := by ring
  have e : a + v * (b-a) = (1-v)*a + v*b := by ring
  simp only [zero_mul, add_zero, e₁, e] at H
  rw [hγ.dist_sq ha hb] at H
  simp only [smul_eq_mul, chordQuadratic]
  linarith only [H]

end CurvatureSign.HK

