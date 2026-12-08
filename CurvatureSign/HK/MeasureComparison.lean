module

public import CurvatureSign.HK.ApexComparison
public import CurvatureSign.HK.ParticleComparison
public import CurvatureSign.HK.RadialCorrection
public import CurvatureSign.HK.UnitObserver
public import EVIPaper.Found.E.HopfLaxObserverMarginals
import EVIPaper.Found.E.HopfLaxCharacteristicObserverGeometry

/-!
# The compensated comparison on ordinary HK geodesics

An optimal unit-source observer at the interpolation time supplies the common
labels for the characteristic geodesics and the fixed observer. Its radius
bound converts the Euclidean particle estimate into the measure inequality.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone EVIPaper.Sec2

private theorem ae_base_mem {X L : Type*} [MeasurableSpace X] [MeasurableSpace L]
    (β : FiniteMeasure L) {A : L → PhysicalCone X} (hA : Measurable A) {μ : FiniteMeasure X}
    (hm : homogeneousMarginal (β.toMeasure.map A) = μ.toMeasure) {U : Set X}
    (hU : MeasurableSet U) {o : X} (ho : o ∈ U) (hf : ∀ᵐ x ∂μ.toMeasure, x ∈ U) :
    ∀ᵐ l ∂β.toMeasure, baseWithDefault o (A l) ∈ U := by
  have ha := admissiblePlan_map_pair_of_homogeneousMarginals (μ := ⟨μ⟩) (ν := ⟨μ⟩) β hA hA hm hm
  have h := ae_of_ae_map (hA.prodMk hA).aemeasurable
    (ae_positive_mem_of_homogeneousMarginalAt hU 0 _ (ha.1 ▸ hf))
  filter_upwards [h] with l hl
  generalize he : A l = p
  rcases p with ⟨_ | q⟩
  · exact ho
  · exact hl q he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem positive_contact_comparison {γ : ℝ → HKMeasure E} (hγ : IsGeodesic γ) (ν : HKMeasure E)
    {U : Set E} (hU : MeasurableSet U) {o : E} (ho : o ∈ U) {D t : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) (ht : t ∈ Ioo (0:ℝ) 1)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure.support ⊆ U) (h₁ : (γ 1).toFiniteMeasure.toMeasure.support ⊆ U)
    (hs : (γ t).toFiniteMeasure.toMeasure.support ⊆ U) (hw : ν.toFiniteMeasure.toMeasure.support ⊆ U)
    (hr : 0 < massRadius (γ t).toFiniteMeasure) (hR : 0 < massRadius ν.toFiniteMeasure) :
    (1-t)*(hkDistance (γ 0) ν^2/2-radialCorrection D ν (γ 0)) +
      t*(hkDistance (γ 1) ν^2/2-radialCorrection D ν (γ 1)) ≤
      hkDistance (γ t) ν^2/2-radialCorrection D ν (γ t)+t*(1-t)*hkDistance (γ 0) (γ 1)^2/2 := by
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨f,g,h,_,_⟩ := exists_tightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  let v := fun x ↦ dualSourcePotential 1 (f x)
  have hv (x : E) : ((-1/2:ℝ) : EReal) ≤ v x := half_floor_le_dualSourcePotential_one _
  obtain ⟨C, _, P, hbound⟩ := exists_mass_bounded_unit_observer o hD hπ
    (fun x hx y hy ↦ diam x (hs hx) y (hw hy)) hr hR
  let A := fun (s : ℝ) (z : E × E) ↦ hopfLaxCharacteristicConePoint t s v z.1
  have meas (s : ℝ) : Measurable (A s) := measurable_hopfLaxCharacteristicConePoint_fst ht.1 ht.2 hv s
  have marg (s : ℝ) (hs : s ∈ Icc 0 1) :
      homogeneousMarginal (P.labels.toMeasure.map (A s)) = (γ s).toFiniteMeasure.toMeasure :=
    P.homogeneous_characteristic h hγ ht.1 ht.2 hs
  have hg := h.ae_characteristicConePoint_isGeodesic hγ ht.1 ht.2
  rw [← P.first] at hg
  have paths := ae_of_ae_map (f := @Prod.fst E E) measurable_fst.aemeasurable hg
  have good (s : ℝ) (hs : s ∈ Icc 0 1) (hsupp : (γ s).toFiniteMeasure.toMeasure.support ⊆ U) :=
    ae_base_mem P.labels (meas s) (marg s hs) hU ho (Filter.mem_of_superset Measure.support_mem_ae hsupp)
  have observers := ae_base_mem P.labels P.measurable_observer P.homogeneous_observer hU ho
    (Filter.mem_of_superset Measure.support_mem_ae hw)
  let K := massRadius ν.toFiniteMeasure / cos D^2
  apply mass_compensation_of_particles P.labels ht' (show 0 ≤ K from div_nonneg hR.le (sq_nonneg _))
    hr (meas 0) (meas 1) (meas t) P.measurable_observer (marg 0 zero_mem_unit)
    (marg 1 one_mem_unit) (marg t ht') P.homogeneous_observer
    (P.characteristicPlan_optimal h hγ ht.1 ht.2 zero_mem_unit one_mem_unit).2 (P.characteristic_self_cost v)
  · filter_upwards [hbound] with z hz
    simp only [A, hopfLaxCharacteristicConePoint_self, UnitObserverPlan.observer,
      radius_scale (P.radius z).coe_nonneg, radius_unitLift, mul_one]
    have hc := sq_pos_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hπ⟩)
    apply (le_div_iff₀ hr).mpr
    apply (le_div_iff₀ hc).mpr
    linarith only [hz]
  · filter_upwards [paths] with z hz using physical_radius_convex hz.1 ht'
  · filter_upwards [paths, good 0 zero_mem_unit h₀, good 1 one_mem_unit h₁, observers]
      with z hpath ha hb hw
    apply physical_observer_interpolation_all o (P.observer z) hpath.1 _ ht'
    intro _ _
    exact ⟨(diam _ ha _ hb).trans_lt (by linarith [pi_pos]), (diam _ ha _ hw).trans hπ.le,
      (diam _ hb _ hw).trans hπ.le⟩

/-- The compensated half-squared HK cost satisfies the 1-semiconcavity inequality
along a prescribed ordinary Euclidean-base HK geodesic when the support sets of
its endpoints, its contact measure and its observer lie in a common short set. -/
theorem measure_observer_interpolation {γ : ℝ → HKMeasure E} (hγ : IsGeodesic γ) (ν : HKMeasure E)
    {U : Set E} (hU : MeasurableSet U) {o : E} (ho : o ∈ U) {D t : ℝ} (hD : 0 ≤ D) (hπ : D < π/2)
    (diam : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) (ht : t ∈ Icc (0:ℝ) 1)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure.support ⊆ U) (h₁ : (γ 1).toFiniteMeasure.toMeasure.support ⊆ U)
    (hs : (γ t).toFiniteMeasure.toMeasure.support ⊆ U) (hw : ν.toFiniteMeasure.toMeasure.support ⊆ U) :
    (1-t)*(hkDistance (γ 0) ν^2/2-radialCorrection D ν (γ 0)) +
      t*(hkDistance (γ 1) ν^2/2-radialCorrection D ν (γ 1)) ≤
      hkDistance (γ t) ν^2/2-radialCorrection D ν (γ t)+t*(1-t)*hkDistance (γ 0) (γ 1)^2/2 := by
  rcases ht.1.eq_or_lt with rfl | ht₀
  · simp
  rcases ht.2.eq_or_lt with rfl | ht₁
  · simp
  rcases (massRadius_nonneg (γ t).toFiniteMeasure).eq_or_lt with hz | hr
  · obtain ⟨z₀,z₁⟩ := endpoints_of_zero_interior_mass hγ ⟨ht₀,ht₁⟩ hz.symm
    have zt := dist_eq_zero.mp ((massRadius_eq_dist_zero _).symm.trans hz.symm)
    rw [z₀,z₁,zt,hkDistance_self]
    linarith only
  rcases (massRadius_nonneg ν.toFiniteMeasure).eq_or_lt with hz | hR
  · have zw : ν = ⟨0⟩ := dist_eq_zero.mp ((massRadius_eq_dist_zero _).symm.trans hz.symm)
    have corr (x : HKMeasure E) : radialCorrection D ν x = 0 := by
      rw [radialCorrection, ← hz, zero_div, zero_mul]
    simp only [corr, sub_zero]
    rw [zw, hkDistance_zero_right_sq, hkDistance_zero_right_sq, hkDistance_zero_right_sq]
    linarith only [prelim_eq_mass_measures hγ ht]
  exact positive_contact_comparison hγ ν hU ho hD hπ diam ⟨ht₀,ht₁⟩ h₀ h₁ hs hw hr hR

end CurvatureSign.HK

