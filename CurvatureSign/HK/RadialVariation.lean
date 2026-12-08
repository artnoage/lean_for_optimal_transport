module

public import CurvatureSign.HK.RadialCorrection
public import CurvatureSign.Metric.Spatial
import EVIPaper.Found.E.Scaling
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The outgoing radial chord and first variation of the HK mass radius

Radial homogeneity and the exact quadratic mass law make the two-parameter
angle quotient constant along the outward radial chord.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real Filter Topology MeasureTheory EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MeasurableSpace X]

/-- At time t in the unit interval the radius is multiplied by 1+t. -/
noncomputable def outwardRadial (x : HKMeasure X) (t : ℝ) : HKMeasure X :=
  x.scaleRadius (1+t).toNNReal

theorem outwardRadial_zero (x : HKMeasure X) : outwardRadial x 0 = x := by
  simp [outwardRadial]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]

private theorem outward_dist (x : HKMeasure X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (outwardRadial x s) (outwardRadial x t) = |t-s| * massRadius x.toFiniteMeasure := by
  rw [HKMeasure.dist_eq_hkDistance, outwardRadial, outwardRadial, hkDistance_scaleRadius_same,
    Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
  rw [show (1+s)-(1+t)=s-t by ring, abs_sub_comm]
  rfl

theorem outwardRadial_speed (x : HKMeasure X) :
    dist (outwardRadial x 0) (outwardRadial x 1) = massRadius x.toFiniteMeasure := by
  simpa only [sub_zero, abs_one, one_mul] using outward_dist x (s := 0) (t := 1) le_rfl zero_le_one

theorem outwardRadial_geodesic (x : HKMeasure X) : IsGeodesic (outwardRadial x) := by
  exact ⟨fun s hs t ht ↦ (outward_dist x hs.1 ht.1).trans (by rw [outwardRadial_speed])⟩

private theorem radius_sq_along {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    massRadius (γ t).toFiniteMeasure ^ 2 = massRadius (γ 0).toFiniteMeasure ^ 2 +
      t * (massRadius (γ 1).toFiniteMeasure ^ 2 - massRadius (γ 0).toFiniteMeasure ^ 2 -
        dist (γ 0) (γ 1)^2) + t^2 * dist (γ 0) (γ 1)^2 := by
  simp only [massRadius_sq, measureReal_def, HKMeasure.dist_eq_hkDistance]
  linarith only [prelim_eq_mass_measures hγ ht]

/-- The up-product with the outward radial chord equals half the initial
rate of change of the squared mass radius, including for a zero-length arm. -/
theorem upProd_outwardRadial {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ) :
    upProd γ (outwardRadial (γ 0)) = (massRadius (γ 1).toFiniteMeasure^2 -
      massRadius (γ 0).toFiniteMeasure^2 - dist (γ 0) (γ 1)^2)/2 := by
  unfold upProd
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_dbl_mem] with z hz
  obtain ⟨s,t⟩ := z
  obtain ⟨hs,ht⟩ := hz
  change s ∈ Ioc (0:ℝ) 1 at hs
  change t ∈ Ioc (0:ℝ) 1 at ht
  dsimp only at ⊢
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hmass := radius_sq_along hγ hs'
  have scale := hkDistance_sq_scaleRadius (γ s) (γ 0) 1 (1+t).toNNReal
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, one_pow, one_mul,
    Real.coe_toNNReal _ (by linarith [ht.1] : 0 ≤ 1+t)] at scale
  change dist (γ s) (outwardRadial (γ 0) t)^2 = (1+t)*dist (γ s) (γ 0)^2 +
    (1-(1+t))*(γ s).toFiniteMeasure.toMeasure.real univ +
    ((1+t)^2-(1+t))*(γ 0).toFiniteMeasure.toMeasure.real univ at scale
  rw [← massRadius_sq, ← massRadius_sq, dist_comm (γ s) (γ 0), hγ.dist_zero_left hs', hmass] at scale
  unfold Theta
  simp only [hγ.dist_zero_left hs', outward_dist _ (s := 0) le_rfl ht.1.le, sub_zero, abs_of_pos ht.1, scale]
  field_simp [hs.1.ne', ht.1.ne']
  ring

/-- At positive initial mass the derivative of the radius equals the
radial up-product divided by the initial radius. -/
theorem massRadius_hasDerivWithinAt_pos {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ)
    (hr : 0 < massRadius (γ 0).toFiniteMeasure) :
    HasDerivWithinAt (fun t ↦ massRadius (γ t).toFiniteMeasure)
      (upProd γ (outwardRadial (γ 0)) / massRadius (γ 0).toFiniteMeasure) (Ioi 0) 0 := by
  let r := massRadius (γ 0).toFiniteMeasure
  let b := massRadius (γ 1).toFiniteMeasure^2-r^2-dist (γ 0) (γ 1)^2
  let l := dist (γ 0) (γ 1)^2
  let q := fun t : ℝ ↦ r^2+t*b+t^2*l
  have q₀ : q 0 = r^2 := by simp [q]
  have dq : HasDerivAt q b 0 := by
    simpa [q, Pi.add_def] using (((hasDerivAt_const (0:ℝ) (r^2)).add ((hasDerivAt_id (0:ℝ)).mul_const b)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).mul_const l))
  have dh := (dq.sqrt (q₀ ▸ pow_ne_zero 2 hr.ne')).hasDerivWithinAt (s := Ioi 0)
  rw [q₀, sqrt_sq hr.le] at dh
  rw [upProd_outwardRadial hγ]
  change HasDerivWithinAt _ (b/2/r) _ _
  rw [div_div]
  apply dh.congr_of_eventuallyEq
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have h : massRadius (γ t).toFiniteMeasure^2 = q t := radius_sq_along hγ ⟨ht.1.le,ht.2⟩
    rw [← h, sqrt_sq (massRadius_nonneg _)]
  · change r = √(q 0)
    rw [q₀, sqrt_sq (show 0 ≤ r from hr.le)]

/-- From zero mass the right derivative of the radius is the speed. -/
theorem massRadius_hasDerivWithinAt_zero {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ)
    (hz : massRadius (γ 0).toFiniteMeasure = 0) :
    HasDerivWithinAt (fun t ↦ massRadius (γ t).toFiniteMeasure) (dist (γ 0) (γ 1)) (Ioi 0) 0 := by
  have z : γ 0 = (⟨0⟩ : HKMeasure X) := dist_eq_zero.mp ((massRadius_eq_dist_zero _).symm.trans hz)
  have dh : HasDerivAt (fun t : ℝ ↦ t * dist (γ 0) (γ 1)) (dist (γ 0) (γ 1)) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (dist (γ 0) (γ 1))
  apply dh.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [massRadius_eq_dist_zero, ← z, dist_comm, hγ.dist_zero_left ⟨ht.1.le,ht.2⟩]
  · simpa only [zero_mul] using hz

end CurvatureSign.HK

