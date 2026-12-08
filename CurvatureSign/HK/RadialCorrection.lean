module

public import CurvatureSign.HK.ObserverDensity
public import EVIPaper.Sec2.MeasureGeometry

/-!
# Convexity of the Hellinger–Kantorovich mass radius

The exact quadratic mass law and the distance bound for the difference of the
endpoint radii prove convexity along every prescribed HK geodesic.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.Sec2

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

theorem massRadius_eq_dist_zero (μ : HKMeasure X) :
    massRadius μ.toFiniteMeasure = dist μ (⟨0⟩ : HKMeasure X) := (hkDistance_zero_right μ).symm

theorem massRadius_lipschitz :
    LipschitzWith 1 (fun μ : HKMeasure X ↦ massRadius μ.toFiniteMeasure) := by
  refine LipschitzWith.of_dist_le_mul fun μ ν ↦ ?_
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, massRadius, measureReal_def,
    HKMeasure.dist_eq_hkDistance] using abs_sqrt_mass_sub_le_hkDistance μ ν

/-- Along a given HK geodesic at interior time, zero mass forces both endpoint
masses to vanish. -/
theorem endpoints_of_zero_interior_mass {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hz : massRadius (γ t).toFiniteMeasure = 0) :
    γ 0 = (⟨0⟩ : HKMeasure X) ∧ γ 1 = (⟨0⟩ : HKMeasure X) := by
  let r := fun t ↦ massRadius (γ t).toFiniteMeasure
  have H := prelim_eq_mass_measures hγ (Ioo_subset_Icc_self ht)
  have he : r t^2 = (1-t)*r 0^2 + t*r 1^2 - t*(1-t)*hkDistance (γ 0) (γ 1)^2 := by
    simpa only [r, massRadius_sq, measureReal_def] using H
  have hu : hkDistance (γ 0) (γ 1)^2 ≤ r 0^2+r 1^2 := by
    simpa only [r, massRadius_sq, measureReal_def] using hkDistance_sq_le_mass_add (γ 0) (γ 1)
  have hb : ((1-t)*r 0)^2 + (t*r 1)^2 ≤ r t^2 := by
    linarith only [he, mul_le_mul_of_nonneg_left hu (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]
  have z : r t = 0 := hz
  rw [z, zero_pow (by decide : 2 ≠ 0)] at hb
  have z₀ : (1-t)*r 0 = 0 := by nlinarith only [hb, sq_nonneg (t*r 1), sq_nonneg ((1-t)*r 0)]
  have z₁ : t*r 1 = 0 := by nlinarith only [hb, sq_nonneg (t*r 1), sq_nonneg ((1-t)*r 0)]
  exact ⟨dist_eq_zero.mp ((massRadius_eq_dist_zero _).symm.trans
      ((mul_eq_zero.mp z₀).resolve_left (sub_pos.mpr ht.2).ne')),
    dist_eq_zero.mp ((massRadius_eq_dist_zero _).symm.trans ((mul_eq_zero.mp z₁).resolve_left ht.1.ne'))⟩

/-- The nonnegative square root of the total mass is convex along every HK geodesic. -/
theorem massRadius_geodesic_convex {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    massRadius (γ t).toFiniteMeasure ≤ (1-t)*massRadius (γ 0).toFiniteMeasure +
      t*massRadius (γ 1).toFiniteMeasure := by
  let r := fun t ↦ massRadius (γ t).toFiniteMeasure
  have H := prelim_eq_mass_measures hγ ht
  change (γ t).toFiniteMeasure.toMeasure.real univ = _ at H
  rw [← massRadius_sq] at H
  have eqn : r t^2 = (1-t)*r 0^2 + t*r 1^2 - t*(1-t)*hkDistance (γ 0) (γ 1)^2 := by
    simpa only [r, massRadius_sq, measureReal_def] using H
  have hd : (r 0 - r 1)^2 ≤ hkDistance (γ 0) (γ 1)^2 := sqrt_mass_sub_sq_le_hkDistance_sq _ _
  have hn := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  apply (sq_le_sq₀ (massRadius_nonneg _) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (massRadius_nonneg _)) (mul_nonneg ht.1 (massRadius_nonneg _)))).mp
  change r t^2 ≤ ((1-t)*r 0+t*r 1)^2
  linarith only [eqn, mul_le_mul_of_nonneg_left hd hn]

/-- The radial correction in Proposition p:hk. -/
noncomputable def radialCorrection (D : ℝ) (ν μ : HKMeasure X) : ℝ :=
  (massRadius ν.toFiniteMeasure / cos D^2) * massRadius μ.toFiniteMeasure

theorem radialCorrection_lipschitz (D : ℝ) (ν : HKMeasure X) :
    LipschitzWith ⟨massRadius ν.toFiniteMeasure / cos D^2,
      div_nonneg (massRadius_nonneg _) (sq_nonneg _)⟩ (radialCorrection D ν) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h := massRadius_lipschitz.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
  rw [Real.dist_eq, radialCorrection, radialCorrection, ← mul_sub, abs_mul,
    abs_of_nonneg (div_nonneg (massRadius_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (massRadius_nonneg _) (sq_nonneg _))

theorem radialCorrection_geodesic_convex (D : ℝ) (ν : HKMeasure X) {γ : ℝ → HKMeasure X}
    (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    radialCorrection D ν (γ t) ≤ (1-t)*radialCorrection D ν (γ 0) + t*radialCorrection D ν (γ 1) := by
  have h := mul_le_mul_of_nonneg_left (massRadius_geodesic_convex hγ ht)
    (div_nonneg (massRadius_nonneg ν.toFiniteMeasure) (sq_nonneg (cos D)))
  unfold radialCorrection
  linarith only [h]

end CurvatureSign.HK

