module

public import CurvatureSign.HK.PolarProjection
public import EVIPaper.Found.G.PhysicalConeRadialLaw
public import EVIPaper.Found.G.PhysicalChordGeodesic

/-!
# Three-time comparison for a Euclidean cone particle

The squared-radius law extracts the squared speed. Convexity of the compensated
cosine projection bounds the remaining interpolation error by the observer
radius times the interpolation error of the particle radius.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

/-- The physical radius is convex along every geodesic, allowing apex endpoints. -/
theorem physical_radius_convex {X : Type*} [MetricSpace X] {γ : ℝ → PhysicalCone X}
    (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    radius (γ t) ≤ (1-t)*radius (γ 0)+t*radius (γ 1) := by
  have hd := abs_dist_sub_le (γ 0) (γ 1) apex
  simp only [dist_apex_right] at hd
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  have hw := mul_le_mul_of_nonneg_left hs (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  apply (sq_le_sq₀ (radius_nonneg _) (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (radius_nonneg _)) (mul_nonneg ht.1 (radius_nonneg _)))).mp
  linarith only [radius_sq_on_segment hγ ht, hw]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : ℝ → PhysicalCone E}

private theorem base_observer_distance (o q : E) (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < π)
    (h₀ : dist (baseWithDefault o (γ 0)) q ≤ π/2) (h₁ : dist (baseWithDefault o (γ 1)) q ≤ π/2)
    {t : ℝ} (ht : t ∈ Icc 0 1) : dist (baseWithDefault o (γ t)) q ≤ π/2 :=
  (convex_closedBall q (π/2)).segment_subset (Metric.mem_closedBall.mpr h₀)
    (Metric.mem_closedBall.mpr h₁) (geodesic_centeredChord_base_mem_segment o hγ hr₀ hr₁ hθ ht)

/-- The compensated observer projection s(1+cos d(p,q)) is convex on every
short positive-endpoint cone chord with both bases in the observer's π/2-ball. -/
theorem physical_projection_convex (o q : E) (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < π)
    (h₀ : dist (baseWithDefault o (γ 0)) q ≤ π/2) (h₁ : dist (baseWithDefault o (γ 1)) q ≤ π/2) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ radius (γ t)*(1+cos (dist (baseWithDefault o (γ t)) q))) := by
  let x₀ := baseWithDefault o (γ 0)
  let x₁ := baseWithDefault o (γ 1)
  let θ := dist x₀ x₁
  let e := θ⁻¹ • (x₁-x₀)
  let b := x₀ + (θ/2) • e - q
  let z₀ := polar (-(θ/2)) (radius (γ 0))
  let z₁ := polar (θ/2) (radius (γ 1))
  have he : e = 0 ∨ ‖e‖ = 1 := by
    by_cases hz : θ = 0
    · exact Or.inl (by simp [e, hz])
    · right
      have hnorm : ‖x₁-x₀‖ = θ := (dist_eq_norm _ _).symm.trans (dist_comm _ _)
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (dist_nonneg : 0 ≤ θ)),
        hnorm, inv_mul_cancel₀ hz]
  have coords (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < (seg z₀ z₁ t).re ∧
      radius (γ t) = ‖seg z₀ z₁ t‖ ∧
      dist (baseWithDefault o (γ t)) q = ‖b+(seg z₀ z₁ t).arg • e‖ := by
    obtain ⟨hre, hr, hx⟩ := geodesic_centeredChord_coordinates o hγ hr₀ hr₁ hθ ht
    change baseWithDefault o (γ t) = x₀ + ((seg z₀ z₁ t).arg+θ/2) • e at hx
    refine ⟨hre, hr, ?_⟩
    rw [dist_eq_norm, hx, add_smul]
    dsimp only [b]
    congr 1
    abel
  apply (affine_chord_projection_convex z₀ z₁ b e he (fun t ht ↦ (coords t ht).1) (by
    intro t ht
    rw [← (coords t ht).2.2]
    exact base_observer_distance o q hγ hr₀ hr₁ hθ h₀ h₁ ht)).congr
  intro t ht
  simp only [(coords t ht).2.1, (coords t ht).2.2]

/-- At three times on a positive-endpoint physical geodesic the squared observer
cost has the usual speed error and twice the observer-weighted radial error. -/
theorem physical_observer_interpolation (o : E) (w : PhysicalCone E) (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < π)
    (h₀ : dist (baseWithDefault o (γ 0)) (baseWithDefault o w) ≤ π/2)
    (h₁ : dist (baseWithDefault o (γ 1)) (baseWithDefault o w) ≤ π/2)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t)*dist (γ 0) w^2 + t*dist (γ 1) w^2 ≤
      dist (γ t) w^2 + t*(1-t)*dist (γ 0) (γ 1)^2 +
      2*radius w*((1-t)*radius (γ 0)+t*radius (γ 1)-radius (γ t)) := by
  let q := baseWithDefault o w
  have proj := (physical_projection_convex o q hγ hr₀ hr₁ hθ h₀ h₁).2 zero_mem_unit one_mem_unit
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1-t+t=1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at proj
  have cost (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : dist (γ s) w^2 =
      radius (γ s)^2 + radius w^2 - 2*radius (γ s)*radius w*cos (dist (baseWithDefault o (γ s)) q) := by
    rw [dist_sq_baseWithDefault o]
    have h := base_observer_distance o q hγ hr₀ hr₁ hθ h₀ h₁ hs
    rw [min_eq_left (show dist (baseWithDefault o (γ s)) q ≤ π by linarith [pi_pos])]
  rw [cost 0 zero_mem_unit, cost 1 one_mem_unit, cost t ht]
  linarith only [mul_le_mul_of_nonneg_left proj (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_nonneg w)),
    radius_sq_on_segment hγ ht]

end CurvatureSign.HK

