module

public import CurvatureSign.HK.PhysicalComparison
public import EVIPaper.Found.G.TwoRadiusCost

/-!
# The particle comparison at apex endpoints

A geodesic starting at the physical apex is the radial scaling of its endpoint.
Its squared distance to a fixed observer has exactly the quadratic speed term.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone

variable {X : Type*} [MetricSpace X] {γ : ℝ → PhysicalCone X}

private theorem from_apex (hγ : IsGeodesic γ) (hz : γ 0 = apex)
    {t : ℝ} (ht : t ∈ Icc 0 1) : γ t = scale t (γ 1) := by
  have hr := hγ.dist_zero_left ht
  have hd := hγ.dist_one_right ht
  rw [hz, dist_apex_left, dist_apex_left] at hr
  rw [hz, dist_apex_left] at hd
  have h := costSq_scale_two 1 t.toNNReal (γ t) (γ 1)
  simp only [NNReal.coe_one, Real.coe_toNNReal _ ht.1, scale_one, ← PhysicalCone.dist_sq, hr, hd] at h
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h]))

private theorem cost_from_apex (hγ : IsGeodesic γ) (hz : γ 0 = apex) (w : PhysicalCone X)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t)*dist (γ 0) w^2 + t*dist (γ 1) w^2 =
      dist (γ t) w^2 + t*(1-t)*dist (γ 0) (γ 1)^2 +
      2*radius w*((1-t)*radius (γ 0)+t*radius (γ 1)-radius (γ t)) := by
  have h := costSq_scale_two t.toNNReal 1 (γ 1) w
  simp only [NNReal.coe_one, Real.coe_toNNReal _ ht.1, scale_one, ← PhysicalCone.dist_sq] at h
  rw [from_apex hγ hz ht, hz, radius_scale ht.1, radius_apex, dist_apex_left, dist_apex_left]
  linarith only [h]

/-- Every prescribed Euclidean cone particle chord satisfies the compensated
three-time inequality. The distance assumptions only concern points whose two
endpoint radii are positive. -/
theorem physical_observer_interpolation_all {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : E) (w : PhysicalCone E) {γ : ℝ → PhysicalCone E} (hγ : IsGeodesic γ)
    (hshort : 0 < radius (γ 0) → 0 < radius (γ 1) →
      dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < π ∧
      dist (baseWithDefault o (γ 0)) (baseWithDefault o w) ≤ π/2 ∧
      dist (baseWithDefault o (γ 1)) (baseWithDefault o w) ≤ π/2)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (1-t)*dist (γ 0) w^2 + t*dist (γ 1) w^2 ≤
      dist (γ t) w^2 + t*(1-t)*dist (γ 0) (γ 1)^2 +
      2*radius w*((1-t)*radius (γ 0)+t*radius (γ 1)-radius (γ t)) := by
  rcases (radius_nonneg (γ 0)).eq_or_lt with hz | hp
  · exact (cost_from_apex hγ ((radius_eq_zero_iff _).mp hz.symm) w ht).le
  rcases (radius_nonneg (γ 1)).eq_or_lt with hz | hp'
  · have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have rev := cost_from_apex hγ.reverse (by simpa using (radius_eq_zero_iff _).mp hz.symm) w hs
    simp only [sub_zero, sub_self, sub_sub_cancel, dist_comm (γ 1) (γ 0)] at rev
    linarith only [rev]
  obtain ⟨hθ,h₀,h₁⟩ := hshort hp hp'
  exact physical_observer_interpolation o w hγ hp hp' hθ h₀ h₁ ht

end CurvatureSign.HK

