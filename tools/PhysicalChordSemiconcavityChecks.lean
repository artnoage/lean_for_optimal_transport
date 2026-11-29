/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.PhysicalChordSemiconcavity
import EVIPaper.Found.E.AngularCutoff
import Mathlib.Tactic

/-! codex. Boundary regressions for physical-cone chord semiconcavity: the apex
observer, coincident base points, a zero angular ball, and observer angles beyond π/2. -/

namespace PhysicalChordSemiconcavityChecks

open EVIPaper PhysicalCone Set

/-- A nonconstant chord with one fixed base and radii ranging from one to two. -/
noncomputable def radialChord (t : ℝ) : PhysicalCone ℝ := scale (1 + t) (unitLift 0)

theorem radialChord_isGeodesic : Sec2.IsGeodesic radialChord := by
  refine ⟨fun s hs t ht ↦ ?_⟩
  have hs' : 0 ≤ 1 + s := by linarith [hs.1]
  have ht' : 0 ≤ 1 + t := by linarith [ht.1]
  simp only [radialChord]
  rw [dist_scale_same_point hs' ht', dist_scale_same_point (by norm_num) (by norm_num)]
  simp [show 1 + s - (1 + t) = s - t by ring, abs_sub_comm s t]

private theorem radialChord_endpoints :
    radius (radialChord 0) = 1 ∧ radius (radialChord 1) = 2 ∧
      dist (radialChord 0) (radialChord 1) = 1 ∧
      baseWithDefault 0 (radialChord 0) = 0 ∧ baseWithDefault 0 (radialChord 1) = 0 := by
  have hdist : dist (radialChord 0) (radialChord 1) = 1 := by
    rw [radialChord, radialChord, dist_scale_same_point (by norm_num) (by norm_num)]
    norm_num
  exact ⟨by norm_num [radialChord, radius_scale], by norm_num [radialChord, radius_scale],
    hdist, by norm_num [radialChord, unitLift, scale_positive, baseWithDefault, positive],
    by norm_num [radialChord, unitLift, scale, baseWithDefault, positive]⟩

/-- The apex-observer correction with `M = 0` is exactly affine, even for a
nonconstant radial chord. The closed ball of base points can have radius zero. -/
theorem radial_apex_corrected_value {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (radialChord t) apex ^ 2 / 2 - (1 / 2 : ℝ) * t ^ 2 = t + 1 / 2 := by
  rw [dist_apex_right, radialChord, radius_scale (by linarith [ht.1])]
  simp only [radius_unitLift, mul_one]
  ring

/-- The released theorem accepts both `M = 0` and `D = 0` for a nonconstant chord. -/
theorem apex_observer_zero_ball :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ dist (radialChord t) apex ^ 2 / 2 - (1 / 2 : ℝ) * t ^ 2) := by
  rcases radialChord_endpoints with ⟨hr₀, hr₁, hd, hb₀, hb₁⟩
  have h := concaveOn_half_dist_sq_geodesic (m := 1) (M := 0) (D := 0)
    (0 : ℝ) radialChord_isGeodesic apex (by norm_num) Real.pi_div_two_pos
    (by simp [hr₀]) (by simp [hr₁]) (by simp)
    (by simp [hb₀]) (by simp [hb₁])
    (by change (0 : ℝ) ∈ Metric.closedBall 0 0; simp)
  simpa only [mul_zero, zero_div, add_zero, hd, one_pow, mul_one] using h

/-- Coincident base points also allow a positive observer and exactly zero ball radius. -/
theorem unit_observer_zero_ball :
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ dist (radialChord t) (unitLift 0) ^ 2 / 2 - (3 / 2 : ℝ) * t ^ 2) := by
  rcases radialChord_endpoints with ⟨hr₀, hr₁, hd, hb₀, hb₁⟩
  have h := concaveOn_half_dist_sq_geodesic (m := 1) (M := 1) (D := 0)
    (0 : ℝ) radialChord_isGeodesic (unitLift 0) (by norm_num) Real.pi_div_two_pos
    (by simp [hr₀]) (by simp [hr₁]) (by simp)
    (by simp [hb₀]) (by simp [hb₁])
    (by change (0 : ℝ) ∈ Metric.closedBall 0 0; simp)
  norm_num [hd] at h
  exact h

/-- Both bases lie in the ball of radius π/3, although their separation exceeds π/2.
The physical squared distance is three, while the half-cut squared cost is only two. -/
theorem beyond_half_angle_observer :
    let p := unitLift (-Real.pi / 3)
    let z := unitLift (Real.pi / 3)
    Real.pi / 3 < Real.pi / 2 ∧
      (-Real.pi / 3 : ℝ) ∈ Metric.closedBall 0 (Real.pi / 3) ∧
      (Real.pi / 3 : ℝ) ∈ Metric.closedBall 0 (Real.pi / 3) ∧
      Real.pi / 2 < dist (-Real.pi / 3 : ℝ) (Real.pi / 3) ∧
      dist p z ^ 2 = 3 ∧ halfCostSq p z = 2 := by
  intro p z
  have hd : dist (-Real.pi / 3 : ℝ) (Real.pi / 3) = 2 * Real.pi / 3 := by
    rw [Real.dist_eq, abs_of_neg (by linarith [Real.pi_pos] : -Real.pi / 3 - Real.pi / 3 < 0)]
    ring
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hp : costSq p z = 3 := by
    change 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 *
      Real.cos (min (dist (-Real.pi / 3 : ℝ) (Real.pi / 3)) Real.pi) = 3
    rw [hd, min_eq_left (by linarith [Real.pi_pos]), hc]
    norm_num
  refine ⟨by linarith [Real.pi_pos], ?_, ?_, by rw [hd]; linarith [Real.pi_pos], ?_, ?_⟩
  · simp [Metric.mem_closedBall]
  · simp [Metric.mem_closedBall]
  · exact (PhysicalCone.dist_sq p z).trans hp
  · norm_num [halfCostSq, hp, p, z]

#print axioms radialChord_isGeodesic
#print axioms radial_apex_corrected_value
#print axioms apex_observer_zero_ball
#print axioms unit_observer_zero_ball
#print axioms beyond_half_angle_observer

end PhysicalChordSemiconcavityChecks
