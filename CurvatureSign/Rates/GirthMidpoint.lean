module

public import CurvatureSign.Rates.GirthProjection
public import CurvatureSign.Rates.GirthDefect
public import EVIPaper.Found.G.PhysicalChordGeodesic

/-!
# Midpoint tests for the ordinary squared-distance defect

The two transverse lengths at a positive cone midpoint agree, including
nonradial chords with unequal angular distances on the two sides. A
midpoint at the apex always satisfies the observer concavity test.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows GraphCone EVIPaper.PhysicalCone

variable {X : Type*} [MetricSpace X]

/-- The quadratic interpolation upper bound implies a nonpositive upper
Dini defect, even when the ordinary right derivative is unavailable. -/
theorem ordinaryDefect_nonpos_of_chord {a : X} {γ : ℝ → X}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Fsq a (γ t) ≤
      (1-t)*Fsq a (γ 0) + t*Fsq a (γ 1) - t*(1-t)*dist (γ 0) (γ 1)^2/2) :
    ordinaryDefect a γ ≤ 0 := by
  rw [ordinaryDefect, EReal.sub_nonpos]
  apply upperRightDini_le
  intro ε hε
  let d := dist (γ 0) (γ 1)
  have hc : ContinuousAt (fun t : ℝ ↦ t*d^2/2) 0 := by fun_prop
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t*d^2/2 < ε :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt tendsto_const_nhds (by simpa)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hsmall] with t ht htε
  simp only [zero_add, div_le_iff₀ ht.1]
  change _ ≤ (_ - _ - d^2/2 + ε)*t
  have hq := h t ⟨ht.1.le, ht.2⟩
  dsimp only [d] at htε ⊢
  linarith only [hq, mul_lt_mul_of_pos_right htε ht.1]

namespace GraphCone

variable {Γ : Type*} [MetricSpace Γ]

private theorem half_in_unit : (1/2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num

/-- At a positive midpoint the signed radial coordinates balance and the
two unsigned transverse coordinates agree. -/
theorem midpoint_frame (q : Γ × Ioi (0 : ℝ)) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) (hm : γ (1/2) = positive q) :
    radialCoord q.1 (γ 0) + radialCoord q.1 (γ 1) = 2*q.2 ∧
      normalCoord q.1 (γ 0) = normalCoord q.1 (γ 1) := by
  have hr := radialCoord_midpoint q hγ zero_mem_unit one_mem_unit (by simpa using hm)
  refine ⟨hr, (sq_eq_sq₀ (normalCoord_nonneg _ _) (normalCoord_nonneg _ _)).mp ?_⟩
  have hx := hγ.dist_zero_left half_in_unit
  have hy := hγ.dist_one_right half_in_unit
  rw [hm, dist_comm (γ 0)] at hx
  rw [hm] at hy
  have he : dist (positive q) (γ 0) = dist (positive q) (γ 1) := by linarith only [hx, hy]
  have hsq := congrArg (fun x : ℝ ↦ x^2) he
  simp only [speed_sq_frame] at hsq
  rw [show radialCoord q.1 (γ 0) - q.2 = -(radialCoord q.1 (γ 1) - q.2) by linarith only [hr],
    neg_sq] at hsq
  linarith only [hsq]

/-- The two truncated angles from an apical chord midpoint to an observer
give a nonpositive sum of radial projections. -/
theorem radialCoord_apex_midpoint (c : Γ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) (hm : γ (1/2) = apex) :
    radialCoord c (γ 0) + radialCoord c (γ 1) ≤ 0 := by
  have hx := hγ.dist_zero_left half_in_unit
  have hy := hγ.dist_one_right half_in_unit
  rw [hm, dist_apex_right] at hx
  rw [hm, dist_apex_left] at hy
  have hr : radius (γ 0) = radius (γ 1) := by linarith only [hx, hy]
  rcases (radius_nonneg (γ 1)).eq_or_lt with hz | hp
  · simp only [radialCoord, hr, ← hz, zero_mul, add_zero, le_refl]
  let u := baseWithDefault c (γ 0)
  let v := baseWithDefault c (γ 1)
  let θ := min (dist u v) π
  have hdist : dist (γ 0) (γ 1) = 2 * radius (γ 1) := by linarith only [hx, hr]
  have hf := dist_sq_baseWithDefault c (γ 0) (γ 1)
  change _ = _ + _ - 2*_*_*cos θ at hf
  rw [hdist, hr] at hf
  have hprod : (2 * radius (γ 1)^2) * (cos θ + 1) = 0 := by linear_combination hf
  have hcos : cos θ = cos π := by
    rw [cos_pi]
    linarith only [(mul_eq_zero.mp hprod).resolve_left (by positivity)]
  have hθ : θ = π := injOn_cos ⟨le_min dist_nonneg pi_pos.le, min_le_right _ _⟩
    ⟨pi_pos.le, le_rfl⟩ hcos
  have htri := truncated_angle_triangle u c v
  rw [show min (dist u v) π = π from hθ, dist_comm u c] at htri
  change π ≤ rayAngle c (γ 0) + rayAngle c (γ 1) at htri
  have h := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (rayAngle_mem c (γ 1)).2)
    (rayAngle_mem c (γ 0)).2 (show π-rayAngle c (γ 1) ≤ rayAngle c (γ 0) by linarith only [htri])
  rw [cos_pi_sub] at h
  unfold radialCoord
  rw [hr, ← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [h])

/-- From a point at angular distance at least π, the radial projection
has an upper support equal to minus the radial coordinate of the centre. -/
theorem radialCoord_upper_saturated {c z : Γ} (h : π ≤ dist c z) (p : PhysicalCone Γ) :
    radialCoord c p ≤ -radialCoord z p := by
  rcases p with ⟨_ | ⟨u, r⟩⟩
  · simp [radialCoord, radius]
  change (r : ℝ)*cos (min (dist c u) π) ≤ -((r : ℝ)*cos (min (dist z u) π))
  have htri := truncated_angle_triangle c u z
  rw [min_eq_right h, dist_comm u z] at htri
  have hc := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr (min_le_right (dist z u) π))
    (min_le_right (dist c u) π) (by linarith only [htri] : π-min (dist z u) π ≤ min (dist c u) π)
  rw [cos_pi_sub] at hc
  simpa only [mul_neg] using mul_le_mul_of_nonneg_left hc r.2.le

private theorem radialCoord_of_abs_profile (c z : Γ) (p : Γ × Ioi (0 : ℝ))
    (hδ : dist z p.1 < π) (hπ : dist c p.1 < π)
    (he : |dist c p.1 - dist c z| = dist z p.1) :
    radialCoord c (positive p) = cos (dist c z) * radialCoord z (positive p) +
      (if dist c p.1 < dist c z then 1 else -1) * sin (dist c z) * normalCoord z (positive p) := by
  change (p.2 : ℝ)*cos (min (dist c p.1) π) = cos (dist c z) *
    (p.2*cos (min (dist z p.1) π)) + _ * sin (dist c z) * (p.2*sin (min (dist z p.1) π))
  rw [min_eq_left hπ.le, min_eq_left hδ.le]
  by_cases h : dist c p.1 < dist c z
  · simp only [ite_eq_left h, one_mul]
    rw [abs_of_neg (sub_neg.mpr h)] at he
    rw [show dist c p.1 = dist c z - dist z p.1 by linarith only [he], cos_sub]
    ring
  · simp only [ite_eq_right h, neg_one_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))] at he
    rw [show dist c p.1 = dist c z + dist z p.1 by linarith only [he], cos_add]
    ring

/-- In the unsaturated part of the link, a violated radial midpoint test
with the local graph distance profiles forces strict descent on both sides.
The planar chord law gives the distance between the two arm points. -/
theorem opposite_descents_of_midpoint (c : Γ) {z p q : Γ × Ioi (0 : ℝ)}
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ (positive p) (positive q))
    (hm : γ (1/2) = positive z) (hL : dist c z.1 < π)
    (hδp : dist z.1 p.1 < π/2) (hδq : dist z.1 q.1 < π/2)
    (hp : dist c p.1 < π) (hq : dist c q.1 < π)
    (ep : |dist c p.1 - dist c z.1| = dist z.1 p.1)
    (eq : |dist c q.1 - dist c z.1| = dist z.1 q.1)
    (hbad : 2*radialCoord c (positive z) < radialCoord c (positive p) + radialCoord c (positive q)) :
    OppositeDescents c z.1 p.1 q.1 := by
  obtain ⟨hr, hn⟩ := midpoint_frame z hγ.1 hm
  rw [hγ.2.1, hγ.2.2] at hr hn
  have hπ : π/2 < π := by linarith only [pi_pos]
  have ha := radialCoord_of_abs_profile c z.1 p (hδp.trans hπ) hp ep
  have hb := radialCoord_of_abs_profile c z.1 q (hδq.trans hπ) hq eq
  rw [← hn] at hb
  have hr' := congrArg (cos (dist c z.1) * ·) hr
  have hs := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (dist_nonneg (x := c) (y := z.1)) hL.le)
    (normalCoord_nonneg z.1 (positive p))
  change 2*((z.2 : ℝ)*cos (min (dist c z.1) π)) < _ at hbad
  rw [min_eq_left hL.le] at hbad
  have both : dist c p.1 < dist c z.1 ∧ dist c q.1 < dist c z.1 := by
    by_cases hl : dist c p.1 < dist c z.1 <;> by_cases ht : dist c q.1 < dist c z.1
    · exact ⟨hl, ht⟩
    all_goals
      simp [hl] at ha
      simp [ht] at hb
      exfalso
      linarith only [hbad, ha, hb, hr', hs]
  rw [abs_of_neg (sub_neg.mpr both.1), dist_comm z.1 p.1] at ep
  rw [abs_of_neg (sub_neg.mpr both.2), dist_comm z.1 q.1] at eq
  refine ⟨by linarith only [ep, both.1], by linarith only [eq, both.2], by linarith only [ep],
    by linarith only [eq], ?_⟩
  have hθ : dist p.1 q.1 < π := by
    linarith only [dist_triangle_left p.1 q.1 z.1, hδp, hδq]
  obtain ⟨_, _, hleft, hright⟩ := geodesic_centeredChord_distances c hγ.1
    (hγ.2.1 ▸ p.2.2) (hγ.2.2 ▸ q.2.2) (by rwa [hγ.2.1, hγ.2.2]) half_in_unit
  simp only [hγ.2.1, hγ.2.2, hm] at hleft hright
  change dist p.1 z.1 = _ at hleft
  change dist z.1 q.1 = dist p.1 q.1 - _ at hright
  rw [dist_comm q.1 z.1]
  linarith only [hleft, hright]

end GraphCone
end CurvatureSign
