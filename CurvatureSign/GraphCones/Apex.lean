module

public import CurvatureSign.GraphCones.Lipschitz
public import CurvatureSign.Metric.Spatial

/-!
# Radial chords and the angle inequality at the apex

Equality in the radial distance bound forces equality of the two positive directions.
Hence every geodesic leaving the apex is radial, including in links of diameter greater
than π. The incoming correction pays each observer pairing separately.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

private theorem same_direction_of_radial_dist {u v : Γ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : dist (rayPoint u r) (rayPoint v s) = s - r) : u = v := by
  have h := dist_sq_rayPoint u v hr.le hs.le
  rw [hd] at h
  have hn : (2 * r * s) * (1 - cos (min π (dist u v))) = 0 := by linarith only [h]
  have hcos : cos (min π (dist u v)) = cos 0 := by
    rw [cos_zero]
    linarith only [(mul_eq_zero.mp hn).resolve_left (by positivity)]
  have he := injOn_cos (show min π (dist u v) ∈ Icc 0 π from
    ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩) (show (0 : ℝ) ∈ Icc 0 π from
    ⟨le_rfl, pi_pos.le⟩) hcos
  by_contra huv
  exact (lt_min pi_pos (dist_pos.mpr huv)).ne' he

/-- Every ambient geodesic with an apical endpoint is the unique radial segment. -/
theorem geodesic_from_apex {γ : ℝ → PhysicalCone Γ} {p : PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ apex p) {t : ℝ} (ht : t ∈ Icc 0 1) : γ t = scale t p := by
  have hr := hγ.1.dist_zero_left ht
  have hd := hγ.1.dist_one_right ht
  rw [hγ.2.1, hγ.2.2, dist_apex_left, dist_apex_left] at hr
  rw [hγ.2.1, hγ.2.2, dist_apex_left] at hd
  by_cases hz : radius (γ t) = 0
  · rw [(radius_eq_zero_iff _).1 hz]
    apply ((radius_eq_zero_iff _).1 ?_).symm
    rwa [radius_scale ht.1, ← hr]
  have hpos := lt_of_le_of_ne (radius_nonneg (γ t)) (Ne.symm hz)
  rcases p with ⟨a | q⟩
  · cases a
    change radius (γ t) = t * 0 at hr
    exact (hz (by simpa using hr)).elim
  let u := q.1
  let R : ℝ := q.2
  have hR : 0 < R := q.2.2
  have hp : rayPoint u R = positive q := by
    exact rayPoint_coords u (positive q)
  let v := baseWithDefault u (γ t)
  have hsame : dist (rayPoint v (radius (γ t))) (rayPoint u R) = R - radius (γ t) := by
    rw [show rayPoint v (radius (γ t)) = γ t from rayPoint_coords _ _, hp]
    change dist (γ t) (positive q) = (1 - t) * R at hd
    change radius (γ t) = t * R at hr
    linarith only [hd, hr]
  have hv := same_direction_of_radial_dist hpos hR hsame
  calc γ t = rayPoint v (radius (γ t)) := (rayPoint_coords u _).symm
    _ = rayPoint u (t * R) := by rw [hv, hr]; rfl
    _ = scale t (positive q) := by rw [← hp, rayPoint, rayPoint, scale_mul ht.1 hR.le]

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

theorem correction_scale {t : ℝ} (ht : 0 ≤ t) (p : PhysicalCone Γ) :
    G.correction (scale t p) = t * G.correction p := by
  rcases p with ⟨a | q⟩
  · cases a
    change G.correction (scale t apex) = t * 0
    rw [scale_apex, mul_zero]
    rfl
  · change G.correction (scale t (positive q)) = t * G.correction (positive q)
    rw [← rayPoint_coords q.1 (positive q)]
    change G.correction (scale t (rayPoint q.1 q.2)) = t * G.correction (rayPoint q.1 q.2)
    rw [show scale t (rayPoint q.1 q.2) = rayPoint q.1 (t * q.2) from
      scale_mul ht q.2.2.le _, G.correction_rayPoint _ (mul_nonneg ht q.2.2.le),
      G.correction_rayPoint _ q.2.2.le, mul_assoc]

theorem incoming_scale {t : ℝ} (ht : 0 ≤ t) (w p : PhysicalCone Γ) :
    G.incoming w (scale t p) = t * G.incoming w p := by
  rw [incoming, incoming, radius_scale ht, G.correction_scale ht]
  ring

theorem incoming_lower (hshort : ∀ i, (G.edge i).length < π) (w p : PhysicalCone Γ) :
    radius w * radius p ≤ G.incoming w p := by
  have hc : 0 ≤ G.correction p := by
    rcases p with ⟨a | q⟩
    · cases a
      exact le_rfl
    · exact mul_nonneg q.2.2.le (zero_le_one.trans (G.height_bounds hshort q.1).1)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg G.coefficient_nonneg hc))
    (radius_nonneg w)

/-- Along every outgoing geodesic the right derivative at the apex is exactly the value
of the degree-one correction at the other endpoint. -/
theorem incoming_deriv_apex (w : PhysicalCone Γ) {γ : ℝ → PhysicalCone Γ} {p : PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ apex p) : chordRightDeriv (G.incoming w) γ = G.incoming w p := by
  have hd : HasDerivWithinAt (fun t : ℝ ↦ t * G.incoming w p) (G.incoming w p) (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (G.incoming w p)).hasDerivWithinAt (s := Ioi 0)
  apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ioi 0)
  apply hd.congr_of_eventuallyEq
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [geodesic_from_apex hγ ⟨ht.1.le, ht.2⟩, G.incoming_scale ht.1.le]
  · rw [geodesic_from_apex hγ zero_mem_unit, G.incoming_scale le_rfl]

/-- The two-arm angle test at the apex follows with zero error even one arm at a time. -/
theorem corrected_pairing_apex (hshort : ∀ i, (G.edge i).length < π) {p w : PhysicalCone Γ}
    {γ η : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ apex p) (hη : IsGeodesicBetween η apex w) :
    0 ≤ upProd γ η + chordRightDeriv (G.incoming w) γ := by
  have hp := (abs_le.mp (abs_upProd_le hγ.1 hη.1 (hγ.2.1.trans hη.2.1.symm))).1
  rw [hγ.2.1, hγ.2.2, hη.2.1, hη.2.2, dist_apex_left, dist_apex_left] at hp
  rw [G.incoming_deriv_apex w hγ]
  linarith only [hp, G.incoming_lower hshort w p]

end FiniteMetricLink

end CurvatureSign.GraphCone
