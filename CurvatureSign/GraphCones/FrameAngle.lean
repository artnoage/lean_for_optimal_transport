module

public import CurvatureSign.GraphCones.SpatialChord

/-!
# Angle pairings in a radial frame

The triangle inequality of the link bounds the distance between two nearby cone
directions by the distance in opposite unfolded pages. This controls the radial
component of the sum of two velocities by their metric turn.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

theorem tendsto_chord_start {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : IsGeodesicBetween γ x y) : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
  rw [← hγ.2.1]
  apply (hγ.1.continuousOn 0 zero_mem_unit).mono_left
  apply le_inf nhdsWithin_le_nhds
  apply Filter.le_principal_iff.mpr
  exact mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦ ⟨ht.1.le, ht.2⟩

private theorem angle_small_near (q : Γ × Ioi (0 : ℝ)) :
    ∀ᶠ p in 𝓝 (positive q), rayAngle q.1 p ≤ π / 2 := by
  have h := (continuousAt_base_positive q.1 q).tendsto (Metric.ball_mem_nhds q.1 (half_pos pi_pos))
  change ∀ᶠ p in 𝓝 (positive q), dist (baseWithDefault q.1 p) q.1 < π / 2 at h
  filter_upwards [h] with p hp
  exact (min_le_left _ _).trans ((dist_comm q.1 _).trans_le hp.le)

theorem dist_sq_opposite_frame (v : Γ) {p q : PhysicalCone Γ}
    (hp : rayAngle v p ≤ π / 2) (hq : rayAngle v q ≤ π / 2) :
    dist p q ^ 2 ≤ (radialCoord v p - radialCoord v q) ^ 2 + (normalCoord v p + normalCoord v q) ^ 2 := by
  let d := min (dist (baseWithDefault v p) (baseWithDefault v q)) π
  have htri := truncated_angle_triangle (baseWithDefault v p) v (baseWithDefault v q)
  rw [dist_comm _ v] at htri
  have hcos := cos_le_cos_of_nonneg_of_le_pi (le_min dist_nonneg pi_pos.le)
    (show rayAngle v p + rayAngle v q ≤ π by linarith only [hp, hq])
    (show d ≤ rayAngle v p + rayAngle v q from htri)
  have hs := dist_sq_baseWithDefault v p q
  change dist p q ^ 2 = radius p ^ 2 + radius q ^ 2 - 2 * radius p * radius q * cos d at hs
  rw [hs]
  calc _ ≤ radius p ^ 2 + radius q ^ 2 - 2 * radius p * radius q * cos (rayAngle v p + rayAngle v q) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hcos
            (mul_nonneg (mul_nonneg (by norm_num) (radius_nonneg p)) (radius_nonneg q))) _
    _ = _ := by
      rw [cos_add]
      unfold radialCoord normalCoord
      linear_combination -(radius p ^ 2) * sin_sq_add_cos_sq (rayAngle v p) -
        radius q ^ 2 * sin_sq_add_cos_sq (rayAngle v q)

theorem upProd_radial_lower (q : Γ × Ioi (0 : ℝ)) {p w : PhysicalCone Γ}
    {γ η : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ (positive q) p)
    (hη : IsGeodesicBetween η (positive q) w) :
    (radialCoord q.1 p - q.2) * (radialCoord q.1 w - q.2) -
      normalCoord q.1 p * normalCoord q.1 w ≤ upProd γ η := by
  have hc := hγ.2.1.trans hη.2.1.symm
  apply Filter.le_liminf_of_le (isBoundedUnder_Theta_le hγ.1 hη.1 hc).isCoboundedUnder_ge
  have hang := ((tendsto_chord_start hγ).eventually (angle_small_near q)).prod_mk
    ((tendsto_chord_start hη).eventually (angle_small_near q))
  filter_upwards [eventually_dbl_mem, hang] with x ht hu
  have h₀ : x.1 ∈ Icc (0 : ℝ) 1 := ⟨ht.1.1.le, ht.1.2⟩
  have h₁ : x.2 ∈ Icc (0 : ℝ) 1 := ⟨ht.2.1.le, ht.2.2⟩
  have hd := dist_sq_opposite_frame q.1 hu.1 hu.2
  obtain ⟨ha, hb⟩ := frame_on_chord q hγ h₀
  obtain ⟨hc, he⟩ := frame_on_chord q hη h₁
  rw [ha, hb, hc, he] at hd
  rw [Theta, le_div_iff₀ (mul_pos (mul_pos (by norm_num) ht.1.1) ht.2.1),
    hγ.1.dist_zero_left h₀, hη.1.dist_zero_left h₁, hγ.2.1, hγ.2.2, hη.2.1, hη.2.2,
    mul_pow, mul_pow, speed_sq_frame q p, speed_sq_frame q w]
  linarith only [hd]

theorem radial_sum_le_turn (q : Γ × Ioi (0 : ℝ)) {p r : PhysicalCone Γ}
    {γ ζ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ (positive q) p)
    (hζ : IsGeodesicBetween ζ (positive q) r) :
    |(radialCoord q.1 p - q.2) + (radialCoord q.1 r - q.2)| ≤ sqrt (DeltaSq γ ζ) := by
  apply le_sqrt_of_sq_le
  rw [sq_abs, DeltaSq, hγ.2.1, hγ.2.2, hζ.2.1, hζ.2.2, speed_sq_frame, speed_sq_frame]
  linarith only [upProd_radial_lower q hγ hζ, sq_nonneg (normalCoord q.1 p - normalCoord q.1 r)]

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

private theorem vertex_incoming_deriv_lower (hshort : ∀ i, (G.edge i).length < π)
    (q : Γ × Ioi (0 : ℝ)) (hv : q.1 ∈ G.vertices) {p w : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ (positive q) p) {L : ℝ}
    (H : SpatialChord w (G.incoming w) (G.outgoing w) L 0 1 γ) :
    radius w * ((1 + G.coefficient) * (radialCoord q.1 p - q.2) + normalCoord q.1 p) ≤
      chordRightDeriv (G.incoming w) γ := by
  have hd := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    (H.hasDerivWithinAt_incoming hγ.1 le_rfl)
  apply ge_of_tendsto hd
  filter_upwards [(tendsto_chord_start hγ).eventually (G.vertex_supports hshort q hv w),
    Ioc_mem_nhdsGT zero_lt_one] with t hs ht
  obtain ⟨hr, hn⟩ := frame_on_chord q hγ ⟨ht.1.le, ht.2⟩
  have h := hs.1
  rw [hr, hn] at h
  rw [slope_def_field, sub_zero, le_div_iff₀ ht.1]
  change _ ≤ G.incoming w (γ t) - G.incoming w (γ 0)
  rw [hγ.2.1, G.incoming_at_vertex q hv]
  linarith only [h]

/-- The two-arm angle inequality at every positive vertex ray, with a constant uniform
over nodes and observers in the apex ball. All three geodesics are arbitrary. -/
theorem angle_at_vertex (hshort : ∀ i, (G.edge i).length < π) (q : Γ × Ioi (0 : ℝ))
    (hv : q.1 ∈ G.vertices) {p r w : PhysicalCone Γ} {γ ζ η : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ (positive q) p) (hζ : IsGeodesicBetween ζ (positive q) r)
    (hη : IsGeodesicBetween η (positive q) w) {R : ℝ} (hx : (q.2 : ℝ) ≤ R)
    (hw : radius w ≤ R) :
    -(R * (3 + G.coefficient) * sqrt (DeltaSq γ ζ)) ≤
      upProd γ η + upProd ζ η + chordRightDeriv (G.incoming w) γ + chordRightDeriv (G.incoming w) ζ := by
  let S := max R (max (radius p) (radius r))
  have hR : 0 ≤ R := (radius_nonneg _).trans hw
  have hS : R ≤ S := le_max_left _ _
  obtain ⟨L, _, H⟩ := G.spatialChord_ball hshort (hR.trans hS)
  have hA := G.vertex_incoming_deriv_lower hshort q hv hγ
    (H w γ hγ.1 (hw.trans hS) (by rw [hγ.2.1, radius_positive]; exact hx.trans hS)
      (by rw [hγ.2.2]; exact (le_max_left (radius p) (radius r)).trans (le_max_right R _)))
  have hB := G.vertex_incoming_deriv_lower hshort q hv hζ
    (H w ζ hζ.1 (hw.trans hS) (by rw [hζ.2.1, radius_positive]; exact hx.trans hS)
      (by rw [hζ.2.2]; exact (le_max_right (radius p) (radius r)).trans (le_max_right R _)))
  let V := (radialCoord q.1 p - q.2) + (radialCoord q.1 r - q.2)
  let W := (radialCoord q.1 w - q.2) + radius w * (1 + G.coefficient)
  have hlow : V * W ≤ upProd γ η + upProd ζ η +
      chordRightDeriv (G.incoming w) γ + chordRightDeriv (G.incoming w) ζ := by
    dsimp [V, W]
    linarith only [hA, hB, upProd_radial_lower q hγ hη, upProd_radial_lower q hζ hη,
      mul_nonneg (add_nonneg (normalCoord_nonneg q.1 p) (normalCoord_nonneg q.1 r))
        (sub_nonneg.mpr (normalCoord_le q.1 w))]
  have htan : |radialCoord q.1 w - q.2| ≤ 2 * R := by
    have h := dist_triangle (positive q) apex w
    rw [dist_apex_right, dist_apex_left, radius_positive] at h
    apply le_trans _ (show dist (positive q) w ≤ 2 * R by linarith only [h, hx, hw])
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs, speed_sq_frame]
    linarith only [sq_nonneg (normalCoord q.1 w)]
  have hm := G.coefficient_nonneg
  have hbound : |W| ≤ R * (3 + G.coefficient) := by
    have h := abs_add_le (radialCoord q.1 w - q.2) (radius w * (1 + G.coefficient))
    rw [abs_of_nonneg (mul_nonneg (radius_nonneg _) (by linarith only [hm]))] at h
    dsimp [W]
    linarith only [h, htan, mul_le_mul_of_nonneg_right hw (show 0 ≤ 1 + G.coefficient by linarith only [hm])]
  apply le_trans _ hlow
  have hab := mul_le_mul hbound (radial_sum_le_turn q hγ hζ) (abs_nonneg _)
    (mul_nonneg hR (show 0 ≤ 3 + G.coefficient by linarith only [hm]))
  change |W| * |V| ≤ _ at hab
  rw [← abs_mul, mul_comm W V] at hab
  exact (abs_le.mp hab).1

end FiniteMetricLink

end CurvatureSign.GraphCone
