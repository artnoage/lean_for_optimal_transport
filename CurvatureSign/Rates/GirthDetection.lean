module

public import CurvatureSign.Rates.GirthMidpoint

/-!
# A positive ordinary defect forces opposite angular descents

Local midpoint convexity suffices. If the reduced observer cost loses it,
the angular distance to the observer decreases strictly along both sides
of a positive-radius interior point of the chord.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 MetricFlows EVIPaper.PhysicalCone
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ]

/-- A midpoint failure and its two finite, positive-radius witnesses on the
given chord. Their angular distances are measured in the original link. -/
structure ChordDescents (c : Γ) (γ : ℝ → PhysicalCone Γ) where
  t : ℝ
  h : ℝ
  interior : t ∈ Ioo 0 1
  h_pos : 0 < h
  left_mem : t-h ∈ Icc 0 1
  right_mem : t+h ∈ Icc 0 1
  center : Γ × Ioi (0 : ℝ)
  left : Γ × Ioi (0 : ℝ)
  right : Γ × Ioi (0 : ℝ)
  at_center : γ t = positive center
  at_left : γ (t-h) = positive left
  at_right : γ (t+h) = positive right
  below_cutoff : dist c center.1 < π
  descents : OppositeDescents c center.1 left.1 right.1
  violation : 2*radialCoord c (γ t) < radialCoord c (γ (t-h)) + radialCoord c (γ (t+h))

private theorem symmetric_subchord {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {t h : ℝ}
    (ha : t-h ∈ Icc 0 1) (hb : t+h ∈ Icc 0 1) :
    ∃ g : ℝ → PhysicalCone Γ, IsGeodesicBetween g (γ (t-h)) (γ (t+h)) ∧ g (1/2) = γ t := by
  refine ⟨_, (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb, ?_⟩
  congr 1
  ring

private theorem continuous_radial_projection (c : Γ) : Continuous (radialCoord c) := by
  let q : Γ × Ioi (0 : ℝ) := (c, ⟨1, zero_lt_one⟩)
  have he (p : PhysicalCone Γ) : radialCoord c p =
      (1 + radius p^2 - dist (positive q) p^2)/2 := by
    rw [dist_sq_frame]
    dsimp [q]
    ring
  simp_rw [funext he]
  exact ((continuous_const.add (continuous_radius.pow 2)).sub
    ((continuous_const.dist continuous_id).pow 2)).div_const 2

private theorem FiniteMetricLink.positive_neighbors (G : FiniteMetricLink Γ)
    (c : Γ) (z : Γ × Ioi (0 : ℝ)) (hL : dist c z.1 < π) :
    ∀ᶠ p in 𝓝 (positive z), ∃ q : Γ × Ioi (0 : ℝ), p = positive q ∧
      dist z.1 q.1 < π/2 ∧ dist c q.1 < π ∧ |dist c q.1-dist c z.1| = dist z.1 q.1 := by
  have hb : Tendsto (baseWithDefault c) (𝓝 (positive z)) (𝓝 z.1) := continuousAt_base_positive c z
  have hdir : ∀ᶠ u in 𝓝 z.1, dist z.1 u < π/2 ∧ dist c u < π ∧
      |dist c u-dist c z.1| = dist z.1 u := by
    filter_upwards [Metric.ball_mem_nhds z.1 (lt_min (half_pos pi_pos) (sub_pos.mpr hL)),
      G.eventually_abs_dist_sub c z.1] with u hu he
    rw [Metric.mem_ball, dist_comm u z.1, lt_min_iff] at hu
    rw [dist_comm u c, dist_comm z.1 c, dist_comm u z.1] at he
    exact ⟨hu.1, by linarith only [hu.2, dist_triangle c z.1 u], he⟩
  have hr : ∀ᶠ p in 𝓝 (positive z), 0 < radius p :=
    continuous_radius.continuousAt.tendsto (Ioi_mem_nhds z.2.2)
  filter_upwards [hr, hb.eventually hdir] with p hp hd
  rcases p with ⟨a | q⟩
  · exact (lt_irrefl 0 hp).elim
  · exact ⟨q, rfl, hd⟩

/-- In the absence of a two-arm witness the observer's radial coordinate
is concave along the chord. The proof includes saturated and apex points. -/
theorem FiniteMetricLink.neg_radialCoord_convex_of_no_descents (G : FiniteMetricLink Γ) (c : Γ)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) (hno : ¬ Nonempty (ChordDescents c γ)) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ -radialCoord c (γ t)) := by
  apply SHKCharacterisation.convexOn_Icc_of_local_midpoint
    (((continuous_radial_projection c).comp_continuousOn hγ.continuousOn).neg)
  intro t ht
  simp only [Function.comp_apply, Pi.neg_apply]
  rcases he : γ t with ⟨a | z⟩
  · cases a
    change γ t = apex at he
    refine ⟨1, one_pos, fun h _ ha hb ↦ ?_⟩
    obtain ⟨g, hg, hm⟩ := symmetric_subchord hγ ha hb
    have h := radialCoord_apex_midpoint c hg.1 (hm.trans he)
    rw [hg.2.1, hg.2.2] at h
    change -radialCoord c apex ≤ _
    have hz : radialCoord c apex = 0 := by simp [radialCoord]
    linarith only [h, hz]
  change γ t = positive z at he
  by_cases hL : dist c z.1 < π
  · have hn := G.positive_neighbors c z hL
    rw [← he] at hn
    obtain ⟨δ, hδ, hnear⟩ := chord_neighbors hγ (Ioo_subset_Icc_self ht) hn
    refine ⟨δ, hδ, fun h hh ha hb ↦ ?_⟩
    by_contra! hbad
    change (-radialCoord c (γ (t-h)) + -radialCoord c (γ (t+h)))/2 <
      -radialCoord c (positive z) at hbad
    have hf : 2*radialCoord c (γ t) < radialCoord c (γ (t-h)) + radialCoord c (γ (t+h)) := by
      rw [he]
      linarith only [hbad]
    obtain ⟨g, hg, hm⟩ := symmetric_subchord hγ ha hb
    obtain ⟨⟨p, hp, hδp, hπp, ep⟩, q, hq, hδq, hπq, eq⟩ := hnear h hh ha hb
    apply hno
    refine ⟨⟨t, h, ht, hh.1, ha, hb, z, p, q, he, hp, hq, hL, ?_, hf⟩⟩
    rw [hp, hq] at hg
    exact opposite_descents_of_midpoint c hg (hm.trans he) hL hδp hδq hπp hπq ep eq
      (by rwa [← he, ← hp, ← hq])
  · refine ⟨1, one_pos, fun h _ ha hb ↦ ?_⟩
    obtain ⟨g, hg, hm⟩ := symmetric_subchord hγ ha hb
    have hr := (midpoint_frame z hg.1 (hm.trans he)).1
    rw [hg.2.1, hg.2.2] at hr
    have hz : radialCoord c (positive z) = -(z.2 : ℝ) := by
      change (z.2 : ℝ)*cos (min (dist c z.1) π) = _
      rw [min_eq_right (le_of_not_gt hL), cos_pi, mul_neg_one]
    change -radialCoord c (positive z) ≤ _
    rw [hz]
    linarith only [hr, radialCoord_upper_saturated (le_of_not_gt hL) (γ (t-h)),
      radialCoord_upper_saturated (le_of_not_gt hL) (γ (t+h))]

/-- Detection uses the upper Dini defect of the paper. No differentiability
or a prescribed unfolding of the ambient geodesic is assumed. -/
theorem FiniteMetricLink.descents_of_positive_defect (G : FiniteMetricLink Γ)
    (a : Γ × Ioi (0 : ℝ)) {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ)
    (hD : 0 < ordinaryDefect (positive a) γ) : Nonempty (ChordDescents a.1 γ) := by
  by_contra hno
  have hcv := G.neg_radialCoord_convex_of_no_descents a.1 hγ hno
  apply hD.not_ge
  apply ordinaryDefect_nonpos_of_chord
  intro t ht
  have hc := hcv.2 zero_mem_unit one_mem_unit (sub_nonneg.mpr ht.2) ht.1
    (show 1-t+t = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  simp only [Fsq, dist_comm _ (positive a), dist_sq_frame]
  linarith only [radius_sq_on_segment hγ ht, mul_le_mul_of_nonneg_left hc a.2.2.le]

end CurvatureSign.GraphCone
