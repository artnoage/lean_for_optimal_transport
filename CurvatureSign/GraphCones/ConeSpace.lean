module

public import CurvatureSign.GraphCones.Page
public import EVIPaper.Found.G.PhysicalComplete

/-!
# Geodesics and compact balls of a finite graph cone

An angular geodesic shorter than π develops into one isometric sector. Two directions
at distance at least π give an isometric line through the apex. Compactness uses the
continuous polar map on the product of a bounded radial interval with the whole link.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

private theorem dist_ray_same (u : Γ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (rayPoint u r) (rayPoint u s) = |r - s| := by
  simpa only [rayPoint, radius_unitLift, mul_one] using dist_scale_same_point hr hs (unitLift u)

private theorem dist_ray_far {u v : Γ} (h : π ≤ dist u v) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (rayPoint u r) (rayPoint v s) = r + s := by
  apply (sq_eq_sq₀ dist_nonneg (add_nonneg hr hs)).mp
  rw [dist_sq_rayPoint _ _ hr hs, min_eq_left h, cos_pi]
  ring

private noncomputable def oppositeRays (u v : Γ) (t : ℝ) :=
  if 0 ≤ t then rayPoint u t else rayPoint v (-t)

omit [MetricSpace Γ] in
private theorem oppositeRays_neg (u v : Γ) {s : ℝ} (hs : 0 ≤ s) :
    oppositeRays u v (-s) = rayPoint v s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [oppositeRays, rayPoint]
  · simp [oppositeRays, hs.not_ge]

private theorem dist_oppositeRays {u v : Γ} (h : π ≤ dist u v) (a b : ℝ) :
    dist (oppositeRays u v a) (oppositeRays u v b) = dist a b := by
  unfold oppositeRays
  rw [Real.dist_eq]
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp only [ite_eq_left ha, ite_eq_left hb, dist_ray_same _ ha hb]
  · rw [ite_eq_left ha, ite_eq_right hb, dist_ray_far h ha (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [ite_eq_right ha, ite_eq_left hb, dist_comm (rayPoint v _), dist_ray_far h hb (by linarith),
      abs_of_nonpos (by linarith)]
    ring
  · rw [ite_eq_right ha, ite_eq_right hb, dist_ray_same _ (by linarith) (by linarith),
      show -a - -b = -(a - b) by ring, abs_neg]

private theorem geodesic_rayPoints (G : FiniteMetricLink Γ) (u v : Γ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : ∃ γ, IsGeodesicBetween γ (rayPoint u r) (rayPoint v s) := by
  by_cases he : u = v
  · subst v
    let c := seg r s
    have hg := isGeodesic_seg r s
    have hc (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ c t :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr) (mul_nonneg ht.1 hs)
    refine ⟨fun t ↦ rayPoint u (c t), ⟨fun a ha b hb ↦ ?_⟩, ?_, ?_⟩
    · rw [dist_ray_same u (hc _ ha) (hc _ hb), dist_ray_same u (hc _ zero_mem_unit) (hc _ one_mem_unit)]
      exact hg.dist_eq _ ha _ hb
    · exact congrArg (rayPoint u) (seg_zero r s)
    · exact congrArg (rayPoint u) (seg_one r s)
  let d := dist u v
  have hd : 0 < d := dist_pos.mpr he
  by_cases hπ : d < π
  · obtain ⟨α, hα⟩ := G.geodesic.exists_geodesic u v
    let E : LinkEdge Γ := {
      length := d
      positive := hd
      arc := fun z ↦ α (z / d)
      arclength := by
        intro x hx y hy
        rw [hα.1.dist_eq (x / d) ⟨div_nonneg hx.1 hd.le, (div_le_one hd).2 hx.2⟩
          (y / d) ⟨div_nonneg hy.1 hd.le, (div_le_one hd).2 hy.2⟩, hα.2.1, hα.2.2,
          ← sub_div, abs_div, abs_of_pos hd, div_mul_cancel₀ _ hd.ne', abs_sub_comm] }
    let a := polar 0 r
    let b := polar d s
    have ha : a ∈ closedSector E.length := polar_mem_closedSector hπ.le hr ⟨le_rfl, hd.le⟩
    have hb : b ∈ closedSector E.length := polar_mem_closedSector hπ.le hs ⟨hd.le, le_rfl⟩
    have hc (t : ℝ) (ht : t ∈ Icc 0 1) : seg a b t ∈ closedSector E.length :=
      convex_closedSector E.length ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
    refine ⟨fun t ↦ E.chart (seg a b t), ⟨fun x hx y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [E.dist_chart hπ.le (hc _ hx) (hc _ hy), E.dist_chart hπ.le (hc _ zero_mem_unit) (hc _ one_mem_unit)]
      exact (isGeodesic_seg a b).dist_eq _ hx _ hy
    · change E.chart (seg a b 0) = _
      rw [seg_zero, E.chart_polar hr ⟨le_rfl, pi_pos.le⟩]
      simp [E, hα.2.1]
    · change E.chart (seg a b 1) = _
      rw [seg_one, E.chart_polar hs ⟨hd.le, hπ.le⟩]
      simp [E, hd.ne', hα.2.2]
  · have hfar := le_of_not_gt hπ
    let f := oppositeRays u v
    let c := seg r (-s)
    refine ⟨fun t ↦ f (c t), ⟨fun x hx y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [dist_oppositeRays hfar, dist_oppositeRays hfar]
      exact (isGeodesic_seg r (-s)).dist_eq _ hx _ hy
    · change f (seg r (-s) 0) = _
      rw [seg_zero]
      exact ite_eq_left hr
    · change f (seg r (-s) 1) = _
      rw [seg_one]
      exact oppositeRays_neg _ _ hs

theorem FiniteMetricLink.cone_geodesic (G : FiniteMetricLink Γ) : GeodesicSpace (PhysicalCone Γ) := by
  constructor
  intro p q
  rcases isEmpty_or_nonempty Γ with he | hne
  · have hap (z : PhysicalCone Γ) : z = apex := by
      rcases z with ⟨a | ⟨u, r⟩⟩
      · cases a
        rfl
      · exact (he.false u).elim
    exact ⟨fun _ ↦ apex, isGeodesic_const _, (hap p).symm, (hap q).symm⟩
  · obtain ⟨o⟩ := hne
    simpa only [rayPoint_coords] using geodesic_rayPoints G (baseWithDefault o p) (baseWithDefault o q)
      (radius_nonneg p) (radius_nonneg q)

theorem FiniteMetricLink.compact_apex_ball (G : FiniteMetricLink Γ) (R : ℝ) :
    IsCompact (Metric.closedBall (apex : PhysicalCone Γ) R) := by
  rcases isEmpty_or_nonempty Γ with he | hne
  · have hsub : Metric.closedBall (apex : PhysicalCone Γ) R ⊆ {apex} := by
      rintro ⟨a | ⟨u, r⟩⟩ _
      · cases a
        rfl
      · exact (he.false u).elim
    exact isCompact_singleton.of_isClosed_subset Metric.isClosed_closedBall hsub
  obtain ⟨o⟩ := hne
  let f := fun z : ℝ × Γ ↦ rayPoint z.2 z.1
  have hunit : Continuous (unitLift : Γ → PhysicalCone Γ) :=
    continuous_positive.comp (continuous_id.prodMk continuous_const)
  have hf : Continuous f := continuous_scale.comp (continuous_fst.prodMk (hunit.comp continuous_snd))
  have he : f '' (Icc 0 R ×ˢ (univ : Set Γ)) = Metric.closedBall apex R := by
    ext p
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, _⟩, rfl⟩
      change dist (scale r (unitLift u)) apex ≤ R
      simpa only [dist_apex_right, radius_scale hr.1, radius_unitLift, mul_one] using hr.2
    · intro hp
      rw [Metric.mem_closedBall, dist_apex_right] at hp
      exact ⟨⟨radius p, baseWithDefault o p⟩, ⟨⟨radius_nonneg _, hp⟩, mem_univ _⟩, rayPoint_coords o p⟩
  rw [← he]
  exact (isCompact_Icc.prod G.isCompact_univ).image hf

/-- Every closed ball is a closed subset of a compact apex ball. -/
theorem FiniteMetricLink.cone_proper (G : FiniteMetricLink Γ) : ProperSpace (PhysicalCone Γ) := by
  constructor
  intro p R
  have h := G.compact_apex_ball (|R| + radius p)
  apply h.of_isClosed_subset Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall] at hz ⊢
  calc dist z apex ≤ dist z p + dist p apex := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_apex_right]; linarith only [hz, le_abs_self R]

end CurvatureSign.GraphCone
