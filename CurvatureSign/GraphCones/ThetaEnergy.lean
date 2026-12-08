module

public import CurvatureSign.GraphCones.HomogeneousEnergy
public import CurvatureSign.GraphCones.ThetaTaylor

/-!
# The theta-cone energy

On the first two pages the energy is the maximum of the two boundary linear
forms. On each other page it is the linear interpolation of their boundary
values. All pages have the same energy on both vertex rays.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalCone

structure ThetaBook where
  m : ℕ
  pages : 3 ≤ m
  β : ℝ
  obtuse : π/2 < β
  short : β < π

namespace ThetaBook

variable (T : ThetaBook)

theorem positive : 0 < T.β := (half_pos pi_pos).trans T.obtuse
theorem sin_pos : 0 < sin T.β := sin_pos_of_pos_of_lt_pi T.positive T.short
theorem cos_neg : cos T.β < 0 :=
  cos_neg_of_pi_div_two_lt_of_lt T.obtuse (by linarith only [T.short, pi_pos])

abbrev graph := thetaGraph T.m T.pages T.β T.positive
abbrev Cone := PhysicalCone T.graph.Point
noncomputable abbrev edge (i : Fin T.m) := T.graph.linkEdge i

noncomputable def C : ℝ := -2 / cos T.β
noncomputable def normalSlope : ℝ := 1 / sin T.β

theorem C_cos : T.C * cos T.β = -2 := div_mul_cancel₀ _ T.cos_neg.ne
theorem two_le_C : 2 ≤ T.C := by
  apply (le_div_iff_of_neg T.cos_neg).mpr
  linarith only [neg_one_le_cos T.β]

theorem slope_pos : 0 < T.normalSlope := one_div_pos.mpr T.sin_pos
theorem slope_sin : T.normalSlope * sin T.β = 1 := div_mul_cancel₀ _ T.sin_pos.ne'
theorem boundary_gap : 0 < T.C + cos T.β := by linarith only [T.two_le_C, neg_one_le_cos T.β]

/-- In the oblique page basis this is a times the initial unit vector plus b times the terminal one. -/
noncomputable def vector (a b : ℝ) : ℂ := ⟨a + b * cos T.β, b * sin T.β⟩

theorem component_vector (a b : ℝ) : component T.β (T.vector a b) = a * cos T.β + b := by
  unfold component vector
  dsimp
  linear_combination b * sin_sq_add_cos_sq T.β

theorem vector_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : T.vector a b ∈ closedSector T.β := by
  refine ⟨mul_nonneg hb T.sin_pos.le, ?_⟩
  change 0 ≤ sin T.β * (a + b * cos T.β) - cos T.β * (b * sin T.β)
  linarith only [mul_nonneg T.sin_pos.le ha]

theorem exists_vector {z : ℂ} (hz : z ∈ closedSector T.β) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ T.vector a b = z := by
  refine ⟨(sin T.β * z.re - cos T.β * z.im) / sin T.β, z.im / sin T.β,
    div_nonneg hz.2 T.sin_pos.le, div_nonneg hz.1 T.sin_pos.le, ?_⟩
  apply Complex.ext
  · change _ / sin T.β + _ / sin T.β * cos T.β = z.re
    field_simp [T.sin_pos.ne']
    ring
  · exact div_mul_cancel₀ _ T.sin_pos.ne'

noncomputable def planarEnergy (i : Fin T.m) (z : ℂ) : ℝ :=
  if i.val < 2 then max (T.C * z.re) (-component T.β z)
  else T.C * z.re + T.normalSlope * z.im

theorem planarEnergy_vector (i : Fin T.m) (a b : ℝ) :
    T.planarEnergy i (T.vector a b) =
      if i.val < 2 then max (T.C * (a + b * cos T.β)) (-(a * cos T.β + b)) else T.C * a - b := by
  rw [planarEnergy, T.component_vector]
  split
  · rfl
  · change T.C * (a + b * cos T.β) + T.normalSlope * (b * sin T.β) = _
    linear_combination b * T.C_cos + b * T.slope_sin

theorem planar_supports (i : Fin T.m) {z : ℂ} (hz : z ∈ closedSector T.β) :
    T.C * z.re ≤ T.planarEnergy i z ∧ -component T.β z ≤ T.planarEnergy i z := by
  obtain ⟨a, b, ha, hb, rfl⟩ := T.exists_vector hz
  rw [T.planarEnergy_vector, T.component_vector]
  change T.C * (a + b * cos T.β) ≤ _ ∧ -(a * cos T.β + b) ≤ _
  split
  · exact ⟨le_max_left _ _, le_max_right _ _⟩
  · constructor
    · linarith only [hb, congrArg (b * ·) T.C_cos]
    · linarith only [mul_nonneg ha T.boundary_gap.le]

private theorem planar_polar (i : Fin T.m) (θ r : ℝ) :
    T.planarEnergy i (polar θ r) =
      if i.val < 2 then max (T.C * (r * cos θ)) (-(r * cos (θ - T.β)))
      else T.C * (r * cos θ) + T.normalSlope * (r * sin θ) := by
  rw [planarEnergy, component_polar, polar_re, polar_im]

theorem planar_homogeneous (i : Fin T.m) (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    T.planarEnergy i (polar θ r) = r * T.planarEnergy i (polar θ 1) := by
  rw [T.planar_polar, T.planar_polar]
  simp only [one_mul]
  split
  · rw [mul_max_of_nonneg _ _ hr]
    congr 1 <;> ring
  · ring

theorem planar_initial (i : Fin T.m) : T.planarEnergy i (polar 0 1) = T.C := by
  rw [T.planar_polar]
  simp only [cos_zero, sin_zero, one_mul, mul_one, mul_zero, add_zero, zero_sub, Real.cos_neg]
  rw [max_eq_left (by linarith only [T.boundary_gap] : -cos T.β ≤ T.C)]
  simp

theorem planar_terminal (i : Fin T.m) : T.planarEnergy i (polar T.β 1) = -1 := by
  rw [T.planar_polar]
  norm_num [T.C_cos, T.slope_sin]

noncomputable def profile : T.graph.Point → ℝ
  | .vertex false => T.C
  | .vertex true => -1
  | .inside i θ => T.planarEnergy i (polar θ 1)

noncomputable def energy : T.Cone → ℝ := homogeneousExtension T.profile

theorem profile_site (i : Fin T.m) {s : ℝ} (hs : s ∈ Icc 0 T.β) :
    T.profile (T.graph.site i s) = T.planarEnergy i (polar s 1) := by
  rcases hs.1.eq_or_lt with rfl | hs₀
  · exact (congrArg T.profile (T.graph.site_zero i)).trans (T.planar_initial i).symm
  rcases hs.2.eq_or_lt with h | hs₁
  · subst s
    exact (congrArg T.profile (T.graph.site_end i)).trans (T.planar_terminal i).symm
  · exact congrArg T.profile (T.graph.site_inside i ⟨s, hs₀, hs₁⟩)

theorem energy_chart (i : Fin T.m) {z : ℂ} (hz : z ∈ closedSector T.β) :
    T.energy ((T.edge i).chart z) = T.planarEnergy i z := by
  rw [energy, LinkEdge.chart, homogeneousExtension_ray _ _ (norm_nonneg _)]
  change ‖z‖ * T.profile (T.graph.site i z.arg) = _
  rw [T.profile_site i (arg_mem_of_mem_closedSector T.positive hz),
    ← T.planar_homogeneous _ _ (norm_nonneg z), ← eq_polar_arg_norm]

theorem exists_site (u : T.graph.Point) : ∃ (i : Fin T.m) (s : ℝ), s ∈ Icc 0 T.β ∧ T.graph.site i s = u := by
  let i : Fin T.m := ⟨0, by have := T.pages; omega⟩
  cases u with
  | vertex v =>
    cases v
    · exact ⟨i, 0, ⟨le_rfl, T.positive.le⟩, T.graph.site_zero i⟩
    · exact ⟨i, T.β, ⟨T.positive.le, le_rfl⟩, T.graph.site_end i⟩
  | inside j s => exact ⟨j, s, Ioo_subset_Icc_self s.property, T.graph.site_inside j s⟩

theorem exists_chart (p : T.Cone) : ∃ (i : Fin T.m) (z : ℂ), z ∈ closedSector T.β ∧ (T.edge i).chart z = p := by
  let o : T.graph.Point := .vertex false
  obtain ⟨i,s,hs,he⟩ := T.exists_site (baseWithDefault o p)
  refine ⟨i, polar s (radius p), polar_mem_closedSector T.short.le (radius_nonneg p) hs, ?_⟩
  rw [(T.edge i).chart_polar (radius_nonneg _) ⟨hs.1, hs.2.trans T.short.le⟩]
  change rayPoint (T.graph.site i s) (radius p) = p
  rw [he, rayPoint_coords]

private theorem profile_lip (u v : T.graph.Point) :
    |T.profile u - T.profile v| ≤ (T.C + T.normalSlope + 1) * dist u v := by
  apply T.graph.lip_of_edge_lip
  intro i s hs t ht
  rw [T.profile_site i hs, T.profile_site i ht, T.planar_polar i s 1, T.planar_polar i t 1]
  simp only [one_mul]
  have hC : 0 ≤ T.C := by linarith only [T.two_le_C]
  have hc : |T.C * cos s - T.C * cos t| ≤ T.C * |s-t| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) hC
  have hn : |T.normalSlope * sin s - T.normalSlope * sin t| ≤ T.normalSlope * |s-t| := by
    rw [← mul_sub, abs_mul, abs_of_pos T.slope_pos]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) T.slope_pos.le
  split
  · apply (abs_max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · linarith only [hc, mul_nonneg T.slope_pos.le (abs_nonneg (s-t)), abs_nonneg (s-t)]
    · have h := abs_cos_sub_cos_le (s-T.β) (t-T.β)
      rw [sub_sub_sub_cancel_right] at h
      rw [neg_sub_neg, abs_sub_comm (cos (t-T.β))]
      linarith only [h, mul_nonneg hC (abs_nonneg (s-t)), mul_nonneg T.slope_pos.le (abs_nonneg (s-t))]
  · rw [add_sub_add_comm]
    linarith only [abs_add_le (T.C * cos s - T.C * cos t) (T.normalSlope * sin s - T.normalSlope * sin t),
      hc, hn, abs_nonneg (s-t)]

theorem energy_lipschitz : ∃ L ≥ 0, ∀ p q : T.Cone, |T.energy p - T.energy q| ≤ L * dist p q := by
  let K := T.C + T.normalSlope + 1
  have hK : 0 ≤ K := by dsimp [K]; linarith only [T.two_le_C, T.slope_pos]
  let o : T.graph.Point := .vertex false
  have ho : T.profile o = T.C := rfl
  have bound (u : T.graph.Point) : |T.profile u| ≤ T.C + K * T.β := by
    obtain ⟨i, s, hs, rfl⟩ := T.exists_site u
    have hd := T.graph.toVertex_site_left i hs
    change T.graph.toVertex false (T.graph.site i s) = s at hd
    have h := T.profile_lip (T.graph.site i s) o
    rw [ho, T.graph.dist_to_vertex _ false, hd] at h
    have ht := abs_sub_le (T.profile (T.graph.site i s)) T.C 0
    simp only [sub_zero, abs_of_nonneg (show 0 ≤ T.C by linarith only [T.two_le_C])] at ht
    exact ht.trans (by linarith only [h, mul_le_mul_of_nonneg_left hs.2 hK])
  refine ⟨T.C + K * T.β + K * (π/2), ?_, homogeneousExtension_lip o hK bound T.profile_lip⟩
  linarith only [T.two_le_C, mul_nonneg hK T.positive.le, mul_nonneg hK (half_pos pi_pos).le]

end ThetaBook
end CurvatureSign.GraphCone
