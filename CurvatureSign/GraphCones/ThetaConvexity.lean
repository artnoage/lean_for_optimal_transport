module

public import CurvatureSign.GraphCones.ThetaEnergy
public import CurvatureSign.GraphCones.SpatialChord

/-!
# Convexity of the theta energy on every ambient chord

Both boundary forms support the energy globally. At a positive vertex-ray
midpoint the radial component relative to that vertex averages exactly. A
nonconstant chord cannot cross the apex since the link diameter is below π.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable (T : ThetaBook)

theorem angular_bound (u v : T.graph.Point) : dist u v ≤ T.β := by
  obtain ⟨i,s,hs,rfl⟩ := T.exists_site u
  obtain ⟨j,t,ht,rfl⟩ := T.exists_site v
  exact theta_dist_le T.pages T.positive i j hs ht

private theorem radialCoord_ray {Γ : Type*} [MetricSpace Γ] (u v : Γ) {r : ℝ} (hr : 0 ≤ r) :
    radialCoord v (rayPoint u r) = r * cos (min (dist v u) π) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint, radialCoord]
  · simp only [radialCoord, rayAngle, rayPoint, unitLift, scale_positive hr, radius_positive, mul_one]
    rfl

private theorem supports_vertex (v : Bool) (p : T.Cone) :
    (if v then -1 else T.C) * radialCoord (.vertex v : T.graph.Point) p ≤ T.energy p := by
  obtain ⟨i,z,hz,rfl⟩ := T.exists_chart p
  have ht := arg_mem_of_mem_closedSector T.positive hz
  rw [T.energy_chart _ hz, LinkEdge.chart, radialCoord_ray _ _ (norm_nonneg _),
    min_eq_left ((T.angular_bound _ _).trans T.short.le), dist_comm, T.graph.dist_to_vertex _ v]
  cases v
  · have he := T.graph.toVertex_site_left i ht
    change T.graph.toVertex false (T.graph.site i z.arg) = z.arg at he
    change T.C * (‖z‖ * cos (T.graph.toVertex false (T.graph.site i z.arg))) ≤ _
    rw [he, Complex.norm_mul_cos_arg]
    exact (T.planar_supports i hz).1
  · have he := T.graph.toVertex_site_right i ht
    change T.graph.toVertex true (T.graph.site i z.arg) = T.β - z.arg at he
    change -1 * (‖z‖ * cos (T.graph.toVertex true (T.graph.site i z.arg))) ≤ _
    rw [he, show T.β - z.arg = -(z.arg-T.β) by ring, Real.cos_neg,
      ← component_polar, ← eq_polar_arg_norm, neg_one_mul]
    exact (T.planar_supports i hz).2

theorem convex_on_page (i : Fin T.m) :
    ConvexOn ℝ (closedSector T.β) (fun z ↦ T.energy ((T.edge i).chart z)) := by
  have aff (A B : ℝ) : ConvexOn ℝ (closedSector T.β) (fun z ↦ A*z.re + B*z.im) := by
    refine ⟨convex_closedSector _, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    exact le_of_eq (by ring)
  by_cases hi : i.val < 2
  · apply ((aff T.C 0).sup (aff (-cos T.β) (-sin T.β))).congr
    intro z hz
    change max (T.C*z.re+0*z.im) (-cos T.β*z.re + -sin T.β*z.im) = T.energy ((T.edge i).chart z)
    rw [T.energy_chart i hz, planarEnergy, ite_eq_left hi]
    simp only [zero_mul, add_zero, component]
    congr 1
    ring
  · apply (aff T.C T.normalSlope).congr
    intro z hz
    change T.C*z.re + T.normalSlope*z.im = T.energy ((T.edge i).chart z)
    rw [T.energy_chart i hz, planarEnergy, ite_eq_right hi]

theorem constant_of_apex_interior {γ : ℝ → T.Cone} (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (he : γ t = apex) {s : ℝ} (hs : s ∈ Icc 0 1) : γ s = apex := by
  let o : T.graph.Point := .vertex false
  let D := dist (γ 0) (γ 1)
  have h₀ := hγ.dist_zero_left (Ioo_subset_Icc_self ht)
  have h₁ := hγ.dist_one_right (Ioo_subset_Icc_self ht)
  rw [he, dist_apex_right] at h₀
  rw [he, dist_apex_left] at h₁
  change radius (γ 0) = t * D at h₀
  change radius (γ 1) = (1-t) * D at h₁
  have hD : D = 0 := by
    by_contra hn
    have hp : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
    have hr : 0 < radius (γ 0) := h₀ ▸ mul_pos ht.1 hp
    have hv : 0 < radius (γ 1) := h₁ ▸ mul_pos (sub_pos.mpr ht.2) hp
    have hsum : D = radius (γ 0) + radius (γ 1) := by linarith only [h₀,h₁]
    let d := dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1))
    have hd : d < π := (T.angular_bound _ _).trans_lt T.short
    have hcos : 0 < 1 + cos d := by
      have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ d from dist_nonneg) le_rfl hd
      rw [cos_pi] at h
      linarith
    have hdist := dist_sq_baseWithDefault o (γ 0) (γ 1)
    change D ^ 2 = _ - _ * cos (min d π) at hdist
    rw [min_eq_left hd.le, hsum] at hdist
    linarith only [hdist, mul_pos (mul_pos hr hv) hcos]
  have hz : γ 0 = apex := (radius_eq_zero_iff _).mp (by rw [h₀, hD, mul_zero])
  have h := hγ.dist_zero_left hs
  change dist (γ 0) (γ s) = s * D at h
  rw [hD, mul_zero] at h
  exact (dist_eq_zero.mp h).symm.trans hz

theorem energy_convex_on_chord {γ : ℝ → T.Cone} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ T.energy (γ t)) := by
  obtain ⟨L, hL, hlip⟩ := T.energy_lipschitz
  have hc : LipschitzWith ⟨L,hL⟩ T.energy := LipschitzWith.of_dist_le_mul hlip
  apply SHKCharacterisation.convexOn_Icc_of_local_midpoint (hc.continuous.comp_continuousOn hγ.continuousOn)
  intro t ht
  simp only [Function.comp_apply]
  rcases he : γ t with ⟨a | q⟩
  · cases a
    change γ t = apex at he
    refine ⟨1, one_pos, fun h _ ha hb ↦ ?_⟩
    change T.energy apex ≤ (T.energy (γ (t-h)) + T.energy (γ (t+h)))/2
    rw [T.constant_of_apex_interior hγ ht he ha, T.constant_of_apex_interior hγ ht he hb]
    linarith
  change γ t = PhysicalCone.positive q at he
  let G := T.graph.finiteMetricLink
  rcases G.cover q.1 with hvertex | ⟨i,hi⟩
  · obtain ⟨v,hv⟩ := hvertex
    change Bool at v
    refine ⟨1, one_pos, fun h _ ha hb ↦ ?_⟩
    have hmid := radialCoord_midpoint q hγ ha hb (by rwa [show (t-h+(t+h))/2=t by ring])
    rw [← hv] at hmid
    let c : ℝ := if (v : Bool) = true then -1 else T.C
    have ha' := T.supports_vertex v (γ (t-h))
    have hb' := T.supports_vertex v (γ (t+h))
    change c * radialCoord (.vertex v : T.graph.Point) (γ (t-h)) ≤ T.energy (γ (t-h)) at ha'
    change c * radialCoord (.vertex v : T.graph.Point) (γ (t+h)) ≤ T.energy (γ (t+h)) at hb'
    have hval : T.energy (PhysicalCone.positive q) = q.2.val * c := by
      change q.2.val * T.profile q.1 = q.2.val * c
      rw [← hv]
      cases v <;> rfl
    change T.energy (PhysicalCone.positive q) ≤ _
    rw [hval]
    linarith only [ha',hb',congrArg (c * ·) hmid]
  · simpa only [he, PhysicalCone.positive] using G.midpoint_near_interior i T.short.le (T.convex_on_page i) hγ
      (Ioo_subset_Icc_self ht) q he hi

end CurvatureSign.GraphCone.ThetaBook
