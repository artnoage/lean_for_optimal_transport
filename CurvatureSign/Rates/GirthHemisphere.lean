module

public import CurvatureSign.Rates.GirthCut

/-!
# A closed hemisphere cannot contain a simple cycle when the girth exceeds π

Near every point of a finite metric graph, distance to a fixed centre has
unit absolute slope on every incident half-edge. At a farthest point of a
simple closed curve this gives two distinct shortest approaches.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper.Sec2
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ]

private theorem abs_profile_local (t k : ℝ) :
    ∃ δ > 0, ∀ s, |s-t| < δ → |(|s-k| - |t-k|)| = |s-t| := by
  rcases lt_trichotomy t k with h | he | h
  · refine ⟨k-t, sub_pos.mpr h, fun s hs ↦ ?_⟩
    have hsk : s-k ≤ 0 := by linarith only [(abs_lt.mp hs).2]
    rw [abs_of_nonpos hsk, abs_of_nonpos (sub_nonpos.mpr h.le)]
    rw [show -(s-k) - -(t-k) = -(s-t) by ring, abs_neg]
  · subst k
    exact ⟨1, zero_lt_one, fun s _ ↦ by simp⟩
  · refine ⟨t-k, sub_pos.mpr h, fun s hs ↦ ?_⟩
    have hks : 0 ≤ s-k := by linarith only [(abs_lt.mp hs).1]
    rw [abs_of_nonneg hks, abs_of_nonneg (sub_nonneg.mpr h.le), sub_sub_sub_cancel_right]

private theorem tent_eq_abs (L A B s : ℝ) :
    min (s+A) (L-s+B) = (L+A+B)/2 - |s-(L+B-A)/2| := by
  by_cases h : s ≤ (L+B-A)/2
  · rw [min_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    ring

private theorem FiniteMetricLink.edge_distance_profile (G : FiniteMetricLink Γ)
    (i : G.Edge) (c : Γ) :
    ∃ k : ℝ, ∀ s ∈ Icc 0 (G.edge i).length, ∀ t ∈ Icc 0 (G.edge i).length,
      |dist ((G.edge i).arc s) c - dist ((G.edge i).arc t) c| = |(|s-k| - |t-k|)| := by
  let E := G.edge i
  by_cases hc : c ∈ E.points
  · obtain ⟨k, hk, rfl⟩ := hc
    exact ⟨k, fun s hs t ht ↦ by rw [E.arclength _ hs _ hk, E.arclength _ ht _ hk]⟩
  let A := dist (E.arc 0) c
  let B := dist (E.arc E.length) c
  refine ⟨(E.length+B-A)/2, fun s hs t ht ↦ ?_⟩
  rw [G.dist_edge_outside i hs hc, G.dist_edge_outside i ht hc, tent_eq_abs, tent_eq_abs]
  change |((E.length+A+B)/2 - |s-(E.length+B-A)/2|) -
      ((E.length+A+B)/2 - |t-(E.length+B-A)/2|)| = _
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Local unit absolute slope on the full graph, including vertex rays and
interior points with two tied routes. -/
theorem FiniteMetricLink.eventually_abs_dist_sub (G : FiniteMetricLink Γ) (c z : Γ) :
    ∀ᶠ y in 𝓝 z, |dist y c - dist z c| = dist y z := by
  let : Finite G.Edge := G.finite
  have hedge (i : G.Edge) : ∀ᶠ y in 𝓝 z, y ∈ (G.edge i).points →
      |dist y c - dist z c| = dist y z := by
    let E := G.edge i
    by_cases hz : z ∈ E.points
    · obtain ⟨t, ht, rfl⟩ := hz
      obtain ⟨k, hprofile⟩ := G.edge_distance_profile i c
      obtain ⟨δ, hδ, hloc⟩ := abs_profile_local t k
      filter_upwards [Metric.ball_mem_nhds (E.arc t) hδ] with y hy
      rintro ⟨s, hs, rfl⟩
      rw [Metric.mem_ball, E.arclength _ hs _ ht] at hy
      rw [hprofile s hs t ht, hloc s hy, E.arclength _ hs _ ht]
    · filter_upwards [E.compact.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact fun he ↦ (hy he).elim
  have hv : IsClosed (G.vertices \ {z}) := (G.vertices_finite.subset sdiff_subset).isClosed
  have hz : z ∉ G.vertices \ {z} := fun h ↦ h.2 (mem_singleton z)
  filter_upwards [hv.isOpen_compl.mem_nhds hz, eventually_all.mpr hedge] with y hy he
  rcases G.cover y with hyV | ⟨i, hi⟩
  · have hyz : y = z := by
      by_contra hn
      exact hy ⟨hyV, fun hs ↦ hn (mem_singleton_iff.mp hs)⟩
    simp [hyz]
  · exact he i ((G.edge i).interior_subset hi)

/-- From either side of a farthest point of a simple loop one can reach the
same small positive distance from that point, at two different points of the
loop. This also covers a maximum at the identified endpoints. -/
theorem simple_loop_two_near_points {p : ℝ → Γ} (hp : ContinuousOn p (Icc 0 2))
    (hends : p 0 = p 2) (hinj : InjOn p (Ico 0 2))
    {z : Γ} (hz : z ∈ p '' Icc 0 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ p '' Icc 0 2, ∃ v ∈ p '' Icc 0 2, u ≠ v ∧ dist u z = dist v z ∧ dist u z < δ := by
  obtain ⟨t, ht, hz⟩ := hz
  have hsplit : ∃ k ∈ Ioo (0 : ℝ) 2, (p 0 = z ∧ p k ≠ z) ∨ (p 0 ≠ z ∧ p k = z) := by
    by_cases h₀ : p 0 = z
    · refine ⟨1, by norm_num, Or.inl ⟨h₀, ?_⟩⟩
      intro he
      have h := hinj (by norm_num : (0 : ℝ) ∈ Ico 0 2) (by norm_num : (1 : ℝ) ∈ Ico 0 2)
        (h₀.trans he.symm)
      norm_num at h
    · have htl : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ h₀ (h ▸ hz))
      have htr : t < 2 := lt_of_le_of_ne ht.2 (fun h ↦ h₀ (hends.trans (h ▸ hz)))
      exact ⟨t, ⟨htl, htr⟩, Or.inr ⟨h₀, hz⟩⟩
  obtain ⟨k, hk, hkz⟩ := hsplit
  let f (s : ℝ) := dist (p s) z
  have hc : Continuous (fun y : Γ ↦ dist y z) := continuous_id.dist continuous_const
  have hf : ContinuousOn f (Icc 0 2) := hc.comp_continuousOn hp
  have h₁ : ContinuousOn f (Icc 0 k) := hf.mono (Icc_subset_Icc le_rfl hk.2.le)
  have h₂ : ContinuousOn f (Icc k 2) := hf.mono (Icc_subset_Icc hk.1.le le_rfl)
  have hfe : f 2 = f 0 := congrArg (dist · z) hends.symm
  have hit : ∃ ρ < δ, (∃ s ∈ Ioo 0 k, f s = ρ) ∧ ∃ t ∈ Ioo k 2, f t = ρ := by
    rcases hkz with ⟨hzero, hother⟩ | ⟨hother, hzero⟩
    · have hz₀ : f 0 = 0 := dist_eq_zero.mpr hzero
      obtain ⟨ρ, hρ, hρm⟩ := exists_between (lt_min hδ (dist_pos.mpr hother))
      have hr : ρ ∈ Ioo (f 0) (f k) := ⟨by rwa [hz₀], hρm.trans_le (min_le_right _ _)⟩
      exact ⟨ρ, hρm.trans_le (min_le_left _ _), intermediate_value_Ioo hk.1.le h₁ hr,
        intermediate_value_Ioo' hk.2.le h₂ (hfe ▸ hr)⟩
    · have hzk : f k = 0 := dist_eq_zero.mpr hzero
      obtain ⟨ρ, hρ, hρm⟩ := exists_between (lt_min hδ (dist_pos.mpr hother))
      have hr : ρ ∈ Ioo (f k) (f 0) := ⟨by rwa [hzk], hρm.trans_le (min_le_right _ _)⟩
      exact ⟨ρ, hρm.trans_le (min_le_left _ _), intermediate_value_Ioo' hk.1.le h₁ hr,
        intermediate_value_Ioo hk.2.le h₂ (hfe ▸ hr)⟩
  obtain ⟨ρ, hρ, ⟨s, hs, hsf⟩, q, hq, hqf⟩ := hit
  have hsI : s ∈ Ico (0 : ℝ) 2 := ⟨hs.1.le, hs.2.trans hk.2⟩
  have hqI : q ∈ Ico (0 : ℝ) 2 := ⟨(hk.1.trans hq.1).le, hq.2⟩
  exact ⟨p s, ⟨s, Ico_subset_Icc_self hsI, rfl⟩, p q, ⟨q, Ico_subset_Icc_self hqI, rfl⟩,
    fun he ↦ (hs.2.trans hq.1).ne (hinj hsI hqI he), hsf.trans hqf.symm, hsf.trans_lt hρ⟩

/-- A closed ball containing a simple closed curve bounds the girth by
twice its radius, even if the curve attains its maximum at a graph vertex. -/
theorem FiniteMetricLink.girth_le_of_loop_in_ball (G : FiniteMetricLink Γ) {c : Γ} {R : ℝ}
    {p : ℝ → Γ} (hp : ContinuousOn p (Icc 0 2)) (hends : p 0 = p 2)
    (hinj : InjOn p (Ico 0 2)) (hball : ∀ t ∈ Icc (0 : ℝ) 2, dist (p t) c ≤ R) :
    linkGirth Γ ≤ ENNReal.ofReal (2*R) := by
  let K := p '' Icc (0 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hp
  have hne : K.Nonempty := ⟨p 0, ⟨0, by norm_num, rfl⟩⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
    (f := fun y ↦ dist y c)
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (G.eventually_abs_dist_sub c z)
  obtain ⟨u, hu, v, hv, huv, hlevel, hnear⟩ := simple_loop_two_near_points hp hends hinj hz hδ
  have descend {y : Γ} (hy : y ∈ K) (hnear : dist y z < δ) :
      dist c y + dist y z = dist c z := by
    have h : |dist y c-dist z c| = dist y z := hB hnear
    rw [abs_of_nonpos (sub_nonpos.mpr (hmax hy))] at h
    rw [dist_comm c y, dist_comm c z]
    linarith only [h]
  obtain ⟨γ, η, hγ, hη, hne⟩ := distinct_geodesics_of_two_descents G.geodesic
    (descend hu hnear) (descend hv (hlevel ▸ hnear)) hlevel huv
  obtain ⟨t, ht, rfl⟩ := hz
  apply (linkGirth_le_two_dist hγ hη hne).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [dist_comm c]
  linarith only [hball t ht]

theorem FiniteMetricLink.no_loop_in_hemisphere (G : FiniteMetricLink Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {c : Γ} {p : ℝ → Γ}
    (hp : ContinuousOn p (Icc 0 2)) (hends : p 0 = p 2) (hinj : InjOn p (Ico 0 2)) :
    ∃ t ∈ Icc (0 : ℝ) 2, π / 2 < dist (p t) c := by
  by_contra! h
  have hsmall := G.girth_le_of_loop_in_ball hp hends hinj h
  rw [show 2*(π/2) = π by ring] at hsmall
  exact hg.not_ge hsmall

/-- Two shortest paths with the same endpoints inside a closed hemisphere
agree if both of their images are contained there. Other ambient shortest
paths may leave that hemisphere. -/
theorem FiniteMetricLink.paths_eq_in_hemisphere (G : FiniteMetricLink Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {c x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, dist (γ t) c ≤ π/2)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, dist (η t) c ≤ π/2) : EqOn γ η (Icc 0 1) := by
  by_contra hne
  obtain ⟨p, hcont, hp, hinj, hsub, _⟩ := simple_loop_of_distinct_geodesics hγ hη hne
  obtain ⟨t, ht, hfar⟩ := G.no_loop_in_hemisphere (c := c) hg hcont hp hinj
  rcases hsub ⟨t, ht, rfl⟩ with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · exact hfar.not_ge (he ▸ h₁ s hs)
  · exact hfar.not_ge (he ▸ h₂ s hs)

end CurvatureSign.GraphCone
