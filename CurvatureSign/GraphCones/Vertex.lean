module

public import CurvatureSign.GraphCones.RadialFrame

/-!
# Supporting inequalities at a positive-radius vertex

Near a vertex the incident linear correction is its radial projection plus the inward
component times the tangent of the half opening angle. The finite maximum of inverse
slopes therefore pays the transverse observer component on every incident page.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

private theorem profile_at_start {l : ℝ} (hl : 0 < l) (hπ : l < π) (θ : ℝ) :
    unitProfile l θ = cos θ + tan (l / 2) * sin θ := by
  have hc : 0 < cos (l / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  rw [unitProfile, cos_sub, tan_eq_sin_div_cos]
  field_simp

private theorem profile_at_end {l : ℝ} (hl : 0 < l) (hπ : l < π) (θ : ℝ) :
    unitProfile l θ = cos (l - θ) + tan (l / 2) * sin (l - θ) := by
  rw [← profile_at_start hl hπ (l - θ)]
  simp only [unitProfile, show l - θ - l / 2 = -(θ - l / 2) by ring, cos_neg]

private theorem isolated_vertex (v : Γ) :
    ∃ δ > 0, δ ≤ π / 2 ∧ ∀ u ∈ G.vertices, u ≠ v → δ ≤ dist v u := by
  let V := G.vertices \ {v}
  have hclosed : IsClosed V := (G.vertices_finite.subset sdiff_subset).isClosed
  have hv : v ∈ Vᶜ := fun h ↦ h.2 (mem_singleton v)
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl v hv
  refine ⟨min ε (π / 2), lt_min hε (half_pos pi_pos), min_le_right _ _, ?_⟩
  intro u hu hn
  have hve : u ∈ V := ⟨hu, by simpa only [mem_singleton_iff] using hn⟩
  by_contra! h
  apply hB (show u ∈ Metric.ball v ε from ?_) hve
  rw [Metric.mem_ball, dist_comm u v]
  exact h.trans_le (min_le_left _ _)

/-- Quantitative lower support in the link near each vertex, including degree-one vertices
and a graph with one vertex and no edges. -/
theorem vertex_profile_support (hshort : ∀ i, (G.edge i).length < π)
    {v : Γ} (hv : v ∈ G.vertices) :
    ∃ δ > 0, δ ≤ π / 2 ∧ ∀ u, dist v u < δ →
      sin (dist v u) ≤ G.coefficient * (G.height u - cos (dist v u)) := by
  obtain ⟨δ, hδ, hπ, hiso⟩ := G.isolated_vertex v
  refine ⟨δ, hδ, hπ, ?_⟩
  intro u hu
  rcases G.cover u with hvertex | ⟨i, θ, hθ, rfl⟩
  · have he : u = v := by
      by_contra hn
      exact (not_lt_of_ge (hiso u hvertex hn)) hu
    simp [he, G.height_vertex hv]
  let E := G.edge i
  have ht : θ ∈ Icc 0 E.length := ⟨hθ.1.le, hθ.2.le⟩
  have hinc : v ∈ E.points := by
    by_contra ho
    have h₀ : E.arc 0 ≠ v := fun h ↦ ho ⟨0, ⟨le_rfl, E.positive.le⟩, h⟩
    have h₁ : E.arc E.length ≠ v := fun h ↦ ho ⟨_, ⟨E.positive.le, le_rfl⟩, h⟩
    have hdist := G.dist_edge_outside i ht ho
    rw [dist_comm v] at hu
    rw [hdist] at hu
    rcases min_lt_iff.mp hu with h | h
    · have hfar := hiso _ (G.ends i).1 h₀
      rw [dist_comm v] at hfar
      linarith only [h, ht.1, hfar]
    · have hfar := hiso _ (G.ends i).2 h₁
      rw [dist_comm v] at hfar
      linarith only [h, ht.2, hfar]
  have hint : v ∉ E.interiorPoints := fun h ↦ Set.disjoint_left.mp (G.no_vertex i) hv h
  have hf : G.height (E.arc θ) =
      cos (dist v (E.arc θ)) + tan (E.length / 2) * sin (dist v (E.arc θ)) := by
    rw [G.height_arc _ (hshort i) ht]
    rcases E.cases_mem hinc with h | h | h
    · rw [h, E.arclength _ ⟨le_rfl, E.positive.le⟩ _ ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact profile_at_start E.positive (hshort i) _
    · rw [h, E.arclength _ ⟨E.positive.le, le_rfl⟩ _ ht, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact profile_at_end E.positive (hshort i) _
    · exact (hint h).elim
  have hs := sin_nonneg_of_nonneg_of_le_pi (dist_nonneg (x := v) (y := E.arc θ))
    (hu.le.trans (hπ.trans (by linarith [pi_pos])))
  change _ ≤ G.coefficient * (G.height (E.arc θ) - _)
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_right (G.one_le_coefficient_tan i (hshort i)) hs]

theorem incoming_at_vertex (q : Γ × Ioi (0 : ℝ)) (hv : q.1 ∈ G.vertices) (w : PhysicalCone Γ) :
    G.incoming w (positive q) = radius w * (1 + G.coefficient) * q.2 := by
  change radius w * ((q.2 : ℝ) + G.coefficient * (q.2 * G.height q.1)) = _
  rw [G.height_vertex hv]
  ring

/-- Affine lower and upper supports for both pieces at a vertex. The incoming lower
bound retains the full unsigned normal component needed for the angle estimate. -/
theorem vertex_supports (hshort : ∀ i, (G.edge i).length < π) (q : Γ × Ioi (0 : ℝ))
    (hv : q.1 ∈ G.vertices) (w : PhysicalCone Γ) :
    ∀ᶠ p in 𝓝 (positive q),
      radius w * ((1 + G.coefficient) * radialCoord q.1 p + normalCoord q.1 p) ≤ G.incoming w p ∧
      cosineCost w p - G.incoming w p ≤
        -(radialCoord q.1 w + radius w * (1 + G.coefficient)) * radialCoord q.1 p := by
  obtain ⟨δ, hδ, hπ, hs⟩ := G.vertex_profile_support hshort hv
  have near : ∀ᶠ p in 𝓝 (positive q), dist q.1 (baseWithDefault q.1 p) < δ := by
    have h := (continuousAt_base_positive q.1 q).tendsto (Metric.ball_mem_nhds q.1 hδ)
    change ∀ᶠ p in 𝓝 (positive q), dist (baseWithDefault q.1 p) q.1 < δ at h
    simpa only [dist_comm q.1] using h
  filter_upwards [near] with p hp
  have hangle : rayAngle q.1 p = dist q.1 (baseWithDefault q.1 p) :=
    min_eq_left (hp.le.trans (hπ.trans (by linarith [pi_pos])))
  have hl := hs _ hp
  have hc := G.correction_rayPoint (baseWithDefault q.1 p) (radius_nonneg p)
  rw [rayPoint_coords] at hc
  have hin : radius w * ((1 + G.coefficient) * radialCoord q.1 p + normalCoord q.1 p) ≤
      G.incoming w p := by
    rw [incoming, hc]
    apply mul_le_mul_of_nonneg_left _ (radius_nonneg w)
    have hr := radialCoord_le q.1 p
    simp only [radialCoord, normalCoord, hangle] at hr ⊢
    linarith only [hr, mul_le_mul_of_nonneg_left hl (radius_nonneg p)]
  have hout := cosineCost_upper q.1 w p (hangle ▸ hp.le.trans hπ)
  exact ⟨hin, by linarith only [hout, hin]⟩

end CurvatureSign.GraphCone.FiniteMetricLink
