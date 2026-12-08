module

public import CurvatureSign.GraphCones.Vertex

/-!
# Straight development of ambient chords on a page

The spatial points and the parameter are those of the original metric geodesic.
The planar segment formula follows from its two endpoint distances.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

namespace LinkEdge

noncomputable def planar (E : LinkEdge Γ) (p : PhysicalCone Γ) : ℂ :=
  polar (dist (E.arc 0) (baseWithDefault (E.arc 0) p)) (radius p)

/-- Every point of a page, including its boundary, has a canonical planar coordinate. -/
def inPage (E : LinkEdge Γ) (p : PhysicalCone Γ) : Prop :=
  baseWithDefault (E.arc 0) p ∈ E.points

theorem planar_spec (E : LinkEdge Γ) (hπ : E.length ≤ π) {p : PhysicalCone Γ} (hp : E.inPage p) :
    E.planar p ∈ closedSector E.length ∧ E.chart (E.planar p) = p ∧ ‖E.planar p‖ = radius p := by
  obtain ⟨θ, hθ, he⟩ := hp
  have hd : dist (E.arc 0) (baseWithDefault (E.arc 0) p) = θ := by
    rw [← he, E.arclength _ ⟨le_rfl, E.positive.le⟩ _ hθ, zero_sub, abs_neg, abs_of_nonneg hθ.1]
  unfold planar
  rw [hd]
  refine ⟨polar_mem_closedSector hπ (radius_nonneg _) hθ, ?_, norm_polar _ (radius_nonneg _)⟩
  rw [E.chart_polar (radius_nonneg _) ⟨hθ.1, hθ.2.trans hπ⟩, he, rayPoint_coords]

theorem dist_planar (E : LinkEdge Γ) (hπ : E.length ≤ π) {p r : PhysicalCone Γ}
    (hp : E.inPage p) (hr : E.inPage r) : dist (E.planar p) (E.planar r) = dist p r := by
  obtain ⟨hp', hep, _⟩ := E.planar_spec hπ hp
  obtain ⟨hr', her, _⟩ := E.planar_spec hπ hr
  rw [← E.dist_chart hπ hp' hr', hep, her]

/-- Even when a global geodesic has a competing route, its points lying on the same
isometric page as both endpoints are the corresponding straight-segment points. -/
theorem planar_on_chord (E : LinkEdge Γ) (hπ : E.length ≤ π) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h₀ : E.inPage (γ 0)) (h₁ : E.inPage (γ 1)) (h : E.inPage (γ t)) :
    E.planar (γ t) = seg (E.planar (γ 0)) (E.planar (γ 1)) t := by
  have hl := hγ.dist_zero_left ht
  have hr := hγ.dist_one_right ht
  rw [← E.dist_planar hπ h₀ h, ← E.dist_planar hπ h₀ h₁] at hl
  rw [← E.dist_planar hπ h h₁, ← E.dist_planar hπ h₀ h₁] at hr
  simpa only [AffineMap.lineMap_apply_module, seg] using eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hl hr

end LinkEdge

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

theorem eventually_inPage (i : G.Edge) (q : Γ × Ioi (0 : ℝ)) (hq : q.1 ∈ (G.edge i).interiorPoints) :
    ∀ᶠ p in 𝓝 (positive q), (G.edge i).inPage p := by
  let E := G.edge i
  have h := (continuousAt_base_positive (E.arc 0) q).tendsto ((G.edge_open i).mem_nhds hq)
  change ∀ᶠ p in 𝓝 (positive q), baseWithDefault (E.arc 0) p ∈ E.interiorPoints at h
  exact h.mono fun _ hp ↦ E.interior_subset hp

end FiniteMetricLink

/-- Every metric cone chord with endpoints in the closed apex ball stays in that ball. -/
theorem radius_on_chord_le {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {R : ℝ}
    (h₀ : radius (γ 0) ≤ R) (h₁ : radius (γ 1) ≤ R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    radius (γ t) ≤ R := by
  have hR := (radius_nonneg _).trans h₀
  apply (sq_le_sq₀ (radius_nonneg _) hR).mp
  rw [radius_sq_on_segment hγ ht]
  have h0 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (radius_nonneg _) hR).mpr h₀) (sub_nonneg.mpr ht.2)
  have h1 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (radius_nonneg _) hR).mpr h₁) ht.1
  linarith only [h0, h1, mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (dist (γ 0) (γ 1)))]

theorem FiniteMetricLink.split_lip_chord (G : FiniteMetricLink Γ)
    (hshort : ∀ i, (G.edge i).length < π) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : PhysicalCone Γ) (γ : ℝ → PhysicalCone Γ), IsGeodesic γ →
      radius w ≤ R → radius (γ 0) ≤ R → radius (γ 1) ≤ R →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        |G.incoming w (γ a) - G.incoming w (γ b)| ≤ L * dist (γ a) (γ b) ∧
        |G.outgoing w (γ a) - G.outgoing w (γ b)| ≤ L * dist (γ a) (γ b) := by
  obtain ⟨L, hL, h⟩ := G.split_lip_ball hshort hR
  exact ⟨L, hL, fun w γ hγ hw h₀ h₁ a ha b hb ↦
    h w (γ a) (γ b) hw (radius_on_chord_le hγ h₀ h₁ ha) (radius_on_chord_le hγ h₀ h₁ hb)⟩

end CurvatureSign.GraphCone
