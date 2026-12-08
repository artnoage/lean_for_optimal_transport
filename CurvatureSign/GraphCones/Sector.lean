module

public import EVIPaper.Found.G.Planar

/-!
# Planar formulas for a graph-cone sector

A route leaving by an endpoint of an edge can reach the angular cutoff π inside the
edge. Its radially corrected cost is the negative support function of an arc translated
by its last unit vector. This gives concavity through the cutoff in a single formula.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper.Sec3

/-- Orthogonal component of a planar vector along the unit direction of angle `θ`. -/
noncomputable def component (θ : ℝ) (z : ℂ) : ℝ := cos θ * z.re + sin θ * z.im

theorem component_polar (β θ r : ℝ) : component β (polar θ r) = r * cos (θ - β) := by
  simp only [component, polar_re, polar_im, cos_sub]
  ring

theorem component_comb (θ a b : ℝ) (z w : ℂ) :
    component θ (a • z + b • w) = a * component θ z + b * component θ w := by
  simp only [component, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem arc_bdd (α : ℝ) (z : ℂ) :
    BddAbove ((fun β ↦ component β z - component α z) '' Icc 0 α) := by
  apply isCompact_Icc.bddAbove_image
  unfold component
  fun_prop

/-- Support function of the unit arc from `0` to `α`, translated by its last unit vector. -/
noncomputable def arcSupport (α : ℝ) (z : ℂ) : ℝ :=
  sSup ((fun β ↦ component β z - component α z) '' Icc 0 α)

theorem convexOn_arcSupport {α : ℝ} (hα : 0 ≤ α) : ConvexOn ℝ univ (arcSupport α) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb _
  apply csSup_le ((nonempty_Icc.mpr hα).image _)
  rintro _ ⟨β, hβ, rfl⟩
  have val (v : ℂ) : component β v - component α v ≤ arcSupport α v :=
    le_csSup (arc_bdd _ _) ⟨β, hβ, rfl⟩
  change component β (a • z + b • w) - component α (a • z + b • w) ≤ _
  simp only [component_comb]
  simp only [smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (val z) ha, mul_le_mul_of_nonneg_left (val w) hb]

/-- The point of the arc giving its support value on a sector ray has angle `min θ α`. -/
theorem arcSupport_polar {α θ r : ℝ} (hα : 0 ≤ α) (hθ : θ ∈ Icc 0 π) (hr : 0 ≤ r) :
    arcSupport α (polar θ r) = r * (cos (θ - min θ α) - cos (θ - α)) := by
  have hm : min θ α ∈ Icc 0 α := ⟨le_min hθ.1 hα, min_le_right _ _⟩
  have attained : component (min θ α) (polar θ r) - component α (polar θ r) =
      r * (cos (θ - min θ α) - cos (θ - α)) := by rw [component_polar, component_polar]; ring
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr hα).image _) ?_)
    (attained ▸ le_csSup (arc_bdd α (polar θ r)) ⟨_, hm, rfl⟩)
  rintro _ ⟨β, hβ, rfl⟩
  change component β (polar θ r) - component α (polar θ r) ≤ _
  simp only [component_polar, mul_sub]
  apply sub_le_sub_right (mul_le_mul_of_nonneg_left _ hr) _
  rcases le_total θ α with h | h
  · rw [min_eq_left h, sub_self, cos_zero]
    exact cos_le_one _
  · rw [min_eq_right h]
    exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 h) (by linarith only [hθ.2, hβ.1])
      (by linarith only [hβ.2])

/-- The corrected angular cost of a path via the initial endpoint is concave on the plane.
In sector coordinates its value is the clipped cosine expression in Theorem `t:taylor` (Section `s:graph-formula`). -/
noncomputable def endpointRoute (d s : ℝ) (z : ℂ) : ℝ := -s * arcSupport (max 0 (π - d)) z

theorem concaveOn_endpointRoute (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ univ (endpointRoute d s) := by
  refine ⟨convex_univ, ?_⟩
  intro z hz w hw a b ha hb hab
  have h := (convexOn_arcSupport (le_max_left 0 (π - d))).2 hz hw ha hb hab
  dsimp only [endpointRoute, smul_eq_mul] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h hs]

theorem endpointRoute_polar {d θ r : ℝ} (s : ℝ) (hθ : θ ∈ Icc 0 π) (hr : 0 ≤ r) :
    endpointRoute d s (polar θ r) = -s * r * (1 + cos (min π (d + θ))) := by
  unfold endpointRoute
  rw [arcSupport_polar (le_max_left _ _) hθ hr]
  by_cases hdπ : d ≤ π
  · rw [max_eq_right (sub_nonneg.2 hdπ)]
    by_cases h : d + θ ≤ π
    · rw [min_eq_left (by linarith only [h] : θ ≤ π - d), sub_self, cos_zero, min_eq_right h,
        show θ - (π - d) = (d + θ) - π by ring, cos_sub_pi]
      ring
    · rw [min_eq_right (by linarith only [h] : π - d ≤ θ), sub_self, min_eq_left (le_of_not_ge h),
        cos_pi]
      ring
  · rw [max_eq_left (by linarith only [hdπ] : π - d ≤ 0), min_eq_right hθ.1, sub_self,
      min_eq_left (by linarith only [hdπ, hθ.1] : π ≤ d + θ), cos_pi]
    ring

/-- The common piecewise-linear correction on an edge of angular length `l`. -/
noncomputable def edgeCorrection (l : ℝ) (z : ℂ) : ℝ := component (l / 2) z / cos (l / 2)

theorem edgeCorrection_boundary {l : ℝ} (hl : 0 < l) (hπ : l < π) (r : ℝ) :
    edgeCorrection l (polar 0 r) = r ∧ edgeCorrection l (polar l r) = r := by
  have hc : 0 < cos (l / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  simp only [edgeCorrection, component_polar, zero_sub, cos_neg,
    show l - l / 2 = l / 2 by ring, mul_div_cancel_right₀ _ hc.ne', and_self]

theorem edgeCorrection_polar_lower {l θ r : ℝ} (hl : 0 < l) (hπ : l < π)
    (hθ : θ ∈ Icc 0 l) (hr : 0 ≤ r) : r ≤ edgeCorrection l (polar θ r) := by
  have hc := cos_pos_of_mem_Ioo (show l / 2 ∈ Ioo (-(π / 2)) (π / 2) by
    constructor <;> linarith [pi_pos])
  have ha : |θ - l / 2| ≤ l / 2 := abs_le.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hπ, hl]) ha
  rw [cos_abs] at h
  rw [edgeCorrection, component_polar, le_div_iff₀ hc]
  exact mul_le_mul_of_nonneg_left h hr

theorem edgeCorrection_comb (l a b : ℝ) (z w : ℂ) :
    edgeCorrection l (a • z + b • w) = a * edgeCorrection l z + b * edgeCorrection l w := by
  simp only [edgeCorrection, component_comb, div_eq_mul_inv]
  ring

/-- Inward normal components of the linear correction at the two boundary rays. -/
theorem edgeCorrection_inward (l : ℝ) :
    edgeCorrection l (polar (π / 2) 1) = tan (l / 2) ∧
      edgeCorrection l (polar (l - π / 2) 1) = tan (l / 2) := by
  simp only [edgeCorrection, component_polar, one_mul, cos_pi_div_two_sub,
    show l - π / 2 - l / 2 = -(π / 2 - l / 2) by ring, cos_neg, tan_eq_sin_div_cos, and_self]

/-- Reflection exchanging the two boundary rays of a sector. -/
noncomputable def reflectSector (l : ℝ) (z : ℂ) : ℂ :=
  ⟨cos l * z.re + sin l * z.im, sin l * z.re - cos l * z.im⟩

theorem reflectSector_polar (l θ r : ℝ) :
    reflectSector l (polar θ r) = polar (l - θ) r := by
  apply Complex.ext <;> simp only [reflectSector, polar_re, polar_im, sin_sub, cos_sub] <;> ring

theorem reflectSector_comb (l a b : ℝ) (z w : ℂ) :
    reflectSector l (a • z + b • w) = a • reflectSector l z + b • reflectSector l w := by
  apply Complex.ext <;>
    simp only [reflectSector, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] <;> ring

theorem concaveOn_reflectedRoute (l d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ univ (fun z ↦ endpointRoute d s (reflectSector l z)) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  simp only [reflectSector_comb]
  exact (concaveOn_endpointRoute d hs).2 (mem_univ _) (mem_univ _) ha hb hab

/-- For an observer on the edge, the unclipped cosine uses the direct route. -/
noncomputable def directRoute (α s : ℝ) (z : ℂ) : ℝ := -s * (‖z‖ + component α z)

theorem concaveOn_directRoute (α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ univ (directRoute α s) := by
  refine ⟨convex_univ, ?_⟩
  intro z _ w _ a b ha hb hab
  have h := (convexOn_univ_norm (E := ℂ)).2 (mem_univ z) (mem_univ w) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [directRoute, component_comb, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h hs]

theorem directRoute_polar (α θ s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    directRoute α s (polar θ r) = -s * r * (1 + cos (θ - α)) := by
  rw [directRoute, norm_polar _ hr, component_polar]
  ring

end CurvatureSign.GraphCone
