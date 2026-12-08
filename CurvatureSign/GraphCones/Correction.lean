module

public import CurvatureSign.GraphCones.Page

/-!
# A single correction on the whole graph cone

The unit-radius profile equals one at the vertices. Its degree-one extension recovers
the linear correction in every isometric page chart.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

noncomputable def unitProfile (l θ : ℝ) : ℝ := cos (θ - l / 2) / cos (l / 2)

theorem edgeCorrection_as_profile (l θ r : ℝ) :
    edgeCorrection l (polar θ r) = r * unitProfile l θ := by
  simp only [edgeCorrection, component_polar, unitProfile, mul_div_assoc]

/-- Every direction on at most one open edge uses its edge profile. Vertices use one. -/
noncomputable def height (u : Γ) : ℝ := by
  classical
  exact if h : ∃ i, u ∈ (G.edge i).interiorPoints then
    let E := G.edge h.choose
    unitProfile E.length (dist (E.arc 0) u)
  else 1

theorem height_vertex {u : Γ} (hu : u ∈ G.vertices) : G.height u = 1 := by
  have h : ¬∃ i, u ∈ (G.edge i).interiorPoints := by
    rintro ⟨i, hi⟩
    exact Set.disjoint_left.mp (G.no_vertex i) hu hi
  simp [height, h]

theorem height_arc (i : G.Edge) (hπ : (G.edge i).length < π)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (G.edge i).length) :
    G.height ((G.edge i).arc θ) = unitProfile (G.edge i).length θ := by
  let E := G.edge i
  have hbound := edgeCorrection_boundary E.positive hπ 1
  simp only [edgeCorrection_as_profile, one_mul] at hbound
  rcases hθ.1.eq_or_lt with h | hp
  · rw [← h, G.height_vertex (G.ends i).1]
    exact hbound.1.symm
  rcases hθ.2.eq_or_lt with h | hq
  · rw [h, G.height_vertex (G.ends i).2]
    exact hbound.2.symm
  have hi : E.arc θ ∈ E.interiorPoints := ⟨θ, ⟨hp, hq⟩, rfl⟩
  have h : ∃ j, E.arc θ ∈ (G.edge j).interiorPoints := ⟨i, hi⟩
  have eqi : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (G.disjoint _ _ hn) h.choose_spec hi
  change G.height (E.arc θ) = _
  simp only [height, dite_eq_left h, eqi]
  rw [E.arclength _ ⟨le_rfl, E.positive.le⟩ _ hθ, zero_sub, abs_neg, abs_of_nonneg hθ.1]

/-- Finite maximum of the inverse inward slopes, extended by zero to the edgeless graph. -/
noncomputable def coefficient : ℝ := max 0 (⨆ i : G.Edge, (tan ((G.edge i).length / 2))⁻¹)

theorem coefficient_nonneg : 0 ≤ G.coefficient := le_max_left _ _

theorem one_le_coefficient_tan (i : G.Edge) (hπ : (G.edge i).length < π) :
    1 ≤ G.coefficient * tan ((G.edge i).length / 2) := by
  let : Finite G.Edge := G.finite
  let f := fun j : G.Edge ↦ (tan ((G.edge j).length / 2))⁻¹
  have h : f i ≤ G.coefficient := (le_ciSup (finite_range f).bddAbove i).trans (le_max_right _ _)
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos (G.edge i).positive)
    (show (G.edge i).length / 2 < π / 2 by linarith)
  calc 1 = f i * tan ((G.edge i).length / 2) := (inv_mul_cancel₀ ht.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h ht.le

/-- Uniform bound for the values and the edgewise Lipschitz constants of the profile. -/
noncomputable def profileBound : ℝ := max 1 (⨆ i : G.Edge, (cos ((G.edge i).length / 2))⁻¹)

theorem one_le_profileBound : 1 ≤ G.profileBound := le_max_left _ _

theorem inv_cos_le_profileBound (i : G.Edge) :
    (cos ((G.edge i).length / 2))⁻¹ ≤ G.profileBound := by
  let : Finite G.Edge := G.finite
  let f := fun j : G.Edge ↦ (cos ((G.edge j).length / 2))⁻¹
  exact (le_ciSup (finite_range f).bddAbove i).trans (le_max_right _ _)

theorem height_bounds (hshort : ∀ i, (G.edge i).length < π) (u : Γ) :
    1 ≤ G.height u ∧ G.height u ≤ G.profileBound := by
  rcases G.cover u with hu | ⟨i, θ, hθ, rfl⟩
  · rw [G.height_vertex hu]
    exact ⟨le_rfl, G.one_le_profileBound⟩
  let E := G.edge i
  have ht : θ ∈ Icc 0 E.length := ⟨hθ.1.le, hθ.2.le⟩
  rw [G.height_arc i (hshort i) ht]
  have hl := edgeCorrection_polar_lower E.positive (hshort i) ht (show (0 : ℝ) ≤ 1 by norm_num)
  rw [edgeCorrection_as_profile, one_mul] at hl
  refine ⟨hl, le_trans ?_ (G.inv_cos_le_profileBound i)⟩
  have hc : 0 < cos (E.length / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [E.positive, pi_pos], by linarith [hshort i]⟩
  simpa only [unitProfile, div_eq_mul_inv, one_mul] using
    (mul_le_mul_of_nonneg_right (cos_le_one (θ - E.length / 2)) (inv_nonneg.mpr hc.le))

/-- The continuous gluing candidate B, given in positive-radius coordinates. -/
noncomputable def correction (p : PhysicalCone Γ) : ℝ :=
  p.raw.elim (fun _ ↦ 0) (fun q ↦ (q.2 : ℝ) * G.height q.1)

theorem correction_rayPoint (u : Γ) {r : ℝ} (hr : 0 ≤ r) :
    G.correction (rayPoint u r) = r * G.height u := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayPoint, correction, apex]
  · rw [rayPoint, unitLift, scale_positive hr]
    change (r * 1) * G.height u = _
    rw [mul_one]

theorem correction_chart (i : G.Edge) (hπ : (G.edge i).length < π)
    {z : ℂ} (hz : z ∈ closedSector (G.edge i).length) :
    G.correction ((G.edge i).chart z) = edgeCorrection (G.edge i).length z := by
  let E := G.edge i
  change G.correction (rayPoint (E.arc z.arg) ‖z‖) = _
  rw [G.correction_rayPoint _ (norm_nonneg _), G.height_arc i hπ
    (arg_mem_of_mem_closedSector E.positive hz), ← edgeCorrection_as_profile, ← eq_polar_arg_norm]

noncomputable def incoming (w p : PhysicalCone Γ) : ℝ :=
  radius w * (radius p + G.coefficient * G.correction p)

noncomputable def outgoing (w p : PhysicalCone Γ) : ℝ :=
  dist p w ^ 2 / 2 - G.incoming w p

theorem incoming_chart (i : G.Edge) (hπ : (G.edge i).length < π) (w : PhysicalCone Γ)
    {z : ℂ} (hz : z ∈ closedSector (G.edge i).length) :
    G.incoming w ((G.edge i).chart z) =
      pageIncoming (G.edge i).length G.coefficient (radius w) z := by
  rw [incoming, G.correction_chart i hπ hz, LinkEdge.chart, rayPoint, radius_scale (norm_nonneg _),
    radius_unitLift, mul_one]
  rfl

theorem convexOn_incoming_chart (i : G.Edge) (hπ : (G.edge i).length < π) (w : PhysicalCone Γ) :
    ConvexOn ℝ (closedSector (G.edge i).length) (fun z ↦ G.incoming w ((G.edge i).chart z)) := by
  apply ((convexOn_pageIncoming _ _ (radius_nonneg w)).subset (subset_univ _)
    (convex_closedSector _)).congr
  exact fun _ hz ↦ (G.incoming_chart i hπ w hz).symm

theorem concaveOn_outgoing_chart (i : G.Edge) (hπ : (G.edge i).length < π) (w : PhysicalCone Γ) :
    ConcaveOn ℝ (closedSector (G.edge i).length) (fun z ↦
      G.outgoing w ((G.edge i).chart z) - ‖z‖ ^ 2 / 2) := by
  apply (G.concaveOn_pageOutgoing i hπ.le G.coefficient w).congr
  intro z hz
  simp only [outgoing, G.incoming_chart i hπ w hz]

end CurvatureSign.GraphCone.FiniteMetricLink
