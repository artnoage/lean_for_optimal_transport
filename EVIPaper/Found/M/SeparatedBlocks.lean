module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-! Author: codex. Separated positive-volume test sets inside a compact convex body. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Metric
open scoped ENNReal

/-- The induced measure on a compact subset of a Hausdorff space is finite. -/
theorem finiteMeasure_comap_compact {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y) [IsFiniteMeasureOnCompacts m]
    {K : Set Y} (hK : IsCompact K) : IsFiniteMeasure (m.comap ((↑) : K → Y)) := by
  constructor
  rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_univ, Subtype.range_coe]
  exact hK.measure_lt_top

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A convex body with diameter above the HK cutoff has two interior points
strictly farther apart than that cutoff. (codex) -/
theorem exists_separated_interior_points {K : Set Y} (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < diam K) :
    ∃ x ∈ interior K, ∃ y ∈ interior K, Real.pi / 2 < dist x y := by
  have hd : diam (interior K) = diam K := by
    unfold diam
    rw [← ediam_closure (s := interior K), hconv.closure_interior_eq_closure_of_nonempty_interior hopen,
      ediam_closure]
  by_contra! hall
  exact (not_le_of_gt (hd.symm ▸ hdiam)) (diam_le_of_forall_dist_le (half_pos Real.pi_pos).le hall)

/-- A compact convex body of diameter greater than π/2 has normalized blocks of
arbitrarily large height separated pointwise by more than π/2. -/
theorem exists_separated_blocks_of_diam [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (m : Measure Y) [m.IsAddHaarMeasure]
    {K : Set Y} (hK : IsCompact K) (hconv : Convex ℝ K) (hopen : (interior K).Nonempty)
    (hdiam : Real.pi / 2 < diam K) (r : ℝ) (hr : 0 < r) :
    let ν := m.comap ((↑) : K → Y)
    ∃ A B : Set K, MeasurableSet A ∧ MeasurableSet B ∧ ν A ≠ 0 ∧ ν B ≠ 0 ∧
      (∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) ∧ r ≤ (ν.real A)⁻¹ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_separated_interior_points hconv hopen hdiam
  let : Nontrivial Y := ⟨⟨x, y, dist_pos.mp ((half_pos Real.pi_pos).trans hxy)⟩⟩
  let δ := (dist x y - Real.pi / 2) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsingle : m {x} < ENNReal.ofReal r⁻¹ := by simpa using ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)
  obtain ⟨O, hxO, hO, hsmall⟩ := ({x} : Set Y).exists_isOpen_lt_of_lt _ hsingle
  let U := (interior K ∩ ball x δ) ∩ O
  let V := interior K ∩ ball y δ
  have hU : IsOpen U := (isOpen_interior.inter isOpen_ball).inter hO
  have hV : IsOpen V := isOpen_interior.inter isOpen_ball
  have hxU : x ∈ U := ⟨⟨hx, mem_ball_self hδ⟩, hxO (mem_singleton x)⟩
  have hyV : y ∈ V := ⟨hy, mem_ball_self hδ⟩
  have pull (W : Set Y) (hw : W ⊆ K) :
      m.comap ((↑) : K → Y) (((↑) : K → Y) ⁻¹' W) = m W := by
    rw [comap_subtype_coe_apply hK.isClosed.measurableSet, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.mpr hw]
  have hUm := pull U (fun z hz ↦ interior_subset hz.1.1)
  have hVm := pull V (fun z hz ↦ interior_subset hz.1)
  have hmass : m U < ENNReal.ofReal r⁻¹ := lt_of_le_of_lt (measure_mono inter_subset_right) hsmall
  have hu : 0 < m U := hU.measure_pos m ⟨x, hxU⟩
  refine ⟨((↑) : K → Y) ⁻¹' U, ((↑) : K → Y) ⁻¹' V, hU.measurableSet.preimage measurable_subtype_coe,
    hV.measurableSet.preimage measurable_subtype_coe, hUm.trans_ne hu.ne',
    hVm.trans_ne (hV.measure_pos m ⟨y, hyV⟩).ne', ?_, ?_⟩
  · intro p hp q hq
    have hpx : dist (p : Y) x < δ := hp.1.2
    have hqy : dist (q : Y) y < δ := hq.2
    rw [dist_comm] at hpx
    change Real.pi / 2 < dist (p : Y) (q : Y)
    dsimp [δ] at hpx hqy
    linarith [dist_triangle x (p : Y) y, dist_triangle (p : Y) (q : Y) y]
  · rw [Measure.real, hUm]
    have hpos := ENNReal.toReal_pos hu.ne' (hmass.trans_le le_top).ne
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass.le
    rw [ENNReal.toReal_ofReal (inv_pos.mpr hr).le] at hle
    simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hr) hpos).mpr hle

/-- The moving ball and reservoir in the radial test for Theorem 3.16.
The chosen radius also keeps the one-dimensional contact angles in range. (codex) -/
theorem exists_separated_interior_balls [FiniteDimensional ℝ Y] {K : Set Y} (hconv : Convex ℝ K)
    (hopen : (interior K).Nonempty) (hdiam : Real.pi / 2 < diam K) :
    1 ≤ Module.finrank ℝ Y ∧ ∃ (x y : Y) (r : ℝ), 0 < r ∧ r ≤ Real.pi / 5 ∧
      ball x (2 * r) ⊆ interior K ∧ ball y r ⊆ interior K ∧
      ∀ p ∈ ball x (2 * r), ∀ q ∈ ball y r, Real.pi / 2 < dist p q := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_separated_interior_points hconv hopen hdiam
  let : Nontrivial Y := ⟨⟨x, y, dist_pos.mp ((half_pos Real.pi_pos).trans hxy)⟩⟩
  obtain ⟨rx, hrx, hBx⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨ry, hry, hBy⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
  let r := min (min (rx / 2) ry) (min ((dist x y - Real.pi / 2) / 4) (Real.pi / 5))
  have hr : 0 < r := lt_min (lt_min (half_pos hrx) hry)
    (lt_min (by linarith) (by positivity))
  have hxrad : r ≤ rx / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hyrad : r ≤ ry := (min_le_left _ _).trans (min_le_right _ _)
  have hsep : r ≤ (dist x y - Real.pi / 2) / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨Module.finrank_pos, x, y, r, hr, (min_le_right _ _).trans (min_le_right _ _),
    (ball_subset_ball (by linarith : 2 * r ≤ rx)).trans hBx,
    (ball_subset_ball hyrad).trans hBy, ?_⟩
  intro p hp q hq
  have hxp : dist x p < 2 * r := (dist_comm x p).trans_lt (mem_ball.mp hp)
  have hqy : dist q y < r := mem_ball.mp hq
  linarith [dist_triangle x p y, dist_triangle p q y]

end EVIPaper
