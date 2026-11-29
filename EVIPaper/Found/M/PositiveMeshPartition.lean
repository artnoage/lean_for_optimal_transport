module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CellPartition

/-! Author: codex. Positive Borel partitions of arbitrarily small mesh. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Metric Filter Topology

variable {X : Type*} [MetricSpace X] {n : ℕ}

/-- The least index wins a tie between centers at the same distance. -/
private def nearestCell (c : Fin n → X) (i : Fin n) : Set X :=
  {x | (∀ j, dist x (c i) ≤ dist x (c j)) ∧
    ∀ j : {j : Fin n // j < i}, dist x (c i) < dist x (c j)}

private theorem nearestCell_measurable [MeasurableSpace X] [BorelSpace X] (c : Fin n → X)
    (i : Fin n) : MeasurableSet (nearestCell c i) := by
  simp only [nearestCell, ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le
    (continuous_id.dist continuous_const).measurable
    (continuous_id.dist continuous_const).measurable).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_lt
      (continuous_id.dist continuous_const).measurable
      (continuous_id.dist continuous_const).measurable)

private theorem nearestCell_disjoint (c : Fin n → X) {i j : Fin n} (h : i ≠ j) :
    Disjoint (nearestCell c i) (nearestCell c j) := by
  refine Set.disjoint_left.mpr fun x hi hj ↦ ?_
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact (hj.2 ⟨i, hlt⟩).not_ge (hi.1 j)
  · exact (hi.2 ⟨j, hgt⟩).not_ge (hj.1 i)

private theorem exists_mem_nearestCell (c : Fin n → X) (x : X) [Nonempty (Fin n)] :
    ∃ i, x ∈ nearestCell c i := by
  classical
  obtain ⟨j, hj⟩ := Finite.exists_min (fun j ↦ dist x (c j))
  let I := {i : Fin n // ∀ k, dist x (c i) ≤ dist x (c k)}
  have : Nonempty I := ⟨⟨j, hj⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i : I ↦ i.val)
  refine ⟨i.val, i.property, fun k ↦ (i.property k.val).lt_of_ne ?_⟩
  intro heq
  exact k.property.not_ge (hi ⟨k, fun j ↦ heq ▸ i.property j⟩)

private theorem nearestCell_pos [MeasurableSpace X] (m : Measure X) [m.IsOpenPosMeasure]
    (c : Fin n → X) (hc : Function.Injective c) (i : Fin n) : 0 < m (nearestCell c i) := by
  have hnear : ∀ᶠ x in 𝓝 (c i), ∀ j : {j : Fin n // j ≠ i}, dist x (c i) < dist x (c j) := by
    refine eventually_all.mpr fun j ↦
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds ?_
    simpa using dist_pos.mpr (hc.ne j.property.symm)
  apply Measure.measure_pos_of_mem_nhds m
  refine hnear.mono fun x hx ↦ ⟨fun j ↦ ?_, fun j ↦ hx ⟨j, j.property.ne⟩⟩
  by_cases h : j = i
  · simp [h]
  · exact (hx ⟨j, h⟩).le

/-- Any open-positive reference on a compact metric space admits finite Borel partitions
of arbitrarily small mesh. The cells cover every point, including ties at their boundaries. -/
theorem exists_positiveCellPartition_small [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [m.IsOpenPosMeasure] {ε : ℝ} (hε : 0 < ε) :
    ∃ p : PositiveCellPartition m, ∀ i ⦃x y⦄, x ∈ p.cell i → y ∈ p.cell i → dist x y ≤ ε := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ (X := X)).finite_cover_balls (half_pos hε)
  let _ := hs.fintype
  let e := (Fintype.equivFin s).symm
  let c : Fin (Fintype.card s) → X := fun i ↦ (e i).val
  have hc : Function.Injective c := Subtype.val_injective.comp e.injective
  have hnear (x : X) : ∃ j, dist x (c j) < ε / 2 := by
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
    refine ⟨e.symm ⟨v, hv⟩, ?_⟩
    simpa [c] using hx
  let p : PositiveCellPartition m := {
    size := Fintype.card s
    cell := nearestCell c
    measurable := nearestCell_measurable c
    disjoint := fun ⦃_ _⦄ h ↦ nearestCell_disjoint c h
    cover := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨j, _⟩ := hnear x
      have : Nonempty (Fin (Fintype.card s)) := ⟨j⟩
      exact mem_iUnion.mpr (exists_mem_nearestCell c x)
    positive := nearestCell_pos m c hc }
  refine ⟨p, fun i x y hx hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := hnear x
  obtain ⟨k, hk⟩ := hnear y
  have hxi := (hx.1 j).trans_lt hj
  have hyi := (hy.1 k).trans_lt hk
  have hxy := dist_triangle x (c i) y
  rw [dist_comm (c i) y] at hxy
  linarith

end EVIPaper
