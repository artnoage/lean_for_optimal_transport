module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith

/-!
# A metric variational principle

A descending sequence of almost minimizers in nested closed sets yields a point satisfying
a linear distance penalty on a complete metric space.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology

/-- Ekeland's variational inequality for a real-valued lower semicontinuous function bounded
below. The starting point also controls the displacement to the point supplied by the theorem. -/
theorem exists_dist_penalty_min {X : Type*} [MetricSpace X] [CompleteSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hb : BddBelow (range f)) (b : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x + ε * dist b x ≤ f b ∧ ∀ y, f x ≤ f y + ε * dist x y := by
  classical
  let S := fun x : X ↦ {y | f y + ε * dist x y ≤ f x}
  have self (x : X) : x ∈ S x := by simp [S]
  have trans {x y z : X} (hxy : y ∈ S x) (hyz : z ∈ S y) : z ∈ S x := by
    change f y + ε * dist x y ≤ f x at hxy
    change f z + ε * dist y z ≤ f y at hyz
    change f z + ε * dist x z ≤ f x
    linarith only [hxy, hyz, mul_le_mul_of_nonneg_left (dist_triangle x y z) hε.le]
  have closed (x : X) : IsClosed (S x) :=
    (hf.add ((continuous_const.mul (continuous_const.dist continuous_id)).lowerSemicontinuous)
      ).isClosed_preimage (f x)
  let tol := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n
  have htend : Tendsto tol atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have almost (n : ℕ) (x : X) : ∃ y ∈ S x, f y < sInf (f '' S x) + tol n := by
    have ht : 0 < tol n := pow_pos (by norm_num) n
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Nonempty.image f ⟨x, self x⟩)
      (lt_add_of_pos_right (sInf (f '' S x)) ht)
    exact ⟨y, hy, h⟩
  choose step hmem hcost using almost
  let u : ℕ → X := Nat.rec b (fun n x ↦ step n x)
  have nested (n m : ℕ) (hnm : n ≤ m) : u m ∈ S (u n) := by
    induction m, hnm using Nat.le_induction with
    | base => exact self _
    | succ m _ ih => exact trans ih (hmem m (u m))
  have below (n : ℕ) {y : X} (hy : y ∈ S (u n)) : f (u (n + 1)) < f y + tol n := by
    exact (hcost n (u n)).trans_le
      (add_le_add_left (csInf_le (hb.mono (image_subset_range _ _)) ⟨y, hy, rfl⟩) _)
  have hC : CauchySeq u := by
    apply Metric.cauchySeq_iff'.2
    intro δ hδ
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (mul_pos hε hδ))).exists
    refine ⟨n + 1, fun m hm ↦ ?_⟩
    have h := nested (n + 1) m hm
    change f (u m) + ε * dist (u (n + 1)) (u m) ≤ f (u (n + 1)) at h
    have hs := below n (nested n m (by omega))
    rw [dist_comm]
    exact (mul_lt_mul_iff_right₀ hε).mp (by linarith only [h, hs, hn])
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  have hxS (n : ℕ) : x ∈ S (u n) :=
    (closed _).mem_of_tendsto hx (eventually_atTop.2 ⟨n, nested n⟩)
  refine ⟨x, hxS 0, fun y ↦ ?_⟩
  by_cases hy : y ∈ S x
  · have hxy : f x ≤ f y := by
      suffices f x ≤ f y + 0 by simpa using this
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.add htend)
      filter_upwards with n
      have h := hxS (n + 1)
      change f x + ε * dist (u (n + 1)) x ≤ f (u (n + 1)) at h
      linarith only [h, below n (trans (hxS n) hy),
        mul_nonneg hε.le (dist_nonneg (x := u (n + 1)) (y := x))]
    exact hxy.trans (le_add_of_nonneg_right (mul_nonneg hε.le dist_nonneg))
  · exact le_of_lt (lt_of_not_ge hy)

end CurvatureSign
