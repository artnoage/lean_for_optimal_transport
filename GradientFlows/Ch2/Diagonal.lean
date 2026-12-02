module

/- Written by codex. -/

public import Mathlib.Topology.Sequences

/-!
# Diagonal extraction for countably many subsequence conditions
-/

@[expose] public section

namespace GradientFlows

open Filter Set

/-- Suppose each condition on a subsequence filter can be met by refining any subsequence,
and is preserved under further refinement. One strictly increasing subsequence then meets
all countably many conditions. The target filters need no countability assumption. -/
theorem exists_subseq_forall_of_countable {ι : Type*} [Countable ι]
    (P : ι → Filter ℕ → Prop)
    (hmono : ∀ i ⦃f g⦄, f ≤ g → P i g → P i f)
    (hrefine : ∀ i (k : ℕ → ℕ), StrictMono k →
      ∃ j : ℕ → ℕ, StrictMono j ∧ P i (map (k ∘ j) atTop)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, P i (map k atTop) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨id, strictMono_id, fun i ↦ isEmptyElim i⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let S := {k : ℕ → ℕ // StrictMono k}
    choose j hj hP using fun (i : ℕ) (k : S) ↦ hrefine (e i) k.val k.property
    let K : ℕ → S := Nat.rec ⟨id, strictMono_id⟩
      (fun i k ↦ ⟨k.val ∘ j i k, k.property.comp (hj i k)⟩)
    have ranges : Antitone (fun i ↦ range (K i).val) := by
      apply antitone_nat_of_succ_le
      rintro i _ ⟨n, rfl⟩
      exact ⟨j i (K i) n, rfl⟩
    let d (n : ℕ) := (K n).val n
    have hd : StrictMono d := strictMono_nat_of_lt_succ fun n ↦
      (K n).property ((Nat.lt_succ_self n).trans_le ((hj n (K n)).id_le _))
    refine ⟨d, hd, fun i ↦ ?_⟩
    obtain ⟨a, rfl⟩ := he i
    apply hmono _ (g := map (K (a+1)).val atTop) _ (hP a (K a))
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (mem_map.1 hs)
    have hlarge := hd.tendsto_atTop.eventually_ge_atTop ((K (a+1)).val N)
    apply mem_map.2
    filter_upwards [eventually_ge_atTop (a+1), hlarge] with n hn hdn
    obtain ⟨m, hm⟩ := ranges hn (mem_range_self n : d n ∈ range (K n).val)
    change (K (a+1)).val m = d n at hm
    change d n ∈ s
    rw [← hm] at hdn ⊢
    exact hN m ((K (a+1)).property.le_iff_le.mp hdn)

end GradientFlows
