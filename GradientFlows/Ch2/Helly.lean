module

/- Written by codex. -/

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-!
# Helly selection for antitone functions

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Lemma 3.3.3, p. 70.
The time domain may be any subset of the real line, including an unbounded interval.
-/

@[expose] public section

namespace GradientFlows

open Set Filter TopologicalSpace Topology

/-- A subset of a second-countable linearly ordered space has a countable cofinal subset. -/
private theorem exists_countable_cofinal_subset {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [SecondCountableTopology α] [ClosedIicTopology α] (s : Set α) :
    ∃ d : Set α, d.Countable ∧ d ⊆ s ∧ ∀ x ∈ s, ∃ y ∈ d, x ≤ y := by
  by_cases h : ∃ a, IsGreatest s a
  · obtain ⟨a, ha, hmax⟩ := h
    exact ⟨{a}, countable_singleton _, singleton_subset_iff.mpr ha,
      fun x hx ↦ ⟨a, rfl, hmax hx⟩⟩
  obtain ⟨d, hc, hsub, hcl⟩ := exists_countable_dense_subset s
  refine ⟨d, hc, hsub, fun x hx ↦ ?_⟩
  have he : ∃ y ∈ s, x < y := by
    by_contra! hle
    exact h ⟨x, hx, fun y hy ↦ hle y hy⟩
  obtain ⟨y, hy, hxy⟩ := he
  obtain ⟨z, hxz, hz⟩ := mem_closure_iff.mp (hcl hy) (Ioi x) isOpen_Ioi hxy
  exact ⟨z, hz, hxz.le⟩

/-- **Helly's selection theorem** (AGS Lemma 3.3.3). A sequence of antitone functions into a
compact second-countable linear order has a pointwise convergent subsequence
with antitone limit. In particular this applies to `EReal` on `[0, T]` or `[0, ∞)`. -/
theorem helly_selection {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [CompactSpace β]
    (u : ℕ → α → β) (hu : ∀ n, Antitone (u n)) :
    ∃ (k : ℕ → ℕ) (f : α → β), StrictMono k ∧ Antitone f ∧
      ∀ x, Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x)) := by
  classical
  -- First take a common ultrafilter limit at all times.
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let f (x : α) := (U.map (fun n ↦ u n x)).lim
  have hlim (x : α) : Tendsto (fun n ↦ u n x) U (𝓝 (f x)) :=
    (U.map (fun n ↦ u n x)).le_nhds_lim
  have hf : Antitone f := fun _ _ hxy ↦
    le_of_tendsto_of_tendsto' (hlim _) (hlim _) (fun n ↦ hu n hxy)
  -- Take countably many test times, cofinal or coinitial in the strict level sets of `f`.
  obtain ⟨q, hq, htop⟩ := exists_countable_generateFrom_Ioi_Iio β
  let : Countable q := hq.to_subtype
  choose L hLc hLsub hL using fun c : q ↦
    exists_countable_cofinal_subset {x | c.val < f x}
  choose R hRc hRsub hR using fun c : q ↦
    exists_countable_cofinal_subset (α := αᵒᵈ) {x | f x < c.val}
  let D : Set α := (⋃ c, L c) ∪ (⋃ c, R c)
  have hD : D.Countable := (countable_iUnion hLc).union (countable_iUnion hRc)
  let : Countable D := hD.to_subtype
  have hcluster : MapClusterPt (fun x : D ↦ f x) atTop (fun n (x : D) ↦ u n x) :=
    mapClusterPt_iff_ultrafilter.mpr
      ⟨U, Ultrafilter.of_le _, tendsto_pi_nhds.mpr fun x ↦ hlim x⟩
  obtain ⟨k, hk, htest⟩ := hcluster.tendsto_subseq
  have hDlim (x : α) (hx : x ∈ D) : Tendsto (fun n ↦ u (k n) x) atTop (𝓝 (f x)) :=
    tendsto_pi_nhds.mp htest ⟨x, hx⟩
  -- Monotonicity transfers the strict bounds at the test times to every time.
  refine ⟨k, f, hk, hf, fun x ↦ ?_⟩
  rw [htop, tendsto_nhds_generateFrom_iff]
  rintro _ ⟨b, hb, rfl | rfl⟩ hbx
  · let v : q := ⟨b, hb⟩
    obtain ⟨y, hy, hxy⟩ := hL v x hbx
    have hb' : b < f y := hLsub v hy
    exact ((hDlim y (Or.inl (mem_iUnion_of_mem v hy))).eventually (eventually_gt_nhds hb')).mono
      fun n hn ↦ hn.trans_le (hu (k n) hxy)
  · let v : q := ⟨b, hb⟩
    obtain ⟨y, hy, hyx⟩ := hR v x hbx
    have hb' : f y < b := hRsub v hy
    exact ((hDlim y (Or.inr (mem_iUnion_of_mem v hy))).eventually (eventually_lt_nhds hb')).mono
      fun n hn ↦ (hu (k n) hyx).trans_lt hn

end GradientFlows
