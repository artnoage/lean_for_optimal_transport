/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Author: codex. Audit of the continuity partition in antigravity's F1 §37.2. -/

namespace E7PartitionReview

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-- Removing the finitely many earlier cells preserves a null frontier.
This is the disjointing step in antigravity's proof. -/
private theorem null_frontier_disjointed {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (B : ℕ → Set X) (hB : ∀ n, μ (frontier (B n)) = 0) (n : ℕ) :
    μ (frontier (disjointed B n)) = 0 := by
  rw [disjointed_eq_inter_compl]
  have hcompl : (⋂ j < n, (B j)ᶜ) = (⋃ j ∈ Finset.range n, B j)ᶜ := by
    ext x
    simp [Finset.mem_range]
  rw [hcompl]
  refine measure_mono_null ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null (hB n) ?_)
  rw [frontier_compl]
  apply measure_mono_null ((Finset.finite_toSet _).frontier_biUnion_subset _)
  exact (measure_biUnion_null_iff (Finset.finite_toSet _).countable).2 fun j _ ↦ hB j

/-- Any prescribed dense sequence gives small measurable continuity cells covering the base.
Centers can therefore be fixed independently of the measure when approximating by atoms. -/
theorem exists_small_continuity_partition {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ] {xs : ℕ → X}
    (hdense : DenseRange xs) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) ∧ (∀ n, A n ⊆ Metric.ball (xs n) δ) ∧
      (∀ n, μ (frontier (A n)) = 0) ∧ (⋃ n, A n) = univ ∧
      Pairwise (fun n m ↦ Disjoint (A n) (A m)) := by
  choose r hr hnull using fun n : ℕ ↦
    exists_null_frontier_thickening μ ({xs n} : Set X) (half_lt_self hδ)
  let B (n : ℕ) := Metric.ball (xs n) (r n)
  have hcover : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hdense x (δ / 2) (half_pos hδ)
    exact mem_iUnion.mpr ⟨n, hn.trans (hr n).1⟩
  have hfrontier (n : ℕ) : μ (frontier (B n)) = 0 := by
    simpa only [B, Metric.thickening_singleton] using hnull n
  refine ⟨disjointed B, MeasurableSet.disjointed (fun n ↦ ?_), ?_,
    null_frontier_disjointed μ B hfrontier, iUnion_disjointed.trans hcover, disjoint_disjointed B⟩
  · exact Metric.isOpen_ball.measurableSet
  · exact fun n ↦ (disjointed_subset B n).trans (Metric.ball_subset_ball (hr n).2.le)

/-- With finite total mass, a finite prefix leaves arbitrarily small mass outside it. -/
theorem finite_prefix_small_remainder {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (hcover : (⋃ n, A n) = univ) (hdisj : Pairwise (fun n m ↦ Disjoint (A n) (A m)))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ N : ℕ, μ (⋃ n < N, A n)ᶜ < ε := by
  have hlim := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
    (μ := μ) (fun n ↦ (hA n).nullMeasurableSet) hdisj
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨N, ?_⟩
  have htail : (⋃ i ≥ N, A i) = (⋃ i < N, A i)ᶜ := by
    simpa only [mem_Iio, compl_Iio, mem_Ici] using
      (biUnion_compl_eq_of_pairwise_disjoint_of_iUnion_eq_univ hcover hdisj (Iio N)).symm
  simpa only [Function.comp_apply, htail] using hN

/-- With only an upper bound on the radii, a dense sequence can miss the entire mass of δ₀.
All the frontiers in this example still have δ₀-measure zero. -/
theorem small_radii_can_miss_an_atom {δ : ℝ} (hδ : 0 < δ) :
    ∃ (xs r : ℕ → ℝ), DenseRange xs ∧ (∀ n, r n ∈ Ioo 0 (δ / 2)) ∧
      (∀ n, Measure.dirac (0 : ℝ) (frontier (Metric.ball (xs n) (r n))) = 0) ∧
      0 ∉ ⋃ n, Metric.ball (xs n) (r n) := by
  let Y := ({(0 : ℝ)}ᶜ : Set ℝ)
  have : Nonempty Y := ⟨⟨1, by simp [Y]⟩⟩
  obtain ⟨ys, hdense⟩ := exists_dense_seq Y
  let xs (n : ℕ) : ℝ := ys n
  have hdist (n : ℕ) : 0 < dist 0 (xs n) := by
    exact dist_pos.mpr (Ne.symm (ys n).property)
  let r (n : ℕ) := min (δ / 4) (dist 0 (xs n) / 2)
  have hlt (n : ℕ) : r n < dist 0 (xs n) :=
    (min_le_right _ _).trans_lt (half_lt_self (hdist n))
  refine ⟨xs, r, (dense_compl_singleton (0 : ℝ)).denseRange_val.comp hdense continuous_subtype_val,
    ?_, ?_, ?_⟩
  · intro n
    exact ⟨lt_min (by positivity) (half_pos (hdist n)), (min_le_left _ _).trans_lt (by linarith)⟩
  · intro n
    have hnot : 0 ∉ frontier (Metric.ball (xs n) (r n)) :=
      fun hx ↦ (hlt n).ne' (Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hx))
    rw [Measure.dirac_apply, indicator_of_notMem hnot]
  · intro hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact (hlt n).asymm (Metric.mem_ball.mp hn)

#print axioms exists_small_continuity_partition
#print axioms finite_prefix_small_remainder
#print axioms small_radii_can_miss_an_atom

end E7PartitionReview
