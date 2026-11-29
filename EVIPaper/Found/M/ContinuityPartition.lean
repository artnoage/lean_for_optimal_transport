module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Finite continuity partitions for narrow convergence. Author: codex.
The cell construction follows antigravity's F1 §37.2. The finite-measure Portmanteau
proof adapts antigravity's normalization argument, including its zero-mass case. -/

@[expose] public section

namespace EVIPaper.FiniteMeasureOps

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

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

/-- Narrow convergence gives convergence of the mass of every continuity set. -/
theorem tendsto_apply_of_null_frontier {Ω ι : Type*} {L : Filter ι}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {μ : FiniteMeasure Ω} {μs : ι → FiniteMeasure Ω} (hlim : Tendsto μs L (𝓝 μ))
    {E : Set Ω} (hnull : μ (frontier E) = 0) :
    Tendsto (fun i ↦ μs i E) L (𝓝 (μ E)) := by
  by_cases h0 : μ = 0
  · subst h0
    have hmass : Tendsto (fun i ↦ (μs i).mass) L (𝓝 0) := by
      simpa using hlim.mass
    exact NNReal.tendsto_coe.mp <| squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun i ↦ NNReal.coe_le_coe.mpr ((μs i).apply_le_mass E)) (NNReal.tendsto_coe.mpr hmass)
  · have hmu_ne : (μ : Measure Ω) ≠ 0 := fun hm ↦ h0 (FiniteMeasure.toMeasure_injective hm)
    have : Nonempty Ω :=
      (nonempty_of_measure_ne_zero (mt Measure.measure_univ_eq_zero.mp hmu_ne)).to_type
    have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hlim h0
    have hnull_norm : μ.normalize (frontier E) = 0 := by
      rw [μ.normalize_eq_of_nonzero h0, hnull, mul_zero]
    have hE_norm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm hnull_norm
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hlim.mass.mul hE_norm

end EVIPaper.FiniteMeasureOps
