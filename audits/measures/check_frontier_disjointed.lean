/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

lemma measure_frontier_disjointed_eq_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (Bs : ℕ → Set X) (hnull : ∀ n, μ (frontier (Bs n)) = 0) (n : ℕ) :
    μ (frontier (disjointed Bs n)) = 0 := by
  have hsub : frontier (disjointed Bs n) ⊆ ⋃ k ≤ n, frontier (Bs k) := by
    rw [disjointed_eq_inter_compl]
    have heq : (⋂ j < n, (Bs j)ᶜ) = (⋃ k ∈ Finset.range n, Bs k)ᶜ := by
      ext x; simp [Finset.mem_range]
    rw [heq]
    calc
      frontier (Bs n ∩ (⋃ k ∈ Finset.range n, Bs k)ᶜ)
        ⊆ frontier (Bs n) ∪ frontier ((⋃ k ∈ Finset.range n, Bs k)ᶜ) :=
          (frontier_inter_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)
      _ = frontier (Bs n) ∪ frontier (⋃ k ∈ Finset.range n, Bs k) := by rw [frontier_compl]
      _ ⊆ frontier (Bs n) ∪ ⋃ k ∈ Finset.range n, frontier (Bs k) := by
          gcongr; exact (Finset.finite_toSet _).frontier_biUnion_subset _
      _ ⊆ ⋃ k ≤ n, frontier (Bs k) := by
          intro x hx
          rcases hx with hx | hx
          · exact mem_iUnion₂.mpr ⟨n, le_rfl, hx⟩
          · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨k, (Finset.mem_range.mp hk).le, hxk⟩
  exact measure_mono_null hsub <|
    (measure_biUnion_null_iff (Set.finite_le_nat n).countable).mpr fun k _ ↦ hnull k

theorem finiteMeasure_tendsto_apply_of_null_frontier {Ω ι : Type*} {L : Filter ι}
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
    have : Nonempty Ω := (nonempty_of_measure_ne_zero (mt Measure.measure_univ_eq_zero.mp hmu_ne)).to_type
    have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto hlim h0
    have hnull_norm : μ.normalize (frontier E) = 0 := by
      rw [μ.normalize_eq_of_nonzero h0, hnull, mul_zero]
    have hE_norm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm hnull_norm
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using hlim.mass.mul hE_norm
