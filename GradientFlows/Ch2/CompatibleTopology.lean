module

/- Written by codex. -/

public import GradientFlows.Ch2.Scheme

/-!
# Metric completeness from sequential compactness in a compatible topology

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), use the metric completeness
of a weakly sequentially compact set in the proof of Proposition 3.3.1, p. 70.
-/

@[expose] public section

namespace GradientFlows.IsCompatibleTopology

open Filter Set Topology

variable {X : Type*} [MetricSpace X] {σ : TopologicalSpace X}

/-- A metric Cauchy sequence converges in the metric to the weak limit of any subsequence. -/
theorem tendsto_of_cauchySeq_of_subseq (hσ : IsCompatibleTopology σ) {u : ℕ → X}
    {φ : ℕ → ℕ} {x : X} (hu : CauchySeq u) (hφ : StrictMono φ)
    (hx : Tendsto (u ∘ φ) atTop (@nhds X σ x)) :
    Tendsto u atTop (@nhds X UniformSpace.toTopologicalSpace x) := by
  refine EMetric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℕ ↦ u n) atTop (@nhds X σ (u n)) :=
    letI := σ
    tendsto_const_nhds
  have hbound : ∀ᶠ k in atTop, edist (u n) (u (φ k)) ≤ δ :=
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun k hk ↦
      (hN n hn (φ k) hk).le
  exact ((hσ.edist_le_liminf hconst hx).trans
    (liminf_le_of_frequently_le' hbound.frequently)).trans_lt hδε

/-- A set sequentially compact in a compatible topology is complete for the metric. -/
theorem isComplete_of_isSeqCompact (hσ : IsCompatibleTopology σ) {K : Set X}
    (hK : @IsSeqCompact X σ K) : IsComplete K := by
  let : TopologicalSpace X := UniformSpace.toTopologicalSpace
  apply completeSpace_coe_iff_isComplete.mp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx, φ, hφ, hlim⟩ := hK (x := fun n ↦ (u n : X)) (fun n ↦ (u n).property)
  refine ⟨⟨x, hx⟩, tendsto_subtype_rng.2 ?_⟩
  exact hσ.tendsto_of_cauchySeq_of_subseq (isometry_subtype_coe.lipschitzWith.cauchySeq_comp hu)
    hφ hlim

end GradientFlows.IsCompatibleTopology
