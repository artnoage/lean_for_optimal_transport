module

/- Written by codex. -/

public import GradientFlows.Ch2.Diagonal
public import GradientFlows.Ch2.CompatibleTopology

/-!
# Pointwise compactness with an asymptotic modulus of continuity

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Proposition 3.3.1,
pp. 69–70. The time space can be any separable space. Pointwise sequential compactness
suffices, so the result also applies on an unbounded interval with local sublevel bounds.
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology
open scoped ENNReal

variable {X I : Type*} [m : MetricSpace X] {σ : TopologicalSpace X}
  [TopologicalSpace I] [TopologicalSpace.SeparableSpace I]

/-- Lower semicontinuity of the distance transfers an asymptotic modulus to any two
simultaneous sequential limits, including limits along a further subsequence. -/
private theorem edist_le_of_asymptotic_modulus (hσ : IsCompatibleTopology σ)
    {u v : ℕ → X} {x y : X} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hx : Tendsto (u ∘ k) atTop (@nhds X σ x)) (hy : Tendsto (v ∘ k) atTop (@nhds X σ y))
    {w : ℝ≥0∞} (h : limsup (fun n ↦ edist (u n) (v n)) atTop ≤ w) : edist x y ≤ w :=
  (hσ.edist_le_liminf hx hy).trans <| (liminf_le_limsup (u := fun n ↦ edist (u (k n)) (v (k n))) (f := atTop)).trans <|
    (hk.limsup_comp_le_limsup (u := fun n ↦ edist (u n) (v n))).trans h

/-- Refined Ascoli–Arzelà under relative pointwise sequential compactness. `K t` specifies
where the cluster values at time `t` lie. The limit satisfies the original two-time bound
at every pair of times and is metric-continuous at every time outside `C`. -/
theorem refinedAscoli_of_pointwise (hσ : IsCompatibleTopology σ) (u : ℕ → I → X)
    {K : I → Set X} (hK : ∀ t (k : ℕ → ℕ), StrictMono k → ∃ x ∈ K t, ∃ j : ℕ → ℕ,
      StrictMono j ∧ Tendsto (fun n ↦ u (k (j n)) t) atTop (@nhds X σ x))
    {ω : I → I → ℝ≥0∞} (hω : ∀ s t, limsup (fun n ↦ edist (u n s) (u n t)) atTop ≤ ω s t)
    {C : Set I} (hC : C.Countable)
    (hvan : ∀ t ∉ C, Tendsto (fun s ↦ ω s t) (𝓝[≠] t) (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (v : I → X), StrictMono k ∧ (∀ t, v t ∈ K t) ∧
      (∀ t, Tendsto (fun n ↦ u (k n) t) atTop (@nhds X σ (v t))) ∧
      (∀ s t, edist (v s) (v t) ≤ ω s t) ∧
      ∀ t ∉ C, @ContinuousAt I X _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace v t := by
  classical
  let : TopologicalSpace X := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨D₀, hcnt, hdense⟩ := TopologicalSpace.exists_countable_dense I
  let D := D₀ ∪ C
  have : Countable D := (hcnt.union hC).to_subtype
  have hD : Dense D := hdense.mono subset_union_left
  let P (s : D) (f : Filter ℕ) := ∃ x : X, Tendsto (fun n ↦ u n s.val) f (@nhds X σ x)
  obtain ⟨k, hk, hconv⟩ := exists_subseq_forall_of_countable P
    (fun _ _ _ h ⟨x, hx⟩ ↦ ⟨x, hx.mono_left h⟩) (by
      intro s k hk
      obtain ⟨x, _, j, hj, hx⟩ := hK s k hk
      exact ⟨j, hj, x, tendsto_map' hx⟩)
  have onD (s : I) (hs : s ∈ D) : ∃ z, Tendsto (fun n ↦ u (k n) s) atTop (@nhds X σ z) := by
    obtain ⟨z, hz⟩ := hconv ⟨s, hs⟩
    exact ⟨z, tendsto_map'_iff.1 hz⟩
  choose v hv j hj hvlim using fun t ↦ hK t k hk
  -- A cluster value is determined by the common limits on the dense set.
  have unique (t : I) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) {y : X}
      (hy : Tendsto (fun n ↦ u (k (g n)) t) atTop (@nhds X σ y)) : y = v t := by
    by_cases ht : t ∈ D
    · obtain ⟨z, hz⟩ := onD t ht
      let := σ
      let := hσ.t2
      exact (tendsto_nhds_unique hy (hz.comp hg)).trans
        (tendsto_nhds_unique (hz.comp (hj t).tendsto_atTop) (hvlim t))
    have htC : t ∉ C := fun h ↦ ht (Or.inr h)
    have : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hD t)
    have hb : ∀ᶠ s in 𝓝[D] t, edist y (v t) ≤ ω s t + ω s t := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨z, hz⟩ := onD s hs
      have hyz : edist z y ≤ ω s t := edist_le_of_asymptotic_modulus hσ
        (u := fun n ↦ u n s) (v := fun n ↦ u n t) (k := k ∘ g)
        (hk.tendsto_atTop.comp hg) (hz.comp hg) hy (hω s t)
      have hzv : edist z (v t) ≤ ω s t := edist_le_of_asymptotic_modulus hσ
        (u := fun n ↦ u n s) (v := fun n ↦ u n t) (k := k ∘ j t)
        (hk.tendsto_atTop.comp (hj t).tendsto_atTop) (hz.comp (hj t).tendsto_atTop)
        (hvlim t) (hω s t)
      exact (edist_triangle_left y (v t) z).trans (add_le_add hyz hzv)
    have hsub : D ⊆ {t}ᶜ := fun s hs he ↦ ht ((Set.mem_singleton_iff.mp he) ▸ hs)
    have hzero := (hvan t htC).mono_left (nhdsWithin_mono t hsub)
    have hle := le_of_tendsto_of_tendsto tendsto_const_nhds (hzero.add hzero) hb
    exact edist_eq_zero.mp (le_bot_iff.mp (by simpa using hle))
  have hlim (t : I) : Tendsto (fun n ↦ u (k n) t) atTop (@nhds X σ (v t)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨b, hb, hnb⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨y, _, c, hc, hy⟩ := hK t (k ∘ ns ∘ b) (hk.comp hnb)
    have heq := unique t ((hns.comp hb.tendsto_atTop).comp hc.tendsto_atTop) hy
    exact ⟨b ∘ c, heq ▸ hy⟩
  have hdist (s t : I) := edist_le_of_asymptotic_modulus hσ
    (u := fun n ↦ u n s) (v := fun n ↦ u n t) hk.tendsto_atTop (hlim s) (hlim t) (hω s t)
  refine ⟨k, v, hk, hv, hlim, hdist, fun t ht ↦ ?_⟩
  apply continuousAt_iff_punctured_nhds.mpr
  apply tendsto_iff_edist_tendsto_0.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hvan t ht)
    (fun _ ↦ bot_le) (fun s ↦ hdist s t)

/-- **AGS Proposition 3.3.1.** A sequence in one weakly sequentially compact set, with
asymptotic modulus vanishing jointly at regular times, converges pointwise along a subsequence. -/
theorem refinedAscoli (hσ : IsCompatibleTopology σ) {K : Set X} (hK : @IsSeqCompact X σ K)
    (u : ℕ → I → X) (hu : ∀ n t, u n t ∈ K) {ω : I → I → ℝ≥0∞}
    (hω : ∀ s t, limsup (fun n ↦ edist (u n s) (u n t)) atTop ≤ ω s t)
    {C : Set I} (hC : C.Countable)
    (hvan : ∀ t ∉ C, Tendsto (fun z : I × I ↦ ω z.1 z.2) (𝓝[≠] (t,t)) (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (v : I → X), StrictMono k ∧ (∀ t, v t ∈ K) ∧
      (∀ t, Tendsto (fun n ↦ u (k n) t) atTop (@nhds X σ (v t))) ∧
      (∀ s t, edist (v s) (v t) ≤ ω s t) ∧
      ∀ t ∉ C, @ContinuousAt I X _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace v t :=
  refinedAscoli_of_pointwise hσ u (fun t k _ ↦ hK (x := fun n ↦ u (k n) t) (fun n ↦ hu (k n) t))
    hω hC (fun t ht ↦ (hvan t ht).comp <| tendsto_nhdsWithin_iff.2
      ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        (show ∀ᶠ s in 𝓝[≠] t, s ≠ t from self_mem_nhdsWithin).mono
          fun _ hs he ↦ hs (congrArg Prod.fst he)⟩)

end GradientFlows
