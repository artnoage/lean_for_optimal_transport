module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# Lusin's theorem

Used in Step 1 of the sufficiency part of AGS Theorem 6.1.4 (p. 137: "without loss of generality
`Γ = ⋃ Γ_k` with `Γ_k` compact and `c|Γ_k` continuous").

* `GradientFlows.exists_isClosed_continuousOn` — **Lusin's theorem**: a measurable `f : Z → ℝ` on a
  pseudometrizable Borel space with a finite measure is continuous on a closed set whose
  complement has measure `< ε`. For each set `U` of a countable basis of `ℝ`, closed sets `F_U`
  inside `f⁻¹ U` and `G_U` inside its complement almost exhaust them; on `F = ⋂ (F_U ∪ G_U)` the
  preimage `f⁻¹ U` is the relatively open `F \ G_U`.
* `GradientFlows.exists_monotone_isCompact_continuousOn` — for a tight finite measure and a conull
  measurable `S`, an increasing sequence of compact subsets of `S` on which `f` is continuous,
  with conull union.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GradientFlows

variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.PseudoMetrizableSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- **Lusin's theorem.** -/
theorem exists_isClosed_continuousOn (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℝ}
    (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F : Set Z, IsClosed F ∧ μ Fᶜ < ε ∧ ContinuousOn f F := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
  have : Countable b := hbc.to_subtype
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε b
  have hpieces : ∀ U : b, ∃ H : Set Z, IsClosed H ∧ μ Hᶜ < δ U ∧
      ∃ G : Set Z, IsClosed G ∧ G ⊆ (f ⁻¹' U)ᶜ ∧ H ⊆ f ⁻¹' U ∪ G := by
    intro U
    have hA : MeasurableSet (f ⁻¹' U) := hf (hb.isOpen U.2).measurableSet
    have hh : δ U / 2 ≠ 0 := (ENNReal.div_pos (hδ0 U).ne' ENNReal.ofNat_ne_top).ne'
    obtain ⟨F₁, hF₁A, hF₁c, hF₁⟩ := hA.exists_isClosed_sdiff_lt (measure_ne_top μ _) hh
    obtain ⟨G, hGA, hGc, hG⟩ := hA.compl.exists_isClosed_sdiff_lt (measure_ne_top μ _) hh
    refine ⟨F₁ ∪ G, hF₁c.union hGc, ?_, G, hGc, hGA, union_subset_union_left _ hF₁A⟩
    have hcompl : (F₁ ∪ G)ᶜ ⊆ (f ⁻¹' U \ F₁) ∪ ((f ⁻¹' U)ᶜ \ G) := by
      intro x hx
      simp only [mem_compl_iff, mem_union, not_or] at hx
      by_cases hxA : x ∈ f ⁻¹' U
      · exact Or.inl ⟨hxA, hx.1⟩
      · exact Or.inr ⟨hxA, hx.2⟩
    calc μ (F₁ ∪ G)ᶜ ≤ μ (f ⁻¹' U \ F₁) + μ ((f ⁻¹' U)ᶜ \ G) :=
          (measure_mono hcompl).trans (measure_union_le _ _)
      _ < δ U / 2 + δ U / 2 := ENNReal.add_lt_add hF₁ hG
      _ = δ U := ENNReal.add_halves _
  choose H hHc hHμ G hGc hGA hHG using hpieces
  refine ⟨⋂ U, H U, isClosed_iInter hHc, ?_, ?_⟩
  · rw [compl_iInter]
    exact (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun U ↦ (hHμ U).le).trans_lt hδ)
  · refine hb.continuousOn_iff.2 fun t ht ↦ ⟨(G ⟨t, ht⟩)ᶜ, (hGc _).isOpen_compl, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_iInter]
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨fun hxG ↦ hGA ⟨t, ht⟩ hxG hx, hxF⟩
    · rintro ⟨hxG, hxF⟩
      rcases hHG ⟨t, ht⟩ (hxF ⟨t, ht⟩) with h | h
      · exact ⟨h, hxF⟩
      · exact absurd h hxG

/-- **Lusin's theorem, compact form**: for a tight finite measure, a measurable `f` and a
conull measurable `S`, there are compact sets `L 0 ⊆ L 1 ⊆ ⋯ ⊆ S` with conull union on each of
which `f` is continuous. -/
theorem exists_monotone_isCompact_continuousOn [T2Space Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (hμ : IsTightMeasureSet {μ}) {f : Z → ℝ} (hf : Measurable f) {S : Set Z}
    (hS : MeasurableSet S) (hS0 : μ Sᶜ = 0) :
    ∃ L : ℕ → Set Z, Monotone L ∧ (∀ m, IsCompact (L m)) ∧ (∀ m, L m ⊆ S) ∧
      (∀ m, ContinuousOn f (L m)) ∧ μ (⋃ m, L m)ᶜ = 0 := by
  set ε : ℕ → ℝ≥0∞ := fun m ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ with hεdef
  have hε0 : ∀ m, ε m ≠ 0 := fun m ↦ ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hpiece : ∀ m, ∃ J : Set Z, IsCompact J ∧ J ⊆ S ∧ ContinuousOn f J ∧ μ Jᶜ ≤ 3 * ε m := by
    intro m
    obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hμ (ε m)
      (pos_iff_ne_zero.2 (hε0 m))
    obtain ⟨F, hFc, hFμ, hfF⟩ := exists_isClosed_continuousOn μ hf (hε0 m)
    obtain ⟨G, hGS, hGc, hGμ⟩ := hS.exists_isClosed_sdiff_lt (measure_ne_top μ _) (hε0 m)
    refine ⟨K ∩ F ∩ G, (hK.inter_right hFc).inter_right hGc, fun x hx ↦ hGS hx.2,
      hfF.mono fun x hx ↦ hx.1.2, ?_⟩
    have hG' : μ Gᶜ ≤ ε m := by
      calc μ Gᶜ ≤ μ Sᶜ + μ (S \ G) := by
            refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
            by_cases hxS : x ∈ S
            · exact Or.inr ⟨hxS, hx⟩
            · exact Or.inl hxS
        _ ≤ ε m := by rw [hS0, zero_add]; exact hGμ.le
    calc μ (K ∩ F ∩ G)ᶜ ≤ μ Kᶜ + μ Fᶜ + μ Gᶜ := by
          rw [compl_inter, compl_inter]
          exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ε m + ε m + ε m := add_le_add (add_le_add (hKμ μ rfl) hFμ.le) hG'
      _ = 3 * ε m := by ring
  choose J hJc hJS hJf hJμ using hpiece
  refine ⟨accumulate J, monotone_accumulate, isCompact_accumulate hJc, fun m x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx
    exact hJS j hj
  · intro m
    induction m with
    | zero => simpa [accumulate] using hJf 0
    | succ m ih =>
      rw [accumulate_succ]
      exact ih.union_of_isClosed (hJf (m + 1)) (isCompact_accumulate hJc m).isClosed
        (hJc (m + 1)).isClosed
  · have hle : ∀ m, μ (⋃ m, accumulate J m)ᶜ ≤ 3 * ε m := fun m ↦
      (measure_mono (compl_subset_compl.2 ((subset_accumulate (s := J) (x := m)).trans
        (subset_iUnion (accumulate J) m)))).trans (hJμ m)
    have hlim : Tendsto (fun m ↦ 3 * ε m) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul
        ((ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1))
        (Or.inr ENNReal.ofNat_ne_top) (a := 3)
      simpa [hεdef, Function.comp_def] using h
    exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

end GradientFlows
