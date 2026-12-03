module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# AGS §5.1: tightness, Prokhorov's theorem, Radon spaces, Le Cam's theorem

Formalises `AGS-5.1.3` (Theorem 5.1.3, p. 108), `AGS-5.1.4` (Definition 5.1.4 and (5.1.9)–(5.1.11),
p. 108) and `AGS-5.1.5` (Remark 5.1.5, pp. 108–109).

Tightness (5.1.8) is Mathlib's `MeasureTheory.IsTightMeasureSet`; narrow convergence is the
topology of `MeasureTheory.ProbabilityMeasure`.

## Main definitions
* `GradientFlows.RadonSpace X` — Definition 5.1.4: every Borel probability measure is inner regular
  with respect to compact sets on Borel sets, (5.1.9).

## Main theorems
* `GradientFlows.isCompact_closure_of_isTight`, `GradientFlows.isTight_of_isCompact_closure` —
  Prokhorov's theorem 5.1.3; the converse for every Polish space (no metric need be fixed).
* `GradientFlows.radonSpace_of_polishSpace` — Polish spaces are Radon (Ulam).
* `GradientFlows.RadonSpace.isTight` — every probability measure on a Radon space is tight.
* `GradientFlows.isTightMeasureSet_range_of_tendsto` — Le Cam's theorem (5.1.11) in the form:
  in a pseudometric space, a narrowly convergent sequence of tight probability measures with tight
  limit is uniformly tight. `GradientFlows.RadonSpace.isTightMeasureSet_range_of_tendsto` is (5.1.11).
* `GradientFlows.isTightMeasureSet_range_iff_limsup` — (5.1.10a) for sequences of tight measures.
* `GradientFlows.isTightMeasureSet_iff_exists_lintegral_le` — Remark 5.1.5, (5.1.12)–(5.1.13).
* `GradientFlows.isTightMeasureSet_of_lintegral_rpow_le` — bounded `p`-moments give tightness in a
  proper metric space (the remark after (5.1.20) for `ℝᵈ`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GradientFlows

/-! ### Theorem 5.1.3 (Prokhorov) -/

section Prokhorov

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- **Theorem 5.1.3**, direct part: a tight set of probability measures is relatively compact for
narrow convergence. Only the Hausdorff property of `X` is used. -/
theorem isCompact_closure_of_isTight [T2Space X] [BorelSpace X] {S : Set (ProbabilityMeasure X)}
    (hS : IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S}) :
    IsCompact (closure S) :=
  isCompact_closure_of_isTightMeasureSet hS

/-- **Theorem 5.1.3**, converse: on a Polish space every relatively compact set of probability
measures is tight. -/
theorem isTight_of_isCompact_closure [PolishSpace X] [BorelSpace X]
    {S : Set (ProbabilityMeasure X)} (hS : IsCompact (closure S)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure X) : Measure X) | μ ∈ S} := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact isTightMeasureSet_of_isCompact_closure hS

end Prokhorov

/-! ### Definition 5.1.4 (Radon spaces) -/

section Radon

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- **Definition 5.1.4**: `X` is a Radon space if every Borel probability measure satisfies the
compact inner approximation (5.1.9) on Borel sets. -/
def RadonSpace (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → μ.InnerRegularWRT IsCompact MeasurableSet

/-- Polish spaces are Radon spaces (Ulam's theorem). -/
theorem radonSpace_of_polishSpace [PolishSpace X] [BorelSpace X] : RadonSpace X := by
  intro μ _ s hs r hr
  obtain ⟨K, hKs, hK, hrK⟩ := innerRegular_isCompact_isClosed_measurableSet_of_finite μ hs r hr
  exact ⟨K, hKs, hK.1, hrK⟩

/-- On a Radon space every probability measure is tight. -/
theorem RadonSpace.isTight [T2Space X] [OpensMeasurableSpace X] (hX : RadonSpace X)
    (μ : Measure X) [IsProbabilityMeasure μ] : IsTightMeasureSet {μ} :=
  isTightMeasureSet_singleton_of_innerRegularWRT fun _s hs r hr ↦
    let ⟨K, hKs, hK, hrK⟩ := hX μ inferInstance hs r hr
    ⟨K, hKs, ⟨hK, hK.isClosed⟩, hrK⟩

end Radon

/-! ### Le Cam's theorem (5.1.11) -/

section LeCam

variable {X : Type*} [PseudoMetricSpace X]

/-- A compact set together with a sequence of compact sets that eventually lie in every
neighbourhood `thickening δ K` of it forms a compact set. -/
theorem isCompact_union_iUnion_of_eventually_subset_thickening {K : Set X} (hK : IsCompact K)
    {C : ℕ → Set X} (hC : ∀ n, IsCompact (C n))
    (hthick : ∀ δ > 0, ∀ᶠ n in atTop, C n ⊆ thickening δ K) :
    IsCompact (K ∪ ⋃ n, C n) := by
  classical
  refine isCompact_of_finite_subcover fun U hU hcov ↦ ?_
  obtain ⟨t₀, ht₀⟩ := hK.elim_finite_subcover U hU (subset_union_left.trans hcov)
  obtain ⟨δ, hδ, hδsub⟩ :=
    hK.exists_thickening_subset_open (isOpen_biUnion fun i _ ↦ hU i) ht₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hthick δ hδ)
  have hfin : ∀ n, ∃ t : Finset _, C n ⊆ ⋃ i ∈ t, U i := fun n ↦
    (hC n).elim_finite_subcover U hU ((subset_iUnion C n).trans (subset_union_right.trans hcov))
  choose t ht using hfin
  refine ⟨t₀ ∪ (Finset.range N).biUnion t, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht₀ hx)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hxi⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    rcases lt_or_ge n N with h | h
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht n hn)
      exact mem_iUnion₂.2 ⟨i, Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 h, hi⟩), hxi⟩
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hδsub (hN n h hn))
      exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hxi⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- A tight finite measure on a pseudometric space approximates every open set from inside by
compact sets. -/
theorem exists_isCompact_subset_measure_diff_le {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : IsTightMeasureSet {μ}) {U : Set X} (hU : IsOpen U) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ C ⊆ U, IsCompact C ∧ μ (U \ C) ≤ η := by
  obtain ⟨F, hFU, hF, hFμ⟩ := hU.measurableSet.exists_isClosed_sdiff_lt (measure_ne_top μ U)
    (ENNReal.half_pos hη.ne').ne'
  obtain ⟨K, hK, hKμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hμ (η / 2) (ENNReal.half_pos hη.ne')
  refine ⟨F ∩ K, inter_subset_left.trans hFU, hK.inter_left hF, ?_⟩
  calc μ (U \ (F ∩ K)) ≤ μ (U \ F ∪ Kᶜ) := by
        refine measure_mono fun x ⟨hxU, hx⟩ ↦ ?_
        by_cases hxF : x ∈ F
        · exact Or.inr fun hxK ↦ hx ⟨hxF, hxK⟩
        · exact Or.inl ⟨hxU, hxF⟩
    _ ≤ μ (U \ F) + μ Kᶜ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hFμ.le (hKμ μ rfl)
    _ = η := ENNReal.add_halves η

/-- **Le Cam's theorem**, the core of (5.1.11): in a pseudometric space, if `μₙ → μ` narrowly and
`μ` and every `μₙ` are tight, then `{μₙ}` is uniformly tight. -/
theorem isTightMeasureSet_range_of_tendsto {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    (hμt : IsTightMeasureSet {(μ : Measure X)})
    (hμst : ∀ n, IsTightMeasureSet {(μs n : Measure X)}) :
    IsTightMeasureSet (range fun n ↦ (μs n : Measure X)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ∞ with hεt | hεt
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ hεt ▸ le_top⟩
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  have hε42 : ε / 4 < ε / 2 := ENNReal.div_lt_div_left hε.ne' hεt (by norm_num)
  obtain ⟨K, hK, hKμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hμt (ε / 4) hε4
  -- the open neighbourhoods `U m` of `K` and their closed complements
  set U : ℕ → Set X := fun m ↦ thickening (1 / ((m : ℝ) + 1)) K with hUdef
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m ↦ by positivity
  have hFμ : ∀ m, (μ : Measure X) (U m)ᶜ < ε / 2 := fun m ↦
    lt_of_le_of_lt ((measure_mono (compl_subset_compl.2 (self_subset_thickening (hpos m) K))).trans
      (hKμ _ rfl)) hε42
  have hev : ∀ m, ∀ᶠ n in atTop, (μs n : Measure X) (U m)ᶜ < ε / 2 := fun m ↦
    eventually_lt_of_limsup_lt (lt_of_le_of_lt
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isOpen_thickening.isClosed_compl)
      (hFμ m))
  choose N hN using fun m ↦ eventually_atTop.1 (hev m)
  set mn : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun m ↦ N m ≤ n) n with hmn
  -- the compact sets `C n`
  have hC : ∀ n, ∃ C : Set X, IsCompact C ∧ (μs n : Measure X) Cᶜ ≤ ε ∧
      (N 0 ≤ n → C ⊆ U (mn n)) := by
    intro n
    by_cases h0 : N 0 ≤ n
    · have hP : N (mn n) ≤ n := Nat.findGreatest_spec (P := fun m ↦ N m ≤ n) (Nat.zero_le n) h0
      obtain ⟨C, hCU, hCc, hCμ⟩ := exists_isCompact_subset_measure_diff_le (hμst n)
        isOpen_thickening (ENNReal.half_pos hε.ne')
      refine ⟨C, hCc, ?_, fun _ ↦ hCU⟩
      calc (μs n : Measure X) Cᶜ ≤ (μs n : Measure X) (U (mn n) \ C ∪ (U (mn n))ᶜ) := by
            refine measure_mono fun x hx ↦ ?_
            by_cases hxU : x ∈ U (mn n)
            · exact Or.inl ⟨hxU, hx⟩
            · exact Or.inr hxU
        _ ≤ (μs n : Measure X) (U (mn n) \ C) + (μs n : Measure X) (U (mn n))ᶜ :=
            measure_union_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hCμ (hN (mn n) n hP).le
        _ = ε := ENNReal.add_halves ε
    · obtain ⟨C, hCc, hCμ⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (hμst n) ε hε
      exact ⟨C, hCc, hCμ _ rfl, fun h ↦ absurd h h0⟩
  choose C hCc hCμ hCU using hC
  refine ⟨K ∪ ⋃ n, C n, isCompact_union_iUnion_of_eventually_subset_thickening hK hCc ?_, ?_⟩
  · intro δ hδ
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.2 ⟨max (max (N 0) (N M)) M, fun n hn ↦ ?_⟩
    have h0 : N 0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hNM : N M ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hMn : M ≤ n := le_trans (le_max_right _ _) hn
    have hge : M ≤ mn n := Nat.le_findGreatest (P := fun m ↦ N m ≤ n) hMn hNM
    refine (hCU n h0).trans (thickening_mono ?_ K)
    refine le_trans ?_ hM.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
  · rintro _ ⟨n, rfl⟩
    exact le_trans (measure_mono (compl_subset_compl.2
      (subset_union_right.trans' (subset_iUnion C n)))) (hCμ n)

/-- **(5.1.11)** (Le Cam): in a Radon separable metric space every narrowly convergent sequence of
probability measures is tight. -/
theorem RadonSpace.isTightMeasureSet_range_of_tendsto {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (hY : RadonSpace Y) {μ : ProbabilityMeasure Y}
    {μs : ℕ → ProbabilityMeasure Y} (hμ : Tendsto μs atTop (𝓝 μ)) :
    IsTightMeasureSet (range fun n ↦ (μs n : Measure Y)) :=
  GradientFlows.isTightMeasureSet_range_of_tendsto hμ (hY.isTight _) fun _ ↦ hY.isTight _

end LeCam

/-! ### Remark 5.1.5: an integral criterion for tightness -/

section Integral

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Remark 5.1.5**, (5.1.12)–(5.1.13): a set of measures is tight iff some `φ : X → [0, ∞]` with
compact sublevels has uniformly bounded integrals. -/
theorem isTightMeasureSet_iff_exists_lintegral_le {S : Set (Measure X)} :
    IsTightMeasureSet S ↔ ∃ φ : X → ℝ≥0∞, (∀ c : ℝ≥0, IsCompact {x | φ x ≤ c}) ∧
      ∃ C : ℝ≥0, ∀ μ ∈ S, ∫⁻ x, φ x ∂μ ≤ C := by
  classical
  constructor
  · intro hS
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hS
    choose K hK hKμ using fun n : ℕ ↦ hS ((1 / 2 : ℝ≥0∞) ^ n) (ENNReal.pow_pos (by norm_num) n)
    -- increasing compacts (5.1.13)
    set L : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range (n + 1), K i with hL
    have hLc : ∀ n, IsCompact (L n) := fun n ↦
      (Finset.range (n + 1)).isCompact_biUnion fun i _ ↦ hK i
    have hKL : ∀ n, K n ⊆ L n := fun n ↦
      subset_biUnion_of_mem (u := K) (Finset.mem_range.2 (Nat.lt_succ_self n))
    have hLmono : Monotone L := fun a b hab ↦
      biUnion_subset_biUnion_left fun i hi ↦ by
        simp only [Finset.coe_range, mem_Iio] at hi ⊢; omega
    set φ : X → ℝ≥0∞ := fun x ↦ ∑' n, (L n)ᶜ.indicator 1 x with hφ
    have hmeas : ∀ n, MeasurableSet (L n)ᶜ := fun n ↦ (hLc n).isClosed.measurableSet.compl
    refine ⟨φ, fun c ↦ ?_, 2, fun μ hμ ↦ ?_⟩
    · -- sublevels lie in `L ⌊c⌋` and are closed
      have hlsc : LowerSemicontinuous φ := by
        refine lowerSemicontinuous_tsum fun n ↦ ?_
        exact (hLc n).isClosed.isOpen_compl.lowerSemicontinuous_indicator (by simp)
      refine (hLc ⌊(c : ℝ)⌋₊).of_isClosed_subset (hlsc.isClosed_preimage c) fun x hx ↦ ?_
      by_contra hxL
      set m := ⌊(c : ℝ)⌋₊
      have hsum : ∑ n ∈ Finset.range (m + 1), (L n)ᶜ.indicator (1 : X → ℝ≥0∞) x =
          ((m + 1 : ℕ) : ℝ≥0∞) := by
        rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ≥0∞)) fun n hn ↦ ?_]
        · simp
        · have : x ∉ L n := fun h ↦ hxL (hLmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) h)
          simp [indicator_of_mem (show x ∈ (L n)ᶜ from this)]
      have hge : ((m + 1 : ℕ) : ℝ≥0∞) ≤ φ x := hsum ▸ ENNReal.sum_le_tsum _
      have hx' : φ x ≤ c := hx
      have h3 : ((m + 1 : ℕ) : ℝ≥0) ≤ c := by
        have := hge.trans hx'
        rw [← ENNReal.coe_natCast] at this
        exact ENNReal.coe_le_coe.1 this
      have h4 : ((m + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast h3
      have := Nat.lt_floor_add_one (c : ℝ)
      push_cast at h4
      linarith
    · calc ∫⁻ x, φ x ∂μ = ∑' n, μ (L n)ᶜ := by
            rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hmeas n)).aemeasurable]
            exact tsum_congr fun n ↦ lintegral_indicator_one (hmeas n)
        _ ≤ ∑' n, (1 / 2 : ℝ≥0∞) ^ n := ENNReal.tsum_le_tsum fun n ↦
            (measure_mono (compl_subset_compl.2 (hKL n))).trans (hKμ n μ hμ)
        _ = 2 := by rw [ENNReal.tsum_geometric]; norm_num
        _ = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
  · rintro ⟨φ, hφc, C, hC⟩
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ∞ with hεt | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ hεt ▸ le_top⟩
    have hlsc : LowerSemicontinuous φ := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      rcases eq_or_ne y ∞ with rfl | hy
      · simp
      · show IsClosed {x | φ x ≤ y}
        have h := (hφc y.toNNReal).isClosed
        rwa [ENNReal.coe_toNNReal hy] at h
    set c : ℝ≥0 := (C / ε).toNNReal + 1 with hcdef
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by simp [hcdef]
    have hcC : (C : ℝ≥0∞) ≤ ε * c := by
      have hfin : (C : ℝ≥0∞) / ε ≠ ∞ := ENNReal.div_ne_top ENNReal.coe_ne_top hε.ne'
      calc (C : ℝ≥0∞) = ε * ((C : ℝ≥0∞) / ε) := (ENNReal.mul_div_cancel hε.ne' hεt).symm
        _ ≤ ε * c := by
            gcongr
            rw [hcdef, ENNReal.coe_add, ENNReal.coe_toNNReal hfin]
            exact le_self_add
    refine ⟨{x | φ x ≤ c}, hφc c, fun μ hμ ↦ ?_⟩
    have hmarkov := mul_meas_ge_le_lintegral₀ hlsc.measurable.aemeasurable (c : ℝ≥0∞) (μ := μ)
    have hsub : {x | φ x ≤ c}ᶜ ⊆ {x | (c : ℝ≥0∞) ≤ φ x} := fun x hx ↦ (not_le.1 (show ¬ φ x ≤ c from hx)).le
    have h1 : (c : ℝ≥0∞) * μ {x | φ x ≤ c}ᶜ ≤ ε * c :=
      ((mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans (hmarkov.trans (hC μ hμ))).trans hcC
    rw [mul_comm ε] at h1
    exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.coe_ne_top).1 h1

omit [T2Space X] [OpensMeasurableSpace X] in
/-- **(5.1.10a)**: a sequence of tight measures is uniformly tight iff for every `ε > 0` some
compact `K` has `limsup μₙ(X \ K) ≤ ε`. -/
theorem isTightMeasureSet_range_iff_limsup {μs : ℕ → Measure X}
    (hμs : ∀ n, IsTightMeasureSet {μs n}) :
    IsTightMeasureSet (range μs) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ atTop.limsup (fun n ↦ μs n Kᶜ) ≤ ε := by
  classical
  simp_rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    obtain ⟨K, hK, hKμ⟩ := h ε hε
    exact ⟨K, hK, limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ hKμ _ ⟨n, rfl⟩)⟩
  · intro h ε hε
    obtain ⟨K, hK, hKμ⟩ := h (ε / 2) (ENNReal.half_pos hε.ne')
    rcases eq_or_ne ε ∞ with hεt | hεt
    · exact ⟨∅, isCompact_empty, fun _ _ ↦ hεt ▸ le_top⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
      (lt_of_le_of_lt hKμ (ENNReal.half_lt_self hε.ne' hεt)))
    choose Kn hKn hKnμ using fun n ↦ (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (hμs n)) ε hε
    refine ⟨K ∪ ⋃ n ∈ Finset.range N, Kn n,
      hK.union ((Finset.range N).isCompact_biUnion fun n _ ↦ hKn n), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N with hn | hn
    · refine le_trans (measure_mono (compl_subset_compl.2 ?_)) (hKnμ n _ rfl)
      exact subset_union_right.trans' (subset_biUnion_of_mem (u := Kn) (Finset.mem_range.2 hn))
    · exact le_trans (measure_mono (compl_subset_compl.2 subset_union_left)) (hN n hn).le

end Integral

/-- The claim after (5.1.20), for every proper metric space (e.g. `ℝᵈ`): a family of measures with
uniformly bounded `p`-moments, `p > 0`, is tight. -/
theorem isTightMeasureSet_of_lintegral_rpow_le {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {p : ℝ} (hp : 0 < p) (x₀ : M)
    {S : Set (Measure M)} {C : ℝ≥0} (hS : ∀ μ ∈ S, ∫⁻ x, ENNReal.ofReal (dist x x₀ ^ p) ∂μ ≤ C) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_lintegral_le.2 ⟨fun x ↦ ENNReal.ofReal (dist x x₀ ^ p),
    fun c ↦ ?_, C, hS⟩
  have hcont : Continuous fun x : M ↦ ENNReal.ofReal (dist x x₀ ^ p) :=
    ENNReal.continuous_ofReal.comp ((continuous_id.dist continuous_const).rpow_const
      fun _ ↦ Or.inr hp.le)
  refine (isCompact_closedBall x₀ ((c : ℝ) ^ p⁻¹)).of_isClosed_subset
    (isClosed_le hcont continuous_const) fun x hx ↦ ?_
  have hx' : dist x x₀ ^ p ≤ c := by
    have := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).1 hx
    simpa using this
  rw [mem_closedBall]
  calc dist x x₀ = (dist x x₀ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv dist_nonneg hp.ne').symm
    _ ≤ (c : ℝ) ^ p⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hx' (inv_nonneg.2 hp.le)

/-! ### The two compact-set limit formulas on p. 108 (codex) -/

/-- The infimum of the limiting upper masses outside compact sets in (5.1.10a). -/
theorem isTightMeasureSet_range_iff_iInf_limsup {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μs : ℕ → Measure X} (ht : ∀ n, IsTightMeasureSet {μs n}) :
    IsTightMeasureSet (range μs) ↔
      (⨅ K : {K : Set X // IsCompact K}, atTop.limsup (fun n ↦ μs n K.valᶜ)) = 0 := by
  rw [isTightMeasureSet_range_iff_limsup ht, ← bot_eq_zero, iInf_eq_bot]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := exists_between hε
    obtain ⟨K, hK, hbound⟩ := h δ hδ
    exact ⟨⟨K, hK⟩, hbound.trans_lt hδε⟩
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    exact ⟨K, K.2, hK.le⟩

/-- The equivalent supremum of the limiting lower masses on compact sets in (5.1.10b). -/
theorem isTightMeasureSet_range_iff_iSup_liminf {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μs : ℕ → Measure X}
    [∀ n, IsProbabilityMeasure (μs n)] (ht : ∀ n, IsTightMeasureSet {μs n}) :
    IsTightMeasureSet (range μs) ↔
      (⨆ K : {K : Set X // IsCompact K}, atTop.liminf (fun n ↦ μs n K.val)) = 1 := by
  have : Nonempty {K : Set X // IsCompact K} := ⟨⟨∅, isCompact_empty⟩⟩
  have hcomp (K : {K : Set X // IsCompact K}) :
      atTop.limsup (fun n ↦ μs n K.valᶜ) = 1 - atTop.liminf (fun n ↦ μs n K.val) := by
    simp_rw [prob_compl_eq_one_sub K.2.isClosed.measurableSet]
    exact ENNReal.limsup_const_sub _ _ ENNReal.one_ne_top
  rw [isTightMeasureSet_range_iff_iInf_limsup ht, iInf_congr hcomp, ← ENNReal.sub_iSup ENNReal.one_ne_top,
    tsub_eq_zero_iff_le]
  have hb : (⨆ K : {K : Set X // IsCompact K}, atTop.liminf (fun n ↦ μs n K.val)) ≤ 1 :=
    iSup_le fun K ↦ liminf_le_of_frequently_le' <| (Eventually.of_forall fun n ↦ prob_le_one).frequently
  exact ⟨fun h ↦ le_antisymm hb h, fun h ↦ h.ge⟩

end GradientFlows
