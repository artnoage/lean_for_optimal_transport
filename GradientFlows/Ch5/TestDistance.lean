module

public import GradientFlows.Ch5.NarrowTests
public import GradientFlows.Ch5.TestNormalization

/-!
# The distance induced by countably many normalized tests

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition, Remark 5.1.1,
p. 107, equation (5.1.6). Indices start at zero, with first weight `1/2`.
Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Filter Set Topology

variable {X : Type*} [MeasurableSpace X] (F : ℕ → X → ℝ)

/-- The distance series in AGS (5.1.6), evaluated on a sequence of tests. -/
noncomputable def narrowTestDistance (μ ν : ProbabilityMeasure X) : ℝ :=
  ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * |(∫ x, F j x ∂μ.toMeasure) - ∫ x, F j x ∂ν.toMeasure|

private theorem weighted_test_bound (hb : ∀ j x, |F j x| ≤ 1) (μ ν : ProbabilityMeasure X) (j : ℕ) :
    ‖(1 / 2 : ℝ) ^ (j + 1) * |(∫ x, F j x ∂μ.toMeasure) - ∫ x, F j x ∂ν.toMeasure|‖ ≤ (1 / 2 : ℝ) ^ j := by
  have hi (ρ : ProbabilityMeasure X) : |∫ x, F j x ∂ρ.toMeasure| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := ρ.toMeasure)
      (f := F j) (C := (1 : ℝ)) (ae_of_all _ fun x => (Real.norm_eq_abs _).symm ▸ hb j x)
  have hd : |(∫ x, F j x ∂μ.toMeasure) - ∫ x, F j x ∂ν.toMeasure| ≤ 2 := by
    linarith [abs_sub (∫ x, F j x ∂μ.toMeasure) (∫ x, F j x ∂ν.toMeasure), hi μ, hi ν]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _)), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (1 / 2 : ℝ) ^ j by positivity)]

/-- Uniformly bounded tests make the series summable for every pair of probabilities. -/
theorem summable_narrowTestDistance (hb : ∀ j x, |F j x| ≤ 1) (μ ν : ProbabilityMeasure X) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * |(∫ x, F j x ∂μ.toMeasure) - ∫ x, F j x ∂ν.toMeasure| :=
  summable_geometric_two.of_norm_bounded (weighted_test_bound F hb μ ν)

/-- The distance series tends to zero exactly when all the individual integrals converge. -/
theorem tendsto_narrowTestDistance_zero_iff {α : Type*} {l : Filter α} (hb : ∀ j x, |F j x| ≤ 1)
    (ν : α → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto (fun n => narrowTestDistance F (ν n) μ) l (𝓝 0) ↔
      ∀ j, Tendsto (fun n => ∫ x, F j x ∂(ν n).toMeasure) l (𝓝 (∫ x, F j x ∂μ.toMeasure)) := by
  let w (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)
  let I (ρ : ProbabilityMeasure X) (j : ℕ) := ∫ x, F j x ∂ρ.toMeasure
  have hw (j : ℕ) : 0 < w j := by dsimp [w]; positivity
  constructor
  · intro h j
    have hj : Tendsto (fun n => w j * |I (ν n) j - I μ j|) l (𝓝 0) := by
      refine squeeze_zero (fun n => mul_nonneg (hw j).le (abs_nonneg _)) (fun n => ?_) h
      exact (summable_narrowTestDistance F hb (ν n) μ).le_tsum j (fun k _ => mul_nonneg (hw k).le (abs_nonneg _))
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa [Real.dist_eq, w, I, (hw j).ne', ← mul_assoc] using hj.const_mul ((w j)⁻¹)
  · intro h
    have hj (j : ℕ) : Tendsto (fun n => w j * |I (ν n) j - I μ j|) l (𝓝 0) := by
      simpa only [Real.dist_eq, mul_zero] using (tendsto_iff_dist_tendsto_zero.mp (h j)).const_mul (w j)
    have ht := tendsto_tsum_of_dominated_convergence summable_geometric_two hj
      (Eventually.of_forall fun n j => weighted_test_bound F hb (ν n) μ j)
    simpa [narrowTestDistance, w, I] using ht

/-- The literal series (5.1.6) defines a metric inducing the narrow topology for any
uniformly normalized countable determining sequence. -/
@[instance_reducible]
noncomputable def metricSpaceOfNarrowTests [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    (hb : ∀ j x, |F j x| ≤ 1)
    (hF : ∀ (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X),
      Tendsto ν atTop (𝓝 μ) ↔ ∀ j, Tendsto (fun n => ∫ x, F j x ∂(ν n).toMeasure) atTop
        (𝓝 (∫ x, F j x ∂μ.toMeasure))) : MetricSpace (ProbabilityMeasure X) := by
  let D := narrowTestDistance F
  have hrefl (μ : ProbabilityMeasure X) : D μ μ = 0 := by simp [D, narrowTestDistance]
  have hsym (μ ν : ProbabilityMeasure X) : D μ ν = D ν μ := by
    exact tsum_congr fun j => congrArg ((1 / 2 : ℝ) ^ (j + 1) * ·) (abs_sub_comm _ _)
  have hnonneg (μ ν : ProbabilityMeasure X) : 0 ≤ D μ ν :=
    tsum_nonneg fun _ => mul_nonneg (by positivity) (abs_nonneg _)
  have htriangle (μ ν ρ : ProbabilityMeasure X) : D μ ρ ≤ D μ ν + D ν ρ := by
    let I (σ : ProbabilityMeasure X) (j : ℕ) := ∫ x, F j x ∂σ.toMeasure
    unfold D narrowTestDistance
    rw [← (summable_narrowTestDistance F hb μ ν).tsum_add (summable_narrowTestDistance F hb ν ρ)]
    apply (summable_narrowTestDistance F hb μ ρ).tsum_le_tsum _
      ((summable_narrowTestDistance F hb μ ν).add (summable_narrowTestDistance F hb ν ρ))
    intro j
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (I μ j) (I ν j) (I ρ j)) (by positivity)
  have hconv (ν : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
      Tendsto ν atTop (𝓝 μ) ↔ Tendsto (fun n => D (ν n) μ) atTop (𝓝 0) :=
    (hF ν μ).trans (tendsto_narrowTestDistance_zero_iff F hb ν μ).symm
  apply MetricSpace.ofDistTopology D hrefl hsym htriangle
  · intro s
    constructor
    · intro hs μ hμ
      by_contra! hbad
      have hw (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := by positivity
      choose ν hnear hout using fun n => hbad _ (hw n)
      have hz : Tendsto (fun n => D (ν n) μ) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => hnonneg _ _) (fun n => (hsym _ _).le.trans (hnear n).le) ?_
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨n, hn⟩ := (((hconv ν μ).2 hz).eventually (hs.mem_nhds hμ)).exists
      exact hout n hn
    · intro hs
      refine isOpen_iff_mem_nhds.mpr fun μ hμ => ?_
      obtain ⟨ε, hε, hsub⟩ := hs μ hμ
      have ht : Tendsto (fun ν => D ν μ) (𝓝 μ) (𝓝 0) :=
        Filter.tendsto_iff_seq_tendsto.mpr fun ν hν => (hconv ν μ).mp hν
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with ν hν
      exact hsub ν ((hsym μ ν).trans_lt hν)
  · intro μ ν hd
    exact tendsto_nhds_unique (l := atTop) (f := fun _ : ℕ => μ) tendsto_const_nhds <|
      (hconv _ ν).2 (by simpa only [hd] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

/-- The constructed metric definitionally uses the given narrow topology. -/
theorem metricSpaceOfNarrowTests_topology [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    (hb : ∀ j x, |F j x| ≤ 1) (hF) :
    (metricSpaceOfNarrowTests F hb hF).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ProbabilityMeasure X)) := rfl

/-- Its distance is the weighted sum of absolute differences of integrals. -/
theorem metricSpaceOfNarrowTests_dist [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X]
    (hb : ∀ j x, |F j x| ≤ 1) (hF) (μ ν : ProbabilityMeasure X) :
    (metricSpaceOfNarrowTests F hb hF).dist μ ν = narrowTestDistance F μ ν := rfl

/-- Every enumeration of the corrected family in (5.1.5b) gives the metric (5.1.6)
with exactly the narrow topology. -/
theorem exists_metricSpace_of_enumeration_finiteConeTests [PseudoMetricSpace X] [BorelSpace X]
    {D : Set X} (hD : D.Countable) (hd : Dense D)
    (henum : Set.range F = finiteConeTests D (Set.Ioi (-1))) :
    ∃ m : MetricSpace (ProbabilityMeasure X), m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ProbabilityMeasure X)) ∧ ∀ μ ν, m.dist μ ν = narrowTestDistance F μ ν := by
  let : TopologicalSpace.SeparableSpace X := ⟨D, hD, hd⟩
  have hb (j x) : |F j x| ≤ 1 :=
    abs_le_one_of_mem_normalized_finiteConeTests (henum ▸ Set.mem_range_self j) x
  refine ⟨metricSpaceOfNarrowTests F hb (fun ν μ => ?_), rfl, fun _ _ => rfl⟩
  rw [tendsto_iff_forall_normalized_finiteConeTests hD hd, ← henum]
  exact Set.forall_mem_range

omit [MeasurableSpace X] in
/-- On a nonempty space each countable dense set admits such an enumeration of its tests. -/
theorem exists_enumeration_finiteConeTests [PseudoMetricSpace X] [Nonempty X] {D : Set X}
    (hD : D.Countable) (hd : Dense D) : ∃ F : ℕ → X → ℝ, Set.range F = finiteConeTests D (Set.Ioi (-1)) := by
  obtain ⟨y, hy⟩ := hd.nonempty
  let c : TruncatedDistanceCone D := ⟨⟨y, hy⟩, 0, 1/2, 1/2, by norm_num, by norm_num⟩
  have hne : (finiteConeTests D (Set.Ioi (-1))).Nonempty :=
    ⟨_, 0, fun _ : Fin 1 => c, fun _ => by norm_num [c], rfl⟩
  obtain ⟨F, hF⟩ := (finiteConeTests_countable hD (Set.Ioi (-1))).exists_eq_range hne
  exact ⟨F, hF.symm⟩

end GradientFlows
