module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch7.Wasserstein
public import GradientFlows.Ch6.Quadratic
public import GradientFlows.Ch7.ClippedPotentials

/-!
# AGS §7.1: optimality of plans for `W_p`

* `mem_optimalPlans_iff_cMonotone_support` (7.1.7): for `μ, ν ∈ P_p(X)` a plan is optimal iff its
  support is `d^p`-monotone.
* `cMonotone_closure_iUnion_support` (Remark 7.1.1, (7.1.8)): the closure of the union of the
  supports of all optimal plans is `d^p`-monotone.
* `cMonotone_distPowCost_two_iff` (Remark 7.1.2, (7.1.9)): for `p = 2` in an inner product space,
  `d²`-monotonicity is cyclical monotonicity.
* `graphPlan_mem_optimalPlans_of_subgradient` (Remark 7.1.2): a Borel selection of the
  subdifferential of a convex function is an optimal map, from every Borel probability measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Scaling the cost -/

section Scale

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem kantorovichCost_const_mul {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (c : X × Y → ℝ≥0∞)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    kantorovichCost (fun z ↦ a * c z) μ ν = a * kantorovichCost c μ ν := by
  unfold kantorovichCost planCost
  rw [ENNReal.mul_iInf_of_ne ha0 ha]
  refine iInf_congr fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne ha0 ha]
  refine iInf_congr fun _ ↦ ?_
  exact lintegral_const_mul' a c ha

theorem optimalPlans_const_mul {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (c : X × Y → ℝ≥0∞)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    optimalPlans (fun z ↦ a * c z) μ ν = optimalPlans c μ ν := by
  ext γ
  simp only [optimalPlans, mem_ofPred_eq, kantorovichCost_const_mul ha0 ha, planCost,
    lintegral_const_mul' a c ha]
  rw [ENNReal.mul_right_inj ha0 ha]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem cMonotone_const_mul_iff {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤) (c : X × Y → ℝ≥0∞)
    (Γ : Set (X × Y)) : CMonotone (fun z ↦ a * c z) Γ ↔ CMonotone c Γ := by
  unfold CMonotone
  simp only [← Finset.mul_sum, ENNReal.mul_le_mul_iff_right ha0 ha]

end Scale

/-! ### (7.1.7) and Remark 7.1.1 -/

section Support

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

omit [SeparableSpace X] [BorelSpace X] in
/-- For `ν ∈ P_p(X)`, every point has a finite `p`-th cost against `ν`. -/
theorem lintegral_distPowCost_lt_top (hp : 1 ≤ p) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : HasFiniteMoment p ν) (x : X) : ∫⁻ y, distPowCost p (x, y) ∂ν < ⊤ := by
  have := lintegral_edist_rpow_lt_top hp hν x
  simpa only [distPowCost, edist_comm x] using this

/-- **(7.1.7)**: for `μ, ν ∈ P_p(X)`, a plan is optimal iff its support is `d^p`-monotone. -/
theorem mem_optimalPlans_iff_cMonotone_support (hX : RadonSpace X) (hp : 1 ≤ p)
    {μ ν : ProbabilityMeasure X} (hμ : HasFiniteMoment p (μ : Measure X))
    (hν : HasFiniteMoment p (ν : Measure X)) {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ ν) :
    γ ∈ optimalPlans (distPowCost p) μ ν ↔ CMonotone (distPowCost p) (γ : Measure (X × X)).support := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : Continuous (distPowCost p : X × X → ℝ≥0∞) := continuous_distPowCost p
  constructor
  · intro hopt
    refine cMonotone_support_of_mem_optimalPlans' hX hX hcont hopt ?_
    rw [hopt.2]
    exact wassersteinPow_ne_top hp hμ hν
  · intro hmono
    have h613 : 0 < (μ : Measure X) {x | ∫⁻ y, distPowCost p (x, y) ∂(ν : Measure X) < ⊤} := by
      rw [show {x | ∫⁻ y, distPowCost p (x, y) ∂(ν : Measure X) < ⊤} = univ from
        eq_univ_of_forall fun x ↦ lintegral_distPowCost_lt_top hp hν x, measure_univ]
      exact one_pos
    have h614 : 0 < (ν : Measure X) {y | ∫⁻ x, distPowCost p (x, y) ∂(μ : Measure X) < ⊤} := by
      rw [show {y | ∫⁻ x, distPowCost p (x, y) ∂(μ : Measure X) < ⊤} = univ from
        eq_univ_of_forall fun y ↦ ?_, measure_univ]
      · exact one_pos
      · show ∫⁻ x, distPowCost p (x, y) ∂(μ : Measure X) < ⊤
        have := lintegral_distPowCost_lt_top hp hμ y
        simpa only [distPowCost, edist_comm y] using this
    exact (mem_optimalPlans_of_cMonotone hX hX hcont.lowerSemicontinuous
      (distPowCost_ne_top hp0) h613 h614 hγ Measure.isClosed_support.measurableSet
      Measure.measure_compl_support hmono).1

omit [MetricSpace X] [SeparableSpace X] [BorelSpace X] in
theorem support_subset_mixProb_left {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {t : ℝ≥0} (ht : t ≤ 1) (ht0 : t ≠ 0) (γ₁ γ₂ : ProbabilityMeasure Z) :
    (γ₁ : Measure Z).support ⊆ (mixProb t ht γ₁ γ₂ : Measure Z).support := by
  intro z hz
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro U hU
  rw [toMeasure_mixProb, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact lt_add_of_lt_of_nonneg (ENNReal.mul_pos (by exact_mod_cast ht0) (hz U hU).ne') bot_le

omit [MetricSpace X] [SeparableSpace X] [BorelSpace X] in
theorem support_subset_mixProb_right {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {t : ℝ≥0} (ht : t ≤ 1) (ht1 : t ≠ 1) (γ₁ γ₂ : ProbabilityMeasure Z) :
    (γ₂ : Measure Z).support ⊆ (mixProb t ht γ₁ γ₂ : Measure Z).support := by
  intro z hz
  rw [Measure.mem_support_iff_forall] at hz ⊢
  intro U hU
  rw [toMeasure_mixProb, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have h1 : ((1 - t : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    rw [ENNReal.coe_ne_zero, ne_eq, tsub_eq_zero_iff_le, not_le]
    exact lt_of_le_of_ne ht ht1
  exact lt_add_of_nonneg_of_lt bot_le (ENNReal.mul_pos h1 (hz U hU).ne')

omit [MetricSpace X] [SeparableSpace X] [BorelSpace X] in
/-- Finitely many optimal plans have their supports inside the support of one optimal plan. -/
theorem exists_mem_optimalPlans_support_superset {Z : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] {c : Z × Z → ℝ≥0∞} {μ ν : ProbabilityMeasure Z}
    (hne : (optimalPlans c μ ν).Nonempty) {n : ℕ} (G : Fin n → ProbabilityMeasure (Z × Z))
    (hG : ∀ i, G i ∈ optimalPlans c μ ν) :
    ∃ γ ∈ optimalPlans c μ ν, ∀ i, (G i : Measure (Z × Z)).support ⊆ (γ : Measure (Z × Z)).support := by
  induction n with
  | zero => exact ⟨hne.some, hne.some_mem, fun i ↦ i.elim0⟩
  | succ n ih =>
    obtain ⟨γ, hγ, hsub⟩ := ih (fun i ↦ G i.castSucc) fun i ↦ hG _
    have ht : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
    refine ⟨mixProb (1 / 2) ht γ (G (Fin.last n)), mixProb_mem_optimalPlans hγ (hG _) _ ht,
      fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact support_subset_mixProb_right ht (by norm_num) _ _
    · exact (hsub j).trans (support_subset_mixProb_left ht (by norm_num) _ _)

/-- **Remark 7.1.1, (7.1.8)**: for `μ, ν ∈ P_p(X)`, the closure of the union of the supports of all
optimal plans is `d^p`-monotone. -/
theorem cMonotone_closure_iUnion_support (hX : RadonSpace X) (hp : 1 ≤ p)
    {μ ν : ProbabilityMeasure X} (hμ : HasFiniteMoment p (μ : Measure X))
    (hν : HasFiniteMoment p (ν : Measure X)) :
    CMonotone (distPowCost p)
      (closure (⋃ γ ∈ optimalPlans (distPowCost p) μ ν, (γ : Measure (X × X)).support)) := by
  refine CMonotone.closure (continuous_distPowCost p) ?_
  intro n q hq σ
  have hq' : ∀ i, ∃ γ ∈ optimalPlans (distPowCost p) μ ν, q i ∈ (γ : Measure (X × X)).support :=
    fun i ↦ by simpa only [mem_iUnion, exists_prop] using hq i
  choose G hG hqG using hq'
  have hne : (optimalPlans (distPowCost p) μ ν).Nonempty :=
    exists_mem_optimalPlans hX hX (continuous_distPowCost p).lowerSemicontinuous μ ν
  obtain ⟨γ, hγ, hsub⟩ := exists_mem_optimalPlans_support_superset hne G hG
  exact (mem_optimalPlans_iff_cMonotone_support hX hp hμ hν hγ.1).1 hγ n q
    (fun i ↦ hsub i (hqG i)) σ

end Support

/-! ### Remark 7.1.2: `p = 2` in a Hilbert space -/

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

omit [InnerProductSpace ℝ X] in
theorem distPowCost_two (z : X × X) : distPowCost 2 z = 2 * quadCost z := by
  rw [distPowCost, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    quadCost, pCost_two, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [dist_eq_norm, Real.rpow_two]
  ring

/-- **Remark 7.1.2, (7.1.9)**: for `p = 2`, `d²`-monotonicity (7.1.7) is cyclical monotonicity. -/
theorem cMonotone_distPowCost_two_iff {Γ : Set (X × X)} :
    CMonotone (distPowCost 2) Γ ↔ CyclicallyMonotone Γ := by
  have h : (distPowCost 2 : X × X → ℝ≥0∞) = fun z ↦ 2 * quadCost z := funext distPowCost_two
  rw [h, cMonotone_const_mul_iff (by norm_num) (by norm_num), cMonotone_quadCost_iff]

variable [MeasurableSpace X]

omit [InnerProductSpace ℝ X] in
theorem optimalPlans_distPowCost_two (μ ν : ProbabilityMeasure X) :
    optimalPlans (distPowCost 2) μ ν = optimalPlans quadCost μ ν := by
  have h : (distPowCost 2 : X × X → ℝ≥0∞) = fun z ↦ 2 * quadCost z := funext distPowCost_two
  rw [h, optimalPlans_const_mul (by norm_num) (by norm_num)]

/-- **Remark 7.1.2**: if `r(x) ∈ ∂φ(x)` for every `x`, for a function `φ : X → (−∞, +∞]` (for
instance `r = ∇φ` with `φ` convex and `C¹`), then `r` is an optimal map for `W_2` from every Borel
probability measure `μ`. The book assumes `μ ∈ P_2(X)` and `∫ |r|² dμ < ∞`; neither is needed, and
`X` need not be complete. -/
theorem graphPlan_mem_optimalPlans_of_subgradient [BorelSpace X] [SecondCountableTopology X]
    {φ : X → EReal} {r : X → X} (hr : Measurable r) (hsub : ∀ x, IsSubgradient φ x (r x))
    (μ : ProbabilityMeasure X) :
    graphPlan μ r ∈ optimalPlans (distPowCost 2) μ (μ.map r) := by
  have hΓ : MeasurableSet {z : X × X | z.2 = r z.1} :=
    measurableSet_eq_fun measurable_snd (hr.comp measurable_fst)
  refine mem_optimalPlans_of_cMonotone_continuous (continuous_distPowCost 2)
    (distPowCost_ne_top (by norm_num)) (graphPlan_mem_transportPlans μ hr.aemeasurable)
    (Γ := {z : X × X | z.2 = r z.1}) ?_
    (cMonotone_distPowCost_two_iff.2 (cyclicallyMonotone_of_subgradient fun z hz ↦ by
      have hz' : z.2 = r z.1 := hz
      rw [hz']; exact hsub z.1))
  rw [ae_iff, graphPlan, ProbabilityMeasure.toMeasure_map]
  change Measure.map _ _ {z : X × X | z.2 = r z.1}ᶜ = 0
  rw [Measure.map_apply (by fun_prop) hΓ.compl]
  convert measure_empty (μ := (μ : Measure X))
  ext x
  simp

end Hilbert

end GradientFlows
