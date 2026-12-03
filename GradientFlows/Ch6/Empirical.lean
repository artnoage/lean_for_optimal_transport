module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch6.Kantorovich
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Probability.Distributions.Uniform

/-! # Birkhoff's theorem and optimal maps between uniform empirical measures

AGS, second edition, Chapter 6, p. 134, Theorem 6.0.1. The matrix of a probability plan
has row and column sums `1 / N`. A permutation minimizes transport even when some pairs
have infinite cost.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped BigOperators ENNReal

namespace GradientFlows

variable {ι : Type*} [Fintype ι]

/-- Extreme points of the mass matrices with each marginal mass equal to `a > 0`.
Taking `a = 1 / N` gives the normalization in AGS Theorem 6.0.1. -/
theorem extremePoints_matrices_of_equal_marginals [DecidableEq ι] {a : ℝ} (ha : 0 < a) :
    Set.extremePoints ℝ {M : Matrix ι ι ℝ | (∀ i j, 0 ≤ M i j) ∧
      (∀ i, ∑ j, M i j = a) ∧ (∀ j, ∑ i, M i j = a)} =
      {a • σ.permMatrix ℝ | σ : Equiv.Perm ι} := by
  let e := LinearEquiv.smulOfNeZero ℝ (Matrix ι ι ℝ) a ha.ne'
  have he : ∀ M, e M = a • M := fun _ ↦ rfl
  have hs : {M : Matrix ι ι ℝ | (∀ i j, 0 ≤ M i j) ∧
      (∀ i, ∑ j, M i j = a) ∧ (∀ j, ∑ i, M i j = a)} =
      e '' (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
    ext M
    simpa [he, eq_comm] using
      (exists_mem_doublyStochastic_eq_smul_iff (M := M) ha.le).symm
  rw [hs, ← image_extremePoints e, extremePoints_doublyStochastic]
  ext M
  simp [he]

/-- A cheapest permutation costs at most any doubly stochastic mixture, for extended costs. -/
theorem min_perm_cost_le_matrix_cost [DecidableEq ι] (C : ι → ι → ℝ≥0∞)
    {π : Equiv.Perm ι} (hπ : ∀ σ : Equiv.Perm ι, ∑ i, C i (π i) ≤ ∑ i, C i (σ i))
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    ∑ i, C i (π i) ≤ ∑ i, ∑ j, ENNReal.ofReal (M i j) * C i j := by
  classical
  obtain ⟨w, hw, hw₁, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have he (i j : ι) : M i j = ∑ σ, if σ i = j then w σ else 0 := by
    simpa [Matrix.sum_apply, Matrix.smul_apply, Equiv.toPEquiv_apply, eq_comm] using
      congrArg (fun A : Matrix ι ι ℝ ↦ A i j) hwM.symm
  have hmass (i j : ι) : ENNReal.ofReal (M i j) =
      ∑ σ, if σ i = j then ENNReal.ofReal (w σ) else 0 := by
    rw [he, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ by split <;> simp [hw])]
    apply Finset.sum_congr rfl
    intro σ _
    split <;> simp
  have hw' : ∑ σ, ENNReal.ofReal (w σ) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hw σ), hw₁, ENNReal.ofReal_one]
  calc
    ∑ i, C i (π i) = ∑ σ, ENNReal.ofReal (w σ) * ∑ i, C i (π i) := by
      rw [← Finset.sum_mul, hw', one_mul]
    _ ≤ ∑ σ, ENNReal.ofReal (w σ) * ∑ i, C i (σ i) :=
      Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (hπ σ) _
    _ = ∑ i, ∑ j, ENNReal.ofReal (M i j) * C i j := by
      simp_rw [hmass, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      simp [ite_mul]

variable [Nonempty ι] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

/-- The uniform probability measure on the sites of a finite nonempty family of distinct points. -/
noncomputable def uniformEmpirical (x : ι ↪ X) : ProbabilityMeasure X :=
  ⟨Measure.uniformOfFinset (Finset.univ.map x), ⟨by
    classical
    simp [Measure.uniformOfFinset_apply, ENNReal.div_self, Fintype.card_ne_zero]⟩⟩

theorem uniformEmpirical_singleton (x : ι ↪ X) (i : ι) :
    (uniformEmpirical x : Measure X) {x i} = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  classical
  change Measure.uniformOfFinset _ _ = _
  simp [Measure.uniformOfFinset_apply_singleton]

theorem ae_mem_range_uniformEmpirical (x : ι ↪ X) :
    ∀ᵐ z ∂(uniformEmpirical x : Measure X), z ∈ range x := by
  classical
  rw [ae_iff]
  change Measure.uniformOfFinset _ _ = 0
  simp [Measure.uniformOfFinset_apply, Finset.filter_map]

private theorem lintegral_of_ae_mem_finite_range {α κ : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype κ] {μ : Measure α} (e : κ ↪ α)
    (h : ∀ᵐ z ∂μ, z ∈ range e) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂μ = ∑ i, f (e i) * μ {e i} := by
  classical
  have hr : ((Finset.univ.map e : Finset α) : Set α) = range e := by ext; simp
  calc
    ∫⁻ z, f z ∂μ = ∫⁻ z in (Finset.univ.map e : Finset α), f z ∂μ := by
      rw [hr, Measure.restrict_eq_self_of_ae_mem h]
    _ = _ := by rw [lintegral_finset, Finset.sum_map]

theorem lintegral_uniformEmpirical (x : ι ↪ X) (f : X → ℝ≥0∞) :
    ∫⁻ z, f z ∂(uniformEmpirical x : Measure X) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, f (x i) := by
  rw [lintegral_of_ae_mem_finite_range x (ae_mem_range_uniformEmpirical x)]
  simp_rw [uniformEmpirical_singleton]
  rw [← Finset.sum_mul, mul_comm]

/-- Every plan between the two empirical measures integrates by summing on the product grid. -/
theorem lintegral_empirical_plan (x : ι ↪ X) (y : ι ↪ Y)
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans (uniformEmpirical x)
      (uniformEmpirical y)) (f : X × Y → ℝ≥0∞) :
    ∫⁻ z, f z ∂(γ : Measure (X × Y)) =
      ∑ i, ∑ j, f (x i, y j) * (γ : Measure (X × Y)) {(x i, y j)} := by
  have hx : ∀ᵐ z ∂(γ : Measure (X × Y)), z.1 ∈ range x := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ z ∂(γ : Measure (X × Y)).fst, z ∈ range x
    rw [hγ.1]
    exact ae_mem_range_uniformEmpirical x
  have hy : ∀ᵐ z ∂(γ : Measure (X × Y)), z.2 ∈ range y := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    change ∀ᵐ z ∂(γ : Measure (X × Y)).snd, z ∈ range y
    rw [hγ.2]
    exact ae_mem_range_uniformEmpirical y
  have hg : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ range (x.prodMap y) := by
    filter_upwards [hx, hy] with z ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨(i, j), Prod.ext hi hj⟩
  rw [lintegral_of_ae_mem_finite_range (x.prodMap y) hg, Fintype.sum_prod_type]
  rfl

/-- The rows and columns of the matrix of singleton masses have the prescribed common mass. -/
theorem empirical_plan_marginal_sums (x : ι ↪ X) (y : ι ↪ Y)
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans (uniformEmpirical x)
      (uniformEmpirical y)) :
    (∀ i, ∑ j, (γ : Measure (X × Y)) {(x i, y j)} = (Fintype.card ι : ℝ≥0∞)⁻¹) ∧
    (∀ j, ∑ i, (γ : Measure (X × Y)) {(x i, y j)} = (Fintype.card ι : ℝ≥0∞)⁻¹) := by
  classical
  constructor
  · intro i
    have H := lintegral_empirical_plan x y hγ ((Prod.fst ⁻¹' {x i}).indicator 1)
    rw [lintegral_indicator_one (measurable_fst (measurableSet_singleton _)),
      ← Measure.fst_apply (measurableSet_singleton _), hγ.1, uniformEmpirical_singleton] at H
    rw [Finset.sum_comm] at H
    simpa [Set.indicator_apply, ite_mul] using H.symm
  · intro j
    have H := lintegral_empirical_plan x y hγ ((Prod.snd ⁻¹' {y j}).indicator 1)
    rw [lintegral_indicator_one (measurable_snd (measurableSet_singleton _)),
      ← Measure.snd_apply (measurableSet_singleton _), hγ.2, uniformEmpirical_singleton] at H
    simpa [Set.indicator_apply, ite_mul] using H.symm

/-- Extending a permutation of the sites to a measurable map transports their empirical laws. -/
theorem map_uniformEmpirical_of_perm (x : ι ↪ X) (y : ι ↪ Y) (σ : Equiv.Perm ι)
    {t : X → Y} (ht : Measurable t) (hxy : ∀ i, t (x i) = y (σ i)) :
    (uniformEmpirical x : Measure X).map t = uniformEmpirical y := by
  ext s hs
  rw [Measure.map_apply ht hs, ← lintegral_indicator_one (ht hs), ← lintegral_indicator_one hs,
    lintegral_uniformEmpirical, lintegral_uniformEmpirical]
  congr 1
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp σ (fun j ↦ s.indicator (1 : Y → ℝ≥0∞) (y j)))
  by_cases hi : y (σ i) ∈ s <;> simp [hi, Set.indicator, hxy]

/-- **AGS Theorem 6.0.1, empirical-measure consequence.** Between two equally weighted families
of distinct sites, a measurable map induced by a permutation attains the Kantorovich cost. -/
theorem exists_optimal_empirical_permutation (x : ι ↪ X) (y : ι ↪ Y) (c : X × Y → ℝ≥0∞) :
    ∃ (π : Equiv.Perm ι) (t : X → Y), Measurable t ∧ (∀ i, t (x i) = y (π i)) ∧
      graphPlan (uniformEmpirical x) t ∈ optimalPlans c (uniformEmpirical x) (uniformEmpirical y) := by
  classical
  let C (i j : ι) := c (x i, y j)
  let a : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞)⁻¹
  have ha : a ≠ ⊤ := by simp [a, Fintype.card_ne_zero]
  obtain ⟨π, _, hπ⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm ι ↦ ∑ i, C i (σ i)) Finset.univ_nonempty
  let : MeasurableSpace ι := ⊤
  let : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hx : MeasurableEmbedding x := ⟨x.injective, Measurable.of_discrete,
    fun s _ ↦ ((Set.toFinite s).image x).measurableSet⟩
  obtain ⟨t, ht, htπ⟩ := hx.exists_measurable_extend
    (g := fun i ↦ y (π i)) Measurable.of_discrete (fun _ ↦ ⟨y (Classical.arbitrary ι)⟩)
  have hxy (i : ι) : t (x i) = y (π i) := congrFun htπ i
  have hg := graphPlan_mem_transportPlans (uniformEmpirical x) ht.aemeasurable
  have htmem : graphPlan (uniformEmpirical x) t ∈ transportPlans (uniformEmpirical x)
      (uniformEmpirical y) := ⟨hg.1, hg.2.trans (map_uniformEmpirical_of_perm x y π ht hxy)⟩
  let sites : ι ↪ X × Y := ⟨fun i ↦ (x i, y (π i)), fun _ _ h ↦ x.injective (congrArg Prod.fst h)⟩
  have hgraph : (graphPlan (uniformEmpirical x) t : Measure (X × Y)) = uniformEmpirical sites :=
    map_uniformEmpirical_of_perm x sites (Equiv.refl ι) (measurable_id.prodMk ht)
      (fun i ↦ Prod.ext rfl (hxy i))
  refine ⟨π, t, ht, hxy, htmem, le_antisymm (le_iInf₂ fun γ hγ ↦ ?_)
    (kantorovichCost_le_planCost htmem)⟩
  let W (i j : ι) := (γ : Measure (X × Y)) {(x i, y j)}
  let A : Matrix ι ι ℝ := fun i j ↦ (W i j).toReal
  obtain ⟨hrow, hcol⟩ := empirical_plan_marginal_sums x y hγ
  have hf (i j : ι) : W i j ≠ ⊤ := measure_ne_top _ _
  obtain ⟨M, hM, hA⟩ := (exists_mem_doublyStochastic_eq_smul_iff (M := A)
    (s := a.toReal) ENNReal.toReal_nonneg).2
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg,
     fun i ↦ (ENNReal.toReal_sum (fun j _ ↦ hf i j)).symm.trans (congrArg ENNReal.toReal (hrow i)),
     fun j ↦ (ENNReal.toReal_sum (fun i _ ↦ hf i j)).symm.trans (congrArg ENNReal.toReal (hcol j))⟩
  have hW (i j : ι) : a * ENNReal.ofReal (M i j) = W i j := by
    have h := congrArg (fun B : Matrix ι ι ℝ ↦ B i j) hA
    change (W i j).toReal = a.toReal * M i j at h
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← h,
      ENNReal.ofReal_toReal (hf i j)]
  simp only [planCost]
  rw [hgraph, lintegral_uniformEmpirical, lintegral_empirical_plan x y hγ]
  calc
    a * ∑ i, C i (π i) ≤ a * ∑ i, ∑ j, ENNReal.ofReal (M i j) * C i j :=
      mul_le_mul_right (min_perm_cost_le_matrix_cost C (fun σ ↦ hπ σ (Finset.mem_univ _)) hM) a
    _ = ∑ i, ∑ j, C i j * W i j := by simp_rw [Finset.mul_sum, ← mul_assoc, hW, mul_comm (W _ _)]

end GradientFlows
