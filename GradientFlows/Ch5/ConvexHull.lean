module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch5.NarrowTests

/-!
# AGS Remark 5.1.2: closed convex hulls in `P(X)`, (5.1.7)

Formalises the remaining part of `AGS-5.1.1` (p. 107). For `K ⊂ P(X)`, a probability measure `μ`
lies in the narrow closure of the convex combinations of elements of `K` iff
`∫ f dμ ≤ sup_{ν ∈ K} ∫ f dν` for every bounded continuous `f` (5.1.7).

The book obtains this from the Hahn–Banach theorem in the dual of `C_b(X)`. Here `P(X)` is embedded
in the locally convex space `ℝ^ℕ` by integration against a sequence of bounded Lipschitz tests
(`exists_isEmbedding_integrals`); there Hahn–Banach applies, and every continuous linear functional
on `ℝ^ℕ` depends on finitely many coordinates (`exists_eq_sum_of_strongDual`), so the separating
functional is integration against a bounded continuous function.

## Main definitions
* `GradientFlows.convexCombinations K` — finite convex combinations of elements of `K`.

## Main theorems
* `GradientFlows.exists_eq_sum_of_strongDual` — continuous linear functionals on `ℕ → ℝ`.
* `GradientFlows.mem_closure_convexCombinations_iff` — (5.1.7).
-/

@[expose] public section

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GradientFlows

/-- A continuous linear functional on `ℝ^ℕ` depends on finitely many coordinates. -/
theorem exists_eq_sum_of_strongDual (ℓ : StrongDual ℝ (ℕ → ℝ)) :
    ∃ N : ℕ, ∀ e : ℕ → ℝ, ℓ e = ∑ j ∈ Finset.range N, e j * ℓ (Pi.single j 1) := by
  have hU : ℓ ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : ℕ → ℝ) :=
    ℓ.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds 0 one_pos)
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  obtain ⟨M, hM⟩ := hI.bddAbove
  refine ⟨M + 1, ?_⟩
  have hzero : ∀ e : ℕ → ℝ, (∀ j < M + 1, e j = 0) → ℓ e = 0 := by
    intro e he
    by_contra hne
    have hpos : 0 < |ℓ e| := abs_pos.2 hne
    have hmem : (2 / |ℓ e|) • e ∈ I.pi t := by
      intro i hi
      have : e i = 0 := he i (Nat.lt_succ_of_le (hM hi))
      simp only [Pi.smul_apply, this, smul_zero]
      exact mem_of_mem_nhds (ht i)
    have h1 := hsub hmem
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_div, abs_two, abs_abs] at h1
    rw [div_mul_cancel₀ _ hpos.ne'] at h1
    norm_num at h1
  intro e
  set e' : ℕ → ℝ := e - ∑ j ∈ Finset.range (M + 1), e j • Pi.single j 1 with he'
  have he'0 : ∀ j < M + 1, e' j = 0 := by
    intro j hj
    simp only [he', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hj, ite_true, sub_self]
  have := hzero e' he'0
  rw [he', map_sub, map_sum, sub_eq_zero] at this
  rw [this]
  simp [map_smul, smul_eq_mul]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Finite convex combinations of elements of `K`. -/
def convexCombinations (K : Set (ProbabilityMeasure X)) : Set (ProbabilityMeasure X) :=
  {ρ | ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (ν : ι → ProbabilityMeasure X),
    (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, ν i ∈ K) ∧
      (ρ : Measure X) = ∑ i, ENNReal.ofReal (w i) • (ν i : Measure X)}

omit [PseudoMetricSpace X] in
/-- A convex combination of probability measures is a probability measure. -/
theorem isProbabilityMeasure_sum {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (ν : ι → ProbabilityMeasure X) :
    IsProbabilityMeasure (∑ i, ENNReal.ofReal (w i) • (ν i : Measure X)) := by
  constructor
  simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hw1, ENNReal.ofReal_one]

variable [OpensMeasurableSpace X]

theorem integral_sum_measure_eq {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ν : ι → ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(∑ i, ENNReal.ofReal (w i) • (ν i : Measure X)) =
      ∑ i, w i * ∫ x, f x ∂(ν i : Measure X) := by
  rw [integral_finsetSum_measure fun i _ ↦ (f.integrable _).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw i), smul_eq_mul]

variable [TopologicalSpace.SeparableSpace X] [Nonempty X] [BorelSpace X]

/-- **(5.1.7)**: `μ` lies in the closed convex hull of `K` iff `∫ f dμ ≤ sup_{ν ∈ K} ∫ f dν` for every
bounded continuous `f` (the supremum written as: every upper bound `s` of the right-hand integrals
bounds `∫ f dμ`, which also covers empty `K`). -/
theorem mem_closure_convexCombinations_iff (K : Set (ProbabilityMeasure X))
    (μ : ProbabilityMeasure X) :
    μ ∈ closure (convexCombinations K) ↔ ∀ (f : X →ᵇ ℝ) (s : ℝ),
      (∀ ν ∈ K, ∫ x, f x ∂(ν : Measure X) ≤ s) → ∫ x, f x ∂(μ : Measure X) ≤ s := by
  constructor
  · intro hμ f s hs
    have hclosed : IsClosed {ρ : ProbabilityMeasure X | ∫ x, f x ∂(ρ : Measure X) ≤ s} :=
      isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)
        continuous_const
    refine closure_minimal (fun ρ hρ ↦ ?_) hclosed hμ
    obtain ⟨ι, _, w, ν, hw, hw1, hνK, hρν⟩ := hρ
    show ∫ x, f x ∂(ρ : Measure X) ≤ s
    rw [hρν, integral_sum_measure_eq hw ν f]
    calc ∑ i, w i * ∫ x, f x ∂(ν i : Measure X) ≤ ∑ i, w i * s :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs _ (hνK i)) (hw i)
      _ = s := by rw [← Finset.sum_mul, hw1, one_mul]
  · intro h
    by_contra hμ
    obtain ⟨hseq, -, hemb⟩ := exists_isEmbedding_integrals (X := X)
    set Φ := fun (ρ : ProbabilityMeasure X) (j : ℕ) ↦ ∫ x, hseq j x ∂(ρ : Measure X) with hΦ
    -- the convex hull of the image is the image of the convex combinations
    have hhull : convexHull ℝ (Φ '' K) ⊆ Φ '' convexCombinations K := by
      intro x hx
      obtain ⟨ι, _, w, z, hw, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
      choose ν hνK hνz using hz
      have := isProbabilityMeasure_sum hw hw1 ν
      refine ⟨⟨_, this⟩, ⟨ι, inferInstance, w, ν, hw, hw1, hνK, rfl⟩, ?_⟩
      funext j
      simp only [hΦ, ProbabilityMeasure.coe_mk, integral_sum_measure_eq hw ν (hseq j),
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hνz i]
    have hnot : Φ μ ∉ closure (convexHull ℝ (Φ '' K)) := by
      intro hmem
      apply hμ
      rw [hemb.isInducing.closure_eq_preimage_closure_image]
      exact closure_mono hhull hmem
    obtain ⟨ℓ, u, hℓK, hℓμ⟩ := geometric_hahn_banach_closed_point
      ((convex_convexHull ℝ _).closure) isClosed_closure hnot
    obtain ⟨N, hN⟩ := exists_eq_sum_of_strongDual ℓ
    set g : X →ᵇ ℝ := ∑ j ∈ Finset.range N, ℓ (Pi.single j 1) • hseq j with hg
    have hgint : ∀ ρ : ProbabilityMeasure X, ∫ x, g x ∂(ρ : Measure X) = ℓ (Φ ρ) := by
      intro ρ
      rw [hN, hg]
      simp only [coe_sum, coe_smul, Finset.sum_apply, smul_eq_mul]
      rw [integral_finsetSum _ fun j _ ↦ ((hseq j).integrable _).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, mul_comm]
    have hK : ∀ ν ∈ K, ∫ x, g x ∂(ν : Measure X) ≤ u := fun ν hν ↦ by
      rw [hgint]
      exact (hℓK _ (subset_closure (subset_convexHull ℝ _ ⟨ν, hν, rfl⟩))).le
    have := h g u hK
    rw [hgint] at this
    linarith

end GradientFlows
