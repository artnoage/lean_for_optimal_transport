module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch7.Wasserstein
public import GradientFlows.Ch6.Duality

/-!
# AGS (7.1.2): Kantorovich–Rubinstein duality

The book states `W_1(μ, ν) = sup {∫ ϕ d(μ − ν) : ϕ 1-Lipschitz}` for measures with bounded support.
We prove two stronger forms.

* `wassersteinPow_one_eq_iSup`: for **all** Borel probability measures, `W_1(μ, ν) ∈ [0, ∞]` is the
  supremum over **bounded** 1-Lipschitz `ϕ`.
* `isLUB_wasserstein_one`: for `μ, ν ∈ P_1(X)` (which includes bounded supports), `W_1(μ, ν)` is the
  least upper bound over **all** 1-Lipschitz `ϕ : X → ℝ`.

The proof uses Theorem 6.1.1 (`kantorovichCost_eq_iSup`): an admissible pair `(ϕ, ψ)` for the cost `d`
is improved to `(ψ^d, −ψ^d)`, where `ψ^d(x) = inf_y (d(x, y) − ψ(y))` is bounded and 1-Lipschitz.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GradientFlows

variable {X : Type*} [MetricSpace X]

/-! ### The `d`-transform of a bounded function -/

section DistTransform

/-- `ψ^d(x) = inf_y (d(x, y) − ψ(y))`, the `c`-transform of `ψ` for the cost `c = d`. -/
noncomputable def distTransform (ψ : X →ᵇ ℝ) (x : X) : ℝ := ⨅ y, (dist x y - ψ y)

theorem bddBelow_distTransform (ψ : X →ᵇ ℝ) (x : X) :
    BddBelow (range fun y ↦ dist x y - ψ y) := by
  refine ⟨-‖ψ‖, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : ψ y ≤ ‖ψ‖ := (le_abs_self _).trans (ψ.norm_coe_le_norm y)
  linarith [dist_nonneg (x := x) (y := y)]

theorem distTransform_le (ψ : X →ᵇ ℝ) (x y : X) : distTransform ψ x ≤ dist x y - ψ y :=
  ciInf_le (bddBelow_distTransform ψ x) y

theorem le_distTransform [Nonempty X] (ψ : X →ᵇ ℝ) {x : X} {a : ℝ}
    (h : ∀ y, a ≤ dist x y - ψ y) : a ≤ distTransform ψ x :=
  le_ciInf h

theorem distTransform_le_neg (ψ : X →ᵇ ℝ) (x : X) : distTransform ψ x ≤ -ψ x := by
  have := distTransform_le ψ x x
  rwa [dist_self, zero_sub] at this

theorem neg_norm_le_distTransform [Nonempty X] (ψ : X →ᵇ ℝ) (x : X) :
    -‖ψ‖ ≤ distTransform ψ x :=
  le_distTransform ψ fun y ↦ by
    have h1 : ψ y ≤ ‖ψ‖ := (le_abs_self _).trans (ψ.norm_coe_le_norm y)
    linarith [dist_nonneg (x := x) (y := y)]

theorem lipschitzWith_distTransform [Nonempty X] (ψ : X →ᵇ ℝ) :
    LipschitzWith 1 (distTransform ψ) :=
  LipschitzWith.of_le_add fun x x' ↦ by
    have : distTransform ψ x - dist x x' ≤ distTransform ψ x' :=
      le_distTransform ψ fun y ↦ by
        have h1 := distTransform_le ψ x y
        have h2 := dist_triangle x x' y
        linarith
    linarith

/-- `ψ^d` as a bounded continuous function. -/
noncomputable def distTransformBCF [Nonempty X] (ψ : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨distTransform ψ, (lipschitzWith_distTransform ψ).continuous⟩
    (2 * ‖ψ‖) fun x y ↦ by
      have hx1 := neg_norm_le_distTransform ψ x
      have hy1 := neg_norm_le_distTransform ψ y
      have hx2 := distTransform_le_neg ψ x
      have hy2 := distTransform_le_neg ψ y
      have hx3 : -ψ x ≤ ‖ψ‖ := (neg_le_abs _).trans (ψ.norm_coe_le_norm x)
      have hy3 : -ψ y ≤ ‖ψ‖ := (neg_le_abs _).trans (ψ.norm_coe_le_norm y)
      change dist (distTransform ψ x) (distTransform ψ y) ≤ 2 * ‖ψ‖
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith

theorem distTransformBCF_apply [Nonempty X] (ψ : X →ᵇ ℝ) (x : X) :
    distTransformBCF ψ x = distTransform ψ x := rfl

end DistTransform

theorem coe_distPowCost_one (x y : X) : (distPowCost 1 (x, y) : EReal) = (dist x y : EReal) := by
  rw [distPowCost, ENNReal.rpow_one, edist_dist, EReal.coe_ennreal_ofReal,
    max_eq_left dist_nonneg]

/-- A 1-Lipschitz function is integrable against a probability measure with finite first moment. -/
theorem integrable_of_lipschitzWith_one [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : HasFiniteMoment 1 μ) {ϕ : X → ℝ}
    (hϕ : LipschitzWith 1 ϕ) : Integrable ϕ μ := by
  obtain ⟨x₀, hx₀⟩ := hμ
  have hd : Integrable (fun x ↦ dist x x₀) μ := by
    refine ⟨(continuous_id.dist continuous_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ dist_nonneg)]
    simpa only [Real.rpow_one] using hx₀
  refine ((integrable_const |ϕ x₀|).add hd).mono' hϕ.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have h1 := hϕ.dist_le_mul x x₀
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
  rw [Real.norm_eq_abs, Pi.add_apply]
  have h2 := abs_sub_abs_le_abs_sub (ϕ x) (ϕ x₀)
  linarith

variable [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

omit [SeparableSpace X] [BorelSpace X] in
theorem wasserstein_one (μ ν : ProbabilityMeasure X) :
    wasserstein 1 μ ν = wassersteinPow 1 μ ν := by
  rw [wasserstein, div_one, ENNReal.rpow_one]

omit [MetricSpace X] [SeparableSpace X] [BorelSpace X] in
theorem nonempty_of_probabilityMeasure (μ : ProbabilityMeasure X) : Nonempty X := by
  rcases isEmpty_or_nonempty X with h | h
  · have := measure_univ (μ := (μ : Measure X))
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
    exact absurd this zero_ne_one
  · exact h

/-- **Kantorovich–Rubinstein duality (7.1.2)**, for all Borel probability measures: `W_1(μ, ν)` (in
`[0, ∞]`) is the supremum of `∫ ϕ dμ − ∫ ϕ dν` over bounded 1-Lipschitz `ϕ`. -/
theorem wassersteinPow_one_eq_iSup (hX : RadonSpace X) (μ ν : ProbabilityMeasure X) :
    (wassersteinPow 1 μ ν : EReal) = ⨆ (ϕ : X →ᵇ ℝ) (_ : LipschitzWith 1 ϕ),
      ((∫ x, ϕ x ∂(μ : Measure X) - ∫ x, ϕ x ∂(ν : Measure X) : ℝ) : EReal) := by
  have := nonempty_of_probabilityMeasure μ
  rw [wassersteinPow, kantorovichCost_eq_iSup hX hX
    (show Continuous (distPowCost 1 : X × X → ℝ≥0∞) from continuous_distPowCost 1).lowerSemicontinuous]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun ϕ ψ ↦ iSup_le fun hadm ↦ ?_
    have hadm' : ∀ x y, ϕ x + ψ y ≤ dist x y := fun x y ↦ by
      have := hadm x y
      rwa [coe_distPowCost_one, EReal.coe_le_coe_iff] at this
    refine le_iSup₂_of_le (distTransformBCF ψ) (lipschitzWith_distTransform ψ) ?_
    rw [EReal.coe_le_coe_iff]
    have h1 : ∫ x, ϕ x ∂(μ : Measure X) ≤ ∫ x, distTransformBCF ψ x ∂(μ : Measure X) :=
      integral_mono (ϕ.integrable _) ((distTransformBCF ψ).integrable _) fun x ↦
        le_distTransform ψ fun y ↦ by linarith [hadm' x y]
    have h2 : ∫ y, ψ y ∂(ν : Measure X) ≤ ∫ y, -distTransformBCF ψ y ∂(ν : Measure X) :=
      integral_mono (ψ.integrable _) ((distTransformBCF ψ).integrable _).neg fun y ↦ by
        have := distTransform_le_neg ψ y
        simp only [distTransformBCF_apply]
        linarith
    rw [integral_neg] at h2
    linarith
  · refine iSup₂_le fun ϕ hϕ ↦ ?_
    refine le_iSup_of_le ϕ (le_iSup_of_le (-ϕ) (le_iSup_of_le (fun x y ↦ ?_) ?_))
    · rw [coe_distPowCost_one, EReal.coe_le_coe_iff, BoundedContinuousFunction.neg_apply]
      have := hϕ.le_add_mul x y
      rw [NNReal.coe_one, one_mul] at this
      linarith
    · simp only [BoundedContinuousFunction.neg_apply, integral_neg, sub_eq_add_neg, le_refl]

/-- **Kantorovich–Rubinstein duality (7.1.2)** on `P_1(X)`: `W_1(μ, ν)` is the least upper bound of
`∫ ϕ dμ − ∫ ϕ dν` over all 1-Lipschitz `ϕ : X → ℝ`. This covers the book's case of bounded
supports. -/
theorem isLUB_wasserstein_one (hX : RadonSpace X) {μ ν : ProbabilityMeasure X}
    (hμ : HasFiniteMoment 1 (μ : Measure X)) (hν : HasFiniteMoment 1 (ν : Measure X)) :
    IsLUB {t : ℝ | ∃ ϕ : X → ℝ, LipschitzWith 1 ϕ ∧
        ∫ x, ϕ x ∂(μ : Measure X) - ∫ x, ϕ x ∂(ν : Measure X) = t}
      (wasserstein 1 μ ν).toReal := by
  rw [wasserstein_one]
  have hfin := wassersteinPow_ne_top le_rfl hμ hν
  constructor
  · rintro t ⟨ϕ, hϕ, rfl⟩
    obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hX
      (show Continuous (distPowCost 1 : X × X → ℝ≥0∞) from continuous_distPowCost 1).lowerSemicontinuous
      μ ν
    have hfst : (γ : Measure (X × X)).map Prod.fst = (μ : Measure X) := hγ.1.1
    have hsnd : (γ : Measure (X × X)).map Prod.snd = (ν : Measure X) := hγ.1.2
    have hiμ := integrable_of_lipschitzWith_one hμ hϕ
    have hiν := integrable_of_lipschitzWith_one hν hϕ
    rw [← hfst] at hiμ
    rw [← hsnd] at hiν
    have hi1 : Integrable (fun z : X × X ↦ ϕ z.1) (γ : Measure (X × X)) :=
      hiμ.comp_measurable measurable_fst
    have hi2 : Integrable (fun z : X × X ↦ ϕ z.2) (γ : Measure (X × X)) :=
      hiν.comp_measurable measurable_snd
    have hcost : ∫⁻ z, edist z.1 z.2 ∂(γ : Measure (X × X)) = wassersteinPow 1 μ ν := by
      rw [wassersteinPow, ← hγ.2, planCost]
      simp only [distPowCost, ENNReal.rpow_one]
    have hmeas : AEMeasurable (fun z : X × X ↦ edist z.1 z.2) (γ : Measure (X × X)) :=
      continuous_edist.measurable.aemeasurable
    have hd : Integrable (fun z : X × X ↦ (edist z.1 z.2).toReal) (γ : Measure (X × X)) :=
      integrable_toReal_of_lintegral_ne_top hmeas (hcost ▸ hfin)
    calc ∫ x, ϕ x ∂(μ : Measure X) - ∫ x, ϕ x ∂(ν : Measure X)
        = ∫ z, (ϕ z.1 - ϕ z.2) ∂(γ : Measure (X × X)) := by
          rw [integral_sub hi1 hi2, ← hfst, ← hsnd,
            integral_map measurable_fst.aemeasurable hϕ.continuous.aestronglyMeasurable,
            integral_map measurable_snd.aemeasurable hϕ.continuous.aestronglyMeasurable]
      _ ≤ ∫ z, (edist z.1 z.2).toReal ∂(γ : Measure (X × X)) :=
          integral_mono (hi1.sub hi2) hd fun z ↦ by
            have := hϕ.le_add_mul z.1 z.2
            rw [NNReal.coe_one, one_mul] at this
            rw [← dist_edist]
            linarith
      _ = (wassersteinPow 1 μ ν).toReal := by
          rw [integral_toReal hmeas (Eventually.of_forall fun z ↦ edist_lt_top _ _), hcost]
  · intro b hb
    have hle : (wassersteinPow 1 μ ν : EReal) ≤ b := by
      rw [wassersteinPow_one_eq_iSup hX μ ν]
      exact iSup₂_le fun ϕ hϕ ↦ EReal.coe_le_coe_iff.2 (hb ⟨ϕ, hϕ, rfl⟩)
    rwa [← EReal.coe_ennreal_toReal hfin, EReal.coe_le_coe_iff] at hle

end GradientFlows
