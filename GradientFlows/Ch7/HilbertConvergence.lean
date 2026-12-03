module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). -/

public import GradientFlows.Ch7.WassersteinConvergence
public import GradientFlows.Ch5.StrongHilbertConvergence

/-!
# AGS Remark 7.1.11: `W_p` convergence in Hilbert spaces from weak narrow convergence and moments

For a separable real Hilbert space `X` and `1 ≤ p` (stronger than the book's `1 < p`):

  `W_p(μ_n, μ) → 0  ↔  μ_n → μ narrowly in P(X_ϖ)  ∧  ∫ ‖x‖^p dμ_n → ∫ ‖x‖^p dμ`   (7.1.16)

proved directly by combining Theorem 5.1.13 (`WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_moment`),
Lemma 5.1.7 (`unifIntegrableWRT_of_limsup_le`), and Proposition 7.1.5 (`Wasserstein.tendsto_iff_narrow_unifIntegrable`).

* `WeakNormData.tendsto_wasserstein_iff_weak_and_lintegral`: `(7.1.16)` with `∫⁻ ‖x‖ₑ^p`.
* `WeakNormData.tendsto_wasserstein_iff_weak_and_integral`: `(7.1.16)` with Bochner integral `∫ ‖x‖^p`.
* `WeakNormData.tendsto_wasserstein_zero_of_weak_and_integral`: raw `ProbabilityMeasure X` form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

namespace WeakNormData

variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (d : WeakNormData ι X)
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X] in
private theorem integrable_norm_rpow_of_hasFiniteMoment {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : HasFiniteMoment p μ) :
    Integrable (fun x : X ↦ ‖x‖ ^ p) μ := by
  have hp0 : 0 ≤ p := by linarith
  have hlt := lintegral_edist_rpow_lt_top hp hμ 0
  refine ⟨(continuous_norm.rpow_const fun _ ↦ Or.inr hp0).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)]
  convert hlt using 2
  funext x
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp0]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X] in
private theorem ofReal_integral_norm_rpow {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : HasFiniteMoment p μ) :
    ENNReal.ofReal (∫ x, ‖x‖ ^ p ∂μ) = ∫⁻ x, edist x 0 ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_norm_rpow_of_hasFiniteMoment hp hμ)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg x) p)]
  refine lintegral_congr fun x ↦ ?_
  rw [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hp0]

/-- **AGS Remark 7.1.11 (`(7.1.16)`, Bochner integral form)**: on a separable real Hilbert space
`X` with `1 ≤ p`, `μ_n → μ` in `Wasserstein X p` iff `μ_n → μ` narrowly in the weak Hilbert
topology `P(X_ϖ)` and `∫ ‖x‖^p dμ_n → ∫ ‖x‖^p dμ`. -/
theorem tendsto_wasserstein_iff_weak_and_integral {p : ℝ} [hp : Fact (1 ≤ p)]
    {μs : ℕ → Wasserstein X p} {μ : Wasserstein X p} :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ d.toWeakNormProb (μs n).toProbabilityMeasure) atTop
        (𝓝 (d.toWeakNormProb μ.toProbabilityMeasure)) ∧
      Tendsto (fun n ↦ ∫ x, ‖x‖ ^ p ∂((μs n).toProbabilityMeasure : Measure X)) atTop
        (𝓝 (∫ x, ‖x‖ ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
  have hp0 : 0 < p := by linarith [hp.out]
  constructor
  · intro hW
    have hnarrow : Tendsto (fun n ↦ (μs n).toProbabilityMeasure) atTop
        (𝓝 μ.toProbabilityMeasure) :=
      Wasserstein.continuous_toProbabilityMeasure.continuousAt.tendsto.comp hW
    have hweak : Tendsto (fun n ↦ d.toWeakNormProb (μs n).toProbabilityMeasure) atTop
        (𝓝 (d.toWeakNormProb μ.toProbabilityMeasure)) := by
      change Tendsto (fun n ↦ (μs n).toProbabilityMeasure.map d.toWeakNormCLM) atTop
        (𝓝 (μ.toProbabilityMeasure.map d.toWeakNormCLM))
      exact (ProbabilityMeasure.continuous_map d.toWeakNormCLM.continuous).continuousAt.tendsto.comp
        hnarrow
    have hlint : Tendsto (fun n ↦ ∫⁻ x, edist x 0 ^ p ∂((μs n).toProbabilityMeasure : Measure X))
        atTop (𝓝 (∫⁻ x, edist x 0 ^ p ∂(μ.toProbabilityMeasure : Measure X))) :=
      (Wasserstein.continuous_lintegral_edist_rpow (X := X) (p := p) 0).continuousAt.tendsto.comp hW
    have hfin : ∫⁻ x, edist x 0 ^ p ∂(μ.toProbabilityMeasure : Measure X) ≠ ⊤ :=
      (lintegral_edist_rpow_lt_top hp.out μ.hasFiniteMoment 0).ne
    have htoReal := (ENNReal.continuousAt_toReal hfin).tendsto.comp hlint
    refine ⟨hweak, ?_⟩
    have hconv : ∀ ν : Wasserstein X p,
        (∫⁻ x, edist x 0 ^ p ∂(ν.toProbabilityMeasure : Measure X)).toReal =
          ∫ x, ‖x‖ ^ p ∂(ν.toProbabilityMeasure : Measure X) := fun ν ↦ by
      rw [← ofReal_integral_norm_rpow hp.out ν.hasFiniteMoment,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    simpa only [Function.comp_def, hconv] using htoReal
  · rintro ⟨hweak, hmom⟩
    have hnarrow : Tendsto (fun n ↦ (μs n).toProbabilityMeasure) atTop
        (𝓝 μ.toProbabilityMeasure) :=
      d.tendsto_of_tendsto_weakNormProb_of_tendsto_moment hp0 hweak
        (integrable_norm_rpow_of_hasFiniteMoment hp.out μ.hasFiniteMoment)
        (fun n ↦ integrable_norm_rpow_of_hasFiniteMoment hp.out (μs n).hasFiniteMoment) hmom
    have hlint : Tendsto (fun n ↦ ∫⁻ x, edist x 0 ^ p ∂((μs n).toProbabilityMeasure : Measure X))
        atTop (𝓝 (∫⁻ x, edist x 0 ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
      have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmom
      simpa only [Function.comp_def, ofReal_integral_norm_rpow hp.out (μs _).hasFiniteMoment,
        ofReal_integral_norm_rpow hp.out μ.hasFiniteMoment] using this
    have hUI : HasUnifIntegrableMoments p 0
        (range fun n ↦ ((μs n).toProbabilityMeasure : Measure X)) := by
      refine unifIntegrableWRT_of_limsup_le hnarrow
        ((continuous_id.dist continuous_const).rpow_const fun _ ↦ Or.inr hp0.le) ?_ ?_ ?_
      · intro n
        simp only [ofReal_dist_rpow hp0.le]
        exact lintegral_edist_rpow_lt_top hp.out (μs n).hasFiniteMoment 0
      · simp only [ofReal_dist_rpow hp0.le]
        exact hlint.limsup_eq.le
      · simp only [ofReal_dist_rpow hp0.le]
        exact lintegral_edist_rpow_lt_top hp.out μ.hasFiniteMoment 0
    exact (Wasserstein.tendsto_iff_narrow_unifIntegrable 0).2 ⟨hnarrow, hUI⟩

/-- **AGS Remark 7.1.11 (`(7.1.16)`, `lintegral` form)**: `μ_n → μ` in `Wasserstein X p` iff
`μ_n → μ` narrowly in `P(X_ϖ)` and `∫⁻ ‖x‖ₑ^p dμ_n → ∫⁻ ‖x‖ₑ^p dμ`. -/
theorem tendsto_wasserstein_iff_weak_and_lintegral {p : ℝ} [hp : Fact (1 ≤ p)]
    {μs : ℕ → Wasserstein X p} {μ : Wasserstein X p} :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ d.toWeakNormProb (μs n).toProbabilityMeasure) atTop
        (𝓝 (d.toWeakNormProb μ.toProbabilityMeasure)) ∧
      Tendsto (fun n ↦ ∫⁻ x, ‖x‖ₑ ^ p ∂((μs n).toProbabilityMeasure : Measure X)) atTop
        (𝓝 (∫⁻ x, ‖x‖ₑ ^ p ∂(μ.toProbabilityMeasure : Measure X))) := by
  have hEq : ∀ ν : Wasserstein X p,
      ∫⁻ x, ‖x‖ₑ ^ p ∂(ν.toProbabilityMeasure : Measure X) =
        ENNReal.ofReal (∫ x, ‖x‖ ^ p ∂(ν.toProbabilityMeasure : Measure X)) := fun ν ↦ by
    rw [ofReal_integral_norm_rpow hp.out ν.hasFiniteMoment]
    exact lintegral_congr fun x ↦ by rw [edist_zero_right]
  rw [d.tendsto_wasserstein_iff_weak_and_integral]
  constructor
  · rintro ⟨hw, hm⟩
    refine ⟨hw, ?_⟩
    simpa only [Function.comp_def, ← hEq] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hm
  · rintro ⟨hw, hl⟩
    refine ⟨hw, ?_⟩
    have hfin : ∫⁻ x, ‖x‖ₑ ^ p ∂(μ.toProbabilityMeasure : Measure X) ≠ ⊤ := by
      rw [hEq]; exact ENNReal.ofReal_ne_top
    have htr := (ENNReal.continuousAt_toReal hfin).tendsto.comp hl
    simpa only [Function.comp_def, hEq,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)] using htr

/-- Raw `ProbabilityMeasure X` form of **AGS Remark 7.1.11 (`(7.1.16)`)**: for `1 ≤ p` and
`μ, μ_n ∈ P_p(X)`, `W_p(μ_n, μ) → 0` iff `μ_n → μ` narrowly in `P(X_ϖ)` and
`∫ ‖x‖^p dμ_n → ∫ ‖x‖^p dμ`. -/
theorem tendsto_wasserstein_zero_iff_weak_and_integral {p : ℝ} (hp : 1 ≤ p)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : ∀ n, HasFiniteMoment p (μs n : Measure X))
    (hμ : HasFiniteMoment p (μ : Measure X)) :
    Tendsto (fun n ↦ wasserstein p (μs n) μ) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)) ∧
      Tendsto (fun n ↦ ∫ x, ‖x‖ ^ p ∂(μs n : Measure X)) atTop
        (𝓝 (∫ x, ‖x‖ ^ p ∂(μ : Measure X))) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let ws : ℕ → Wasserstein X p := fun n ↦ ⟨μs n, hμs n⟩
  let w : Wasserstein X p := ⟨μ, hμ⟩
  have h1 : Tendsto (fun n ↦ wasserstein p (μs n) μ) atTop (𝓝 0) ↔ Tendsto ws atTop (𝓝 w) := by
    rw [tendsto_iff_edist_tendsto_0]
    rfl
  rw [h1]
  exact d.tendsto_wasserstein_iff_weak_and_integral

end WeakNormData

end GradientFlows
