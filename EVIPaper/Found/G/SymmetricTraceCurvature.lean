module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Normalized characteristic curvature

codex. For the curves in LMS23 (5.11), differentiating the product of the radius
and the real power of the Jacobian gives the trace identity (5.13). The spectral
theorem and Cauchy–Schwarz give (5.12), with equality in dimension one.
-/

@[expose] public section

namespace EVIPaper

open Filter
open scoped Topology

section Trace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →ₗ[ℝ] E}

private theorem trace_sq_eq_sum_eigenvalues_sq (hA : A.IsSymmetric) {n : ℕ}
    (hn : Module.finrank ℝ E = n) :
    LinearMap.trace ℝ E (A ^ 2) = ∑ i, (hA.eigenvalues hn i) ^ 2 := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (hA.eigenvectorBasis hn).toBasis, ← LinearMap.toMatrix_pow,
    hA.toMatrix_eigenvectorBasis hn, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

omit [FiniteDimensional ℝ E] in
/-- For a symmetric map the trace of its square is its squared Frobenius norm,
computed in any orthonormal basis. -/
theorem trace_square_eq_sum_norm_sq {ι : Type*} [Fintype ι] (hA : A.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) : LinearMap.trace ℝ E (A ^ 2) = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner (A ^ 2) b]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_two, Module.End.mul_apply, ← hA (b i) (A (b i)), real_inner_self_eq_norm_sq]

/-- Cauchy–Schwarz on the real eigenvalues of a symmetric linear map. -/
theorem sq_trace_le_finrank_mul_trace_square (hA : A.IsSymmetric) :
    (LinearMap.trace ℝ E A) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * LinearMap.trace ℝ E (A ^ 2) := by
  rw [hA.trace_eq_sum_eigenvalues (n := Module.finrank ℝ E) rfl,
    trace_sq_eq_sum_eigenvalues_sq hA (n := Module.finrank ℝ E) rfl]
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := hA.eigenvalues rfl))

/-- In dimension one the trace-square inequality is an identity. -/
theorem sq_trace_eq_trace_square_of_finrank_one (hA : A.IsSymmetric) (hd : Module.finrank ℝ E = 1) :
    (LinearMap.trace ℝ E A) ^ 2 = LinearMap.trace ℝ E (A ^ 2) := by
  rw [hA.trace_eq_sum_eigenvalues hd, trace_sq_eq_sum_eigenvalues_sq hA hd]
  simp

end Trace

/-- Product differentiation for the normalized second derivative of `γ δ^r`. -/
theorem normalized_secondDeriv_mul_rpow {γ δ : ℝ → ℝ} {q : ℝ} (r : ℝ)
    (hγ : ContDiffAt ℝ 2 γ q) (hδ : ContDiffAt ℝ 2 δ q) (hγq : 0 < γ q) (hδq : 0 < δ q) :
    deriv (deriv (fun t ↦ γ t * (δ t) ^ r)) q / (γ q * (δ q) ^ r) =
      deriv (deriv γ) q / γ q + 2 * r * (deriv γ q / γ q) * (deriv δ q / δ q) +
      r * (deriv (deriv δ) q / δ q) + r * (r - 1) * (deriv δ q / δ q) ^ 2 := by
  have hdγ := (hγ.differentiableAt (by decide)).hasDerivAt
  have hdδ := (hδ.differentiableAt (by decide)).hasDerivAt
  have hdγ' := ((hγ.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hdδ' := ((hδ.derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero).hasDerivAt
  have hproduct : deriv (fun t ↦ γ t * (δ t) ^ r) =ᶠ[𝓝 q]
      fun t ↦ deriv γ t * (δ t) ^ r + γ t * (deriv δ t * r * (δ t) ^ (r - 1)) := by
    filter_upwards [hγ.eventually (by decide), hδ.eventually (by decide),
      hδ.continuousAt.eventually_ne hδq.ne'] with t hγt hδt ht
    exact ((hγt.differentiableAt (by decide)).hasDerivAt.fun_mul
      ((hδt.differentiableAt (by decide)).hasDerivAt.rpow_const (Or.inl ht))).deriv
  have hfirst := hdγ'.fun_mul (hdδ.rpow_const (p := r) (Or.inl hδq.ne'))
  have hsecond := hdγ.fun_mul ((hdδ'.mul_const r).fun_mul
    (hdδ.rpow_const (p := r - 1) (Or.inl hδq.ne')))
  rw [((hfirst.fun_add hsecond).congr_of_eventuallyEq hproduct).deriv]
  simp only [Real.rpow_sub_one hδq.ne']
  field_simp [hγq.ne', hδq.ne', (Real.rpow_pos_of_pos hδq r).ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace identity (5.13) and curvature bounds (5.12) at every time where the
four characteristic derivative identities (4.62b,d) hold. -/
theorem characteristicCurvature_of_normalized_derivs {γ δ : ℝ → ℝ} {q a : ℝ} {p : E}
    {A : E →L[ℝ] E} (hd : 0 < Module.finrank ℝ E)
    (hγ : ContDiffAt ℝ 2 γ q) (hδ : ContDiffAt ℝ 2 δ q) (hγq : 0 < γ q) (hδq : 0 < δ q)
    (hA : A.toLinearMap.IsSymmetric)
    (hg₁ : deriv γ q / γ q = 2 * a) (hg₂ : deriv (deriv γ) q / γ q = ‖p‖ ^ 2)
    (hδ₁ : deriv δ q / δ q = LinearMap.trace ℝ E A.toLinearMap)
    (hδ₂ : deriv (deriv δ) q / δ q = (LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
      LinearMap.trace ℝ E (A.toLinearMap ^ 2) - 4 * a * LinearMap.trace ℝ E A.toLinearMap -
      4 * ‖p‖ ^ 2) :
    let d : ℝ := Module.finrank ℝ E
    let ρ (t : ℝ) := γ t * (δ t) ^ (1 / d)
    deriv (deriv ρ) q / ρ q =
      ((LinearMap.trace ℝ E A.toLinearMap) ^ 2 - d * LinearMap.trace ℝ E (A.toLinearMap ^ 2)) /
        d ^ 2 + (1 - 4 / d) * ‖p‖ ^ 2 ∧
    0 ≤ deriv (deriv γ) q / γ q ∧
    deriv (deriv ρ) q / ρ q ≤ (1 - 4 / d) * (deriv (deriv γ) q / γ q) ∧
    (Module.finrank ℝ E = 1 → deriv (deriv ρ) q / ρ q = -3 * (deriv (deriv γ) q / γ q)) := by
  intro d ρ
  have hd' : 0 < d := Nat.cast_pos.mpr hd
  have hcurv : deriv (deriv ρ) q / ρ q =
      ((LinearMap.trace ℝ E A.toLinearMap) ^ 2 - d * LinearMap.trace ℝ E (A.toLinearMap ^ 2)) /
        d ^ 2 + (1 - 4 / d) * ‖p‖ ^ 2 := by
    rw [normalized_secondDeriv_mul_rpow (1 / d) hγ hδ hγq hδq, hg₁, hg₂, hδ₁, hδ₂]
    field_simp [hd'.ne']
    ring
  refine ⟨hcurv, by rw [hg₂]; positivity, ?_, ?_⟩
  · rw [hcurv, hg₂]
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sq_trace_le_finrank_mul_trace_square hA)) (sq_nonneg d))
  · intro hone
    have he : d = 1 := by simp [d, hone]
    rw [hcurv, hg₂, he, sq_trace_eq_trace_square_of_finrank_one hA hone]
    ring

end EVIPaper
