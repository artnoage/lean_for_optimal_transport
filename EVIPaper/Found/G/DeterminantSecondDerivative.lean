module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.SmoothDeterminant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! codex. The first two derivatives of the determinant of a path of real
endomorphisms through the identity, as used in LMS23 (4.62d). -/

@[expose] public section

namespace EVIPaper

open Filter
open scoped Topology

private theorem hasDerivAt_det_matrix_line {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 + r • M).det) M.trace 0 := by
  let P : Polynomial ℝ := (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det
  have hP : HasDerivAt (fun r ↦ P.eval r) M.trace 0 := by
    rw [← Matrix.derivative_det_one_add_X_smul M]
    exact P.hasDerivAt 0
  apply hP.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro r
  change (1 + r • M).det = Polynomial.evalRingHom r ((1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det)
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_det_line (A : E →L[ℝ] E) :
    HasDerivAt (fun r : ℝ ↦ ((1 : E →L[ℝ] E) + r • A).det) (LinearMap.trace ℝ E A.toLinearMap) 0 := by
  classical
  let b := Module.finBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  apply (hasDerivAt_det_matrix_line (LinearMap.toMatrix b b A.toLinearMap)).congr_of_eventuallyEq
  filter_upwards with r
  change LinearMap.det ((1 + r • A : E →L[ℝ] E).toLinearMap) = _
  rw [← LinearMap.det_toMatrix b]
  simp

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_one_add_smul (A : E →L[ℝ] E) :
    HasDerivAt (fun r : ℝ ↦ (1 : E →L[ℝ] E) + r • A) A 0 := by
  have h : HasDerivAt (fun r : ℝ ↦ r • A) A 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const A
  simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (1 : E →L[ℝ] E)).fun_add h

private theorem det_differentiable (T : E →L[ℝ] E) :
    DifferentiableAt ℝ (fun L : E →L[ℝ] E ↦ L.det) T :=
  (contDiff_det_endomorphism E (n := 1)).differentiable (by norm_num) T

/-- The Fréchet derivative of the real determinant at the identity evaluates to the trace. -/
theorem fderiv_det_endomorphism_one_apply (A : E →L[ℝ] E) :
    fderiv ℝ (fun L : E →L[ℝ] E ↦ L.det) 1 A = LinearMap.trace ℝ E A.toLinearMap := by
  have h := (det_differentiable (1 : E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_one_add_smul A) (by simp)
  exact h.unique (hasDerivAt_det_line A)

/-- Differentiating determinant multiplicativity in a direction of the form T * A.
This identity also holds at singular T. -/
private theorem fderiv_det_endomorphism_mul (T A : E →L[ℝ] E) :
    fderiv ℝ (fun L : E →L[ℝ] E ↦ L.det) T (T * A) = T.det * LinearMap.trace ℝ E A.toLinearMap := by
  have hl := (hasDerivAt_one_add_smul A).const_mul T
  have h := (det_differentiable T).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  apply h.unique (((hasDerivAt_det_line A).const_mul T.det).congr_of_eventuallyEq ?_)
  filter_upwards with r
  exact map_mul (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ) T.toLinearMap ((1 + r • A : E →L[ℝ] E).toLinearMap)

/-- The first derivative of det B for a path through the identity at z. -/
theorem hasDerivAt_det_endomorphism_at_one {B : ℝ → E →L[ℝ] E} {A : E →L[ℝ] E} {z : ℝ}
    (h₀ : B z = 1) (hA : HasDerivAt B A z) :
    HasDerivAt (fun t ↦ (B t).det) (LinearMap.trace ℝ E A.toLinearMap) z := by
  simpa only [fderiv_det_endomorphism_one_apply, Function.comp_def] using
    (det_differentiable (1 : E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt_of_eq z hA h₀.symm

/-- The second derivative of a determinant at the identity is the trace of the
second derivative plus the square of the first trace minus the trace of the square. -/
theorem hasDerivAt_deriv_det_endomorphism_at_one {B : ℝ → E →L[ℝ] E} {A H : E →L[ℝ] E} {z : ℝ}
    (hB : ContDiffAt ℝ 2 B z) (h₀ : B z = 1) (hA : HasDerivAt B A z)
    (hH : HasDerivAt (deriv B) H z) :
    HasDerivAt (deriv (fun t ↦ (B t).det))
      (LinearMap.trace ℝ E H.toLinearMap + (LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
        LinearMap.trace ℝ E (A * A).toLinearMap) z := by
  let L (t : ℝ) := fderiv ℝ (fun T : E →L[ℝ] E ↦ T.det) (B t)
  have hL : HasDerivAt L (deriv L z) z :=
    (((contDiff_det_endomorphism E (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) (B z)).comp z hA.differentiableAt |>.hasDerivAt
  have htrace (K : E →L[ℝ] E) : L z K = LinearMap.trace ℝ E K.toLinearMap := by
    rw [show L z = fderiv ℝ (fun T : E →L[ℝ] E ↦ T.det) 1 by simp [L, h₀]]
    exact fderiv_det_endomorphism_one_apply K
  have hpair := hL.clm_apply (hA.mul_const A)
  have hprod := (hasDerivAt_det_endomorphism_at_one h₀ hA).mul_const (LinearMap.trace ℝ E A.toLinearMap)
  have hm := hpair.unique (hprod.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ fderiv_det_endomorphism_mul (B t) A))
  rw [h₀, one_mul, htrace] at hm
  have hactual := hL.clm_apply hH
  rw [hA.deriv, htrace, show deriv L z A + LinearMap.trace ℝ E H.toLinearMap =
      LinearMap.trace ℝ E H.toLinearMap + (LinearMap.trace ℝ E A.toLinearMap) ^ 2 -
      LinearMap.trace ℝ E (A * A).toLinearMap by nlinarith only [hm]] at hactual
  apply hactual.congr_of_eventuallyEq
  filter_upwards [hB.eventually (by decide)] with t ht
  exact ((det_differentiable (B t)).hasFDerivAt.comp_hasDerivAt t (ht.differentiableAt (by decide)).hasDerivAt).deriv

end EVIPaper
