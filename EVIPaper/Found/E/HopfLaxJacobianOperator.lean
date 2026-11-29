module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicMaps
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! codex. The spatial Jacobian of the characteristic formula in LMS23 (4.59a). -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The explicit Jacobian as a function of the signed elapsed time, potential,
gradient and relative differential of the gradient. -/
noncomputable def hopfLaxJacobianOperator (τ a : ℝ) (p : E) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    (fderiv ℝ (radialArctan : E → E) ((τ / hopfLaxCharFactor τ a) • p)).comp
      ((τ / hopfLaxCharFactor τ a) • A -
        (2 * τ ^ 2 / (hopfLaxCharFactor τ a) ^ 2) • (innerSL ℝ p).smulRight p)

@[simp] theorem hopfLaxJacobianOperator_zero (a : ℝ) (p : E) (A : E →L[ℝ] E) :
    hopfLaxJacobianOperator 0 a p A = ContinuousLinearMap.id ℝ E := by
  simp [hopfLaxJacobianOperator]

private theorem hasDerivAt_charScale {τ a : ℝ} (hF : hopfLaxCharFactor τ a ≠ 0) :
    HasDerivAt (fun z ↦ τ / hopfLaxCharFactor τ z) (-(2 * τ ^ 2 / (hopfLaxCharFactor τ a) ^ 2)) a := by
  have hd : HasDerivAt (fun z ↦ hopfLaxCharFactor τ z) (2 * τ) a := by
    simpa [hopfLaxCharFactor] using ((hasDerivAt_id' a).const_mul (2 * τ)).const_add 1
  convert! (hasDerivAt_const a τ).div hd hF using 1
  ring

private theorem smulRight_neg_smul (L : E →L[ℝ] ℝ) (p : E) (c : ℝ) :
    ((-c) • L).smulRight p = -(c • L.smulRight p) := by
  ext z
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply, smul_eq_mul,
    smul_smul, neg_mul, neg_smul]

/-- Relative differentiation of the explicit target with a nonzero factor.
The two input derivatives are tested on the same set. -/
theorem hasFDerivWithinAt_hopfLaxCharTarget {τ : ℝ} {f : E → ℝ} {g : E → E} {A : E →L[ℝ] E}
    {S : Set E} {x : E} (hf : HasFDerivWithinAt f (innerSL ℝ (g x)) S x)
    (hg : HasFDerivWithinAt g A S x) (hF : hopfLaxCharFactor τ (f x) ≠ 0)
    (hR : DifferentiableAt ℝ (radialArctan : E → E) ((τ / hopfLaxCharFactor τ (f x)) • g x)) :
    HasFDerivWithinAt (fun z ↦ hopfLaxCharTarget τ (f z) (g z) z)
      (hopfLaxJacobianOperator τ (f x) (g x) A) S x := by
  have hscale := (hasDerivAt_charScale hF).comp_hasFDerivWithinAt x hf
  have harg : HasFDerivWithinAt (fun z ↦ (τ / hopfLaxCharFactor τ (f z)) • g z)
      ((τ / hopfLaxCharFactor τ (f x)) • A -
        (2 * τ ^ 2 / (hopfLaxCharFactor τ (f x)) ^ 2) • (innerSL ℝ (g x)).smulRight (g x)) S x := by
    simpa only [Function.comp_apply, smulRight_neg_smul, sub_eq_add_neg] using hscale.fun_smul hg
  have hc := hR.hasFDerivAt.comp_hasFDerivWithinAt (g := (radialArctan : E → E)) x harg
  simpa only [hopfLaxCharTarget, hopfLaxJacobianOperator, Function.comp_apply, id_eq] using
    (hasFDerivWithinAt_id x S).fun_add hc

end EVIPaper
