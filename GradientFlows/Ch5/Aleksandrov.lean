module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch5.AleksandrovDiff
public import GradientFlows.Ch5.AleksandrovTaylor

/-!
# AGS Theorem 5.5.4 (Aleksandrov)

Assembles the parts of `AGS-5.5.4` (pp. 130–131): the subgradient layer and resolvent
(`ConvexResolvent.lean`), a.e. differentiability of the subdifferential (`AleksandrovDiff.lean`) and
the pointwise Taylor expansion and symmetry (`AleksandrovTaylor.lean`). The quadratic term is
`⟪H (y - x), y - x⟫ / 2`; the printed (5.5.4) omits one displacement.

## Main theorems
* `GradientFlows.aleksandrov` — Theorem 5.5.4.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped InnerProductSpace

namespace GradientFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Theorem 5.5.4 (Aleksandrov)**: a convex `g : E → ℝ` on a finite-dimensional real inner
product space has, at `μ`-a.e. `x`, a gradient `∇g(x)` and a symmetric `H = ∇²g(x)` such that
`∇g` restricted to `D(∇g)` has derivative `H` at `x`, every subgradient selection has derivative
`H` at `x`, and `g(y) = g(x) + ⟪∇g(x), y - x⟫ + ⟪H (y - x), y - x⟫ / 2 + o(‖y - x‖²)` (5.5.4). -/
theorem aleksandrov {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x ∧ ∃ H : E →L[ℝ] E, H.toLinearMap.IsSymmetric ∧
      HasFDerivWithinAt (gradient g) H {y | DifferentiableAt ℝ g y} x ∧
      (∀ s : E → E, (∀ y, HasSubgradientAt g (s y) y) → HasFDerivAt s H x) ∧
      (fun y ↦ g y - g x - ⟪gradient g x, y - x⟫_ℝ - ⟪H (y - x), y - x⟫_ℝ / 2)
        =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  filter_upwards [ae_subgradient_expansion μ hg, ae_hasFDerivAt_subgradient_selection μ hg]
    with x h1 h2
  obtain ⟨hgx, -⟩ := h1
  obtain ⟨H, hH⟩ := h2
  have hsel := hasSubgradientAt_convexSubgrad hg
  have hd : HasFDerivAt (convexSubgrad g) H x := hH _ hsel
  -- the two derivatives agree: the gradient is the selection on `D(∇g)`
  have hW : HasFDerivWithinAt (gradient g) H {y | DifferentiableAt ℝ g y} x :=
    hd.hasFDerivWithinAt.congr (fun y hy ↦ (convexSubgrad_eq_gradient_of_differentiableAt hy).symm)
      (convexSubgrad_eq_gradient_of_differentiableAt hgx).symm
  refine ⟨hgx, H, isSymmetric_of_hasFDerivAt_subgradient hsel hd, hW, hH, ?_⟩
  have := isLittleO_taylor_of_hasFDerivAt_subgradient hsel hd
  rwa [convexSubgrad_eq_gradient_of_differentiableAt hgx] at this

end GradientFlows
