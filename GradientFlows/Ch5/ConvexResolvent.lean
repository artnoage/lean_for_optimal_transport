module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Convex subdifferentials and the Minty resolvent on finite-dimensional inner product spaces

Part (A) of `AGS-5.5.4` (Theorem 5.5.4, Aleksandrov, pp. 130–131 of Ambrosio, Gigli and Savaré,
*Gradient Flows*, second edition, 2008).

Provides the subdifferential predicate `HasSubgradientAt`, monotonicity and strict-convexity
injectivity of `∇g`, continuity, local Lipschitz bounds, a.e. differentiability of convex
functions, local boundedness and upper semicontinuity of `∂g` at differentiability points, and the
single-valued, surjective, firmly nonexpansive (1-Lipschitz) Minty / proximal resolvent
`convexResolvent g = (I + ∂g)⁻¹`.

## Main definitions
* `GradientFlows.HasSubgradientAt` — `g x + ⟪p, y - x⟫ ≤ g y` for all `y`.
* `GradientFlows.convexSubgrad` — canonical subgradient selection agreeing with `gradient g` on `D(∇g)`.
* `GradientFlows.convexResolvent` — the Minty / proximal resolvent `(I + ∂g)⁻¹`.

## Main theorems
* `GradientFlows.HasSubgradientAt.monotone`, `GradientFlows.gradient_monotone`,
  `GradientFlows.gradient_strict_monotone_of_strictConvexOn`,
  `GradientFlows.gradient_injOn_of_strictConvexOn` — monotonicity and injectivity of `∇g` (p. 131).
* `GradientFlows.hasSubgradientAt_gradient`,
  `GradientFlows.HasSubgradientAt.eq_gradient_of_differentiableAt` — characterization at points
  of differentiability.
* `GradientFlows.ConvexOn.continuous_of_finiteDimensional`,
  `GradientFlows.ConvexOn.exists_hasSubgradientAt`,
  `GradientFlows.ConvexOn.exists_subgradient_bound_on_closedBall`,
  `GradientFlows.ConvexOn.exists_lipschitzOnWith_closedBall`,
  `GradientFlows.ConvexOn.ae_differentiableAt`,
  `GradientFlows.HasSubgradientAt.tendsto_gradient_of_differentiableAt`,
  `GradientFlows.hasSubgradientAt_convexSubgrad`,
  `GradientFlows.convexSubgrad_eq_gradient_of_differentiableAt` — regularity of convex
  functions and their subdifferentials.
* `GradientFlows.ConvexOn.existsUnique_resolvent`,
  `GradientFlows.hasSubgradientAt_convexResolvent`, `GradientFlows.convexResolvent_eq_iff`,
  `GradientFlows.convexResolvent_add_of_hasSubgradientAt`,
  `GradientFlows.convexResolvent_add_gradient`, `GradientFlows.convexResolvent_surjective`,
  `GradientFlows.norm_sq_convexResolvent_sub_le`, `GradientFlows.lipschitzWith_convexResolvent` —
  the Minty resolvent `(I + ∂g)⁻¹`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Section 1: Subgradients, monotonicity, and characterization at differentiability points -/

section SubgradientBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is a subgradient of `g : E → ℝ` at `x`: `g x + ⟨p, y - x⟩ ≤ g y` for all `y`. -/
def HasSubgradientAt (g : E → ℝ) (p x : E) : Prop :=
  ∀ y : E, g x + ⟪p, y - x⟫ ≤ g y

/-- Monotonicity of the subdifferential: `⟨p₁ - p₂, x₁ - x₂⟩ ≥ 0`. -/
theorem HasSubgradientAt.monotone {g : E → ℝ} {p₁ p₂ x₁ x₂ : E}
    (h₁ : HasSubgradientAt g p₁ x₁) (h₂ : HasSubgradientAt g p₂ x₂) :
    0 ≤ ⟪p₁ - p₂, x₁ - x₂⟫ := by
  have h12 := h₁ x₂
  have h21 := h₂ x₁
  have hsum : ⟪p₁, x₂ - x₁⟫ + ⟪p₂, x₁ - x₂⟫ ≤ 0 := by linarith
  have heq : ⟪p₁ - p₂, x₁ - x₂⟫ = -(⟪p₁, x₂ - x₁⟫ + ⟪p₂, x₁ - x₂⟫) := by
    rw [inner_sub_left, ← neg_sub x₁ x₂, inner_neg_right]
    ring
  linarith

/-- Strict monotonicity of the subdifferential for a strictly convex function. -/
theorem HasSubgradientAt.strict_monotone_of_strictConvexOn {g : E → ℝ}
    (hg : StrictConvexOn ℝ univ g) {p₁ p₂ x₁ x₂ : E} (hne : x₁ ≠ x₂)
    (h₁ : HasSubgradientAt g p₁ x₁) (h₂ : HasSubgradientAt g p₂ x₂) :
    0 < ⟪p₁ - p₂, x₁ - x₂⟫ := by
  set m : E := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hlt : g m < (1 / 2 : ℝ) * g x₁ + (1 / 2 : ℝ) * g x₂ :=
    hg.2 (mem_univ x₁) (mem_univ x₂) hne (by norm_num) (by norm_num) (by norm_num)
  have hm1 : m - x₁ = (1 / 2 : ℝ) • (x₂ - x₁) := by
    simp only [m, smul_sub]
    module
  have hm2 : m - x₂ = (1 / 2 : ℝ) • (x₁ - x₂) := by
    simp only [m, smul_sub]
    module
  have h1m := h₁ m
  have h2m := h₂ m
  rw [hm1, inner_smul_right] at h1m
  rw [hm2, inner_smul_right] at h2m
  have hsum : (1 / 2 : ℝ) * ⟪p₁, x₂ - x₁⟫ + (1 / 2 : ℝ) * ⟪p₂, x₁ - x₂⟫ < 0 := by linarith
  have heq : ⟪p₁ - p₂, x₁ - x₂⟫ = -(⟪p₁, x₂ - x₁⟫ + ⟪p₂, x₁ - x₂⟫) := by
    rw [inner_sub_left, ← neg_sub x₁ x₂, inner_neg_right]
    ring
  linarith

/-- At a point where `g` is differentiable, every subgradient equals `gradient g x`. -/
theorem HasSubgradientAt.eq_gradient_of_differentiableAt [CompleteSpace E]
    {g : E → ℝ} {p x : E} (hp : HasSubgradientAt g p x) (hd : DifferentiableAt ℝ g x) :
    p = gradient g x := by
  have hgrad : HasGradientAt g (gradient g x) x := hd.hasGradientAt
  have hle : ∀ w : E, ⟪p - gradient g x, w⟫ ≤ 0 := by
    intro w
    let φ : ℝ → ℝ := fun t => g (x + t • w)
    have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add x
    have hgrad0 : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g x))
        ((fun t : ℝ => x + t • w) 0) := by simpa using hgrad.hasFDerivAt
    have hcomp := (hgrad0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
    have hslope : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient g x, w⟫) := by
      have h := hcomp.tendsto_slope_zero_right
      simpa [φ, smul_eq_mul, div_eq_inv_mul, InnerProductSpace.toDual_apply_apply] using h
    have hbound : ∀ t : ℝ, 0 < t → ⟪p, w⟫ ≤ (φ t - φ 0) / t := fun t ht => by
      have hsub := hp (x + t • w)
      simp only [add_sub_cancel_left, inner_smul_right] at hsub
      rw [le_div_iff₀ ht]
      change ⟪p, w⟫ * t ≤ g (x + t • w) - g (x + (0 : ℝ) • w)
      simp only [zero_smul, add_zero]
      linarith
    have hlim : ⟪p, w⟫ ≤ ⟪gradient g x, w⟫ :=
      ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun t ht => hbound t ht)
    rw [inner_sub_left]
    linarith
  have h0 : ‖p - gradient g x‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hle (p - gradient g x)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))

/-- For a convex function `g : E → ℝ`, `gradient g x` is a subgradient at every point of
differentiability. -/
theorem hasSubgradientAt_gradient [CompleteSpace E] {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x : E} (hd : DifferentiableAt ℝ g x) :
    HasSubgradientAt g (gradient g x) x := by
  intro y
  have hgrad : HasGradientAt g (gradient g x) x := hd.hasGradientAt
  let φ : ℝ → ℝ := fun t => g (x + t • (y - x))
  have hline : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (y - x) |>.const_add x
  have hgrad0 : HasFDerivAt g (InnerProductSpace.toDual ℝ E (gradient g x))
      ((fun t : ℝ => x + t • (y - x)) 0) := by simpa using hgrad.hasFDerivAt
  have hcomp := (hgrad0.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  have hslope : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪gradient g x, y - x⟫) := by
    have h := hcomp.tendsto_slope_zero_right
    simpa [φ, smul_eq_mul, div_eq_inv_mul, InnerProductSpace.toDual_apply_apply] using h
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, (φ t - φ 0) / t ≤ g y - g x := by
    rintro t ⟨ht0, ht1⟩
    have hconv := hg.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcomb] at hconv
    rw [div_le_iff₀ ht0]
    change g (x + t • (y - x)) - g (x + (0 : ℝ) • (y - x)) ≤ (g y - g x) * t
    simp only [zero_smul, add_zero]
    simp only [smul_eq_mul] at hconv
    linarith
  have hlim : ⟪gradient g x, y - x⟫ ≤ g y - g x :=
    le_of_tendsto hslope (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)
  linarith

/-- **AGS p. 131**: `∇g` is monotone on its domain of differentiability `D(∇g)`. -/
theorem gradient_monotone [CompleteSpace E] {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x₁ x₂ : E} (h₁ : DifferentiableAt ℝ g x₁) (h₂ : DifferentiableAt ℝ g x₂) :
    0 ≤ ⟪gradient g x₁ - gradient g x₂, x₁ - x₂⟫ :=
  (hasSubgradientAt_gradient hg h₁).monotone (hasSubgradientAt_gradient hg h₂)

/-- **AGS p. 131**: `∇g` is strictly monotone on `D(∇g)` when `g` is strictly convex. -/
theorem gradient_strict_monotone_of_strictConvexOn [CompleteSpace E] {g : E → ℝ}
    (hg : StrictConvexOn ℝ univ g) {x₁ x₂ : E} (hne : x₁ ≠ x₂)
    (h₁ : DifferentiableAt ℝ g x₁) (h₂ : DifferentiableAt ℝ g x₂) :
    0 < ⟪gradient g x₁ - gradient g x₂, x₁ - x₂⟫ :=
  (hasSubgradientAt_gradient hg.convexOn h₁).strict_monotone_of_strictConvexOn hg hne
    (hasSubgradientAt_gradient hg.convexOn h₂)

/-- **AGS p. 131**: `∇g` is injective on `D(∇g)` when `g` is strictly convex. -/
theorem gradient_injOn_of_strictConvexOn [CompleteSpace E] {g : E → ℝ}
    (hg : StrictConvexOn ℝ univ g) :
    InjOn (gradient g) {x : E | DifferentiableAt ℝ g x} := by
  intro x₁ h₁ x₂ h₂ heq
  by_contra hne
  have hpos := gradient_strict_monotone_of_strictConvexOn hg hne h₁ h₂
  rw [heq, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

end SubgradientBasic

/-! ### Section 2: Finite-dimensional regularity of convex functions and `∂g` -/

section FiniteDimConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every convex function `g : E → ℝ` on a finite-dimensional real inner product space is
continuous. -/
theorem ConvexOn.continuous_of_finiteDimensional {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    Continuous g :=
  continuousOn_univ.mp (hg.continuousOn isOpen_univ)

/-- Every convex function `g : E → ℝ` on a finite-dimensional real inner product space has a
nonempty subdifferential at every point `x`. -/
theorem ConvexOn.exists_hasSubgradientAt {g : E → ℝ} (hg : ConvexOn ℝ univ g) (x : E) :
    ∃ p : E, HasSubgradientAt g p x := by
  have hg_cont : Continuous g := ConvexOn.continuous_of_finiteDimensional hg
  let U : Set (E × ℝ) := {z | g z.1 < z.2}
  have hU_open : IsOpen U := isOpen_lt (hg_cont.comp continuous_fst) continuous_snd
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    change g (a • z₁.1 + b • z₂.1) < a * z₁.2 + b * z₂.2
    calc g (a • z₁.1 + b • z₂.1)
        ≤ a * g z₁.1 + b * g z₂.1 := hg.2 (mem_univ _) (mem_univ _) ha hb hab
      _ < a * z₁.2 + b * z₂.2 := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            subst hb1; simp only [zero_mul, zero_add, one_mul]; exact hz₂
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz₁ ha')
              (mul_le_mul_of_nonneg_left (le_of_lt hz₂) hb)
  have hnot : (x, g x) ∉ U := by change ¬ g x < g x; exact lt_irrefl _
  obtain ⟨Λ, hsep⟩ := geometric_hahn_banach_point_open hU_conv hU_open hnot
  let d : ℝ := Λ (0, 1)
  have hsplit : ∀ (y : E) (t : ℝ), Λ (y, t) = Λ (y, 0) + t * d := fun y t => by
    have heq : (y, t) = (y, 0) + t • ((0, 1) : E × ℝ) := by ext <;> simp
    rw [heq, map_add, map_smul]; rfl
  have hd : 0 < d := by
    have h1 := hsep (x, g x + 1) (show g x < g x + 1 by linarith)
    rw [hsplit x (g x), hsplit x (g x + 1)] at h1
    linarith
  let L : E →L[ℝ] ℝ := (-(d⁻¹)) • (Λ.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let p : E := (InnerProductSpace.toDual ℝ E).symm L
  refine ⟨p, fun y => ?_⟩
  have hinner : ⟪p, y - x⟫ = -(d⁻¹) * (Λ (y, 0) - Λ (x, 0)) := by
    have h1 : ⟪p, y - x⟫ = L (y - x) := by
      simp [p]
    rw [h1]
    change -(d⁻¹) * Λ (y - x, 0) = -(d⁻¹) * (Λ (y, 0) - Λ (x, 0))
    have hsub : (y - x, (0 : ℝ)) = (y, 0) - (x, 0) := by ext <;> simp
    rw [hsub, map_sub]
  -- For every `ε > 0`, `(y, g y + ε) ∈ U` gives `Λ (x, g x) < Λ (y, g y + ε)`.
  have hle_all : ∀ ε > 0, Λ (x, 0) + g x * d ≤ Λ (y, 0) + (g y + ε) * d := fun ε hε => by
    have h1 := hsep (y, g y + ε) (show g y < g y + ε by linarith)
    rw [hsplit x (g x), hsplit y (g y + ε)] at h1
    exact h1.le
  have hle : Λ (x, 0) + g x * d ≤ Λ (y, 0) + g y * d := by
    by_contra hlt
    push Not at hlt
    set δ := (Λ (x, 0) + g x * d - (Λ (y, 0) + g y * d)) / (2 * d)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (mul_pos two_pos hd)
    have h1 := hle_all δ hδ
    have h2 : δ * d = (Λ (x, 0) + g x * d - (Λ (y, 0) + g y * d)) / 2 := by
      dsimp [δ]; field_simp [hd.ne']
    linarith
  rw [hinner]
  have hdiv : -(Λ (y, 0) - Λ (x, 0)) ≤ (g y - g x) * d := by linarith
  have h3 := (div_le_iff₀ hd).mpr hdiv
  linarith [show -(d⁻¹) * (Λ (y, 0) - Λ (x, 0)) = -(Λ (y, 0) - Λ (x, 0)) / d by ring]

/-- Local boundedness of the subdifferential `∂g` on any closed ball. -/
theorem ConvexOn.exists_subgradient_bound_on_closedBall {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    (x₀ : E) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall x₀ R, ∀ p : E, HasSubgradientAt g p x → ‖p‖ ≤ M := by
  have hg_cont : Continuous g := ConvexOn.continuous_of_finiteDimensional hg
  have hcomp : IsCompact (Metric.closedBall x₀ (max R 0 + 1)) := isCompact_closedBall _ _
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨2 * max M₁ 0, by positivity, fun x hx p hp => ?_⟩
  by_cases hp0 : p = 0
  · rw [hp0, norm_zero]; positivity
  · have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    let u : E := x + ‖p‖⁻¹ • p
    have hu_mem : u ∈ Metric.closedBall x₀ (max R 0 + 1) := by
      rw [Metric.mem_closedBall] at hx ⊢
      calc dist u x₀ ≤ dist u x + dist x x₀ := dist_triangle u x x₀
        _ = ‖‖p‖⁻¹ • p‖ + dist x x₀ := by simp [u, dist_eq_norm]
        _ = 1 + dist x x₀ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpn.le),
              inv_mul_cancel₀ hpn.ne']
        _ ≤ 1 + R := by linarith
        _ ≤ max R 0 + 1 := by linarith [le_max_left R 0]
    have hx_mem : x ∈ Metric.closedBall x₀ (max R 0 + 1) :=
      Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0]) hx
    have hgu : |g u| ≤ max M₁ 0 := (hM₁ u hu_mem).trans (le_max_left _ _)
    have hgx : |g x| ≤ max M₁ 0 := (hM₁ x hx_mem).trans (le_max_left _ _)
    have hsub := hp u
    have hinner : ⟪p, u - x⟫ = ‖p‖ := by
      simp only [u, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpn.ne']
    rw [hinner] at hsub
    linarith [(abs_le.mp hgu).2, (abs_le.mp hgx).1]

/-- Every convex function `g : E → ℝ` on a finite-dimensional real inner product space is
Lipschitz on every closed ball. -/
theorem ConvexOn.exists_lipschitzOnWith_closedBall {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    (x₀ : E) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K g (Metric.closedBall x₀ R) := by
  obtain ⟨M, hM0, hM⟩ := ConvexOn.exists_subgradient_bound_on_closedBall hg x₀ R
  refine ⟨⟨M, hM0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  obtain ⟨px, hpx⟩ := ConvexOn.exists_hasSubgradientAt hg x
  obtain ⟨py, hpy⟩ := ConvexOn.exists_hasSubgradientAt hg y
  have h1 : g x - g y ≤ M * dist x y := by
    have h := hpx y
    have hcs : -⟪px, y - x⟫ ≤ ‖px‖ * ‖x - y‖ := by
      rw [← inner_neg_right, neg_sub]
      exact real_inner_le_norm px (x - y)
    calc g x - g y ≤ -⟪px, y - x⟫ := by linarith
      _ ≤ ‖px‖ * ‖x - y‖ := hcs
      _ ≤ M * dist x y := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hM x hx px hpx) (norm_nonneg _)
  have h2 : g y - g x ≤ M * dist x y := by
    have h := hpy x
    have hcs : -⟪py, x - y⟫ ≤ ‖py‖ * ‖y - x‖ := by
      rw [← inner_neg_right, neg_sub]
      exact real_inner_le_norm py (y - x)
    calc g y - g x ≤ -⟪py, x - y⟫ := by linarith
      _ ≤ ‖py‖ * ‖y - x‖ := hcs
      _ ≤ M * dist x y := by
          rw [dist_comm, dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (hM y hy py hpy) (norm_nonneg _)
  change dist (g x) (g y) ≤ M * dist x y
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, h1⟩

/-- Every convex function `g : E → ℝ` on a finite-dimensional real inner product space is
differentiable a.e. with respect to any additive Haar measure (Rademacher). -/
theorem ConvexOn.ae_differentiableAt [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  have hball : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ Metric.ball (0 : E) (n + 1 : ℝ) → DifferentiableAt ℝ g x := by
    intro n
    obtain ⟨K, hK⟩ := ConvexOn.exists_lipschitzOnWith_closedBall hg 0 (n + 1 : ℝ)
    obtain ⟨g', hg', hgg'⟩ := hK.extend_real
    filter_upwards [hg'.ae_differentiableAt (μ := μ)] with x hxd hxmem
    have hev : g =ᶠ[𝓝 x] g' := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hxmem) fun y hy => ?_
      exact hgg' (Metric.ball_subset_closedBall hy)
    exact hxd.congr_of_eventuallyEq hev
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- Uniform upper semicontinuity (continuity) of `∂g` at any point of differentiability `x`:
every subgradient `p ∈ ∂g(y)` for `y` close to `x` is close to `∇g(x)`. -/
theorem HasSubgradientAt.tendsto_gradient_of_differentiableAt {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x : E} (hd : DifferentiableAt ℝ g x) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ p : E, HasSubgradientAt g p y →
      ‖p - gradient g x‖ < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y ∈ Metric.ball x (1 / ((n : ℝ) + 1)),
      ∃ p : E, HasSubgradientAt g p y ∧ ε ≤ ‖p - gradient g x‖ := fun n =>
    hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy p hp hdist using hseq
  have hy_tend : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hlt : dist (y n) x < 1 / ((n : ℝ) + 1) := hy n
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hlt.trans_le (hle.trans hN.le)
  -- `p n` lies in a compact closed ball since `y n ∈ closedBall x 1`.
  obtain ⟨M, _, hM⟩ := ConvexOn.exists_subgradient_bound_on_closedBall hg x 1
  have hp_mem : ∀ n, p n ∈ Metric.closedBall (0 : E) M := fun n => by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine hM (y n) ?_ (p n) (hp n)
    rw [Metric.mem_closedBall]
    have h1 : dist (y n) x < 1 / ((n : ℝ) + 1) := hy n
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact h1.le.trans h2
  obtain ⟨q, _, φ, hφ_mono, hq_tend⟩ := (isCompact_closedBall (0 : E) M).isSeqCompact hp_mem
  have hg_cont : Continuous g := ConvexOn.continuous_of_finiteDimensional hg
  have hq_sub : HasSubgradientAt g q x := by
    intro u
    have h1 : ∀ k, g (y (φ k)) + ⟪p (φ k), u - y (φ k)⟫ ≤ g u := fun k => hp (φ k) u
    have hlim : Tendsto (fun k => g (y (φ k)) + ⟪p (φ k), u - y (φ k)⟫) atTop
        (𝓝 (g x + ⟪q, u - x⟫)) :=
      (hg_cont.continuousAt.tendsto.comp (hy_tend.comp hφ_mono.tendsto_atTop)).add
        (hq_tend.inner (tendsto_const_nhds.sub (hy_tend.comp hφ_mono.tendsto_atTop)))
    exact le_of_tendsto hlim (Eventually.of_forall h1)
  have hq_eq : q = gradient g x := hq_sub.eq_gradient_of_differentiableAt hd
  have hnorm_tend : Tendsto (fun k => ‖p (φ k) - gradient g x‖) atTop (𝓝 0) := by
    simpa [hq_eq] using (hq_tend.sub (tendsto_const_nhds (x := gradient g x))).norm
  have hle0 : ε ≤ 0 := ge_of_tendsto' hnorm_tend fun k => hdist (φ k)
  linarith

end FiniteDimConvex

/-! ### Section 3: The Minty / proximal resolvent `convexResolvent g = (I + ∂g)⁻¹` -/

section MintyResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence and uniqueness of the Minty / proximal resolvent: for every `z ∈ E` there is a
unique `x ∈ E` with `z - x ∈ ∂g(x)`. -/
theorem ConvexOn.existsUnique_resolvent {g : E → ℝ} (hg : ConvexOn ℝ univ g) (z : E) :
    ∃! x : E, HasSubgradientAt g (z - x) x := by
  -- Existence: minimize `F(x) = g(x) + ½ ‖x - z‖²`.
  obtain ⟨p₀, hp₀⟩ := ConvexOn.exists_hasSubgradientAt hg 0
  have hg_cont : Continuous g := ConvexOn.continuous_of_finiteDimensional hg
  let F : E → ℝ := fun x => g x + (1 / 2 : ℝ) * ‖x - z‖ ^ 2
  have hF_cont : Continuous F :=
    hg_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  -- Lower bound `F(x) → +∞` as `‖x‖ → ∞`.
  let R : ℝ := ‖z‖ + 2 * ‖p₀‖ + ‖p₀‖ * ‖z‖ + |g 0 - F 0| + 3
  have hR_pos : 0 < R := by positivity
  have hcoerc : ∀ x : E, R < ‖x‖ → F 0 < F x := by
    intro x hx
    have hgx : g 0 - ‖p₀‖ * ‖x‖ ≤ g x := by
      have h := hp₀ x
      simp only [sub_zero] at h
      have hcs : -(‖p₀‖ * ‖x‖) ≤ ⟪p₀, x⟫ := by
        have := (abs_le.mp (abs_real_inner_le_norm p₀ x)).1; linarith
      linarith
    have hnorm : ‖x‖ - ‖z‖ ≤ ‖x - z‖ := norm_sub_norm_le x z
    have hnx : ‖z‖ ≤ ‖x‖ := by
      dsimp [R] at hx
      have : 0 ≤ ‖p₀‖ * ‖z‖ := by positivity
      linarith [norm_nonneg p₀, abs_nonneg (g 0 - F 0)]
    have hsq : (‖x‖ - ‖z‖) ^ 2 ≤ ‖x - z‖ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hnx), abs_of_nonneg (norm_nonneg _)]; exact hnorm)
    have hF_ge : g 0 - ‖p₀‖ * ‖x‖ + (1 / 2 : ℝ) * (‖x‖ - ‖z‖) ^ 2 ≤ F x := by
      dsimp [F]; linarith
    have hu_gt : 2 * ‖p₀‖ + ‖p₀‖ * ‖z‖ + |g 0 - F 0| + 3 < ‖x‖ - ‖z‖ := by
      dsimp [R] at hx; linarith
    have hu_ge2 : (2 : ℝ) ≤ ‖x‖ - ‖z‖ := by
      have : 0 ≤ ‖p₀‖ * ‖z‖ := by positivity
      linarith [norm_nonneg p₀, abs_nonneg (g 0 - F 0)]
    have hquad : |g 0 - F 0| < (1 / 2 : ℝ) * (‖x‖ - ‖z‖) ^ 2 - ‖p₀‖ * ‖x‖ := by
      have hnonneg : 0 ≤ ‖x‖ - ‖z‖ - 2 * ‖p₀‖ := by
        have : 0 ≤ ‖p₀‖ * ‖z‖ := by positivity
        linarith [abs_nonneg (g 0 - F 0)]
      nlinarith
    linarith [(abs_le.mp (le_refl |g 0 - F 0|)).1]
  have hcomp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall _ _
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨x, hx_ball, hx_min⟩ := hcomp.exists_isMinOn hne hF_cont.continuousOn
  have hglobal : ∀ y : E, F x ≤ F y := fun y => by
    by_cases hy : y ∈ Metric.closedBall (0 : E) R
    · exact hx_min hy
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact (hx_min (Metric.mem_closedBall_self hR_pos.le)).trans (hcoerc y hy).le
  -- First-order optimality at `x`: `z - x ∈ ∂g(x)`.
  have hsub : HasSubgradientAt g (z - x) x := by
    intro y
    have hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
        0 ≤ g y - g x + ⟪x - z, y - x⟫ + (1 / 2 : ℝ) * t * ‖y - x‖ ^ 2 := by
      rintro t ⟨ht0, ht1⟩
      have hmin := hglobal ((1 - t) • x + t • y)
      have hconv := hg.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconv
      have hvec : (1 - t) • x + t • y - z = (x - z) + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hsq : ‖(x - z) + t • (y - x)‖ ^ 2 =
          ‖x - z‖ ^ 2 + 2 * t * ⟪x - z, y - x⟫ + t ^ 2 * ‖y - x‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow]
        ring
      dsimp [F] at hmin
      rw [hvec, hsq] at hmin
      have hineq : 0 ≤ t * (g y - g x + ⟪x - z, y - x⟫ + (1 / 2 : ℝ) * t * ‖y - x‖ ^ 2) := by
        nlinarith
      exact nonneg_of_mul_nonneg_right hineq ht0
    have hlim : Tendsto (fun t : ℝ => g y - g x + ⟪x - z, y - x⟫ + (1 / 2 : ℝ) * t * ‖y - x‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (g y - g x + ⟪x - z, y - x⟫)) := by
      have h := (((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).const_mul
        (1 / 2 : ℝ)).mul_const (‖y - x‖ ^ 2) |>.const_add (g y - g x + ⟪x - z, y - x⟫)
      simpa using h
    have hge : 0 ≤ g y - g x + ⟪x - z, y - x⟫ :=
      ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hstep)
    have hneg : ⟪z - x, y - x⟫ = -⟪x - z, y - x⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  refine ⟨x, hsub, fun y hy => ?_⟩
  have hmono := hy.monotone hsub
  have hdiff : (z - y) - (z - x) = -(y - x) := by abel
  rw [hdiff, inner_neg_left, real_inner_self_eq_norm_sq] at hmono
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

/-- Canonical subgradient selection for a convex function `g : E → ℝ`, agreeing with
`gradient g x` at every point of differentiability. -/
noncomputable def convexSubgrad (g : E → ℝ) (x : E) : E := by
  classical
  exact if DifferentiableAt ℝ g x then gradient g x
    else if h : ∃ p, HasSubgradientAt g p x then h.choose else 0

/-- `convexSubgrad g x` is a subgradient of `g` at every `x`. -/
theorem hasSubgradientAt_convexSubgrad {g : E → ℝ} (hg : ConvexOn ℝ univ g) (x : E) :
    HasSubgradientAt g (convexSubgrad g x) x := by
  classical
  unfold convexSubgrad
  split_ifs with hd hex
  · exact hasSubgradientAt_gradient hg hd
  · exact hex.choose_spec
  · exact absurd (ConvexOn.exists_hasSubgradientAt hg x) hex

/-- At every point of differentiability, `convexSubgrad g x = gradient g x`. -/
theorem convexSubgrad_eq_gradient_of_differentiableAt {g : E → ℝ} {x : E}
    (hd : DifferentiableAt ℝ g x) :
    convexSubgrad g x = gradient g x := by
  classical
  simp [convexSubgrad, hd]

/-- The Minty / proximal resolvent `J = (I + ∂g)⁻¹ : E → E` of a convex function `g : E → ℝ`. -/
noncomputable def convexResolvent (g : E → ℝ) (z : E) : E := by
  classical
  exact if h : ∃ x, HasSubgradientAt g (z - x) x then h.choose else 0

/-- Characteristic subgradient inclusion: `z - J(z) ∈ ∂g(J(z))`. -/
theorem hasSubgradientAt_convexResolvent {g : E → ℝ} (hg : ConvexOn ℝ univ g) (z : E) :
    HasSubgradientAt g (z - convexResolvent g z) (convexResolvent g z) := by
  classical
  have hex : ∃ x, HasSubgradientAt g (z - x) x := (ConvexOn.existsUnique_resolvent hg z).exists
  simp only [convexResolvent, dite_eq_left hex]
  exact hex.choose_spec

/-- Characterization `J(z) = x ↔ z - x ∈ ∂g(x)`. -/
theorem convexResolvent_eq_iff {g : E → ℝ} (hg : ConvexOn ℝ univ g) {z x : E} :
    convexResolvent g z = x ↔ HasSubgradientAt g (z - x) x := by
  constructor
  · rintro rfl; exact hasSubgradientAt_convexResolvent hg z
  · intro hx
    exact (ConvexOn.existsUnique_resolvent hg z).unique (hasSubgradientAt_convexResolvent hg z) hx

/-- `J(x + p) = x` whenever `p ∈ ∂g(x)`. -/
theorem convexResolvent_add_of_hasSubgradientAt {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x p : E} (hp : HasSubgradientAt g p x) :
    convexResolvent g (x + p) = x :=
  (convexResolvent_eq_iff hg).mpr (by simpa [add_sub_cancel_left] using hp)

/-- `J(x + ∇g(x)) = x` whenever `g` is differentiable at `x`. -/
theorem convexResolvent_add_gradient {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    {x : E} (hd : DifferentiableAt ℝ g x) :
    convexResolvent g (x + gradient g x) = x :=
  convexResolvent_add_of_hasSubgradientAt hg (hasSubgradientAt_gradient hg hd)

/-- The Minty resolvent `J : E → E` is surjective. -/
theorem convexResolvent_surjective {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    Function.Surjective (convexResolvent g) := fun x => by
  obtain ⟨p, hp⟩ := ConvexOn.exists_hasSubgradientAt hg x
  exact ⟨x + p, convexResolvent_add_of_hasSubgradientAt hg hp⟩

/-- Firm nonexpansiveness of the Minty resolvent:
`‖J(z₁) - J(z₂)‖² ≤ ⟨z₁ - z₂, J(z₁) - J(z₂)⟩`. -/
theorem norm_sq_convexResolvent_sub_le {g : E → ℝ} (hg : ConvexOn ℝ univ g) (z₁ z₂ : E) :
    ‖convexResolvent g z₁ - convexResolvent g z₂‖ ^ 2 ≤
      ⟪z₁ - z₂, convexResolvent g z₁ - convexResolvent g z₂⟫ := by
  have hmono := (hasSubgradientAt_convexResolvent hg z₁).monotone
    (hasSubgradientAt_convexResolvent hg z₂)
  have hsplit : (z₁ - convexResolvent g z₁) - (z₂ - convexResolvent g z₂) =
      (z₁ - z₂) - (convexResolvent g z₁ - convexResolvent g z₂) := by abel
  rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq] at hmono
  linarith

/-- The Minty resolvent `J = (I + ∂g)⁻¹` is 1-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_convexResolvent {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    LipschitzWith 1 (convexResolvent g) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hfirm := norm_sq_convexResolvent_sub_le hg z₁ z₂
  have hcs := real_inner_le_norm (z₁ - z₂) (convexResolvent g z₁ - convexResolvent g z₂)
  by_cases h0 : ‖convexResolvent g z₁ - convexResolvent g z₂‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖convexResolvent g z₁ - convexResolvent g z₂‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

end MintyResolvent

end GradientFlows
