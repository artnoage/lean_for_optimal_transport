module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch5.ConvexResolvent
public import GradientFlows.Ch5.AreaFormula

/-!
# AGS Theorem 5.5.4 (Aleksandrov), part (B): a.e. differentiability of `∂g`

For a convex `g : E → ℝ` on a finite-dimensional real inner product space with an additive Haar
measure `μ`, at `μ`-a.e. `x` the function `g` is differentiable and the subdifferential `∂g` is
differentiable at `x`: some linear `H` gives `‖p − ∇g(x) − H(y − x)‖ = o(‖y − x‖)` uniformly over
`p ∈ ∂g(y)`. This is the "`∇g` is differentiable a.e." part of Theorem 5.5.4 (pp. 130–131); the
Taylor expansion (5.5.4) and the symmetry of `H` follow from it (`AleksandrovTaylor.lean`).

The proof uses the Minty resolvent `J = (I + ∂g)⁻¹` (`convexResolvent`), which is 1-Lipschitz and
onto. By Rademacher `J` is differentiable off a null set, whose image is null since `J` is
Lipschitz; the image of the set where `det DJ = 0` is null. Hence a.e. `x` is `J z` with `DJ(z)`
invertible, and `H = DJ(z)⁻¹ − I` (`subgradient_expansion_of_resolvent`); the inverse estimate needs
only that subgradients near `x` are close to `∇g(x)`, which holds where `g` is differentiable.

## Main theorems
* `GradientFlows.subgradient_expansion_of_resolvent` — the pointwise step.
* `GradientFlows.ae_subgradient_expansion` — uniform first-order expansion of `∂g`, a.e.
* `GradientFlows.ae_hasFDerivAt_subgradient_selection` — every subgradient selection has the
  same derivative `H` at a.e. `x`.
* `GradientFlows.ae_hasFDerivWithinAt_gradient` — `∇g` restricted to `D(∇g)` is differentiable a.e.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise step of Aleksandrov's theorem: if `g` is differentiable at `x = J z`, where the
resolvent `J` is differentiable at `z` with invertible derivative `A`, then every subgradient near
`x` is approximated to first order by `∇g(x) + (A⁻¹ - I)(y - x)`. -/
theorem subgradient_expansion_of_resolvent {g : E → ℝ} (hg : ConvexOn ℝ univ g) {x z : E}
    (hgx : DifferentiableAt ℝ g x) (hJz : convexResolvent g z = x) {A : E ≃L[ℝ] E}
    (hA : HasFDerivAt (convexResolvent g) (A : E →L[ℝ] E) z) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ p : E, HasSubgradientAt g p y →
      ‖p - gradient g x - ((A.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (y - x)‖ ≤
        ε * ‖y - x‖ := by
  intro ε hε
  set M : ℝ := ‖(A.symm : E →L[ℝ] E)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hq : z - x = gradient g x := by
    have := hasSubgradientAt_convexResolvent hg z
    rw [hJz] at this
    exact this.eq_gradient_of_differentiableAt hgx
  set η : ℝ := min (1 / (2 * (M + 1))) (ε / (2 * (M + 1) ^ 2))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, hJ⟩ := Metric.eventually_nhds_iff.1 (hA.isLittleO.def hη)
  obtain ⟨δ₂, hδ₂, hsub⟩ := HasSubgradientAt.tendsto_gradient_of_differentiableAt hg hgx (δ₁ / 2)
    (half_pos hδ₁)
  refine ⟨min δ₂ (δ₁ / 2), lt_min hδ₂ (half_pos hδ₁), fun y hy p hp ↦ ?_⟩
  have hy₂ : y ∈ Metric.ball x δ₂ := Metric.ball_subset_ball (min_le_left _ _) hy
  have hyd : ‖y - x‖ < δ₁ / 2 := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hy (min_le_right _ _)
  have hpq : ‖p - gradient g x‖ < δ₁ / 2 := hsub y hy₂ p hp
  -- the point `z' = y + p` with `J z' = y`
  set z' := y + p
  have hJz' : convexResolvent g z' = y := convexResolvent_add_of_hasSubgradientAt hg hp
  have hzz : z' - z = (y - x) + (p - gradient g x) := by
    rw [← hq]; simp only [z']; abel
  have hzd : dist z' z < δ₁ := by
    rw [dist_eq_norm, hzz]
    calc ‖(y - x) + (p - gradient g x)‖ ≤ ‖y - x‖ + ‖p - gradient g x‖ := norm_add_le _ _
      _ < δ₁ / 2 + δ₁ / 2 := add_lt_add hyd hpq
      _ = δ₁ := add_halves δ₁
  have hr := hJ hzd
  rw [hJz', hJz] at hr
  -- `r = (y - x) - A (z' - z)` is small
  set r := y - x - (A : E →L[ℝ] E) (z' - z) with hrdef
  have hr' : ‖r‖ ≤ η * ‖z' - z‖ := hr
  have hinv : z' - z = (A.symm : E →L[ℝ] E) (y - x - r) := by
    simp only [r, sub_sub_cancel, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hbound : ‖z' - z‖ ≤ 2 * M * ‖y - x‖ := by
    have h1 : ‖z' - z‖ ≤ M * (‖y - x‖ + ‖r‖) := by
      rw [hinv]
      exact ((A.symm : E →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hM)
    have h2 : M * η ≤ 1 / 2 := by
      have : η ≤ 1 / (2 * (M + 1)) := min_le_left _ _
      calc M * η ≤ (M + 1) * (1 / (2 * (M + 1))) :=
            mul_le_mul (by linarith) this hη.le (by linarith)
        _ = 1 / 2 := by field_simp
    nlinarith [norm_nonneg (z' - z), norm_nonneg (y - x), norm_nonneg r]
  have hexp : p - gradient g x - ((A.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) (y - x) =
      -(A.symm : E →L[ℝ] E) r := by
    have : p - gradient g x = z' - z - (y - x) := by rw [hzz]; abel
    rw [this, hinv]
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_id', id_eq,
      map_sub]
    abel
  rw [hexp, norm_neg]
  calc ‖(A.symm : E →L[ℝ] E) r‖ ≤ M * ‖r‖ := (A.symm : E →L[ℝ] E).le_opNorm _
    _ ≤ M * (η * (2 * M * ‖y - x‖)) :=
        mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hbound hη.le)) hM
    _ = (2 * M ^ 2 * η) * ‖y - x‖ := by ring
    _ ≤ ε * ‖y - x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have : η ≤ ε / (2 * (M + 1) ^ 2) := min_le_right _ _
        calc 2 * M ^ 2 * η ≤ 2 * (M + 1) ^ 2 * (ε / (2 * (M + 1) ^ 2)) :=
              mul_le_mul (by nlinarith) this hη.le (by positivity)
          _ = ε := by field_simp

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Aleksandrov, first-order part**: for a convex `g : E → ℝ`, at `μ`-a.e. `x` the function `g` is
differentiable and its subdifferential is differentiable at `x`: some linear `H` satisfies
`‖p - ∇g(x) - H (y - x)‖ = o(‖y - x‖)` uniformly over all subgradients `p ∈ ∂g(y)`. -/
theorem ae_subgradient_expansion {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x ∧ ∃ H : E →L[ℝ] E, ∀ ε > 0, ∃ δ > 0,
      ∀ y ∈ Metric.ball x δ, ∀ p : E, HasSubgradientAt g p y →
        ‖p - gradient g x - H (y - x)‖ ≤ ε * ‖y - x‖ := by
  set J := convexResolvent g
  have hJL : LipschitzWith 1 J := lipschitzWith_convexResolvent hg
  set G := {z | ∃ A : E ≃L[ℝ] E, HasFDerivAt J (A : E →L[ℝ] E) z}
  set N₁ := {z | ¬DifferentiableAt ℝ J z}
  set N₂ := {z | DifferentiableAt ℝ J z ∧ (fderiv ℝ J z).det = 0}
  have hsub : Gᶜ ⊆ N₁ ∪ N₂ := by
    intro z hz
    by_cases hd : DifferentiableAt ℝ J z
    · refine Or.inr ⟨hd, ?_⟩
      by_contra hdet
      refine hz ⟨(fderiv ℝ J z).toContinuousLinearEquivOfDetNeZero hdet, ?_⟩
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hd.hasFDerivAt
    · exact Or.inl hd
  have hN₁ : μ N₁ = 0 := ae_iff.1 (hJL.ae_differentiableAt (μ := μ))
  have hJN₁ : μ (J '' N₁) = 0 :=
    addHaar_image_eq_zero_of_lipschitzOnWith μ hJL.lipschitzOnWith hN₁
  have hJN₂ : μ (J '' N₂) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ J)
      (fun z hz ↦ hz.1.hasFDerivAt.hasFDerivWithinAt) fun z hz ↦ hz.2
  have hbad : μ {x | x ∉ J '' G} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hJN₁ hJN₂)
    obtain ⟨z, rfl⟩ := convexResolvent_surjective hg x
    have hz : z ∉ G := fun hz ↦ hx ⟨z, hz, rfl⟩
    rcases hsub hz with h | h
    · exact Or.inl ⟨z, h, rfl⟩
    · exact Or.inr ⟨z, h, rfl⟩
  filter_upwards [ConvexOn.ae_differentiableAt μ hg, measure_eq_zero_iff_ae_notMem.1 hbad]
    with x hgx hx
  simp only [not_not] at hx
  obtain ⟨z, ⟨A, hA⟩, hzx⟩ := hx
  exact ⟨hgx, _, subgradient_expansion_of_resolvent hg hgx hzx hA⟩

/-- **Aleksandrov, first-order part, for selections**: at `μ`-a.e. `x` there is `H` such that every
selection `s` of the subdifferential of a convex `g` has derivative `H` at `x`. -/
theorem ae_hasFDerivAt_subgradient_selection {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ x ∂μ, ∃ H : E →L[ℝ] E, ∀ s : E → E, (∀ y, HasSubgradientAt g (s y) y) →
      HasFDerivAt s H x := by
  filter_upwards [ae_subgradient_expansion μ hg] with x ⟨hgx, H, hH⟩
  refine ⟨H, fun s hs ↦ HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)⟩
  obtain ⟨δ, hδ, h⟩ := hH c hc
  have hsx : s x = gradient g x := (hs x).eq_gradient_of_differentiableAt hgx
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [hsx]
  exact h y hy (s y) (hs y)

/-- **Aleksandrov, first-order part, for the gradient**: at `μ`-a.e. `x`, the gradient of a convex
`g`, restricted to its domain `D(∇g)`, is differentiable at `x`. -/
theorem ae_hasFDerivWithinAt_gradient {g : E → ℝ} (hg : ConvexOn ℝ univ g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x ∧ ∃ H : E →L[ℝ] E,
      HasFDerivWithinAt (gradient g) H {y | DifferentiableAt ℝ g y} x := by
  filter_upwards [ae_subgradient_expansion μ hg] with x ⟨hgx, H, hH⟩
  refine ⟨hgx, H, HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)⟩
  obtain ⟨δ, hδ, h⟩ := hH c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin]
    with y hy hyd
  exact h y hy _ (hasSubgradientAt_gradient hg hyd)

end GradientFlows
