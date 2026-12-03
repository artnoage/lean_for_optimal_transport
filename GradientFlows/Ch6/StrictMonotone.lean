module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Quadratic
public import GradientFlows.Ch5.AleksandrovDiff
public import GradientFlows.Ch5.AleksandrovTaylor
public import GradientFlows.Ch5.PushForwardDensity

/-!
# AGS Proposition 6.2.12: strict monotonicity of the optimal map for `p = 2`

For `μ, ν ∈ P₂ʳ(ℝᵈ)` and the quadratic cost, the optimal transport map `r` satisfies
`∇̃r > 0` `μ`-a.e. and `⟨r(x₁) − r(x₂), x₁ − x₂⟩ > 0` for all distinct `x₁, x₂` off a `μ`-null set
(6.2.9).

The book works with the convex potential `φ = ‖·‖²/2 − ϕ`, which may be `+∞` outside the convex hull
of its domain. Here the potential is truncated instead, as in Theorem 6.2.10. Each truncated potential

  `g_R(x) = sup {⟨x, y⟩ − ‖y‖²/2 + ϕ^c(y) : ‖y‖ ≤ R, ϕ^c(y) finite}` (`quadTrunc`)

is a finite convex function on the whole space. It satisfies `r(x) ∈ ∂g_R(x)` as soon as
`‖r(x)‖ ≤ R`. Aleksandrov's theorem (5.5.4) for `g_R` gives a symmetric positive semidefinite
derivative `H` of the subgradients at a.e. point. Lemma 5.5.3 and `ν ≪ 𝓛ᵈ` give `det H ≠ 0`, hence
`H > 0`. The inequality (6.2.9) then follows by monotonicity of `∂g_R` along a segment.

* `quadTrunc`, `convexOn_quadTrunc`, `hasSubgradientAt_quadTrunc`
* `SubgradExpansion`, `SubgradExpansion.inner_nonneg`, `SubgradExpansion.inner_pos`
* `pos_inner_of_isSymmetric_of_det_ne_zero`
* `strictMono_optimalMap_quadCost`: **Proposition 6.2.12**.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Pointwise consequences of the subgradient expansion -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The uniform first-order expansion of the subgradients of `g` at `x`, as given by
Aleksandrov's theorem (`ae_subgradient_expansion`). -/
def SubgradExpansion (g : E → ℝ) (x : E) (H : E →L[ℝ] E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ p : E, HasSubgradientAt g p y →
    ‖p - gradient g x - H (y - x)‖ ≤ ε * ‖y - x‖

/-- A step along the segment `x + tD`, `0 < t < 1`, with a subgradient there. -/
theorem SubgradExpansion.exists_step {g : E → ℝ} (hg : ConvexOn ℝ univ g) {x : E}
    {H : E →L[ℝ] E} (hE : SubgradExpansion g x H) (D : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ p, HasSubgradientAt g p (x + t • D) ∧
      |⟪p - gradient g x, D⟫ - t * ⟪H D, D⟫| ≤ ε * t * ‖D‖ ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := hE ε hε
  set t := min (1 / 2) (δ / (2 * (‖D‖ + 1))) with ht_def
  have hD1 : 0 < ‖D‖ + 1 := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htD : t * ‖D‖ < δ := by
    have h1 : t ≤ δ / (2 * (‖D‖ + 1)) := min_le_right _ _
    have h2 : t * ‖D‖ ≤ δ / (2 * (‖D‖ + 1)) * ‖D‖ :=
      mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : δ / (2 * (‖D‖ + 1)) * ‖D‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg D]
    linarith
  obtain ⟨p, hp⟩ := ConvexOn.exists_hasSubgradientAt hg (x + t • D)
  refine ⟨t, ht0, ht1, p, hp, ?_⟩
  have hyx : x + t • D - x = t • D := add_sub_cancel_left x (t • D)
  have hnorm : ‖x + t • D - x‖ = t * ‖D‖ := by
    rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have hy : x + t • D ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm]; exact htD
  have hb := h _ hy p hp
  rw [hnorm, hyx, map_smul] at hb
  have hCS := abs_real_inner_le_norm (p - gradient g x - t • H D) D
  have e : ⟪p - gradient g x - t • H D, D⟫ = ⟪p - gradient g x, D⟫ - t * ⟪H D, D⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
  rw [e] at hCS
  calc |⟪p - gradient g x, D⟫ - t * ⟪H D, D⟫|
      ≤ ‖p - gradient g x - t • H D‖ * ‖D‖ := hCS
    _ ≤ ε * (t * ‖D‖) * ‖D‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ε * t * ‖D‖ ^ 2 := by ring

/-- At a point of differentiability with a subgradient expansion, `H` is positive semidefinite. -/
theorem SubgradExpansion.inner_nonneg {g : E → ℝ} (hg : ConvexOn ℝ univ g) {x : E}
    (hd : DifferentiableAt ℝ g x) {H : E →L[ℝ] E} (hE : SubgradExpansion g x H) (v : E) :
    0 ≤ ⟪H v, v⟫ := by
  by_contra hneg
  push Not at hneg
  set A := ⟪H v, v⟫
  set ε := -A / (2 * (‖v‖ ^ 2 + 1)) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hεv : ε * ‖v‖ ^ 2 ≤ -A / 2 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ‖v‖]
  obtain ⟨t, ht0, -, p, hp, hb⟩ := hE.exists_step hg v hε
  have hmono := hp.monotone (hasSubgradientAt_gradient hg hd)
  rw [add_sub_cancel_left, real_inner_smul_right] at hmono
  have h1 := (abs_le.1 hb).2
  have h2 : 0 ≤ ⟪p - gradient g x, v⟫ := nonneg_of_mul_nonneg_right hmono ht0
  nlinarith [mul_le_mul_of_nonneg_left hεv ht0.le]

/-- **Strict monotonicity at an Aleksandrov point**: if `⟨H D, D⟩ > 0` for `D = y − x` and
`q ∈ ∂g(y)`, then `⟨q − ∇g(x), y − x⟩ > 0`. -/
theorem SubgradExpansion.inner_pos {g : E → ℝ} (hg : ConvexOn ℝ univ g) {x : E}
    {H : E →L[ℝ] E} (hE : SubgradExpansion g x H) {y q : E} (hq : HasSubgradientAt g q y)
    (hpos : 0 < ⟪H (y - x), y - x⟫) : 0 < ⟪q - gradient g x, y - x⟫ := by
  set D := y - x
  set A := ⟪H D, D⟫
  set ε := A / (2 * (‖D‖ ^ 2 + 1)) with hε_def
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hεD : ε * ‖D‖ ^ 2 ≤ A / 2 := by
    rw [hε_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ‖D‖]
  obtain ⟨t, ht0, ht1, p, hp, hb⟩ := hE.exists_step hg D hε
  have hmono := hq.monotone hp
  have hyx : y - (x + t • D) = (1 - t) • D := by
    simp only [D, sub_smul, one_smul, smul_sub]; abel
  rw [hyx, real_inner_smul_right] at hmono
  have h1 : 0 ≤ ⟪q - p, D⟫ := nonneg_of_mul_nonneg_right hmono (by linarith)
  have h2 := (abs_le.1 hb).1
  have e : ⟪q - gradient g x, D⟫ = ⟪q - p, D⟫ + ⟪p - gradient g x, D⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hεD ht0.le]

/-- The subgradient expansion makes every subgradient selection differentiable at `x`. -/
theorem SubgradExpansion.hasFDerivAt_selection [CompleteSpace E] {g : E → ℝ} {x : E}
    (hd : DifferentiableAt ℝ g x) {H : E →L[ℝ] E} (hE : SubgradExpansion g x H) {s : E → E}
    (hs : ∀ y, HasSubgradientAt g (s y) y) : HasFDerivAt s H x := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  obtain ⟨δ, hδ, h⟩ := hE c hc
  have hsx : s x = gradient g x := (hs x).eq_gradient_of_differentiableAt hd
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  rw [hsx]
  exact h y hy (s y) (hs y)

/-- The subgradient expansion gives a derivative within any set on which `r` selects
subgradients. -/
theorem SubgradExpansion.hasFDerivWithinAt [CompleteSpace E] {g : E → ℝ} {x : E}
    {H : E →L[ℝ] E} (hE : SubgradExpansion g x H) {r : E → E} {S : Set E}
    (hrx : r x = gradient g x) (hS : ∀ y ∈ S, HasSubgradientAt g (r y) y) :
    HasFDerivWithinAt r H S x := by
  refine HasFDerivWithinAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_)
  obtain ⟨δ, hδ, h⟩ := hE c hc
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin]
    with y hy hyS
  rw [hrx]
  exact h y hy (r y) (hS y hyS)

/-- A symmetric positive semidefinite operator with nonzero determinant is positive definite. -/
theorem pos_inner_of_isSymmetric_of_det_ne_zero {H : E →L[ℝ] E}
    (hs : H.toLinearMap.IsSymmetric) (hpsd : ∀ v, 0 ≤ ⟪H v, v⟫) (hdet : H.det ≠ 0) {v : E}
    (hv : v ≠ 0) : 0 < ⟪H v, v⟫ := by
  rcases (hpsd v).lt_or_eq with h | h
  · exact h
  exfalso
  have hHv : H v = 0 := by
    set a := ⟪H v, H v⟫
    set b := ⟪H (H v), H v⟫
    have key : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t ↦ by
      have h1 := hpsd (v + t • H v)
      have hsym : ⟪H (H v), v⟫ = ⟪H v, H v⟫ := hs (H v) v
      have e : ⟪H (v + t • H v), v + t • H v⟫ = ⟪H v, v⟫ + 2 * t * a + t ^ 2 * b := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hsym]
        ring
      rw [e, ← h] at h1
      linarith
    have hb : 0 ≤ b := hpsd _
    have ha : 0 ≤ a := real_inner_self_nonneg
    have ha0 : a = 0 := by
      by_contra hne
      have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
      set t := -a / (b + 1)
      have ht : t * (b + 1) = -a := div_mul_cancel₀ _ (by linarith)
      have htneg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      have h1 := key t
      have h2 : t ^ 2 * b ≤ t * (t * (b + 1)) := by nlinarith [sq_nonneg t]
      rw [ht] at h2
      nlinarith [mul_neg_of_neg_of_pos htneg hapos]
    exact inner_self_eq_zero.1 ha0
  have hker : LinearMap.ker H.toLinearMap ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    exact ⟨v, hHv, hv⟩
  exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)

end Pointwise

/-! ### Truncated convex potentials -/

section Truncated

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The truncated convex potential
`g_R(x) = sup {⟨x, y⟩ − ‖y‖²/2 + ψ(y) : ‖y‖ ≤ R, ψ(y) finite}`. -/
noncomputable def quadTrunc (ψ : E → EReal) (R : ℝ) (x : E) : ℝ :=
  ⨆ y : finSet ψ {y : E | ‖y‖ ≤ R}, (⟪x, (y : E)⟫ - ‖(y : E)‖ ^ 2 / 2 + (ψ y).toReal)

variable {ψ : E → EReal} {R : ℝ} {x₀ : E} {a : ℝ}

theorem bddAbove_quadTrunc
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ ‖x₀‖ ^ 2 / 2 - ⟪x₀, y⟫ + ‖y‖ ^ 2 / 2 - a)
    (x : E) :
    BddAbove (range fun y : finSet ψ {y : E | ‖y‖ ≤ R} ↦
      (⟪x, (y : E)⟫ - ‖(y : E)‖ ^ 2 / 2 + (ψ y).toReal)) := by
  refine ⟨‖x - x₀‖ * R + ‖x₀‖ ^ 2 / 2 - a, ?_⟩
  rintro _ ⟨⟨y, hyR, hy1, hy2⟩, rfl⟩
  have h1 := hb y hy1 hy2
  have h2 : ⟪x - x₀, y⟫ ≤ ‖x - x₀‖ * R :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))
  rw [inner_sub_left] at h2
  dsimp only
  linarith

theorem le_quadTrunc
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ ‖x₀‖ ^ 2 / 2 - ⟪x₀, y⟫ + ‖y‖ ^ 2 / 2 - a)
    (x : E) {y : E} (hy : y ∈ finSet ψ {y : E | ‖y‖ ≤ R}) :
    ⟪x, y⟫ - ‖y‖ ^ 2 / 2 + (ψ y).toReal ≤ quadTrunc ψ R x :=
  le_ciSup (bddAbove_quadTrunc hb x) ⟨y, hy⟩

theorem convexOn_quadTrunc
    (hb : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ → (ψ y).toReal ≤ ‖x₀‖ ^ 2 / 2 - ⟪x₀, y⟫ + ‖y‖ ^ 2 / 2 - a) :
    ConvexOn ℝ univ (quadTrunc ψ R) := by
  refine ⟨convex_univ, fun x _ z _ s t hs ht hst ↦ ?_⟩
  rcases isEmpty_or_nonempty (finSet ψ {y : E | ‖y‖ ≤ R}) with hE | hN
  · simp [quadTrunc]
  refine ciSup_le fun y ↦ ?_
  have h1 := le_quadTrunc hb x y.2
  have h2 := le_quadTrunc hb z y.2
  simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
  have e : s * ⟪x, (y : E)⟫ + t * ⟪z, (y : E)⟫ - ‖(y : E)‖ ^ 2 / 2 + (ψ y).toReal =
      s * (⟪x, (y : E)⟫ - ‖(y : E)‖ ^ 2 / 2 + (ψ y).toReal) +
        t * (⟪z, (y : E)⟫ - ‖(y : E)‖ ^ 2 / 2 + (ψ y).toReal) := by
    have : s * (‖(y : E)‖ ^ 2 / 2) + t * (‖(y : E)‖ ^ 2 / 2) = ‖(y : E)‖ ^ 2 / 2 := by
      rw [← add_mul, hst, one_mul]
    have : s * (ψ y).toReal + t * (ψ y).toReal = (ψ y).toReal := by rw [← add_mul, hst, one_mul]
    linarith
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)

/-- At an optimal pair `φ(x) + φ^c(y) = c(x, y)` with `‖y‖ ≤ R`, the vector `y` is a subgradient of
the truncated convex potential `g_R` at `x`. -/
theorem hasSubgradientAt_quadTrunc {φ : E → EReal} {x y : E} (h1 : φ x ≠ ⊥) (h2 : φ x ≠ ⊤)
    (hxy : φ x + cTransform quadCost φ y = quadCost (x, y)) (hyR : ‖y‖ ≤ R)
    (hb : ∀ y, cTransform quadCost φ y ≠ ⊥ → cTransform quadCost φ y ≠ ⊤ →
      (cTransform quadCost φ y).toReal ≤ ‖x₀‖ ^ 2 / 2 - ⟪x₀, y⟫ + ‖y‖ ^ 2 / 2 - a) :
    HasSubgradientAt (quadTrunc (cTransform quadCost φ) R) y x := by
  set ψ := cTransform quadCost φ
  rw [← EReal.coe_ennreal_toReal (quadCost_ne_top _)] at hxy
  obtain ⟨e1, e2, e3⟩ := EReal.finite_of_add_eq h1 h2 hxy
  rw [quadCost_toReal] at e3
  have hyS : y ∈ finSet ψ {y : E | ‖y‖ ≤ R} := ⟨hyR, e1, e2⟩
  have hval : quadTrunc ψ R x = ⟪x, y⟫ - ‖y‖ ^ 2 / 2 + (ψ y).toReal := by
    have : Nonempty (finSet ψ {y : E | ‖y‖ ≤ R}) := ⟨⟨y, hyS⟩⟩
    refine le_antisymm (ciSup_le fun y' ↦ ?_) (le_quadTrunc hb x hyS)
    have := toReal_add_toReal_cTransform_le quadCost_ne_top h1 h2 y'.2.2.1 y'.2.2.2
    rw [quadCost_toReal] at this
    simp only at this ⊢
    linarith
  intro z
  have := le_quadTrunc hb z hyS
  rw [hval, inner_sub_right]
  have c1 := real_inner_comm y z
  have c2 := real_inner_comm y x
  linarith

end Truncated

/-! ### Proposition 6.2.12 -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **AGS Proposition 6.2.12**: let `μ, ν ∈ P₂ʳ(ℝᵈ)` and let `r` be an optimal transport map for
the quadratic cost (`graphPlan μ r` optimal). There is a `μ`-null set `N` such that
`⟨r(x₁) − r(x₂), x₁ − x₂⟩ > 0` for all distinct `x₁, x₂ ∉ N` (6.2.9). Moreover, at every `x ∉ N`,
`r` has a symmetric positive definite approximate differential: `∇̃r(x) > 0`. -/
theorem strictMono_optimalMap_quadCost {μ ν : ProbabilityMeasure E}
    (hμ : (μ : Measure E) ≪ volume) (hν : (ν : Measure E) ≪ volume)
    (hμ2 : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure E))
    (hν2 : Integrable (fun y ↦ ‖y‖ ^ 2) (ν : Measure E)) {r : E → E} (hr : Measurable r)
    (hopt : graphPlan μ r ∈ optimalPlans quadCost μ ν) :
    ∃ N : Set E, (μ : Measure E) N = 0 ∧
      (∀ x₁ ∉ N, ∀ x₂ ∉ N, x₁ ≠ x₂ → 0 < ⟪r x₁ - r x₂, x₁ - x₂⟫) ∧
      ∀ x ∉ N, ∃ H : E →L[ℝ] E, H.toLinearMap.IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪H v, v⟫) ∧
        HasApproxFDerivAt volume r (r x) H x := by
  classical
  have hX : RadonSpace E := radonSpace_of_polishSpace
  obtain ⟨h613, h614, hcost⟩ := quadCost_setup hμ2 hν2
  obtain ⟨φ, -, hφ⟩ := exists_isMaximalKantorovichPotential hX hX
    continuous_quadCost.lowerSemicontinuous quadCost_ne_top h613 h614 hcost
  set ψ := cTransform quadCost φ with hψ
  obtain ⟨x₀, hx₀⟩ := hφ.ae_ne.exists
  have hbψ : ∀ y, ψ y ≠ ⊥ → ψ y ≠ ⊤ →
      (ψ y).toReal ≤ ‖x₀‖ ^ 2 / 2 - ⟪x₀, y⟫ + ‖y‖ ^ 2 / 2 - (φ x₀).toReal := by
    intro y h1 h2
    have := toReal_add_toReal_cTransform_le quadCost_ne_top hx₀.1 hx₀.2 h1 h2
    rw [quadCost_toReal] at this
    linarith
  set g : ℕ → E → ℝ := fun R ↦ quadTrunc ψ R with hg
  have hgc : ∀ R, ConvexOn ℝ univ (g R) := fun R ↦ convexOn_quadTrunc hbψ
  -- `r` pushes `μ` to `ν`
  have hmap : (μ : Measure E).map r = ν := by
    have h := hopt.1.2
    rw [graphPlan, ProbabilityMeasure.toMeasure_map] at h
    rw [← h]
    exact (Measure.snd_map_prodMk measurable_id hr).symm
  -- optimality along the graph of `r`
  have hpair : ∀ᵐ x ∂(μ : Measure E), φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧ φ x + ψ (r x) = quadCost (x, r x) := by
    have h := hφ.ae_add_cTransform_eq continuous_quadCost.measurable quadCost_ne_top hopt
    rw [graphPlan, ProbabilityMeasure.toMeasure_map] at h
    filter_upwards [ae_of_ae_map (measurable_id'.prodMk hr).aemeasurable h, hφ.ae_ne]
      with x hx hx'
    exact ⟨hx'.1, hx'.2, hx⟩
  -- the good points for each truncation level
  set P : ℕ → E → Prop := fun R x ↦ (R : ℝ) ≥ ‖r x‖ →
    HasSubgradientAt (g R) (r x) x ∧ DifferentiableAt ℝ (g R) x ∧
      ∃ H, SubgradExpansion (g R) x H with hP_def
  have hP : ∀ R, ∀ᵐ x ∂(μ : Measure E), P R x := by
    intro R
    filter_upwards [hpair, hμ.ae_le (ae_subgradient_expansion volume (hgc R))] with x hx hA hR
    exact ⟨hasSubgradientAt_quadTrunc hx.1 hx.2.1 hx.2.2 hR hbψ, hA.1, hA.2⟩
  set S : ℕ → Set E := fun R ↦
    {x | ‖r x‖ ≤ R} ∩ (toMeasurable (μ : Measure E) {x | ¬ P R x})ᶜ with hS_def
  have hSm : ∀ R, MeasurableSet (S R) := fun R ↦
    (measurableSet_le hr.norm measurable_const).inter (measurableSet_toMeasurable _ _).compl
  have hSP : ∀ R, ∀ x ∈ S R, HasSubgradientAt (g R) (r x) x ∧ DifferentiableAt ℝ (g R) x ∧
      ∃ H, SubgradExpansion (g R) x H := by
    intro R x hx
    have hPx : P R x := by
      by_contra hn
      exact hx.2 (subset_toMeasurable _ _ hn)
    exact hPx hx.1
  have hSfull : ∀ R : ℕ, ∀ᵐ x ∂(μ : Measure E), ‖r x‖ ≤ (R : ℝ) → x ∈ S R := by
    intro R
    have h0 : (μ : Measure E) (toMeasurable (μ : Measure E) {x | ¬ P R x}) = 0 := by
      rw [measure_toMeasurable]; exact ae_iff.1 (hP R)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hR
    exact ⟨hR, hx⟩
  -- the derivative `H_R(x)`
  set Hs : ℕ → E → (E →L[ℝ] E) := fun R x ↦
    if h : x ∈ S R then Classical.choose (hSP R x h).2.2 else 0 with hHs_def
  have hHs : ∀ R, ∀ x ∈ S R, SubgradExpansion (g R) x (Hs R x) := by
    intro R x hx
    simp only [hHs_def, hx, ↓reduceDIte]
    exact Classical.choose_spec (hSP R x hx).2.2
  have hgrad : ∀ R, ∀ x ∈ S R, r x = gradient (g R) x := fun R x hx ↦
    (hSP R x hx).1.eq_gradient_of_differentiableAt (hSP R x hx).2.1
  have hderiv : ∀ R, ∀ x ∈ S R, HasFDerivWithinAt r (Hs R x) (S R) x := fun R x hx ↦
    (hHs R x hx).hasFDerivWithinAt (hgrad R x hx) fun y hy ↦ (hSP R y hy).1
  -- Lemma 5.5.3: `det H_R ≠ 0` `μ`-a.e. on `S_R`
  have hdet : ∀ R, ∀ᵐ x ∂(μ : Measure E), x ∈ S R → (Hs R x).det ≠ 0 := by
    intro R
    set ρ := (μ : Measure E).rnDeriv volume with hρ
    have hμeq : volume.withDensity ρ = (μ : Measure E) := Measure.withDensity_rnDeriv_eq _ _ hμ
    set ρS := (S R).indicator ρ with hρS
    have hwd : volume.withDensity ρS = (μ : Measure E).restrict (S R) := by
      rw [hρS, withDensity_indicator (hSm R), ← restrict_withDensity (hSm R), hμeq]
    have hac : (volume.withDensity ρS).map r ≪ volume := by
      rw [hwd]
      have hle : ((μ : Measure E).restrict (S R)).map r ≤ (ν : Measure E) := by
        rw [← hmap]; exact Measure.map_mono Measure.restrict_le_self hr
      exact (Measure.absolutelyContinuous_of_le hle).trans hν
    have hsupp : volume ({x | ρS x ≠ 0} \ S R) = 0 := by
      have he : {x | ρS x ≠ 0} \ S R = ∅ := by
        ext x
        constructor
        · rintro ⟨hx, hxS⟩
          exact absurd (indicator_of_notMem hxS ρ) hx
        · intro h; exact h.elim
      rw [he, measure_empty]
    have hiff := map_withDensity_absolutelyContinuous_iff_fderivWithin volume hr.aemeasurable
      (hSm R) (hderiv R) ((Measure.measurable_rnDeriv _ _).indicator (hSm R)).aemeasurable hsupp
    have h1 := (ae_restrict_iff' (hSm R)).1 (hiff.1 hac)
    filter_upwards [hμ.ae_le h1, Measure.rnDeriv_pos hμ] with x hx hρx hxS
    refine hx hxS ?_
    rw [indicator_of_mem hxS]
    exact hρx.ne'
  -- density points
  have hdens : ∀ R, ∀ᵐ x ∂(μ : Measure E), x ∈ S R → HasDensity volume (S R)ᶜ x 0 := fun R ↦
    hμ.ae_le ((ae_restrict_iff' (hSm R)).1
      (ae_hasDensity_zero_compl (μ := volume) (hSm R).nullMeasurableSet))
  set Good : E → Prop := fun x ↦ ∀ R : ℕ, ‖r x‖ ≤ R →
    x ∈ S R ∧ (Hs R x).det ≠ 0 ∧ HasDensity volume (S R)ᶜ x 0 with hGood_def
  have hGood : ∀ᵐ x ∂(μ : Measure E), Good x := by
    refine ae_all_iff.2 fun R ↦ ?_
    filter_upwards [hSfull R, hdet R, hdens R] with x h1 h2 h3 hR
    have hx := h1 hR
    exact ⟨hx, h2 hx, h3 hx⟩
  -- positive definiteness at good points
  have hPD : ∀ x, Good x → ∀ R : ℕ, ‖r x‖ ≤ R →
      (Hs R x).toLinearMap.IsSymmetric ∧ ∀ v, v ≠ 0 → 0 < ⟪Hs R x v, v⟫ := by
    intro x hx R hR
    obtain ⟨hxS, hdx, -⟩ := hx R hR
    have hE := hHs R x hxS
    have hd := (hSP R x hxS).2.1
    have hsym : (Hs R x).toLinearMap.IsSymmetric :=
      isSymmetric_of_hasFDerivAt_subgradient (fun y ↦ hasSubgradientAt_convexSubgrad (hgc R) y)
        (hE.hasFDerivAt_selection hd fun y ↦ hasSubgradientAt_convexSubgrad (hgc R) y)
    exact ⟨hsym, fun v hv ↦ pos_inner_of_isSymmetric_of_det_ne_zero hsym
      (hE.inner_nonneg (hgc R) hd) hdx hv⟩
  refine ⟨{x | ¬ Good x}, ae_iff.1 hGood, ?_, ?_⟩
  · -- (6.2.9)
    intro x₁ hx₁ x₂ hx₂ hne
    simp only [mem_ofPred_eq, not_not] at hx₁ hx₂
    set R := ⌈max ‖r x₁‖ ‖r x₂‖⌉₊
    have hR₁ : ‖r x₁‖ ≤ R := (le_max_left _ _).trans (Nat.le_ceil _)
    have hR₂ : ‖r x₂‖ ≤ R := (le_max_right _ _).trans (Nat.le_ceil _)
    have hx₁S := (hx₁ R hR₁).1
    have hx₂S := (hx₂ R hR₂).1
    have hpos := (hPD x₂ hx₂ R hR₂).2 (x₁ - x₂) (sub_ne_zero.2 hne)
    have := (hHs R x₂ hx₂S).inner_pos (hgc R) (hSP R x₁ hx₁S).1 hpos
    rwa [← hgrad R x₂ hx₂S] at this
  · -- `∇̃r(x) > 0`
    intro x hx
    simp only [mem_ofPred_eq, not_not] at hx
    set R := ⌈‖r x‖⌉₊
    have hR : ‖r x‖ ≤ R := Nat.le_ceil _
    obtain ⟨hxS, -, hd0⟩ := hx R hR
    obtain ⟨hsym, hpd⟩ := hPD x hx R hR
    set H := Hs R x
    refine ⟨H, hsym, hpd, (S R).piecewise r (fun y ↦ H y + (r x - H x)), ?_, ?_, ?_⟩
    · have h1 : HasFDerivWithinAt ((S R).piecewise r (fun y ↦ H y + (r x - H x))) H (S R) x :=
        (hderiv R x hxS).congr (fun y hy ↦ piecewise_eq_of_mem _ _ _ hy)
          (piecewise_eq_of_mem _ _ _ hxS)
      have h2 : HasFDerivWithinAt ((S R).piecewise r (fun y ↦ H y + (r x - H x))) H (S R)ᶜ x :=
        (H.hasFDerivAt.add_const (r x - H x)).hasFDerivWithinAt.congr
          (fun y hy ↦ piecewise_eq_of_notMem _ _ _ hy)
          (by rw [piecewise_eq_of_mem _ _ _ hxS]; abel)
      have h3 := h1.union h2
      rwa [union_compl_self, hasFDerivWithinAt_univ] at h3
    · exact piecewise_eq_of_mem _ _ _ hxS
    · refine hasDensity_zero_mono (fun y hy ↦ ?_) hd0
      intro hyS
      exact hy (piecewise_eq_of_mem _ _ _ hyS).symm

end Main

end GradientFlows
