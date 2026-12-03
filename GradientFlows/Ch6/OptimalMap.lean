module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch6.Potentials
public import GradientFlows.Ch6.GaussianRegular
public import GradientFlows.Ch6.ApproxSecondOrder
public import GradientFlows.Ch5.ConvexResolvent
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# AGS Theorem 6.2.4 and Remark 6.2.5(a): Optimal transport maps in finite dimension

This module formalises Theorem 6.2.4, formula (6.2.2), and the bounded-support classical
differentiability statement of Remark 6.2.5(a) from Ambrosio–Gigli–Savaré
(*Gradient Flows*, 2nd ed., 2008, pp. 141–142), in any finite-dimensional real inner product
space `E` (in particular `ℝᵈ = EuclideanSpace ℝ (Fin d)`).

## Main definitions
* `GradientFlows.subdiffInv`: the inverse subdifferential `(∂h)⁻¹`, single-valued on its domain
  when `h : E → ℝ` is strictly convex.
* `GradientFlows.approxGrad`: the approximate gradient `∇̃f(x)` obtained from `approxFDeriv` via
  the Riesz isomorphism.
* `GradientFlows.cTruncPotential`: the localized potential
  `φ_R(x) = inf {h(x - z) - ψ(z) : ‖z‖ ≤ R, ψ(z) finite}` from AGS p. 141.

## Main theorems
* `GradientFlows.HasSubgradientAt.eq_of_strictConvexOn` &
  `GradientFlows.HasSubgradientAt.subdiffInv_eq` — injectivity of `∂h` for strictly convex `h`.
* `GradientFlows.lipschitzOnWith_cTruncPotential` & `GradientFlows.ae_differentiableAt_cTruncPotential`
  — local Lipschitzness and `volume`-a.e. differentiability of `φ_R`.
* `GradientFlows.hasSubgradientAt_of_hasFDerivAt_of_density_one` — subgradient inclusion
  `∇g(x) ∈ ∂h(x - y)` from minimality of `x' ↦ h(x' - y) - g(x')` on a density-1 set.
* `GradientFlows.exists_measurable_graphPlan_of_ae_eq` — a plan concentrated on the graph of an
  arbitrary function is induced by a Borel measurable map agreeing with it a.e.
* `GradientFlows.ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential` —
  formula `(6.2.2)` for every `c`-concave maximal Kantorovich potential.
* `GradientFlows.existsUnique_optimalPlan_and_map_of_strictConvex` — **AGS Theorem 6.2.4**.
* `GradientFlows.exists_locallyLipschitz_maximalPotential_of_isBounded_support` —
  **AGS Remark 6.2.5(a)** (classical differentiability when `supp ν` is bounded).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Subdifferential inverse and approximate gradient -/

section SubdiffAndApproxGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inverse subdifferential `(∂h)⁻¹(ξ)`: chooses a point `z` with `ξ ∈ ∂h(z)` when one
exists, and `0` otherwise. For strictly convex `h`, `z` is unique whenever it exists. -/
noncomputable def subdiffInv (h : E → ℝ) (ξ : E) : E :=
  open Classical in
  if hex : ∃ z : E, HasSubgradientAt h ξ z then Classical.choose hex else 0

/-- For strictly convex `h`, the subdifferential is injective: if `ξ ∈ ∂h(z₁)` and `ξ ∈ ∂h(z₂)`
then `z₁ = z₂`. -/
theorem HasSubgradientAt.eq_of_strictConvexOn {h : E → ℝ} (hh : StrictConvexOn ℝ univ h)
    {ξ z₁ z₂ : E} (h₁ : HasSubgradientAt h ξ z₁) (h₂ : HasSubgradientAt h ξ z₂) : z₁ = z₂ := by
  by_contra hne
  have hpos := HasSubgradientAt.strict_monotone_of_strictConvexOn hh hne h₁ h₂
  simp only [sub_self, inner_zero_left, lt_self_iff_false] at hpos

/-- For strictly convex `h`, if `ξ ∈ ∂h(z)` then `(∂h)⁻¹(ξ) = z`. -/
theorem HasSubgradientAt.subdiffInv_eq {h : E → ℝ} (hh : StrictConvexOn ℝ univ h)
    {ξ z : E} (hz : HasSubgradientAt h ξ z) : subdiffInv h ξ = z := by
  have hex : ∃ w : E, HasSubgradientAt h ξ w := ⟨z, hz⟩
  rw [subdiffInv, dite_eq_left hex]
  exact HasSubgradientAt.eq_of_strictConvexOn hh (Classical.choose_spec hex) hz

/-- The approximate gradient `∇̃f(x)` of `f : E → ℝ` with respect to `μ`, defined as the Riesz
representative of `approxFDeriv μ f x`. -/
noncomputable def approxGrad [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (approxFDeriv μ f x)

lemma inner_approxGrad_eq [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (x v : E) :
    ⟪approxGrad μ f x, v⟫ = approxFDeriv μ f x v := by
  simp [approxGrad]

lemma HasApproxFDerivAt.approxGrad_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {z : ℝ} {L : E →L[ℝ] ℝ} {x : E}
    (h : HasApproxFDerivAt μ f z L x) :
    approxGrad μ f x = (InnerProductSpace.toDual ℝ E).symm L := by
  simp [approxGrad, h.approxFDeriv_eq]

end SubdiffAndApproxGrad

/-! ### Localized potentials `φ_R` and density-1 subgradient inclusion -/

section TruncatedPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Localized `c`-transform `φ_R(x) = inf {h(x - z) - ψ(z) : ‖z‖ ≤ R, ψ(z) finite}` from
AGS p. 141. -/
noncomputable def cTruncPotential (h : E → ℝ) (ψ : E → EReal) (R : ℝ) (x : E) : ℝ :=
  sInf {t : ℝ | ∃ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ ∧ ψ z ≠ ⊤ ∧ t = h (x - z) - (ψ z).toReal}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cTruncPotential_bddBelow {h : E → ℝ} (hh0 : ∀ z, 0 ≤ h z) {ψ : E → EReal}
    {R M : ℝ} (hM : ∀ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M) (x : E) :
    BddBelow {t : ℝ | ∃ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ ∧ ψ z ≠ ⊤ ∧
      t = h (x - z) - (ψ z).toReal} := by
  refine ⟨-M, ?_⟩
  rintro t ⟨z, hz, hbot, htop, rfl⟩
  linarith [hh0 (x - z), hM z hz hbot htop]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cTruncPotential_nonempty {h : E → ℝ} {ψ : E → EReal} {R : ℝ}
    {z₀ : E} (hz₀ : z₀ ∈ closedBall (0 : E) R) (hbot : ψ z₀ ≠ ⊥) (htop : ψ z₀ ≠ ⊤) (x : E) :
    {t : ℝ | ∃ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ ∧ ψ z ≠ ⊤ ∧
      t = h (x - z) - (ψ z).toReal}.Nonempty :=
  ⟨h (x - z₀) - (ψ z₀).toReal, z₀, hz₀, hbot, htop, rfl⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- `cTruncPotential h ψ R` is Lipschitz on every closed ball when `h ≥ 0` is convex, `ψ` is
bounded above on `closedBall 0 R`, and `ψ` is finite at some point of `closedBall 0 R`. -/
theorem lipschitzOnWith_cTruncPotential {h : E → ℝ} (hh : ConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {ψ : E → EReal} {R M : ℝ}
    (hM : ∀ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M)
    {z₀ : E} (hz₀ : z₀ ∈ closedBall (0 : E) R) (hbot : ψ z₀ ≠ ⊥) (htop : ψ z₀ ≠ ⊤) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (cTruncPotential h ψ R) (closedBall (0 : E) r) := by
  have hR0 : 0 ≤ R := by
    have : (0 : ℝ) ≤ ‖z₀‖ := norm_nonneg _
    simpa [mem_closedBall, dist_zero_right] using this.trans (mem_closedBall_zero_iff.mp hz₀)
  obtain ⟨K, hK⟩ := ConvexOn.exists_lipschitzOnWith_closedBall hh (0 : E) (max r 0 + R)
  refine ⟨K, ?_⟩
  have hstep : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      cTruncPotential h ψ R x - cTruncPotential h ψ R y ≤ K * dist x y := by
    intro x hx y hy
    have hbd := cTruncPotential_bddBelow hh0 hM x
    have hne := cTruncPotential_nonempty (h := h) hz₀ hbot htop y
    suffices cTruncPotential h ψ R x - K * dist x y ≤ cTruncPotential h ψ R y by linarith
    refine le_csInf hne ?_
    rintro t ⟨z, hz, hzbot, hztop, rfl⟩
    have hxz : x - z ∈ closedBall (0 : E) (max r 0 + R) := by
      rw [mem_closedBall_zero_iff]
      have hx' : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
      have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
        _ ≤ max r 0 + R := add_le_add (hx'.trans (le_max_left r 0)) hz'
    have hyz : y - z ∈ closedBall (0 : E) (max r 0 + R) := by
      rw [mem_closedBall_zero_iff]
      have hy' : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp hy
      have hz' : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
        _ ≤ max r 0 + R := add_le_add (hy'.trans (le_max_left r 0)) hz'
    have hlip : |h (x - z) - h (y - z)| ≤ K * dist x y := by
      have h1 := hK.dist_le_mul (x - z) hxz (y - z) hyz
      simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using h1
    have hle_inf : cTruncPotential h ψ R x ≤ h (x - z) - (ψ z).toReal :=
      csInf_le hbd ⟨z, hz, hzbot, hztop, rfl⟩
    linarith [(abs_le.mp hlip).2]
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor
  · have h1 := hstep y hy x hx
    rw [dist_comm] at h1
    linarith
  · exact hstep x hx y hy

/-- By Rademacher's theorem, any function Lipschitz on every closed ball is Fréchet
differentiable `volume`-a.e. -/
theorem ae_differentiableAt_of_locally_lipschitzOnWith {f : E → ℝ}
    (hloc : ∀ r : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall (0 : E) r)) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ f x := by
  have hball : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure E),
      x ∈ ball (0 : E) (n : ℝ) → DifferentiableAt ℝ f x := by
    intro n
    obtain ⟨K, hK⟩ := hloc (n : ℝ)
    have hKopen : LipschitzOnWith K f (ball (0 : E) (n : ℝ)) := hK.mono ball_subset_closedBall
    filter_upwards [hKopen.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hmem
    exact (hx hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
  filter_upwards [ae_all_iff.mpr hball] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n (by simpa [mem_ball, dist_zero_right] using hn)

/-- The localized potential `cTruncPotential h ψ R` is Fréchet differentiable `volume`-a.e. -/
theorem ae_differentiableAt_cTruncPotential {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    (hh0 : ∀ z, 0 ≤ h z) {ψ : E → EReal} {R M : ℝ}
    (hM : ∀ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M)
    {z₀ : E} (hz₀ : z₀ ∈ closedBall (0 : E) R) (hbot : ψ z₀ ≠ ⊥) (htop : ψ z₀ ≠ ⊤) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (cTruncPotential h ψ R) x :=
  ae_differentiableAt_of_locally_lipschitzOnWith
    (lipschitzOnWith_cTruncPotential hh hh0 hM hz₀ hbot htop)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every `c`-concave potential `φ = ψ^c` satisfies `φ x ≤ φ_R x` everywhere. -/
theorem le_cTruncPotential_of_eq_cTransform' {h : E → ℝ} (hh0 : ∀ z, 0 ≤ h z) {φ : E → EReal}
    {ψ : E → EReal} (hφ : φ = cTransform' (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) ψ)
    {R : ℝ} {z₀ : E} (hz₀ : z₀ ∈ closedBall (0 : E) R) (hbot : ψ z₀ ≠ ⊥) (htop : ψ z₀ ≠ ⊤)
    (x : E) : φ x ≤ (cTruncPotential h ψ R x : EReal) := by
  have hne := cTruncPotential_nonempty (h := h) hz₀ hbot htop x
  by_cases hφbot : φ x = ⊥
  · rw [hφbot]; exact bot_le
  have hle_all : ∀ t ∈ {t : ℝ | ∃ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ ∧ ψ z ≠ ⊤ ∧
      t = h (x - z) - (ψ z).toReal}, φ x ≤ (t : EReal) := by
    rintro t ⟨z, _, hzbot, hztop, rfl⟩
    have h1 := cTransform'_add_le (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) ψ x z
    rw [← hφ, EReal.coe_ennreal_ofReal, max_eq_left (hh0 _)] at h1
    have hφtop : φ x ≠ ⊤ := by
      intro htop'
      rw [htop', ← EReal.coe_toReal hztop hzbot, EReal.top_add_coe] at h1
      exact not_le.mpr (EReal.coe_lt_top _) h1
    rw [← EReal.coe_toReal hφtop hφbot, ← EReal.coe_toReal hztop hzbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hφtop hφbot, EReal.coe_le_coe_iff]
    linarith
  have hφtop : φ x ≠ ⊤ := by
    obtain ⟨t, ht⟩ := hne
    exact ne_top_of_le_ne_top (EReal.coe_ne_top t) (hle_all t ht)
  rw [← EReal.coe_toReal hφtop hφbot, EReal.coe_le_coe_iff]
  refine le_csInf hne fun t ht ↦ ?_
  have h1 := hle_all t ht
  rwa [← EReal.coe_toReal hφtop hφbot, EReal.coe_le_coe_iff] at h1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `φ = ψ^c` and `φ x + ψ y = h(x - y)` with both finite and `‖y‖ ≤ R`, then
`φ x = (φ_R x : EReal)`. -/
theorem eq_cTruncPotential_of_add_eq {h : E → ℝ} (hh0 : ∀ z, 0 ≤ h z) {φ ψ : E → EReal}
    (hφ : φ = cTransform' (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) ψ)
    {R M : ℝ} (hM : ∀ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M)
    {x y : E} (hyR : y ∈ closedBall (0 : E) R) (hxbot : φ x ≠ ⊥) (hxtop : φ x ≠ ⊤)
    (hybot : ψ y ≠ ⊥) (hytop : ψ y ≠ ⊤)
    (heq : φ x + ψ y = ENNReal.ofReal (h (x - y))) :
    φ x = (cTruncPotential h ψ R x : EReal) := by
  have hle := le_cTruncPotential_of_eq_cTransform' hh0 hφ hyR hybot hytop x
  refine le_antisymm hle ?_
  rw [← EReal.coe_toReal hxtop hxbot, ← EReal.coe_toReal hytop hybot, ← EReal.coe_add,
    EReal.coe_ennreal_ofReal, max_eq_left (hh0 _), EReal.coe_eq_coe_iff] at heq
  rw [← EReal.coe_toReal hxtop hxbot, EReal.coe_le_coe_iff]
  have hbd := cTruncPotential_bddBelow hh0 hM x
  have h1 : cTruncPotential h ψ R x ≤ h (x - y) - (ψ y).toReal :=
    csInf_le hbd ⟨y, hyR, hybot, hytop, rfl⟩
  linarith

/-- **Subgradient inclusion from a density-1 minimum**: if `h : E → ℝ` is convex, `g : E → ℝ` has
Fréchet derivative `L` at `x`, `S` has density `1` at `x`, and `g x' - g x ≤ h (x' - y) - h (x - y)`
for all `x' ∈ S`, then the Riesz representative of `L` lies in `∂h(x - y)`. -/
theorem hasSubgradientAt_of_hasFDerivAt_of_density_one {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    {g : E → ℝ} {L : E →L[ℝ] ℝ} {S : Set E} {x y : E}
    (hS : HasDensity (volume : Measure E) Sᶜ x 0) (hg : HasFDerivAt g L x)
    (hle : ∀ x' ∈ S, g x' - g x ≤ h (x' - y) - h (x - y)) :
    HasSubgradientAt h ((InnerProductSpace.toDual ℝ E).symm L) (x - y) := by
  intro w
  simp only [InnerProductSpace.toDual_symm_apply]
  set v : E := w - (x - y)
  have hw : w = x - y + v := by simp [v]
  rw [hw]
  by_cases hv : v = 0
  · simp [hv]
  have : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  obtain ⟨t, xn, ht_pos, ht_tend, hxn_mem, hxn_dir⟩ :=
    exists_seq_tendsto_direction_of_hasDensity_compl_zero (μ := volume) hS hv
  let u : ℕ → E := fun n ↦ xn n - x
  have hu_mem : ∀ n, x + u n ∈ S := fun n ↦ by
    have : x + u n = xn n := by simp [u]
    rw [this]
    exact (hxn_mem n).1
  have hu_dir : Tendsto (fun n ↦ (t n)⁻¹ • u n) atTop (𝓝 v) := hxn_dir
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh
  -- Show `L v ≤ h (x - y + v) - h (x - y)` by passing to the limit along `x + u n ∈ S`.
  have hsub_le : ∀ᶠ n in atTop,
      (t n)⁻¹ * (g (x + u n) - g x) ≤ h (x - y + (t n)⁻¹ • u n) - h (x - y) := by
    filter_upwards [ht_tend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n htn1
    have htn_pos : 0 < t n := ht_pos n
    have h1 : g (x + u n) - g x ≤ h (x + u n - y) - h (x - y) := hle (x + u n) (hu_mem n)
    have hconv : h (x + u n - y) ≤
        (1 - t n) * h (x - y) + t n * h (x - y + (t n)⁻¹ • u n) := by
      have hcomb : (1 - t n) • (x - y) + t n • (x - y + (t n)⁻¹ • u n) = x + u n - y := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ htn_pos.ne', one_smul, ← add_assoc,
          ← add_smul, sub_add_cancel, one_smul]
        abel
      have h2 := hh.2 (mem_univ (x - y)) (mem_univ (x - y + (t n)⁻¹ • u n))
        (sub_nonneg.mpr htn1.le) htn_pos.le (sub_add_cancel 1 (t n))
      simpa only [smul_eq_mul, hcomb] using h2
    have h3 : g (x + u n) - g x ≤ t n * (h (x - y + (t n)⁻¹ • u n) - h (x - y)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr htn_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ htn_pos.ne', one_mul] at h4
  -- Limit of RHS is `h (x - y + v) - h (x - y)`.
  have hRHS : Tendsto (fun n ↦ h (x - y + (t n)⁻¹ • u n) - h (x - y)) atTop
      (𝓝 (h (x - y + v) - h (x - y))) :=
    ((hcont_h.comp (continuous_const.add continuous_id)).continuousAt.tendsto.comp hu_dir).sub
      tendsto_const_nhds
  -- Limit of LHS is `L v`.
  have hLHS : Tendsto (fun n ↦ (t n)⁻¹ * (g (x + u n) - g x)) atTop (𝓝 (L v)) := by
    have hu_zero : Tendsto u atTop (𝓝 0) := by
      have h1 : (fun n ↦ t n • ((t n)⁻¹ • u n)) = u := by
        funext n
        rw [smul_smul, mul_inv_cancel₀ (ht_pos n).ne', one_smul]
      rw [← h1]
      simpa using ht_tend.smul hu_dir
    have hxu : Tendsto (fun n ↦ x + u n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hu_zero
    have hLo : (fun n ↦ g (x + u n) - g x - L (u n)) =o[atTop] (fun n ↦ ‖u n‖) := by
      have h1 := hg.isLittleO.comp_tendsto hxu
      simpa [Function.comp_def, add_sub_cancel_left] using h1.norm_right
    have hrem : Tendsto (fun n ↦ (t n)⁻¹ * (g (x + u n) - g x - L (u n))) atTop (𝓝 0) := by
      have hnorm_tend : Tendsto (fun n ↦ (t n)⁻¹ * ‖u n‖) atTop (𝓝 ‖v‖) := by
        have h1 : ∀ n, (t n)⁻¹ * ‖u n‖ = ‖(t n)⁻¹ • u n‖ := fun n ↦ by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
        simp_rw [h1]
        exact hu_dir.norm
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpos_v : 0 < ‖v‖ + 1 := by positivity
      have hε' : 0 < ε / (‖v‖ + 1) := div_pos hε hpos_v
      obtain ⟨N₁, hN₁⟩ := (Filter.eventually_atTop.mp (hLo.bound hε'))
      obtain ⟨N₂, hN₂⟩ := (Filter.eventually_atTop.mp
        (hnorm_tend.eventually (Iio_mem_nhds (lt_add_one ‖v‖))))
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 := hN₁ n (le_of_max_le_left hn)
      have h2 := hN₂ n (le_of_max_le_right hn)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (ht_pos n))]
      calc (t n)⁻¹ * |g (x + u n) - g x - L (u n)|
          ≤ (t n)⁻¹ * (ε / (‖v‖ + 1) * ‖u n‖) := by
            rw [Real.norm_eq_abs, norm_norm] at h1
            exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (ht_pos n).le)
        _ = ε / (‖v‖ + 1) * ((t n)⁻¹ * ‖u n‖) := by ring
        _ < ε / (‖v‖ + 1) * (‖v‖ + 1) :=
            mul_lt_mul_of_pos_left h2 hε'
        _ = ε := div_mul_cancel₀ ε hpos_v.ne'
    have hlin : Tendsto (fun n ↦ (t n)⁻¹ * L (u n)) atTop (𝓝 (L v)) := by
      have h1 : ∀ n, (t n)⁻¹ * L (u n) = L ((t n)⁻¹ • u n) := fun n ↦ by
        rw [map_smul, smul_eq_mul]
      simp_rw [h1]
      exact L.continuous.continuousAt.tendsto.comp hu_dir
    have hsplit : (fun n ↦ (t n)⁻¹ * (g (x + u n) - g x)) =
        fun n ↦ (t n)⁻¹ * (g (x + u n) - g x - L (u n)) + (t n)⁻¹ * L (u n) := by
      funext n; ring
    rw [hsplit]
    simpa using hrem.add hlin
  have hlim := le_of_tendsto_of_tendsto hLHS hRHS hsub_le
  linarith

end TruncatedPotential

/-! ### Borel graph extraction from a.e. fiber uniqueness -/

section BorelGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [BorelSpace E] in
/-- A transport plan `γ ∈ Γ(μ, ν)` satisfying `z.2 = r z.1` `γ`-a.e. for a measurable map `r`
equals `graphPlan μ r`. -/
theorem eq_graphPlan_of_ae_snd_eq {μ ν : ProbabilityMeasure E}
    {γ : ProbabilityMeasure (E × E)} (hγ : γ ∈ transportPlans μ ν)
    {r : E → E} (hr : Measurable r)
    (hae : ∀ᵐ z ∂(γ : Measure (E × E)), z.2 = r z.1) :
    γ = graphPlan μ r := by
  apply ProbabilityMeasure.toMeasure_injective
  have hfst : (γ : Measure (E × E)).map Prod.fst = μ := hγ.1
  change (γ : Measure (E × E)) = (μ : Measure E).map (fun x ↦ (id x, r x))
  ext s hs
  rw [Measure.map_apply (measurable_id.prodMk hr) hs]
  have h1 : (γ : Measure (E × E)) s = ∫⁻ z, s.indicator 1 z ∂(γ : Measure (E × E)) :=
    (lintegral_indicator_one hs).symm
  have h2 : (μ : Measure E) ((fun x ↦ (id x, r x)) ⁻¹' s) =
      ∫⁻ x, s.indicator 1 (x, r x) ∂(μ : Measure E) := by
    rw [← lintegral_indicator_one (hs.preimage (measurable_id.prodMk hr))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : (x, r x) ∈ s
    · rw [Set.indicator_of_mem (show x ∈ (fun a ↦ (id a, r a)) ⁻¹' s from hx),
        Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ (fun a ↦ (id a, r a)) ⁻¹' s from hx),
        Set.indicator_of_notMem hx]
  have hf_meas : Measurable (fun x : E ↦ s.indicator (1 : E × E → ℝ≥0∞) (x, r x)) :=
    (measurable_const.indicator hs).comp (measurable_id.prodMk hr)
  rw [h1, h2, ← hfst, lintegral_map hf_meas measurable_fst]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with z hz
  have hpair : z = (z.1, r z.1) := Prod.ext rfl hz
  conv_lhs => rw [hpair]

/-- If a transport plan `γ ∈ Γ(μ, ν)` on a separable Banach space is concentrated on the graph
of an arbitrary (not a priori measurable) function `r₀ : E → E`, then there exists a **Borel
measurable** map `r : E → E` such that `r =ᵐ[μ] r₀` and `γ = graphPlan μ r`. -/
theorem exists_measurable_graphPlan_of_ae_eq {μ ν : ProbabilityMeasure E}
    {γ : ProbabilityMeasure (E × E)} (hγ : γ ∈ transportPlans μ ν)
    {r₀ : E → E} (hae : ∀ᵐ z ∂(γ : Measure (E × E)), z.2 = r₀ z.1) :
    ∃ r : E → E, Measurable r ∧ r =ᵐ[(μ : Measure E)] r₀ ∧ γ = graphPlan μ r := by
  set γm : Measure (E × E) := (γ : Measure (E × E))
  have hfst : γm.fst = (μ : Measure E) := hγ.1
  have hfst_map : γm.map Prod.fst = (μ : Measure E) := hγ.1
  have hsnd : γm.snd = (ν : Measure E) := hγ.2
  have htight : IsTightMeasureSet {γm.snd} := by
    rw [hsnd]
    exact (radonSpace_of_polishSpace (X := E)).isTight ν
  obtain ⟨κ, hκ, hcomp⟩ := exists_disintegration_prod γm htight
  -- Bounded homeomorphism `b : E → ball 0 1` with measurable inverse `bInv`.
  let b : E → E := fun y ↦ (1 + ‖y‖)⁻¹ • y
  let bInv : E → E := fun u ↦ (1 - ‖u‖)⁻¹ • u
  have hb_cont : Continuous b :=
    ((continuous_const.add continuous_norm).inv₀ fun y ↦ by
      have : (0 : ℝ) < 1 + ‖y‖ := by positivity
      exact this.ne').smul continuous_id
  have hbInv_meas : Measurable bInv :=
    ((measurable_const.sub measurable_norm).inv).smul measurable_id
  have hbInv_b : ∀ y : E, bInv (b y) = y := fun y ↦ by
    have hpos : 0 < 1 + ‖y‖ := by positivity
    have hnorm : ‖b y‖ = (1 + ‖y‖)⁻¹ * ‖y‖ := by
      rw [show b y = (1 + ‖y‖)⁻¹ • y from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have h1 : 1 - ‖b y‖ = (1 + ‖y‖)⁻¹ := by
      rw [hnorm]; field_simp; ring
    simp only [bInv, b, h1, inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  let r : E → E := fun x ↦ bInv (∫ y, b y ∂κ x)
  have hr_meas : Measurable r := by
    have hst : StronglyMeasurable (fun p : E × E ↦ b p.2) :=
      (hb_cont.comp continuous_snd).stronglyMeasurable
    exact hbInv_meas.comp hst.integral_kernel_prod_right'.measurable
  have hgood : ∀ᵐ x ∂(μ : Measure E), ∀ᵐ y ∂κ x, y = r₀ x := by
    rw [← hfst]
    refine Measure.ae_ae_of_ae_compProd (p := fun p : E × E ↦ p.2 = r₀ p.1) ?_
    rwa [hcomp]
  have hr_ae : r =ᵐ[(μ : Measure E)] r₀ := by
    filter_upwards [hgood] with x hx
    have hint : ∫ y, b y ∂κ x = b (r₀ x) := by
      have hcongr : (fun y ↦ b y) =ᵐ[κ x] fun _ ↦ b (r₀ x) :=
        hx.mono fun y hy ↦ congrArg b hy
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    simp only [r, hint, hbInv_b]
  have hγ_ae : ∀ᵐ z ∂γm, z.2 = r z.1 := by
    have h1 : ∀ᵐ z ∂γm, r z.1 = r₀ z.1 :=
      ae_of_ae_map measurable_fst.aemeasurable (hfst_map ▸ hr_ae)
    filter_upwards [hae, h1] with z hz1 hz2
    exact hz1.trans hz2.symm
  exact ⟨r, hr_meas, hr_ae, eq_graphPlan_of_ae_snd_eq hγ hr_meas hγ_ae⟩

end BorelGraph

/-! ### AGS Theorem 6.2.4 and Remark 6.2.5(a) -/

section OptimalTransportMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Formula (6.2.2) for any `c`-concave maximal Kantorovich potential** (AGS Theorem 6.2.4):
if `h : E → ℝ` is strictly convex and nonnegative, `μ` is regular (`μ ≪ volume`), and `φ` is a
`c`-concave maximal Kantorovich potential, then `φ.toReal` is approximately differentiable
`μ`-a.e., and every optimal plan `γ ∈ Γ_o(μ, ν)` is concentrated on the graph of
`x ↦ x - (∂h)⁻¹(∇̃φ(x))`. -/
theorem ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    {φ : E → EReal} (hcc : CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ)
    (hφ : IsMaximalKantorovichPotential (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν φ) :
    (∀ᵐ x ∂(μ : Measure E), ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x) ∧
    ∀ γ ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν,
      ∀ᵐ z ∂(γ : Measure (E × E)),
        z.2 = z.1 - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) z.1) := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  set ψ : E → EReal := cTransform c φ
  have hφ_eq : φ = cTransform' c ψ := (cConcave_iff.mp hcc).symm
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hcm : Measurable c := (ENNReal.continuous_ofReal.comp
    (hcont_h.comp (continuous_fst.sub continuous_snd))).measurable
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hac : (μ : Measure E) ≪ volume :=
    isRegularMeasure_iff_absolutelyContinuous_volume.mp hreg
  -- Pick finite reference points `x₀` for `φ` and `z₀` for `ψ`.
  obtain ⟨x₀, hx₀bot, hx₀top⟩ := hφ.ae_ne.exists
  obtain ⟨z₀, hz₀bot, hz₀top⟩ := hφ.ae_ne_cTransform.exists
  -- Uniform upper bound on `ψ` on every closed ball `closedBall 0 R`.
  have hψ_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ z ∈ closedBall (0 : E) R,
      ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M := by
    intro R
    have hcomp : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hcont_h.comp (continuous_const.sub continuous_id)).continuousOn
    refine ⟨M - (φ x₀).toReal, fun z hz hzbot hztop ↦ ?_⟩
    have h1 := toReal_add_toReal_cTransform_le hfin hx₀bot hx₀top hzbot hztop
    have h2 : h (x₀ - z) ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM z hz)
    have h3 : (c (x₀, z)).toReal = h (x₀ - z) := ENNReal.toReal_ofReal (hh0 _)
    linarith
  -- Choose `R₀ : ℕ` with `z₀ ∈ closedBall 0 R₀`.
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖z₀‖
  have hz₀_mem : ∀ R : ℕ, R₀ ≤ R → z₀ ∈ closedBall (0 : E) (R : ℝ) := fun R hR ↦ by
    rw [mem_closedBall_zero_iff]
    exact hR₀.trans (Nat.cast_le.mpr hR)
  -- For each `R ≥ R₀`, let `A R := {x | φ x = (φ_R x : EReal)}`.
  let A : ℕ → Set E := fun R ↦ {x : E | φ x = (cTruncPotential h ψ (R : ℝ) x : EReal)}
  have hA_meas : ∀ R : ℕ, R₀ ≤ R → MeasurableSet (A R) := by
    intro R hR
    obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
    have hcontR : Continuous (cTruncPotential h ψ (R : ℝ)) := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨K, hK⟩ := lipschitzOnWith_cTruncPotential hh.convexOn hh0 hM (hz₀_mem R hR) hz₀bot
        hz₀top (‖x‖ + 1)
      have hmem : closedBall (0 : E) (‖x‖ + 1) ∈ 𝓝 x :=
        closedBall_mem_nhds_of_mem (by simp [mem_ball, dist_zero_right])
      exact (hK.continuousOn.continuousAt hmem)
    exact measurableSet_eq_fun hφ.measurable (EReal.continuous_coe_iff.mpr hcontR).measurable
  -- Every `R ≥ R₀` gives a.e. density-1 on `A R` and a.e. differentiability of `φ_R`.
  have hgood_R : ∀ R : ℕ, R₀ ≤ R → ∀ᵐ x ∂(μ : Measure E),
      (x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0) ∧
      DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
    intro R hR
    obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
    have hdens : ∀ᵐ x ∂(volume : Measure E),
        x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0 :=
      (ae_restrict_iff' (hA_meas R hR)).mp
        (ae_hasDensity_zero_compl (hA_meas R hR).nullMeasurableSet)
    have hdiff : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x :=
      ae_differentiableAt_cTruncPotential hh.convexOn hh0 hM (hz₀_mem R hR) hz₀bot hz₀top
    exact hac.ae_le (hdens.and hdiff)
  -- Existence of an optimal plan `γ₀` shows `μ`-a.e. `x` belongs to `A R` for some `R ≥ R₀`.
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans (radonSpace_of_polishSpace)
    (radonSpace_of_polishSpace) (ENNReal.continuous_ofReal.comp
      (hcont_h.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous μ ν
  have hcover : ∀ᵐ x ∂(μ : Measure E), ∃ R : ℕ, R₀ ≤ R ∧ x ∈ A R := by
    have h1 := hφ.ae_add_cTransform_eq hcm hfin hγ₀
    have hfa : ∀ᵐ z ∂(γ₀ : Measure (E × E)),
        (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧ (ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤) :=
      (ae_of_ae_map measurable_fst.aemeasurable (hγ₀.1.1 ▸ hφ.ae_ne)).and
        (ae_of_ae_map measurable_snd.aemeasurable (hγ₀.1.2 ▸ hφ.ae_ne_cTransform))
    have hγ₀_mem : ∀ᵐ z ∂(γ₀ : Measure (E × E)), z.1 ∈ ⋃ (R : ℕ) (_ : R₀ ≤ R), A R := by
      filter_upwards [h1, hfa] with z hz hzf
      obtain ⟨R, hR⟩ := exists_nat_ge (max ‖z.2‖ (R₀ : ℝ))
      have hR0 : R₀ ≤ R := Nat.cast_le.mp ((le_max_right _ _).trans hR)
      have hz2R : z.2 ∈ closedBall (0 : E) (R : ℝ) := by
        rw [mem_closedBall_zero_iff]
        exact (le_max_left _ _).trans hR
      obtain ⟨M, hM⟩ := hψ_bdd (R : ℝ)
      have heqR := eq_cTruncPotential_of_add_eq hh0 hφ_eq hM hz2R hzf.1.1 hzf.1.2 hzf.2.1 hzf.2.2 hz
      exact mem_iUnion₂.mpr ⟨R, hR0, heqR⟩
    have hU_meas : MeasurableSet (⋃ (R : ℕ) (_ : R₀ ≤ R), A R) :=
      MeasurableSet.iUnion fun R ↦ MeasurableSet.iUnion fun hR ↦ hA_meas R hR
    have hμ_mem : ∀ᵐ x ∂(μ : Measure E), x ∈ ⋃ (R : ℕ) (_ : R₀ ≤ R), A R := by
      rw [← hγ₀.1.1]
      exact (ae_map_iff measurable_fst.aemeasurable hU_meas).mpr hγ₀_mem
    filter_upwards [hμ_mem] with x hx
    simpa [mem_iUnion] using hx
  -- Combine into a single `μ`-conull good set of `x`.
  have hmain_ae : ∀ᵐ x ∂(μ : Measure E),
      ∃ R : ℕ, R₀ ≤ R ∧ x ∈ A R ∧
        HasDensity (volume : Measure E) (A R)ᶜ x 0 ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
    have hall : ∀ᵐ x ∂(μ : Measure E), ∀ R : ℕ, R₀ ≤ R →
        (x ∈ A R → HasDensity (volume : Measure E) (A R)ᶜ x 0) ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) x := by
      rw [ae_all_iff]
      intro R
      by_cases hR : R₀ ≤ R
      · filter_upwards [hgood_R R hR] with x hx _ using hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hR
    filter_upwards [hcover, hall] with x ⟨R, hR, hxA⟩ hxall
    obtain ⟨hdens, hdiff⟩ := hxall R hR
    exact ⟨R, hR, hxA, hdens hxA, hdiff⟩
  -- Deduce approximate differentiability AND the subgradient inclusion at every good `x`.
  have happ : ∀ᵐ x ∂(μ : Measure E),
      ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x := by
    filter_upwards [hmain_ae] with x ⟨R, _, _, hdens, hdiff⟩
    have hcongr : Set.EqOn (fun w ↦ (φ w).toReal) (cTruncPotential h ψ (R : ℝ)) (A R) := by
      intro w hw
      have hw' : φ w = (cTruncPotential h ψ (R : ℝ) w : EReal) := hw
      simp [hw']
    refine ⟨cTruncPotential h ψ (R : ℝ) x, fderiv ℝ (cTruncPotential h ψ (R : ℝ)) x,
      cTruncPotential h ψ (R : ℝ), hdiff.hasFDerivAt, rfl, ?_⟩
    exact hasDensity_zero_mono (fun w hw hmem ↦ hw (hcongr hmem)) hdens
  refine ⟨happ, fun γ hγ ↦ ?_⟩
  have h617 := hφ.ae_add_cTransform_eq hcm hfin hγ
  have hfa : ∀ᵐ z ∂(γ : Measure (E × E)),
      (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧ (ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤) :=
    (ae_of_ae_map measurable_fst.aemeasurable (hγ.1.1 ▸ hφ.ae_ne)).and
      (ae_of_ae_map measurable_snd.aemeasurable (hγ.1.2 ▸ hφ.ae_ne_cTransform))
  have hmain_γ : ∀ᵐ z ∂(γ : Measure (E × E)),
      ∃ R : ℕ, R₀ ≤ R ∧ z.1 ∈ A R ∧
        HasDensity (volume : Measure E) (A R)ᶜ z.1 0 ∧
        DifferentiableAt ℝ (cTruncPotential h ψ (R : ℝ)) z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hγ.1.1 ▸ hmain_ae)
  filter_upwards [h617, hfa, hmain_γ] with z hz hzf ⟨R, _, hxA, hdens, hdiff⟩
  set g := cTruncPotential h ψ (R : ℝ)
  set L := fderiv ℝ g z.1
  have hcongr : Set.EqOn (fun w ↦ (φ w).toReal) g (A R) := by
    intro w hw
    have hw' : φ w = (g w : EReal) := hw
    simp [hw']
  have happ_z : HasApproxFDerivAt (volume : Measure E) (fun w ↦ (φ w).toReal) (g z.1) L z.1 :=
    ⟨g, hdiff.hasFDerivAt, rfl, hasDensity_zero_mono (fun w hw hmem ↦ hw (hcongr hmem)) hdens⟩
  have hle_AR : ∀ x' ∈ A R, g x' - g z.1 ≤ h (x' - z.2) - h (z.1 - z.2) := by
    intro x' hx'
    have hx'eq : φ x' = (g x' : EReal) := hx'
    have hx'bot : φ x' ≠ ⊥ := by rw [hx'eq]; exact EReal.coe_ne_bot _
    have hx'top : φ x' ≠ ⊤ := by rw [hx'eq]; exact EReal.coe_ne_top _
    have h1 := toReal_add_toReal_cTransform_le hfin hx'bot hx'top hzf.2.1 hzf.2.2
    have h2 : (c (x', z.2)).toReal = h (x' - z.2) := ENNReal.toReal_ofReal (hh0 _)
    have h3 : (φ z.1).toReal + (ψ z.2).toReal = h (z.1 - z.2) := by
      have htmp : φ z.1 + ψ z.2 = c z := hz
      rw [← EReal.coe_toReal hzf.1.2 hzf.1.1, ← EReal.coe_toReal hzf.2.2 hzf.2.1,
        ← EReal.coe_add, EReal.coe_ennreal_ofReal, max_eq_left (hh0 _),
        EReal.coe_eq_coe_iff] at htmp
      exact htmp
    have hgx' : (φ x').toReal = g x' := hcongr hx'
    have hgz1 : (φ z.1).toReal = g z.1 := hcongr hxA
    linarith
  have hsubg : HasSubgradientAt h ((InnerProductSpace.toDual ℝ E).symm L) (z.1 - z.2) :=
    hasSubgradientAt_of_hasFDerivAt_of_density_one hh.convexOn hdens hdiff.hasFDerivAt hle_AR
  have hgrad : approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) z.1 =
      (InnerProductSpace.toDual ℝ E).symm L := happ_z.approxGrad_eq
  rw [hgrad, hsubg.subdiffInv_eq hh]
  abel

/-- **AGS Theorem 6.2.4 (Optimal transport maps in `ℝᵈ`)**:
let `μ, ν ∈ P(E)` on a finite-dimensional real inner product space `E`, `c(x, y) = h(x - y)`
with `h : E → [0, +∞)` strictly convex, finite Kantorovich minimum, `(6.1.3)`, `(6.1.4)`, and
`μ ∈ P^r(E)` (i.e. `μ ≪ volume`). Then:
1. There is a unique optimal plan `γ ∈ Γ_o(μ, ν)`.
2. There exists a Borel measurable transport map `r : E → E` with `r_# μ = ν` such that
   `graphPlan μ r` is the unique optimal plan.
3. For every `c`-concave maximal Kantorovich potential `φ`, `φ.toReal` is approximately
   differentiable `μ`-a.e. and `r(x) = x - (∂h)⁻¹(∇̃φ(x))` for `μ`-a.e. `x` (6.2.2). -/
theorem existsUnique_optimalPlan_and_map_of_strictConvex
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    (h613 : 0 < (μ : Measure E) {x | ∫⁻ y, ENNReal.ofReal (h (x - y)) ∂(ν : Measure E) < ⊤})
    (h614 : 0 < (ν : Measure E) {y | ∫⁻ x, ENNReal.ofReal (h (x - y)) ∂(μ : Measure E) < ⊤})
    (hfin_cost : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ≠ ⊤) :
    ∃ r : E → E,
      Measurable r ∧
      (μ : Measure E).map r = ν ∧
      graphPlan μ r ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ∧
      (∀ γ ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν,
        γ = graphPlan μ r) ∧
      (∀ φ : E → EReal,
        CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) φ →
        IsMaximalKantorovichPotential (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν φ →
        ∀ᵐ x ∂(μ : Measure E),
          ApproxDifferentiableAt (volume : Measure E) (fun w ↦ (φ w).toReal) x ∧
          r x = x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x)) := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hc_lsc : LowerSemicontinuous c :=
    (ENNReal.continuous_ofReal.comp (hcont_h.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  obtain ⟨φ₀, hcc₀, hφ₀⟩ := exists_isMaximalKantorovichPotential
    (radonSpace_of_polishSpace) (radonSpace_of_polishSpace) hc_lsc hfin h613 h614 hfin_cost
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans
    (radonSpace_of_polishSpace) (radonSpace_of_polishSpace) hc_lsc μ ν
  have h0 := ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential
    hh hh0 hreg hcc₀ hφ₀
  obtain ⟨r, hr_meas, hr_ae0, hγ₀_eq⟩ :=
    exists_measurable_graphPlan_of_ae_eq hγ₀.1
      (r₀ := fun x ↦ x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ₀ w).toReal) x))
      (h0.2 γ₀ hγ₀)
  have hmap : (μ : Measure E).map r = ν := by
    have h2 : (graphPlan μ r : Measure (E × E)).map Prod.snd = (ν : Measure E) :=
      hγ₀_eq ▸ hγ₀.1.2
    change ((μ : Measure E).map (fun x ↦ (id x, r x))).map Prod.snd = (ν : Measure E) at h2
    rwa [Measure.map_map measurable_snd (measurable_id.prodMk hr_meas)] at h2
  have hopt_r : graphPlan μ r ∈ optimalPlans c μ ν := hγ₀_eq ▸ hγ₀
  have huniq : ∀ γ ∈ optimalPlans c μ ν, γ = graphPlan μ r := by
    intro γ hγ
    have hγ_ae0 := h0.2 γ hγ
    have hγ_aer : ∀ᵐ z ∂(γ : Measure (E × E)), z.2 = r z.1 := by
      have h1 := ae_of_ae_map measurable_fst.aemeasurable (hγ.1.1 ▸ hr_ae0)
      filter_upwards [hγ_ae0, h1] with z hz1 hz2
      exact hz1.trans hz2.symm
    exact eq_graphPlan_of_ae_snd_eq hγ.1 hr_meas hγ_aer
  refine ⟨r, hr_meas, hmap, hopt_r, huniq, fun φ hcc hφ ↦ ?_⟩
  have hφ_res := ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential
    hh hh0 hreg hcc hφ
  have hgraph_ae := hφ_res.2 (graphPlan μ r) hopt_r
  have hr_eq_φ : ∀ᵐ x ∂(μ : Measure E),
      r x = x - subdiffInv h (approxGrad (volume : Measure E) (fun w ↦ (φ w).toReal) x) := by
    have h1 := ae_of_ae_map (measurable_id.prodMk hr_meas).aemeasurable hgraph_ae
    exact h1
  exact hφ_res.1.and hr_eq_φ

/-- **AGS Remark 6.2.5(a) (Classical differentiability for bounded `supp ν`)**:
under the hypotheses of Theorem 6.2.4, if `supp ν` is bounded then there exists a real-valued
locally Lipschitz `c`-concave maximal Kantorovich potential `φ₀ : E → ℝ` which is **classically
Fréchet differentiable** `volume`-a.e. (hence `μ`-a.e.), and every optimal plan is concentrated
on the graph of `x ↦ x - (∂h)⁻¹(∇φ₀(x))`. -/
theorem exists_locallyLipschitz_maximalPotential_of_isBounded_support
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh0 : ∀ z, 0 ≤ h z)
    {μ ν : ProbabilityMeasure E} (hreg : IsRegularMeasure (μ : Measure E))
    (h613 : 0 < (μ : Measure E) {x | ∫⁻ y, ENNReal.ofReal (h (x - y)) ∂(ν : Measure E) < ⊤})
    (h614 : 0 < (ν : Measure E) {y | ∫⁻ x, ENNReal.ofReal (h (x - y)) ∂(μ : Measure E) < ⊤})
    (hfin_cost : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ≠ ⊤)
    (hbdd : Bornology.IsBounded (ν : Measure E).support) :
    ∃ φ₀ : E → ℝ,
      (∀ r : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K φ₀ (closedBall (0 : E) r)) ∧
      CConcave (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) (fun x ↦ (φ₀ x : EReal)) ∧
      IsMaximalKantorovichPotential (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν
        (fun x ↦ (φ₀ x : EReal)) ∧
      (∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ φ₀ x) ∧
      ∀ γ ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν,
        ∀ᵐ z ∂(γ : Measure (E × E)),
          z.2 = z.1 - subdiffInv h ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ₀ z.1)) := by
  classical
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2))
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hc_lsc : LowerSemicontinuous c :=
    (ENNReal.continuous_ofReal.comp (hcont_h.comp (continuous_fst.sub continuous_snd))).lowerSemicontinuous
  have hcm : Measurable c := hc_lsc.measurable
  have hfin : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  obtain ⟨φ, hcc, hφ⟩ := exists_isMaximalKantorovichPotential
    (radonSpace_of_polishSpace) (radonSpace_of_polishSpace) hc_lsc hfin h613 h614 hfin_cost
  set ψ : E → EReal := cTransform c φ
  have hφ_eq : φ = cTransform' c ψ := (cConcave_iff.mp hcc).symm
  -- Find `R ≥ 0` with `supp ν ⊆ closedBall 0 R`.
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  -- Restrict `ψ` to `closedBall 0 R`: `ψ_R(y) = ψ(y)` on `closedBall 0 R` and `⊥` outside.
  let ψR : E → EReal := fun y ↦ if y ∈ closedBall (0 : E) R then ψ y else ⊥
  -- Reference points `x₀` (finite `φ`) and `z₀ ∈ supp ν ⊆ closedBall 0 R` (finite `ψ`).
  obtain ⟨x₀, hx₀bot, hx₀top⟩ := hφ.ae_ne.exists
  have hν_supp_ae : ∀ᵐ y ∂(ν : Measure E), y ∈ (ν : Measure E).support :=
    Measure.support_mem_ae (μ := (ν : Measure E))
  have hz₀_ae : ∀ᵐ y ∂(ν : Measure E), y ∈ (ν : Measure E).support ∧ ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ :=
    hν_supp_ae.and hφ.ae_ne_cTransform
  obtain ⟨z₀, hz₀supp, hz₀bot, hz₀top⟩ := hz₀_ae.exists
  have hz₀R : z₀ ∈ closedBall (0 : E) R := hR hz₀supp
  -- Uniform upper bound on `ψ` on `closedBall 0 R`.
  have hcomp : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    (hcont_h.comp (continuous_const.sub continuous_id)).continuousOn
  have hM : ∀ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ → ψ z ≠ ⊤ → (ψ z).toReal ≤ M₀ - (φ x₀).toReal := by
    intro z hz hzbot hztop
    have h1 := toReal_add_toReal_cTransform_le hfin hx₀bot hx₀top hzbot hztop
    have h2 : h (x₀ - z) ≤ M₀ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ z hz)
    have h3 : (c (x₀, z)).toReal = h (x₀ - z) := ENNReal.toReal_ofReal (hh0 _)
    linarith
  set φ₀ : E → ℝ := cTruncPotential h ψ R
  have hloc : ∀ r : ℝ, ∃ K : ℝ≥0, LipschitzOnWith K φ₀ (closedBall (0 : E) r) :=
    lipschitzOnWith_cTruncPotential hh.convexOn hh0 hM hz₀R hz₀bot hz₀top
  have hdiff : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ φ₀ x :=
    ae_differentiableAt_of_locally_lipschitzOnWith hloc
  -- Show `(φ₀ x : EReal) = cTransform' c ψR x` everywhere, hence `CConcave`.
  have hφ₀_cT : (fun x ↦ (φ₀ x : EReal)) = cTransform' c ψR := by
    funext x
    apply le_antisymm
    · refine le_cTransform'_iff.mpr fun y ↦ ?_
      by_cases hy : y ∈ closedBall (0 : E) R
      · simp only [ψR, ite_eq_left hy]
        by_cases hybot : ψ y = ⊥
        · rw [hybot, EReal.add_bot]; exact bot_le
        have hytop : ψ y ≠ ⊤ := by
          intro htop'
          have h1 : φ x₀ + ψ y ≤ c (x₀, y) := add_cTransform_le c φ x₀ y
          rw [htop', ← EReal.coe_toReal hx₀top hx₀bot, EReal.coe_add_top,
            EReal.coe_ennreal_ofReal, max_eq_left (hh0 _)] at h1
          exact not_le.mpr (EReal.coe_lt_top _) h1
        have hbd := cTruncPotential_bddBelow hh0 hM x
        have hle : φ₀ x ≤ h (x - y) - (ψ y).toReal := csInf_le hbd ⟨y, hy, hybot, hytop, rfl⟩
        rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_add, EReal.coe_ennreal_ofReal,
          max_eq_left (hh0 _), EReal.coe_le_coe_iff]
        linarith
      · simp only [ψR, ite_eq_right hy, EReal.add_bot]; exact bot_le
    · have hne := cTruncPotential_nonempty (h := h) hz₀R hz₀bot hz₀top x
      have hct_le : ∀ t ∈ {t : ℝ | ∃ z ∈ closedBall (0 : E) R, ψ z ≠ ⊥ ∧ ψ z ≠ ⊤ ∧
          t = h (x - z) - (ψ z).toReal}, cTransform' c ψR x ≤ (t : EReal) := by
        rintro t ⟨z, hz, hzbot, hztop, rfl⟩
        have h1 := cTransform'_add_le c ψR x z
        simp only [ψR, ite_eq_left hz] at h1
        rw [EReal.coe_ennreal_ofReal, max_eq_left (hh0 _)] at h1
        by_cases hct_bot : cTransform' c ψR x = ⊥
        · rw [hct_bot]; exact bot_le
        have hct_top : cTransform' c ψR x ≠ ⊤ := by
          intro htop'
          rw [htop', ← EReal.coe_toReal hztop hzbot, EReal.top_add_coe] at h1
          exact not_le.mpr (EReal.coe_lt_top _) h1
        rw [← EReal.coe_toReal hct_top hct_bot, ← EReal.coe_toReal hztop hzbot, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h1
        rw [← EReal.coe_toReal hct_top hct_bot, EReal.coe_le_coe_iff]
        linarith
      by_cases hct_bot : cTransform' c ψR x = ⊥
      · rw [hct_bot]; exact bot_le
      have hct_top : cTransform' c ψR x ≠ ⊤ := by
        obtain ⟨t, ht⟩ := hne
        exact ne_top_of_le_ne_top (EReal.coe_ne_top t) (hct_le t ht)
      rw [← EReal.coe_toReal hct_top hct_bot, EReal.coe_le_coe_iff]
      refine le_csInf hne fun t ht ↦ ?_
      have h1 := hct_le t ht
      rwa [← EReal.coe_toReal hct_top hct_bot, EReal.coe_le_coe_iff] at h1
  have hcc₀ : CConcave c (fun x ↦ (φ₀ x : EReal)) := ⟨ψR, hφ₀_cT⟩
  -- Compare `φ₀` with `φ`: `φ ≤ φ₀` everywhere, and `φ₀ = φ` `μ`-a.e., hence `φ₀^c = φ^c` `ν`-a.e.
  have hφ_le_φ₀ : ∀ x, φ x ≤ (φ₀ x : EReal) :=
    fun x ↦ le_cTruncPotential_of_eq_cTransform' hh0 hφ_eq hz₀R hz₀bot hz₀top x
  obtain ⟨γ₀, hγ₀⟩ := exists_mem_optimalPlans
    (radonSpace_of_polishSpace) (radonSpace_of_polishSpace) hc_lsc μ ν
  have hφ₀_ae_eq : ∀ᵐ x ∂(μ : Measure E), φ x = (φ₀ x : EReal) := by
    have h617 := hφ.ae_add_cTransform_eq hcm hfin hγ₀
    have hsnd_γ₀ : (γ₀ : Measure (E × E)).map Prod.snd = (ν : Measure E) := hγ₀.1.2
    have hsupp_γ₀ : ∀ᵐ z ∂(γ₀ : Measure (E × E)), z.2 ∈ (ν : Measure E).support :=
      ae_of_ae_map measurable_snd.aemeasurable (hsnd_γ₀.symm ▸ hν_supp_ae)
    have hfa : ∀ᵐ z ∂(γ₀ : Measure (E × E)),
        (φ z.1 ≠ ⊥ ∧ φ z.1 ≠ ⊤) ∧ (ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤) ∧ z.2 ∈ (ν : Measure E).support :=
      (ae_of_ae_map measurable_fst.aemeasurable (hγ₀.1.1 ▸ hφ.ae_ne)).and
        ((ae_of_ae_map measurable_snd.aemeasurable (hγ₀.1.2 ▸ hφ.ae_ne_cTransform)).and hsupp_γ₀)
    have hcont_φ₀ : Continuous φ₀ := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨K, hK⟩ := hloc (‖x‖ + 1)
      exact hK.continuousOn.continuousAt
        (closedBall_mem_nhds_of_mem (by simp [mem_ball, dist_zero_right]))
    have hSmeas : MeasurableSet {x : E | φ x = (φ₀ x : EReal)} :=
      measurableSet_eq_fun hφ.measurable (EReal.continuous_coe_iff.mpr hcont_φ₀).measurable
    rw [← hγ₀.1.1]
    refine (ae_map_iff measurable_fst.aemeasurable hSmeas).mpr ?_
    filter_upwards [h617, hfa] with z hz ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hysupp⟩
    exact eq_cTruncPotential_of_add_eq hh0 hφ_eq hM (hR hysupp) hx1 hx2 hy1 hy2 hz
  -- For `y ∈ closedBall 0 R`, `cTransform c φ₀ y = ψ y`!
  have hψ₀_eq : ∀ y ∈ closedBall (0 : E) R, cTransform c (fun x ↦ (φ₀ x : EReal)) y = ψ y := by
    intro y hy
    apply le_antisymm
    · exact cTransform_antitone c hφ_le_φ₀ y
    · rw [hφ₀_cT]
      have h1 := le_cTransform_cTransform' c ψR y
      have hψRy : ψR y = ψ y := ite_eq_left hy
      rwa [hψRy] at h1
  have hψ₀_ae : ∀ᵐ y ∂(ν : Measure E), cTransform c (fun x ↦ (φ₀ x : EReal)) y = ψ y := by
    filter_upwards [hν_supp_ae] with y hy
    exact hψ₀_eq y (hR hy)
  have hcont_φ₀ : Continuous φ₀ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨K, hK⟩ := hloc (‖x‖ + 1)
    exact hK.continuousOn.continuousAt
      (closedBall_mem_nhds_of_mem (by simp [mem_ball, dist_zero_right]))
  have hφ₀_max : IsMaximalKantorovichPotential c μ ν (fun x ↦ (φ₀ x : EReal)) := by
    refine
      { measurable := (EReal.continuous_coe_iff.mpr hcont_φ₀).measurable
        ae_ne := Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
        ae_ne_cTransform := by
          filter_upwards [hψ₀_ae, hφ.ae_ne_cTransform] with y hy1 hy2
          rwa [hy1]
        integrable := hφ.integrable.congr (hφ₀_ae_eq.mono fun x hx ↦ by dsimp only; rw [hx])
        integrable_cTransform :=
          hφ.integrable_cTransform.congr (hψ₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
        cost_ne_top := hφ.cost_ne_top
        integral_eq := by
          have hi1 : ∫ x, ((φ₀ x : EReal)).toReal ∂(μ : Measure E) =
              ∫ x, (φ x).toReal ∂(μ : Measure E) :=
            integral_congr_ae (hφ₀_ae_eq.mono fun x hx ↦ by dsimp only; rw [hx])
          have hi2 : ∫ y, (cTransform c (fun x ↦ (φ₀ x : EReal)) y).toReal ∂(ν : Measure E) =
              ∫ y, (ψ y).toReal ∂(ν : Measure E) :=
            integral_congr_ae (hψ₀_ae.mono fun y hy ↦ by dsimp only; rw [hy])
          rw [hi1, hi2]
          exact hφ.integral_eq }
  refine ⟨φ₀, hloc, hcc₀, hφ₀_max, hdiff, fun γ hγ ↦ ?_⟩
  have hres := ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential
    hh hh0 hreg hcc₀ hφ₀_max
  have hac : (μ : Measure E) ≪ volume :=
    isRegularMeasure_iff_absolutelyContinuous_volume.mp hreg
  have hfst_γ : (γ : Measure (E × E)).map Prod.fst = (μ : Measure E) := hγ.1.1
  have hdiff_γ : ∀ᵐ z ∂(γ : Measure (E × E)), DifferentiableAt ℝ φ₀ z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst_γ.symm ▸ hac.ae_le hdiff)
  filter_upwards [hres.2 γ hγ, hdiff_γ] with z hz hdz
  have hgrad : approxGrad (volume : Measure E) (fun w ↦ ((φ₀ w : EReal)).toReal) z.1 =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ₀ z.1) := by
    have hfun : (fun w ↦ ((φ₀ w : EReal)).toReal) = φ₀ := by funext w; simp
    rw [hfun]
    exact (HasFDerivAt.hasApproxFDerivAt (μ := volume) hdz.hasFDerivAt).approxGrad_eq
  rwa [hgrad] at hz

end OptimalTransportMap

end GradientFlows
