module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch7.Geodesics
public import MetricGeometry.CBB0

/-!
# AGS §7.3: the curvature of `P_2(X)`

`X` is a real inner product space; from Proposition 7.3.1 on, complete and separable.

* `norm_interpMap_sub_sq`: the Hilbertian identity behind (7.3.4).
* `wassersteinPow_two_toReal_le`, `wassersteinPow_two_toReal_eq`: `W_2²(μ, ν) ≤ ∫ |f − g|² dm` for any
  `m` with `f_# m = μ`, `g_# m = ν`, with equality when `(f, g)_# m` is optimal; this is (7.3.3).
* `integral_norm_interpMap_sub_sq`, `hasDerivAt_integral_norm_interpMap_sub_sq`,
  `derivFormula_eq_right`, `derivFormula_eq_left`: (7.3.4)–(7.3.7) for `W_μ`.
* `exists_plan_lift`: Proposition 7.3.1, existence (7.3.8); `plan_lift_unique`, uniqueness for optimal
  `μ¹²` (through `map_interpPlanRight_mem_optimalPlans` and Lemma 7.2.1);
  `wassersteinPow_two_interp_eq_of_lift`, (7.3.9).
* `le_wassersteinPow_two_interp`: Theorem 7.3.2, (7.3.11); `le_wassersteinPow_two_interp_of_optimal`,
  (7.3.12); `concaveOn_wassersteinPow_two_interp`, the concavity statement.
* Corollary 7.3.4: `rightDeriv_le_le_leftDeriv_of_lift`, `eq_of_hasDerivAt_of_lift`, and (7.3.13)
  `countable_rightDeriv_ne_leftDeriv_wassersteinPow_two_interp`.
* Definition 7.3.5 `optimalLifts`; Proposition 7.3.6: `hasDerivWithinAt_wassersteinPow_two_interp_zero`
  (7.3.16), `sub_sub_eq_neg_two_integral_inner`, `exists_isMinOn_optimalLifts` (7.3.15) and
  `exists_hasDerivWithinAt_wassersteinPow_two_interp_zero` (7.3.17).
* `Wasserstein.cbb0`: `P_2(X)` has nonnegative curvature in Alexandrov's sense, as the four-point
  condition `MetricGeometry.CBB0`. The proof glues the optimal plans from one measure to three others
  (Lemma 5.3.2) and uses that the comparison form is a square in `X`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows


/-! ### Hilbertian identities -/

section Identities

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- `‖(1 − t) u + t v‖² = (1 − t)‖u‖² + t‖v‖² − t(1 − t)‖u − v‖²`. -/
theorem norm_smul_add_smul_sq (t : ℝ) (u v : X) :
    ‖(1 - t) • u + t • v‖ ^ 2 = (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [RCLike.conj_to_real]
  ring

/-- **The Hilbertian identity** (p. 161):
`|(1 − t)a + tb − c|² = (1 − t)|a − c|² + t|b − c|² − t(1 − t)|a − b|²`. -/
theorem norm_interpMap_sub_sq (t : ℝ) (z : X × X) (c : X) :
    ‖interpMap t z - c‖ ^ 2 =
      (1 - t) * ‖z.1 - c‖ ^ 2 + t * ‖z.2 - c‖ ^ 2 - t * (1 - t) * ‖z.1 - z.2‖ ^ 2 := by
  have h : interpMap t z - c = (1 - t) • (z.1 - c) + t • (z.2 - c) := by
    simp only [interpMap]
    module
  rw [h, norm_smul_add_smul_sq, sub_sub_sub_cancel_right]

/-- Interpolating, with parameter `s`, between the interpolations at `t₁` and `t₂` is the
interpolation at `(1 − s) t₁ + s t₂`. -/
theorem interpMap_interpMap (s t₁ t₂ : ℝ) (z : X × X) :
    interpMap s (interpMap t₁ z, interpMap t₂ z) = interpMap ((1 - s) * t₁ + s * t₂) z := by
  simp only [interpMap, smul_add, smul_smul]
  module

theorem norm_interpMap_sq_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : X × X) :
    ‖interpMap t z‖ ^ 2 ≤ 2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 := by
  have h : ‖interpMap t z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have h2 : ‖interpMap t z‖ ^ 2 ≤ (‖z.1‖ + ‖z.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]

omit [InnerProductSpace ℝ X] in
theorem norm_sub_sq_le (u v : X) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h2 : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

end Identities

/-! ### Second moments and `W_2` as an integral -/

section Moments

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]

omit [InnerProductSpace ℝ X] [SecondCountableTopology X] in
theorem integrable_norm_sq_of_hasFiniteMoment {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment 2 μ) : Integrable (fun x ↦ ‖x‖ ^ 2) μ := by
  have h := lintegral_edist_rpow_lt_top (by norm_num : (1 : ℝ) ≤ 2) hμ 0
  refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ by positivity)]
  convert h using 2
  funext x
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), dist_zero_right,
    Real.rpow_two]

omit [InnerProductSpace ℝ X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem edist_rpow_two (x y : X) : edist x y ^ (2 : ℝ) = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), dist_eq_norm,
    Real.rpow_two]

variable {Ω : Type*} [MeasurableSpace Ω]

omit [InnerProductSpace ℝ X] [BorelSpace X] [SecondCountableTopology X] in
theorem integrable_norm_sq_comp {m : Measure Ω} {μ : Measure X} {f : Ω → X} (hf : Measurable f)
    (hfm : m.map f = μ) (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) m := by
  rw [← hfm] at hμ
  exact hμ.comp_measurable hf

omit [InnerProductSpace ℝ X] in
theorem integrable_norm_sub_sq {m : Measure Ω} {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) m) (hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) m) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) m :=
  ((hf2.const_mul 2).add (hg2.const_mul 2)).mono'
    ((continuous_norm.pow 2).measurable.comp (hf.sub hg)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact norm_sub_sq_le _ _)

omit [InnerProductSpace ℝ X] in
/-- The `d²`-cost of the plan `(f, g)_# m` is `∫ ‖f − g‖² dm`. -/
theorem planCost_map_eq_ofReal_integral {m : ProbabilityMeasure Ω} {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g)
    (hfg : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) (m : Measure Ω)) :
    planCost (distPowCost 2) (m.map fun ω ↦ (f ω, g ω)) =
      ENNReal.ofReal (∫ ω, ‖f ω - g ω‖ ^ 2 ∂(m : Measure Ω)) := by
  rw [planCost, ProbabilityMeasure.toMeasure_map, lintegral_map (measurable_distPowCost 2)
    (hf.prodMk hg), ofReal_integral_eq_lintegral_ofReal hfg
    (Eventually.of_forall fun ω ↦ by positivity)]
  simp only [distPowCost, edist_rpow_two]

omit [InnerProductSpace ℝ X] in
/-- `W_2²(μ, ν) ≤ ∫ ‖f − g‖² dm` whenever `f_# m = μ` and `g_# m = ν`. -/
theorem wassersteinPow_two_toReal_le {m : ProbabilityMeasure Ω} {μ ν : ProbabilityMeasure X}
    {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (hfm : (m : Measure Ω).map f = μ) (hgm : (m : Measure Ω).map g = ν)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν : Integrable (fun x ↦ ‖x‖ ^ 2) (ν : Measure X)) :
    (wassersteinPow 2 μ ν).toReal ≤ ∫ ω, ‖f ω - g ω‖ ^ 2 ∂(m : Measure Ω) := by
  have hfg := integrable_norm_sub_sq hf hg (integrable_norm_sq_comp hf hfm hμ)
    (integrable_norm_sq_comp hg hgm hν)
  have hγ : (m.map fun ω ↦ (f ω, g ω)) ∈ transportPlans μ ν :=
    ⟨by rw [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hf hg, hfm],
      by rw [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hf hg, hgm]⟩
  have h := kantorovichCost_le_planCost (c := distPowCost 2) hγ
  rw [planCost_map_eq_ofReal_integral hf hg hfg] at h
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun ω ↦ by positivity) h

omit [InnerProductSpace ℝ X] in
/-- If the plan `(f, g)_# m` is optimal, `W_2²(μ, ν) = ∫ ‖f − g‖² dm`. -/
theorem wassersteinPow_two_toReal_eq {m : ProbabilityMeasure Ω} {μ ν : ProbabilityMeasure X}
    {f g : Ω → X} (hf : Measurable f) (hg : Measurable g)
    (hopt : (m.map fun ω ↦ (f ω, g ω)) ∈ optimalPlans (distPowCost 2) μ ν)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν : Integrable (fun x ↦ ‖x‖ ^ 2) (ν : Measure X)) :
    (wassersteinPow 2 μ ν).toReal = ∫ ω, ‖f ω - g ω‖ ^ 2 ∂(m : Measure Ω) := by
  have hfm : (m : Measure Ω).map f = μ := by
    have := hopt.1.1
    rwa [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hf hg] at this
  have hgm : (m : Measure Ω).map g = ν := by
    have := hopt.1.2
    rwa [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hf hg] at this
  have hfg := integrable_norm_sub_sq hf hg (integrable_norm_sq_comp hf hfm hμ)
    (integrable_norm_sq_comp hg hgm hν)
  rw [wassersteinPow, ← hopt.2, planCost_map_eq_ofReal_integral hf hg hfg,
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ by positivity)]

end Moments

/-! ### (7.3.2)–(7.3.7): `W_μ` along a 3-plan -/

section PlanIdentities

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] {ρ : Measure ((X × X) × X)}

/-- **(7.3.4)**: for a 3-plan `μ` with finite second moments,
`W_μ²(μ_t^{1→2}, μ³) = (1 − t) W_μ²(μ¹, μ³) + t W_μ²(μ², μ³) − t(1 − t) W_μ²(μ¹, μ²)`, where
`W_μ²(μ_t^{i→j}, μᵏ) = ∫ |(1 − t) xᵢ + t xⱼ − xₖ|² dμ` (7.3.2). -/
theorem integral_norm_interpMap_sub_sq (hw1 : Integrable (fun w : (X × X) × X ↦ ‖w.1.1‖ ^ 2) ρ)
    (hw2 : Integrable (fun w : (X × X) × X ↦ ‖w.1.2‖ ^ 2) ρ)
    (hw3 : Integrable (fun w : (X × X) × X ↦ ‖w.2‖ ^ 2) ρ) (t : ℝ) :
    ∫ w, ‖interpMap t w.1 - w.2‖ ^ 2 ∂ρ =
      (1 - t) * ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ + t * ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ -
        t * (1 - t) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ := by
  have i13 := integrable_norm_sub_sq measurable_fst.fst measurable_snd hw1 hw3
  have i23 := integrable_norm_sub_sq measurable_fst.snd measurable_snd hw2 hw3
  have i12 := integrable_norm_sub_sq measurable_fst.fst measurable_fst.snd hw1 hw2
  simp_rw [norm_interpMap_sub_sq]
  rw [integral_sub (f := fun w : (X × X) × X ↦ (1 - t) * ‖w.1.1 - w.2‖ ^ 2 + t * ‖w.1.2 - w.2‖ ^ 2)
    ((i13.const_mul _).add (i23.const_mul _)) (i12.const_mul _),
    integral_add (i13.const_mul _) (i23.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- **(7.3.5)**: `d/dt W_μ²(μ_t^{1→2}, μ³) = W_μ²(μ², μ³) − W_μ²(μ¹, μ³) + (2t − 1) W_μ²(μ¹, μ²)`. -/
theorem hasDerivAt_integral_norm_interpMap_sub_sq
    (hw1 : Integrable (fun w : (X × X) × X ↦ ‖w.1.1‖ ^ 2) ρ)
    (hw2 : Integrable (fun w : (X × X) × X ↦ ‖w.1.2‖ ^ 2) ρ)
    (hw3 : Integrable (fun w : (X × X) × X ↦ ‖w.2‖ ^ 2) ρ) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂ρ)
      (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ - ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ) t := by
  set A := ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ
  set B := ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ
  set C := ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ
  have hf : (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂ρ) = fun s ↦ A + s * (B - A - C) + s ^ 2 * C := by
    funext s
    rw [integral_norm_interpMap_sub_sq hw1 hw2 hw3 s]
    ring
  rw [hf]
  have h := (((hasDerivAt_id' t).mul_const (B - A - C)).const_add A).add
    ((hasDerivAt_pow 2 t).mul_const C)
  convert h using 1
  norm_num
  ring

omit [BorelSpace X] [SecondCountableTopology X] in
/-- `W_μ²(μ_t^{1→2}, μ²) = (1 − t)² W_μ²(μ¹, μ²)`. -/
theorem integral_norm_interpMap_sub_snd_sq (t : ℝ) :
    ∫ w, ‖interpMap t w.1 - w.1.2‖ ^ 2 ∂ρ = (1 - t) ^ 2 * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ := by
  rw [← integral_const_mul]
  congr 1
  funext w
  have h := interpMap_sub_interpMap 1 t w.1
  rw [interpMap_one] at h
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev]
  ring

omit [BorelSpace X] [SecondCountableTopology X] in
/-- `W_μ²(μ_t^{1→2}, μ¹) = t² W_μ²(μ¹, μ²)`. -/
theorem integral_norm_interpMap_sub_fst_sq (t : ℝ) :
    ∫ w, ‖interpMap t w.1 - w.1.1‖ ^ 2 ∂ρ = t ^ 2 * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ := by
  rw [← integral_const_mul]
  congr 1
  funext w
  have h := interpMap_sub_interpMap 0 t w.1
  rw [interpMap_zero] at h
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev, sub_zero]

/-- **(7.3.6)**: for `t ≠ 1`, the derivative (7.3.5) equals
`(W_μ²(μ², μ³) − W_μ²(μ_t^{1→2}, μ²) − W_μ²(μ_t^{1→2}, μ³)) / (1 − t)`. -/
theorem derivFormula_eq_right (hw1 : Integrable (fun w : (X × X) × X ↦ ‖w.1.1‖ ^ 2) ρ)
    (hw2 : Integrable (fun w : (X × X) × X ↦ ‖w.1.2‖ ^ 2) ρ)
    (hw3 : Integrable (fun w : (X × X) × X ↦ ‖w.2‖ ^ 2) ρ) {t : ℝ} (ht : t ≠ 1) :
    ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ - ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ =
      (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ - ∫ w, ‖interpMap t w.1 - w.1.2‖ ^ 2 ∂ρ -
        ∫ w, ‖interpMap t w.1 - w.2‖ ^ 2 ∂ρ) / (1 - t) := by
  rw [integral_norm_interpMap_sub_snd_sq, integral_norm_interpMap_sub_sq hw1 hw2 hw3,
    eq_div_iff (sub_ne_zero.2 (Ne.symm ht))]
  ring

/-- **(7.3.7)**: for `t ≠ 0`, the derivative (7.3.5) equals
`(W_μ²(μ_t^{1→2}, μ¹) + W_μ²(μ_t^{1→2}, μ³) − W_μ²(μ¹, μ³)) / t`. -/
theorem derivFormula_eq_left (hw1 : Integrable (fun w : (X × X) × X ↦ ‖w.1.1‖ ^ 2) ρ)
    (hw2 : Integrable (fun w : (X × X) × X ↦ ‖w.1.2‖ ^ 2) ρ)
    (hw3 : Integrable (fun w : (X × X) × X ↦ ‖w.2‖ ^ 2) ρ) {t : ℝ} (ht : t ≠ 0) :
    ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂ρ - ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂ρ =
      (∫ w, ‖interpMap t w.1 - w.1.1‖ ^ 2 ∂ρ + ∫ w, ‖interpMap t w.1 - w.2‖ ^ 2 ∂ρ -
        ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂ρ) / t := by
  rw [integral_norm_interpMap_sub_fst_sq, integral_norm_interpMap_sub_sq hw1 hw2 hw3,
    eq_div_iff ht]
  ring

end PlanIdentities

/-! ### One-sided derivatives of convex functions -/

/-- A convex function on `S ⊆ ℝ` has equal one-sided derivatives at every point of `interior S` outside
a countable set: between the two derivatives at a bad point lies a rational, and these rationals
increase strictly with the point. -/
theorem countable_leftDeriv_ne_rightDeriv_of_convexOn {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) :
    {x ∈ interior S | derivWithin f (Iio x) x ≠ derivWithin f (Ioi x) x}.Countable := by
  set N := {x ∈ interior S | derivWithin f (Iio x) x ≠ derivWithin f (Ioi x) x}
  have hlt : ∀ x ∈ N, derivWithin f (Iio x) x < derivWithin f (Ioi x) x := fun x hx ↦
    lt_of_le_of_ne (hf.leftDeriv_le_rightDeriv_of_mem_interior hx.1) hx.2
  choose q hq using fun x : N ↦ exists_rat_btwn (hlt x x.2)
  have hmono : StrictMono q := by
    intro x y hxy
    have hxy' : (x : ℝ) < y := hxy
    have h3 : derivWithin f (Ioi (x : ℝ)) x ≤ derivWithin f (Iio (y : ℝ)) y :=
      (hf.rightDeriv_le_slope_of_mem_interior x.2.1 (interior_subset y.2.1) hxy').trans
        (hf.slope_le_leftDeriv_of_mem_interior (interior_subset x.2.1) y.2.1 hxy')
    exact_mod_cast ((hq x).2.trans_le h3).trans (hq y).1
  have : Countable N := hmono.injective.countable
  exact Set.countable_coe_iff.1 this

/-! ### Proposition 7.3.1 and Theorem 7.3.2 -/

section Curvature

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Proposition 7.3.1, existence**: given a plan `γ` and a plan `β` from `μ_t = (π_t)_# γ`, there is a
3-plan `ρ` with `(π¹²)_# ρ = γ` and `(π_t^{1→2}, π³)_# ρ = β` (7.3.8). Any `t ∈ ℝ` is allowed: the
plan is glued along the graph of `π_t` (Lemma 5.3.2), so `Σ_t` need not be inverted. -/
theorem exists_plan_lift (γ : ProbabilityMeasure (X × X)) (t : ℝ) (β : ProbabilityMeasure (X × X))
    (hβ : (β : Measure (X × X)).map Prod.fst = (interpMeasure γ t : Measure X)) :
    ∃ ρ : ProbabilityMeasure ((X × X) × X), (ρ : Measure ((X × X) × X)).map Prod.fst = γ ∧
      (ρ : Measure ((X × X) × X)).map (fun w ↦ (interpMap t w.1, w.2)) = β := by
  have hXX : RadonSpace (X × X) := radonSpace_of_polishSpace
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hi := measurable_interpMap (X := X) t
  set α : ProbabilityMeasure ((X × X) × X) := γ.map (fun z ↦ (z, interpMap t z)) with hα_def
  have hαfst : (α : Measure ((X × X) × X)).map Prod.fst = γ := by
    rw [hα_def, ProbabilityMeasure.toMeasure_map]
    exact (Measure.fst_map_prodMk (measurable_id' : Measurable fun z : X × X ↦ z) hi).trans
      Measure.map_id'
  have hαsnd : (α : Measure ((X × X) × X)).map Prod.snd = (interpMeasure γ t : Measure X) := by
    rw [hα_def, ProbabilityMeasure.toMeasure_map]
    exact Measure.snd_map_prodMk (measurable_id' : Measurable fun z : X × X ↦ z) hi
  have hm : α.toMeasure.snd = β.toMeasure.fst := hαsnd.trans hβ.symm
  have htα : IsTightMeasureSet {α.toMeasure.fst} := by
    rw [Measure.fst, hαfst]; exact hXX.isTight _
  have htβ : IsTightMeasureSet {β.toMeasure.snd} := hX.isTight _
  obtain ⟨ρ', hρ', -⟩ := exists_composition_gluing α β hm htα htβ
  have h1 : (ρ' : Measure (((X × X) × X) × X)).map Prod.fst = α := hρ'.1
  refine ⟨ρ'.map (fun w ↦ (w.1.1, w.2)), ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (by fun_prop)]
    change (ρ' : Measure (((X × X) × X) × X)).map (Prod.fst ∘ Prod.fst) = γ
    rw [← Measure.map_map measurable_fst measurable_fst, h1, hαfst]
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
    have hS : MeasurableSet {v : (X × X) × X | v.2 = interpMap t v.1} :=
      measurableSet_eq_fun measurable_snd (hi.comp measurable_fst)
    have hαae : ∀ᵐ v ∂(α : Measure ((X × X) × X)), v.2 = interpMap t v.1 := by
      rw [hα_def, ProbabilityMeasure.toMeasure_map, ae_map_iff (by fun_prop) hS]
      exact Eventually.of_forall fun z ↦ rfl
    rw [← h1] at hαae
    have hae := ae_of_ae_map measurable_fst.aemeasurable hαae
    rw [Measure.map_congr (g := fun w : ((X × X) × X) × X ↦ (w.1.2, w.2)) ?_]
    · exact hρ'.2
    · filter_upwards [hae] with w hw
      simp only [Function.comp_apply, hw]

omit [CompleteSpace X] in
/-- The interpolated measures of a plan between measures in `P_2(X)` are in `P_2(X)`. -/
theorem integrable_norm_sq_interpMeasure {μ₁ μ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Integrable (fun x ↦ ‖x‖ ^ 2) (interpMeasure γ t : Measure X) := by
  have hi := measurable_interpMap (X := X) t
  have hz1 := integrable_norm_sq_comp measurable_fst (hγ.1 : (γ : Measure (X × X)).map Prod.fst = μ₁) h₁
  have hz2 := integrable_norm_sq_comp measurable_snd (hγ.2 : (γ : Measure (X × X)).map Prod.snd = μ₂) h₂
  rw [interpMeasure, ProbabilityMeasure.toMeasure_map]
  refine (integrable_map_measure (g := fun x : X ↦ ‖x‖ ^ 2)
    (continuous_norm.pow 2).aestronglyMeasurable hi.aemeasurable).2 ?_
  refine ((hz1.const_mul 2).add (hz2.const_mul 2)).mono'
    ((continuous_norm.pow 2).measurable.comp hi).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
  exact norm_interpMap_sq_le t ht0 ht1 z

omit [CompleteSpace X] in
/-- The one-point marginals of a lift as in Proposition 7.3.1. -/
theorem lift_marginals {μ₁ μ₂ μ₃ : ProbabilityMeasure X} {γ : ProbabilityMeasure (X × X)}
    (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} {ρ : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρ3 : ((ρ.map fun w ↦ (interpMap t w.1, w.2) : ProbabilityMeasure (X × X)) :
      Measure (X × X)).map Prod.snd = μ₃) :
    (ρ : Measure ((X × X) × X)).map (fun w ↦ w.1.1) = μ₁ ∧
      (ρ : Measure ((X × X) × X)).map (fun w ↦ w.1.2) = μ₂ ∧
      (ρ : Measure ((X × X) × X)).map (fun w ↦ w.2) = μ₃ := by
  have hγ1 : (γ : Measure (X × X)).map Prod.fst = μ₁ := hγ.1
  have hγ2 : (γ : Measure (X × X)).map Prod.snd = μ₂ := hγ.2
  refine ⟨?_, ?_, ?_⟩
  · change (ρ : Measure ((X × X) × X)).map (Prod.fst ∘ Prod.fst) = μ₁
    rw [← Measure.map_map measurable_fst measurable_fst, hρ1, hγ1]
  · change (ρ : Measure ((X × X) × X)).map (Prod.snd ∘ Prod.fst) = μ₂
    rw [← Measure.map_map measurable_snd measurable_fst, hρ1, hγ2]
  · have hmeas : Measurable fun w : (X × X) × X ↦ (interpMap t w.1, w.2) :=
      ((measurable_interpMap t).comp measurable_fst).prodMk measurable_snd
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hmeas] at hρ3
    exact hρ3

omit [CompleteSpace X] in
/-- **Proposition 7.3.1, (7.3.9)**: if `μ_t ∈ Γ(μ¹², μ³)` satisfies (7.3.8) with an optimal plan
`μ_t³ ∈ Γ_o(μ_t^{1→2}, μ³)`, then
`W₂²(μ_t^{1→2}, μ³) = (1 − t) W_{μ_t}²(μ¹, μ³) + t W_{μ_t}²(μ², μ³) − t(1 − t) W_{μ_t}²(μ¹, μ²)`. -/
theorem wassersteinPow_two_interp_eq_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {ρ : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) :
    (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal =
      (1 - t) * ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
        t * ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        t * (1 - t) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) := by
  obtain ⟨hm1, hm2, hm3⟩ := lift_marginals hγ hρ1 hρopt.1.2
  rw [wassersteinPow_two_toReal_eq ((measurable_interpMap t).comp measurable_fst) measurable_snd
    hρopt (integrable_norm_sq_interpMeasure h₁ h₂ hγ ht0 ht1) h₃]
  exact integral_norm_interpMap_sub_sq (integrable_norm_sq_comp measurable_fst.fst hm1 h₁)
    (integrable_norm_sq_comp measurable_fst.snd hm2 h₂) (integrable_norm_sq_comp measurable_snd hm3 h₃) t

/-- **Theorem 7.3.2, (7.3.11)**: for `μ₁, μ₂, μ₃ ∈ P_2(X)`, a plan `γ ∈ Γ(μ₁, μ₂)` and `t ∈ [0, 1]`,
`W₂²(μ_t, μ₃) ≥ (1 − t) W₂²(μ₁, μ₃) + t W₂²(μ₂, μ₃) − t(1 − t) ∫ |x₁ − x₂|² dγ`. -/
theorem le_wassersteinPow_two_interp {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) :
    (1 - t) * (wassersteinPow 2 μ₁ μ₃).toReal + t * (wassersteinPow 2 μ₂ μ₃).toReal -
        t * (1 - t) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) ≤
      (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  obtain ⟨β, hβ⟩ := exists_mem_optimalPlans hX hX
    (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from continuous_distPowCost 2).lowerSemicontinuous
    (interpMeasure γ t) μ₃
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_plan_lift γ t β hβ.1.1
  have hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃ := by
    rw [show (ρ.map fun w ↦ (interpMap t w.1, w.2)) = β from Subtype.ext hρ2]; exact hβ
  obtain ⟨hm1, hm2, hm3⟩ := lift_marginals hγ hρ1 hρopt.1.2
  have h12 : ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) =
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) := by
    rw [← hρ1, integral_map (f := fun z : X × X ↦ ‖z.1 - z.2‖ ^ 2) measurable_fst.aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable]
  have hW13 := wassersteinPow_two_toReal_le (m := ρ) measurable_fst.fst measurable_snd hm1 hm3 h₁ h₃
  have hW23 := wassersteinPow_two_toReal_le (m := ρ) measurable_fst.snd measurable_snd hm2 hm3 h₂ h₃
  rw [wassersteinPow_two_interp_eq_of_lift h₁ h₂ h₃ hγ ht0 ht1 hρ1 hρopt, h12]
  have := mul_le_mul_of_nonneg_left hW13 (by linarith : 0 ≤ 1 - t)
  have := mul_le_mul_of_nonneg_left hW23 ht0
  linarith

/-- **Theorem 7.3.2, (7.3.12)**: along the interpolation of an optimal plan,
`W₂²(μ_t, μ₃) ≥ (1 − t) W₂²(μ₁, μ₃) + t W₂²(μ₂, μ₃) − t(1 − t) W₂²(μ₁, μ₂)`; `P_2(X)` is a
positively curved space in the sense of (7.3.1). -/
theorem le_wassersteinPow_two_interp_of_optimal {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ optimalPlans (distPowCost 2) μ₁ μ₂) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (wassersteinPow 2 μ₁ μ₃).toReal + t * (wassersteinPow 2 μ₂ μ₃).toReal -
        t * (1 - t) * (wassersteinPow 2 μ₁ μ₂).toReal ≤
      (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal := by
  have hid : (γ.map fun z : X × X ↦ (z.1, z.2)) = γ := Subtype.ext Measure.map_id'
  have h12 := wassersteinPow_two_toReal_eq (m := γ) measurable_fst measurable_snd
    (hid.symm ▸ hγ) h₁ h₂
  rw [h12]
  exact le_wassersteinPow_two_interp h₁ h₂ h₃ hγ.1 ht0 ht1

/-- **Theorem 7.3.2, concavity**: for `γ ∈ Γ(μ₁, μ₂)`, the map
`t ↦ W₂²(μ_t, μ₃) − t² ∫ |x₁ − x₂|² dγ` is concave on `[0, 1]`. -/
theorem concaveOn_wassersteinPow_two_interp {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) :
    ConcaveOn ℝ (Icc 0 1) fun t ↦ (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal -
      t ^ 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) := by
  refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) with hD_def
  have hi1 := measurable_interpMap (X := X) t₁
  have hi2 := measurable_interpMap (X := X) t₂
  set γ' : ProbabilityMeasure (X × X) := γ.map fun z ↦ (interpMap t₁ z, interpMap t₂ z)
    with hγ'_def
  have hγ' : γ' ∈ transportPlans (interpMeasure γ t₁) (interpMeasure γ t₂) :=
    ⟨by rw [hγ'_def, ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hi1 hi2]; rfl,
      by rw [hγ'_def, ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hi1 hi2]; rfl⟩
  have hI1 := integrable_norm_sq_interpMeasure h₁ h₂ hγ ht₁.1 ht₁.2
  have hI2 := integrable_norm_sq_interpMeasure h₁ h₂ hγ ht₂.1 ht₂.2
  have key := le_wassersteinPow_two_interp hI1 hI2 h₃ hγ' hb (by linarith)
  have hcomp : interpMeasure γ' b = interpMeasure γ (a * t₁ + b * t₂) := by
    refine Subtype.ext ?_
    change ((γ : Measure (X × X)).map fun z ↦ (interpMap t₁ z, interpMap t₂ z)).map (interpMap b) =
      (γ : Measure (X × X)).map (interpMap (a * t₁ + b * t₂))
    rw [Measure.map_map (measurable_interpMap b) (hi1.prodMk hi2)]
    congr 1
    funext z
    rw [Function.comp_apply, interpMap_interpMap, show 1 - b = a by linarith]
  have hpt : ∀ z : X × X,
      ‖interpMap t₁ z - interpMap t₂ z‖ ^ 2 = (t₂ - t₁) ^ 2 * ‖z.1 - z.2‖ ^ 2 := fun z ↦ by
    rw [interpMap_sub_interpMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev]
    ring
  have hD' : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ' : Measure (X × X)) = (t₂ - t₁) ^ 2 * D := by
    rw [hγ'_def, ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun z : X × X ↦ ‖z.1 - z.2‖ ^ 2) (hi1.prodMk hi2).aemeasurable
        ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable]
    simp_rw [hpt]
    rw [integral_const_mul]
  rw [hcomp, hD'] at key
  have ha' : a = 1 - b := by linarith
  subst ha'
  have e : (1 - b) * ((wassersteinPow 2 (interpMeasure γ t₁) μ₃).toReal - t₁ ^ 2 * D) +
      b * ((wassersteinPow 2 (interpMeasure γ t₂) μ₃).toReal - t₂ ^ 2 * D) =
      (1 - b) * (wassersteinPow 2 (interpMeasure γ t₁) μ₃).toReal +
        b * (wassersteinPow 2 (interpMeasure γ t₂) μ₃).toReal -
        b * (1 - b) * ((t₂ - t₁) ^ 2 * D) - ((1 - b) * t₁ + b * t₂) ^ 2 * D := by ring
  rw [e]
  linarith


omit [CompleteSpace X] in
/-- For a lift `μ_t` as in Proposition 7.3.1, `W₂²(μ_s^{1→2}, μ³) ≤ W_{μ_t}²(μ_s^{1→2}, μ³)` for every
`s ∈ [0, 1]`; equality holds at `s = t`. This is the comparison behind Corollary 7.3.4. -/
theorem wassersteinPow_two_interp_le_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρ3 : (ρ : Measure ((X × X) × X)).map (fun w ↦ w.2) = μ₃) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal ≤
      ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) := by
  have hmap : (ρ : Measure ((X × X) × X)).map (fun w ↦ interpMap s w.1) =
      (interpMeasure γ s : Measure X) := by
    change (ρ : Measure ((X × X) × X)).map (interpMap s ∘ Prod.fst) =
      (γ : Measure (X × X)).map (interpMap s)
    rw [← Measure.map_map (measurable_interpMap s) measurable_fst, hρ1]
  exact wassersteinPow_two_toReal_le ((measurable_interpMap s).comp measurable_fst) measurable_snd
    hmap hρ3 (integrable_norm_sq_interpMeasure h₁ h₂ hγ hs0 hs1) h₃

omit [CompleteSpace X] in
/-- The two facts on which Corollary 7.3.4 rests: `G - F ≥ 0` on `[0, 1]` and `= 0` at `t`, where
`F(s) = W₂²(μ_s, μ³)` and `G(s) = W_{μ_t}²(μ_s, μ³)`; and `G` has derivative (7.3.5) at `t`. -/
theorem lift_comparison {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {ρ : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) :
    (∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) -
      (∫ w, ‖interpMap t w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal)) ∧
    HasDerivAt (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)))
      (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X))) t := by
  obtain ⟨hm1, hm2, hm3⟩ := lift_marginals hγ hρ1 hρopt.1.2
  have hFt := wassersteinPow_two_toReal_eq ((measurable_interpMap t).comp measurable_fst)
    measurable_snd hρopt (integrable_norm_sq_interpMeasure h₁ h₂ hγ ht0 ht1) h₃
  refine ⟨fun s hs ↦ ?_, hasDerivAt_integral_norm_interpMap_sub_sq
    (integrable_norm_sq_comp measurable_fst.fst hm1 h₁)
    (integrable_norm_sq_comp measurable_fst.snd hm2 h₂) (integrable_norm_sq_comp measurable_snd hm3 h₃) t⟩
  have := wassersteinPow_two_interp_le_of_lift h₁ h₂ h₃ hγ hρ1 hm3 hs.1 hs.2
  have hFt' : (wassersteinPow 2 (interpMeasure γ t) μ₃).toReal =
      ∫ w, ‖interpMap t w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) := hFt
  rw [hFt']
  linarith

omit [CompleteSpace X] in
/-- **Corollary 7.3.4, right derivative**: for `t ∈ [0, 1)` and a lift `μ_t` as in Proposition 7.3.1, every
right derivative `d` of `s ↦ W₂²(μ_s^{1→2}, μ³)` at `t` satisfies
`d ≤ W_{μ_t}²(μ², μ³) − W_{μ_t}²(μ¹, μ³) + (2t − 1) W_{μ_t}²(μ¹, μ²)` (7.3.14). -/
theorem le_of_hasDerivWithinAt_Ioi_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) {ρ : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) {d : ℝ}
    (hd : HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) d (Ioi t) t) :
    d ≤ ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) := by
  obtain ⟨hnn, hG⟩ := lift_comparison h₁ h₂ h₃ hγ ht0 ht1.le hρ1 hρopt
  have hH := (hG.hasDerivWithinAt (s := Ioi t)).sub hd
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (s := Ioi t) (by simp)] at hH
  have hpos : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2
      ∂(ρ : Measure ((X × X) × X)) - (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) t s := by
    filter_upwards [Ioo_mem_nhdsGT ht1] with s hs
    rw [slope_def_field]
    exact div_nonneg (hnn s ⟨by linarith [hs.1], hs.2.le⟩) (by linarith [hs.1])
  have := ge_of_tendsto hH hpos
  linarith

omit [CompleteSpace X] in
/-- **Corollary 7.3.4, left derivative**: for `t ∈ (0, 1]`, every left derivative `d` of
`s ↦ W₂²(μ_s^{1→2}, μ³)` at `t` satisfies
`W_{μ_t}²(μ², μ³) − W_{μ_t}²(μ¹, μ³) + (2t − 1) W_{μ_t}²(μ¹, μ²) ≤ d` (7.3.14). -/
theorem ge_of_hasDerivWithinAt_Iio_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1) {ρ : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) {d : ℝ}
    (hd : HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) d (Iio t) t) :
    ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) ≤ d := by
  obtain ⟨hnn, hG⟩ := lift_comparison h₁ h₂ h₃ hγ ht0.le ht1 hρ1 hρopt
  have hH := (hG.hasDerivWithinAt (s := Iio t)).sub hd
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (s := Iio t) (by simp)] at hH
  have hneg : ∀ᶠ s in 𝓝[<] t, slope (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2
      ∂(ρ : Measure ((X × X) × X)) - (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) t s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (hnn s ⟨hs.1.le, by linarith [hs.2]⟩) (by linarith [hs.2])
  have := le_of_tendsto hH hneg
  linarith

/-- **Corollary 7.3.4**: for `t ∈ (0, 1)`, the one-sided derivatives of `s ↦ W₂²(μ_s^{1→2}, μ³)` exist
(by the concavity in Theorem 7.3.2), and for every lift `μ_t` as in Proposition 7.3.1
`d⁺/dt W₂² ≤ W_{μ_t}²(μ², μ³) − W_{μ_t}²(μ¹, μ³) + (2t − 1) W_{μ_t}²(μ¹, μ²) ≤ d⁻/dt W₂²` (7.3.14).
The other two expressions in (7.3.14) are `derivFormula_eq_right` and `derivFormula_eq_left`. -/
theorem rightDeriv_le_le_leftDeriv_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) :
    HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal)
        (derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Ioi t) t) (Ioi t) t ∧
      HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal)
        (derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Iio t) t) (Iio t) t ∧
      derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Ioi t) t ≤
        ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
          ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
          (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) ∧
      ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
          ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
          (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) ≤
        derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Iio t) t := by
  set F := fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal with hF_def
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X))
  have hconv := (concaveOn_wassersteinPow_two_interp h₁ h₂ h₃ hγ (μ₃ := μ₃)).neg
  have hint : t ∈ interior (Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  have hsq := (hasDerivAt_pow 2 t).mul_const D
  have key : ∀ y, F y = -((-(fun s ↦ F s - s ^ 2 * D)) y) + y ^ 2 * D := fun y ↦ by
    simp only [Pi.neg_apply, neg_neg]; ring
  have hR := ((hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint).neg.add
    hsq.hasDerivWithinAt).congr (fun y _ ↦ key y) (key t)
  have hL := ((hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hint).neg.add
    hsq.hasDerivWithinAt).congr (fun y _ ↦ key y) (key t)
  have hR' := hR.differentiableWithinAt.hasDerivWithinAt
  have hL' := hL.differentiableWithinAt.hasDerivWithinAt
  exact ⟨hR', hL', le_of_hasDerivWithinAt_Ioi_of_lift h₁ h₂ h₃ hγ ht.1.le ht.2 hρ1 hρopt hR',
    ge_of_hasDerivWithinAt_Iio_of_lift h₁ h₂ h₃ hγ ht.1 ht.2.le hρ1 hρopt hL'⟩

omit [CompleteSpace X] in
/-- **Corollary 7.3.4, equality case**: where `s ↦ W₂²(μ_s^{1→2}, μ³)` is differentiable at `t ∈ (0, 1)`,
its derivative is `W_{μ_t}²(μ², μ³) − W_{μ_t}²(μ¹, μ³) + (2t − 1) W_{μ_t}²(μ¹, μ²)` for every lift `μ_t`. -/
theorem eq_of_hasDerivAt_of_lift {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρopt : (ρ.map fun w ↦ (interpMap t w.1, w.2)) ∈
      optimalPlans (distPowCost 2) (interpMeasure γ t) μ₃) {d : ℝ}
    (hd : HasDerivAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) d t) :
    d = ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) +
        (2 * t - 1) * ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) :=
  le_antisymm (le_of_hasDerivWithinAt_Ioi_of_lift h₁ h₂ h₃ hγ ht.1.le ht.2 hρ1 hρopt hd.hasDerivWithinAt)
    (ge_of_hasDerivWithinAt_Iio_of_lift h₁ h₂ h₃ hγ ht.1 ht.2.le hρ1 hρopt hd.hasDerivWithinAt)


/-- **(7.3.13)**: the one-sided derivatives of `s ↦ W₂²(μ_s^{1→2}, μ³)` agree on `(0, 1)` outside a
countable set. -/
theorem countable_rightDeriv_ne_leftDeriv_wassersteinPow_two_interp {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) :
    {t ∈ Ioo (0 : ℝ) 1 |
      derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Ioi t) t ≠
        derivWithin (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (Iio t) t}.Countable := by
  set F := fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal with hF_def
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X))
  have hconv := (concaveOn_wassersteinPow_two_interp h₁ h₂ h₃ hγ (μ₃ := μ₃)).neg
  refine (countable_leftDeriv_ne_rightDeriv_of_convexOn hconv).mono ?_
  rintro t ⟨ht, hne⟩
  have hint : t ∈ interior (Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  refine ⟨hint, fun heq ↦ hne ?_⟩
  have hsq := (hasDerivAt_pow 2 t).mul_const D
  have key : ∀ y, F y = -((-(fun s ↦ F s - s ^ 2 * D)) y) + y ^ 2 * D := fun y ↦ by
    simp only [Pi.neg_apply, neg_neg]; ring
  have hR := ((hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hint).neg.add
    hsq.hasDerivWithinAt).congr (fun y _ ↦ key y) (key t)
  have hL := ((hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hint).neg.add
    hsq.hasDerivWithinAt).congr (fun y _ ↦ key y) (key t)
  rw [hR.derivWithin (uniqueDiffWithinAt_Ioi t), hL.derivWithin (uniqueDiffWithinAt_Iio t), heq]

end Curvature

/-! ### `P_2(X)` is an Alexandrov space of nonnegative curvature -/

section Alexandrov

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The `(1+3)`-point form at the point `m` of `X` is a square. -/
theorem norm_smul_add_smul_add_smul_sq (a b m c : X) (ta tb tc : ℝ) :
    ‖ta • (a - m) + tb • (b - m) + tc • (c - m)‖ ^ 2 =
      (ta ^ 2 + ta * tb + tc * ta) * ‖m - a‖ ^ 2 + (tb ^ 2 + ta * tb + tb * tc) * ‖m - b‖ ^ 2 +
        (tc ^ 2 + tb * tc + tc * ta) * ‖m - c‖ ^ 2 - ta * tb * ‖a - b‖ ^ 2 -
        tb * tc * ‖b - c‖ ^ 2 - tc * ta * ‖c - a‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm a b, real_inner_comm a m, real_inner_comm a c, real_inner_comm b m,
    real_inner_comm b c, real_inner_comm m c]
  ring

variable [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **The four-point comparison inequality in `P_2(X)`**: for `μ_m, μ_a, μ_b, μ_c ∈ P_2(X)` and
`t_a, t_b, t_c ≥ 0`, the `(1+3)`-point form of `W_2²` is nonnegative. -/
theorem quadForm_wassersteinPow_two_nonneg {m a b c : ProbabilityMeasure X}
    (hm : Integrable (fun x ↦ ‖x‖ ^ 2) (m : Measure X))
    (ha : Integrable (fun x ↦ ‖x‖ ^ 2) (a : Measure X))
    (hb : Integrable (fun x ↦ ‖x‖ ^ 2) (b : Measure X))
    (hc : Integrable (fun x ↦ ‖x‖ ^ 2) (c : Measure X)) {ta tb tc : ℝ} (hta : 0 ≤ ta)
    (htb : 0 ≤ tb) (htc : 0 ≤ tc) :
    0 ≤ ta ^ 2 * (wassersteinPow 2 m a).toReal + tb ^ 2 * (wassersteinPow 2 m b).toReal +
      tc ^ 2 * (wassersteinPow 2 m c).toReal +
      ta * tb * ((wassersteinPow 2 m a).toReal + (wassersteinPow 2 m b).toReal -
        (wassersteinPow 2 a b).toReal) +
      tb * tc * ((wassersteinPow 2 m b).toReal + (wassersteinPow 2 m c).toReal -
        (wassersteinPow 2 b c).toReal) +
      tc * ta * ((wassersteinPow 2 m c).toReal + (wassersteinPow 2 m a).toReal -
        (wassersteinPow 2 c a).toReal) := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hlsc := (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from
    continuous_distPowCost 2).lowerSemicontinuous
  obtain ⟨πa, hπa⟩ := exists_mem_optimalPlans hX hX hlsc m a
  obtain ⟨πb, hπb⟩ := exists_mem_optimalPlans hX hX hlsc m b
  obtain ⟨πc, hπc⟩ := exists_mem_optimalPlans hX hX hlsc m c
  -- glue `(a, m)` with `(m, b)`, then `((a, b), m)` with `(m, c)`
  set α : ProbabilityMeasure (X × X) := πa.map Prod.swap with hα_def
  have hαfst : (α : Measure (X × X)).map Prod.fst = a := by
    rw [hα_def, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst measurable_swap]
    exact hπa.1.2
  have hαsnd : (α : Measure (X × X)).map Prod.snd = m := by
    rw [hα_def, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd measurable_swap]
    exact hπa.1.1
  have htα : IsTightMeasureSet {α.toMeasure.fst} := by
    rw [Measure.fst, hαfst]; exact hX.isTight _
  have htπb : IsTightMeasureSet {πb.toMeasure.snd} := hX.isTight _
  obtain ⟨ρ, hρ, -⟩ := exists_composition_gluing α πb (hαsnd.trans hπb.1.1.symm) htα htπb
  have hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = α := hρ.1
  have hρ2 : (ρ : Measure ((X × X) × X)).map (Prod.map Prod.snd id) = πb := hρ.2
  set α₂ : ProbabilityMeasure ((X × X) × X) := ρ.map fun w ↦ ((w.1.1, w.2), w.1.2) with hα₂_def
  have hα₂snd : (α₂ : Measure ((X × X) × X)).map Prod.snd = m := by
    rw [hα₂_def, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd (by fun_prop)]
    change (ρ : Measure ((X × X) × X)).map (Prod.snd ∘ Prod.fst) = m
    rw [← Measure.map_map measurable_snd measurable_fst, hρ1, hαsnd]
  have hα₂fst : IsTightMeasureSet {α₂.toMeasure.fst} := by
    have hXX : RadonSpace (X × X) := radonSpace_of_polishSpace
    exact hXX.isTight _
  have htπc : IsTightMeasureSet {πc.toMeasure.snd} := hX.isTight _
  obtain ⟨σ, hσ, -⟩ := exists_composition_gluing α₂ πc (hα₂snd.trans hπc.1.1.symm) hα₂fst htπc
  have hσ1 : (σ : Measure (((X × X) × X) × X)).map Prod.fst = α₂ := hσ.1
  have hσc : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ (w.1.2, w.2)) = πc := hσ.2
  -- the three plans from `m` are marginals of `σ`
  have hσa : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ (w.1.2, w.1.1.1)) = πa := by
    change (σ : Measure (((X × X) × X) × X)).map
      ((fun v : (X × X) × X ↦ (v.2, v.1.1)) ∘ Prod.fst) = πa
    rw [← Measure.map_map (by fun_prop) measurable_fst, hσ1, hα₂_def,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
    change (ρ : Measure ((X × X) × X)).map (Prod.swap ∘ Prod.fst) = πa
    rw [← Measure.map_map measurable_swap measurable_fst, hρ1, hα_def,
      ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id'
  have hσb : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ (w.1.2, w.1.1.2)) = πb := by
    change (σ : Measure (((X × X) × X) × X)).map
      ((fun v : (X × X) × X ↦ (v.2, v.1.2)) ∘ Prod.fst) = πb
    rw [← Measure.map_map (by fun_prop) measurable_fst, hσ1, hα₂_def,
      ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) (by fun_prop)]
    exact hρ2
  -- one-point marginals
  have hmarg : ∀ {π : ProbabilityMeasure (X × X)} {f g : ((X × X) × X) × X → X},
      Measurable f → Measurable g →
      (σ : Measure (((X × X) × X) × X)).map (fun w ↦ (f w, g w)) = π →
      (σ : Measure (((X × X) × X) × X)).map g = (π : Measure (X × X)).map Prod.snd := by
    intro π f g hf hg h
    rw [← h, Measure.map_map measurable_snd (hf.prodMk hg)]
    rfl
  have hσ_a : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ w.1.1.1) = a :=
    (hmarg (by fun_prop) (by fun_prop) hσa).trans hπa.1.2
  have hσ_b : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ w.1.1.2) = b :=
    (hmarg (by fun_prop) (by fun_prop) hσb).trans hπb.1.2
  have hσ_c : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ w.2) = c :=
    (hmarg (by fun_prop) (by fun_prop) hσc).trans hπc.1.2
  -- `W_2²` from `m` as integrals over `σ`, and upper bounds for the other three
  have hWa := wassersteinPow_two_toReal_eq (m := σ) (f := fun w ↦ w.1.2) (g := fun w ↦ w.1.1.1)
    (by fun_prop) (by fun_prop) (by rw [show σ.map _ = πa from Subtype.ext hσa]; exact hπa) hm ha
  have hWb := wassersteinPow_two_toReal_eq (m := σ) (f := fun w ↦ w.1.2) (g := fun w ↦ w.1.1.2)
    (by fun_prop) (by fun_prop) (by rw [show σ.map _ = πb from Subtype.ext hσb]; exact hπb) hm hb
  have hWc := wassersteinPow_two_toReal_eq (m := σ) (f := fun w ↦ w.1.2) (g := fun w ↦ w.2)
    (by fun_prop) (by fun_prop) (by rw [show σ.map _ = πc from Subtype.ext hσc]; exact hπc) hm hc
  have hσ_m : (σ : Measure (((X × X) × X) × X)).map (fun w ↦ w.1.2) = m := by
    have h := congrArg (fun μ : Measure (X × X) ↦ μ.map Prod.fst) hσc
    rw [Measure.map_map measurable_fst (by fun_prop)] at h
    exact h.trans hπc.1.1
  have hWab := wassersteinPow_two_toReal_le (m := σ) (f := fun w ↦ w.1.1.1) (g := fun w ↦ w.1.1.2)
    (by fun_prop) (by fun_prop) hσ_a hσ_b ha hb
  have hWbc := wassersteinPow_two_toReal_le (m := σ) (f := fun w ↦ w.1.1.2) (g := fun w ↦ w.2)
    (by fun_prop) (by fun_prop) hσ_b hσ_c hb hc
  have hWca := wassersteinPow_two_toReal_le (m := σ) (f := fun w ↦ w.2) (g := fun w ↦ w.1.1.1)
    (by fun_prop) (by fun_prop) hσ_c hσ_a hc ha
  -- integrability
  have i_a := integrable_norm_sq_comp (by fun_prop) hσ_a ha
  have i_b := integrable_norm_sq_comp (by fun_prop) hσ_b hb
  have i_c := integrable_norm_sq_comp (by fun_prop) hσ_c hc
  have i_m := integrable_norm_sq_comp (by fun_prop) hσ_m hm
  have iA := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.1.2)
    (g := fun w ↦ w.1.1.1) (by fun_prop) (by fun_prop) i_m i_a
  have iB := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.1.2)
    (g := fun w ↦ w.1.1.2) (by fun_prop) (by fun_prop) i_m i_b
  have iC := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.1.2)
    (g := fun w ↦ w.2) (by fun_prop) (by fun_prop) i_m i_c
  have iAB := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.1.1.1)
    (g := fun w ↦ w.1.1.2) (by fun_prop) (by fun_prop) i_a i_b
  have iBC := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.1.1.2)
    (g := fun w ↦ w.2) (by fun_prop) (by fun_prop) i_b i_c
  have iCA := integrable_norm_sub_sq (f := fun w : ((X × X) × X) × X ↦ w.2)
    (g := fun w ↦ w.1.1.1) (by fun_prop) (by fun_prop) i_c i_a
  -- the form over `σ` is the integral of a square
  set S := (σ : Measure (((X × X) × X) × X)) with hS
  have hG : 0 ≤ ∫ w, ‖ta • (w.1.1.1 - w.1.2) + tb • (w.1.1.2 - w.1.2) + tc • (w.2 - w.1.2)‖ ^ 2 ∂S :=
    integral_nonneg fun w ↦ by positivity
  simp_rw [norm_smul_add_smul_add_smul_sq] at hG
  rw [integral_sub, integral_sub, integral_sub, integral_add, integral_add, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hG
  any_goals first
    | exact iA.const_mul _ | exact iB.const_mul _ | exact iC.const_mul _
    | exact iAB.const_mul _ | exact iBC.const_mul _ | exact iCA.const_mul _
    | exact (iA.const_mul _).add (iB.const_mul _)
    | exact ((iA.const_mul _).add (iB.const_mul _)).add (iC.const_mul _)
    | exact (((iA.const_mul _).add (iB.const_mul _)).add (iC.const_mul _)).sub (iAB.const_mul _)
    | exact ((((iA.const_mul _).add (iB.const_mul _)).add (iC.const_mul _)).sub
        (iAB.const_mul _)).sub (iBC.const_mul _)
  rw [← hWa, ← hWb, ← hWc] at hG
  have e1 := mul_le_mul_of_nonneg_left hWab (mul_nonneg hta htb)
  have e2 := mul_le_mul_of_nonneg_left hWbc (mul_nonneg htb htc)
  have e3 := mul_le_mul_of_nonneg_left hWca (mul_nonneg htc hta)
  nlinarith

end Alexandrov

namespace Wasserstein

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] in
theorem dist_sq_eq (μ ν : Wasserstein X 2) :
    dist μ ν ^ 2 = (wassersteinPow 2 μ.toProbabilityMeasure ν.toProbabilityMeasure).toReal := by
  rw [dist_eq, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
    wasserstein_rpow (by norm_num)]

/-- **`P_2(X)` has nonnegative curvature in the sense of Alexandrov** (Theorem 7.3.2; see Section 12.3
of the book), stated as the four-point condition `MetricGeometry.CBB0`: the three comparison angles
at any point sum to at most `2π`. -/
theorem cbb0 : MetricGeometry.CBB0 (Wasserstein X 2) := by
  refine MetricGeometry.cbb0_iff_quadForm.2 fun m a b c ta tb tc hta htb htc ↦ ?_
  have h := quadForm_wassersteinPow_two_nonneg
    (integrable_norm_sq_of_hasFiniteMoment m.hasFiniteMoment)
    (integrable_norm_sq_of_hasFiniteMoment a.hasFiniteMoment)
    (integrable_norm_sq_of_hasFiniteMoment b.hasFiniteMoment)
    (integrable_norm_sq_of_hasFiniteMoment c.hasFiniteMoment) hta htb htc
  simp only [dist_sq_eq]
  exact h

end Wasserstein


/-- Along a filter, a lower semicontinuous function at a cluster point of `R` is bounded by any
eventual upper bound of `Φ ∘ R`. -/
theorem le_of_clusterPt_of_lowerSemicontinuous {α β : Type*} [TopologicalSpace β] {Φ : β → ℝ≥0∞}
    (hΦ : LowerSemicontinuous Φ) {l : Filter α} {R : α → β} {ρ₀ : β}
    (hcl : ClusterPt ρ₀ (l.map R)) {c : ℝ≥0∞} (hev : ∀ᶠ s in l, Φ (R s) ≤ c) : Φ ρ₀ ≤ c := by
  by_contra h
  push Not at h
  have h1 := hcl.frequently (hΦ ρ₀ c h)
  rw [Filter.frequently_map] at h1
  obtain ⟨s, hs1, hs2⟩ := (h1.and_eventually hev).exists
  exact absurd (hs1.trans_le hs2) (lt_irrefl _)

/-! ### Definition 7.3.5 and Proposition 7.3.6 -/

section Prop736

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem hasFiniteMoment_two_of_integrable {μ : Measure X}
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) : HasFiniteMoment 2 μ := by
  refine ⟨0, ?_⟩
  have h := hμ.2
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ by positivity)] at h
  convert h using 2
  funext x
  rw [dist_zero_right, Real.rpow_two]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem toReal_wassersteinPow_two (μ ν : ProbabilityMeasure X) :
    (wassersteinPow 2 μ ν).toReal = (wasserstein 2 μ ν).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat, wasserstein_rpow (by norm_num)]

/-- `s ↦ W₂²(μ_s^{1→2}, μ³)` is continuous from the right at `0`. -/
theorem tendsto_wassersteinPow_two_interp_zero {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) :
    Tendsto (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal) (𝓝[>] 0)
      (𝓝 (wassersteinPow 2 (interpMeasure γ 0) μ₃).toReal) := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X))
  have hD : 0 ≤ D := integral_nonneg fun z ↦ by positivity
  set w := fun s ↦ (wasserstein 2 (interpMeasure γ s) μ₃).toReal
  have hfin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ν : ProbabilityMeasure X,
      Integrable (fun x ↦ ‖x‖ ^ 2) (ν : Measure X) →
      wasserstein 2 (interpMeasure γ s) ν ≠ ⊤ ∧ wasserstein 2 ν (interpMeasure γ s) ≠ ⊤ :=
    fun s hs ν hν ↦
      ⟨wasserstein_ne_top (by norm_num)
        (hasFiniteMoment_two_of_integrable (integrable_norm_sq_interpMeasure h₁ h₂ hγ hs.1 hs.2))
        (hasFiniteMoment_two_of_integrable hν),
      wasserstein_ne_top (by norm_num) (hasFiniteMoment_two_of_integrable hν)
        (hasFiniteMoment_two_of_integrable (integrable_norm_sq_interpMeasure h₁ h₂ hγ hs.1 hs.2))⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI0 := integrable_norm_sq_interpMeasure h₁ h₂ hγ le_rfl zero_le_one
  -- `W₂(μ_s, μ_0) ≤ s √D`
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1,
      (wasserstein 2 (interpMeasure γ s) (interpMeasure γ 0)).toReal ≤ s * Real.sqrt D := by
    intro s hs
    have hle := wassersteinPow_two_toReal_le (m := γ) (μ := interpMeasure γ s)
      (ν := interpMeasure γ 0) (measurable_interpMap s) (measurable_interpMap 0) rfl rfl
      (integrable_norm_sq_interpMeasure h₁ h₂ hγ hs.1 hs.2) hI0
    have hpt : ∀ z : X × X, ‖interpMap s z - interpMap 0 z‖ ^ 2 = s ^ 2 * ‖z.1 - z.2‖ ^ 2 := by
      intro z
      rw [interpMap_sub_interpMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev,
        sub_zero]
    simp_rw [hpt] at hle
    rw [integral_const_mul, toReal_wassersteinPow_two] at hle
    have hsD : (s * Real.sqrt D) ^ 2 = s ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hD]
    exact (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity [hs.1]) two_ne_zero).1
      (hle.trans_eq hsD.symm)
  -- `|w s − w 0| ≤ s √D`
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, |w s - w 0| ≤ s * Real.sqrt D := by
    intro s hs
    obtain ⟨hs3, -⟩ := hfin s hs μ₃ h₃
    obtain ⟨h03, -⟩ := hfin 0 h0 μ₃ h₃
    obtain ⟨hs0, h0s⟩ := hfin s hs (interpMeasure γ 0) hI0
    have t1 := wasserstein_triangle hX (by norm_num : (1 : ℝ) ≤ 2) (interpMeasure γ s)
      (interpMeasure γ 0) μ₃
    have t2 := wasserstein_triangle hX (by norm_num : (1 : ℝ) ≤ 2) (interpMeasure γ 0)
      (interpMeasure γ s) μ₃
    rw [wasserstein_comm (interpMeasure γ s) (interpMeasure γ 0)] at t2
    have r1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs0, h03⟩) t1).trans_eq
      (ENNReal.toReal_add hs0 h03)
    have r2 := (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs0, hs3⟩) t2).trans_eq
      (ENNReal.toReal_add hs0 hs3)
    have hb := hstep s hs
    rw [abs_le]
    constructor <;> simp only [w] <;> linarith
  have hwt : Tendsto w (𝓝[>] 0) (𝓝 (w 0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun s : ℝ ↦ s * Real.sqrt D) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun s : ℝ ↦ s * Real.sqrt D := continuous_id.mul continuous_const
      have := (h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun s ↦ dist_nonneg) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    rw [Real.dist_eq]
    exact hw s ⟨hs.1.le, hs.2.le⟩
  have hsq := hwt.pow 2
  simp only [w, ← toReal_wassersteinPow_two] at hsq
  exact hsq


/-- **Definition 7.3.5**: `Γ_o(μ¹², μ³)`, the 3-plans `μ ∈ Γ(μ¹², μ³)` whose `(1, 3)`-marginal is an
optimal plan for `W_2`. -/
def optimalLifts (γ : ProbabilityMeasure (X × X)) (μ₃ : ProbabilityMeasure X) :
    Set (ProbabilityMeasure ((X × X) × X)) :=
  {ρ | ρ ∈ transportPlans γ μ₃ ∧
    ρ.map (fun w ↦ (w.1.1, w.2)) ∈ optimalPlans (distPowCost 2) (γ.map Prod.fst) μ₃}

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem interpMeasure_zero_eq_map_fst (γ : ProbabilityMeasure (X × X)) :
    interpMeasure γ 0 = γ.map Prod.fst :=
  Subtype.ext (by
    change (γ : Measure (X × X)).map (interpMap 0) = (γ : Measure (X × X)).map Prod.fst
    congr 1
    funext z
    exact interpMap_zero z)

omit [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- `Γ_o(μ¹², μ³)` consists of the lifts at `t = 0` in the sense of Proposition 7.3.1. -/
theorem mem_optimalLifts_iff {γ : ProbabilityMeasure (X × X)} {μ₃ : ProbabilityMeasure X}
    {ρ : ProbabilityMeasure ((X × X) × X)} :
    ρ ∈ optimalLifts γ μ₃ ↔ ρ ∈ transportPlans γ μ₃ ∧
      (ρ.map fun w ↦ (interpMap 0 w.1, w.2)) ∈ optimalPlans (distPowCost 2) (interpMeasure γ 0) μ₃ := by
  have h : (fun w : (X × X) × X ↦ (interpMap 0 w.1, w.2)) = fun w ↦ (w.1.1, w.2) := by
    funext w
    simp
  rw [h, interpMeasure_zero_eq_map_fst]
  rfl

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
/-- The one-point marginals of a 3-plan in `Γ(μ¹², μ³)`. -/
theorem marginals_of_mem_transportPlans {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ : ρ ∈ transportPlans γ μ₃) :
    (ρ : Measure ((X × X) × X)).map (fun w ↦ w.1.1) = μ₁ ∧
      (ρ : Measure ((X × X) × X)).map (fun w ↦ w.1.2) = μ₂ ∧
      (ρ : Measure ((X × X) × X)).map (fun w ↦ w.2) = μ₃ := by
  have hγ1 : (γ : Measure (X × X)).map Prod.fst = μ₁ := hγ.1
  have hγ2 : (γ : Measure (X × X)).map Prod.snd = μ₂ := hγ.2
  have hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ := hρ.1
  refine ⟨?_, ?_, hρ.2⟩
  · change (ρ : Measure ((X × X) × X)).map (Prod.fst ∘ Prod.fst) = μ₁
    rw [← Measure.map_map measurable_fst measurable_fst, hρ1, hγ1]
  · change (ρ : Measure ((X × X) × X)).map (Prod.snd ∘ Prod.fst) = μ₂
    rw [← Measure.map_map measurable_snd measurable_fst, hρ1, hγ2]

/-- **Proposition 7.3.6, (7.3.16)**: let `μ¹² ∈ Γ(μ¹, μ²)` and `μ³ ∈ P_2(X)`. If `μ ∈ Γ_o(μ¹², μ³)`
minimises `∫ |x₂ − x₃|² dμ` over `Γ_o(μ¹², μ³)` (7.3.15), then the right derivative of
`t ↦ W₂²(μ_t^{1→2}, μ³)` at `t = 0` exists and equals
`W_μ²(μ², μ³) − W_μ²(μ¹, μ²) − W₂²(μ¹, μ³)`. -/
theorem hasDerivWithinAt_wassersteinPow_two_interp_zero {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ : ρ ∈ optimalLifts γ μ₃)
    (hmin : ∀ ρ' ∈ optimalLifts γ μ₃, ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) ≤
      ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ' : Measure ((X × X) × X))) :
    HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal)
      (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        (wassersteinPow 2 μ₁ μ₃).toReal) (Ioi 0) 0 := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hXX : RadonSpace (X × X) := radonSpace_of_polishSpace
  set F := fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal with hF_def
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) with hD_def
  have hD : 0 ≤ D := integral_nonneg fun z ↦ by positivity
  have hμ0 : interpMeasure γ 0 = μ₁ := interpMeasure_zero hγ
  have hF0 : F 0 = (wassersteinPow 2 μ₁ μ₃).toReal := by simp only [F, hμ0]
  have hμ₁ : γ.map Prod.fst = μ₁ := Subtype.ext hγ.1
  -- the minimiser `ρ`
  obtain ⟨hρK, hρopt0⟩ := mem_optimalLifts_iff.1 hρ
  have hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ := hρK.1
  obtain ⟨hm1, hm2, hm3⟩ := marginals_of_mem_transportPlans hγ hρK
  obtain ⟨hcmp, hG⟩ := lift_comparison h₁ h₂ h₃ hγ le_rfl zero_le_one hρ1 hρopt0
  have hA13 : ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) = F 0 := by
    have hopt := hρ.2
    rw [hμ₁] at hopt
    rw [hF0]
    exact (wassersteinPow_two_toReal_eq (m := ρ) (f := fun w ↦ w.1.1) (g := fun w ↦ w.2)
      measurable_fst.fst measurable_snd hopt h₁ h₃).symm
  have h12 : ∀ ρ' : ProbabilityMeasure ((X × X) × X),
      (ρ' : Measure ((X × X) × X)).map Prod.fst = γ →
      ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ' : Measure ((X × X) × X)) = D := fun ρ' h ↦ by
    rw [hD_def, ← h, integral_map (f := fun z : X × X ↦ ‖z.1 - z.2‖ ^ 2) measurable_fst.aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable]
  set A := ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) with hA_def
  rw [h12 ρ hρ1, ← hF0]
  -- the derivative of `G` at `0` is the target value
  have hG' : HasDerivWithinAt (fun s ↦ ∫ w, ‖interpMap s w.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)))
      (A - D - F 0) (Ioi 0) 0 := by
    have := hG.hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hA13, h12 ρ hρ1] at this
    convert this using 1
    ring
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (s := Ioi 0) (by simp)] at hG' ⊢
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  rotate_left
  · -- upper bound: `F ≤ G` with equality at `0`
    filter_upwards [(tendsto_order.1 hG').2 b hb, Ioo_mem_nhdsGT zero_lt_one] with s hs hs01
    refine lt_of_le_of_lt ?_ hs
    rw [slope_def_field, slope_def_field]
    have := hcmp s ⟨hs01.1.le, hs01.2.le⟩
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [hs01.1])
  -- lower bound, by compactness of `Γ(μ¹², μ³)`
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  set l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {s | ¬ a < slope F 0 s} with hl_def
  have hl : l.NeBot := frequently_iff_neBot.1 hnot
  have hlin : ∀ᶠ s in l, ¬ a < slope F 0 s := by
    rw [hl_def]; exact eventually_inf_principal.2 (Eventually.of_forall fun s hs ↦ hs)
  have hlnhds : ∀ {p : ℝ → Prop}, (∀ᶠ s in 𝓝[>] (0 : ℝ), p s) → ∀ᶠ s in l, p s :=
    fun h ↦ h.filter_mono inf_le_left
  -- lifts at every time
  have hex : ∀ s : ℝ, ∃ ρ' : ProbabilityMeasure ((X × X) × X),
      (ρ' : Measure ((X × X) × X)).map Prod.fst = γ ∧
      (ρ'.map fun w ↦ (interpMap s w.1, w.2)) ∈ optimalPlans (distPowCost 2) (interpMeasure γ s) μ₃ :=
    fun s ↦ by
      obtain ⟨β, hβ⟩ := exists_mem_optimalPlans hX hX
        (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from
          continuous_distPowCost 2).lowerSemicontinuous (interpMeasure γ s) μ₃
      obtain ⟨ρ', h1, h2⟩ := exists_plan_lift γ s β hβ.1.1
      exact ⟨ρ', h1, by rw [show (ρ'.map fun w ↦ (interpMap s w.1, w.2)) = β from Subtype.ext h2]; exact hβ⟩
  choose R hR1 hRopt using hex
  have hRK : ∀ s, R s ∈ transportPlans γ μ₃ := fun s ↦
    ⟨hR1 s, (lift_marginals hγ (hR1 s) (hRopt s).1.2).2.2⟩
  -- estimates for `s ∈ (0, 1)`
  set A13 := fun s ↦ ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(R s : Measure ((X × X) × X))
  set A23 := fun s ↦ ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(R s : Measure ((X × X) × X))
  have hFs : ∀ s ∈ Ioo (0 : ℝ) 1, F s = (1 - s) * A13 s + s * A23 s - s * (1 - s) * D := by
    intro s hs
    have := wassersteinPow_two_interp_eq_of_lift h₁ h₂ h₃ hγ hs.1.le hs.2.le (hR1 s) (hRopt s)
    rw [h12 (R s) (hR1 s)] at this
    exact this
  have hA13ge : ∀ s, F 0 ≤ A13 s := by
    intro s
    obtain ⟨hn1, -, hn3⟩ := marginals_of_mem_transportPlans hγ (hRK s)
    rw [hF0]
    exact wassersteinPow_two_toReal_le measurable_fst.fst measurable_snd hn1 hn3 h₁ h₃
  have hA23nn : ∀ s, 0 ≤ A23 s := fun s ↦ integral_nonneg fun w ↦ by positivity
  have hA13le : ∀ s ∈ Ioo (0 : ℝ) 1, A13 s ≤ (F s + s * (1 - s) * D) / (1 - s) := by
    intro s hs
    rw [le_div_iff₀ (by linarith [hs.2]), hFs s hs]
    nlinarith [hA23nn s, hs.1]
  have hslope : ∀ s ∈ Ioo (0 : ℝ) 1, A23 s - A13 s - (1 - s) * D ≤ slope F 0 s := by
    intro s hs
    rw [slope_def_field, sub_zero, le_div_iff₀ hs.1, hFs s hs]
    nlinarith [hA13ge s]
  -- `(F s + s(1 − s)D)/(1 − s) → F 0`
  have hFc := tendsto_wassersteinPow_two_interp_zero h₁ h₂ h₃ hγ (μ₃ := μ₃)
  have hbound : Tendsto (fun s ↦ (F s + s * (1 - s) * D) / (1 - s)) (𝓝[>] 0) (𝓝 (F 0)) := by
    have hc : Continuous fun s : ℝ ↦ s * (1 - s) * D := by fun_prop
    have h1 : Tendsto (fun s : ℝ ↦ s * (1 - s) * D) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hc2 : Continuous fun s : ℝ ↦ 1 - s := by fun_prop
    have h2 : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hc2.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 := (hFc.add h1).div h2 one_ne_zero
    rw [add_zero, div_one] at h3
    exact h3.congr fun s ↦ rfl
  -- the gap
  set e := A - D - F 0 - a with he_def
  have he : 0 < e := by rw [he_def]; linarith
  have hev13 : ∀ η > 0, ∀ᶠ s in l, A13 s < F 0 + η := by
    intro η hη
    refine hlnhds ?_
    filter_upwards [(tendsto_order.1 hbound).2 _ (by linarith : F 0 < F 0 + η),
      Ioo_mem_nhdsGT zero_lt_one] with s hs hs01
    exact (hA13le s hs01).trans_lt hs
  have hev23 : ∀ᶠ s in l, A23 s ≤ A - e / 2 := by
    filter_upwards [hlin, hev13 (e / 2) (by linarith), hlnhds (Ioo_mem_nhdsGT zero_lt_one)]
      with s hs h13 hs01
    have := hslope s hs01
    push Not at hs
    have : (1 - s) * D ≤ D := by nlinarith [hs01.1]
    linarith
  -- a cluster point of the lifts
  have hK := isCompact_transportPlans γ μ₃ (hXX.isTight _) (hX.isTight _)
  have hmapK : l.map R ≤ 𝓟 (transportPlans γ μ₃) :=
    tendsto_principal.2 (Eventually.of_forall hRK)
  obtain ⟨ρ₀, hρ₀K, hcl⟩ := hK hmapK
  obtain ⟨n1, n2, n3⟩ := marginals_of_mem_transportPlans hγ hρ₀K
  -- the two lower semicontinuous costs
  have hlsc : LowerSemicontinuous (planCost (distPowCost 2 : X × X → ℝ≥0∞)) :=
    lowerSemicontinuous_planCost (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from
      continuous_distPowCost 2).lowerSemicontinuous
  have hΦ13 : LowerSemicontinuous fun ρ' : ProbabilityMeasure ((X × X) × X) ↦
      planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.1, w.2)) :=
    hlsc.comp (ProbabilityMeasure.continuous_map (by fun_prop))
  have hΦ23 : LowerSemicontinuous fun ρ' : ProbabilityMeasure ((X × X) × X) ↦
      planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.2, w.2)) :=
    hlsc.comp (ProbabilityMeasure.continuous_map (by fun_prop))
  have hcost : ∀ ρ' ∈ transportPlans γ μ₃,
      planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.1, w.2)) =
        ENNReal.ofReal (∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ' : Measure ((X × X) × X))) ∧
      planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.2, w.2)) =
        ENNReal.ofReal (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ' : Measure ((X × X) × X))) := by
    intro ρ' hρ'
    obtain ⟨k1, k2, k3⟩ := marginals_of_mem_transportPlans hγ hρ'
    have i1 := integrable_norm_sq_comp measurable_fst.fst k1 h₁
    have i2 := integrable_norm_sq_comp measurable_fst.snd k2 h₂
    have i3 := integrable_norm_sq_comp measurable_snd k3 h₃
    exact ⟨planCost_map_eq_ofReal_integral measurable_fst.fst measurable_snd
        (integrable_norm_sub_sq measurable_fst.fst measurable_snd i1 i3),
      planCost_map_eq_ofReal_integral measurable_fst.snd measurable_snd
        (integrable_norm_sub_sq measurable_fst.snd measurable_snd i2 i3)⟩
  -- `ρ₀` is optimal for `(1, 3)`
  have h13ρ₀ : ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ₀ : Measure ((X × X) × X)) ≤ F 0 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hle := le_of_clusterPt_of_lowerSemicontinuous hΦ13 hcl
      (c := ENNReal.ofReal (F 0 + η)) (by
        filter_upwards [hev13 η hη] with s hs
        rw [(hcost _ (hRK s)).1]
        exact ENNReal.ofReal_le_ofReal hs.le)
    have hF0nn : 0 ≤ F 0 := ENNReal.toReal_nonneg
    rw [(hcost _ hρ₀K).1, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
    linarith
  have hρ₀opt : ρ₀ ∈ optimalLifts γ μ₃ := by
    refine ⟨hρ₀K, ?_, ?_⟩
    · rw [hμ₁]
      exact ⟨by rw [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk measurable_fst.fst
          measurable_snd, n1],
        by rw [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk measurable_fst.fst
          measurable_snd, n3]⟩
    · rw [hμ₁]
      refine le_antisymm ?_ ?_
      · rw [(hcost _ hρ₀K).1]
        refine (ENNReal.ofReal_le_ofReal h13ρ₀).trans ?_
        rw [hF0, ENNReal.ofReal_toReal (wassersteinPow_ne_top (by norm_num)
          (hasFiniteMoment_two_of_integrable h₁) (hasFiniteMoment_two_of_integrable h₃))]
        rfl
      · exact kantorovichCost_le_planCost ⟨by rw [ProbabilityMeasure.toMeasure_map,
          Measure.fst_map_prodMk measurable_fst.fst measurable_snd, n1],
          by rw [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk measurable_fst.fst
            measurable_snd, n3]⟩
  -- and beats the minimiser
  obtain ⟨s₀, hs₀⟩ := hev23.exists
  have hpos : 0 ≤ A - e / 2 := (hA23nn s₀).trans hs₀
  have hle := le_of_clusterPt_of_lowerSemicontinuous hΦ23 hcl (c := ENNReal.ofReal (A - e / 2)) (by
    filter_upwards [hev23] with s hs
    rw [(hcost _ (hRK s)).2]
    exact ENNReal.ofReal_le_ofReal hs)
  rw [(hcost _ hρ₀K).2, ENNReal.ofReal_le_ofReal_iff hpos] at hle
  have := hmin ρ₀ hρ₀opt
  linarith


omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- On `Γ_o(μ¹², μ³)`, `W_μ²(μ¹, μ²) = ∫ |x₁ − x₂|² dμ¹²` and `W_μ²(μ¹, μ³) = W₂²(μ¹, μ³)` do not depend
on `μ`. -/
theorem integral_of_mem_optimalLifts {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ : ρ ∈ optimalLifts γ μ₃) :
    ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) =
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) ∧
      ∫ w, ‖w.1.1 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) = (wassersteinPow 2 μ₁ μ₃).toReal := by
  have hμ₁ : γ.map Prod.fst = μ₁ := Subtype.ext hγ.1
  have hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ := hρ.1.1
  refine ⟨?_, ?_⟩
  · rw [← hρ1, integral_map (f := fun z : X × X ↦ ‖z.1 - z.2‖ ^ 2) measurable_fst.aemeasurable
      ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable]
  · have hopt := hρ.2
    rw [hμ₁] at hopt
    exact (wassersteinPow_two_toReal_eq (m := ρ) (f := fun w ↦ w.1.1) (g := fun w ↦ w.2)
      measurable_fst.fst measurable_snd hopt h₁ h₃).symm

omit [CompleteSpace X] in
/-- **(7.3.16), second form**: for `μ ∈ Γ_o(μ¹², μ³)`,
`W_μ²(μ², μ³) − W_μ²(μ¹, μ²) − W₂²(μ¹, μ³) = −2 ∫ ⟨x₂ − x₁, x₃ − x₁⟩ dμ`. -/
theorem sub_sub_eq_neg_two_integral_inner {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂)
    {ρ : ProbabilityMeasure ((X × X) × X)} (hρ : ρ ∈ optimalLifts γ μ₃) :
    ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) -
        ∫ w, ‖w.1.1 - w.1.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) - (wassersteinPow 2 μ₁ μ₃).toReal =
      -2 * ∫ w, ⟪w.1.2 - w.1.1, w.2 - w.1.1⟫ ∂(ρ : Measure ((X × X) × X)) := by
  obtain ⟨m1, m2, m3⟩ := marginals_of_mem_transportPlans hγ hρ.1
  have i1 := integrable_norm_sq_comp measurable_fst.fst m1 h₁
  have i2 := integrable_norm_sq_comp measurable_fst.snd m2 h₂
  have i3 := integrable_norm_sq_comp measurable_snd m3 h₃
  have i23 := integrable_norm_sub_sq measurable_fst.snd measurable_snd i2 i3
  have i12 := integrable_norm_sub_sq measurable_fst.fst measurable_fst.snd i1 i2
  have i13 := integrable_norm_sub_sq measurable_fst.fst measurable_snd i1 i3
  rw [← (integral_of_mem_optimalLifts h₁ h₃ hγ hρ).2, ← integral_sub i23 i12,
    ← integral_sub (f := fun w : (X × X) × X ↦ ‖w.1.2 - w.2‖ ^ 2 - ‖w.1.1 - w.1.2‖ ^ 2)
      (i23.sub i12) i13, ← integral_const_mul]
  congr 1
  funext w
  rw [show w.1.2 - w.2 = (w.1.2 - w.1.1) - (w.2 - w.1.1) by abel,
    show w.1.1 - w.1.2 = -(w.1.2 - w.1.1) by abel, show w.1.1 - w.2 = -(w.2 - w.1.1) by abel,
    norm_neg, norm_neg, norm_sub_sq_real]
  ring

/-- **(7.3.15)**: the minimum of `∫ |x₂ − x₃|² dμ` over `Γ_o(μ¹², μ³)` is attained. -/
theorem exists_isMinOn_optimalLifts {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) :
    ∃ ρ ∈ optimalLifts γ μ₃, ∀ ρ' ∈ optimalLifts γ μ₃,
      ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ : Measure ((X × X) × X)) ≤
        ∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ' : Measure ((X × X) × X)) := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have hXX : RadonSpace (X × X) := radonSpace_of_polishSpace
  have hμ₁ : γ.map Prod.fst = μ₁ := Subtype.ext hγ.1
  have hlsc : LowerSemicontinuous (planCost (distPowCost 2 : X × X → ℝ≥0∞)) :=
    lowerSemicontinuous_planCost (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from
      continuous_distPowCost 2).lowerSemicontinuous
  set Φ13 := fun ρ' : ProbabilityMeasure ((X × X) × X) ↦
    planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.1, w.2))
  set Φ23 := fun ρ' : ProbabilityMeasure ((X × X) × X) ↦
    planCost (distPowCost 2) (ρ'.map fun w ↦ (w.1.2, w.2))
  have hΦ13 : LowerSemicontinuous Φ13 := hlsc.comp (ProbabilityMeasure.continuous_map (by fun_prop))
  have hΦ23 : LowerSemicontinuous Φ23 := hlsc.comp (ProbabilityMeasure.continuous_map (by fun_prop))
  -- `Γ_o(μ¹², μ³)` is a closed subset of the compact set `Γ(μ¹², μ³)`
  have hK := isCompact_transportPlans γ μ₃ (hXX.isTight _) (hX.isTight _)
  have hplan : ∀ ρ' ∈ transportPlans γ μ₃,
      (ρ'.map fun w ↦ (w.1.1, w.2)) ∈ transportPlans (γ.map Prod.fst) μ₃ := by
    intro ρ' hρ'
    obtain ⟨n1, -, n3⟩ := marginals_of_mem_transportPlans hγ hρ'
    rw [hμ₁]
    exact ⟨by rw [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk measurable_fst.fst
        measurable_snd, n1],
      by rw [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk measurable_fst.fst
        measurable_snd, n3]⟩
  have heq : optimalLifts γ μ₃ = transportPlans γ μ₃ ∩
      {ρ' | Φ13 ρ' ≤ kantorovichCost (distPowCost 2) (γ.map Prod.fst) μ₃} := by
    ext ρ'
    exact ⟨fun h ↦ ⟨h.1, h.2.2.le⟩, fun h ↦ ⟨h.1, hplan ρ' h.1,
      le_antisymm h.2 (kantorovichCost_le_planCost (hplan ρ' h.1))⟩⟩
  have hcpt : IsCompact (optimalLifts γ μ₃) := by
    rw [heq]; exact hK.inter_right (hΦ13.isClosed_preimage _)
  -- nonempty: a lift at `t = 0`
  have hne : (optimalLifts γ μ₃).Nonempty := by
    obtain ⟨β, hβ⟩ := exists_mem_optimalPlans hX hX
      (show Continuous (distPowCost 2 : X × X → ℝ≥0∞) from
        continuous_distPowCost 2).lowerSemicontinuous (interpMeasure γ 0) μ₃
    obtain ⟨ρ', h1, h2⟩ := exists_plan_lift γ 0 β hβ.1.1
    refine ⟨ρ', mem_optimalLifts_iff.2 ⟨⟨h1, ?_⟩, ?_⟩⟩
    · exact (lift_marginals hγ h1 (by
        rw [show (ρ'.map fun w ↦ (interpMap 0 w.1, w.2)) = β from Subtype.ext h2]
        exact hβ.1.2)).2.2
    · rw [show (ρ'.map fun w ↦ (interpMap 0 w.1, w.2)) = β from Subtype.ext h2]; exact hβ
  obtain ⟨ρ, hρ, hmin⟩ := (hΦ23.lowerSemicontinuousOn _).exists_isMinOn hne hcpt
  refine ⟨ρ, hρ, fun ρ' hρ' ↦ ?_⟩
  have hcost : ∀ ρ'' ∈ optimalLifts γ μ₃, Φ23 ρ'' =
      ENNReal.ofReal (∫ w, ‖w.1.2 - w.2‖ ^ 2 ∂(ρ'' : Measure ((X × X) × X))) := by
    intro ρ'' h
    obtain ⟨-, k2, k3⟩ := marginals_of_mem_transportPlans hγ h.1
    exact planCost_map_eq_ofReal_integral measurable_fst.snd measurable_snd
      (integrable_norm_sub_sq measurable_fst.snd measurable_snd
        (integrable_norm_sq_comp measurable_fst.snd k2 h₂) (integrable_norm_sq_comp measurable_snd k3 h₃))
  have := isMinOn_iff.1 hmin ρ' hρ'
  rw [hcost ρ hρ, hcost ρ' hρ', ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun w ↦ by positivity)]
    at this
  exact this

/-- **Proposition 7.3.6, (7.3.17)**: the right derivative at `t = 0` of `t ↦ W₂²(μ_t^{1→2}, μ³)` exists and
equals `min {−2 ∫ ⟨x₂ − x₁, x₃ − x₁⟩ dμ : μ ∈ Γ_o(μ¹², μ³)}`. -/
theorem exists_hasDerivWithinAt_wassersteinPow_two_interp_zero {μ₁ μ₂ μ₃ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    (h₃ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₃ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ₁ μ₂) :
    ∃ ρ ∈ optimalLifts γ μ₃,
      HasDerivWithinAt (fun s ↦ (wassersteinPow 2 (interpMeasure γ s) μ₃).toReal)
        (-2 * ∫ w, ⟪w.1.2 - w.1.1, w.2 - w.1.1⟫ ∂(ρ : Measure ((X × X) × X))) (Ioi 0) 0 ∧
      ∀ ρ' ∈ optimalLifts γ μ₃, -2 * ∫ w, ⟪w.1.2 - w.1.1, w.2 - w.1.1⟫ ∂(ρ : Measure ((X × X) × X)) ≤
        -2 * ∫ w, ⟪w.1.2 - w.1.1, w.2 - w.1.1⟫ ∂(ρ' : Measure ((X × X) × X)) := by
  obtain ⟨ρ, hρ, hmin⟩ := exists_isMinOn_optimalLifts h₂ h₃ hγ (μ₃ := μ₃)
  refine ⟨ρ, hρ, ?_, fun ρ' hρ' ↦ ?_⟩
  · rw [← sub_sub_eq_neg_two_integral_inner h₁ h₂ h₃ hγ hρ]
    exact hasDerivWithinAt_wassersteinPow_two_interp_zero h₁ h₂ h₃ hγ hρ hmin
  · rw [← sub_sub_eq_neg_two_integral_inner h₁ h₂ h₃ hγ hρ,
      ← sub_sub_eq_neg_two_integral_inner h₁ h₂ h₃ hγ hρ', (integral_of_mem_optimalLifts h₁ h₃ hγ hρ).1,
      (integral_of_mem_optimalLifts h₁ h₃ hγ hρ').1]
    linarith [hmin ρ' hρ']

end Prop736


/-! ### Proposition 7.3.1, uniqueness -/

section Unique

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [InnerProductSpace ℝ X] in
/-- The triangle inequality for `W_2` between measures in `P_2(X)`, in real numbers. -/
theorem toReal_wasserstein_two_triangle {μ ν ρ : ProbabilityMeasure X}
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ : Measure X))
    (hν : Integrable (fun x ↦ ‖x‖ ^ 2) (ν : Measure X))
    (hρ : Integrable (fun x ↦ ‖x‖ ^ 2) (ρ : Measure X)) :
    (wasserstein 2 μ ρ).toReal ≤ (wasserstein 2 μ ν).toReal + (wasserstein 2 ν ρ).toReal := by
  have hX : RadonSpace X := radonSpace_of_polishSpace
  have h1 := wasserstein_ne_top (by norm_num) (hasFiniteMoment_two_of_integrable hμ)
    (hasFiniteMoment_two_of_integrable hν)
  have h2 := wasserstein_ne_top (by norm_num) (hasFiniteMoment_two_of_integrable hν)
    (hasFiniteMoment_two_of_integrable hρ)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩)
    (wasserstein_triangle hX (by norm_num) μ ν ρ)).trans_eq (ENNReal.toReal_add h1 h2)

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_interpMap_sub_snd_sq (t : ℝ) (z : X × X) :
    ‖interpMap t z - z.2‖ ^ 2 = (1 - t) ^ 2 * ‖z.1 - z.2‖ ^ 2 := by
  have h := interpMap_sub_interpMap 1 t z
  rw [interpMap_one] at h
  rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev]
  ring

omit [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem norm_fst_sub_interpMap_sq (t : ℝ) (z : X × X) :
    ‖z.1 - interpMap t z‖ ^ 2 = t ^ 2 * ‖z.1 - z.2‖ ^ 2 := by
  have h := interpMap_sub_interpMap 0 t z
  rw [interpMap_zero] at h
  rw [norm_sub_rev, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev, sub_zero]

/-- The restriction of an optimal plan to `[t, 1]` is optimal: for `μ¹² ∈ Γ_o(μ¹, μ²)` and `t ∈ [0, 1]`,
`(Σ_t)_# μ¹² = (π_t^{1→2}, π²)_# μ¹² ∈ Γ_o(μ_t^{1→2}, μ²)`. -/
theorem map_interpPlanRight_mem_optimalPlans {μ₁ μ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ optimalPlans (distPowCost 2) μ₁ μ₂) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    γ.map (interpPlanRight t) ∈ optimalPlans (distPowCost 2) (interpMeasure γ t) μ₂ := by
  have hi := measurable_interpMap (X := X) t
  set D := ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(γ : Measure (X × X)) with hD_def
  have hD : 0 ≤ D := integral_nonneg fun z ↦ by positivity
  have hγ1 : (γ : Measure (X × X)).map Prod.fst = μ₁ := hγ.1.1
  have hγ2 : (γ : Measure (X × X)).map Prod.snd = μ₂ := hγ.1.2
  have hIt := integrable_norm_sq_interpMeasure h₁ h₂ hγ.1 ht0 ht1
  have hid : (γ.map fun z : X × X ↦ (z.1, z.2)) = γ := Subtype.ext Measure.map_id'
  have hW12 := wassersteinPow_two_toReal_eq (m := γ) measurable_fst measurable_snd
    (hid.symm ▸ hγ) h₁ h₂
  have hW1t := wassersteinPow_two_toReal_le (m := γ) (μ := μ₁) (ν := interpMeasure γ t)
    measurable_fst hi hγ1 rfl h₁ hIt
  have hWt2 := wassersteinPow_two_toReal_le (m := γ) (μ := interpMeasure γ t) (ν := μ₂)
    hi measurable_snd rfl hγ2 hIt h₂
  simp_rw [norm_fst_sub_interpMap_sq] at hW1t
  simp_rw [norm_interpMap_sub_snd_sq] at hWt2
  rw [integral_const_mul] at hW1t hWt2
  rw [toReal_wassersteinPow_two] at hW12 hW1t hWt2
  have htri := toReal_wasserstein_two_triangle h₁ hIt h₂ (μ := μ₁) (ν := interpMeasure γ t)
  set a := (wasserstein 2 μ₁ μ₂).toReal
  set b := (wasserstein 2 μ₁ (interpMeasure γ t)).toReal
  set c := (wasserstein 2 (interpMeasure γ t) μ₂).toReal
  have ha : a = Real.sqrt D := by
    have : a ^ 2 = D := hW12
    rw [← this, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hb : b ≤ t * Real.sqrt D := by
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hD]; exact hW1t
  have hc : (1 - t) * Real.sqrt D ≤ c := by linarith
  have hc2 : c ^ 2 = (1 - t) ^ 2 * D := by
    refine le_antisymm hWt2 ?_
    have := pow_le_pow_left₀ (by have := Real.sqrt_nonneg D; nlinarith) hc 2
    rwa [mul_pow, Real.sq_sqrt hD] at this
  -- the plan and its cost
  have hmap : (γ.map (interpPlanRight t) : ProbabilityMeasure (X × X)) =
      γ.map fun z ↦ (interpMap t z, z.2) := rfl
  have hint := integrable_norm_sub_sq hi measurable_snd (integrable_norm_sq_comp hi rfl hIt)
    (integrable_norm_sq_comp measurable_snd hγ2 h₂) (m := (γ : Measure (X × X)))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hmap, ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hi measurable_snd]; rfl
  · rw [hmap, ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hi measurable_snd, hγ2]
  · rw [hmap, planCost_map_eq_ofReal_integral hi measurable_snd hint]
    simp_rw [norm_interpMap_sub_snd_sq]
    rw [integral_const_mul, ← hc2, ← toReal_wassersteinPow_two, ENNReal.ofReal_toReal
      (wassersteinPow_ne_top (by norm_num) (hasFiniteMoment_two_of_integrable hIt)
        (hasFiniteMoment_two_of_integrable h₂))]
    rfl


/-- **Proposition 7.3.1, uniqueness**: if `μ¹² ∈ Γ_o(μ¹, μ²)` and `t ∈ (0, 1)`, a 3-plan `μ_t` with
`(π¹²)_# μ_t = μ¹²` is determined by `(π_t^{1→2}, π³)_# μ_t`: two such plans with the same image agree.
In particular the lift (7.3.8) is unique. The image need not be optimal. The proof writes `μ_t` as
the image of that plan under `(y, z) ↦ (((y − t r(y))/(1 − t), r(y)), z)`, where `r` is the optimal map
from `μ_t^{1→2}` to `μ²` given by Lemma 7.2.1. -/
theorem plan_lift_unique {μ₁ μ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ‖x‖ ^ 2) (μ₂ : Measure X))
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ optimalPlans (distPowCost 2) μ₁ μ₂) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {ρ ρ' : ProbabilityMeasure ((X × X) × X)}
    (hρ1 : (ρ : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρ'1 : (ρ' : Measure ((X × X) × X)).map Prod.fst = γ)
    (hρρ' : (ρ : Measure ((X × X) × X)).map (fun w ↦ (interpMap t w.1, w.2)) =
      (ρ' : Measure ((X × X) × X)).map (fun w ↦ (interpMap t w.1, w.2))) : ρ = ρ' := by
  have hi := measurable_interpMap (X := X) t
  -- the geodesic through `μ¹²` and Lemma 7.2.1
  let W₁ : Wasserstein X 2 := ⟨μ₁, hasFiniteMoment_two_of_integrable h₁⟩
  let W₂ : Wasserstein X 2 := ⟨μ₂, hasFiniteMoment_two_of_integrable h₂⟩
  have hγ' : γ ∈ optimalPlans (distPowCost 2) W₁.toProbabilityMeasure W₂.toProbabilityMeasure := hγ
  have hgeo := isGeodesicBetween_interpWasserstein hγ'
  obtain ⟨-, μt₁, -, r, -, hr, -, -, -, -, -, huniq, hgraph, -, -, -, -⟩ :=
    geodesic_interior_optimalPlans (by norm_num : (1 : ℝ) < 2) hgeo.1 ht
  have hc1 : (interpWasserstein (Fact.out : (1 : ℝ) ≤ 2) hγ'.1 1).toProbabilityMeasure = μ₂ := by
    rw [hgeo.2.2]
  have hSig : γ.map (interpPlanRight t) = graphPlan (interpMeasure γ t) r := by
    rw [show graphPlan (interpMeasure γ t) r = μt₁ from hgraph.symm]
    refine huniq _ ?_
    rw [hc1]
    exact map_interpPlanRight_mem_optimalPlans h₁ h₂ hγ ht.1.le ht.2.le
  -- `μ¹²`-almost everywhere, `x₂ = r(π_t(x₁, x₂))`
  have hS : MeasurableSet {q : X × X | q.2 = r q.1} :=
    measurableSet_eq_fun measurable_snd (hr.comp measurable_fst)
  have hgr : ∀ᵐ q ∂((interpMeasure γ t : Measure X).map fun y ↦ (y, r y)), q.2 = r q.1 :=
    (ae_map_iff (measurable_id.prodMk hr).aemeasurable hS).2 (Eventually.of_forall fun y ↦ rfl)
  have hSig' : (γ : Measure (X × X)).map (fun z ↦ (interpMap t z, z.2)) =
      (interpMeasure γ t : Measure X).map fun y ↦ (y, r y) :=
    congrArg ProbabilityMeasure.toMeasure hSig
  rw [← hSig'] at hgr
  have hγae := (ae_map_iff (hi.prodMk measurable_snd).aemeasurable hS).1 hgr
  -- the inverse map
  set Ψ : X × X → (X × X) × X := fun q ↦ (((1 - t)⁻¹ • (q.1 - t • r q.1), r q.1), q.2) with hΨ_def
  have hΨ : Measurable Ψ := by
    simp only [hΨ_def]
    fun_prop
  have hh : Measurable fun w : (X × X) × X ↦ (interpMap t w.1, w.2) :=
    (hi.comp measurable_fst).prodMk measurable_snd
  have hrep : ∀ σ : ProbabilityMeasure ((X × X) × X),
      (σ : Measure ((X × X) × X)).map Prod.fst = γ →
      (σ : Measure ((X × X) × X)) =
        ((σ : Measure ((X × X) × X)).map (fun w ↦ (interpMap t w.1, w.2))).map Ψ := by
    intro σ hσ
    have hae : ∀ᵐ w ∂(σ : Measure ((X × X) × X)), w.1.2 = r (interpMap t w.1) := by
      rw [← hσ] at hγae
      exact ae_of_ae_map measurable_fst.aemeasurable hγae
    rw [Measure.map_map hΨ hh]
    conv_lhs => rw [← Measure.map_id (μ := (σ : Measure ((X × X) × X)))]
    refine Measure.map_congr ?_
    filter_upwards [hae] with w hw
    have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
    simp only [Function.comp_apply, id, hΨ_def, ← hw]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    simp only [interpMap, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]
  exact Subtype.ext ((hrep ρ hρ1).trans (hρρ' ▸ (hrep ρ' hρ'1).symm))

end Unique

end GradientFlows
