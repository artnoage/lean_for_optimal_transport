module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch7.Curvature
public import GradientFlows.Ch7.Optimality

/-!
# AGS Example 7.3.3: the curvature inequality can be strict

* `twoPoint a b`: the measure `(δ_a + δ_b)/2`; its push-forwards and integrals.
* `twoPoint_mem_optimalPlans`: a two-point plan `xᵢ ↦ yᵢ` with `⟨x₂ − x₁, y₂ − y₁⟩ ≥ 0` is optimal for `W_2`
  (its support lies in the subdifferential of a maximum of two affine functions), and
  `toReal_wassersteinPow_two_twoPoint` computes its cost.
* `example_7_3_3`: the numbers of Example 7.3.3 in `ℝ²`, and strict inequality in (7.3.12).
* `example_7_3_3_unique_geodesic`: every geodesic between the two laws follows the stated trajectories.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Two-point measures -/

section TwoPoint

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The uniform measure `(δ_a + δ_b)/2`. -/
noncomputable def twoPoint (a b : Ω) : ProbabilityMeasure Ω :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b), ⟨by
    rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, smul_eq_mul,
      one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩⟩

theorem toMeasure_twoPoint (a b : Ω) :
    (twoPoint a b : Measure Ω) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b) := rfl

theorem map_twoPoint {f : Ω → Ω'} (hf : Measurable f) (a b : Ω) :
    (twoPoint a b).map f = twoPoint (f a) (f b) := by
  refine Subtype.ext ?_
  change ((twoPoint a b : Measure Ω)).map f = (twoPoint (f a) (f b) : Measure Ω')
  rw [toMeasure_twoPoint, toMeasure_twoPoint, Measure.map_smul, Measure.map_add _ _ hf,
    Measure.map_dirac' hf, Measure.map_dirac' hf]
  exact hf.aemeasurable

theorem lintegral_twoPoint {f : Ω → ℝ≥0∞} (hf : Measurable f) (a b : Ω) :
    ∫⁻ x, f x ∂(twoPoint a b : Measure Ω) = (2 : ℝ≥0∞)⁻¹ * (f a + f b) := by
  rw [toMeasure_twoPoint, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' a hf,
    lintegral_dirac' b hf, smul_eq_mul]

end TwoPoint

section TwoPointPlans

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Optimal two-point plans**: if `⟨x₂ − x₁, y₂ − y₁⟩ ≥ 0`, the plan sending `xᵢ` to `yᵢ` is optimal
for `W_2` between `(δ_{x₁} + δ_{x₂})/2` and `(δ_{y₁} + δ_{y₂})/2`. Its support lies in the
subdifferential of `max(⟨·, y₁⟩, ⟨·, y₂⟩ + ⟨x₂, y₁ − y₂⟩)` (Remark 7.1.2). -/
theorem twoPoint_mem_optimalPlans {x₁ x₂ y₁ y₂ : X} (h : 0 ≤ ⟪x₂ - x₁, y₂ - y₁⟫) :
    twoPoint (x₁, y₁) (x₂, y₂) ∈
      optimalPlans (distPowCost 2) (twoPoint x₁ x₂) (twoPoint y₁ y₂) := by
  set Γ : Set (X × X) := {(x₁, y₁), (x₂, y₂)}
  have hγ : twoPoint (x₁, y₁) (x₂, y₂) ∈ transportPlans (twoPoint x₁ x₂) (twoPoint y₁ y₂) :=
    ⟨congrArg ProbabilityMeasure.toMeasure (map_twoPoint measurable_fst _ _),
      congrArg ProbabilityMeasure.toMeasure (map_twoPoint measurable_snd _ _)⟩
  have hfull : ∀ᵐ z ∂(twoPoint (x₁, y₁) (x₂, y₂) : Measure (X × X)), z ∈ Γ := by
    have hS : MeasurableSet {z : X × X | z ∉ Γ} := (Set.toFinite Γ).measurableSet.compl
    rw [ae_iff, toMeasure_twoPoint, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS]
    simp [Γ]
  set c₂ : ℝ := ⟪x₂, y₁ - y₂⟫
  set φ : X → EReal := fun z ↦ ((max ⟪z, y₁⟫ (⟪z, y₂⟫ + c₂) : ℝ) : EReal)
  have h' := h
  simp only [inner_sub_left, inner_sub_right] at h'
  have hc₂ : c₂ = ⟪x₂, y₁⟫ - ⟪x₂, y₂⟫ := inner_sub_right _ _ _
  have hsub : ∀ z ∈ Γ, IsSubgradient φ z.1 z.2 := by
    rintro z (rfl | rfl)
    · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ ?_⟩
      simp only [φ]
      rw [max_eq_left (by rw [hc₂]; linarith), ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_sub_right, real_inner_comm y₁ w, real_inner_comm y₁ x₁]
      exact (le_of_eq (by ring)).trans (le_max_left _ _)
    · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun w ↦ ?_⟩
      simp only [φ]
      rw [max_eq_right (by rw [hc₂]; linarith), ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_sub_right, real_inner_comm y₂ w, real_inner_comm y₂ x₂]
      exact (le_of_eq (by ring)).trans (le_max_right _ _)
  exact mem_optimalPlans_of_cMonotone_continuous (continuous_distPowCost 2)
    (distPowCost_ne_top (by norm_num)) hγ hfull
    (cMonotone_distPowCost_two_iff.2 (cyclicallyMonotone_of_subgradient hsub))

/-- The `W_2²` distance between two-point measures paired as in `twoPoint_mem_optimalPlans`. -/
theorem toReal_wassersteinPow_two_twoPoint {x₁ x₂ y₁ y₂ : X} (h : 0 ≤ ⟪x₂ - x₁, y₂ - y₁⟫) :
    (wassersteinPow 2 (twoPoint x₁ x₂) (twoPoint y₁ y₂)).toReal =
      (‖x₁ - y₁‖ ^ 2 + ‖x₂ - y₂‖ ^ 2) / 2 := by
  rw [wassersteinPow, ← (twoPoint_mem_optimalPlans h).2, planCost,
    lintegral_twoPoint (measurable_distPowCost 2)]
  simp only [distPowCost, edist_rpow_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat]
  ring

end TwoPointPlans

/-! ### Example 7.3.3 -/

section Example

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **Example 7.3.3**: the inequality (7.3.12) of Theorem 7.3.2 can be strict. In `ℝ²` let
`μ¹ = (δ_{(1,1)} + δ_{(5,3)})/2`, `μ² = (δ_{(−1,1)} + δ_{(−5,3)})/2`, `μ³ = (δ_{(0,0)} + δ_{(0,−4)})/2`,
and let `μ¹²` be the optimal plan pairing `(1,1)` with `(−5,3)` and `(5,3)` with `(−1,1)`. Then
`W₂²(μ¹, μ²) = 40`, `W₂²(μ¹, μ³) = W₂²(μ², μ³) = 30` and `W₂²(μ¹²_{1/2}, μ³) = 24 > 30/2 + 30/2 − 40/4`. -/
theorem example_7_3_3 :
    let μ₁ : ProbabilityMeasure E2 := twoPoint !₂[1, 1] !₂[5, 3]
    let μ₂ : ProbabilityMeasure E2 := twoPoint !₂[-5, 3] !₂[-1, 1]
    let μ₃ : ProbabilityMeasure E2 := twoPoint !₂[0, 0] !₂[0, -4]
    let γ : ProbabilityMeasure (E2 × E2) := twoPoint (!₂[1, 1], !₂[-5, 3]) (!₂[5, 3], !₂[-1, 1])
    γ ∈ optimalPlans (distPowCost 2) μ₁ μ₂ ∧
      (wassersteinPow 2 μ₁ μ₂).toReal = 40 ∧ (wassersteinPow 2 μ₁ μ₃).toReal = 30 ∧
      (wassersteinPow 2 μ₂ μ₃).toReal = 30 ∧
      (wassersteinPow 2 (interpMeasure γ (1 / 2)) μ₃).toReal = 24 ∧
      (1 - 1 / 2) * (wassersteinPow 2 μ₁ μ₃).toReal + 1 / 2 * (wassersteinPow 2 μ₂ μ₃).toReal -
          1 / 2 * (1 - 1 / 2) * (wassersteinPow 2 μ₁ μ₂).toReal <
        (wassersteinPow 2 (interpMeasure γ (1 / 2)) μ₃).toReal := by
  intro μ₁ μ₂ μ₃ γ
  have hγ : γ ∈ optimalPlans (distPowCost 2) μ₁ μ₂ :=
    twoPoint_mem_optimalPlans (by norm_num [PiLp.inner_apply, Fin.sum_univ_two])
  have h12 : (wassersteinPow 2 μ₁ μ₂).toReal = 40 := by
    rw [toReal_wassersteinPow_two_twoPoint (by norm_num [PiLp.inner_apply, Fin.sum_univ_two]),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  -- `μ¹` to `μ³` pairs `(1,1)` with `(0,−4)`; swap the points of `μ³`
  have hμ₃ : μ₃ = twoPoint !₂[0, -4] !₂[0, 0] := by
    refine Subtype.ext ?_
    change (2 : ℝ≥0∞)⁻¹ • (Measure.dirac _ + Measure.dirac _) =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac _ + Measure.dirac _)
    rw [add_comm]
  have h13 : (wassersteinPow 2 μ₁ μ₃).toReal = 30 := by
    rw [hμ₃, toReal_wassersteinPow_two_twoPoint
        (by norm_num [PiLp.inner_apply, Fin.sum_univ_two]),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  have h23 : (wassersteinPow 2 μ₂ μ₃).toReal = 30 := by
    rw [toReal_wassersteinPow_two_twoPoint (by norm_num [PiLp.inner_apply, Fin.sum_univ_two]),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  have hmid : interpMeasure γ (1 / 2) = twoPoint !₂[-2, 2] !₂[2, 2] := by
    rw [interpMeasure, map_twoPoint (measurable_interpMap _)]
    congr 1 <;> ext i <;> fin_cases i <;> simp [interpMap] <;> norm_num
  have h3 : (wassersteinPow 2 (interpMeasure γ (1 / 2)) μ₃).toReal = 24 := by
    rw [hmid, toReal_wassersteinPow_two_twoPoint
        (by norm_num [PiLp.inner_apply, Fin.sum_univ_two]),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two]
  refine ⟨hγ, h12, h13, h23, h3, ?_⟩
  rw [h12, h13, h23, h3]
  norm_num

/-- The two trajectories in AGS Example 7.3.3, p. 163, give the only constant-speed geodesic
between the stated endpoint laws. Uniqueness concerns the interval `[0, 1]`. Written by codex. -/
theorem example_7_3_3_unique_geodesic (c : ℝ → Wasserstein E2 2)
    (h₀ : (c 0).toProbabilityMeasure = twoPoint !₂[1, 1] !₂[5, 3])
    (h₁ : (c 1).toProbabilityMeasure = twoPoint !₂[-5, 3] !₂[-1, 1]) :
    EVIPaper.Sec2.IsGeodesic c ↔ ∀ t ∈ Icc (0 : ℝ) 1, (c t).toProbabilityMeasure =
      twoPoint !₂[1 - 6 * t, 1 + 2 * t] !₂[5 - 6 * t, 3 - 2 * t] := by
  let γ : ProbabilityMeasure (E2 × E2) := twoPoint (!₂[1, 1], !₂[-5, 3]) (!₂[5, 3], !₂[-1, 1])
  have hγ : γ ∈ optimalPlans (distPowCost 2) (c 0).toProbabilityMeasure (c 1).toProbabilityMeasure := by
    rw [h₀, h₁]
    exact example_7_3_3.1
  have hcurve (t : ℝ) : interpMeasure γ t =
      twoPoint !₂[1 - 6 * t, 1 + 2 * t] !₂[5 - 6 * t, 3 - 2 * t] := by
    rw [interpMeasure, map_twoPoint (measurable_interpMap _)]
    congr 1 <;> ext i <;> fin_cases i <;> simp [interpMap] <;> ring
  constructor
  · intro hc
    -- Extending both affine trajectories back to time −1 makes the original start a midpoint.
    let a : E2 := !₂[7, -1]
    let b : E2 := !₂[11, 5]
    have hmoment : HasFiniteMoment 2 (twoPoint a b : Measure E2) := by
      refine ⟨a, ?_⟩
      rw [lintegral_twoPoint (by fun_prop)]
      exact ENNReal.mul_lt_top (by norm_num)
        (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
    let μext : Wasserstein E2 2 := ⟨twoPoint a b, hmoment⟩
    let γext : ProbabilityMeasure (E2 × E2) := twoPoint (a, !₂[-5, 3]) (b, !₂[-1, 1])
    have hext : γext ∈ optimalPlans (distPowCost 2)
        μext.toProbabilityMeasure (c 1).toProbabilityMeasure := by
      rw [h₁]
      exact twoPoint_mem_optimalPlans (by norm_num [a, b, PiLp.inner_apply, Fin.sum_univ_two])
    let d := interpWasserstein (μ := μext) (ν := c 1) (by norm_num : (1 : ℝ) ≤ 2) hext.1
    have hd : EVIPaper.Sec2.IsGeodesicBetween d μext (c 1) :=
      isGeodesicBetween_interpWasserstein hext
    have hmid : (d (1 / 2)).toProbabilityMeasure = (c 0).toProbabilityMeasure := by
      rw [h₀]
      change (twoPoint (a, !₂[-5, 3]) (b, !₂[-1, 1])).map (interpMap (1 / 2)) = _
      rw [map_twoPoint (measurable_interpMap _)]
      congr 1 <;> ext i <;> fin_cases i <;> norm_num [interpMap, a, b]
    obtain ⟨_, η, _, _, _, _, _, _, _, _, _, huniq, _⟩ :=
      geodesic_interior_optimalPlans (by norm_num : (1 : ℝ) < 2) hd.1 (t := 1 / 2)
        (by constructor <;> norm_num)
    rw [hmid, hd.2.2] at huniq
    obtain ⟨π, hπ, hcπ⟩ :=
      exists_optimalPlan_eq_interp_of_isGeodesic (by norm_num : (1 : ℝ) < 2) hc
    have heq : π = γ := (huniq π hπ).trans (huniq γ hγ).symm
    intro t ht
    rw [hcπ t ht, heq, hcurve]
  · intro he
    have hgeo := (isGeodesicBetween_iff_exists_optimalPlan (μ₀ := c 0) (μ₁ := c 1)
      (by norm_num : (1 : ℝ) < 2)).2 ⟨γ, hγ, fun t ht ↦ (he t ht).trans (hcurve t).symm⟩
    exact hgeo.1

end Example

end GradientFlows
