module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch5.NarrowTests
public import GradientFlows.Ch5.PlanTightness
public import GradientFlows.Ch5.Tightness

/-!
# AGS (6.0.1)–(6.0.2): the Monge and Kantorovich problems

Formalises `AGS-6.0.0` (pp. 133–134). For a cost `c : X × Y → [0, ∞]` and probability measures
`μ`, `ν`:

* `planCost c γ = ∫ c dγ`, the cost of a plan;
* `kantorovichCost c μ ν`, the infimum (6.0.2) of the cost over the plans `Γ(μ, ν)`;
* `optimalPlans c μ ν` (the book's `Γ_o(μ, ν)`), the plans attaining it;
* `mongeCost c μ ν`, the infimum (6.0.1) over measurable maps `t` with `t#μ = ν`.

On separable metric spaces in which every probability measure is tight (Radon spaces), the
infimum (6.0.2) is attained for every lower semicontinuous cost (`exists_mem_optimalPlans`): the
plans form a narrowly compact set (`AGS-5.2.2`) and the cost is narrowly lower semicontinuous.
The latter (`lowerSemicontinuous_lintegral`) holds on any pseudometric space: a lower
semicontinuous `c ≥ 0` is the increasing limit of the bounded Lipschitz functions
`x ↦ inf_y min (c y) k + k d(x, y)`, compare (5.1.4).

## Main definitions
* `GradientFlows.planCost`, `GradientFlows.kantorovichCost`, `GradientFlows.optimalPlans`,
  `GradientFlows.mongeCost`.

## Main theorems
* `GradientFlows.lowerSemicontinuous_lintegral` — `γ ↦ ∫ c dγ` is narrowly l.s.c. for l.s.c. `c ≥ 0`.
* `GradientFlows.exists_mem_optimalPlans` — existence of optimal plans.
* `GradientFlows.kantorovichCost_le_mongeCost` — (6.0.2) is a relaxation of (6.0.1).
-/

@[expose] public section

open MeasureTheory Filter Topology Set BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GradientFlows

section LowerSemicontinuity

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
/-- `infConv` is monotone in the function. -/
theorem infConv_mono_left {f g : Z → ℝ} {m : ℝ} (hm : ∀ y, m ≤ f y) (hfg : ∀ y, f y ≤ g y)
    {k : ℝ} (hk : 0 ≤ k) (x : Z) : infConv f k x ≤ infConv g k x := by
  have : Nonempty Z := ⟨x⟩
  exact ciInf_mono (bddBelow_range_infConv hm hk x) fun y ↦ by linarith [hfg y]

/-- The truncation `min (c x) k` as a real number. -/
noncomputable def truncReal (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) : ℝ := (min (c x) k).toReal

omit [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem truncReal_nonneg (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) : 0 ≤ truncReal c k x :=
  ENNReal.toReal_nonneg

omit [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem truncReal_le (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) : truncReal c k x ≤ k := by
  unfold truncReal
  calc (min (c x) k).toReal ≤ ((k : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (by simp) (min_le_right _ _)
    _ = k := by simp

omit [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem truncReal_mono (c : Z → ℝ≥0∞) {k l : ℕ} (hkl : k ≤ l) (x : Z) :
    truncReal c k x ≤ truncReal c l x :=
  ENNReal.toReal_mono (min_lt_of_right_lt (ENNReal.natCast_lt_top l)).ne
    (min_le_min_left _ (by exact_mod_cast hkl))

omit [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ofReal_truncReal (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) :
    ENNReal.ofReal (truncReal c k x) = min (c x) k :=
  ENNReal.ofReal_toReal (min_lt_of_right_lt (ENNReal.natCast_lt_top k)).ne

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem lowerSemicontinuous_truncReal {c : Z → ℝ≥0∞} (hc : LowerSemicontinuous c) (k : ℕ) :
    LowerSemicontinuous (truncReal c k) := by
  have hg : Continuous fun t : ℝ≥0∞ ↦ (min t k).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (continuous_id.min continuous_const)
      fun t ↦ (min_lt_of_right_lt (ENNReal.natCast_lt_top k)).ne
  have hmono : Monotone fun t : ℝ≥0∞ ↦ (min t k).toReal := fun s t hst ↦
    ENNReal.toReal_mono (min_lt_of_right_lt (ENNReal.natCast_lt_top k)).ne (min_le_min_right _ hst)
  exact hg.comp_lowerSemicontinuous hc hmono

/-- The `k`-th Lipschitz approximation from below of a lower semicontinuous `c ≥ 0`:
`x ↦ inf_y min (c y) k + k d(x, y)`. -/
noncomputable def lscApprox (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) : ℝ := infConv (truncReal c k) k x

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem lscApprox_nonneg (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) : 0 ≤ lscApprox c k x :=
  le_infConv (truncReal_nonneg c k) k.cast_nonneg x

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem lscApprox_le_truncReal (c : Z → ℝ≥0∞) (k : ℕ) (x : Z) :
    lscApprox c k x ≤ truncReal c k x :=
  infConv_le (truncReal_nonneg c k) k.cast_nonneg x

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem lscApprox_mono (c : Z → ℝ≥0∞) : Monotone (lscApprox c) := by
  refine monotone_nat_of_le_succ fun k x ↦ ?_
  calc lscApprox c k x ≤ infConv (truncReal c (k + 1)) k x :=
        infConv_mono_left (truncReal_nonneg c k) (truncReal_mono c k.le_succ) k.cast_nonneg x
    _ ≤ lscApprox c (k + 1) x := by
        unfold lscApprox
        exact infConv_mono (truncReal_nonneg c (k + 1)) k.cast_nonneg (by push_cast; linarith) x

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem lipschitzWith_lscApprox (c : Z → ℝ≥0∞) (k : ℕ) :
    LipschitzWith (k : ℝ≥0) (lscApprox c k) := by
  have := lipschitzWith_infConv (f := truncReal c k) (truncReal_nonneg c k) (k : ℝ≥0)
  rw [NNReal.coe_natCast] at this
  exact this

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
/-- The approximations increase to `c`. -/
theorem iSup_ofReal_lscApprox {c : Z → ℝ≥0∞} (hc : LowerSemicontinuous c) (x : Z) :
    ⨆ k, ENNReal.ofReal (lscApprox c k x) = c x := by
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · calc ENNReal.ofReal (lscApprox c k x) ≤ ENNReal.ofReal (truncReal c k x) :=
          ENNReal.ofReal_le_ofReal (lscApprox_le_truncReal c k x)
      _ = min (c x) k := ofReal_truncReal c k x
      _ ≤ c x := min_le_left _ _
  · -- for each level `K`, the approximations eventually exceed any value below `min (c x) K`
    have hK : ∀ K : ℕ, min (c x) K ≤ ⨆ k, ENNReal.ofReal (lscApprox c k x) := by
      intro K
      have ht := tendsto_infConv (f := truncReal c K) (truncReal_nonneg c K)
        (lowerSemicontinuous_truncReal hc K x)
      have ht' : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (infConv (truncReal c K) k x)) atTop
          (𝓝 (ENNReal.ofReal (truncReal c K x))) := (ENNReal.continuous_ofReal.tendsto _).comp ht
      rw [← ofReal_truncReal c K x]
      refine le_of_tendsto' ht' fun k ↦ ?_
      calc ENNReal.ofReal (infConv (truncReal c K) k x)
          ≤ ENNReal.ofReal (lscApprox c (max k K) x) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc infConv (truncReal c K) k x ≤ infConv (truncReal c (max k K)) k x :=
                  infConv_mono_left (truncReal_nonneg c K)
                    (truncReal_mono c (le_max_right _ _)) k.cast_nonneg x
              _ ≤ lscApprox c (max k K) x :=
                  infConv_mono (truncReal_nonneg c _) k.cast_nonneg
                    (by exact_mod_cast le_max_left _ _) x
        _ ≤ ⨆ k, ENNReal.ofReal (lscApprox c k x) := le_iSup (fun k ↦ ENNReal.ofReal (lscApprox c k x)) (max k K)
    calc c x = c x ⊓ ⨆ K : ℕ, (K : ℝ≥0∞) := by rw [ENNReal.iSup_natCast, inf_top_eq]
      _ = ⨆ K : ℕ, c x ⊓ (K : ℝ≥0∞) := inf_iSup_eq _ _
      _ ≤ ⨆ k, ENNReal.ofReal (lscApprox c k x) := iSup_le hK

/-- The approximation as a bounded continuous function. -/
noncomputable def lscApproxBCF (c : Z → ℝ≥0∞) (k : ℕ) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (lscApprox c k)
    (lipschitzWith_lscApprox c k).continuous k fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lscApprox_nonneg c k x)]
      exact (lscApprox_le_truncReal c k x).trans (truncReal_le c k x)

/-- **Narrow lower semicontinuity of the cost**: for a lower semicontinuous `c ≥ 0` on a
pseudometric space, `γ ↦ ∫ c dγ` is lower semicontinuous on probability measures. -/
theorem lowerSemicontinuous_lintegral {c : Z → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    LowerSemicontinuous fun γ : ProbabilityMeasure Z ↦ ∫⁻ z, c z ∂(γ : Measure Z) := by
  have hrep : ∀ γ : ProbabilityMeasure Z, ∫⁻ z, c z ∂(γ : Measure Z) =
      ⨆ k, ENNReal.ofReal (∫ z, lscApproxBCF c k z ∂(γ : Measure Z)) := by
    intro γ
    have hmeas : ∀ k, Measurable fun z ↦ ENNReal.ofReal (lscApprox c k z) := fun k ↦
      ENNReal.measurable_ofReal.comp (lipschitzWith_lscApprox c k).continuous.measurable
    have hmono : Monotone fun k z ↦ ENNReal.ofReal (lscApprox c k z) := fun k l hkl z ↦
      ENNReal.ofReal_le_ofReal (lscApprox_mono c hkl z)
    simp_rw [← iSup_ofReal_lscApprox hc]
    rw [lintegral_iSup hmeas hmono]
    refine iSup_congr fun k ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal ((lscApproxBCF c k).integrable _)
      (Eventually.of_forall fun z ↦ lscApprox_nonneg c k z)]
    rfl
  simp_rw [hrep]
  exact lowerSemicontinuous_iSup fun k ↦ (ENNReal.continuous_ofReal.comp
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)).lowerSemicontinuous

end LowerSemicontinuity

section Problems

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The cost `∫ c dγ` of a plan `γ`. -/
noncomputable def planCost (c : X × Y → ℝ≥0∞) (γ : ProbabilityMeasure (X × Y)) : ℝ≥0∞ :=
  ∫⁻ p, c p ∂(γ : Measure (X × Y))

/-- **Kantorovich's problem (6.0.2)**: the infimum of the cost over the plans with marginals
`μ`, `ν`. -/
noncomputable def kantorovichCost (c : X × Y → ℝ≥0∞) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) : ℝ≥0∞ :=
  ⨅ γ ∈ transportPlans μ ν, planCost c γ

/-- The optimal plans `Γ_o(μ, ν)`: plans attaining the infimum (6.0.2). -/
def optimalPlans (c : X × Y → ℝ≥0∞) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    Set (ProbabilityMeasure (X × Y)) :=
  {γ | γ ∈ transportPlans μ ν ∧ planCost c γ = kantorovichCost c μ ν}

/-- **Monge's problem (6.0.1)**: the infimum of `∫ c(x, t x) dμ` over measurable maps `t`
with `t#μ = ν` (`⊤` when there is none). -/
noncomputable def mongeCost (c : X × Y → ℝ≥0∞) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) : ℝ≥0∞ :=
  ⨅ (t : X → Y) (_ : Measurable t) (_ : (μ : Measure X).map t = ν),
    ∫⁻ x, c (x, t x) ∂(μ : Measure X)

theorem kantorovichCost_le_planCost {c : X × Y → ℝ≥0∞} {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν) :
    kantorovichCost c μ ν ≤ planCost c γ :=
  iInf₂_le γ hγ

theorem le_planCost_of_mem_optimalPlans {c : X × Y → ℝ≥0∞} {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ γ' : ProbabilityMeasure (X × Y)} (hγ : γ ∈ optimalPlans c μ ν)
    (hγ' : γ' ∈ transportPlans μ ν) : planCost c γ ≤ planCost c γ' :=
  hγ.2.symm ▸ kantorovichCost_le_planCost hγ'

/-- The plan induced by a map has the Monge cost of the map. -/
theorem planCost_graphPlan (c : X × Y → ℝ≥0∞) (hc : Measurable c) (μ : ProbabilityMeasure X)
    {t : X → Y} (ht : Measurable t) :
    planCost c (graphPlan μ t) = ∫⁻ x, c (x, t x) ∂(μ : Measure X) := by
  unfold planCost graphPlan
  simp only [ProbabilityMeasure.toMeasure_map]
  exact lintegral_map hc (measurable_id.prodMk ht : Measurable fun x ↦ (x, t x))

/-- **(6.0.2) relaxes (6.0.1)**: the Kantorovich cost is at most the Monge cost. -/
theorem kantorovichCost_le_mongeCost (c : X × Y → ℝ≥0∞) (hc : Measurable c)
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    kantorovichCost c μ ν ≤ mongeCost c μ ν := by
  refine le_iInf fun t ↦ le_iInf fun ht ↦ le_iInf fun htν ↦ ?_
  rw [← planCost_graphPlan c hc μ ht]
  have hmem := graphPlan_mem_transportPlans μ ht.aemeasurable
  refine kantorovichCost_le_planCost ⟨hmem.1, hmem.2.trans ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  exact htν

end Problems

section Existence

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [SecondCountableTopology X] in
/-- The cost of plans is narrowly lower semicontinuous. -/
theorem lowerSemicontinuous_planCost {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    LowerSemicontinuous (planCost c) :=
  lowerSemicontinuous_lintegral hc

/-- **Existence of optimal plans** (AGS p. 133): on Radon spaces, for every lower semicontinuous
cost `c ≥ 0` the infimum (6.0.2) is attained. -/
theorem exists_mem_optimalPlans (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) : (optimalPlans c μ ν).Nonempty := by
  have hK := isCompact_transportPlans μ ν (hX.isTight _) (hY.isTight _)
  have hlsc : LowerSemicontinuousOn (planCost c) (transportPlans μ ν) :=
    (lowerSemicontinuous_planCost hc).lowerSemicontinuousOn _
  obtain ⟨γ, hγ, hmin⟩ := hlsc.exists_isMinOn (transportPlans_nonempty μ ν) hK
  exact ⟨γ, hγ, le_antisymm (le_iInf₂ fun γ' hγ' ↦ isMinOn_iff.1 hmin γ' hγ')
    (kantorovichCost_le_planCost hγ)⟩

end Existence

end GradientFlows
