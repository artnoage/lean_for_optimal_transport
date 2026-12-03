module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Injectivity
public import GradientFlows.Ch5.Gluing
public import GradientFlows.Ch5.UnifIntegrable

/-!
# AGS §7.1: the Wasserstein distance

For `p ≥ 1` and a separable metric space `X` with the Radon property, the `p`-Wasserstein distance

  `W_p(μ, ν) = (min {∫ d(x, y)^p dγ : γ ∈ Γ(μ, ν)})^{1/p}`   (7.1.1)

is an extended metric on the Borel probability measures, finite on `P_p(X)`.

* `distPowCost p`: the cost `d(x, y)^p`.
* `wassersteinPow p μ ν = W_p(μ, ν)^p` (Chapter 6's `kantorovichCost`), `wasserstein p μ ν`.
* `wasserstein_triangle`: gluing two optimal plans (Remark 5.3.3) and Minkowski's inequality.
* `eq_of_wassersteinPow_eq_zero`, `wassersteinPow_ne_top`.
* `Wasserstein X p`: the measures with finite `p`-moment, a `MetricSpace` for `W_p`.
* `wasserstein_map_le` (7.1.6), `wassersteinPow_eq_of_graphPlan` (7.1.5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace GradientFlows

/-! ### The cost `d(x, y)^p` -/

section Cost

variable {X : Type*} [PseudoEMetricSpace X]

/-- The cost `d(x, y)^p`. -/
noncomputable def distPowCost (p : ℝ) (z : X × X) : ℝ≥0∞ := edist z.1 z.2 ^ p

theorem distPowCost_comp_swap (p : ℝ) :
    (distPowCost p : X × X → ℝ≥0∞) ∘ Prod.swap = distPowCost p := by
  funext z; simp [distPowCost, edist_comm]

theorem continuous_distPowCost (p : ℝ) :
    Continuous (distPowCost p : X × X → ℝ≥0∞) :=
  (ENNReal.continuous_rpow_const (y := p)).comp continuous_edist |>.congr fun _ ↦ by
    simp [distPowCost]

theorem distPowCost_self {p : ℝ} (hp : 0 < p) (x : X) : distPowCost p (x, x) = 0 := by
  simp [distPowCost, ENNReal.zero_rpow_of_pos hp]

end Cost

theorem distPowCost_ne_top {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 ≤ p) (z : X × X) :
    distPowCost p z ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg hp (edist_ne_top _ _)

theorem ofReal_dist_rpow {X : Type*} [PseudoMetricSpace X] {p : ℝ} (hp : 0 ≤ p) (x y : X) :
    ENNReal.ofReal (dist x y ^ p) = edist x y ^ p := by
  rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]

/-! ### The distance -/

section Distance

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

/-- `W_p(μ, ν)^p`, the minimal cost (7.1.1), in `[0, ∞]`. -/
noncomputable def wassersteinPow (p : ℝ) (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  kantorovichCost (distPowCost p) μ ν

/-- The `p`-Wasserstein distance `W_p(μ, ν)` (7.1.1), in `[0, ∞]`. -/
noncomputable def wasserstein (p : ℝ) (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  wassersteinPow p μ ν ^ (1 / p)

theorem measurable_distPowCost (p : ℝ) : Measurable (distPowCost p : X × X → ℝ≥0∞) :=
  (continuous_distPowCost p).measurable

omit [SeparableSpace X] [BorelSpace X] in
theorem wasserstein_rpow (hp : 0 < p) (μ ν : ProbabilityMeasure X) :
    wasserstein p μ ν ^ p = wassersteinPow p μ ν := by
  rw [wasserstein, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem wassersteinPow_comm (μ ν : ProbabilityMeasure X) :
    wassersteinPow p ν μ = wassersteinPow p μ ν := by
  have h := kantorovichCost_swap (measurable_distPowCost (X := X) p) μ ν
  rwa [distPowCost_comp_swap] at h

theorem wasserstein_comm (μ ν : ProbabilityMeasure X) :
    wasserstein p ν μ = wasserstein p μ ν := by
  rw [wasserstein, wasserstein, wassersteinPow_comm]

theorem wassersteinPow_self (hp : 0 < p) (μ : ProbabilityMeasure X) : wassersteinPow p μ μ = 0 := by
  have hγ := graphPlan_mem_transportPlans μ (r := id) aemeasurable_id
  have hid : μ.map id = μ := Subtype.ext (by simp)
  rw [hid] at hγ
  refine le_antisymm ((kantorovichCost_le_planCost hγ).trans (le_of_eq ?_)) bot_le
  rw [planCost_graphPlan _ (measurable_distPowCost p) μ measurable_id]
  simp [distPowCost_self hp]

theorem wasserstein_self (hp : 0 < p) (μ : ProbabilityMeasure X) : wasserstein p μ μ = 0 := by
  rw [wasserstein, wassersteinPow_self hp, ENNReal.zero_rpow_of_pos (by positivity)]

omit [SeparableSpace X] [BorelSpace X] in
theorem wasserstein_le_planCost (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    {γ : ProbabilityMeasure (X × X)} (hγ : γ ∈ transportPlans μ ν) :
    wasserstein p μ ν ≤ planCost (distPowCost p) γ ^ (1 / p) :=
  ENNReal.rpow_le_rpow (kantorovichCost_le_planCost hγ) (by positivity)

/-- **The triangle inequality** (p. 151): glue an optimal plan from `μ₁` to `μ₂` with one from
`μ₂` to `μ₃` (Lemma 5.3.2, Remark 5.3.3), and apply Minkowski's inequality in `L^p`. -/
theorem wasserstein_triangle (hX : RadonSpace X) (hp : 1 ≤ p) (μ₁ μ₂ μ₃ : ProbabilityMeasure X) :
    wasserstein p μ₁ μ₃ ≤ wasserstein p μ₁ μ₂ + wasserstein p μ₂ μ₃ := by
  have hp0 : 0 < p := by linarith
  have hc := measurable_distPowCost (X := X) p
  obtain ⟨α, hα⟩ := exists_mem_optimalPlans hX hX (continuous_distPowCost p).lowerSemicontinuous
    μ₁ μ₂
  obtain ⟨β, hβ⟩ := exists_mem_optimalPlans hX hX (continuous_distPowCost p).lowerSemicontinuous
    μ₂ μ₃
  have hm : (α : Measure (X × X)).snd = (β : Measure (X × X)).fst := hα.1.2.trans hβ.1.1.symm
  have htα : IsTightMeasureSet {(α : Measure (X × X)).fst} := by
    rw [hα.1.1]; exact hX.isTight _
  have htβ : IsTightMeasureSet {(β : Measure (X × X)).snd} := by
    rw [hβ.1.2]; exact hX.isTight _
  set ρ := (exists_composition_gluing α β hm htα htβ).choose with hρ_def
  have hρ : IsAdjacentPlanGluing ρ.toMeasure α β :=
    (exists_composition_gluing α β hm htα htβ).choose_spec.1
  have hγ := composePlans_mem_transportPlans α β hm htα htβ
  have h1 : α.map Prod.fst = μ₁ := Subtype.ext hα.1.1
  have h3 : β.map Prod.snd = μ₃ := Subtype.ext hβ.1.2
  rw [h1, h3] at hγ
  have hcost : planCost (distPowCost p) (composePlans α β hm htα htβ) =
      ∫⁻ w, edist w.1.1 w.2 ^ p ∂(ρ : Measure ((X × X) × X)) := by
    rw [planCost, composePlans, ProbabilityMeasure.toMeasure_map,
      lintegral_map hc (measurable_fst.prodMap measurable_id)]
    rfl
  have hα' : ∫⁻ w, edist w.1.1 w.1.2 ^ p ∂(ρ : Measure ((X × X) × X)) = wassersteinPow p μ₁ μ₂ := by
    rw [wassersteinPow, ← hα.2, planCost, ← hρ.1, Measure.fst,
      lintegral_map hc measurable_fst]
    rfl
  have hβ' : ∫⁻ w, edist w.1.2 w.2 ^ p ∂(ρ : Measure ((X × X) × X)) = wassersteinPow p μ₂ μ₃ := by
    rw [wassersteinPow, ← hβ.2, planCost, ← hρ.2,
      lintegral_map hc (measurable_snd.prodMap measurable_id)]
    rfl
  have hmono : ∫⁻ w, edist w.1.1 w.2 ^ p ∂(ρ : Measure ((X × X) × X)) ≤
      ∫⁻ w, ((fun w : (X × X) × X ↦ edist w.1.1 w.1.2) + fun w : (X × X) × X ↦ edist w.1.2 w.2) w ^ p
        ∂(ρ : Measure ((X × X) × X)) :=
    lintegral_mono fun w ↦ ENNReal.rpow_le_rpow (edist_triangle _ _ _) hp0.le
  have hmink := ENNReal.lintegral_Lp_add_le
    (μ := (ρ : Measure ((X × X) × X)))
    (f := fun w : (X × X) × X ↦ edist w.1.1 w.1.2) (g := fun w : (X × X) × X ↦ edist w.1.2 w.2)
    (continuous_edist.comp (continuous_fst.fst.prodMk continuous_fst.snd)).measurable.aemeasurable
    (continuous_edist.comp (continuous_fst.snd.prodMk continuous_snd)).measurable.aemeasurable hp
  rw [hα', hβ'] at hmink
  calc wasserstein p μ₁ μ₃
      ≤ planCost (distPowCost p) (composePlans α β hm htα htβ) ^ (1 / p) :=
        wasserstein_le_planCost hp0 hγ
    _ ≤ (∫⁻ w, ((fun w : (X × X) × X ↦ edist w.1.1 w.1.2) + fun w : (X × X) × X ↦ edist w.1.2 w.2) w ^ p
          ∂(ρ : Measure ((X × X) × X))) ^ (1 / p) := by
        rw [hcost]; exact ENNReal.rpow_le_rpow hmono (by positivity)
    _ ≤ _ := hmink

/-- **`W_p(μ, ν) = 0` only if `μ = ν`**: an optimal plan of zero cost lives on the diagonal. -/
theorem eq_of_wassersteinPow_eq_zero (hX : RadonSpace X) (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    (h : wassersteinPow p μ ν = 0) : μ = ν := by
  obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hX (continuous_distPowCost p).lowerSemicontinuous
    μ ν
  have h0 : planCost (distPowCost p) γ = 0 := hγ.2.trans h
  rw [planCost, lintegral_eq_zero_iff (measurable_distPowCost p)] at h0
  have hdiag : (Prod.fst : X × X → X) =ᵐ[(γ : Measure (X × X))] Prod.snd := by
    filter_upwards [h0] with z hz
    have hz' : edist z.1 z.2 ^ p = 0 := hz
    rw [ENNReal.rpow_eq_zero_iff] at hz'
    rcases hz' with ⟨hz', -⟩ | ⟨-, hp'⟩
    · exact edist_eq_zero.1 hz'
    · exact absurd hp' (not_lt.2 hp.le)
  apply Subtype.ext
  change (μ : Measure X) = (ν : Measure X)
  rw [← hγ.1.1, ← hγ.1.2, Measure.fst, Measure.snd]
  exact Measure.map_congr hdiag

theorem eq_of_wasserstein_eq_zero (hX : RadonSpace X) (hp : 0 < p) {μ ν : ProbabilityMeasure X}
    (h : wasserstein p μ ν = 0) : μ = ν := by
  refine eq_of_wassersteinPow_eq_zero hX hp ?_
  rw [← wasserstein_rpow hp, h, ENNReal.zero_rpow_of_pos hp]

omit [SeparableSpace X] [BorelSpace X] in
/-- A finite `p`-moment around one point is finite around every point. -/
theorem lintegral_edist_rpow_lt_top (hp : 1 ≤ p) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMoment p μ) (x₁ : X) : ∫⁻ x, edist x x₁ ^ p ∂μ < ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨x₀, hx₀⟩ := hμ
  simp only [ofReal_dist_rpow hp0] at hx₀
  calc ∫⁻ x, edist x x₁ ^ p ∂μ
      ≤ ∫⁻ x, 2 ^ (p - 1) * (edist x x₀ ^ p + edist x₀ x₁ ^ p) ∂μ :=
        lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (edist_triangle x x₀ x₁) hp0).trans
          (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    _ = 2 ^ (p - 1) * (∫⁻ x, edist x x₀ ^ p ∂μ + edist x₀ x₁ ^ p) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
        (ENNReal.add_lt_top.2 ⟨hx₀, ENNReal.rpow_lt_top_of_nonneg hp0 (edist_ne_top _ _)⟩)

/-- **`W_p` is finite on `P_p(X)`**: the product plan has finite cost. -/
theorem wassersteinPow_ne_top (hp : 1 ≤ p) {μ ν : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) (hν : HasFiniteMoment p (ν : Measure X)) :
    wassersteinPow p μ ν ≠ ⊤ := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨x₀, -⟩ := id hμ
  let π : ProbabilityMeasure (X × X) := ⟨(μ : Measure X).prod (ν : Measure X), inferInstance⟩
  have hπ : π ∈ transportPlans μ ν := ⟨Measure.fst_prod, Measure.snd_prod⟩
  refine ne_top_of_le_ne_top ?_ (kantorovichCost_le_planCost hπ)
  have hf : Measurable fun x : X ↦ edist x x₀ ^ p :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  have hbound : planCost (distPowCost p) π ≤
      2 ^ (p - 1) * (∫⁻ x, edist x x₀ ^ p ∂(μ : Measure X) + ∫⁻ y, edist y x₀ ^ p ∂(ν : Measure X)) := by
    calc planCost (distPowCost p) π
        ≤ ∫⁻ z, 2 ^ (p - 1) * (edist z.1 x₀ ^ p + edist z.2 x₀ ^ p)
            ∂((μ : Measure X).prod (ν : Measure X)) := by
          refine lintegral_mono fun z ↦ ?_
          refine (ENNReal.rpow_le_rpow ((edist_triangle z.1 x₀ z.2).trans_eq
            (by rw [edist_comm x₀ z.2])) hp0).trans ?_
          exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ = 2 ^ (p - 1) * (∫⁻ x, edist x x₀ ^ p ∂(μ : Measure X) +
            ∫⁻ y, edist y x₀ ^ p ∂(ν : Measure X)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
            lintegral_add_left (f := fun z : X × X ↦ edist z.1 x₀ ^ p) (hf.comp measurable_fst)]
          congr 2
          · rw [← Measure.fst_prod (μ := (μ : Measure X)) (ν := (ν : Measure X)), Measure.fst,
              lintegral_map hf measurable_fst]
            simp
          · rw [← Measure.snd_prod (μ := (μ : Measure X)) (ν := (ν : Measure X)), Measure.snd,
              lintegral_map hf measurable_snd]
            simp
  refine ne_top_of_le_ne_top ?_ hbound
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_ne_top.2 ⟨(lintegral_edist_rpow_lt_top hp hμ x₀).ne,
      (lintegral_edist_rpow_lt_top hp hν x₀).ne⟩)

theorem wasserstein_ne_top (hp : 1 ≤ p) {μ ν : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) (hν : HasFiniteMoment p (ν : Measure X)) :
    wasserstein p μ ν ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 (by linarith)) (wassersteinPow_ne_top hp hμ hν)

/-- **(7.1.6)**: `W_p(r_# μ, s_# μ) ≤ ‖d(r, s)‖_{L^p(μ)}` for Borel `r, s`. -/
theorem wasserstein_map_le (hp : 0 < p) (μ : ProbabilityMeasure X) {r s : X → X}
    (hr : Measurable r) (hs : Measurable s) :
    wasserstein p (μ.map r) (μ.map s) ≤ (∫⁻ x, edist (r x) (s x) ^ p ∂(μ : Measure X)) ^ (1 / p) := by
  have hγ : μ.map (fun x ↦ (r x, s x)) ∈ transportPlans (μ.map r) (μ.map s) :=
    ⟨Measure.fst_map_prodMk hr hs, Measure.snd_map_prodMk hr hs⟩
  refine (wasserstein_le_planCost hp hγ).trans_eq ?_
  rw [planCost, ProbabilityMeasure.toMeasure_map,
    lintegral_map (measurable_distPowCost p) (hr.prodMk hs)]
  rfl

/-- **(7.1.5)**: if the plan induced by `r` is optimal, `W_p(μ, r_# μ)^p = ∫ d(x, r x)^p dμ`. -/
theorem wassersteinPow_eq_of_graphPlan {μ ν : ProbabilityMeasure X} {r : X → X}
    (hr : Measurable r) (hopt : graphPlan μ r ∈ optimalPlans (distPowCost p) μ ν) :
    wassersteinPow p μ ν = ∫⁻ x, edist x (r x) ^ p ∂(μ : Measure X) := by
  rw [wassersteinPow, ← hopt.2, planCost_graphPlan _ (measurable_distPowCost p) μ hr]
  rfl

/-- **`Γ_o(μ, ν)` is narrowly compact** (p. 152): a closed subset of the compact set of plans. -/
theorem isCompact_optimalPlans (hX : RadonSpace X) (μ ν : ProbabilityMeasure X) :
    IsCompact (optimalPlans (distPowCost p) μ ν) := by
  have hK := isCompact_transportPlans μ ν (hX.isTight _) (hX.isTight _)
  have hclosed : IsClosed {γ : ProbabilityMeasure (X × X) |
      planCost (distPowCost p) γ ≤ kantorovichCost (distPowCost p) μ ν} :=
    (lowerSemicontinuous_planCost (show Continuous (distPowCost p : X × X → ℝ≥0∞) from
      continuous_distPowCost p).lowerSemicontinuous).isClosed_preimage _
  have heq : optimalPlans (distPowCost p) μ ν = transportPlans μ ν ∩
      {γ | planCost (distPowCost p) γ ≤ kantorovichCost (distPowCost p) μ ν} :=
    Set.ext fun γ ↦ ⟨fun h ↦ ⟨h.1, h.2.le⟩,
      fun h ↦ ⟨h.1, le_antisymm h.2 (kantorovichCost_le_planCost h.1)⟩⟩
  rw [heq]
  exact hK.inter_right hclosed

end Distance

/-! ### Convex combinations of plans -/

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The convex combination `t γ₁ + (1 − t) γ₂` of two probability measures. -/
noncomputable def mixProb (t : ℝ≥0) (ht : t ≤ 1) (γ₁ γ₂ : ProbabilityMeasure Ω) :
    ProbabilityMeasure Ω :=
  ⟨(t : ℝ≥0∞) • (γ₁ : Measure Ω) + ((1 - t : ℝ≥0) : ℝ≥0∞) • (γ₂ : Measure Ω),
    ⟨by rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.coe_add, add_tsub_cancel_of_le ht,
      ENNReal.coe_one]⟩⟩

theorem toMeasure_mixProb (t : ℝ≥0) (ht : t ≤ 1) (γ₁ γ₂ : ProbabilityMeasure Ω) :
    (mixProb t ht γ₁ γ₂ : Measure Ω) =
      (t : ℝ≥0∞) • (γ₁ : Measure Ω) + ((1 - t : ℝ≥0) : ℝ≥0∞) • (γ₂ : Measure Ω) := rfl

theorem smul_add_smul_self (t : ℝ≥0) (ht : t ≤ 1) (m : Measure Ω) :
    (t : ℝ≥0∞) • m + ((1 - t : ℝ≥0) : ℝ≥0∞) • m = m := by
  rw [← add_smul, ← ENNReal.coe_add, add_tsub_cancel_of_le ht, ENNReal.coe_one, one_smul]

end Mixture

/-- **`Γ_o(μ, ν)` is convex** (p. 152): for any cost, a convex combination of optimal plans is
optimal. -/
theorem mixProb_mem_optimalPlans {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ₁ γ₂ : ProbabilityMeasure (X × Y)} (h₁ : γ₁ ∈ optimalPlans c μ ν)
    (h₂ : γ₂ ∈ optimalPlans c μ ν) (t : ℝ≥0) (ht : t ≤ 1) :
    mixProb t ht γ₁ γ₂ ∈ optimalPlans c μ ν := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ((mixProb t ht γ₁ γ₂ : Measure (X × Y))).map Prod.fst = μ
    rw [toMeasure_mixProb, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul]
    have e1 : (γ₁ : Measure (X × Y)).map Prod.fst = μ := h₁.1.1
    have e2 : (γ₂ : Measure (X × Y)).map Prod.fst = μ := h₂.1.1
    rw [e1, e2, smul_add_smul_self t ht]
    all_goals exact measurable_fst.aemeasurable
  · change ((mixProb t ht γ₁ γ₂ : Measure (X × Y))).map Prod.snd = ν
    rw [toMeasure_mixProb, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul]
    have e1 : (γ₁ : Measure (X × Y)).map Prod.snd = ν := h₁.1.2
    have e2 : (γ₂ : Measure (X × Y)).map Prod.snd = ν := h₂.1.2
    rw [e1, e2, smul_add_smul_self t ht]
    all_goals exact measurable_snd.aemeasurable
  · rw [planCost, toMeasure_mixProb, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure]
    change (t : ℝ≥0∞) * planCost c γ₁ + ((1 - t : ℝ≥0) : ℝ≥0∞) * planCost c γ₂ = _
    rw [h₁.2, h₂.2, ← add_mul, ← ENNReal.coe_add, add_tsub_cancel_of_le ht, ENNReal.coe_one,
      one_mul]

/-! ### The space `P_p(X)` -/

/-- `P_p(X)`: the Borel probability measures with finite `p`-moment (5.1.22), with the
`p`-Wasserstein distance. -/
structure Wasserstein (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] (p : ℝ) where
  /-- The underlying probability measure. -/
  toProbabilityMeasure : ProbabilityMeasure X
  /-- Its `p`-moment is finite. -/
  hasFiniteMoment : HasFiniteMoment p (toProbabilityMeasure : Measure X)

namespace Wasserstein

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ}

omit [SeparableSpace X] [BorelSpace X] in
theorem ext' {μ ν : Wasserstein X p} (h : μ.toProbabilityMeasure = ν.toProbabilityMeasure) :
    μ = ν := by
  cases μ; cases ν; cases h; rfl

variable [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]

/-- The extended metric `W_p` on `P_p(X)`. -/
@[reducible] noncomputable def emetricSpace : EMetricSpace (Wasserstein X p) where
  edist μ ν := wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure
  edist_self μ := wasserstein_self (by linarith [hp.out]) _
  edist_comm μ ν := wasserstein_comm _ _
  edist_triangle μ ν ρ := wasserstein_triangle hX.out hp.out _ _ _
  eq_of_edist_eq_zero h := ext' (eq_of_wasserstein_eq_zero hX.out (by linarith [hp.out]) h)

/-- **`(P_p(X), W_p)` is a metric space** (§7.1). -/
noncomputable instance : MetricSpace (Wasserstein X p) :=
  @EMetricSpace.toMetricSpace _ emetricSpace fun μ ν ↦
    wasserstein_ne_top hp.out μ.hasFiniteMoment ν.hasFiniteMoment

theorem edist_eq (μ ν : Wasserstein X p) :
    edist μ ν = wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure := rfl

theorem dist_eq (μ ν : Wasserstein X p) :
    dist μ ν = (wasserstein p μ.toProbabilityMeasure ν.toProbabilityMeasure).toReal := rfl

end Wasserstein

instance {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Fact (RadonSpace X) := ⟨radonSpace_of_polishSpace⟩

instance : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

instance : Fact (1 ≤ (2 : ℝ)) := ⟨one_le_two⟩

end GradientFlows
