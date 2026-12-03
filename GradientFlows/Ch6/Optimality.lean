module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Duality

/-!
# AGS Theorem 6.1.4, necessity: optimal plans live on c-monotone sets

For a lower semicontinuous cost `c : X × Y → [0, ∞]` on Radon spaces, an optimal plan `γ` with
finite cost is concentrated on a c-monotone Borel set on which `c` is finite
(`exists_cMonotone_of_mem_optimalPlans`); for continuous `c` (possibly taking the value `∞`) the
support of `γ` is c-monotone (`cMonotone_support_of_mem_optimalPlans'`).

The proof is the book's: by the duality (6.1.1) there are admissible bounded continuous pairs
`(ϕₙ, ψₙ)` with `∫ ϕₙ dμ + ∫ ψₙ dν > ∫ c dγ − 2⁻ⁿ`. The gaps `gₙ = c − ϕₙ ⊕ ψₙ ≥ 0` have
`∫ gₙ dγ < 2⁻ⁿ`, so `∑ gₙ < ∞` γ-a.e. (this replaces the book's a.e.-convergent subsequence). On
`Γ = {c < ∞, ∑ gₙ < ∞}`, `gₙ → 0`, and summing `ϕₙ(xᵢ) + ψₙ(y_{σ i}) ≤ c(xᵢ, y_{σ i})` gives
c-monotonicity in the limit.

## Main theorems
* `GradientFlows.integral_fst_add_snd` — `∫ (ϕ ⊕ ψ) dγ = ∫ ϕ dμ + ∫ ψ dν`.
* `GradientFlows.exists_cMonotone_of_mem_optimalPlans` — necessity in Theorem 6.1.4.
* `GradientFlows.cMonotone_support_of_mem_optimalPlans'` — continuous costs: `supp γ` is c-monotone.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric BoundedContinuousFunction
open scoped ENNReal NNReal

namespace GradientFlows

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [SecondCountableTopology X] in
/-- Integrating `ϕ(x) + ψ(y)` against a plan. -/
theorem integral_fst_add_snd {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν) (ϕ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) :
    ∫ z, (ϕ z.1 + ψ z.2) ∂(γ : Measure (X × Y)) =
      ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) := by
  have hfst : (γ : Measure (X × Y)).map Prod.fst = (μ : Measure X) := hγ.1
  have hsnd : (γ : Measure (X × Y)).map Prod.snd = (ν : Measure Y) := hγ.2
  have hi1 : Integrable (fun z : X × Y ↦ ϕ z.1) (γ : Measure (X × Y)) :=
    (ϕ.compContinuous ⟨Prod.fst, continuous_fst⟩).integrable _
  have hi2 : Integrable (fun z : X × Y ↦ ψ z.2) (γ : Measure (X × Y)) :=
    (ψ.compContinuous ⟨Prod.snd, continuous_snd⟩).integrable _
  rw [integral_add hi1 hi2, ← hfst, ← hsnd,
    integral_map measurable_fst.aemeasurable ϕ.continuous.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable]

/-- **Necessity in Theorem 6.1.4**: an optimal plan of finite cost is concentrated on a
c-monotone Borel set on which `c` is finite. -/
theorem exists_cMonotone_of_mem_optimalPlans (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ optimalPlans c μ ν)
    (hcost : planCost c γ ≠ ⊤) :
    ∃ Γ : Set (X × Y), MeasurableSet Γ ∧ (γ : Measure (X × Y)) Γᶜ = 0 ∧ CMonotone c Γ ∧
      ∀ z ∈ Γ, c z ≠ ⊤ := by
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  have hcm : Measurable c := hc.measurable
  set k₀ : ℝ := (planCost c γ).toReal with hk₀
  have hK : (kantorovichCost c μ ν : EReal) = (k₀ : EReal) := by
    rw [← hγ.2, hk₀, EReal.coe_ennreal_toReal hcost]
  have hdual := kantorovichCost_eq_iSup hX hY hc μ ν
  -- an almost maximizing sequence with summable gaps
  have hpair : ∀ n : ℕ, ∃ ϕ : X →ᵇ ℝ, ∃ ψ : Y →ᵇ ℝ,
      (∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)) ∧
      k₀ - (1 / 2 : ℝ) ^ n < ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) := by
    intro n
    have hlt : ((k₀ - (1 / 2 : ℝ) ^ n : ℝ) : EReal) < (kantorovichCost c μ ν : EReal) := by
      rw [hK]; exact EReal.coe_lt_coe_iff.2 (by have := pow_pos (one_half_pos (α := ℝ)) n; linarith)
    rw [hdual] at hlt
    obtain ⟨ϕ, hϕ⟩ := lt_iSup_iff.1 hlt
    obtain ⟨ψ, hψ⟩ := lt_iSup_iff.1 hϕ
    obtain ⟨hadm, hv⟩ := lt_iSup_iff.1 hψ
    exact ⟨ϕ, ψ, hadm, EReal.coe_lt_coe_iff.1 hv⟩
  choose ϕs ψs hadm hval using hpair
  set g : ℕ → X × Y → ℝ := fun n z ↦ (c z).toReal - (ϕs n z.1 + ψs n z.2) with hgdef
  have hgm : ∀ n, Measurable (g n) := fun n ↦
    (hcm.ennreal_toReal).sub (((ϕs n).continuous.comp continuous_fst).add
      ((ψs n).continuous.comp continuous_snd)).measurable
  have hcfin : ∀ᵐ z ∂γm, c z < ⊤ := ae_lt_top hcm hcost
  have hgnn : ∀ n, ∀ z, c z ≠ ⊤ → 0 ≤ g n z := fun n z hz ↦ by
    have := hadm n z.1 z.2
    rw [← EReal.coe_ennreal_toReal hz, EReal.coe_le_coe_iff] at this
    simp only [hgdef]; linarith
  have hcint : Integrable (fun z ↦ (c z).toReal) γm :=
    integrable_toReal_of_lintegral_ne_top hcm.aemeasurable hcost
  have hpint : ∀ n, Integrable (fun z : X × Y ↦ ϕs n z.1 + ψs n z.2) γm := fun n ↦
    (((ϕs n).compContinuous ⟨Prod.fst, continuous_fst⟩).integrable γm).add
      (((ψs n).compContinuous ⟨Prod.snd, continuous_snd⟩).integrable γm)
  have hgint : ∀ n, ∫ z, g n z ∂γm < (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hsum := integral_fst_add_snd hγ.1 (ϕs n) (ψs n)
    show ∫ z, ((c z).toReal - (ϕs n z.1 + ψs n z.2)) ∂γm < _
    rw [integral_sub hcint (hpint n), hsum, integral_toReal hcm.aemeasurable hcfin]
    have := hval n
    simp only [planCost] at hk₀
    rw [← hγm] at hk₀
    linarith
  have hglint : ∀ n, ∫⁻ z, ENNReal.ofReal (g n z) ∂γm ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · calc ENNReal.ofReal (∫ z, g n z ∂γm) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            ENNReal.ofReal_le_ofReal (hgint n).le
        _ = (2⁻¹ : ℝ≥0∞) ^ n := by
            rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
              ENNReal.ofReal_ofNat]
    · exact hcint.sub (hpint n)
    · filter_upwards [hcfin] with z hz using hgnn n z hz.ne
  have htsum : ∫⁻ z, ∑' n, ENNReal.ofReal (g n z) ∂γm ≠ ⊤ := by
    rw [lintegral_tsum (μ := γm) (f := fun n z ↦ ENNReal.ofReal (g n z))
      fun n ↦ (ENNReal.measurable_ofReal.comp (hgm n)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hglint)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (by norm_num)
  set Γ : Set (X × Y) := {z | c z < ⊤ ∧ ∑' n, ENNReal.ofReal (g n z) < ⊤} with hΓdef
  have hΓm : MeasurableSet Γ :=
    (measurableSet_lt hcm measurable_const).inter (measurableSet_lt
      (Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (hgm n)) measurable_const)
  have hΓae : γm Γᶜ = 0 := by
    have : ∀ᵐ z ∂γm, z ∈ Γ := by
      filter_upwards [hcfin, ae_lt_top (Measurable.tsum fun n ↦
        ENNReal.measurable_ofReal.comp (hgm n)) htsum] with z h1 h2 using ⟨h1, h2⟩
    exact ae_iff.1 this
  -- on `Γ` the gaps tend to zero
  have hgto : ∀ z ∈ Γ, Tendsto (fun n ↦ g n z) atTop (𝓝 0) := fun z hz ↦ by
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.2.ne
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simp only [ENNReal.toReal_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (hgnn n z hz.1.ne)
  refine ⟨Γ, hΓm, hΓae, ?_, fun z hz ↦ hz.1.ne⟩
  intro n p hp σ
  set S := ∑ i, c ((p i).1, (p (σ i)).2)
  rcases eq_or_ne S ⊤ with hS | hS
  · rw [hS]; exact le_top
  have hterm : ∀ i, c ((p i).1, (p (σ i)).2) ≠ ⊤ := fun i ↦
    (ENNReal.sum_ne_top.1 hS) i (Finset.mem_univ i)
  have hpfin : ∀ i, c (p i) ≠ ⊤ := fun i ↦ (hp i).1.ne
  rw [← ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ hpfin i) hS,
    ENNReal.toReal_sum (fun i _ ↦ hpfin i), ENNReal.toReal_sum (fun i _ ↦ hterm i)]
  -- for every `k`: `∑ c(pᵢ) ≤ ∑ c(xᵢ, y_{σ i}) + ∑ gₖ(pᵢ)`
  have hk : ∀ k, ∑ i, (c (p i)).toReal ≤
      ∑ i, (c ((p i).1, (p (σ i)).2)).toReal + ∑ i, g k (p i) := fun k ↦ by
    have hadm' : ∀ i, ϕs k (p i).1 + ψs k (p (σ i)).2 ≤ (c ((p i).1, (p (σ i)).2)).toReal :=
      fun i ↦ by
        have := hadm k (p i).1 (p (σ i)).2
        rwa [← EReal.coe_ennreal_toReal (hterm i), EReal.coe_le_coe_iff] at this
    have hre : ∑ i, ψs k (p (σ i)).2 = ∑ i, ψs k (p i).2 :=
      Equiv.sum_comp σ (fun i ↦ ψs k (p i).2)
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hadm' i
    rw [Finset.sum_add_distrib, hre] at h1
    simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hlim : Tendsto (fun k ↦ ∑ i, (c ((p i).1, (p (σ i)).2)).toReal + ∑ i, g k (p i)) atTop
      (𝓝 (∑ i, (c ((p i).1, (p (σ i)).2)).toReal + 0)) := by
    refine tendsto_const_nhds.add ?_
    rw [show (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun i _ ↦ hgto (p i) (hp i)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim hk

/-- **Theorem 6.1.4, necessity for continuous costs**: for a continuous cost
`c : X × Y → [0, ∞]`, the support of an optimal plan of finite cost is c-monotone. -/
theorem cMonotone_support_of_mem_optimalPlans' (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : Continuous c) {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ optimalPlans c μ ν)
    (hcost : planCost c γ ≠ ⊤) : CMonotone c (γ : Measure (X × Y)).support := by
  obtain ⟨Γ, -, hΓ0, hΓ, -⟩ :=
    exists_cMonotone_of_mem_optimalPlans hX hY hc.lowerSemicontinuous hγ hcost
  refine (hΓ.closure hc).mono fun z hz ↦ ?_
  rw [mem_closure_iff_nhds]
  intro U hU
  have hpos := (Measure.mem_support_iff_forall z).1 hz U hU
  by_contra hne
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  exact hpos.ne' (measure_mono_null (fun w hw ↦ hne.subset_compl_right hw) hΓ0)

end GradientFlows
