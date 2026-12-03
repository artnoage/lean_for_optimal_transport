module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Sufficiency

/-!
# Maximal Kantorovich potentials: AGS Theorem 6.1.5 and Remark 6.1.6

* **Duality over integrable pairs.** (6.1.1) is a supremum over bounded continuous pairs, but the
  maximizing pairs of Theorems 6.1.4–6.1.5 are only integrable. Every admissible integrable pair is
  below the Kantorovich cost (`ofReal_integral_add_integral_le_kantorovichCost`), so by
  `kantorovichCost_eq_iSup` the supremum over integrable pairs has the same value; it is that
  supremum which is attained.
* `IsMaximalKantorovichPotential` (AGS p. 139): a Borel `ϕ ∈ L¹(μ)` with `ϕ^c ∈ L¹(ν)` whose pair
  `(ϕ, ϕ^c)` attains the Kantorovich cost.
* **Theorem 6.1.5.** Existence of a c-concave maximal potential
  (`exists_isMaximalKantorovichPotential`), the identity (6.1.7) along every optimal plan
  (`IsMaximalKantorovichPotential.ae_add_cTransform_eq`), and the converse
  (`mem_optimalPlans_of_ae_add_cTransform_eq`). The converse assumes only a Borel `ϕ ∈ L¹(μ)`:
  that `ϕ^c` is `ν`-measurable follows from (6.1.7) by disintegration, and `(ϕ^c)⁻ ∈ L¹(ν)` from
  `c ≥ 0`; no integrability of `ϕ^c` is assumed.
* **Remark 6.1.6.** (6.1.8) implies (6.1.3)–(6.1.4)
  (`pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top`), and `c ≤ a ⊕ b` with integrable `a`,
  `b` implies (6.1.8) (`lintegral_prod_ne_top_of_le_add`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace GradientFlows

section Remark

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable function with finite integral against a probability measure is finite on a set of
positive measure. -/
theorem pos_measure_lt_top_of_lintegral_ne_top {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] {g : α → ℝ≥0∞} (hg : Measurable g) (hint : ∫⁻ a, g a ∂m ≠ ⊤) :
    0 < m {a | g a < ⊤} := by
  have hae : ∀ᵐ a ∂m, g a < ⊤ := ae_lt_top hg hint
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨a, h1, h2⟩ := (hae.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
  exact h2 h1

/-- **Remark 6.1.6**, first part: (6.1.8) implies (6.1.3) and (6.1.4). -/
theorem pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top {c : X × Y → ℝ≥0∞}
    (hc : Measurable c) (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (h : ∫⁻ z, c z ∂(μ.prod ν) ≠ ⊤) :
    0 < μ {x | ∫⁻ y, c (x, y) ∂ν < ⊤} ∧ 0 < ν {y | ∫⁻ x, c (x, y) ∂μ < ⊤} := by
  refine ⟨pos_measure_lt_top_of_lintegral_ne_top hc.lintegral_prod_right' ?_,
    pos_measure_lt_top_of_lintegral_ne_top hc.lintegral_prod_left' ?_⟩
  · rwa [lintegral_prod _ hc.aemeasurable] at h
  · rwa [lintegral_prod_symm _ hc.aemeasurable] at h

/-- **Remark 6.1.6**, second part: `c ≤ a ⊕ b` with `a ∈ L¹(μ)`, `b ∈ L¹(ν)` implies (6.1.8). -/
theorem lintegral_prod_ne_top_of_le_add {c : X × Y → ℝ≥0∞} (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν] {a : X → ℝ} {b : Y → ℝ}
    (ha : Integrable a μ) (hb : Integrable b ν)
    (h : ∀ x y, c (x, y) ≤ ENNReal.ofReal (a x + b y)) :
    ∫⁻ z, c z ∂(μ.prod ν) ≠ ⊤ := by
  have ha' : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal (a z.1)) (μ.prod ν) :=
    ha.aemeasurable.ennreal_ofReal.comp_fst
  have hb' : AEMeasurable (fun z : X × Y ↦ ENNReal.ofReal (b z.2)) (μ.prod ν) :=
    hb.aemeasurable.ennreal_ofReal.comp_snd
  have h1 : ∫⁻ z : X × Y, ENNReal.ofReal (a z.1) ∂(μ.prod ν) = ∫⁻ x, ENNReal.ofReal (a x) ∂μ := by
    rw [lintegral_prod _ ha']
    simp [lintegral_const, measure_univ]
  have h2 : ∫⁻ z : X × Y, ENNReal.ofReal (b z.2) ∂(μ.prod ν) = ∫⁻ y, ENNReal.ofReal (b y) ∂ν := by
    rw [lintegral_prod_symm _ hb']
    simp [lintegral_const, measure_univ]
  refine ne_top_of_le_ne_top ?_
    (lintegral_mono fun z ↦ (h z.1 z.2).trans ENNReal.ofReal_add_le)
  rw [lintegral_add_left' ha', h1, h2]
  exact ENNReal.add_ne_top.2 ⟨ha.lintegral_lt_top.ne, hb.lintegral_lt_top.ne⟩

end Remark

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] in
/-- The null-Lagrangian identity for integrable functions of one variable each. -/
theorem integral_fst_add_snd_of_integrable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν) {ϕ : X → ℝ} {ψ : Y → ℝ}
    (hϕ : Integrable ϕ (μ : Measure X)) (hψ : Integrable ψ (ν : Measure Y)) :
    ∫ z, (ϕ z.1 + ψ z.2) ∂(γ : Measure (X × Y)) =
      ∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y) := by
  have h1 : ((γ : Measure (X × Y)).map Prod.fst) = μ := hγ.1
  have h2 : ((γ : Measure (X × Y)).map Prod.snd) = ν := hγ.2
  have i1 : Integrable (fun z : X × Y ↦ ϕ z.1) (γ : Measure (X × Y)) :=
    (h1 ▸ hϕ).comp_measurable measurable_fst
  have i2 : Integrable (fun z : X × Y ↦ ψ z.2) (γ : Measure (X × Y)) :=
    (h2 ▸ hψ).comp_measurable measurable_snd
  rw [integral_add i1 i2, ← h1, ← h2,
    integral_map measurable_fst.aemeasurable (h1 ▸ hϕ.aestronglyMeasurable),
    integral_map measurable_snd.aemeasurable (h2 ▸ hψ.aestronglyMeasurable)]

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] in
/-- **Weak duality for integrable pairs**: an admissible pair in `L¹(μ) × L¹(ν)` is below the cost
of every plan. -/
theorem ofReal_integral_add_integral_le_planCost {c : X × Y → ℝ≥0∞} {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν)
    {ϕ : X → ℝ} {ψ : Y → ℝ} (hϕ : Integrable ϕ (μ : Measure X)) (hψ : Integrable ψ (ν : Measure Y))
    (hadm : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)) :
    ENNReal.ofReal (∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y)) ≤ planCost c γ := by
  have h1 : ((γ : Measure (X × Y)).map Prod.fst) = μ := hγ.1
  have h2 : ((γ : Measure (X × Y)).map Prod.snd) = ν := hγ.2
  have i1 : Integrable (fun z : X × Y ↦ ϕ z.1) (γ : Measure (X × Y)) :=
    (h1 ▸ hϕ).comp_measurable measurable_fst
  have i2 : Integrable (fun z : X × Y ↦ ψ z.2) (γ : Measure (X × Y)) :=
    (h2 ▸ hψ).comp_measurable measurable_snd
  rw [← integral_fst_add_snd_of_integrable hγ hϕ hψ]
  refine (ofReal_integral_le_lintegral_ofReal' (i1.add i2)).trans (lintegral_mono fun z ↦ ?_)
  by_cases hz : c z = ⊤
  · rw [hz]; exact le_top
  · have h := hadm z.1 z.2
    rw [Prod.mk.eta, ← EReal.coe_ennreal_toReal hz, EReal.coe_le_coe_iff] at h
    rw [← ENNReal.ofReal_toReal hz]
    exact ENNReal.ofReal_le_ofReal h

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] in
/-- **Weak duality for integrable pairs**, with the Kantorovich cost. With
`kantorovichCost_eq_iSup` it shows that (6.1.1) has the same value over integrable pairs. -/
theorem ofReal_integral_add_integral_le_kantorovichCost {c : X × Y → ℝ≥0∞}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {ϕ : X → ℝ} {ψ : Y → ℝ}
    (hϕ : Integrable ϕ (μ : Measure X)) (hψ : Integrable ψ (ν : Measure Y))
    (hadm : ∀ x y, ((ϕ x + ψ y : ℝ) : EReal) ≤ c (x, y)) :
    ENNReal.ofReal (∫ x, ϕ x ∂(μ : Measure X) + ∫ y, ψ y ∂(ν : Measure Y)) ≤
      kantorovichCost c μ ν :=
  le_iInf₂ fun _ hγ ↦ ofReal_integral_add_integral_le_planCost hγ hϕ hψ hadm

/-- **Maximal Kantorovich potential** (AGS p. 139): a Borel `ϕ`, finite and integrable for `μ`,
whose c-transform is finite and integrable for `ν`, such that `(ϕ, ϕ^c)` attains the (finite)
Kantorovich cost. Admissibility `ϕ ⊕ ϕ^c ≤ c` holds by construction (`add_cTransform_le`). -/
structure IsMaximalKantorovichPotential (c : X × Y → ℝ≥0∞) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (ϕ : X → EReal) : Prop where
  measurable : Measurable ϕ
  ae_ne : ∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤
  ae_ne_cTransform : ∀ᵐ y ∂(ν : Measure Y), cTransform c ϕ y ≠ ⊥ ∧ cTransform c ϕ y ≠ ⊤
  integrable : Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X)
  integrable_cTransform : Integrable (fun y ↦ (cTransform c ϕ y).toReal) (ν : Measure Y)
  cost_ne_top : kantorovichCost c μ ν ≠ ⊤
  integral_eq : ∫ x, (ϕ x).toReal ∂(μ : Measure X) + ∫ y, (cTransform c ϕ y).toReal ∂(ν : Measure Y)
    = (kantorovichCost c μ ν).toReal

/-- **Theorem 6.1.5**, existence of a c-concave maximal Kantorovich potential. -/
theorem exists_isMaximalKantorovichPotential (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (hfin : ∀ z, c z ≠ ⊤)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (h613 : 0 < (μ : Measure X) {x | ∫⁻ y, c (x, y) ∂(ν : Measure Y) < ⊤})
    (h614 : 0 < (ν : Measure Y) {y | ∫⁻ x, c (x, y) ∂(μ : Measure X) < ⊤})
    (hsup : kantorovichCost c μ ν ≠ ⊤) :
    ∃ ϕ : X → EReal, CConcave c ϕ ∧ IsMaximalKantorovichPotential c μ ν ϕ := by
  obtain ⟨γ, hγ⟩ := exists_mem_optimalPlans hX hY hc μ ν
  have hcost : planCost c γ ≠ ⊤ := by rw [hγ.2]; exact hsup
  obtain ⟨Γ, hΓm, hΓ0, hΓ, -⟩ := exists_cMonotone_of_mem_optimalPlans hX hY hc hγ hcost
  obtain ⟨-, -, ϕ, hcc, hm, h1, h2, hi1, hi2, heq⟩ :=
    mem_optimalPlans_of_cMonotone hX hY hc hfin h613 h614 hγ.1 hΓm hΓ0 hΓ
  exact ⟨ϕ, hcc, hm, h1, h2, hi1, hi2, hsup, by rw [heq, hγ.2]⟩

omit [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Admissibility of `(ϕ, ϕ^c)` at points where both are finite. -/
theorem toReal_add_toReal_cTransform_le {c : X × Y → ℝ≥0∞} (hfin : ∀ z, c z ≠ ⊤)
    {ϕ : X → EReal} {x : X} {y : Y} (h1 : ϕ x ≠ ⊥) (h2 : ϕ x ≠ ⊤) (h3 : cTransform c ϕ y ≠ ⊥)
    (h4 : cTransform c ϕ y ≠ ⊤) :
    (ϕ x).toReal + (cTransform c ϕ y).toReal ≤ (c (x, y)).toReal := by
  have h := add_cTransform_le c ϕ x y
  rw [← EReal.coe_toReal h2 h1, ← EReal.coe_toReal h4 h3, ← EReal.coe_add,
    ← EReal.coe_ennreal_toReal (hfin (x, y)), EReal.coe_le_coe_iff] at h
  exact h

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] in
/-- **Theorem 6.1.5, (6.1.7)**: a maximal Kantorovich potential satisfies
`ϕ(x) + ϕ^c(y) = c(x, y)` almost everywhere for every optimal plan. -/
theorem IsMaximalKantorovichPotential.ae_add_cTransform_eq {c : X × Y → ℝ≥0∞}
    (hcm : Measurable c) (hfin : ∀ z, c z ≠ ⊤) {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {ϕ : X → EReal} (hϕ : IsMaximalKantorovichPotential c μ ν ϕ)
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ optimalPlans c μ ν) :
    ∀ᵐ z ∂(γ : Measure (X × Y)), ϕ z.1 + cTransform c ϕ z.2 = c z := by
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  have h1 : γm.map Prod.fst = μ := hγ.1.1
  have h2 : γm.map Prod.snd = ν := hγ.1.2
  have i1 : Integrable (fun z : X × Y ↦ (ϕ z.1).toReal) γm :=
    (h1 ▸ hϕ.integrable).comp_measurable measurable_fst
  have i2 : Integrable (fun z : X × Y ↦ (cTransform c ϕ z.2).toReal) γm :=
    (h2 ▸ hϕ.integrable_cTransform).comp_measurable measurable_snd
  have hcost : planCost c γ ≠ ⊤ := by rw [hγ.2]; exact hϕ.cost_ne_top
  have ic : Integrable (fun z ↦ (c z).toReal) γm :=
    integrable_toReal_of_lintegral_ne_top hcm.aemeasurable hcost
  have hfa : ∀ᵐ z ∂γm, (ϕ z.1 ≠ ⊥ ∧ ϕ z.1 ≠ ⊤) ∧
      (cTransform c ϕ z.2 ≠ ⊥ ∧ cTransform c ϕ z.2 ≠ ⊤) :=
    (ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hϕ.ae_ne)).and
      (ae_of_ae_map measurable_snd.aemeasurable (h2 ▸ hϕ.ae_ne_cTransform))
  have hg0 : 0 ≤ᵐ[γm] fun z ↦ (c z).toReal - ((ϕ z.1).toReal + (cTransform c ϕ z.2).toReal) := by
    filter_upwards [hfa] with z hz
    have h := toReal_add_toReal_cTransform_le hfin hz.1.1 hz.1.2 hz.2.1 hz.2.2
    rw [Prod.mk.eta] at h
    simp only [Pi.zero_apply]
    linarith
  have ec : ∫ z, (c z).toReal ∂γm = (kantorovichCost c μ ν).toReal := by
    rw [integral_toReal hcm.aemeasurable (Eventually.of_forall fun z ↦ (hfin z).lt_top), ← hγ.2]
    rfl
  have hint0 : ∫ z, ((c z).toReal - ((ϕ z.1).toReal + (cTransform c ϕ z.2).toReal)) ∂γm = 0 := by
    have i12 : Integrable (fun z : X × Y ↦ (ϕ z.1).toReal + (cTransform c ϕ z.2).toReal) γm :=
      i1.add i2
    rw [integral_sub ic i12, integral_fst_add_snd_of_integrable hγ.1 hϕ.integrable
      hϕ.integrable_cTransform, ec, hϕ.integral_eq, sub_self]
  have hg := (integral_eq_zero_iff_of_nonneg_ae hg0 (ic.sub (i1.add i2))).1 hint0
  filter_upwards [hg, hfa] with z hz hf
  simp only [Pi.zero_apply] at hz
  rw [← EReal.coe_toReal hf.1.2 hf.1.1, ← EReal.coe_toReal hf.2.2 hf.2.1, ← EReal.coe_add,
    ← EReal.coe_ennreal_toReal (hfin z), EReal.coe_eq_coe_iff]
  linarith

/-- **Theorem 6.1.5, converse**: if a Borel `ϕ ∈ L¹(μ)` satisfies (6.1.7) along a plan `γ`, then
`γ` is optimal. -/
theorem mem_optimalPlans_of_ae_add_cTransform_eq (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hcm : Measurable c) (hfin : ∀ z, c z ≠ ⊤) {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν)
    {ϕ : X → EReal} (hϕm : Measurable ϕ) (hϕfin : ∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤)
    (hϕint : Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X))
    (h617 : ∀ᵐ z ∂(γ : Measure (X × Y)), ϕ z.1 + cTransform c ϕ z.2 = c z) :
    γ ∈ optimalPlans c μ ν := by
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  have h1 : γm.map Prod.fst = μ := hγ.1
  have h2 : γm.map Prod.snd = ν := hγ.2
  -- `γ`-a.e. both potentials are finite and add up to `c`
  have hP : ∀ᵐ z ∂γm, ϕ z.1 ≠ ⊥ ∧ ϕ z.1 ≠ ⊤ ∧ cTransform c ϕ z.2 ≠ ⊥ ∧
      cTransform c ϕ z.2 ≠ ⊤ ∧ (cTransform c ϕ z.2).toReal = (c z).toReal - (ϕ z.1).toReal := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1 ▸ hϕfin), h617] with z hz he
    rw [← EReal.coe_ennreal_toReal (hfin z)] at he
    obtain ⟨e1, e2, e3⟩ := EReal.finite_of_add_eq hz.1 hz.2 he
    exact ⟨hz.1, hz.2, e1, e2, e3⟩
  obtain ⟨T, hTae, hTm, hTP⟩ := hP.exists_measurable_mem
  -- `ϕ^c` is `ν`-measurable: the fibre integral of `c − ϕ` against the disintegration
  obtain ⟨κ, hκ, hdis⟩ := exists_disintegration γm
    (isTightMeasureSet_singleton_plan hX hY hγ) (measurable_snd (α := X) (β := Y))
  have hcp := (isDisintegration_iff_compProd γm measurable_snd κ).1 hdis
  have hgood : ∀ᵐ y ∂(ν : Measure Y), ∀ᵐ z ∂κ y, z ∈ T ∧ z.2 = y := by
    rw [← h2]
    refine Measure.ae_ae_of_ae_compProd (p := fun p : Y × (X × Y) ↦ p.2 ∈ T ∧ p.2.2 = p.1) ?_
    rw [hcp]
    refine (ae_map_iff (measurable_snd.prodMk measurable_id).aemeasurable
      ((measurable_snd hTm).inter (measurableSet_eq_fun measurable_snd.snd measurable_fst))).2 ?_
    filter_upwards [hTae] with z hz using ⟨hz, rfl⟩
  have hGm : Measurable fun z : X × Y ↦ (c z).toReal - (ϕ z.1).toReal :=
    hcm.ennreal_toReal.sub (hϕm.ereal_toReal.comp measurable_fst)
  have hψtm : Measurable fun y ↦ ∫ z, ((c z).toReal - (ϕ z.1).toReal) ∂κ y :=
    measurable_integral_measureFamily κ
      (f := fun p : Y × (X × Y) ↦ (c p.2).toReal - (ϕ p.2.1).toReal) (hGm.comp measurable_snd)
  have hψae : ∀ᵐ y ∂(ν : Measure Y), cTransform c ϕ y ≠ ⊥ ∧ cTransform c ϕ y ≠ ⊤ ∧
      (cTransform c ϕ y).toReal = ∫ z, ((c z).toReal - (ϕ z.1).toReal) ∂κ y := by
    filter_upwards [hgood] with y hy
    have hne : (ae (κ y)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero (κ y))
    obtain ⟨z, hzT, hzy⟩ := hy.exists
    have hz := hTP z hzT
    rw [hzy] at hz
    refine ⟨hz.2.2.1, hz.2.2.2.1, ?_⟩
    have hconst : (fun z : X × Y ↦ (c z).toReal - (ϕ z.1).toReal) =ᵐ[κ y]
        fun _ ↦ (cTransform c ϕ y).toReal := by
      filter_upwards [hy] with z' hz'
      have h := (hTP z' hz'.1).2.2.2.2
      rw [hz'.2] at h
      linarith
    rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]
  have hψfin : ∀ᵐ y ∂(ν : Measure Y), cTransform c ϕ y ≠ ⊥ ∧ cTransform c ϕ y ≠ ⊤ :=
    hψae.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩
  have hψram : AEStronglyMeasurable (fun y ↦ (cTransform c ϕ y).toReal) (ν : Measure Y) :=
    hψtm.aestronglyMeasurable.congr (hψae.mono fun y hy ↦ hy.2.2.symm)
  -- `(ϕ^c)⁻ ∈ L¹(ν)`, from `ϕ^c(y) = c(x, y) − ϕ(x) ≥ −ϕ(x)` along `γ`
  have hψneg : Integrable (fun y ↦ max (-(cTransform c ϕ y).toReal) 0) (ν : Measure Y) := by
    have hγi : Integrable (fun z : X × Y ↦ |(ϕ z.1).toReal|) γm :=
      ((h1 ▸ hϕint).comp_measurable measurable_fst).abs
    have hmeas : AEStronglyMeasurable (fun y ↦ max (-(cTransform c ϕ y).toReal) 0)
        (γm.map Prod.snd) := h2 ▸ (hψram.neg.sup aestronglyMeasurable_const)
    rw [← h2, integrable_map_measure hmeas measurable_snd.aemeasurable]
    refine Integrable.mono' hγi (hmeas.comp_measurable measurable_snd) ?_
    filter_upwards [hTae] with z hz
    have he := (hTP z hz).2.2.2.2
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h0 : 0 ≤ (c z).toReal := ENNReal.toReal_nonneg
    exact max_le (by rw [he]; linarith [le_abs_self ((ϕ z.1).toReal)]) (abs_nonneg _)
  have iϕ : Integrable (fun z : X × Y ↦ (ϕ z.1).toReal) γm :=
    (h1 ▸ hϕint).comp_measurable measurable_fst
  have hsum : ∀ᵐ z ∂γm, (ϕ z.1).toReal + (cTransform c ϕ z.2).toReal = (c z).toReal := by
    filter_upwards [hTae] with z hz
    have h := (hTP z hz).2.2.2.2
    linarith
  -- comparison with any plan of finite cost
  have hopt : ∀ γ' ∈ transportPlans μ ν, planCost c γ ≤ planCost c γ' := by
    intro γ' hγ'
    by_cases htop : planCost c γ' = ⊤
    · rw [htop]; exact le_top
    set γm' : Measure (X × Y) := (γ' : Measure (X × Y)) with hγm'
    have h1' : γm'.map Prod.fst = μ := hγ'.1
    have h2' : γm'.map Prod.snd = ν := hγ'.2
    have ic' : Integrable (fun z ↦ (c z).toReal) γm' :=
      integrable_toReal_of_lintegral_ne_top hcm.aemeasurable htop
    have iϕ' : Integrable (fun z : X × Y ↦ (ϕ z.1).toReal) γm' :=
      (h1' ▸ hϕint).comp_measurable measurable_fst
    have hfa' : ∀ᵐ z ∂γm', (ϕ z.1 ≠ ⊥ ∧ ϕ z.1 ≠ ⊤) ∧
        (cTransform c ϕ z.2 ≠ ⊥ ∧ cTransform c ϕ z.2 ≠ ⊤) :=
      (ae_of_ae_map measurable_fst.aemeasurable (h1' ▸ hϕfin)).and
        (ae_of_ae_map measurable_snd.aemeasurable (h2' ▸ hψfin))
    -- `(ϕ^c)⁺ ∈ L¹(ν)`, from `ϕ^c(y) ≤ c(x, y) − ϕ(x)` along `γ'`
    have hψpos : Integrable (fun y ↦ max ((cTransform c ϕ y).toReal) 0) (ν : Measure Y) := by
      have hmeas : AEStronglyMeasurable (fun y ↦ max ((cTransform c ϕ y).toReal) 0)
          (γm'.map Prod.snd) := h2' ▸ (hψram.sup aestronglyMeasurable_const)
      rw [← h2', integrable_map_measure hmeas measurable_snd.aemeasurable]
      refine Integrable.mono' (ic'.add iϕ'.abs) (hmeas.comp_measurable measurable_snd) ?_
      filter_upwards [hfa'] with z hz
      have h := toReal_add_toReal_cTransform_le hfin hz.1.1 hz.1.2 hz.2.1 hz.2.2
      rw [Prod.mk.eta] at h
      simp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_abs_le ((ϕ z.1).toReal)])
        (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    have hψint : Integrable (fun y ↦ (cTransform c ϕ y).toReal) (ν : Measure Y) := by
      refine (hψpos.sub hψneg).congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Pi.sub_apply]
      rcases le_total ((cTransform c ϕ y).toReal) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have iψ : Integrable (fun z : X × Y ↦ (cTransform c ϕ z.2).toReal) γm :=
      (h2 ▸ hψint).comp_measurable measurable_snd
    have iψ' : Integrable (fun z : X × Y ↦ (cTransform c ϕ z.2).toReal) γm' :=
      (h2' ▸ hψint).comp_measurable measurable_snd
    have ic : Integrable (fun z ↦ (c z).toReal) γm := (iϕ.add iψ).congr hsum
    have hcostEq : planCost c γ = ENNReal.ofReal (∫ z, (c z).toReal ∂γm) := by
      rw [ofReal_integral_eq_lintegral_ofReal ic
        (Eventually.of_forall fun z ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr fun z ↦ (ENNReal.ofReal_toReal (hfin z)).symm
    rw [hcostEq, ← integral_congr_ae hsum, integral_fst_add_snd_of_integrable hγ hϕint hψint,
      ← integral_fst_add_snd_of_integrable hγ' hϕint hψint]
    refine (ofReal_integral_le_lintegral_ofReal' (iϕ'.add iψ')).trans (lintegral_mono_ae ?_)
    filter_upwards [hfa'] with z hz
    have h := toReal_add_toReal_cTransform_le hfin hz.1.1 hz.1.2 hz.2.1 hz.2.2
    rw [Prod.mk.eta] at h
    rw [← ENNReal.ofReal_toReal (hfin z)]
    exact ENNReal.ofReal_le_ofReal h
  exact ⟨hγ, le_antisymm (le_iInf₂ hopt) (kantorovichCost_le_planCost hγ)⟩

end GradientFlows
