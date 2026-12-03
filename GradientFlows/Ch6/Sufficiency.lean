module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.Optimality
public import GradientFlows.Ch6.Lusin
public import GradientFlows.Ch6.RockafellarMeasurable
public import GradientFlows.Ch5.Disintegration

/-!
# AGS Theorem 6.1.4, sufficiency

Let `c : X × Y → [0, ∞)` be lower semicontinuous and real valued on Radon spaces, and let `μ`, `ν`
satisfy (6.1.3)–(6.1.4): `∫ c(x, ·) dν < ∞` for a `μ`-positive set of `x`, and symmetrically. If a
plan `γ` is concentrated on a c-monotone Borel set, then `γ` is optimal, its cost is finite, and
there is a c-concave Borel `ϕ` with `ψ = ϕ^c` such that `ϕ ∈ L¹(μ)`, `ψ ∈ L¹(ν)` and
`∫ ϕ dμ + ∫ ψ dν = ∫ c dγ`, a maximizing pair in (6.1.1) (`mem_optimalPlans_of_cMonotone`).

The steps follow the book (pp. 137–138):
0. Lusin: compact `L₀ ⊆ L₁ ⊆ ⋯` inside the c-monotone set, `c|L_m` continuous, conull union `Γ'`.
1. Rockafellar's potential `ϕ` on `Γ'` is c-concave and Borel (`measurable_rockafellarPotential`).
2. `ψ = ϕ^c` equals `c(x, y) − ϕ(x)` on `Γ'`; it is `ν`-a.e. the fibre integral of that function
   against the disintegration of `γ` along `y` (`AGS-5.3.1`), hence `ν`-measurable.
3. (6.1.3)–(6.1.4) give integrable upper bounds for `ϕ` and `ψ`.
4. `ϕ ⊕ ψ = c ≥ 0` `γ`-a.e. bounds the negative parts; integrating against any plan gives the
   null-Lagrangian identity and optimality.

## Main theorems
* `GradientFlows.mem_optimalPlans_of_cMonotone`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

namespace GradientFlows

theorem ofReal_integral_le_lintegral_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Integrable g μ) :
    ENNReal.ofReal (∫ a, g a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
  calc ENNReal.ofReal (∫ a, g a ∂μ) ≤ ENNReal.ofReal (∫ a, max (g a) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal (integral_mono hg (hg.sup (integrable_const 0))
          fun a ↦ le_max_left _ _)
    _ = ∫⁻ a, ENNReal.ofReal (max (g a) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal (hg.sup (integrable_const 0))
          (Eventually.of_forall fun a ↦ le_max_right _ _)
    _ = ∫⁻ a, ENNReal.ofReal (g a) ∂μ := by
        refine lintegral_congr fun a ↦ ?_
        rcases le_total (g a) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]

/-- If `a + b = r` with `a` finite, then `b` is finite and `b = r − a`. -/
theorem EReal.finite_of_add_eq {a b : EReal} {r : ℝ} (ha : a ≠ ⊥) (ha' : a ≠ ⊤)
    (h : a + b = r) : b ≠ ⊥ ∧ b ≠ ⊤ ∧ b.toReal = r - a.toReal := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, a = s := ⟨a.toReal, (EReal.coe_toReal ha' ha).symm⟩
  induction b using EReal.rec with
  | bot => simp at h
  | top => simp at h
  | coe t =>
    rw [← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    simp only [EReal.toReal_coe]; linarith

variable {X Y : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
/-- A plan between Radon laws is tight. -/
theorem isTightMeasureSet_singleton_plan (hX : RadonSpace X) (hY : RadonSpace Y)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (X × Y)}
    (hγ : γ ∈ transportPlans μ ν) : IsTightMeasureSet {(γ : Measure (X × Y))} := by
  refine IsTightMeasureSet.prodMk ?_ ?_
  · rw [image_singleton, hγ.1]; exact hX.isTight _
  · rw [image_singleton, hγ.2]; exact hY.isTight _

/-- **Theorem 6.1.4, sufficiency.** -/
theorem mem_optimalPlans_of_cMonotone (hX : RadonSpace X) (hY : RadonSpace Y)
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (hfin : ∀ z, c z ≠ ⊤)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (h613 : 0 < (μ : Measure X) {x | ∫⁻ y, c (x, y) ∂(ν : Measure Y) < ⊤})
    (h614 : 0 < (ν : Measure Y) {y | ∫⁻ x, c (x, y) ∂(μ : Measure X) < ⊤})
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν) {Γ : Set (X × Y)}
    (hΓm : MeasurableSet Γ) (hΓ0 : (γ : Measure (X × Y)) Γᶜ = 0) (hΓ : CMonotone c Γ) :
    γ ∈ optimalPlans c μ ν ∧ planCost c γ ≠ ⊤ ∧
      ∃ ϕ : X → EReal, CConcave c ϕ ∧ Measurable ϕ ∧
        (∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤) ∧
        (∀ᵐ y ∂(ν : Measure Y), cTransform c ϕ y ≠ ⊥ ∧ cTransform c ϕ y ≠ ⊤) ∧
        Integrable (fun x ↦ (ϕ x).toReal) (μ : Measure X) ∧
        Integrable (fun y ↦ (cTransform c ϕ y).toReal) (ν : Measure Y) ∧
        ∫ x, (ϕ x).toReal ∂(μ : Measure X) + ∫ y, (cTransform c ϕ y).toReal ∂(ν : Measure Y) =
          (planCost c γ).toReal := by
  set γm : Measure (X × Y) := (γ : Measure (X × Y)) with hγm
  set c' : X × Y → ℝ := fun z ↦ (c z).toReal with hc'
  have hcm : Measurable c := hc.measurable
  have hc'm : Measurable c' := hcm.ennreal_toReal
  have hfst : γm.map Prod.fst = (μ : Measure X) := hγ.1
  have hsnd : γm.map Prod.snd = (ν : Measure Y) := hγ.2
  -- Step 0: Lusin compacts
  obtain ⟨L, hLmono, hLc, hLΓ, hLcont, hL0⟩ := exists_monotone_isCompact_continuousOn γm
    (isTightMeasureSet_singleton_plan hX hY hγ) hc'm hΓm hΓ0
  set Γ' := ⋃ m, L m with hΓ'
  have hΓ'm : MeasurableSet Γ' := MeasurableSet.iUnion fun m ↦ (hLc m).isClosed.measurableSet
  have hΓ'mono : CMonotone c Γ' := hΓ.mono (iUnion_subset hLΓ)
  have hΓ'ae : ∀ᵐ z ∂γm, z ∈ Γ' := ae_iff.2 hL0
  obtain ⟨z₀, hz₀⟩ : Γ'.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, compl_empty] at hL0
    exact (IsProbabilityMeasure.ne_zero γm) (Measure.measure_univ_eq_zero.1 hL0)
  -- Step 1: the potential
  set ϕ := rockafellarPotential c Γ' z₀ with hϕdef
  have hϕm : Measurable ϕ :=
    measurable_rockafellarPotential hc hfin hLmono hLc hLcont z₀
  have hϕcc : CConcave c ϕ := cConcave_rockafellarPotential hfin
  have hϕtop : ∀ x, ϕ x ≠ ⊤ := rockafellarPotential_ne_top hz₀
  have hϕbot : ∀ z ∈ Γ', ϕ z.1 ≠ ⊥ := fun z hz ↦ rockafellarPotential_ne_bot hfin hΓ'mono hz₀ hz
  set ψ := cTransform c ϕ with hψdef
  have hϕψ : ∀ z ∈ Γ', ϕ z.1 + ψ z.2 = c z := fun z hz ↦
    rockafellarPotential_add_cTransform hfin hΓ'mono hz₀ hz
  have hcE : ∀ z, (c z : EReal) = ((c' z : ℝ) : EReal) := fun z ↦
    (EReal.coe_ennreal_toReal (hfin z)).symm
  -- on `Γ'`: both potentials are finite and add up to `c`
  have hΓ'fin : ∀ z ∈ Γ', ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤ ∧
      (ψ z.2).toReal = c' z - (ϕ z.1).toReal := fun z hz ↦ by
    have h := hϕψ z hz
    rw [hcE] at h
    exact EReal.finite_of_add_eq (hϕbot z hz) (hϕtop _) h
  set ϕr : X → ℝ := fun x ↦ (ϕ x).toReal with hϕr
  set ψr : Y → ℝ := fun y ↦ (ψ y).toReal with hψr
  have hϕrm : Measurable ϕr := hϕm.ereal_toReal
  -- `ϕ` finite `μ`-a.e.
  have hϕfinm : MeasurableSet {x | ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤} :=
    (hϕm (measurableSet_singleton ⊥).compl).inter (hϕm (measurableSet_singleton ⊤).compl)
  have hϕae : ∀ᵐ x ∂(μ : Measure X), ϕ x ≠ ⊥ ∧ ϕ x ≠ ⊤ := by
    rw [← hfst]
    refine (ae_map_iff measurable_fst.aemeasurable hϕfinm).2 ?_
    filter_upwards [hΓ'ae] with z hz using ⟨hϕbot z hz, hϕtop _⟩
  -- Step 2: `ψ` via the disintegration along `y`
  obtain ⟨κ, hκ, hdis⟩ := exists_disintegration γm
    (isTightMeasureSet_singleton_plan hX hY hγ) (measurable_snd (α := X) (β := Y))
  have hcp := (isDisintegration_iff_compProd γm measurable_snd κ).1 hdis
  have hgood : ∀ᵐ y ∂(ν : Measure Y), ∀ᵐ z ∂κ y, z ∈ Γ' ∧ z.2 = y := by
    rw [← hsnd]
    refine Measure.ae_ae_of_ae_compProd (p := fun p : Y × (X × Y) ↦ p.2 ∈ Γ' ∧ p.2.2 = p.1) ?_
    rw [hcp]
    refine (ae_map_iff (measurable_snd.prodMk measurable_id).aemeasurable
      ((measurable_snd hΓ'm).inter (measurableSet_eq_fun measurable_snd.snd measurable_fst))).2 ?_
    filter_upwards [hΓ'ae] with z hz using ⟨hz, rfl⟩
  set G : X × Y → ℝ := fun z ↦ c' z - ϕr z.1 with hG
  have hGm : Measurable G := hc'm.sub (hϕrm.comp measurable_fst)
  set ψt : Y → ℝ := fun y ↦ ∫ z, G z ∂κ y with hψt
  have hψtm : Measurable ψt :=
    measurable_integral_measureFamily κ (f := fun p : Y × (X × Y) ↦ G p.2) (hGm.comp measurable_snd)
  have hψae : ∀ᵐ y ∂(ν : Measure Y), ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ ∧ ψr y = ψt y := by
    filter_upwards [hgood] with y hy
    have hne : (ae (κ y)).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero (κ y))
    obtain ⟨z, hzΓ, hzy⟩ := hy.exists
    have hf := hΓ'fin z hzΓ
    rw [hzy] at hf
    refine ⟨hf.1, hf.2.1, ?_⟩
    have hconst : G =ᵐ[κ y] fun _ ↦ ψr y := by
      filter_upwards [hy] with z' hz'
      have := (hΓ'fin z' hz'.1).2.2
      rw [hz'.2] at this
      simp only [hG, hψr]; linarith
    rw [show ψt y = ∫ z, G z ∂κ y from rfl, integral_congr_ae hconst, integral_const,
      probReal_univ, one_smul]
  have hψrae : ψr =ᵐ[(ν : Measure Y)] ψt := hψae.mono fun y hy ↦ hy.2.2
  have hψram : AEStronglyMeasurable ψr (ν : Measure Y) :=
    hψtm.aestronglyMeasurable.congr hψrae.symm
  -- marginal transfers
  have hϕγ : ∀ {γ' : ProbabilityMeasure (X × Y)}, γ' ∈ transportPlans μ ν →
      ∀ᵐ z ∂(γ' : Measure (X × Y)), ϕ z.1 ≠ ⊥ ∧ ϕ z.1 ≠ ⊤ := fun {γ'} hγ' ↦ by
    have h : ((γ' : Measure (X × Y)).map Prod.fst) = μ := hγ'.1
    exact ae_of_ae_map measurable_fst.aemeasurable (h ▸ hϕae)
  have hψγ : ∀ {γ' : ProbabilityMeasure (X × Y)}, γ' ∈ transportPlans μ ν →
      ∀ᵐ z ∂(γ' : Measure (X × Y)), ψ z.2 ≠ ⊥ ∧ ψ z.2 ≠ ⊤ := fun {γ'} hγ' ↦ by
    have h : ((γ' : Measure (X × Y)).map Prod.snd) = ν := hγ'.2
    have hν : ∀ᵐ y ∂(ν : Measure Y), ψ y ≠ ⊥ ∧ ψ y ≠ ⊤ := hψae.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩
    exact ae_of_ae_map measurable_snd.aemeasurable (h ▸ hν)
  -- admissibility where both are finite
  have hadm : ∀ x y, ϕ x ≠ ⊥ → ϕ x ≠ ⊤ → ψ y ≠ ⊥ → ψ y ≠ ⊤ → ϕr x + ψr y ≤ c' (x, y) := by
    intro x y h1 h2 h3 h4
    have := add_cTransform_le c ϕ x y
    change ϕ x + ψ y ≤ (c (x, y) : EReal) at this
    rw [← EReal.coe_toReal h2 h1, ← EReal.coe_toReal h4 h3, ← EReal.coe_add, hcE,
      EReal.coe_le_coe_iff] at this
    exact this
  -- Step 3: integrable upper bounds from (6.1.3)–(6.1.4)
  obtain ⟨x₁, hx₁A, hx₁⟩ : ∃ x₁, ∫⁻ y, c (x₁, y) ∂(ν : Measure Y) < ⊤ ∧ ϕ x₁ ≠ ⊥ ∧ ϕ x₁ ≠ ⊤ :=
    ((frequently_ae_mem_iff.2 h613.ne').and_eventually hϕae).exists
  obtain ⟨y₁, hy₁A, hy₁⟩ : ∃ y₁, ∫⁻ x, c (x, y₁) ∂(μ : Measure X) < ⊤ ∧ ψ y₁ ≠ ⊥ ∧ ψ y₁ ≠ ⊤ :=
    ((frequently_ae_mem_iff.2 h614.ne').and_eventually
      (hψae.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩)).exists
  have hc1 : Integrable (fun y ↦ c' (x₁, y)) (ν : Measure Y) :=
    integrable_toReal_of_lintegral_ne_top (hcm.comp measurable_prodMk_left).aemeasurable hx₁A.ne
  have hc2 : Integrable (fun x ↦ c' (x, y₁)) (μ : Measure X) :=
    integrable_toReal_of_lintegral_ne_top (hcm.comp measurable_prodMk_right).aemeasurable hy₁A.ne
  have hψpos : Integrable (fun y ↦ max (ψr y) 0) (ν : Measure Y) := by
    refine Integrable.mono' (hc1.add (integrable_const |ϕr x₁|)) (hψram.sup aestronglyMeasurable_const) ?_
    filter_upwards [hψae] with y hy
    have := hadm x₁ y hx₁.1 hx₁.2 hy.1 hy.2.1
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le (ϕr x₁)])
      (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  have hϕpos : Integrable (fun x ↦ max (ϕr x) 0) (μ : Measure X) := by
    refine Integrable.mono' (hc2.add (integrable_const |ψr y₁|))
      (hϕrm.aestronglyMeasurable.sup aestronglyMeasurable_const) ?_
    filter_upwards [hϕae] with x hx
    have := hadm x y₁ hx.1 hx.2 hy₁.1 hy₁.2
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [neg_abs_le (ψr y₁)])
      (add_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  -- Step 4: negative parts, via `ϕ ⊕ ψ = c ≥ 0` on `Γ'`
  have hsumγ : ∀ᵐ z ∂γm, ϕr z.1 + ψr z.2 = c' z := by
    filter_upwards [hΓ'ae] with z hz
    have := (hΓ'fin z hz).2.2
    simp only [hψr, hϕr]; linarith
  have hϕneg : Integrable (fun x ↦ max (-ϕr x) 0) (μ : Measure X) := by
    have hγi : Integrable (fun z : X × Y ↦ max (ψr z.2) 0) γm :=
      (hsnd ▸ hψpos).comp_measurable measurable_snd
    have hmeas : AEStronglyMeasurable (fun x ↦ max (-ϕr x) 0) (γm.map Prod.fst) :=
      (hϕrm.neg.max measurable_const).aestronglyMeasurable
    rw [← hfst, integrable_map_measure hmeas measurable_fst.aemeasurable]
    refine Integrable.mono' hγi ((hϕrm.neg.max measurable_const).comp measurable_fst).aestronglyMeasurable ?_
    filter_upwards [hsumγ] with z hz
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h0 : 0 ≤ c' z := ENNReal.toReal_nonneg
    exact max_le (le_max_of_le_left (by linarith)) (le_max_right _ _)
  have hψneg : Integrable (fun y ↦ max (-ψr y) 0) (ν : Measure Y) := by
    have hγi : Integrable (fun z : X × Y ↦ max (ϕr z.1) 0) γm :=
      (hfst ▸ hϕpos).comp_measurable measurable_fst
    have hmeas : AEStronglyMeasurable (fun y ↦ max (-ψr y) 0) (γm.map Prod.snd) :=
      hsnd ▸ (hψram.neg.sup aestronglyMeasurable_const)
    rw [← hsnd, integrable_map_measure hmeas measurable_snd.aemeasurable]
    refine Integrable.mono' hγi (hmeas.comp_measurable measurable_snd) ?_
    filter_upwards [hsumγ] with z hz
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    have h0 : 0 ≤ c' z := ENNReal.toReal_nonneg
    exact max_le (le_max_of_le_left (by linarith)) (le_max_right _ _)
  have hϕint : Integrable ϕr (μ : Measure X) := by
    refine (hϕpos.sub hϕneg).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply]
    rcases le_total (ϕr x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hψint : Integrable ψr (ν : Measure Y) := by
    refine (hψpos.sub hψneg).congr (Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.sub_apply]
    rcases le_total (ψr y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  -- integrals against plans
  have hint : ∀ {γ' : ProbabilityMeasure (X × Y)}, γ' ∈ transportPlans μ ν →
      ∫ z, (ϕr z.1 + ψr z.2) ∂(γ' : Measure (X × Y)) =
        ∫ x, ϕr x ∂(μ : Measure X) + ∫ y, ψr y ∂(ν : Measure Y) := fun {γ'} hγ' ↦ by
    have h1 : ((γ' : Measure (X × Y)).map Prod.fst) = μ := hγ'.1
    have h2 : ((γ' : Measure (X × Y)).map Prod.snd) = ν := hγ'.2
    have i1 : Integrable (fun z : X × Y ↦ ϕr z.1) (γ' : Measure (X × Y)) :=
      (h1 ▸ hϕint).comp_measurable measurable_fst
    have i2 : Integrable (fun z : X × Y ↦ ψr z.2) (γ' : Measure (X × Y)) :=
      (h2 ▸ hψint).comp_measurable measurable_snd
    rw [integral_add i1 i2, ← h1, ← h2,
      integral_map measurable_fst.aemeasurable (h1 ▸ hϕint.aestronglyMeasurable),
      integral_map measurable_snd.aemeasurable (h2 ▸ hψint.aestronglyMeasurable)]
  have hc'int : Integrable c' γm :=
    ((((hfst ▸ hϕint).comp_measurable measurable_fst).add
      ((hsnd ▸ hψint).comp_measurable measurable_snd))).congr hsumγ
  have hcostEq : planCost c γ = ENNReal.ofReal (∫ z, c' z ∂γm) := by
    rw [ofReal_integral_eq_lintegral_ofReal hc'int (Eventually.of_forall fun z ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr fun z ↦ (ENNReal.ofReal_toReal (hfin z)).symm
  have hcfin : planCost c γ ≠ ⊤ := by rw [hcostEq]; exact ENNReal.ofReal_ne_top
  have hvalue : ∫ x, ϕr x ∂(μ : Measure X) + ∫ y, ψr y ∂(ν : Measure Y) = ∫ z, c' z ∂γm := by
    rw [← hint hγ]; exact integral_congr_ae hsumγ
  -- optimality
  have hopt : ∀ γ' ∈ transportPlans μ ν, planCost c γ ≤ planCost c γ' := by
    intro γ' hγ'
    rw [hcostEq, ← hvalue, ← hint hγ']
    refine (ofReal_integral_le_lintegral_ofReal' ((((hγ'.1 ▸ hϕint).comp_measurable measurable_fst).add
      ((hγ'.2 ▸ hψint).comp_measurable measurable_snd)))).trans (lintegral_mono_ae ?_)
    filter_upwards [hϕγ hγ', hψγ hγ'] with z h1 h2
    rw [← ENNReal.ofReal_toReal (hfin z)]
    exact ENNReal.ofReal_le_ofReal (hadm z.1 z.2 h1.1 h1.2 h2.1 h2.2)
  refine ⟨⟨hγ, le_antisymm (le_iInf₂ hopt) (kantorovichCost_le_planCost hγ)⟩, hcfin, ϕ, hϕcc,
    hϕm, hϕae, hψae.mono fun y hy ↦ ⟨hy.1, hy.2.1⟩, hϕint, hψint, ?_⟩
  rw [hvalue, hcostEq, ENNReal.toReal_ofReal (integral_nonneg fun z ↦ ENNReal.toReal_nonneg)]

end GradientFlows
