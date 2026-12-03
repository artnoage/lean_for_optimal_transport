module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Transport plans and their marginals

The projections, plans with prescribed marginals, and graph plans of Ambrosio, Gigli and
Savaré, *Gradient Flows*, second edition (2008), §5.2, pp. 119–120. Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Function

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Binary transport plans with prescribed first and second marginals. -/
def transportPlans (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    Set (ProbabilityMeasure (X × Y)) :=
  {γ | (γ : Measure (X × Y)).fst = μ ∧ (γ : Measure (X × Y)).snd = ν}

/-- The product measure is a binary plan with the prescribed marginals. -/
theorem transportPlans_nonempty (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    (transportPlans μ ν).Nonempty :=
  ⟨⟨μ.toMeasure.prod ν.toMeasure, inferInstance⟩, Measure.fst_prod, Measure.snd_prod⟩

/-- The probability plan induced by a transport map (5.2.13). -/
noncomputable def graphPlan (μ : ProbabilityMeasure X) (r : X → Y) : ProbabilityMeasure (X × Y) :=
  μ.map (fun x ↦ (x, r x))

theorem graphPlan_mem_transportPlans (μ : ProbabilityMeasure X) {r : X → Y}
    (hr : AEMeasurable r μ) : graphPlan μ r ∈ transportPlans μ (μ.map r) := by
  refine ⟨?_, Measure.snd_map_prodMk₀ aemeasurable_id hr⟩
  exact (Measure.fst_map_prodMk₀ aemeasurable_id hr).trans Measure.map_id

/-- Swapping the two coordinates gives the inverse plan. -/
theorem swap_mem_transportPlans {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} (h : γ ∈ transportPlans μ ν) :
    γ.map Prod.swap ∈ transportPlans ν μ := by
  exact ⟨Measure.fst_map_swap.trans h.2, Measure.snd_map_swap.trans h.1⟩

/-- A plan concentrated on the graph of a given measurable map is its graph plan. -/
theorem eq_graphPlan_of_ae {γ : ProbabilityMeasure (X × Y)} {r : X → Y}
    (hr : AEMeasurable r (γ : Measure (X × Y)).fst) (h : ∀ᵐ z ∂(γ : Measure (X × Y)), z.2 = r z.1) :
    γ = graphPlan (γ.map Prod.fst) r := by
  apply ProbabilityMeasure.toMeasure_injective
  change (γ : Measure (X × Y)) = ((γ : Measure (X × Y)).map Prod.fst).map (fun x ↦ (id x, r x))
  rw [(aemeasurable_id.prodMk hr).map_map_of_aemeasurable measurable_fst.aemeasurable]
  conv_lhs => rw [← Measure.map_id (μ := (γ : Measure (X × Y)))]
  apply Measure.map_congr
  filter_upwards [h] with z hz
  exact Prod.ext rfl hz

/-- For a Borel graph in a standard Borel product, the inducing map has a Borel version. -/
theorem exists_eq_graphPlan_of_measurableSet [StandardBorelSpace X] [StandardBorelSpace Y]
    {γ : ProbabilityMeasure (X × Y)} {G : Set (X × Y)} (hG : MeasurableSet G)
    (hinj : InjOn Prod.fst G) (hfull : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ G) :
    ∃ r : X → Y, Measurable r ∧ γ = graphPlan (γ.map Prod.fst) r := by
  let : StandardBorelSpace G := hG.standardBorel
  let q : G → X := fun z ↦ z.1.1
  have hq : MeasurableEmbedding q :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj.injective
  obtain ⟨r, hr, h⟩ := hq.exists_measurable_extend (measurable_snd.comp measurable_subtype_coe)
    (fun _ ↦ nonempty_of_isProbabilityMeasure (γ : Measure (X × Y)).snd)
  exact ⟨r, hr, eq_graphPlan_of_ae hr.aemeasurable (hfull.mono fun z hz ↦ (congrFun h ⟨z, hz⟩).symm)⟩

/-- A Dirac second marginal determines a plan uniquely (5.2.12). -/
theorem eq_prod_of_snd_eq_dirac [MeasurableSingletonClass Y] {γ : Measure (X × Y)}
    [IsProbabilityMeasure γ] {y : Y} (hy : γ.snd = Measure.dirac y) :
    γ = γ.fst.prod (Measure.dirac y) := by
  have ha : ∀ᵐ z ∂γ, z.2 = y := by
    apply ae_of_ae_map (μ := γ) (p := fun t ↦ t = y) measurable_snd.aemeasurable
    change ∀ᵐ t ∂γ.snd, t = y
    simp [hy]
  rw [Measure.prod_dirac]
  exact congrArg ProbabilityMeasure.toMeasure (eq_graphPlan_of_ae (γ := ⟨γ, inferInstance⟩)
    (r := fun _ ↦ y) aemeasurable_const ha)

/-- A Dirac first marginal determines a plan uniquely (5.2.12). -/
theorem eq_prod_of_fst_eq_dirac [MeasurableSingletonClass X] {γ : Measure (X × Y)}
    [IsProbabilityMeasure γ] {x : X} (hx : γ.fst = Measure.dirac x) :
    γ = (Measure.dirac x).prod γ.snd := by
  have he := eq_prod_of_snd_eq_dirac ((Measure.snd_map_swap (ρ := γ)).trans hx)
  simpa [Measure.map_map, measurable_swap, Function.comp_def, Measure.prod_swap]
    using congrArg (Measure.map Prod.swap) he

variable {ι : Type*} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]

/-- All joint probability measures with the given one-coordinate marginals (5.2.11). -/
def multiplePlans (μ : (i : ι) → ProbabilityMeasure (E i)) : Set (ProbabilityMeasure (∀ i, E i)) :=
  {γ | ∀ i, γ.map (eval i) = μ i}

/-- Pushing a multiple plan to two coordinates produces a binary transport plan. -/
theorem pairMarginal_mem_transportPlans {μ : (i : ι) → ProbabilityMeasure (E i)}
    {γ : ProbabilityMeasure (∀ i, E i)} (h : γ ∈ multiplePlans μ) (i j : ι) :
    γ.map (fun x ↦ (x i, x j)) ∈ transportPlans (μ i) (μ j) := by
  exact ⟨(Measure.fst_map_prodMk (measurable_pi_apply i) (measurable_pi_apply j)).trans
    (congrArg ProbabilityMeasure.toMeasure (h i)),
    (Measure.snd_map_prodMk (measurable_pi_apply i) (measurable_pi_apply j)).trans
      (congrArg ProbabilityMeasure.toMeasure (h j))⟩

/-- The independent product witnesses nonemptiness, including the empty finite product. -/
theorem multiplePlans_nonempty [Fintype ι] (μ : (i : ι) → ProbabilityMeasure (E i)) :
    (multiplePlans μ).Nonempty := by
  let ν := fun i ↦ (μ i : Measure (E i))
  exact ⟨⟨Measure.pi ν, inferInstance⟩, fun i ↦
    ProbabilityMeasure.toMeasure_injective (measurePreserving_eval ν i).map_eq⟩

end GradientFlows
