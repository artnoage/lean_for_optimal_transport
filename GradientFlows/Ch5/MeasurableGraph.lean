module

public import GradientFlows.Ch5.Disintegration
public import GradientFlows.Ch5.Plans

/-!
# Measures carried by graphs

AGS, *Gradient Flows*, second edition (2008), §5.2, pp. 119–120, after (5.2.13).
A plan admitting a conditional probability on its second coordinate has a measurable
inducing map whenever it is carried by a graph. Tightness of the second marginal suffices
in a separable metric target.

Author: codex
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A plan with a disintegration and a conull graph has a measurable inducing map. The graph
may be partial and need only contain the plan almost everywhere. -/
theorem exists_eq_graphPlan_of_disintegration {γ : ProbabilityMeasure (X × Y)}
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (hκ : (γ : Measure (X × Y)).fst ⊗ₘ κ = γ) {G : Set (X × Y)} (hinj : InjOn Prod.fst G)
    (hfull : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ G) :
    ∃ r : X → Y, Measurable r ∧ γ = graphPlan (γ.map Prod.fst) r := by
  classical
  let ν := (γ : Measure (X × Y)).fst
  have hY := nonempty_of_isProbabilityMeasure (γ : Measure (X × Y)).snd
  let f (x : X) := if h : ∃ y, (x, y) ∈ G then h.choose else hY.some
  have hgraph : ∀ᵐ z ∂(γ : Measure (X × Y)), z.2 = f z.1 := by
    filter_upwards [hfull] with z hz
    have h : ∃ y, (z.1, y) ∈ G := ⟨z.2, hz⟩
    have hfx : (z.1, f z.1) ∈ G := by simpa only [f, dite_eq_left h] using h.choose_spec
    exact congrArg Prod.snd (hinj hz hfx rfl)
  have hcond : ∀ᵐ x ∂ν, ∀ᵐ y ∂κ x, y = f x := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z ↦ z.2 = f z.1)
    exact hκ.symm ▸ hgraph
  obtain ⟨S, hSfull, hS, hcondS⟩ := hcond.exists_measurable_mem
  have hdir (x : S) : κ x = Measure.dirac (f x) := by
    have heq : (id : Y → Y) =ᵐ[κ x] fun _ ↦ f x := hcondS x x.2
    simpa [Measure.map_const] using Measure.map_congr heq
  have hf : Measurable (fun x : S ↦ f x) := by
    intro B hB
    have hpre : (fun x : S ↦ f x) ⁻¹' B = (fun x : S ↦ κ x B) ⁻¹' {1} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hdir, Measure.dirac_apply' _ hB]
      exact (indicator_eq_one_iff_mem ENNReal).symm
    rw [hpre]
    exact ((κ.measurable_coe hB).comp measurable_subtype_coe) (measurableSet_singleton _)
  obtain ⟨r, hr, hrs⟩ := (MeasurableEmbedding.subtype_coe hS).exists_measurable_extend hf (fun _ ↦ hY)
  refine ⟨r, hr, eq_graphPlan_of_ae hr.aemeasurable ?_⟩
  have hmem : ∀ᵐ z ∂(γ : Measure (X × Y)), z.1 ∈ S :=
    ae_of_ae_map measurable_fst.aemeasurable hSfull
  filter_upwards [hgraph, hmem] with z hz hzs
  exact hz.trans (congrFun hrs (⟨z.1, hzs⟩ : S)).symm

/-- A conull graph induces a Borel map when the second marginal is tight on a separable
metric space. The first coordinate can be any measurable space. -/
theorem exists_eq_graphPlan_of_tight_snd [MetricSpace Y] [SeparableSpace Y] [BorelSpace Y]
    {γ : ProbabilityMeasure (X × Y)} (htight : IsTightMeasureSet {(γ : Measure (X × Y)).snd})
    {G : Set (X × Y)} (hinj : InjOn Prod.fst G) (hfull : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ G) :
    ∃ r : X → Y, Measurable r ∧ γ = graphPlan (γ.map Prod.fst) r := by
  obtain ⟨κ, hκ, hdis⟩ := exists_disintegration_prod (γ : Measure (X × Y)) htight
  exact exists_eq_graphPlan_of_disintegration κ hdis hinj hfull

/-- A standard Borel target suffices for a measurable inducing map on any measurable source. -/
theorem exists_eq_graphPlan_of_standardBorel_snd [StandardBorelSpace Y]
    {γ : ProbabilityMeasure (X × Y)} {G : Set (X × Y)} (hinj : InjOn Prod.fst G)
    (hfull : ∀ᵐ z ∂(γ : Measure (X × Y)), z ∈ G) :
    ∃ r : X → Y, Measurable r ∧ γ = graphPlan (γ.map Prod.fst) r := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (γ : Measure (X × Y)).snd
  let μ : Measure (X × Y) := γ
  exact exists_eq_graphPlan_of_disintegration μ.condKernel (μ.disintegrate _) hinj hfull

/-- A completion-measurable right inverse of an injection makes images of measurable sets
measurable in the completion, even if the right-inverse identity holds only almost everywhere. -/
theorem nullMeasurableSet_image_of_ae_rightInverse {μ : Measure X} {p : Y → X}
    (hp : Function.Injective p) {r : X → Y} (hr : NullMeasurable r μ)
    (hinv : ∀ᵐ x ∂μ, p (r x) = x) {B : Set Y} (hB : MeasurableSet B) :
    NullMeasurableSet (p '' B) μ := by
  apply (hr hB).congr
  filter_upwards [hinv] with x hx
  apply propext
  constructor
  · intro hb
    exact ⟨r x, hb, hx⟩
  · rintro ⟨y, hy, hyx⟩
    change r x ∈ B
    rwa [← hp (hyx.trans hx.symm)]

/-- A plan supported on the inverse graph of a bijection can be induced by an
almost-everywhere measurable map only if the image of every measurable set is measurable for
the completion of the first marginal. -/
theorem nullMeasurableSet_image_of_graphPlan_inverse {γ : ProbabilityMeasure (X × Y)}
    (p : Y ≃ X) (hgraph : ∀ᵐ z ∂(γ : Measure (X × Y)), p z.2 = z.1)
    {r : X → Y} (hr : AEMeasurable r (γ : Measure (X × Y)).fst)
    (hplan : γ = graphPlan (γ.map Prod.fst) r) {B : Set Y} (hB : MeasurableSet B) :
    NullMeasurableSet (p '' B) (γ : Measure (X × Y)).fst := by
  have hgraph' : ∀ᵐ z ∂((graphPlan (γ.map Prod.fst) r : ProbabilityMeasure (X × Y)) :
      Measure (X × Y)), p z.2 = z.1 := by
    rwa [← hplan]
  have hinv : ∀ᵐ x ∂(γ : Measure (X × Y)).fst, p (r x) = x :=
    ae_of_ae_map (aemeasurable_id.prodMk hr) hgraph'
  exact nullMeasurableSet_image_of_ae_rightInverse p.injective hr.nullMeasurable hinv hB

end GradientFlows
