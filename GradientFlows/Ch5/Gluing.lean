module

/- Written by codex. -/

public import GradientFlows.Ch5.Disintegration
public import GradientFlows.Ch5.Plans
public import EVIPaper.Found.M.FiniteGluing
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FunProp

/-!
# Gluing and composition of transport plans

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Lemma 5.3.2 and
Remark 5.3.3, pp. 122–123. A common-source joint permits arbitrary couplings on each fibre.
The composition uses independent conditional laws over the middle marginal.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ProbabilityTheory

variable {X Y Z Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω]

/-- The two prescribed source-target marginals in AGS (5.3.4). -/
def IsCommonSourceGluing (ρ : Measure (X × Y × Z)) (α : Measure (X × Y))
    (β : Measure (X × Z)) : Prop :=
  ρ.map (Prod.map id Prod.fst) = α ∧ ρ.map (Prod.map id Prod.snd) = β

/-- Coupling the conditional laws independently gives a common-source joint. -/
theorem isCommonSourceGluing_prod (μ : Measure X) [SFinite μ] (κ : Kernel X Y) (η : Kernel X Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsCommonSourceGluing (μ ⊗ₘ (κ ×ₖ η)) (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  constructor
  · rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  · rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]

/-- The prescribed marginals of the joint are equivalent to the two prescribed conditional
marginals for almost every source point, AGS (5.3.4)–(5.3.5). -/
theorem isCommonSourceGluing_iff_ae [MeasurableSpace.CountableOrCountablyGenerated X Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Z] (μ : Measure X) [IsFiniteMeasure μ]
    (K : Kernel X (Y × Z)) (κ : Kernel X Y) (η : Kernel X Z)
    [IsMarkovKernel K] [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsCommonSourceGluing (μ ⊗ₘ K) (μ ⊗ₘ κ) (μ ⊗ₘ η) ↔
      ∀ᵐ x ∂μ, (K x).fst = κ x ∧ (K x).snd = η x := by
  rw [IsCommonSourceGluing, ← Measure.compProd_map measurable_fst,
    ← Measure.compProd_map measurable_snd, ← Kernel.fst_eq, ← Kernel.snd_eq,
    Kernel.compProd_eq_iff, Kernel.compProd_eq_iff, Filter.eventually_and]
  rfl

/-- Uniqueness also holds if the Dirac side can differ from one fibre to another. -/
theorem eq_commonSourceGluing_of_ae_dirac [MeasurableSpace.CountableOrCountablyGenerated X Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Z] [MeasurableSingletonClass Y]
    [MeasurableSingletonClass Z] {μ : Measure X} [IsFiniteMeasure μ] {K : Kernel X (Y × Z)}
    {κ : Kernel X Y} {η : Kernel X Z} [IsMarkovKernel K] [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : IsCommonSourceGluing (μ ⊗ₘ K) (μ ⊗ₘ κ) (μ ⊗ₘ η))
    (hdir : ∀ᵐ x ∂μ, (∃ y, κ x = Measure.dirac y) ∨ ∃ z, η x = Measure.dirac z) :
    μ ⊗ₘ K = μ ⊗ₘ (κ ×ₖ η) := by
  apply Measure.compProd_congr
  filter_upwards [(isCommonSourceGluing_iff_ae μ K κ η).mp h, hdir] with x hx hd
  rw [Kernel.prod_apply]
  rcases hd with ⟨y, hy⟩ | ⟨z, hz⟩
  · rw [hy, ← hx.2]
    exact eq_prod_of_fst_eq_dirac (hx.1.trans hy)
  · rw [hz, ← hx.1]
    exact eq_prod_of_snd_eq_dirac (hx.2.trans hz)

private theorem ae_eq_of_joint_graph {ρ : Measure Ω} {μ : Measure X} {a : Ω → X} {b : Ω → Y}
    [MeasurableEq Y] {f : X → Y} (ha : Measurable a) (hb : Measurable b) (hf : Measurable f)
    (h : ρ.map (fun w ↦ (a w, b w)) = μ.map (fun x ↦ (x, f x))) : ∀ᵐ w ∂ρ, b w = f (a w) := by
  apply ae_of_ae_map (ha.prodMk hb).aemeasurable (p := fun z ↦ z.2 = f z.1)
  rw [h]
  exact (ae_map_iff (measurable_id.prodMk hf).aemeasurable
    (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))).mpr (ae_of_all _ fun _ ↦ rfl)

/-- A graph first marginal uniquely determines the joint from the other marginal. -/
theorem IsCommonSourceGluing.eq_map_of_graph_left [MeasurableEq Y] {f : X → Y} (hf : Measurable f)
    {μ : Measure X} {β : Measure (X × Z)} {ρ : Measure (X × Y × Z)}
    (h : IsCommonSourceGluing ρ (μ.map (fun x ↦ (x, f x))) β) :
    ρ = β.map (fun z ↦ (z.1, f z.1, z.2)) := by
  have hae := ae_eq_of_joint_graph measurable_fst (measurable_fst.comp measurable_snd) hf h.1
  have hm : Measurable (fun z : X × Z ↦ (z.1, f z.1, z.2)) := by fun_prop
  rw [← h.2, Measure.map_map hm (measurable_id.prodMap measurable_snd)]
  exact Measure.map_id.symm.trans <| Measure.map_congr <| hae.mono fun _ hz ↦
    Prod.ext rfl (Prod.ext hz rfl)

/-- A graph second marginal uniquely determines the joint from the first marginal. -/
theorem IsCommonSourceGluing.eq_map_of_graph_right [MeasurableEq Z] {f : X → Z} (hf : Measurable f)
    {μ : Measure X} {α : Measure (X × Y)} {ρ : Measure (X × Y × Z)}
    (h : IsCommonSourceGluing ρ α (μ.map (fun x ↦ (x, f x)))) :
    ρ = α.map (fun z ↦ (z.1, z.2, f z.1)) := by
  have hae := ae_eq_of_joint_graph measurable_fst (measurable_snd.comp measurable_snd) hf h.2
  have hm : Measurable (fun z : X × Y ↦ (z.1, z.2, f z.1)) := by fun_prop
  rw [← h.1, Measure.map_map hm (measurable_id.prodMap measurable_fst)]
  exact Measure.map_id.symm.trans <| Measure.map_congr <| hae.mono fun _ hz ↦
    Prod.ext rfl (Prod.ext rfl hz)

/-- The two consecutive marginals of AGS (5.3.6), in their original order. -/
def IsAdjacentPlanGluing (ρ : Measure ((X × Y) × Z)) (α : Measure (X × Y))
    (β : Measure (Y × Z)) : Prop := ρ.fst = α ∧ ρ.map (Prod.map Prod.snd id) = β

/-- Disintegrating over the middle variable gives a joint on the three spaces, ordered `X,Y,Z`. -/
noncomputable def adjacentGluingOfKernels (μ : Measure Y) (κ : Kernel Y X) (η : Kernel Y Z) :
    Measure ((X × Y) × Z) := (μ ⊗ₘ (κ ×ₖ η)).map (fun p ↦ ((p.2.1, p.1), p.2.2))

instance (μ : Measure Y) [IsProbabilityMeasure μ] (κ : Kernel Y X) (η : Kernel Y Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsProbabilityMeasure (adjacentGluingOfKernels μ κ η) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- This three-variable measure has the prescribed consecutive marginals. -/
theorem isAdjacentPlanGluing_of_kernels (μ : Measure Y) [SFinite μ]
    (κ : Kernel Y X) (η : Kernel Y Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] : IsAdjacentPlanGluing (adjacentGluingOfKernels μ κ η)
      ((μ ⊗ₘ κ).map Prod.swap) (μ ⊗ₘ η) := by
  have h := isCommonSourceGluing_prod μ κ η
  constructor
  · rw [Measure.fst, adjacentGluingOfKernels, Measure.map_map measurable_fst (by fun_prop),
      ← h.1, Measure.map_map measurable_swap (measurable_id.prodMap measurable_fst)]
    rfl
  · rw [adjacentGluingOfKernels,
      Measure.map_map (measurable_snd.prodMap measurable_id) (by fun_prop)]
    exact h.2

/-- The outer marginal is the mixture of the products of the two conditional distributions. -/
theorem map_outer_adjacentGluingOfKernels (μ : Measure Y) [SFinite μ] (κ : Kernel Y X)
    (η : Kernel Y Z) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (adjacentGluingOfKernels μ κ η).map (Prod.map Prod.fst id) = (κ ×ₖ η) ∘ₘ μ := by
  rw [adjacentGluingOfKernels, Measure.map_map (measurable_fst.prodMap measurable_id) (by fun_prop)]
  exact Measure.snd_compProd _ _

/-- Formula (5.3.7) for any integrable test function of the two outer coordinates. -/
theorem integral_composition_of_kernels (μ : Measure Y) (κ : Kernel Y X) (η : Kernel Y Z)
    [IsMarkovKernel κ] [IsMarkovKernel η] {f : X × Z → ℝ} (hf : Integrable f ((κ ×ₖ η) ∘ₘ μ)) :
    ∫ p, f p ∂((κ ×ₖ η) ∘ₘ μ) = ∫ y, ∫ p, f p ∂(κ y).prod (η y) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.prod_apply, Kernel.const_apply] using Kernel.integral_comp hf

/-- A graph second plan determines the outer marginal of any adjacent gluing. -/
theorem IsAdjacentPlanGluing.map_outer_of_graph_right [MeasurableEq Z]
    {g : Y → Z} (hg : Measurable g) {α : Measure (X × Y)} {ν : Measure Y}
    {ρ : Measure ((X × Y) × Z)} (h : IsAdjacentPlanGluing ρ α (ν.map (fun y ↦ (y, g y)))) :
    ρ.map (Prod.map Prod.fst id) = α.map (fun p ↦ (p.1, g p.2)) := by
  have hae := ae_eq_of_joint_graph (measurable_snd.comp measurable_fst) measurable_snd hg h.2
  have hm : Measurable (fun p : X × Y ↦ (p.1, g p.2)) := by fun_prop
  rw [← h.1, Measure.fst, Measure.map_map hm measurable_fst]
  apply Measure.map_congr
  filter_upwards [hae] with p hp
  exact Prod.ext rfl hp

/-- Composition of two graph plans is induced by composition of their maps. -/
theorem IsAdjacentPlanGluing.map_outer_of_graphs [MeasurableEq Z]
    {f : X → Y} {g : Y → Z} (hf : Measurable f) (hg : Measurable g) {μ : Measure X}
    {ν : Measure Y} {ρ : Measure ((X × Y) × Z)}
    (h : IsAdjacentPlanGluing ρ (μ.map (fun x ↦ (x, f x))) (ν.map (fun y ↦ (y, g y)))) :
    ρ.map (Prod.map Prod.fst id) = μ.map (fun x ↦ (x, (g ∘ f) x)) := by
  have hm : Measurable (fun p : X × Y ↦ (p.1, g p.2)) := by fun_prop
  rw [h.map_outer_of_graph_right hg]
  exact Measure.map_map hm (show Measurable (fun x ↦ (x, f x)) by fun_prop)

/-- A common intermediate marginal is necessary for two consecutive plans to glue. -/
theorem IsAdjacentPlanGluing.snd_eq_fst {ρ : Measure ((X × Y) × Z)} {α : Measure (X × Y)}
    {β : Measure (Y × Z)} (h : IsAdjacentPlanGluing ρ α β) : α.snd = β.fst := by
  rw [← h.1, ← h.2, Measure.snd, Measure.fst, Measure.fst,
    Measure.map_map measurable_snd measurable_fst,
    Measure.map_map measurable_fst (measurable_snd.prodMap measurable_id)]
  rfl

/-- A disintegration of the second plan suffices for existence of an adjacent gluing. -/
theorem exists_adjacentGluing_iff_of_kernel (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (Y × Z)) (η : Kernel Y Z) [IsMarkovKernel η]
    (hη : β.toMeasure.fst ⊗ₘ η = β) :
    (∃ ρ : ProbabilityMeasure ((X × Y) × Z), IsAdjacentPlanGluing ρ.toMeasure α β) ↔
      α.toMeasure.snd = β.toMeasure.fst := by
  constructor
  · rintro ⟨_, h⟩
    exact h.snd_eq_fst
  · intro hm
    let ρ := α.toMeasure ⊗ₘ η.comap Prod.snd measurable_snd
    refine ⟨⟨ρ, inferInstanceAs (IsProbabilityMeasure (_ ⊗ₘ _))⟩, Measure.fst_compProd _ _, ?_⟩
    change (α.toMeasure ⊗ₘ η.comap Prod.snd measurable_snd).map (Prod.map Prod.snd id) = β
    rw [EVIPaper.FiniteMeasureOps.map_compProd_comap]
    change α.toMeasure.snd ⊗ₘ η = β
    rw [hm, hη]

/-- The outer marginal couples the first and last one-dimensional marginals. -/
theorem IsAdjacentPlanGluing.outer_marginals {ρ : Measure ((X × Y) × Z)} {α : Measure (X × Y)}
    {β : Measure (Y × Z)} (h : IsAdjacentPlanGluing ρ α β) :
    (ρ.map (Prod.map Prod.fst id)).fst = α.fst ∧ (ρ.map (Prod.map Prod.fst id)).snd = β.snd := by
  constructor
  · rw [← h.1, Measure.fst, Measure.fst, Measure.fst,
      Measure.map_map measurable_fst (measurable_fst.prodMap measurable_id),
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [← h.2, Measure.snd, Measure.snd,
      Measure.map_map measurable_snd (measurable_fst.prodMap measurable_id),
      Measure.map_map measurable_snd (measurable_snd.prodMap measurable_id)]
    rfl

section Tight

variable [MetricSpace Z] [SeparableSpace Z] [BorelSpace Z]

/-- AGS Lemma 5.3.2. Tightness of the last marginal suffices to glue two plans over their
common first marginal, even when the first two spaces are arbitrary measurable spaces. -/
theorem exists_commonSourceGluing_of_tight (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (X × Z)) (hm : α.toMeasure.fst = β.toMeasure.fst)
    (hβ : IsTightMeasureSet {β.toMeasure.snd}) :
    ∃ ρ : ProbabilityMeasure (X × Y × Z), IsCommonSourceGluing ρ.toMeasure α β := by
  obtain ⟨η, hη, hd⟩ := exists_disintegration_prod β.toMeasure hβ
  let ν := α.toMeasure ⊗ₘ η.comap Prod.fst measurable_fst
  let F (p : (X × Y) × Z) := (p.1.1, p.1.2, p.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine ⟨⟨ν.map F, inferInstanceAs (IsProbabilityMeasure (Measure.map _ (_ ⊗ₘ _)))⟩, ?_, ?_⟩
  · change (ν.map F).map (Prod.map id Prod.fst) = α
    rw [Measure.map_map (measurable_id.prodMap measurable_fst) hF]
    exact Measure.fst_compProd _ _
  · change (ν.map F).map (Prod.map id Prod.snd) = β
    rw [Measure.map_map (measurable_id.prodMap measurable_snd) hF]
    change (α.toMeasure ⊗ₘ η.comap Prod.fst measurable_fst).map (Prod.map Prod.fst id) = β
    rw [EVIPaper.FiniteMeasureOps.map_compProd_comap]
    exact (congrArg (fun m ↦ m ⊗ₘ η) hm).trans hd

/-- The common-marginal criterion (5.3.6), assuming only tightness of the last marginal. -/
theorem exists_adjacentGluing_iff_of_tight (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (Y × Z)) (hβ : IsTightMeasureSet {β.toMeasure.snd}) :
    (∃ ρ : ProbabilityMeasure ((X × Y) × Z), IsAdjacentPlanGluing ρ.toMeasure α β) ↔
      α.toMeasure.snd = β.toMeasure.fst := by
  obtain ⟨η, hη, hd⟩ := exists_disintegration_prod β.toMeasure hβ
  exact exists_adjacentGluing_iff_of_kernel _ _ η hd

variable [MetricSpace X] [SeparableSpace X] [BorelSpace X]

/-- A common-middle gluing whose outer marginal satisfies (5.3.7) for every choice of
conditional kernels of the input plans. -/
theorem exists_composition_gluing (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (Y × Z)) (hm : α.toMeasure.snd = β.toMeasure.fst)
    (hα : IsTightMeasureSet {α.toMeasure.fst}) (hβ : IsTightMeasureSet {β.toMeasure.snd}) :
    ∃ ρ : ProbabilityMeasure ((X × Y) × Z), IsAdjacentPlanGluing ρ.toMeasure α β ∧
      ∀ (κ : Kernel Y X) (η : Kernel Y Z) [IsMarkovKernel κ] [IsMarkovKernel η],
        β.toMeasure.fst ⊗ₘ κ = α.toMeasure.map Prod.swap → β.toMeasure.fst ⊗ₘ η = β →
        ρ.toMeasure.map (Prod.map Prod.fst id) = (κ ×ₖ η) ∘ₘ β.toMeasure.fst := by
  obtain ⟨K, hK, hback⟩ :=
    exists_disintegration_prod (α.toMeasure.map Prod.swap) (by simpa using hα)
  obtain ⟨L, hL, hforward⟩ := exists_disintegration_prod β.toMeasure hβ
  rw [Measure.fst_map_swap, hm] at hback
  have hreversed : (β.toMeasure.fst ⊗ₘ K).map Prod.swap = α := by
    rw [hback, Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  obtain ⟨h₁, h₂⟩ := isAdjacentPlanGluing_of_kernels β.toMeasure.fst K L
  refine ⟨⟨adjacentGluingOfKernels β.toMeasure.fst K L, inferInstance⟩,
    ⟨h₁.trans hreversed, h₂.trans hforward⟩, ?_⟩
  intro κ η _ _ hκ hη
  refine (map_outer_adjacentGluingOfKernels _ _ _).trans (Measure.comp_congr ?_)
  filter_upwards [Kernel.ae_eq_of_compProd_eq (hback.trans hκ.symm),
    Kernel.ae_eq_of_compProd_eq (hforward.trans hη.symm)] with y hy hz
  simp only [Kernel.prod_apply, hy, hz]

/-- Composition of two probability plans with compatible middle marginals. -/
noncomputable def composePlans (α : ProbabilityMeasure (X × Y)) (β : ProbabilityMeasure (Y × Z))
    (hm : α.toMeasure.snd = β.toMeasure.fst) (hα : IsTightMeasureSet {α.toMeasure.fst})
    (hβ : IsTightMeasureSet {β.toMeasure.snd}) : ProbabilityMeasure (X × Z) :=
  (exists_composition_gluing α β hm hα hβ).choose.map (Prod.map Prod.fst id)

/-- The composition has the initial and final marginals of the two plans. -/
theorem composePlans_mem_transportPlans (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (Y × Z)) (hm : α.toMeasure.snd = β.toMeasure.fst)
    (hα : IsTightMeasureSet {α.toMeasure.fst}) (hβ : IsTightMeasureSet {β.toMeasure.snd}) :
    composePlans α β hm hα hβ ∈ transportPlans (α.map Prod.fst) (β.map Prod.snd) :=
  (exists_composition_gluing α β hm hα hβ).choose_spec.1.outer_marginals

/-- A pair of conditional kernels computes the composition independently of their versions. -/
theorem composePlans_eq_of_disintegrations (α : ProbabilityMeasure (X × Y))
    (β : ProbabilityMeasure (Y × Z)) (hm : α.toMeasure.snd = β.toMeasure.fst)
    (hα : IsTightMeasureSet {α.toMeasure.fst}) (hβ : IsTightMeasureSet {β.toMeasure.snd})
    (κ : Kernel Y X) (η : Kernel Y Z) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : β.toMeasure.fst ⊗ₘ κ = α.toMeasure.map Prod.swap) (hη : β.toMeasure.fst ⊗ₘ η = β) :
    (composePlans α β hm hα hβ).toMeasure = (κ ×ₖ η) ∘ₘ β.toMeasure.fst :=
  (exists_composition_gluing α β hm hα hβ).choose_spec.2 κ η hκ hη

/-- Graph plans compose according to the original maps, as in Remark 5.3.3. -/
theorem composePlans_eq_graphPlan {α : ProbabilityMeasure (X × Y)} {β : ProbabilityMeasure (Y × Z)}
    (hm : α.toMeasure.snd = β.toMeasure.fst)
    (hα : IsTightMeasureSet {α.toMeasure.fst}) (hβ : IsTightMeasureSet {β.toMeasure.snd})
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) (ha : α = graphPlan μ f) (hb : β = graphPlan ν g) :
    composePlans α β hm hα hβ = graphPlan μ (g ∘ f) := by
  subst α β
  apply Subtype.ext
  exact (exists_composition_gluing _ _ hm hα hβ).choose_spec.1.map_outer_of_graphs hf hg

end Tight

end GradientFlows
