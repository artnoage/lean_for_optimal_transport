module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Topology.MetricSpace.Completion

/-!
# Disintegration of tight Borel probabilities

AGS, *Gradient Flows*, second edition (2008), §5.3, pp. 121–122, (5.3.1)–(5.3.3).
A measurable family of probability measures is a Markov kernel. A tight marginal on a
separable metric space suffices to construct the conditional kernel. The completion supplies
a standard Borel space, and the inclusion has a measurable inverse on a conull union of
compact sets.

Author: codex
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace UniformSpace
open scoped ENNReal

namespace GradientFlows

section Families

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A probability-valued family is Borel exactly when its evaluations on open sets are Borel. -/
theorem measurable_measureFamily_iff_isOpen [TopologicalSpace Y] [BorelSpace Y]
    (m : X → Measure Y) [∀ x, IsProbabilityMeasure (m x)] :
    Measurable m ↔ ∀ s : Set Y, IsOpen s → Measurable (fun x ↦ m x s) :=
  ⟨fun hm _ hs ↦ (Measure.measurable_coe hs.measurableSet).comp hm,
    fun h ↦ .measure_of_isPiSystem_of_isProbabilityMeasure
      BorelSpace.measurable_eq isPiSystem_isOpen h⟩

/-- Formula (5.3.1) for nonnegative extended-real Borel functions. -/
theorem measurable_lintegral_measureFamily (κ : Kernel X Y) [IsSFiniteKernel κ]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x ↦ ∫⁻ y, f (x, y) ∂κ x) := hf.lintegral_kernel_prod_right'

/-- Formula (5.3.1) for real Borel functions, including all bounded Borel integrands. -/
theorem measurable_integral_measureFamily (κ : Kernel X Y) [IsSFiniteKernel κ]
    {f : X × Y → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ ∫ y, f (x, y) ∂κ x) :=
  hf.stronglyMeasurable.integral_kernel_prod_right'.measurable

/-- The measure obtained by integrating the family is uniquely specified by its integrals. -/
theorem eq_compProd_iff_lintegral (ν : Measure X) [SFinite ν] (κ : Kernel X Y)
    [IsSFiniteKernel κ] (μ : Measure (X × Y)) :
    μ = ν ⊗ₘ κ ↔ ∀ f : X × Y → ℝ≥0∞, Measurable f →
      ∫⁻ z, f z ∂μ = ∫⁻ x, ∫⁻ y, f (x, y) ∂κ x ∂ν := by
  constructor
  · rintro rfl f hf
    exact Measure.lintegral_compProd hf
  · intro h
    exact Measure.ext_of_lintegral _ fun f hf ↦ (h f hf).trans (Measure.lintegral_compProd hf).symm

/-- Every Borel probability family and probability marginal determine a unique joint law. -/
theorem existsUnique_compProd_probability (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ∃! μ : Measure (X × Y), IsProbabilityMeasure μ ∧ ∀ f : X × Y → ℝ≥0∞, Measurable f →
      ∫⁻ z, f z ∂μ = ∫⁻ x, ∫⁻ y, f (x, y) ∂κ x ∂ν :=
  ⟨ν ⊗ₘ κ, ⟨inferInstance, (eq_compProd_iff_lintegral ν κ _).mp rfl⟩,
    fun μ hμ ↦ (eq_compProd_iff_lintegral ν κ μ).mpr hμ.2⟩

end Families

/-- A tight measure is carried by a countable union of compact sets. -/
theorem exists_compact_cover_ae_of_tight {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {ν : Measure Y} (hν : IsTightMeasureSet {ν}) :
    ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧ ∀ᵐ y ∂ν, y ∈ ⋃ n, K n := by
  obtain ⟨ε, _, hε, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hK (n : ℕ) : ∃ K : Set Y, IsCompact K ∧ ν Kᶜ ≤ ε n := by
    obtain ⟨K, hK, hbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hν
      (ε n) (hε n).1
    exact ⟨K, hK, hbound ν (mem_singleton _)⟩
  choose K hcomp hbound using hK
  refine ⟨K, hcomp, ?_⟩
  change ν (⋃ n, K n)ᶜ = 0
  exact le_antisymm (ge_of_tendsto' hlim fun n ↦
    (measure_mono (compl_subset_compl.mpr (subset_iUnion K n))).trans (hbound n)) bot_le

section Product

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace Y]

/-- Product disintegration (Theorem 5.3.1). Only the second marginal needs to be tight. -/
theorem exists_disintegration_prod (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (hμ : IsTightMeasureSet {μ.snd}) :
    ∃ κ : Kernel X Y, IsMarkovKernel κ ∧ μ.fst ⊗ₘ κ = μ := by
  let : MeasurableSpace (Completion Y) := borel _
  have : BorelSpace (Completion Y) := ⟨rfl⟩
  have : Nonempty Y := nonempty_of_isProbabilityMeasure μ.snd
  let e : Y → Completion Y := (↑)
  have : Nonempty (Completion Y) := ‹Nonempty Y›.map e
  have he : Isometry e := Completion.coe_isometry
  obtain ⟨K, hK, hcover⟩ := exists_compact_cover_ae_of_tight hμ
  let C := ⋃ n, K n
  have hRange : MeasurableSet (range (e ∘ ((↑) : C → Y))) := by
    rw [Set.range_comp, Subtype.range_coe, Set.image_iUnion]
    exact MeasurableSet.iUnion fun n ↦ ((hK n).image he.continuous).isClosed.measurableSet
  have hEmb := (he.isEmbedding.comp Topology.IsEmbedding.subtypeVal).measurableEmbedding hRange
  obtain ⟨g, hg, hge⟩ := hEmb.exists_measurable_extend measurable_subtype_coe (fun _ ↦ ‹Nonempty Y›)
  have hge_ae : ∀ᵐ z ∂μ, g (e z.2) = z.2 := by
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hcover] with z hz
    exact congrFun hge (⟨z.2, hz⟩ : C)
  let ρ := μ.map (Prod.map id e)
  have hρfst : ρ.fst = μ.fst :=
    Measure.fst_map_prodMk measurable_fst (he.continuous.measurable.comp measurable_snd)
  refine ⟨ρ.condKernel.map g, Kernel.IsMarkovKernel.map _ hg, ?_⟩
  rw [Measure.compProd_map hg, ← hρfst, ρ.disintegrate ρ.condKernel]
  change (μ.map (Prod.map id e)).map (Prod.map id g) = μ
  rw [Measure.map_map (measurable_id.prodMap hg) (measurable_id.prodMap he.continuous.measurable)]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hge_ae] with z hz
  exact Prod.ext rfl hz

/-- Finite kernels reconstructing the same joint measure agree almost everywhere. -/
theorem ae_eq_disintegration_prod (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    {κ η : Kernel X Y} [IsFiniteKernel κ] [IsFiniteKernel η]
    (hκ : μ.fst ⊗ₘ κ = μ) (hη : μ.fst ⊗ₘ η = μ) : κ =ᵐ[μ.fst] η :=
  Kernel.ae_eq_of_compProd_eq (hκ.trans hη.symm)

end Product

section Fibers

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The two defining equations of disintegration along `π`, AGS (5.3.2) and (5.3.3). -/
structure IsDisintegration (μ : Measure X) (π : X → Y) (κ : Kernel Y X) : Prop where
  fiber : ∀ᵐ y ∂μ.map π, κ y (π ⁻¹' {y})ᶜ = 0
  lintegral : ∀ f : X → ℝ≥0∞, Measurable f →
    ∫⁻ x, f x ∂μ = ∫⁻ y, ∫⁻ x in π ⁻¹' {y}, f x ∂κ y ∂μ.map π

/-- A kernel satisfies the fiber and integral equations exactly when it reconstructs the joint
law of `π` and the identity. -/
theorem isDisintegration_iff_compProd [MeasurableEq Y] (μ : Measure X) [IsFiniteMeasure μ]
    {π : X → Y} (hπ : Measurable π) (κ : Kernel Y X) [IsSFiniteKernel κ] :
    IsDisintegration μ π κ ↔ μ.map π ⊗ₘ κ = μ.map (fun x ↦ (π x, x)) := by
  have hGraph : Measurable (fun x ↦ (π x, x)) := hπ.prodMk measurable_id
  constructor
  · intro h
    apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_compProd hf, lintegral_map hf hGraph,
      h.lintegral (fun x ↦ f (π x, x)) (hf.comp hGraph)]
    apply lintegral_congr_ae
    filter_upwards [h.fiber] with y hy
    have hmem : ∀ᵐ x ∂κ y, x ∈ π ⁻¹' {y} := hy
    rw [Measure.restrict_eq_self_of_ae_mem hmem]
    apply lintegral_congr_ae
    filter_upwards [hmem] with x hx
    exact congrArg (fun z ↦ f (z, x)) (show π x = y from hx).symm
  · intro h
    have hgraph_ae : ∀ᵐ z ∂μ.map π ⊗ₘ κ, π z.2 = z.1 := by
      rw [h]
      apply (ae_map_iff (p := fun z : Y × X ↦ π z.2 = z.1) hGraph.aemeasurable
        (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst)).mpr
      exact Eventually.of_forall fun _ ↦ rfl
    have hmem : ∀ᵐ y ∂μ.map π, ∀ᵐ x ∂κ y, x ∈ π ⁻¹' {y} :=
      Measure.ae_ae_of_ae_compProd (p := fun z ↦ π z.2 = z.1) hgraph_ae
    constructor
    · filter_upwards [hmem] with y hy using (show κ y (π ⁻¹' {y})ᶜ = 0 from hy)
    · intro f hf
      have hint := Measure.lintegral_compProd (μ := μ.map π) (κ := κ) (hf.comp measurable_snd)
      rw [h, lintegral_map (hf.comp measurable_snd) hGraph] at hint
      refine hint.trans (lintegral_congr_ae ?_)
      filter_upwards [hmem] with y hy
      rw [Measure.restrict_eq_self_of_ae_mem hy]
      rfl

/-- Two finite kernels satisfying (5.3.2)–(5.3.3) agree outside one null set. -/
theorem IsDisintegration.ae_eq [MeasurableEq Y] [MeasurableSpace.CountableOrCountablyGenerated Y X]
    {μ : Measure X} [IsFiniteMeasure μ] {π : X → Y} (hπ : Measurable π)
    {κ η : Kernel Y X} [IsFiniteKernel κ] [IsFiniteKernel η]
    (hκ : IsDisintegration μ π κ) (hη : IsDisintegration μ π η) : κ =ᵐ[μ.map π] η :=
  Kernel.ae_eq_of_compProd_eq (((isDisintegration_iff_compProd μ hπ κ).mp hκ).trans
    ((isDisintegration_iff_compProd μ hπ η).mp hη).symm)

/-- Theorem 5.3.1 for a Borel map. Tightness of the given probability on its source suffices;
the target need only have a measurable diagonal. -/
theorem exists_disintegration [MetricSpace X] [BorelSpace X] [SeparableSpace X] [MeasurableEq Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : IsTightMeasureSet {μ})
    {π : X → Y} (hπ : Measurable π) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧ IsDisintegration μ π κ := by
  let ρ := μ.map (fun x ↦ (π x, x))
  have hfst : ρ.fst = μ.map π := Measure.fst_map_prodMk hπ measurable_id
  have hsnd : ρ.snd = μ := (Measure.snd_map_prodMk hπ measurable_id).trans Measure.map_id
  obtain ⟨κ, hκ, hρ⟩ := exists_disintegration_prod ρ (hsnd ▸ hμ)
  exact ⟨κ, hκ, (isDisintegration_iff_compProd μ hπ κ).mpr (hfst ▸ hρ)⟩

/-- Existence and almost-everywhere uniqueness for an inner regular Borel probability, in
particular for every probability on a Radon separable metric space. -/
theorem exists_disintegration_of_innerRegular [MetricSpace X] [BorelSpace X] [SeparableSpace X]
    [MeasurableEq Y] (μ : Measure X) [IsProbabilityMeasure μ] [Measure.InnerRegular μ]
    {π : X → Y} (hπ : Measurable π) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧ IsDisintegration μ π κ ∧
      ∀ η : Kernel Y X, IsMarkovKernel η → IsDisintegration μ π η → η =ᵐ[μ.map π] κ := by
  obtain ⟨κ, hκ, hdis⟩ := exists_disintegration μ isTightMeasureSet_singleton_of_innerRegular hπ
  exact ⟨κ, hκ, hdis, fun η _ hη ↦ hη.ae_eq hπ hdis⟩

end Fibers

end GradientFlows
