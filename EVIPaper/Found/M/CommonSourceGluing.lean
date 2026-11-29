module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.FiniteGluing
public import EVIPaper.Found.M.TransportGrowth
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! codex. Finite sources and dependent conditional products. -/

@[expose] public section

namespace EVIPaper
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal

namespace FinitePlan
variable {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]

/-- Independent product of finitely many probability kernels conditional on their common input. -/
noncomputable def commonSourceKernel (κ : (i : ι) → Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel X ((i : ι) → Y i) where
  toFun x := Measure.pi fun i ↦ κ i x
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.univ.measurable_fun_prod fun i _ ↦ (κ i).measurable_coe (hs i (mem_univ i))

instance (κ : (i : ι) → Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (commonSourceKernel κ) where
  isProbabilityMeasure x := show IsProbabilityMeasure (Measure.pi fun i ↦ κ i x) by infer_instance

/-- Each conditional law is an exact marginal, at every input point. -/
theorem map_eval_commonSourceKernel (κ : (i : ι) → Kernel X (Y i)) [∀ i, IsMarkovKernel (κ i)]
    (i : ι) : (commonSourceKernel κ).map (Function.eval i) = κ i := by
  ext x s hs
  rw [Kernel.map_apply _ (measurable_pi_apply i)]
  change (Measure.pi (fun j ↦ κ j x)).map (Function.eval i) s = _
  rw [(measurePreserving_eval (fun j ↦ κ j x) i).map_eq]

/-- A finite family with the same first marginal glues with all joint source-label
projections preserved exactly. No underlying space has to be inhabited. -/
theorem exists_commonSource_gluing [∀ i, StandardBorelSpace (Y i)]
    (μ : FiniteMeasure X) (η : (i : ι) → FiniteMeasure (X × Y i)) (hη : ∀ i, first (η i) = μ) :
    ∃ π : FiniteMeasure (X × ((i : ι) → Y i)), first π = μ ∧
      ∀ i, π.map (fun z ↦ (z.1, z.2 i)) = η i := by
  classical
  by_cases hμ : μ = 0
  · refine ⟨0, by simp [first, hμ], fun i ↦ ?_⟩
    rw [FiniteMeasureOps.map_zero]
    exact ((first_zero_iff _).mp ((hη i).trans hμ)).symm
  have (i : ι) : Nonempty (Y i) := by
    by_contra! h
    let : IsEmpty (Y i) := h
    have zeroPlan : η i = 0 := FiniteMeasure.toMeasure_injective (Measure.eq_zero_of_isEmpty _)
    exact hμ ((hη i).symm.trans (by simp [zeroPlan, first]))
  let κ : (i : ι) → Kernel X (Y i) := fun i ↦ (η i).toMeasure.condKernel
  let π : FiniteMeasure (X × ((i : ι) → Y i)) :=
    ⟨μ.toMeasure ⊗ₘ commonSourceKernel κ, inferInstance⟩
  refine ⟨π, FiniteMeasure.toMeasure_injective (Measure.fst_compProd _ _), fun i ↦ ?_⟩
  apply FiniteMeasure.toMeasure_injective
  change (μ.toMeasure ⊗ₘ commonSourceKernel κ).map (Prod.map id (Function.eval i)) = _
  rw [← Measure.compProd_map (measurable_pi_apply i), map_eval_commonSourceKernel]
  have hm : (η i).toMeasure.fst = μ.toMeasure := congrArg FiniteMeasure.toMeasure (hη i)
  rw [← hm]
  exact Measure.disintegrate _ _

/-- A common source with the complete joint graph and positive-source label projections. -/
structure IsWeightedSourceGluing (μ : FiniteMeasure X) (ν : (i : ι) → FiniteMeasure (Y i))
    (T : (i : ι) → Y i → X) (q : (i : ι) → Y i → ℝ≥0)
    (π : FiniteMeasure (X × ((i : ι) → Y i))) : Prop where
  first_eq : first π = μ
  graph_eq : ∀ i, π.toMeasure.map (fun z ↦ (z.1, z.2 i)) =
    ((ν i).toMeasure.withDensity (fun y ↦ (q i y : ℝ≥0∞) ^ 2)).map (fun y ↦ (T i y, y))
  label_eq : ∀ i, π.toMeasure.map (fun z ↦ z.2 i) =
    (ν i).toMeasure.withDensity (fun y ↦ (q i y : ℝ≥0∞) ^ 2)
  ae_support : ∀ᵐ z ∂π.toMeasure, ∀ i, 0 < q i (z.2 i) ∧ T i (z.2 i) = z.1

/-- Joint conditional law of source-normalized labels. A vanishing radial weight drops
the label only from this common-source law. No atomlessness or density is required. -/
theorem exists_weightedSourceGluing [MeasurableEq X] [∀ i, StandardBorelSpace (Y i)]
    (μ : FiniteMeasure X) (ν : (i : ι) → FiniteMeasure (Y i)) (T : (i : ι) → Y i → X)
    (q : (i : ι) → Y i → ℝ≥0) (hT : ∀ i, Measurable (T i)) (hq : ∀ i, Measurable (q i))
    (hpush : ∀ i, transportGrowthMeasure (ν i).toMeasure (T i) (q i) = μ.toMeasure) :
    ∃ π, IsWeightedSourceGluing μ ν T q π := by
  classical
  let Ω (i : ι) := (ν i).toMeasure.withDensity (fun y ↦ (q i y : ℝ≥0∞) ^ 2)
  have hΩ (i : ι) : (Ω i).map (T i) = μ.toMeasure := hpush i
  have (i : ι) : IsFiniteMeasure (Ω i) := by
    have : IsFiniteMeasure ((Ω i).map (T i)) := hΩ i ▸ inferInstance
    exact Measure.isFiniteMeasure_of_map (hT i).aemeasurable
  let η (i : ι) : FiniteMeasure (X × Y i) := ⟨(Ω i).map (fun y ↦ (T i y, y)), inferInstance⟩
  have hg (i : ι) : Measurable (fun y ↦ (T i y, y)) := (hT i).prodMk measurable_id
  have hη (i : ι) : first (η i) = μ := by
    apply FiniteMeasure.toMeasure_injective
    change ((Ω i).map (fun y ↦ (T i y, y))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hg i)]
    exact hΩ i
  obtain ⟨π, hπ, hp⟩ := exists_commonSource_gluing μ η hη
  have hgraph (i : ι) : π.toMeasure.map (fun z ↦ (z.1, z.2 i)) =
      (Ω i).map (fun y ↦ (T i y, y)) := congrArg FiniteMeasure.toMeasure (hp i)
  have hpair (i : ι) : Measurable (fun z : X × ((j : ι) → Y j) ↦ (z.1, z.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨π, hπ, hgraph, fun i ↦ ?_, ae_all_iff.mpr fun i ↦ ?_⟩
  · have he := congrArg (fun ρ : Measure (X × Y i) ↦ ρ.map Prod.snd) (hgraph i)
    rw [Measure.map_map measurable_snd (hpair i), Measure.map_map measurable_snd (hg i)] at he
    simpa only [Function.comp_def, Measure.map_id'] using he
  · let P (p : X × Y i) := 0 < q i p.2 ∧ T i p.2 = p.1
    have hP : MeasurableSet {p | P p} :=
      (measurableSet_lt measurable_const ((hq i).comp measurable_snd)).inter
        (measurableSet_eq_fun ((hT i).comp measurable_snd) measurable_fst)
    have hrad : ∀ᵐ y ∂Ω i, 0 < q i y := by
      apply (ae_withDensity_iff ((hq i).coe_nnreal_ennreal.pow_const 2)).mpr
      exact .of_forall fun y hy ↦ pos_iff_ne_zero.mpr fun he ↦ hy (by simp [he])
    have hall : ∀ᵐ p ∂(Ω i).map (fun y ↦ (T i y, y)), P p :=
      (ae_map_iff (hg i).aemeasurable hP).mpr (hrad.mono fun _ hy ↦ ⟨hy, rfl⟩)
    rw [← hgraph i] at hall
    exact ae_of_ae_map (hpair i).aemeasurable hall

omit [Fintype ι] in
/-- Inverting the squared source weight recovers exactly the positive-source part of each
original law. Adding the zero-source labels restores all creation contributions. -/
theorem IsWeightedSourceGluing.lintegral_deweight_add_creation
    {μ : FiniteMeasure X} {ν : (i : ι) → FiniteMeasure (Y i)} {T : (i : ι) → Y i → X}
    {q : (i : ι) → Y i → ℝ≥0} {π : FiniteMeasure (X × ((i : ι) → Y i))}
    (h : IsWeightedSourceGluing μ ν T q π) (i : ι) (hq : Measurable (q i))
    {F : Y i → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, ((q i (z.2 i) : ℝ≥0∞) ^ 2)⁻¹ * F (z.2 i) ∂π.toMeasure) +
      ∫⁻ y in {y | q i y = 0}, F y ∂(ν i).toMeasure = ∫⁻ y, F y ∂(ν i).toMeasure := by
  classical
  let w (y : Y i) := (q i y : ℝ≥0∞) ^ 2
  have hw : Measurable w := hq.coe_nnreal_ennreal.pow_const 2
  have hmap := lintegral_map (μ := π.toMeasure) (hw.inv.mul hF)
    ((measurable_pi_apply i).comp measurable_snd)
  change (∫⁻ y, (w y)⁻¹ * F y ∂π.toMeasure.map (fun z ↦ z.2 i)) =
    (∫⁻ z, (w (z.2 i))⁻¹ * F (z.2 i) ∂π.toMeasure) at hmap
  change (∫⁻ z, (w (z.2 i))⁻¹ * F (z.2 i) ∂π.toMeasure) + _ = _
  rw [← hmap, h.label_eq]
  have hden := lintegral_withDensity_eq_lintegral_mul (ν i).toMeasure hw (hw.inv.mul hF)
  change (∫⁻ y, (w y)⁻¹ * F y ∂(ν i).toMeasure.withDensity w) =
    ∫⁻ y, w y * ((w y)⁻¹ * F y) ∂(ν i).toMeasure at hden
  rw [hden]
  let A := {y | q i y = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun hq measurable_const
  have he (y : Y i) : w y * ((w y)⁻¹ * F y) = Aᶜ.indicator F y := by
    by_cases hy : q i y = 0
    · simp [w, hy, A]
    · have h0 : w y ≠ 0 := by simpa [w] using hy
      have hf : w y ≠ ⊤ := by simp [w]
      rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hf, one_mul, indicator_of_mem]
      exact hy
  simp_rw [he]
  rw [lintegral_indicator hA.compl, add_comm]
  exact lintegral_add_compl F hA

end FinitePlan

end EVIPaper
