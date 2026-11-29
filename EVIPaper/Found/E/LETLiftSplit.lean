module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.E.PlanSplitting

/-! codex. Restrict the completed inverse-density lift over a measurable target
set. Its homogeneous endpoints are the four measures in (2.36), including the
uncoupled source and target. For an ordinary minimizer both cone restrictions
are optimal for those endpoints. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Weighting the restricted first marginal by the original inverse density
recovers the source selected in (2.36). -/
theorem restrictedSource_withDensity_inverseWeight (μ : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) (F : Set X)
    (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    (restrictedSource γ F).withDensity (fun x ↦
      ENNReal.ofReal (inverseWeight (γ : Measure (X × X)).fst μ x)) = selectedSource μ γ F := by
  let m := (γ : Measure (X × X)).fst
  let u := fun x ↦ ENNReal.ofReal (inverseWeight m μ x)
  have hac : selectedSource μ γ F ≪ m := (selectedSource_ac_restrictedSource μ γ F h).trans
    (Measure.absolutelyContinuous_of_le (restrictedSource_le γ F))
  have hactive : ∀ᵐ x ∂selectedSource μ γ F, x ∈ activeSet m μ :=
    ae_iff.mpr (hac (measure_compl_activeSet h))
  calc
    (restrictedSource γ F).withDensity u =
        ((selectedSource μ γ F).withDensity (m.rnDeriv μ)).withDensity u := by
      rw [selectedSource_withDensity_marginal μ γ F h]
    _ = (selectedSource μ γ F).withDensity (m.rnDeriv μ * u) :=
      (withDensity_mul _ (Measure.measurable_rnDeriv m μ) (measurable_inverseWeight m μ).ennreal_ofReal).symm
    _ = (selectedSource μ γ F).withDensity 1 := by
      apply withDensity_congr_ae
      filter_upwards [hactive] with x hx
      have hp : 0 < (m.rnDeriv μ x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
      obtain ⟨hz, ht⟩ := ENNReal.toReal_pos_iff.mp hp
      change m.rnDeriv μ x * ENNReal.ofReal (inverseWeight m μ x) = 1
      rw [inverseWeight, ite_eq_right hp.ne', ENNReal.ofReal_inv_of_pos hp, ENNReal.ofReal_toReal ht.ne,
        ENNReal.mul_inv_cancel hz.ne' ht.ne]
    _ = selectedSource μ γ F := withDensity_one

/-- Only the lifted ordinary pairs ending over the cut contribute source mass.
Source-only legs end at the apex, and target-only legs start there. -/
theorem source_restrict_conePlanOfOrdinary (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {F : Set X} (hF : MeasurableSet F) (h₀ : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    homogeneousMarginalAt 0 ((conePlanOfOrdinary μ ν γ).restrict (ConePair.targetOver F)) =
      selectedSource μ γ F := by
  have hi : Measurable (inversePair μ ν γ) :=
    ((measurable_inverseLift _ _).comp measurable_fst).prodMk
      ((measurable_inverseLift _ _).comp measurable_snd)
  have hd : Measurable (fun x : X ↦ (unitLift x, (apex : PhysicalCone X))) :=
    measurable_unitLift.prodMk measurable_const
  have hc : Measurable (fun x : X ↦ ((apex : PhysicalCone X), unitLift x)) :=
    measurable_const.prodMk measurable_unitLift
  have ht := ConePair.measurableSet_targetOver hF
  have hinv : inversePair μ ν γ ⁻¹' ConePair.targetOver F = Prod.snd ⁻¹' F := by
    ext z
    constructor
    · rintro ⟨q, hq, e⟩
      have eq : q.1 = z.2 := congrArg Prod.fst (embedding_positive.injective e)
      change z.2 ∈ F
      exact eq ▸ hq
    · intro hz
      exact ⟨_, hz, rfl⟩
  have hdel : (fun x : X ↦ (unitLift x, (apex : PhysicalCone X))) ⁻¹' ConePair.targetOver F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨q, _, e⟩
    cases congrArg PhysicalCone.raw e
  simp only [homogeneousMarginalAt_first, FinitePlan.first, FiniteMeasure.toMeasure_map,
    FiniteMeasure.restrict_measure_eq, conePlanOfOrdinary, apexSplitPlan, FiniteMeasure.toMeasure_add,
    Measure.restrict_add, Measure.restrict_map hi ht, Measure.restrict_map hd ht,
    Measure.restrict_map hc ht, hinv, hdel, Measure.restrict_empty, Measure.map_zero, zero_add,
    Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hi,
    Measure.map_map measurable_fst hc, Function.comp_def, homogeneousMarginal_add,
    homogeneousMarginal_apex, add_zero]
  let m := (γ : Measure (X × X)).fst
  change homogeneousMarginal (((γ : Measure (X × X)).restrict (Prod.snd ⁻¹' F)).map
    (inverseLift m μ ∘ Prod.fst)) = _
  rw [← Measure.map_map (measurable_inverseLift m μ) measurable_fst]
  exact (homogeneousMarginal_map_inverseLift m μ (restrictedSource γ F)).trans
    (restrictedSource_withDensity_inverseWeight μ γ F h₀)

/-- The two restrictions of the explicit cone lift have exactly the ordinary
endpoints of (2.36), already for any admissible ordinary plan. -/
theorem conePlanOfOrdinary_splitTarget {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    {F : Set X} (hF : MeasurableSet F) :
    let α := conePlanOfOrdinary μ ν γ.1
    AdmissiblePlan ⟨selectedFiniteSource μ γ.1 F γ.2.1⟩ ⟨ν.restrict F⟩
      (α.restrict (ConePair.targetOver F)) ∧
    AdmissiblePlan ⟨remainingSource μ γ.1 F⟩ ⟨ν.restrict Fᶜ⟩
      (α.restrict (ConePair.targetOver F)ᶜ) := by
  obtain ⟨μF, μC, hsum, hpart, hrest⟩ :=
    (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2).splitTarget hF
  have hsel : μF.toFiniteMeasure = selectedFiniteSource μ γ.1 F γ.2.1 :=
    FiniteMeasure.toMeasure_injective (hpart.1.symm.trans
      (source_restrict_conePlanOfOrdinary μ ν γ.1 hF γ.2.1))
  have hrem : μC.toFiniteMeasure = remainingSource μ γ.1 F := by
    apply FiniteMeasure.toMeasure_injective
    apply (Measure.add_left_inj (selectedFiniteSource μ γ.1 F γ.2.1 : Measure X) _ _).mp
    rw [← FiniteMeasure.toMeasure_add, ← FiniteMeasure.toMeasure_add]
    apply congrArg (fun η : FiniteMeasure X ↦ (η : Measure X))
    calc
      μC.toFiniteMeasure + selectedFiniteSource μ γ.1 F γ.2.1 =
          μF.toFiniteMeasure + μC.toFiniteMeasure := by rw [← hsel, add_comm]
      _ = μ := hsum
      _ = _ := (remaining_add_selected μ γ.1 F γ.2.1).symm
  exact ⟨(congrArg HKMeasure.mk hsel) ▸ hpart, (congrArg HKMeasure.mk hrem) ▸ hrest⟩

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The specified lift of an ordinary minimizer attains the physical cone infimum. -/
theorem conePlanOfOrdinary_optimal_of_minimizes {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    conePlanCost (conePlanOfOrdinary μ ν γ.1) = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  have hvalue := (le_antisymm (le_iInf hmin) (iInf_le _ γ)).trans
    (iInf_objective_ac_eq_hkDistance_sq μ ν)
  exact le_antisymm ((conePlanOfOrdinary_cost_le μ ν γ.1 γ.2.1 γ.2.2).trans_eq
    (hvalue.trans (hkDistance_sq _ _)))
    (hkCostInf_le_cost (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2))

/-- The same lifted optimizer realizes every Borel target split with the
prescribed ordinary endpoints. Each restricted cone plan attains its own infimum. -/
theorem conePlanOfOrdinary_optimal_parts {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {F : Set X} (hF : MeasurableSet F) :
    let α := conePlanOfOrdinary μ ν γ.1
    conePlanCost (α.restrict (ConePair.targetOver F)) =
        hkCostInf ⟨selectedFiniteSource μ γ.1 F γ.2.1⟩ ⟨ν.restrict F⟩ ∧
      conePlanCost (α.restrict (ConePair.targetOver F)ᶜ) =
        hkCostInf ⟨remainingSource μ γ.1 F⟩ ⟨ν.restrict Fᶜ⟩ := by
  obtain ⟨hsel, hrem⟩ := conePlanOfOrdinary_splitTarget γ hF
  have hsum : selectedFiniteSource μ γ.1 F γ.2.1 + remainingSource μ γ.1 F = μ := by
    rw [add_comm, remaining_add_selected]
  have hν := FiniteMeasureOps.restrict_add_compl ν hF
  have hparts := conePlanCost_optimal_parts hsel hrem (by
    rw [FiniteMeasureOps.restrict_add_compl _ (ConePair.measurableSet_targetOver hF)]
    simpa only [hsum, hν] using conePlanOfOrdinary_optimal_of_minimizes γ hmin)
  exact ⟨hparts.1, hparts.2.1⟩

end EVIPaper.LogEntropyTransport
