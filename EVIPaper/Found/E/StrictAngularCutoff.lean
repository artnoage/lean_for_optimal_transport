module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.AngularCutoff
public import EVIPaper.Found.M.PlanMass

/-! codex. The strict long-pair split of published LMS18 Lemma 7.19.
It retains right-angle pairs. Equality of physical and half-angle costs for
the original plan holds precisely when the strictly long pairs have zero mass. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*}

/-- The set denoted by `𝔠′` in LMS18, defined without choosing a base coordinate at the apex. -/
def ConePair.longPairs (X : Type*) [Dist X] : Set (PhysicalCone X × PhysicalCone X) :=
  {z | radius z.1 ^ 2 + radius z.2 ^ 2 < costSq z.1 z.2}

theorem ConePair.positive_mem_longPairs_iff [PseudoMetricSpace X] (p q : X × Ioi (0 : ℝ)) :
    (positive p, positive q) ∈ longPairs X ↔ Real.pi / 2 < dist p.1 q.1 := by
  have hc : Real.cos (min (dist p.1 q.1) Real.pi) < 0 ↔ Real.pi / 2 < dist p.1 q.1 := by
    constructor
    · intro hn
      by_contra! h
      exact (not_lt_of_ge (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [le_min (dist_nonneg (x := p.1) (y := q.1)) Real.pi_pos.le, Real.pi_pos],
          (min_le_left _ _).trans h⟩)) hn
    · intro h
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (lt_min h (by linarith [Real.pi_pos]))
        ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  rw [← hc]
  change p.2.1 ^ 2 + q.2.1 ^ 2 < _ - 2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi) ↔ _
  have hp : 0 < 2 * p.2.1 * q.2.1 := mul_pos (mul_pos (by norm_num) p.2.2) q.2.2
  constructor
  · intro hs
    exact neg_of_mul_neg_right (by linarith) hp.le
  · intro hn
    linarith [mul_neg_of_pos_of_neg hp hn]

theorem ConePair.apex_left_notMem_longPairs [Dist X] (q : PhysicalCone X) :
    (apex, q) ∉ longPairs X := by simp [longPairs]

theorem ConePair.apex_right_notMem_longPairs [Dist X] (p : PhysicalCone X) :
    (p, apex) ∉ longPairs X := by simp [longPairs]

/-- Retain the complement of 𝔠′, including equality at π/2, and split strictly long pairs. -/
noncomputable def splitLongPairs [MeasurableSpace X] [Dist X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  α.restrict (ConePair.longPairs X)ᶜ + apexLegs (α.restrict (ConePair.longPairs X))

variable [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem ConePair.measurableSet_longPairs : MeasurableSet (ConePair.longPairs X) :=
  measurableSet_lt (((measurable_radius.comp measurable_fst).pow_const 2).add
    ((measurable_radius.comp measurable_snd).pow_const 2)) measurable_costSq

theorem homogeneousMarginalAt_splitLongPairs (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt i (splitLongPairs α) = homogeneousMarginalAt i α := by
  rw [splitLongPairs, homogeneousMarginalAt_add, homogeneousMarginalAt_apexLegs, add_comm,
    ← homogeneousMarginalAt_add, FiniteMeasureOps.restrict_add_compl α ConePair.measurableSet_longPairs]

theorem longPairs_null_splitLongPairs (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    (splitLongPairs α : Measure _) (ConePair.longPairs X) = 0 := by
  let L := ConePair.longPairs X
  have hL : MeasurableSet L := ConePair.measurableSet_longPairs
  let f := fun z : PhysicalCone X × PhysicalCone X ↦ (z.1, (apex : PhysicalCone X))
  let g := fun z : PhysicalCone X × PhysicalCone X ↦ ((apex : PhysicalCone X), z.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_const
  have hg : Measurable g := measurable_const.prodMk measurable_snd
  have he : f ⁻¹' L = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ↦ ConePair.apex_right_notMem_longPairs z.1
  have he' : g ⁻¹' L = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ↦ ConePair.apex_left_notMem_longPairs z.2
  change ((α : Measure _).restrict Lᶜ + (((α : Measure _).restrict L).map f +
    ((α : Measure _).restrict L).map g)) L = 0
  simp [Measure.add_apply, Measure.restrict_apply hL, Measure.map_apply hf hL, Measure.map_apply hg hL, he, he']

/-- In particular the split fixes every admissible pair supported at exactly π/2. -/
theorem splitLongPairs_eq_self_of_null (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (h : (α : Measure _) (ConePair.longPairs X) = 0) : splitLongPairs α = α := by
  have hz : α.restrict (ConePair.longPairs X) = 0 :=
    FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr h)
  have hc := FiniteMeasureOps.restrict_add_compl α (ConePair.measurableSet_longPairs (X := X))
  rw [hz, zero_add] at hc
  simp [splitLongPairs, hc, hz, apexLegs]

theorem conePlanCost_splitLongPairs (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (splitLongPairs α) = halfConePlanCost α := by
  let L := ConePair.longPairs X
  have hL : MeasurableSet L := ConePair.measurableSet_longPairs
  have hkeep : conePlanCost (α.restrict Lᶜ) = halfConePlanCost (α.restrict Lᶜ) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hL.compl] with z hz
    change ¬ radius z.1 ^ 2 + radius z.2 ^ 2 < costSq z.1 z.2 at hz
    exact congrArg ENNReal.ofReal (min_eq_left (le_of_not_gt hz)).symm
  have hsplit : conePlanCost (apexLegs (α.restrict L)) = halfConePlanCost (α.restrict L) := by
    rw [conePlanCost_apexLegs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hL] with z hz
    exact congrArg ENNReal.ofReal (min_eq_right (le_of_lt hz)).symm
  change conePlanCost (α.restrict Lᶜ + apexLegs (α.restrict L)) = _
  rw [conePlanCost_add, hkeep, hsplit, add_comm]
  have hadd (β γ : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
      halfConePlanCost (β + γ) = halfConePlanCost β + halfConePlanCost γ := lintegral_add_measure _ _ _
  rw [← hadd, FiniteMeasureOps.restrict_add_compl α hL]

/-- The two costs of the same plan coincide exactly when it gives 𝔠′ zero mass.
Finiteness excludes the spurious equality ∞ = ∞. -/
theorem halfConePlanCost_eq_iff_longPairs_null (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hfin : conePlanCost α ≠ ⊤) :
    halfConePlanCost α = conePlanCost α ↔ (α : Measure _) (ConePair.longPairs X) = 0 := by
  have pointwise (z : PhysicalCone X × PhysicalCone X) :
      ENNReal.ofReal (halfCostSq z.1 z.2) = cost z.1 z.2 ↔ z ∉ ConePair.longPairs X := by
    change ENNReal.ofReal (min _ _) = ENNReal.ofReal _ ↔ ¬ _ < _
    rw [ENNReal.ofReal_eq_ofReal_iff (le_min (costSq_nonneg _ _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (costSq_nonneg _ _), min_eq_left_iff, not_lt]
  rw [measure_eq_zero_iff_ae_notMem]
  constructor
  · intro he
    have hl : ∀ᵐ z ∂(α : Measure (PhysicalCone X × PhysicalCone X)),
        ENNReal.ofReal (halfCostSq z.1 z.2) ≤ cost z.1 z.2 :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have h := ae_eq_of_ae_le_of_lintegral_le hl (he.trans_ne hfin) measurable_cost.aemeasurable he.ge
    exact h.mono fun z hz ↦ (pointwise z).mp hz
  · intro h
    exact lintegral_congr_ae (h.mono fun z hz ↦ (pointwise z).mpr hz)

/-- Before splitting, a physical optimizer is exactly a half-angle optimizer that gives
zero mass to pairs with two positive radii at distance strictly greater than π/2. -/
theorem AdmissiblePlan.optimal_iff_halfOptimal_and_longPairs_null {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α) :
    conePlanCost α = hkCostInf μ ν ↔
      halfConePlanCost α = hkHalfCostInf μ ν ∧ (α : Measure _) (ConePair.longPairs X) = 0 := by
  rw [← hkCostInf_eq_hkHalfCostInf]
  have lower : hkCostInf μ ν ≤ halfConePlanCost α :=
    (hkCostInf_le_cost h.cutoff).trans_eq (conePlanCost_cutoffPlan α)
  have hiff := halfConePlanCost_eq_iff_longPairs_null α h.cost_ne_top_of_dist
  constructor
  · intro ho
    have he := le_antisymm ((halfConePlanCost_le α).trans ho.le) lower
    exact ⟨he, hiff.mp (he.trans ho.symm)⟩
  · rintro ⟨ho, hn⟩
    exact (hiff.mpr hn).symm.trans ho

end EVIPaper
