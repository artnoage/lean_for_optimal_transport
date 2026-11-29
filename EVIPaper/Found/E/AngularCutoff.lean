module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.M.ApexPlans

/-! codex. The finite-plan cone infima for the angular cutoffs π and π/2.
At equality we choose the two apex legs, so every retained pair of positive
radii has base distance strictly less than π/2. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*}

/-- Squared cost with angular cutoff π/2, including pairs at the apex. -/
noncomputable def PhysicalCone.halfCostSq [Dist X] (p q : PhysicalCone X) : ℝ :=
  min (costSq p q) (radius p ^ 2 + radius q ^ 2)

/-- Exactly the pairs for which transporting together is strictly cheaper
than taking the two legs to and from the apex. -/
def ConePair.shortPairs (X : Type*) [Dist X] : Set (PhysicalCone X × PhysicalCone X) :=
  {z | costSq z.1 z.2 < radius z.1 ^ 2 + radius z.2 ^ 2}

section Geometry

variable [PseudoMetricSpace X]

private theorem cos_truncated_pos_iff (x y : X) :
    0 < Real.cos (min (dist x y) Real.pi) ↔ dist x y < Real.pi / 2 := by
  constructor
  · intro hc
    by_contra! hfar
    exact (not_lt_of_ge (Real.cos_nonpos_of_pi_div_two_le_of_le
      (le_min hfar (by linarith [Real.pi_pos]))
      ((min_le_right _ _).trans (by linarith [Real.pi_pos])))) hc
  · intro hnear
    rw [min_eq_left (by linarith [Real.pi_pos] : dist x y ≤ Real.pi)]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [dist_nonneg (x := x) (y := y), Real.pi_pos], hnear⟩

theorem ConePair.positive_mem_shortPairs_iff (p q : X × Ioi (0 : ℝ)) :
    (positive p, positive q) ∈ shortPairs X ↔ dist p.1 q.1 < Real.pi / 2 := by
  change _ - 2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi) <
    p.2.1 ^ 2 + q.2.1 ^ 2 ↔ _
  rw [← cos_truncated_pos_iff, sub_lt_self_iff,
    mul_pos_iff_of_pos_left (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) p.2.2) q.2.2)]

/-- The positive chart gives the literal cosine law with cutoff π/2. -/
theorem PhysicalCone.halfCostSq_positive (p q : X × Ioi (0 : ℝ)) :
    halfCostSq (positive p) (positive q) =
      p.2.1 ^ 2 + q.2.1 ^ 2 - 2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) (Real.pi / 2)) := by
  by_cases h : dist p.1 q.1 < Real.pi / 2
  · rw [halfCostSq, min_eq_left ((ConePair.positive_mem_shortPairs_iff p q).mpr h).le]
    change _ - _ * Real.cos (min (dist p.1 q.1) Real.pi) = _
    rw [min_eq_left h.le, min_eq_left (by linarith [Real.pi_pos] : dist p.1 q.1 ≤ Real.pi)]
  · have hge : radius (positive p) ^ 2 + radius (positive q) ^ 2 ≤ costSq (positive p) (positive q) :=
      le_of_not_gt (mt (ConePair.positive_mem_shortPairs_iff p q).mp h)
    rw [halfCostSq, min_eq_right hge, min_eq_right (le_of_not_gt h), Real.cos_pi_div_two]
    simp

end Geometry

variable [MeasurableSpace X]

/-- Integrate the squared cost with cutoff π/2 against a finite cone plan. -/
noncomputable def halfConePlanCost [Dist X] (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (halfCostSq z.1 z.2) ∂(α : Measure (PhysicalCone X × PhysicalCone X))

noncomputable def hkHalfCostInf [Dist X] (μ ν : HKMeasure X) : ℝ≥0∞ :=
  ⨅ α : {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α},
    halfConePlanCost α.1

theorem halfConePlanCost_le [Dist X] (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    halfConePlanCost α ≤ conePlanCost α :=
  lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- Send the first coordinate to the apex and supply the second from the apex. -/
noncomputable def apexLegs (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  α.map (fun p ↦ (p.1, apex)) + α.map (fun p ↦ (apex, p.2))

/-- Splitting a pair into its two apex legs preserves both homogeneous marginals (codex). -/
theorem homogeneousMarginalAt_apexLegs (i : Fin 2) (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt i (apexLegs α) = homogeneousMarginalAt i α := by
  have h₀ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ (p.1, (apex : PhysicalCone X))) :=
    measurable_fst.prodMk measurable_const
  have h₁ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ((apex : PhysicalCone X), p.2)) :=
    measurable_const.prodMk measurable_snd
  rw [apexLegs, homogeneousMarginalAt_add]
  by_cases hi : i = 0
  · simp only [homogeneousMarginalAt, ite_eq_left hi, FiniteMeasure.toMeasure_map,
      Measure.map_map measurable_fst h₀, Measure.map_map measurable_fst h₁,
      Function.comp_def, homogeneousMarginal_const_apex, add_zero]
  · simp only [homogeneousMarginalAt, ite_eq_right hi, FiniteMeasure.toMeasure_map,
      Measure.map_map measurable_snd h₀, Measure.map_map measurable_snd h₁,
      Function.comp_def, homogeneousMarginal_const_apex, zero_add]

/-- Keep short pairs. Replace each remaining pair by its two apex legs. -/
noncomputable def cutoffPlan [Dist X] (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  α.restrict (ConePair.shortPairs X) + apexLegs (α.restrict (ConePair.shortPairs X)ᶜ)

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem ConePair.measurableSet_shortPairs : MeasurableSet (shortPairs X) :=
  measurableSet_lt measurable_costSq (((measurable_radius.comp measurable_fst).pow_const 2).add
    ((measurable_radius.comp measurable_snd).pow_const 2))

theorem homogeneousMarginalAt_cutoffPlan (i : Fin 2) (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt i (cutoffPlan α) = homogeneousMarginalAt i α := by
  rw [cutoffPlan, homogeneousMarginalAt_add, homogeneousMarginalAt_apexLegs, ← homogeneousMarginalAt_add,
    FiniteMeasureOps.restrict_add_compl α ConePair.measurableSet_shortPairs]

theorem AdmissiblePlan.cutoff {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (h : AdmissiblePlan μ ν α) : AdmissiblePlan μ ν (cutoffPlan α) :=
  ⟨(homogeneousMarginalAt_cutoffPlan 0 α).trans h.1, (homogeneousMarginalAt_cutoffPlan 1 α).trans h.2⟩

/-- The total physical cost of the two apex legs is the sum of the radial moments (codex). -/
theorem conePlanCost_apexLegs (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (apexLegs α) = ∫⁻ z, ENNReal.ofReal (radius z.1 ^ 2 + radius z.2 ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
  have h₀ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ (p.1, (apex : PhysicalCone X))) :=
    measurable_fst.prodMk measurable_const
  have h₁ : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ((apex : PhysicalCone X), p.2)) :=
    measurable_const.prodMk measurable_snd
  have hr : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  rw [apexLegs, conePlanCost_add]
  simp only [conePlanCost, FiniteMeasure.toMeasure_map]
  rw [lintegral_map measurable_cost h₀, lintegral_map measurable_cost h₁]
  simp only [cost, costSq_apex_right, costSq_apex_left, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact (lintegral_add_left hr _).symm

/-- The physical cost of the new finite plan equals the π/2 cost of the old one. -/
theorem conePlanCost_cutoffPlan (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (cutoffPlan α) = halfConePlanCost α := by
  let S := ConePair.shortPairs X
  have hS : MeasurableSet S := ConePair.measurableSet_shortPairs
  have hshort : conePlanCost (α.restrict S) = halfConePlanCost (α.restrict S) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hS] with p hp
    exact congrArg ENNReal.ofReal (min_eq_left (le_of_lt hp)).symm
  have hlong : conePlanCost (apexLegs (α.restrict Sᶜ)) = halfConePlanCost (α.restrict Sᶜ) := by
    rw [conePlanCost_apexLegs]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (α : Measure _)) hS.compl] with p hp
    change ¬ costSq p.1 p.2 < radius p.1 ^ 2 + radius p.2 ^ 2 at hp
    exact congrArg ENNReal.ofReal (min_eq_right (le_of_not_gt hp)).symm
  rw [cutoffPlan, conePlanCost_add, hshort, hlong]
  have hadd (β γ : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
      halfConePlanCost (β + γ) = halfConePlanCost β + halfConePlanCost γ := lintegral_add_measure _ _ _
  rw [← hadd, FiniteMeasureOps.restrict_add_compl α hS]

/-- The explicit competitor carries only apex legs and strictly short positive pairs, even at a right angle. -/
theorem ae_cutoffPlan_short (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    ∀ᵐ z ∂(cutoffPlan α : Measure _), z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X := by
  have hm : MeasurableSet {z : PhysicalCone X × PhysicalCone X |
      z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X} := by
    simp_rw [← radius_eq_zero_iff]
    exact (measurableSet_eq_fun (measurable_radius.comp measurable_fst) measurable_const).union
      ((measurableSet_eq_fun (measurable_radius.comp measurable_snd) measurable_const).union
        ConePair.measurableSet_shortPairs)
  simp only [cutoffPlan, apexLegs, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map,
    FiniteMeasure.restrict_measure_eq, ae_add_measure_iff]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := (α : Measure (PhysicalCone X × PhysicalCone X)))
      (ConePair.measurableSet_shortPairs (X := X))] with z hz
    exact Or.inr (Or.inr hz)
  · apply (ae_map_iff (measurable_fst.prodMk measurable_const).aemeasurable hm).mpr
    exact ae_of_all _ fun _ ↦ Or.inr (Or.inl rfl)
  · apply (ae_map_iff (measurable_const.prodMk measurable_snd).aemeasurable hm).mpr
    exact ae_of_all _ fun _ ↦ Or.inl rfl

/-- Equality of the two transport infima for finite measures, without an optimizer hypothesis. -/
theorem hkCostInf_eq_hkHalfCostInf (μ ν : HKMeasure X) : hkCostInf μ ν = hkHalfCostInf μ ν := by
  apply le_antisymm
  · apply le_iInf
    intro α
    exact (hkCostInf_le_cost α.2.cutoff).trans_eq (conePlanCost_cutoffPlan α.1)
  · apply le_iInf
    intro α
    exact (iInf_le _ α).trans (halfConePlanCost_le α.1)

theorem AdmissiblePlan.cutoff_optimal {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α)
    (hopt : conePlanCost α = hkCostInf μ ν) : conePlanCost (cutoffPlan α) = hkCostInf μ ν := by
  exact le_antisymm ((conePlanCost_cutoffPlan α).le.trans ((halfConePlanCost_le α).trans hopt.le))
    (hkCostInf_le_cost h.cutoff)

end EVIPaper
