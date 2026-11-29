module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETRelaxedCosine
public import EVIPaper.Found.E.StrictAngularCutoff

/-! codex. The endpoint inequalities in LMS18 Lemma 7.9 and Theorem 7.20(i).
Deleting apex legs leaves the relaxed objective invariant. An optimal residual
plan completes a relaxed minimizer, and the canonical apex completion always works. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The positive-positive sector used in the statement of journal Theorem 7.20(i). -/
def ConePair.positivePairs (X : Type*) : Set (PhysicalCone X × PhysicalCone X) :=
  {p | 0 < radius p} ×ˢ {q | 0 < radius q}

theorem ConePair.measurableSet_positivePairs : MeasurableSet (ConePair.positivePairs X) :=
  (measurableSet_lt measurable_const measurable_radius).prod (measurableSet_lt measurable_const measurable_radius)

theorem homogeneousMarginalAt_restrict_le (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) {S : Set (PhysicalCone X × PhysicalCone X)}
    (hS : MeasurableSet S) : homogeneousMarginalAt i (α.restrict S) ≤ homogeneousMarginalAt i α := by
  calc
    _ ≤ homogeneousMarginalAt i (α.restrict S) + homogeneousMarginalAt i (α.restrict Sᶜ) :=
      Measure.le_add_right le_rfl
    _ = _ := by rw [← homogeneousMarginalAt_add, FiniteMeasureOps.restrict_add_compl α hS]

namespace LogEntropyTransport

variable {μ ν : FiniteMeasure X} {α γ : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The missing measure at one endpoint of a feasible relaxed plan. -/
noncomputable def residualEndpoint (μ : FiniteMeasure X) (m : Measure X) : HKMeasure X :=
  ⟨⟨(μ : Measure X) - m, inferInstance⟩⟩

theorem admissible_add_residual
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (hγ : AdmissiblePlan (residualEndpoint μ (homogeneousMarginalAt 0 α))
      (residualEndpoint ν (homogeneousMarginalAt 1 α)) γ) :
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (α + γ) := by
  let := isFiniteMeasure_of_le _ h₀
  let := isFiniteMeasure_of_le _ h₁
  constructor
  · rw [homogeneousMarginalAt_add, hγ.1, add_comm]
    exact Measure.sub_add_cancel_of_le h₀
  · rw [homogeneousMarginalAt_add, hγ.2, add_comm]
    exact Measure.sub_add_cancel_of_le h₁

theorem relaxedConeCost_of_admissible [Dist X] (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    relaxedConeCost μ ν α = conePlanCost α := by
  simp [relaxedConeCost, h.1, h.2]

section Geometry

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Minimizing the relaxed physical cost and maximizing the signed cosine give
the same ordering on the full feasible class. -/
theorem relaxedConeCost_le_iff_interaction_ge
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X)) (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (g₀ : homogeneousMarginalAt 0 γ ≤ (μ : Measure X)) (g₁ : homogeneousMarginalAt 1 γ ≤ (ν : Measure X)) :
    relaxedConeCost μ ν α ≤ relaxedConeCost μ ν γ ↔
      (∫ z, physicalInteraction z ∂γ.toMeasure) ≤ ∫ z, physicalInteraction z ∂α.toMeasure := by
  have ha := relaxedConeCost_add_integral_physicalInteraction h₀ h₁
  have hb := relaxedConeCost_add_integral_physicalInteraction g₀ g₁
  rw [← ENNReal.toReal_le_toReal ha.2.1 hb.2.1]
  constructor <;> intro h <;> linarith [ha.2.2, hb.2.2]

/-- The HK value characterizes the joint optimizers of the physical minimum
and the signed cosine maximum among all dominated-marginal competitors. -/
theorem relaxedConeOptimal_iff
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X)) :
    relaxedConeCost μ ν α = hkCostInf ⟨μ⟩ ⟨ν⟩ ↔
      ∀ β : FiniteMeasure (PhysicalCone X × PhysicalCone X),
        homogeneousMarginalAt 0 β ≤ (μ : Measure X) → homogeneousMarginalAt 1 β ≤ (ν : Measure X) →
        relaxedConeCost μ ν α ≤ relaxedConeCost μ ν β ∧
        (∫ z, physicalInteraction z ∂β.toMeasure) ≤ ∫ z, physicalInteraction z ∂α.toMeasure := by
  constructor
  · intro hv β hb₀ hb₁
    exact ⟨hv.le.trans (hkCostInf_le_relaxedConeCost hb₀ hb₁),
      physicalInteraction_max_of_relaxed_optimal h₀ h₁ hv β hb₀ hb₁⟩
  · intro h
    refine le_antisymm (le_iInf fun β ↦ ?_) (hkCostInf_le_relaxedConeCost h₀ h₁)
    exact (h β.1 β.2.1.le β.2.2.le).1.trans_eq (relaxedConeCost_of_admissible β.2)

/-- The signed interaction vanishes as soon as either coordinate is the apex.
The deficits exactly compensate for the deleted radial masses. -/
theorem relaxedConeCost_restrict_positivePairs
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X)) :
    relaxedConeCost μ ν (α.restrict (ConePair.positivePairs X)) = relaxedConeCost μ ν α := by
  have hs := ConePair.measurableSet_positivePairs (X := X)
  have h := relaxedConeCost_add_integral_physicalInteraction h₀ h₁
  have hr := relaxedConeCost_add_integral_physicalInteraction
    ((homogeneousMarginalAt_restrict_le 0 α hs).trans h₀) ((homogeneousMarginalAt_restrict_le 1 α hs).trans h₁)
  have he : (∫ z, physicalInteraction z ∂(α.restrict (ConePair.positivePairs X)).toMeasure) =
      ∫ z, physicalInteraction z ∂α.toMeasure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_cases hp : z.1 = apex
    · simp [physicalInteraction, hp]
    · have hpos : 0 < radius z.1 := lt_of_le_of_ne (radius_nonneg _) (Ne.symm (mt (radius_eq_zero_iff _).mp hp))
      have hq : z.2 = apex := (radius_eq_zero_iff _).mp
        (le_antisymm (le_of_not_gt (fun hq ↦ hz ⟨hpos,hq⟩)) (radius_nonneg _))
      simp [physicalInteraction, hq]
  apply (ENNReal.toReal_eq_toReal_iff' hr.2.1 h.2.1).mp
  linarith [hr.2.2, h.2.2]

/-- Removing apex pairs characterizes optimality of every exact competitor. -/
theorem exact_optimal_iff_positive_relaxed (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) :
    conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩ ↔
    relaxedConeCost μ ν (α.restrict (ConePair.positivePairs X)) = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  rw [relaxedConeCost_restrict_positivePairs h.1.le h.2.le, relaxedConeCost_of_admissible h]

end Geometry

variable [Dist X]

/-- A relaxed minimizer leaves residual endpoints whose squared HK distance is
exactly the sum of their masses, even if one endpoint is zero. -/
theorem residual_hkCostInf_eq_mass
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (hopt : relaxedConeCost μ ν α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    let u := residualEndpoint μ (homogeneousMarginalAt 0 α)
    let v := residualEndpoint ν (homogeneousMarginalAt 1 α)
    hkCostInf u v = (u.toFiniteMeasure : Measure X) univ + (v.toFiniteMeasure : Measure X) univ := by
  intro u v
  refine le_antisymm (hkCostInf_le_mass_add u v) (le_iInf fun β ↦ ?_)
  have hfin : conePlanCost α ≠ ⊤ := (ENNReal.add_ne_top.mp (hopt.trans_ne (hkCostInf_ne_top _ _))).1
  apply (WithTop.add_le_add_iff_left hfin).mp
  calc
    conePlanCost α + ((u.toFiniteMeasure : Measure X) univ + (v.toFiniteMeasure : Measure X) univ)
        = hkCostInf ⟨μ⟩ ⟨ν⟩ := hopt
    _ ≤ conePlanCost (α + β.1) := hkCostInf_le_cost (admissible_add_residual h₀ h₁ β.2)
    _ = _ := conePlanCost_add _ _

/-- The completion of a relaxed minimizer is exact-optimal precisely when its
added plan minimizes the residual HK problem. -/
theorem optimal_add_residual_iff
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (hopt : relaxedConeCost μ ν α = hkCostInf ⟨μ⟩ ⟨ν⟩)
    (hγ : AdmissiblePlan (residualEndpoint μ (homogeneousMarginalAt 0 α))
      (residualEndpoint ν (homogeneousMarginalAt 1 α)) γ) :
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (α + γ) ∧ (conePlanCost (α + γ) = hkCostInf ⟨μ⟩ ⟨ν⟩ ↔
      conePlanCost γ = hkCostInf (residualEndpoint μ (homogeneousMarginalAt 0 α))
        (residualEndpoint ν (homogeneousMarginalAt 1 α))) := by
  refine ⟨admissible_add_residual h₀ h₁ hγ, ?_⟩
  have hfin : conePlanCost α ≠ ⊤ := (ENNReal.add_ne_top.mp (hopt.trans_ne (hkCostInf_ne_top _ _))).1
  rw [residual_hkCostInf_eq_mass h₀ h₁ hopt, conePlanCost_add, ← hopt]
  exact WithTop.add_left_inj hfin

/-- The two apex legs give an optimal completion without assuming existence of a residual optimizer. -/
theorem optimal_add_apexResidual
    (h₀ : homogeneousMarginalAt 0 α ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 α ≤ (ν : Measure X))
    (hopt : relaxedConeCost μ ν α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    let u := residualEndpoint μ (homogeneousMarginalAt 0 α)
    let v := residualEndpoint ν (homogeneousMarginalAt 1 α)
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (α + apexSplitPlan u v) ∧
      conePlanCost (α + apexSplitPlan u v) = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
  intro u v
  have hc := optimal_add_residual_iff h₀ h₁ hopt (apexSplitPlan_admissible u v)
  refine ⟨hc.1, hc.2.mpr ?_⟩
  exact le_antisymm ((apexSplitPlan_cost_le u v).trans_eq (residual_hkCostInf_eq_mass h₀ h₁ hopt).symm)
    (hkCostInf_le_cost (apexSplitPlan_admissible u v))

end LogEntropyTransport
end EVIPaper
