module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalConeBalance
public import EVIPaper.Found.E.LETOptimalResidual
public import EVIPaper.Found.M.HomogeneousRestriction
import Mathlib.Tactic

/-! codex. The inactive part of every exact optimal cone plan has precisely the
singular endpoint remainders of any ordinary LET minimizer. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set PhysicalCone

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}
  {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem inactive_iff_weight_zero (z : PhysicalCone X × PhysicalCone X) {w v : ℝ}
    (heq : w = v) (hprod : w * v = physicalInteraction z / 2) :
    z ∉ ConePair.shortPairs X ↔ w = 0 := by
  subst v
  change (¬ costSq z.1 z.2 < radius z.1 ^ 2 + radius z.2 ^ 2) ↔ w = 0
  unfold physicalInteraction at hprod
  constructor
  · intro h
    have hsq : w ^ 2 ≤ 0 := by linarith only [le_of_not_gt h, hprod]
    exact sq_eq_zero_iff.mp (hsq.antisymm (sq_nonneg _))
  · rintro rfl
    apply not_lt.mpr
    linarith

omit [BorelSpace X] [SecondCountableTopology X] in
private theorem weight_zero_iff_far_of_positive (o : X) {m l n : Measure X} {S : Set X}
    (hS : IsEndpointDensitySet m l n S) (q : X × Ioi (0 : ℝ)) (hq : q.1 ∈ S) :
    weightedSqrtDensity o n m (positive q) = 0 ↔ q.1 ∈ farSupport m l := by
  change (q.2 : ℝ) * Real.sqrt (n.rnDeriv m q.1).toReal = 0 ↔ _
  constructor
  · intro hz
    by_contra hfar
    have hnear : q.1 ∈ activeSupport m l := by
      refine ⟨hS.subset_support hq, ?_⟩
      by_contra h
      exact hfar ⟨hS.subset_support hq, h⟩
    have hd := ENNReal.toReal_pos (hS.pos_near _ hq hnear).ne' (hS.finite _ hq)
    exact (mul_pos q.2.2 (Real.sqrt_pos.mpr hd)).ne' hz
  · intro hf
    simp [hS.zero_far _ hq hf]

/-- Restrict any optimal cone plan to all pairs outside the strictly short, positive
transport region. Its two homogeneous marginals are precisely the singular parts
of the endpoints relative to the marginals of any optimal ordinary LET plan. -/
theorem homogeneousMarginals_inactive_eq_singularParts_of_optimal
    (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩)
    (η : OrdinaryPlan μ ν) (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν π.1) :
    homogeneousMarginalAt 0 (α.restrict (ConePair.shortPairs X)ᶜ) =
        μ.toMeasure.singularPart η.1.toMeasure.fst ∧
      homogeneousMarginalAt 1 (α.restrict (ConePair.shortPairs X)ᶜ) =
        ν.toMeasure.singularPart η.1.toMeasure.snd := by
  rcases isEmpty_or_nonempty X with hX | hX
  · let _ := hX
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let o : X := Classical.choice hX
  obtain ⟨A, B, hA, hB, _, _⟩ := exists_optimal_density_sets η hmin
  have hbal := ae_weightedSqrtDensity_balance_of_optimal o hα hcost η hmin
  have ma := ae_positive_mem_of_homogeneousMarginalAt hA.measurableSet 0 α (hα.1 ▸ hA.conull)
  have mb := ae_positive_mem_of_homogeneousMarginalAt hB.measurableSet 1 α (hα.2 ▸ hB.conull)
  have hres := singularParts_eq_restrict_farSupport_of_minimizes η hmin
  rw [hres.1, hres.2]
  constructor
  · refine (homogeneousMarginalAt_restrict_of_ae 0 α ConePair.measurableSet_shortPairs.compl
      (measurableSet_farSupport μ ν) ?_).trans (by rw [hα.1])
    filter_upwards [hbal, ma] with z hz hgood q hq
    have hb : z.1 = positive q := hq
    change z ∉ ConePair.shortPairs X ↔ _
    rw [inactive_iff_weight_zero z hz.1 hz.2, hb]
    exact weight_zero_iff_far_of_positive o hA q (hgood q hq)
  · refine (homogeneousMarginalAt_restrict_of_ae 1 α ConePair.measurableSet_shortPairs.compl
      (measurableSet_farSupport ν μ) ?_).trans (by rw [hα.2])
    filter_upwards [hbal, mb] with z hz hgood q hq
    have hb : z.2 = positive q := hq
    change z ∉ ConePair.shortPairs X ↔ _
    rw [inactive_iff_weight_zero z hz.1 hz.2, hz.1, hb]
    exact weight_zero_iff_far_of_positive o hB q (hgood q hq)

/-- If both ordinary singular parts vanish, almost every pair of any optimal
physical plan is either doubly at the apex or strictly short. An arbitrary atom
at the double apex carries zero homogeneous mass. -/
theorem ae_both_radii_zero_or_shortPairs_of_singularParts_eq_zero
    (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α) (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩)
    (η : OrdinaryPlan μ ν) (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν π.1)
    (h₀ : μ.toMeasure.singularPart η.1.toMeasure.fst = 0)
    (h₁ : ν.toMeasure.singularPart η.1.toMeasure.snd = 0) :
    ∀ᵐ z ∂α.toMeasure, (radius z.1 = 0 ∧ radius z.2 = 0) ∨ z ∈ ConePair.shortPairs X := by
  have hr := homogeneousMarginals_inactive_eq_singularParts_of_optimal hα hcost η hmin
  let β := α.restrict (ConePair.shortPairs X)ᶜ
  have hh : ∀ᵐ z ∂β.toMeasure, radius z.1 = 0 ∧ radius z.2 = 0 := by
    filter_upwards [ae_coord_apex_of_homogeneous_zero 0 β (hr.1.trans h₀),
      ae_coord_apex_of_homogeneous_zero 1 β (hr.2.trans h₁)] with z hz₀ hz₁
    exact ⟨(radius_eq_zero_iff z.1).mpr hz₀, (radius_eq_zero_iff z.2).mpr hz₁⟩
  have off := (ae_restrict_iff' ConePair.measurableSet_shortPairs.compl).mp hh
  filter_upwards [off] with z hz
  by_cases h : z ∈ ConePair.shortPairs X
  · exact Or.inr h
  · exact Or.inl (hz h)

end EVIPaper.LogEntropyTransport
