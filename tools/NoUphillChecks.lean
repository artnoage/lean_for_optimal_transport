/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.NoUphill
import EVIPaper.Inst.Sec5.CompactMinimisers
import EVIPaper.Sec3.ReactionObstruction

/-! codex. Boundary and application checks for Lemma 5.4. -/

namespace NoUphillChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 MeasureTheory PhysicalCone Set
open scoped ENNReal NNReal

/-- A raw transport–growth graph can have different half-angle and physical costs. -/
theorem cutoffs_at_pi :
    halfCostSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 2 ∧
    costSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 4 := by
  have hd : dist (0 : ℝ) Real.pi = Real.pi := by simp [Real.dist_eq, abs_of_nonneg Real.pi_pos.le]
  have hc : costSq (unitLift (0 : ℝ)) (unitLift Real.pi) = 4 := by
    change 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist 0 Real.pi) Real.pi) = 4
    rw [hd, min_self, Real.cos_pi]
    norm_num
  exact ⟨by norm_num [halfCostSq, hc], hc⟩

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] (m : Measure X) [IsFiniteMeasure m]

/-- At the critical HK step for negative linear energy, *every* target minimises from zero.
This allows a singular target when the reference has a null set supporting positive mass. -/
theorem zero_source_critical_step (ν : HKMeasure X) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ -c) :=
      ⟨(concaveOn_id (convex_Ici 0)).neg, neg_zero, continuous_neg.continuousWithinAt⟩
    let φ := fun z : HKMeasure X ↦ relaxedEnergy _ hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    IsMMStep φ (1 / 2) ⟨0⟩ ν := by
  intro hE φ
  have hL : slopeInf (fun c : ℝ ↦ -c) = ((-1 : ℝ) : EReal) := by
    unfold slopeInf
    have hself (c : Ioi (0 : ℝ)) : (c : ℝ) / c = 1 := div_self (ne_of_gt c.property)
    simp [neg_div, hself]
  have hzero (z : HKMeasure X) : mmFunctional φ (1 / 2) ⟨0⟩ z = 0 := by
    dsimp only [mmFunctional, φ]
    rw [relaxedEnergy_upper_shift hE m z (L := -1) hL.le]
    change _ + (((hkDistance ⟨0⟩ z ^ 2 / (2 * (1 / 2))) : ℝ) : EReal) = 0
    rw [hkDistance_zero_left_sq]
    norm_num [hL]
    rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
  intro z
  rw [hzero, hzero]

/-- For an entropy minimiser at a large SHK step, every supplied physical optimum
obeys the comparison, including for a null modification of the chosen density. -/
theorem entropy_physical_plan [CompactSpace X] (μ : SHKMeasure X)
    (hμ : μ.toProbabilityMeasure.toMeasure ≪ m) :
    ∃ ν : SHKMeasure X, ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ P, AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P →
        conePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure →
        ∀ (o : X) (ρ : X → ℝ), ρ =ᵐ[m] measureDensity ν.toHKMeasure m → NoUphillOnPlan o ρ P := by
  have hτ : (0 : ℝ) < 17 := by norm_num
  obtain ⟨ν, hs⟩ := (cp_exist_shk m isEnergyDensity_mul_log hτ μ).1
  refine ⟨ν, cp_nouphill_ac_shk m _ hτ μ ν hμ hs, fun P hP hop o ρ hρ ↦ ?_⟩
  exact cp_nouphill_plan_shk m _ hτ hμ hs hP (hP.halfCost_eq_of_optimal hop) o hρ

#print axioms cutoffs_at_pi
#print axioms zero_source_critical_step
#print axioms entropy_physical_plan

end NoUphillChecks
