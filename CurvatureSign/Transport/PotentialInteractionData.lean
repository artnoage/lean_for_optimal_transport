module

public import CurvatureSign.Transport.CommonBaseEnergies

/-!
# Hypotheses for potential and interaction energies on a CAT(0) base

The interaction is weakly convex in the squared-sum product. Both
integrands may take the value positive infinity. Their quadratic
negative-part bounds make each integral well-defined from below.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal} {lamV lamK : ℝ}

/-- The assumptions of the extended manuscript proposition on common-base
curves. The negative part is the maximum of zero and the negated energy. -/
structure PotentialInteractionHypotheses (V : Y → EReal) (K : WithLp 2 (Y × Y) → EReal)
    (lamV lamK : ℝ) : Prop where
  potential_lsc : LowerSemicontinuous V
  interaction_lsc : LowerSemicontinuous K
  potential_convex : MSConvex V lamV
  interaction_convex : MSConvex K lamK
  negative_parts : ∃ (o : Y) (c : ℝ),
    (∀ y, max 0 (-V y) ≤ ((c*(1+dist o y^2) : ℝ) : EReal)) ∧
    (∀ y z, max 0 (-K (WithLp.toLp 2 (y,z))) ≤ ((c*(1+dist o y^2+dist o z^2) : ℝ) : EReal))
  proper : (dom (potentialInteractionEnergy V K)).Nonempty

namespace PotentialInteractionHypotheses

variable (H : PotentialInteractionHypotheses V K lamV lamK)

include H

/-- Real quadratic minorants in the form integrated against the particle laws. -/
theorem minorants : ∃ (o : Y) (c : ℝ), 0 ≤ c ∧
    (∀ y, ((-(c*(1+dist y o^2)) : ℝ) : EReal) ≤ V y) ∧
    (∀ y z, ((-(c*(1+dist y o^2+dist z o^2)) : ℝ) : EReal) ≤ K (WithLp.toLp 2 (y,z))) := by
  obtain ⟨o,c,hV,hK⟩ := H.negative_parts
  have B := (le_max_left 0 (-V o)).trans (hV o)
  refine ⟨o,c,by simpa using B,?_,?_⟩
  · intro y
    have L := EReal.neg_le_neg_iff.mpr ((le_max_right 0 (-V y)).trans (hV y))
    simpa only [neg_neg,EReal.coe_neg,dist_comm o y] using L
  · intro y z
    have L := EReal.neg_le_neg_iff.mpr ((le_max_right 0 (-K (WithLp.toLp 2 (y,z)))).trans (hK y z))
    simpa only [neg_neg,EReal.coe_neg,dist_comm o y,dist_comm o z] using L

/-- The squared-sum topology agrees with the product topology used for integration. -/
theorem interaction_lsc_prod : LowerSemicontinuous (fun p : Y × Y ↦ K (WithLp.toLp 2 p)) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun b ↦
    (lowerSemicontinuous_iff_isOpen_preimage.mp H.interaction_lsc b).preimage
      (WithLp.prod_continuous_toLp 2 Y Y)

variable [BorelSpace Y] [SeparableSpace Y]

theorem integrals_ne_bot (μ : Wasserstein Y 2) :
    potentialEnergy V μ ≠ ⊥ ∧ interactionIntegral K μ ≠ ⊥ := by
  obtain ⟨o,c,_,hV,hK⟩ := H.minorants
  have hid : μ.toProbabilityMeasure.map id = μ.toProbabilityMeasure := Subtype.ext Measure.map_id
  have M : HasFiniteMoment 2 ((μ.toProbabilityMeasure.map id : ProbabilityMeasure Y) : Measure Y) :=
    hid.symm ▸ μ.hasFiniteMoment
  exact ⟨(potential_minorant_of_map o c hV _ measurable_id M).erealIntegral_ne_bot,
    (interaction_minorant_of_map o c hK _ measurable_id M).erealIntegral_ne_bot⟩

omit H in
private theorem half_ne_bot {u : EReal} (h : u ≠ ⊥) : ((1/2:ℝ) : EReal)*u ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),Or.inr h,Or.inl (EReal.coe_ne_top _),
    Or.inl (EReal.coe_nonneg.mpr (by norm_num))⟩

theorem neverBot : NeverBot (potentialInteractionEnergy V K) := by
  intro μ
  have N := H.integrals_ne_bot μ
  exact EReal.add_ne_bot_iff.mpr ⟨N.1,half_ne_bot N.2⟩

/-- At a finite value of the full energy, both integrals are finite. -/
theorem finite_components {μ : Wasserstein Y 2} (h : μ ∈ dom (potentialInteractionEnergy V K)) :
    potentialEnergy V μ ≠ ⊤ ∧ interactionIntegral K μ ≠ ⊤ := by
  have N := H.integrals_ne_bot μ
  have B := (EReal.add_ne_top_iff_ne_top₂ N.1 (half_ne_bot N.2)).mp h.ne
  exact ⟨B.1,fun e ↦ B.2 (by rw [e,EReal.coe_mul_top_of_pos (by norm_num)])⟩

theorem total_toReal {μ : Wasserstein Y 2} (h : μ ∈ dom (potentialInteractionEnergy V K)) :
    (potentialInteractionEnergy V K μ).toReal =
      (potentialEnergy V μ).toReal+(1/2:ℝ)*(interactionIntegral K μ).toReal := by
  have F := H.finite_components h
  have N := H.integrals_ne_bot μ
  have e := EReal.coe_toReal F.2 N.2
  rw [potentialInteractionEnergy,← e,← EReal.coe_mul,EReal.toReal_add F.1 N.1
    (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
  simp only [EReal.toReal_coe]

end PotentialInteractionHypotheses

end CurvatureSign.Transport

