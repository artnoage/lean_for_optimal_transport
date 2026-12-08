module

public import CurvatureSign.Transport.PotentialInteractionData
public import GradientFlows.Ch7.WassersteinMoments

/-!
# A uniform lower bound on each Wasserstein ball

The expected squared radius equals the squared W₂ distance to the
reference Dirac law. Integrating both quadratic minorants therefore
gives a lower bound uniform over every bounded Wasserstein ball.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows
open scoped ENNReal

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

/-- The expected squared radius is the squared W₂ distance to a Dirac law. -/
theorem integral_radius_eq_dist_dirac_sq (μ : Wasserstein Y 2) (o : Y) :
    ∫ y, dist y o^2 ∂μ.toProbabilityMeasure.toMeasure = dist μ (Wasserstein.dirac 2 o)^2 := by
  have hid : μ.toProbabilityMeasure.map id = μ.toProbabilityMeasure := Subtype.ext Measure.map_id
  have I : Integrable (fun y ↦ dist y o^2) μ.toProbabilityMeasure.toMeasure :=
    integrable_mapped_radius μ.toProbabilityMeasure measurable_id (hid.symm ▸ μ.hasFiniteMoment) o
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp
  rw [ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_pow dist_nonneg,← edist_dist,Wasserstein.edist_eq,← ENNReal.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [wasserstein_rpow (by norm_num : (0:ℝ) < 2),Wasserstein.dirac,wassersteinPow_dirac_right]
  apply lintegral_congr
  intro y
  simp [edist_dist,ENNReal.ofReal_pow dist_nonneg]

namespace PotentialInteractionHypotheses

variable {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal} {lamV lamK : ℝ}
variable (H : PotentialInteractionHypotheses V K lamV lamK)
include H

/-- Integrating the potential and interaction minorants about the same
reference yields a quadratic lower bound on the full functional. -/
theorem quadratic_lower_bound : ∃ (o : Y) (c : ℝ), 0 ≤ c ∧ ∀ μ : Wasserstein Y 2,
    ((-(c*(3/2+2*dist μ (Wasserstein.dirac 2 o)^2)) : ℝ) : EReal) ≤ potentialInteractionEnergy V K μ := by
  obtain ⟨o,c,hc,hV,hK⟩ := H.minorants
  refine ⟨o,c,hc,fun μ ↦ ?_⟩
  let m := μ.toProbabilityMeasure.toMeasure
  let r := fun y : Y ↦ dist y o^2
  have hid : μ.toProbabilityMeasure.map id = μ.toProbabilityMeasure := Subtype.ext Measure.map_id
  have I : Integrable r m :=
    integrable_mapped_radius μ.toProbabilityMeasure measurable_id (hid.symm ▸ μ.hasFiniteMoment) o
  have iv : Integrable (fun y ↦ -(c*(1+r y))) m := (((integrable_const 1).add I).const_mul c).neg
  have ip := I.comp_fst m
  have iq := I.comp_snd m
  have J : Integrable (fun p : Y × Y ↦ 1+r p.1) (m.prod m) := (integrable_const 1).add ip
  have ik : Integrable (fun p : Y × Y ↦ -(c*(1+r p.1+r p.2))) (m.prod m) :=
    ((((integrable_const 1).add ip).add iq).const_mul c).neg
  have Vb := integral_le_erealIntegral_of_minorant iv (ae_of_all _ hV)
  have Kb := integral_le_erealIntegral_of_minorant ik (ae_of_all _ fun p ↦ hK p.1 p.2)
  have half : (0:EReal) ≤ ((1/2:ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
  apply le_trans _ (add_le_add Vb (mul_le_mul_of_nonneg_left Kb half))
  rw [← EReal.coe_mul,← EReal.coe_add]
  apply EReal.coe_le_coe_iff.mpr
  rw [integral_neg,integral_const_mul,integral_add (integrable_const 1) I,
    integral_neg,integral_const_mul,integral_add J iq]
  have F : (∫ p, 1+r p.1 ∂m.prod m) = (∫ _, (1:ℝ) ∂m.prod m) + ∫ p, r p.1 ∂m.prod m :=
    integral_add (integrable_const 1) ip
  rw [F,integral_fun_fst,integral_fun_snd]
  have R : ∫ y, r y ∂m = dist μ (Wasserstein.dirac 2 o)^2 := integral_radius_eq_dist_dirac_sq μ o
  simp only [integral_const,probReal_univ,one_smul,R]
  linarith

/-- The potential plus half-interaction energy has a common real lower
bound on each closed Wasserstein ball. -/
theorem bounded_below_on_balls (a : Wasserstein Y 2) (R : ℝ) :
    ∃ B : ℝ, ∀ μ ∈ Metric.closedBall a R, (B : EReal) ≤ potentialInteractionEnergy V K μ := by
  obtain ⟨o,c,hc,Hb⟩ := H.quadratic_lower_bound
  let D := Wasserstein.dirac 2 o
  refine ⟨-(c*(3/2+2*(max 0 R+dist a D)^2)),fun μ hμ ↦ ?_⟩
  apply le_trans (EReal.coe_le_coe_iff.mpr ?_) (Hb μ)
  have B := (dist_triangle μ a D).trans (add_le_add
    ((Metric.mem_closedBall.mp hμ).trans (le_max_right 0 R)) (le_refl (dist a D)))
  have B₂ := pow_le_pow_left₀ dist_nonneg B 2
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [B₂]) hc)

end PotentialInteractionHypotheses

end CurvatureSign.Transport

