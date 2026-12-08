module

public import CurvatureSign.Transport.PotentialInteractionData
public import GradientFlows.Ch7.WassersteinConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Lower semicontinuity of the integrated potential and interaction

W₂ convergence gives narrow convergence and uniform integrability of
squared radii. The two projections of the independent square preserve
these bounds, so the negative parts in both extended integrals satisfy
the hypotheses of AGS Lemma 5.1.7.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory TopologicalSpace Topology GradientFlows
open scoped ENNReal NNReal

private theorem negativePart_bound {u : EReal} {r : ℝ} (hr : 0 ≤ r) {c : ℝ} (hc : 0 ≤ c)
    (h : ((-(c*(1+r)) : ℝ) : EReal) ≤ u) :
    (-u).toENNReal ≤ ENNReal.ofReal c + ENNReal.ofReal c * ENNReal.ofReal r := by
  have B := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h)
  calc (-u).toENNReal ≤ ENNReal.ofReal (c*(1+r)) := by
         simpa only [← EReal.coe_neg,neg_neg,EReal.real_coe_toENNReal] using B
       _ = _ := by rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_add zero_le_one hr,
         ENNReal.ofReal_one,mul_add,mul_one]

namespace PotentialInteractionHypotheses

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]
variable {V : Y → EReal} {K : WithLp 2 (Y × Y) → EReal} {lamV lamK : ℝ}
variable (H : PotentialInteractionHypotheses V K lamV lamK)
include H

/-- Under W₂ convergence, both extended integrals obey their separate
lower-limit inequalities, also when the limiting energy is infinite. -/
theorem integrals_le_liminf {μs : ℕ → Wasserstein Y 2} {μ : Wasserstein Y 2}
    (hs : Tendsto μs atTop (𝓝 μ)) :
    potentialEnergy V μ ≤ atTop.liminf (fun n ↦ potentialEnergy V (μs n)) ∧
    interactionIntegral K μ ≤ atTop.liminf (fun n ↦ interactionIntegral K (μs n)) := by
  obtain ⟨o,c,hc,hV,hK⟩ := H.minorants
  let b := c.toNNReal
  let r := fun y : Y ↦ ENNReal.ofReal (dist y o^2)
  have mr : Measurable r := by dsimp [r]; fun_prop
  let A := range fun n ↦ (μs n).toProbabilityMeasure.toMeasure
  let D := fun n ↦ (μs n).toProbabilityMeasure.prod (μs n).toProbabilityMeasure
  let B := range fun n ↦ (D n).toMeasure
  obtain ⟨narrow,ui⟩ := (Wasserstein.tendsto_iff_narrow_unifIntegrable o).mp hs
  have I : UnifIntegrableWRT r A := by simpa only [HasUnifIntegrableMoments,Real.rpow_two] using ui
  have I₀ : UnifIntegrableWRT (r ∘ Prod.fst) B := I.comp_of_map_mem mr measurable_fst (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,Measure.fst_prod.symm⟩)
  have I₁ : UnifIntegrableWRT (r ∘ Prod.snd) B := I.comp_of_map_mem mr measurable_snd (by
    rintro _ ⟨n,rfl⟩
    exact ⟨n,Measure.snd_prod.symm⟩)
  have I₂ := I₀.add I₁ (mr.comp measurable_fst) (mr.comp measurable_snd)
  have m₂ := (mr.comp (@measurable_fst Y Y _ _)).add (mr.comp measurable_snd)
  have nd : Tendsto D atTop (𝓝 (μ.toProbabilityMeasure.prod μ.toProbabilityMeasure)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (narrow.prodMk_nhds narrow)
  constructor
  · apply (erealIntegral_le_liminf narrow H.potential_lsc ?_).1
    apply (I.const_add_mul mr b b).mono_fun
    intro y
    exact negativePart_bound (sq_nonneg _) hc (hV y)
  · apply (erealIntegral_le_liminf nd H.interaction_lsc_prod ?_).1
    apply (I₂.const_add_mul m₂ b b).mono_fun
    intro p
    have L := negativePart_bound (add_nonneg (sq_nonneg (dist p.1 o)) (sq_nonneg (dist p.2 o))) hc
      (u := K (WithLp.toLp 2 (p.1,p.2))) (by simpa only [add_assoc] using hK p.1 p.2)
    rwa [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at L

/-- The full extended functional is lower semicontinuous in W₂. -/
theorem lowerSemicontinuous_energy : LowerSemicontinuous (potentialInteractionEnergy V K) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply IsSeqClosed.isClosed
  intro μs μ hμs hs
  obtain ⟨A,B⟩ := H.integrals_le_liminf hs
  have half : (0:EReal) ≤ ((1/2:ℝ) : EReal) := EReal.coe_nonneg.mpr (by norm_num)
  have L := add_le_add A (mul_le_mul_of_nonneg_left B half)
  rw [← EReal.liminf_const_mul_of_nonneg_of_ne_top half (EReal.coe_ne_top _)] at L
  have bound : potentialInteractionEnergy V K μ ≤
      atTop.liminf (fun n ↦ potentialInteractionEnergy V K (μs n)) := L.trans EReal.le_liminf_add
  exact bound.trans (liminf_le_of_frequently_le' (Eventually.of_forall hμs).frequently)

end PotentialInteractionHypotheses

end CurvatureSign.Transport

