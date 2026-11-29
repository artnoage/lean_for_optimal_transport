module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicAdmissibility
public import EVIPaper.Found.E.LETTightOptimality
public import EVIPaper.Found.R.LETLogTransformFactors
import Mathlib.Tactic

/-!
# Time-step bounds and reversal for characteristic Monge transport

codex. For LMS23, Theorem 5.2, an interior initial time makes the terminal cap
strict, even when the destination time is one. Reflection of the tight logarithmic pair
exchanges the forward and backward problems on the reversed geodesic.
-/

@[expose] public section

namespace EVIPaper

section Bounds

variable {X : Type*} [MetricSpace X] {s t : ℝ} {v : X → EReal}

/-- The real representative of the interior backward potential is continuous. -/
theorem continuous_toReal_backwardHopfLax_monge (hs : 0 < s) (hs' : s < 1)
    (hv : ∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) :
    Continuous (fun x ↦ (backwardHopfLax (1 - s) v x).toReal) := by
  have hD : 0 < 1 + 2 * (1 - s) * (-1 / 2 : ℝ) := by linarith
  apply (lipschitzWith_backwardHopfLax (sub_pos.mpr hs') hD _).continuous
  intro x
  simpa only [neg_div, EReal.coe_neg, neg_neg] using hv x

/-- The coe of the real representative recovers the extended value at every interior point. -/
theorem coe_toReal_backwardHopfLax_monge (hs : 0 < s) (hs' : s < 1)
    (hv : ∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    ((backwardHopfLax (1 - s) v x).toReal : EReal) = backwardHopfLax (1 - s) v x :=
  EReal.coe_toReal (backwardHopfLax_ne_top_and_ne_bot hs hs' hv x).1
    (backwardHopfLax_ne_top_and_ne_bot hs hs' hv x).2

/-- The lower bound on the source factor is positive when the terminal time is interior. -/
theorem backwardHopfLax_monge_sourceFactor_lower (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    (1 - t) / (1 - s) ≤ 1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal := by
  have hs' := hst.trans_le ht
  have hb := (backwardHopfLax_real_bounds hs hs' hv x).1
  rw [← coe_toReal_backwardHopfLax_monge hs hs' hv x, EReal.coe_le_coe_iff] at hb
  have h := (div_le_iff₀ (by linarith : 0 < 2 * (1 - s))).mp hb
  apply (div_le_iff₀ (sub_pos.mpr hs')).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst.le)]

theorem backwardHopfLax_monge_sourceFactor_nonneg (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    0 ≤ 1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal :=
  (div_nonneg (sub_nonneg.mpr ht) (sub_pos.mpr (hst.trans_le ht)).le).trans
    (backwardHopfLax_monge_sourceFactor_lower hs hst ht hv x)

/-- The cap for a step starting strictly after zero is strict at every target,
including negative infinite terminal values. -/
theorem backwardHopfLax_monge_target_lt_cap (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (y : X) :
    backwardHopfLax (1 - t) v y < ((1 / (2 * (t - s)) : ℝ) : EReal) := by
  have hb := backwardHopfLax_timeStep_cap (s := 0) le_rfl (hs.trans hst) ht hv y
  rw [sub_zero] at hb
  exact hb.trans_lt (EReal.coe_lt_coe_iff.mpr
    (one_div_lt_one_div_of_lt (by linarith) (by linarith)))

/-- At a finite target the exponential factor is bounded below by the positive ratio `s/t`. -/
theorem backwardHopfLax_monge_targetFactor_lower (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (y : X)
    (hbot : backwardHopfLax (1 - t) v y ≠ ⊥) :
    s / t ≤ 1 - 2 * (t - s) * (backwardHopfLax (1 - t) v y).toReal := by
  have hpos := hs.trans hst
  have hb := backwardHopfLax_timeStep_cap (s := 0) le_rfl hpos ht hv y
  rw [sub_zero] at hb
  have htop := (hb.trans_lt (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hb
  have h := (le_div_iff₀ (by linarith : 0 < 2 * t)).mp hb
  apply (div_le_iff₀ hpos).mpr
  nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst.le)]

end Bounds

/-- The product constraint on a Monge time step only needs a finite target. The interior
source is automatically finite. -/
theorem backwardHopfLax_monge_factor_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} {v : E → EReal} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ z, v z ≤ ((1 / 2 : ℝ) : EReal)) (x y : E) (hy : backwardHopfLax (1 - t) v y ≠ ⊥) :
    hopfLaxCos (dist x y) ^ 2 ≤
      (1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal) *
        (1 - 2 * (t - s) * (backwardHopfLax (1 - t) v y).toReal) :=
  backwardHopfLax_timeStep_factor_product hs.le hst ht hv x y
    (backwardHopfLax_ne_top_and_ne_bot hs (hst.trans_le ht) hv x).1 hy

namespace LogEntropyTransport

/-- Reflection exchanges the exponential factors, including at the logarithmic poles. -/
theorem dualSourceFactor_neg (τ : ℝ) (a : EReal) :
    dualSourceFactor τ (-a) = dualTargetFactor τ a := by
  unfold dualSourceFactor dualTargetFactor
  rw [EReal.coe_neg, mul_neg, neg_mul]

theorem dualTargetFactor_neg (τ : ℝ) (a : EReal) :
    dualTargetFactor τ (-a) = dualSourceFactor τ a := by
  rw [← dualSourceFactor_neg, neg_neg]

theorem dualTargetPotential_neg (τ : ℝ) (a : EReal) :
    dualTargetPotential τ (-a) = -dualSourcePotential τ a := by
  simpa only [neg_neg] using (congrArg Neg.neg (dualSourcePotential_neg τ (-a))).symm

theorem dualSourcePotential_neg_fun {X : Type*} (τ : ℝ) (g : X → EReal) :
    (fun x ↦ dualSourcePotential τ ((-g) x)) = -(fun x ↦ dualTargetPotential τ (g x)) :=
  funext (fun x ↦ dualSourcePotential_neg τ (g x))

theorem dualTargetPotential_neg_fun {X : Type*} (τ : ℝ) (f : X → EReal) :
    (fun x ↦ dualTargetPotential τ ((-f) x)) = -(fun x ↦ dualSourcePotential τ (f x)) :=
  funext (fun x ↦ dualTargetPotential_neg τ (f x))

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}

/-- A tight optimal logarithmic pair yields the tight optimal pair for the swapped measures
after negating and interchanging the potentials. -/
theorem IsTightOptimalDualPair.reflect (h : IsTightOptimalDualPair μ ν τ f g) :
    IsTightOptimalDualPair ν μ τ (-g) (-f) := by
  have hsource : -g = logBackward τ (-f) := by
    rw [h.target_tight, logForward_eq_neg_logBackward_neg, neg_neg]
  have htarget : -f = logForward τ (-g) := by
    rw [logForward_eq_neg_logBackward_neg, neg_neg, ← h.source_tight]
  refine ⟨⟨h.measurable_target.neg, h.measurable_source.neg, ?_, ?_,
    (logBackward_le_iff τ (-f) (-g)).mp hsource.ge, ?_, ?_, ?_⟩, hsource, htarget⟩
  · simpa only [Pi.neg_apply, dualSourceFactor_neg] using h.targetFactor_lt_top
  · simpa only [Pi.neg_apply, dualTargetFactor_neg] using h.sourceFactor_lt_top
  · simpa only [Pi.neg_def, dualSourcePotential_neg, EReal.toReal_neg_eq] using
      h.targetPotential_integrable.neg
  · simpa only [Pi.neg_def, dualTargetPotential_neg, EReal.toReal_neg_eq] using
      h.sourcePotential_integrable.neg
  · rw [hkDistance_comm, h.value_eq]
    simp only [Pi.neg_apply, dualTargetPotential_neg, dualSourcePotential_neg, EReal.toReal_neg_eq,
      integral_neg, neg_sub_neg]

/-- The reflected endpoint data have the exact types for the time-reversed geodesic. -/
theorem IsTightOptimalDualPair.reflect_geodesicEndpoints {γ : ℝ → HKMeasure X}
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure τ f g) :
    IsTightOptimalDualPair ((fun t ↦ γ (1 - t)) 0).toFiniteMeasure
      ((fun t ↦ γ (1 - t)) 1).toFiniteMeasure τ (-g) (-f) := by
  simpa only [sub_zero, sub_self] using h.reflect

end LogEntropyTransport

end EVIPaper
