module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.BackwardHopfLaxFlow
public import EVIPaper.Found.E.HopfLaxContactOrder
import Mathlib.Tactic

/-!
# Admissible forward and backward profiles on any physical time step

codex. In LMS23, Theorem 5.1, the subinterval can include either endpoint or be the
whole unit interval. The bounds below allow equality at the critical floor and cap.
-/

@[expose] public section

namespace EVIPaper

open Set

private theorem timeStep_floor_le_physical_floor {s t : ℝ} (hst : s < t) (ht : t ≤ 1) :
    -1 / (2 * (t - s)) ≤ -1 / (2 * (1 - s)) := by
  simpa only [neg_div, neg_le_neg_iff] using
    (neg_le_neg (one_div_le_one_div_of_le (by linarith : 0 < 2 * (t - s))
      (by linarith : 2 * (t - s) ≤ 2 * (1 - s))))

private theorem physical_cap_le_timeStep_cap {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    1 / (2 * t) ≤ 1 / (2 * (t - s)) :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

section Bounds

variable {X : Type*} [MetricSpace X] {u v : X → EReal} {s t : ℝ}

/-- The forward source value lies above the lower admissibility bound of the step. -/
theorem forwardHopfLax_timeStep_floor (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    ((-1 / (2 * (t - s)) : ℝ) : EReal) ≤ forwardHopfLax s u x :=
  (EReal.coe_le_coe_iff.mpr (timeStep_floor_le_physical_floor hst ht)).trans
    (forwardHopfLax_floor_le hs (hst.trans_le ht) hu x)

/-- The forward target satisfies the upper bound of the step, including at physical time one. -/
theorem forwardHopfLax_timeStep_cap (hs : 0 ≤ s) (hst : s < t) (u : X → EReal) (x : X) :
    forwardHopfLax t u x ≤ ((1 / (2 * (t - s)) : ℝ) : EReal) :=
  (forwardHopfLax_le_cap (hs.trans_lt hst) u x).trans
    (EReal.coe_le_coe_iff.mpr (physical_cap_le_timeStep_cap hs hst))

/-- Reflection gives the sharp physical lower bound even if the terminal potential is infinite. -/
theorem backwardHopfLax_timeStep_floor (hst : s < t) (ht : t ≤ 1) (v : X → EReal) (x : X) :
    ((-1 / (2 * (t - s)) : ℝ) : EReal) ≤ backwardHopfLax (1 - s) v x := by
  apply (EReal.coe_le_coe_iff.mpr (timeStep_floor_le_physical_floor hst ht)).trans
  simpa only [backwardHopfLax, neg_div, EReal.coe_neg] using EReal.neg_le_neg_iff.mpr
    (forwardHopfLax_le_cap (sub_pos.mpr (hst.trans_le ht)) (-v) x)

/-- The backward target bound includes the supplied terminal value at physical time one. -/
theorem backwardHopfLax_timeStep_cap (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (x : X) :
    backwardHopfLax (1 - t) v x ≤ ((1 / (2 * (t - s)) : ℝ) : EReal) := by
  apply le_trans _ (EReal.coe_le_coe_iff.mpr (physical_cap_le_timeStep_cap hs hst))
  have h := forwardHopfLax_floor_le (sub_nonneg.mpr ht)
    (by linarith : 1 - t < 1) (neg_terminal_ge_half hv) x
  simpa only [backwardHopfLax, sub_sub_cancel, neg_div, EReal.coe_neg, neg_neg] using
    EReal.neg_le_neg_iff.mpr h

end Bounds

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → EReal} {s t : ℝ}

/-- The forward pair on a subinterval satisfies the time-step constraint in the dual problem. -/
theorem forwardHopfLax_timeStep_order (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    forwardHopfLax t u ≤ forwardHopfLax (t - s) (forwardHopfLax s u) :=
  (forwardHopfLax_between hs hst ht u hu).le

/-- The backward pair also satisfies the forward time-step constraint. -/
theorem backwardHopfLax_timeStep_order (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) :
    backwardHopfLax (1 - t) v ≤ forwardHopfLax (t - s) (backwardHopfLax (1 - s) v) :=
  (backwardHopfLax_le_iff_le_forwardHopfLax (sub_pos.mpr hst)
    (backwardHopfLax_timeStep_floor hst ht v)
    (backwardHopfLax_timeStep_cap hs hst ht hv)).mp (backwardHopfLax_between hs hst ht v hv).ge

end Order

section Contact

variable {X : Type*} [PseudoMetricSpace X] {u v : X → EReal}

/-- Tight source values give contact everywhere at physical time zero. -/
theorem hopfLaxContactSet_zero_of_tight (hback : u = backwardHopfLax 1 v) :
    hopfLaxContactSet 0 u v = univ := by
  apply eq_univ_of_forall
  intro x
  simpa only [mem_hopfLaxContactSet, sub_zero, forwardHopfLax_zero] using (congrFun hback x).symm

/-- Tight terminal values give contact everywhere at physical time one. -/
theorem hopfLaxContactSet_one_of_tight (hfwd : v = forwardHopfLax 1 u) :
    hopfLaxContactSet 1 u v = univ := by
  apply eq_univ_of_forall
  intro x
  simpa only [mem_hopfLaxContactSet, sub_self, backwardHopfLax_zero] using congrFun hfwd x

end Contact

end EVIPaper
