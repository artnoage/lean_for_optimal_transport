module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxSemigroup
public import EVIPaper.Found.G.HopfLaxOptimality
public import EVIPaper.Found.G.HopfLaxSpatial
import Mathlib.Tactic

/-! Admissibility, optimality and attainment between two times of the generalized
Hopf–Lax evolution, as in LMS23 Proposition 4.1(6). Author: codex. -/

@[expose] public section

namespace EVIPaper

/-- At every positive interior time the evolved extended-real potential is continuous. -/
theorem continuous_forwardHopfLax_subcritical {X : Type*} [PseudoMetricSpace X] {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) {u : X → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) :
    Continuous (forwardHopfLax s u) := by
  have hd : 0 < 1 + 2 * s * (-1 / 2) := by linarith only [hs']
  have hc : Continuous (fun y ↦ ((forwardHopfLax s u y).toReal : EReal)) :=
    continuous_coe_real_ereal.comp (lipschitzWith_forwardHopfLax hs hd hu).continuous
  have heq : (fun y ↦ ((forwardHopfLax s u y).toReal : EReal)) = forwardHopfLax s u := by
    funext y
    obtain ⟨h₁, h₂⟩ := forwardHopfLax_ne_top_and_ne_bot hs hs' hu y
    exact EReal.coe_toReal h₁ h₂
  exact heq ▸ hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem forwardHopfLax_between_eq_coe_target {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : E) :
    forwardHopfLax (t-s) (forwardHopfLax s u) x =
      ((forwardHopfLax t u x).toReal : EReal) := by
  obtain ⟨hv₁, hv₂⟩ := forwardHopfLax_ne_top_and_ne_bot (hs.trans_lt hst) ht hu x
  exact (congrFun (forwardHopfLax_between hs hst ht.le u hu) x).symm.trans
    (EReal.coe_toReal hv₁ hv₂).symm

/-- The cone admissibility inequality holds over any positive time increment ending
strictly before the critical time and at every pair of radii. -/
theorem forwardHopfLax_between_cone_inequality {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (x y : E) (r r' : ℝ) :
    ((2 * r * r' * hopfLaxCos (dist x y) : ℝ) : EReal) ≤
      (((1 - 2 * (t-s) * (forwardHopfLax t u x).toReal) * r ^ 2 : ℝ) : EReal) +
        (1 + ((2 * (t-s) : ℝ) : EReal) * forwardHopfLax s u y) * ((r' ^ 2 : ℝ) : EReal) := by
  obtain ⟨hy₂, hd⟩ := forwardHopfLax_between_posDenom hs hst ht hu y
  exact forwardHopfLax_cone_inequality_of_coe (sub_pos.mpr hst)
    (forwardHopfLax_between_eq_coe_target hs hst ht hu x) hy₂ hd r r'

/-- The finite-source product inequality and its equality case between two times. -/
theorem forwardHopfLax_between_product {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (x y : E) (hy : forwardHopfLax s u y ≠ ⊤) :
    let v := (forwardHopfLax t u x).toReal
    let a := (forwardHopfLax s u y).toReal
    hopfLaxCos (dist x y) ^ 2 ≤ (1 - 2 * (t-s) * v) * (1 + 2 * (t-s) * a) ∧
      ((1 - 2 * (t-s) * v) * (1 + 2 * (t-s) * a) = hopfLaxCos (dist x y) ^ 2 ↔
        y ∈ forwardHopfLaxArgmin (t-s) (forwardHopfLax s u) x) := by
  obtain ⟨hy₂, hd⟩ := forwardHopfLax_between_posDenom hs hst ht hu y
  exact forwardHopfLax_product_of_coe (sub_pos.mpr hst)
    (forwardHopfLax_between_eq_coe_target hs hst ht hu x) (EReal.coe_toReal hy hy₂).symm hd

/-- With a strict cap gap, equality in the extended product characterizes every
minimizing source point, including when the data take infinite values. -/
theorem forwardHopfLax_between_extended_product {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x y : E)
    (hgap : forwardHopfLax t u x < ((1 / (2 * (t-s)) : ℝ) : EReal)) :
    let A : EReal := ((1 - 2 * (t-s) * (forwardHopfLax t u x).toReal : ℝ) : EReal)
    let D : EReal := 1 + ((2 * (t-s) : ℝ) : EReal) * forwardHopfLax s u y
    let K : EReal := ((hopfLaxCos (dist x y) ^ 2 : ℝ) : EReal)
    K ≤ A * D ∧ (A * D = K ↔ y ∈ forwardHopfLaxArgmin (t-s) (forwardHopfLax s u) x) := by
  obtain ⟨hy₂, hd⟩ := forwardHopfLax_between_posDenom hs hst ht hu y
  obtain ⟨hv₁, hv₂⟩ := forwardHopfLax_ne_top_and_ne_bot (hs.trans_lt hst) ht hu x
  apply forwardHopfLax_extended_product_of_lt_cap (sub_pos.mpr hst)
    (forwardHopfLax_between_eq_coe_target hs hst ht hu x) hy₂ hd
  exact EReal.coe_lt_coe_iff.mp ((EReal.coe_toReal hv₁ hv₂).trans_lt hgap)

/-- Below the cap the minimizing points form a nonempty compact subset of the open
cutoff ball. Lower semicontinuity of the initial data is needed only when `s = 0`. -/
theorem forwardHopfLax_between_argmin [ProperSpace E] {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (ht : t < 1) {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : s = 0 → LowerSemicontinuous u) (x : E)
    (hgap : forwardHopfLax t u x < ((1 / (2 * (t-s)) : ℝ) : EReal)) :
    let M := forwardHopfLaxArgmin (t-s) (forwardHopfLax s u) x
    M.Nonempty ∧ IsCompact M ∧ M ⊆ Metric.ball x (Real.pi / 2) := by
  have hu_s : LowerSemicontinuous (forwardHopfLax s u) := by
    obtain rfl | hpos := hs.eq_or_lt
    · rw [show forwardHopfLax 0 u = u from funext (forwardHopfLax_zero u)]
      exact hls rfl
    · exact (continuous_forwardHopfLax_subcritical hpos (hst.trans ht) hu).lowerSemicontinuous
  apply forwardHopfLaxArgmin_of_posDenom (sub_pos.mpr hst) hu_s
    (forwardHopfLax_between_posDenom hs hst ht hu) x (isCompact_closedBall x _)
  exact (congrFun (forwardHopfLax_between hs hst ht.le u hu) x).symm.trans_lt hgap

end EVIPaper
