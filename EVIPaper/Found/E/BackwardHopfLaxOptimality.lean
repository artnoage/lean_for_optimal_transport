module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxFlowOptimality
public import EVIPaper.Found.G.BackwardHopfLax
import Mathlib.Tactic

/-! Admissibility and contact for the backward Hopf–Lax flow, LMS23 (4.35)–(4.36).
Author: codex. -/

@[expose] public section

namespace EVIPaper

private theorem reflected_gap {X : Type*} [PseudoMetricSpace X] {s t : ℝ}
    {u : X → EReal} {y : X}
    (hgap : ((-(1 / (2 * (t - s))) : ℝ) : EReal) < backwardHopfLax (1 - s) u y) :
    forwardHopfLax (1 - s) (-u) y < ((1 / (2 * (t - s)) : ℝ) : EReal) := by
  simpa only [EReal.coe_neg, backwardHopfLax, EReal.neg_lt_neg_iff] using hgap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reflected cone admissibility between physical times `s < t`. It also covers an infinite
negative terminal value, including when the radius at that point is zero. -/
theorem backwardHopfLax_between_cone_inequality {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) {u : E → EReal} (hu : ∀ z, u z ≤ ((1 / 2 : ℝ) : EReal))
    (x y : E) (r r' : ℝ) :
    ((2 * r * r' * hopfLaxCos (dist x y) : ℝ) : EReal) ≤
      (1 - ((2 * (t - s) : ℝ) : EReal) * backwardHopfLax (1 - t) u x) * ((r ^ 2 : ℝ) : EReal) +
        (((1 + 2 * (t - s) * (backwardHopfLax (1 - s) u y).toReal) * r' ^ 2 : ℝ) : EReal) := by
  have h := forwardHopfLax_between_cone_inequality (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_lt_self 1 hs) (neg_terminal_ge_half hu) y x r' r
  rw [show (1 - s) - (1 - t) = t - s by ring] at h
  simpa only [backwardHopfLax, EReal.toReal_neg_eq, sub_eq_add_neg, mul_neg, neg_neg,
    dist_comm y x, add_comm, mul_right_comm (2 : ℝ) r' r] using h

/-- For a finite trial at the later time, (4.35) and the equality criterion hold at every
earlier value, including saturation. The contact set is the backward one based at `y`. -/
theorem backwardHopfLax_between_product {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    {u : E → EReal} (hu : ∀ z, u z ≤ ((1 / 2 : ℝ) : EReal)) (x y : E)
    (hx : backwardHopfLax (1 - t) u x ≠ ⊥) :
    let b := (backwardHopfLax (1 - t) u x).toReal
    let a := (backwardHopfLax (1 - s) u y).toReal
    hopfLaxCos (dist x y) ^ 2 ≤ (1 - 2 * (t - s) * b) * (1 + 2 * (t - s) * a) ∧
      ((1 - 2 * (t - s) * b) * (1 + 2 * (t - s) * a) = hopfLaxCos (dist x y) ^ 2 ↔
        x ∈ backwardHopfLaxArgmax (t - s) (backwardHopfLax (1 - t) u) y) := by
  have hx' : forwardHopfLax (1 - t) (-u) x ≠ ⊤ := by
    simpa only [backwardHopfLax, ne_eq, EReal.neg_eq_bot_iff] using hx
  have h := forwardHopfLax_between_product (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_lt_self 1 hs) (neg_terminal_ge_half hu) y x hx'
  rw [show (1 - s) - (1 - t) = t - s by ring] at h
  simp only [backwardHopfLaxArgmax, neg_backwardHopfLax]
  simpa only [backwardHopfLax, EReal.toReal_neg_eq, sub_eq_add_neg, mul_neg, neg_neg,
    dist_comm y x, mul_comm] using h

/-- With the earlier value strictly above the lower cap, (4.35)–(4.36) apply to every
later trial, including a terminal value of `⊥`. -/
theorem backwardHopfLax_between_extended_product {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) {u : E → EReal} (hu : ∀ z, u z ≤ ((1 / 2 : ℝ) : EReal)) (x y : E)
    (hgap : ((-(1 / (2 * (t - s))) : ℝ) : EReal) < backwardHopfLax (1 - s) u y) :
    let A : EReal := 1 - ((2 * (t - s) : ℝ) : EReal) * backwardHopfLax (1 - t) u x
    let B : EReal := ((1 + 2 * (t - s) * (backwardHopfLax (1 - s) u y).toReal : ℝ) : EReal)
    let K : EReal := ((hopfLaxCos (dist x y) ^ 2 : ℝ) : EReal)
    K ≤ A * B ∧ (A * B = K ↔ x ∈ backwardHopfLaxArgmax (t - s) (backwardHopfLax (1 - t) u) y) := by
  have hτ : (1 - s) - (1 - t) = t - s := by ring
  have h := forwardHopfLax_between_extended_product (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_lt_self 1 hs) (neg_terminal_ge_half hu) y x (by simpa only [hτ] using reflected_gap hgap)
  rw [hτ] at h
  simp only [backwardHopfLaxArgmax, neg_backwardHopfLax]
  simpa only [backwardHopfLax, EReal.toReal_neg_eq, sub_eq_add_neg, mul_neg, neg_neg,
    dist_comm y x, mul_comm] using h

/-- Above the reflected lower cap, the backward contact set at `y` is nonempty, compact
and contained in the open cutoff ball. Upper semicontinuity is required at terminal time. -/
theorem backwardHopfLax_between_argmax [ProperSpace E] {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ 1) {u : E → EReal} (hu : ∀ z, u z ≤ ((1 / 2 : ℝ) : EReal))
    (hus : t = 1 → UpperSemicontinuous u) (y : E)
    (hgap : ((-(1 / (2 * (t - s))) : ℝ) : EReal) < backwardHopfLax (1 - s) u y) :
    let M := backwardHopfLaxArgmax (t - s) (backwardHopfLax (1 - t) u) y
    M.Nonempty ∧ IsCompact M ∧ M ⊆ Metric.ball y (Real.pi / 2) := by
  have hτ : (1 - s) - (1 - t) = t - s := by ring
  have hl : 1 - t = 0 → LowerSemicontinuous (-u) := fun h ↦
    lowerSemicontinuous_neg_terminal (hus (by linarith))
  have h := forwardHopfLax_between_argmin (sub_nonneg.mpr ht) (sub_lt_sub_left hst 1)
    (sub_lt_self 1 hs) (neg_terminal_ge_half hu) hl y (by simpa only [hτ] using reflected_gap hgap)
  simpa only [hτ, backwardHopfLaxArgmax, neg_backwardHopfLax] using h

end EVIPaper
