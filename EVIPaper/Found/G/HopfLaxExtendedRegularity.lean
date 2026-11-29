module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Tactic

/-!
# Spatial moduli for extended Hopf–Lax data bounds

codex, 2026-11-21. The modulus in LMS23 Proposition 4.1(2) vanishes for an
infinite lower data bound. Reflection gives the corresponding estimate for
the backward evolution in physical time.
-/

@[expose] public section

namespace EVIPaper

open Set

/-- Spatial modulus for a forward lower bound or a negated backward upper bound. -/
noncomputable def hopfLaxExtendedLambda (t : ℝ) (a : EReal) : ℝ :=
  if a = ⊤ then 0 else hopfLaxLambda t a.toReal

@[simp] theorem hopfLaxExtendedLambda_coe (t a : ℝ) :
    hopfLaxExtendedLambda t a = hopfLaxLambda t a := by
  simp [hopfLaxExtendedLambda]

@[simp] theorem hopfLaxExtendedLambda_top (t : ℝ) : hopfLaxExtendedLambda t ⊤ = 0 := by
  simp [hopfLaxExtendedLambda]

private theorem regularDenominator_pos {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : -1 / 2 ≤ a) :
    0 < 1 + 2 * t * a := by
  nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr ha)]

theorem hopfLaxExtendedLambda_nonneg {t : ℝ} {a : EReal} (ht : 0 < t) (ht' : t < 1)
    (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) : 0 ≤ hopfLaxExtendedLambda t a := by
  induction a using EReal.rec with
  | bot => simp at ha
  | top => simp
  | coe a =>
    rw [hopfLaxExtendedLambda_coe, hopfLaxLambda]
    exact div_nonneg zero_le_one
      (mul_nonneg ht.le (regularDenominator_pos ht ht' (EReal.coe_le_coe_iff.mp ha)).le)

theorem hopfLaxExtendedLambda_le_time_bound {t : ℝ} {a : EReal} (ht : 0 < t) (ht' : t < 1)
    (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) :
    hopfLaxExtendedLambda t a ≤ 1 / (t * (1 - t)) := by
  induction a using EReal.rec with
  | bot => simp at ha
  | top =>
    rw [hopfLaxExtendedLambda_top]
    exact div_nonneg zero_le_one (mul_nonneg ht.le (sub_nonneg.mpr ht'.le))
  | coe a =>
    simpa only [hopfLaxExtendedLambda_coe] using
      hopfLaxLambda_le_time_bound ht ht' (EReal.coe_le_coe_iff.mp ha)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A source lower bound gives a global half-modulus Lipschitz estimate and full-modulus
semiconcavity at each interior time, including the zero modulus for infinite data. -/
theorem forwardHopfLax_extended_regularity {t : ℝ} {a : EReal} (ht : 0 < t) (ht' : t < 1)
    (ha : ((-1 / 2 : ℝ) : EReal) ≤ a) {u : E → EReal} (hu : ∀ y, a ≤ u y) :
    LipschitzWith (Real.toNNReal (hopfLaxExtendedLambda t a / 2))
        (fun x ↦ (forwardHopfLax t u x).toReal) ∧
      ConcaveOn ℝ univ (fun x ↦ (forwardHopfLax t u x).toReal -
        hopfLaxExtendedLambda t a / 2 * ‖x‖ ^ 2) := by
  induction a using EReal.rec with
  | bot => simp at ha
  | top =>
    simpa using forwardHopfLax_spatial_top ht (fun y ↦ top_unique (hu y))
  | coe a =>
    have hd := regularDenominator_pos ht ht' (EReal.coe_le_coe_iff.mp ha)
    simpa only [hopfLaxExtendedLambda_coe] using
      And.intro (lipschitzWith_forwardHopfLax ht hd hu)
        (concaveOn_forwardHopfLax_sub_norm_sq ht hd hu)

/-- The corresponding half-modulus Lipschitz estimate and semiconvexity of the backward
profile, in physical time and with terminal upper bound `-b`. -/
theorem backwardHopfLax_extended_regularity {t : ℝ} {b : EReal} (ht : 0 < t) (ht' : t < 1)
    (hb : ((-1 / 2 : ℝ) : EReal) ≤ b) {v : E → EReal} (hv : ∀ y, v y ≤ -b) :
    LipschitzWith (Real.toNNReal (hopfLaxExtendedLambda (1 - t) b / 2))
        (fun x ↦ (backwardHopfLax (1 - t) v x).toReal) ∧
      ConvexOn ℝ univ (fun x ↦ (backwardHopfLax (1 - t) v x).toReal +
        hopfLaxExtendedLambda (1 - t) b / 2 * ‖x‖ ^ 2) := by
  have hτ := sub_pos.mpr ht'
  induction b using EReal.rec with
  | bot => simp at hb
  | top =>
    have hbot (y : E) : v y = ⊥ := bot_unique (by simpa only [EReal.neg_top] using hv y)
    simpa using backwardHopfLax_spatial_bot hτ hbot
  | coe b =>
    have hd := regularDenominator_pos hτ (by linarith) (EReal.coe_le_coe_iff.mp hb)
    simpa only [hopfLaxExtendedLambda_coe] using
      And.intro (lipschitzWith_backwardHopfLax hτ hd hv)
        (convexOn_backwardHopfLax_add_norm_sq hτ hd hv)

end EVIPaper
