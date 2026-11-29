module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCutoffProfiles
public import EVIPaper.Found.E.HopfLaxContactGradient
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! codex. The common gradient along the contact segment between the two cutoff sites. -/

@[expose] public section

namespace EVIPaper.HopfLaxCutoff

open Set

/-- On the closed segment joining the two sites, the common gradient is a sine profile. -/
theorem contactGradient_on_segment {t x : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : x ∈ Icc 0 (Real.pi / 2)) :
    hopfLaxContactGradient t initial x = Real.sin (2 * x) / (2 * t * (1 - t)) := by
  have hgrad := (hopfLaxContactGradient_spec (a := ((-1 / 2 : ℝ) : EReal))
    (b := ((-1 / 2 : ℝ) : EReal)) ht ht' le_rfl le_rfl (fun y ↦ (endpoint_bounds y).1)
    (fun y ↦ by simpa only [neg_div, EReal.coe_neg, neg_neg] using (endpoint_bounds y).2)
    endpoint_admissible (segment_subset_contactSet ht ht' hx)).2.1
  have hsin : HasDerivAt (fun y ↦ (Real.sin y ^ 2 - t) / (2 * t * (1 - t)))
      (Real.sin (2 * x) / (2 * t * (1 - t))) x := by
    simpa only [Real.sin_two_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((Real.hasDerivAt_sin x).fun_pow 2).sub_const t).div_const (2 * t * (1 - t))
  apply (uniqueDiffOn_Icc Real.pi_div_two_pos x hx).eq_deriv _ hgrad.hasDerivAt'.hasDerivWithinAt
  apply hsin.hasDerivWithinAt.congr_of_mem _ hx
  intro y hy
  rw [(contact_profiles_on_segment ht ht' hy).1, EReal.toReal_coe]

/-- The common gradient attains its uniform norm bound at the midpoint of the segment. -/
theorem norm_contactGradient_at_pi_div_four {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ‖hopfLaxContactGradient t initial (Real.pi / 4)‖ = 1 / (2 * t * (1 - t)) := by
  have hx : Real.pi / 4 ∈ Icc 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [contactGradient_on_segment ht ht' hx, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.norm_eq_abs, abs_of_pos (by positivity)]

end EVIPaper.HopfLaxCutoff
