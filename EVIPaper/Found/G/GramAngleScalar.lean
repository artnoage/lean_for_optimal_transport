module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! codex. The scalar implication in antigravity F1 §128.1: nonnegativity of the
three-angle Gram expression for strictly positive weights bounds the angle sum.
The angle range is closed, so all cases with an angle equal to π are included. -/

@[expose] public section

namespace EVIPaper.GramAngleScalar

open Real Set

private noncomputable def gram (α β γ b₁ b₂ b₃ : ℝ) : ℝ :=
  b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + 2 * b₁ * b₂ * cos α +
    2 * b₂ * b₃ * cos β + 2 * b₁ * b₃ * cos γ

private def PositiveGram (α β γ : ℝ) : Prop :=
  ∀ b₁ b₂ b₃ : ℝ, 0 < b₁ → 0 < b₂ → 0 < b₃ → 0 ≤ gram α β γ b₁ b₂ b₃

private theorem positiveGram_cycle {α β γ : ℝ} (hG : PositiveGram α β γ) :
    PositiveGram β γ α := by
  intro b₁ b₂ b₃ h₁ h₂ h₃
  convert hG b₃ b₁ b₂ h₃ h₁ h₂ using 1
  unfold gram
  ring

private theorem sum_le_pi_of_positiveGram_pi {β γ : ℝ}
    (hβ : β ∈ Icc 0 π) (hγ : γ ∈ Icc 0 π) (hG : PositiveGram π β γ) :
    β + γ ≤ π := by
  by_contra h
  have hsum : π < β + γ := lt_of_not_ge h
  have hc : cos γ < -cos β := by
    simpa only [cos_pi_sub] using strictAntiOn_cos
      (show π - β ∈ Icc 0 π from ⟨by linarith [hβ.2], by linarith [hβ.1]⟩)
      hγ (by linarith only [hsum])
  have hS : cos β + cos γ < 0 := by linarith only [hc]
  have hw := hG 1 1 (-(cos β + cos γ)) zero_lt_one zero_lt_one (neg_pos.mpr hS)
  simp only [gram, cos_pi] at hw
  nlinarith only [hw, sq_pos_of_neg hS]

private theorem gram_add_eq_squares (α β b₁ b₂ b₃ : ℝ) :
    gram α β (α + β) b₁ b₂ b₃ =
      (b₁ * cos α + b₂ + b₃ * cos β) ^ 2 + (b₁ * sin α - b₃ * sin β) ^ 2 := by
  unfold gram
  rw [cos_add]
  linear_combination -(b₁ ^ 2) * (cos_sq_add_sin_sq α) -
    (b₃ ^ 2) * (cos_sq_add_sin_sq β)

/-- G9.scalar. A nonnegative three-angle Gram expression for every strictly
positive triple of weights forces the sum of the three closed-range angles to
be at most 2π. No hypothesis for zero or negative weights is assumed. -/
theorem sum_le_two_pi_of_positive_gram {α β γ : ℝ}
    (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) (hγ : γ ∈ Icc 0 π)
    (hG : ∀ b₁ b₂ b₃ : ℝ, 0 < b₁ → 0 < b₂ → 0 < b₃ →
      0 ≤ b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + 2 * b₁ * b₂ * cos α +
        2 * b₂ * b₃ * cos β + 2 * b₁ * b₃ * cos γ) :
    α + β + γ ≤ 2 * π := by
  have hgram : PositiveGram α β γ := hG
  by_cases hαπ : α = π
  · subst α
    linarith only [sum_le_pi_of_positiveGram_pi hβ hγ hgram]
  by_cases hβπ : β = π
  · subst β
    linarith only [sum_le_pi_of_positiveGram_pi hγ hα (positiveGram_cycle hgram)]
  by_cases hγπ : γ = π
  · subst γ
    linarith only [sum_le_pi_of_positiveGram_pi hα hβ
      (positiveGram_cycle (positiveGram_cycle hgram))]
  by_contra hsum
  have hs : 2 * π < α + β + γ := lt_of_not_ge hsum
  have hαlt : α < π := lt_of_le_of_ne hα.2 hαπ
  have hβlt : β < π := lt_of_le_of_ne hβ.2 hβπ
  have hγlt : γ < π := lt_of_le_of_ne hγ.2 hγπ
  have hαpos : 0 < α := by linarith only [hs, hβlt, hγlt]
  have hβpos : 0 < β := by linarith only [hs, hαlt, hγlt]
  let φ := 2 * π - α - β
  have hφpos : 0 < φ := by dsimp [φ]; linarith only [hαlt, hβlt]
  have hφγ : φ < γ := by dsimp [φ]; linarith only [hs]
  have hφlt : φ < π := hφγ.trans hγlt
  have hb₁ := sin_pos_of_pos_of_lt_pi hβpos hβlt
  have hb₂ := sin_pos_of_pos_of_lt_pi hφpos hφlt
  have hb₃ := sin_pos_of_pos_of_lt_pi hαpos hαlt
  have hsin : sin φ = -(sin α * cos β + cos α * sin β) := by
    dsimp [φ]
    rw [show 2 * π - α - β = 2 * π - (α + β) by ring, sin_two_pi_sub, sin_add]
  have hcos : cos φ = cos (α + β) := by
    dsimp [φ]
    rw [show 2 * π - α - β = 2 * π - (α + β) by ring, cos_two_pi_sub]
  have hzero : gram α β φ (sin β) (sin φ) (sin α) = 0 := by
    calc
      _ = gram α β (α + β) (sin β) (sin φ) (sin α) := by simp only [gram, hcos]
      _ = 0 := by rw [gram_add_eq_squares, hsin]; ring
  have hc : cos γ < cos φ := strictAntiOn_cos ⟨hφpos.le, hφlt.le⟩ hγ hφγ
  have hstrict : 0 < 2 * sin β * sin α * (cos φ - cos γ) := by positivity
  have hw := hgram (sin β) (sin φ) (sin α) hb₁ hb₂ hb₃
  unfold gram at hzero hw
  nlinarith only [hzero, hw, hstrict]

end EVIPaper.GramAngleScalar
