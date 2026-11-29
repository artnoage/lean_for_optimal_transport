/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib

/-! Author: codex. Checks for the rational-intercept estimate in a referee report. -/

namespace Codex.MinorantReview

/-- For G(c)=c, c₀=u=v=s=1 and ε=1/4, a rational minorant can have error greater than 2εu
even when its intercept satisfies the claimed upper bound. -/
theorem upper_bound_alone_fails :
    ∃ p q : ℚ, (1 - (1 / 4 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ 1) ∧
      (q : ℝ) ≤ 1 - (p : ℝ) - 1 / 4 ∧
      (∀ c : ℝ, 0 ≤ c → (p : ℝ) * c + (q : ℝ) ≤ c) ∧
      (p : ℝ) + (q : ℝ) = 0 ∧ 2 * (1 / 4 : ℝ) < 1 - ((p : ℝ) + (q : ℝ)) := by
  refine ⟨1, -1, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro c _
    norm_num
  · norm_num
  · norm_num

/-- At a positive density with a supporting slope, rational slope and intercept can be
chosen to give a global minorant with the required perspective error at u=c₀v. -/
theorem exists_rational_minorant_at_positive {G : ℝ → ℝ} {c₀ v ε s : ℝ}
    (hc₀ : 0 < c₀) (hv : 0 < v) (hε : 0 < ε)
    (hs : ∀ c : ℝ, 0 ≤ c → G c₀ + s * (c - c₀) ≤ G c) :
    ∃ p q : ℚ, (s - ε < (p : ℝ) ∧ (p : ℝ) ≤ s) ∧
      (G c₀ - (p : ℝ) * c₀ - 2 * ε * c₀ < (q : ℝ) ∧
        (q : ℝ) ≤ G c₀ - (p : ℝ) * c₀ - ε * c₀) ∧
      (∀ c : ℝ, 0 ≤ c → (p : ℝ) * c + (q : ℝ) ≤ G c) ∧
      v * G c₀ - 2 * ε * (c₀ * v) < (p : ℝ) * (c₀ * v) + (q : ℝ) * v := by
  obtain ⟨p, hplo, hphi⟩ := exists_rat_btwn (sub_lt_self s hε)
  have hinterval : G c₀ - (p : ℝ) * c₀ - 2 * ε * c₀ <
      G c₀ - (p : ℝ) * c₀ - ε * c₀ := by
    nlinarith only [mul_pos hε hc₀]
  obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hinterval
  refine ⟨p, q, ⟨hplo, hphi.le⟩, ⟨hqlo, hqhi.le⟩, ?_, ?_⟩
  · intro c hc
    have hgap : 0 ≤ (p : ℝ) - s + ε := by linarith
    have hminor : (p : ℝ) * c + (q : ℝ) ≤ G c₀ + s * (c - c₀) := by
      nlinarith only [hqhi, mul_nonneg (sub_nonneg.mpr hphi.le) hc, mul_nonneg hgap hc₀.le]
    exact hminor.trans (hs c hc)
  · nlinarith only [mul_lt_mul_of_pos_right hqlo hv]

#print axioms upper_bound_alone_fails
#print axioms exists_rational_minorant_at_positive

end Codex.MinorantReview
