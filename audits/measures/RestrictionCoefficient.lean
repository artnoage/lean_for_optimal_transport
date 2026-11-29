/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Checks of the restriction coefficients in two reviews. -/

namespace Codex.RestrictionCoefficientReview

open EVIPaper

theorem coefficient_comparison {e e₀ : ℝ} (hle : e ≤ e₀) :
    max (-e₀) 0 ≤ max (-e) 0 :=
  max_le_max (neg_le_neg hle) le_rfl

theorem coefficient_eq_iff {e e₀ : ℝ} (hle : e ≤ e₀) :
    max (-e) 0 = max (-e₀) 0 ↔ e = e₀ ∨ 0 ≤ e := by
  by_cases he : 0 ≤ e
  · have hzero : 0 ≤ e₀ := he.trans hle
    simp [he, max_eq_right (neg_nonpos.mpr hzero)]
  · have hpos : 0 < -e := neg_pos.mpr (lt_of_not_ge he)
    rw [max_eq_left hpos.le]
    constructor
    · intro h
      by_cases hzero : 0 ≤ e₀
      · rw [max_eq_right (neg_nonpos.mpr hzero)] at h
        exact (hpos.ne' h).elim
      · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hzero))] at h
        exact Or.inl (neg_injective h)
    · rintro (rfl | h)
      · exact (max_eq_left hpos.le).symm
      · exact (he h).elim

theorem zero_density_strict_comparison :
    Sec2.IsEnergyDensity (fun _ : ℝ ↦ (0 : ℝ)) ∧
    ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun _ : ℝ ↦ (0 : ℝ)) ∧
    max (-(-1 : ℝ)) 0 = 1 ∧ Sec2.slopeZeroNeg (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by
  let E : ℝ → ℝ := fun _ ↦ 0
  have hE : Sec2.IsEnergyDensity E :=
    ⟨convexOn_const 0 (convex_Ici _), rfl, continuous_const.continuousWithinAt⟩
  have hz : Sec2.slopeZero E = 0 := by
    apply le_antisymm
    · simpa [E] using Sec2.slopeZero_le_quotient E one_pos
    · exact Sec2.coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp [E])
  change _ ∧ ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero E ∧ _ ∧ Sec2.slopeZeroNeg E = 0
  refine ⟨hE, ?_, by norm_num, ?_⟩
  · rw [hz]
    norm_num
  · simp [Sec2.slopeZeroNeg, hz]

theorem linear_density_equal_coefficients :
    Sec2.IsEnergyDensity (fun c : ℝ ↦ c) ∧
    Sec2.slopeZero (fun c : ℝ ↦ c) = (1 : EReal) ∧
    (0 : EReal) < Sec2.slopeZero (fun c : ℝ ↦ c) ∧
    max (-(0 : ℝ)) 0 = 0 ∧ Sec2.slopeZeroNeg (fun c : ℝ ↦ c) = 0 := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ c) :=
    ⟨convexOn_id (convex_Ici _), rfl, continuous_id.continuousWithinAt⟩
  have hz : Sec2.slopeZero (fun c : ℝ ↦ c) = (1 : EReal) := by
    apply le_antisymm
    · simpa using Sec2.slopeZero_le_quotient (fun c : ℝ ↦ c) one_pos
    · exact Sec2.coe_le_slopeZero_iff.mpr (fun c _ ↦ by simp)
  refine ⟨hE, hz, ?_, by norm_num, ?_⟩
  · rw [hz]
    norm_num
  · simp [Sec2.slopeZeroNeg, hz]

#print axioms coefficient_comparison
#print axioms coefficient_eq_iff
#print axioms zero_density_strict_comparison
#print axioms linear_density_equal_coefficients

end Codex.RestrictionCoefficientReview
