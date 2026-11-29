module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.Energy

/-! Author: codex. An elementary affine lower bound for an admissible energy density.
The compact-interval minimum and monotone density quotients suffice. -/

@[expose] public section

namespace EVIPaper.Sec2.IsEnergyDensity

open Set

/-- Every admissible density has an affine minorant with nonpositive coefficients,
including densities with infinite negative slope at zero. -/
theorem exists_nonpos_affine_minorant {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    ∃ a b : ℝ, a ≤ 0 ∧ b ≤ 0 ∧ ∀ c : ℝ, 0 ≤ c → a * c + b ≤ E c := by
  have hcont : ContinuousOn E (Ici 0) :=
    hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero
  obtain ⟨x, _, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMinOn
    ⟨0, by constructor <;> norm_num⟩ (hcont.mono (fun _ hc ↦ hc.1))
  have hb : E x ≤ 0 := by
    have hzero : E x ≤ E 0 := hmin (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    simpa only [hE.map_zero] using hzero
  refine ⟨min (E 1) 0, E x, min_le_right _ _, hb, ?_⟩
  intro c hc
  rcases le_total c 1 with hc1 | hc1
  · have hlow : E x ≤ E c := hmin (show c ∈ Icc 0 1 from ⟨hc, hc1⟩)
    have hmul := mul_nonpos_of_nonpos_of_nonneg (min_le_right (E 1) 0) hc
    linarith
  · have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
    have hlarge : E 1 * c ≤ E c := (le_div_iff₀ hcpos).mp
      (by simpa only [div_one] using hE.quotient_mono zero_lt_one hc1)
    have hmul := mul_le_mul_of_nonneg_right (min_le_left (E 1) 0) hc
    linarith

end EVIPaper.Sec2.IsEnergyDensity
