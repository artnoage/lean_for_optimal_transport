module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.Energy

/-! Scalar recession estimate from Section 3, moved to the foundation by codex
for reuse in the Section 2 upper energy and probability restriction estimates. -/

@[expose] public section

namespace EVIPaper.Sec3

open Set
open EVIPaper.Sec2

/-- **Scalar step of `tr:global`.**  For an energy density with recession slope
`E'_∞ ≤ L`: `E(c + a) - E(c) ≤ L a` for `c, a ≥ 0`. -/
theorem increment_le_slopeInf {E : ℝ → ℝ} (hE : IsEnergyDensity E) {L : ℝ}
    (hL : slopeInf E ≤ (L : EReal)) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    E (c + a) - E c ≤ L * a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  have hD : 0 ≤ L * c - E c := by
    have := le_mul_of_slopeInf_le hE.map_zero hL hc
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = a + a * (L * c - E c) / ε := ⟨_, rfl⟩
  have haw : a ≤ w := by
    rw [hw]
    have : 0 ≤ a * (L * c - E c) / ε := div_nonneg (mul_nonneg ha hD) hε.le
    linarith
  have hw0 : 0 < w := lt_of_lt_of_le ha' haw
  have hεw : ε * w = ε * a + a * (L * c - E c) := by
    rw [hw]
    field_simp
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = a / w := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by
    rw [hlam]
    exact div_nonneg ha hw0.le
  have hlam1 : lam ≤ 1 := by
    rw [hlam]
    exact (div_le_one hw0).2 haw
  have hlamw : lam * w = a := by
    rw [hlam]
    field_simp
  have hmc : c ∈ Ici (0 : ℝ) := hc
  have hmx : c + w ∈ Ici (0 : ℝ) := by
    show 0 ≤ c + w
    linarith
  have key := hE.convexOn.2 hmc hmx (sub_nonneg.2 hlam1) hlam0 (by ring : 1 - lam + lam = 1)
  simp only [smul_eq_mul] at key
  have earg : (1 - lam) * c + lam * (c + w) = c + a := by linear_combination hlamw
  rw [earg] at key
  have hx := le_mul_of_slopeInf_le hE.map_zero hL (show 0 ≤ c + w by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hlam0
  have h2 : lam * (L * c - E c) ≤ ε := by
    have e : lam * (L * c - E c) = a * (L * c - E c) / w := by
      rw [hlam]
      ring
    rw [e, div_le_iff₀ hw0]
    have := mul_pos hε ha'
    linarith
  have h3 : L * (lam * w) = L * a := by rw [hlamw]
  linarith

end EVIPaper.Sec3
