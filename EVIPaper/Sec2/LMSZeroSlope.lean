module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKRayEnergy

/-! codex. The upper bound on scalar LMS rates from the slope at zero. -/

@[expose] public section

namespace EVIPaper

open Filter Set Topology Sec2

/-- Convexity on the diagonal of the LMS quadrant and a finite zero slope imply
`λ / 2 ≤ E'(0+)`. The argument also applies in dimension zero. -/
theorem half_lms_le_slopeZero {d : ℕ} {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    {e lam : ℝ} (he : (e : EReal) ≤ slopeZero E) (hLMS : LMSCondition d lam E) :
    ((lam / 2 : ℝ) : EReal) ≤ slopeZero E := by
  let G := fun c ↦ E c - lam / 2 * c
  have hG : IsEnergyDensity G := by
    refine ⟨⟨hE.convexOn.1, ?_⟩, by simp [G, hE.map_zero],
      hE.continuousWithinAt_zero.sub (continuous_const.mul continuous_id).continuousWithinAt⟩
    intro x hx y hy a b ha hb hab
    have h := hE.convexOn.2 hx hy ha hb hab
    dsimp only [G, smul_eq_mul] at *
    linarith only [h]
  have hN : ConvexOn ℝ positiveQuadrant (Nfun d 0 G) := by
    apply hLMS.1.congr
    rintro ⟨ρ, γ⟩ ⟨hρ, hγ⟩
    change 0 < ρ at hρ
    change 0 < γ at hγ
    have hid : (ρ / γ) ^ d * (γ ^ (d + 2) / ρ ^ d) = γ ^ 2 := by
      rw [div_pow, pow_add]
      field_simp
    simp only [Nfun, G, zero_div, zero_mul, sub_zero, mul_sub]
    linarith only [congrArg (fun z : ℝ ↦ lam / 2 * z) hid]
  apply coe_le_slopeZero_iff.mpr
  intro c hc
  have hlim : Tendsto (fun t : ℝ ↦ (e - lam / 2) * c * t) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using ht.const_mul ((e - lam / 2) * c)
  have hge : 0 ≤ G c := by
    apply le_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hl := mul_le_of_le_slopeZero hE.map_zero he (mul_nonneg (sq_nonneg t) hc.le)
    have hu := energyDensity_sq_scale_le hG hN hc.le ⟨ht.1.le, ht.2⟩
    apply le_of_mul_le_mul_left (a := t) _ ht.1
    dsimp only [G] at hu ⊢
    nlinarith only [hl, hu]
  exact sub_nonneg.mp hge

end EVIPaper
