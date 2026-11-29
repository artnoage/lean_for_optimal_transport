module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

/- Foundation split: codex, 2026-11-17. Original declarations/docstrings preserved. -/
public import Mathlib
public import EVIPaper.Found.Defs.Energy

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology

section Slopes

variable {E : ℝ → ℝ}

theorem slopeZero_le_quotient (E : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    slopeZero E ≤ ((E c / c : ℝ) : EReal) :=
  iInf_le (fun c : Ioi (0 : ℝ) => ((E c / c : ℝ) : EReal)) ⟨c, hc⟩

theorem quotient_le_slopeInf (E : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ((E c / c : ℝ) : EReal) ≤ slopeInf E :=
  le_iSup (fun c : Ioi (0 : ℝ) => ((E c / c : ℝ) : EReal)) ⟨c, hc⟩

theorem slopeZero_le_slopeInf (E : ℝ → ℝ) : slopeZero E ≤ slopeInf E :=
  (slopeZero_le_quotient E one_pos).trans (quotient_le_slopeInf E one_pos)

/-- `e₀ < +∞`. -/
theorem slopeZero_lt_top (E : ℝ → ℝ) : slopeZero E < ⊤ :=
  lt_of_le_of_lt (slopeZero_le_quotient E one_pos) (EReal.coe_lt_top _)

/-- `E'_∞ > -∞`. -/
theorem bot_lt_slopeInf (E : ℝ → ℝ) : ⊥ < slopeInf E :=
  lt_of_lt_of_le (EReal.bot_lt_coe _) (quotient_le_slopeInf E one_pos)

/-- A real number is a lower bound for `e₀` iff `e c ≤ E c` for all `c > 0`. -/
theorem coe_le_slopeZero_iff {e : ℝ} :
    (e : EReal) ≤ slopeZero E ↔ ∀ c : ℝ, 0 < c → e * c ≤ E c := by
  constructor
  · intro h c hc
    have h' : (e : EReal) ≤ ((E c / c : ℝ) : EReal) := h.trans (slopeZero_le_quotient E hc)
    exact (le_div_iff₀ hc).1 (EReal.coe_le_coe_iff.1 h')
  · intro h
    refine le_iInf ?_
    rintro ⟨c, hc⟩
    exact EReal.coe_le_coe_iff.2 ((le_div_iff₀ hc).2 (h c hc))

/-- A real number is an upper bound for `E'_∞` iff `E c ≤ L c` for all `c > 0`. -/
theorem slopeInf_le_coe_iff {L : ℝ} :
    slopeInf E ≤ (L : EReal) ↔ ∀ c : ℝ, 0 < c → E c ≤ L * c := by
  constructor
  · intro h c hc
    have h' : ((E c / c : ℝ) : EReal) ≤ (L : EReal) := (quotient_le_slopeInf E hc).trans h
    exact (div_le_iff₀ hc).1 (EReal.coe_le_coe_iff.1 h')
  · intro h
    refine iSup_le ?_
    rintro ⟨c, hc⟩
    exact EReal.coe_le_coe_iff.2 ((div_le_iff₀ hc).2 (h c hc))

/-- **`prelim:eq-Ebounds`, lower bound**, in extended reals: `e₀ c ≤ E c` for `c ≥ 0`
(with `(-∞) · 0 = 0`). -/
theorem prelim_eq_Ebounds_lower (hE0 : E 0 = 0) {c : ℝ} (hc : 0 ≤ c) :
    slopeZero E * (c : EReal) ≤ (E c : EReal) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [hE0]
  · have h := mul_le_mul_of_nonneg_right (slopeZero_le_quotient E hc)
      (EReal.coe_nonneg.2 hc.le)
    refine h.trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp

/-- **`prelim:eq-Ebounds`, upper bound**, in extended reals: `E c ≤ E'_∞ c` for `c ≥ 0`
(with `(+∞) · 0 = 0`). -/
theorem prelim_eq_Ebounds_upper (hE0 : E 0 = 0) {c : ℝ} (hc : 0 ≤ c) :
    (E c : EReal) ≤ slopeInf E * (c : EReal) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [hE0]
  · have h := mul_le_mul_of_nonneg_right (quotient_le_slopeInf E hc)
      (EReal.coe_nonneg.2 hc.le)
    refine le_trans (le_of_eq ?_) h
    rw [← EReal.coe_mul]
    congr 1
    field_simp

/-- **`prelim:eq-Ebounds`, lower bound, real form**: if `e ≤ e₀` then `e c ≤ E c`. -/
theorem mul_le_of_le_slopeZero (hE0 : E 0 = 0) {e : ℝ} (he : (e : EReal) ≤ slopeZero E)
    {c : ℝ} (hc : 0 ≤ c) : e * c ≤ E c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [hE0]
  · exact coe_le_slopeZero_iff.1 he c hc

/-- **`prelim:eq-Ebounds`, upper bound, real form**: if `E'_∞ ≤ L` then `E c ≤ L c`. -/
theorem le_mul_of_slopeInf_le (hE0 : E 0 = 0) {L : ℝ} (hL : slopeInf E ≤ (L : EReal))
    {c : ℝ} (hc : 0 ≤ c) : E c ≤ L * c := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [hE0]
  · exact slopeInf_le_coe_iff.1 hL c hc

namespace IsEnergyDensity

/-- For a convex density with `E 0 = 0` the quotient `E c / c` is nondecreasing on
`(0,∞)`. -/
theorem quotient_mono (hE : IsEnergyDensity E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    E a / a ≤ E b / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : 0 ≤ a / b := by positivity
  have h2 : a / b ≤ 1 := (div_le_one hb).2 hab
  have hm0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hmb : b ∈ Ici (0 : ℝ) := hb.le
  have key := hE.convexOn.2 hm0 hmb (sub_nonneg.2 h2) h1 (by ring : 1 - a / b + a / b = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, hE.map_zero] at key
  have e : a / b * b = a := by field_simp
  rw [e] at key
  rw [div_le_div_iff₀ ha hb]
  have h3 := mul_le_mul_of_nonneg_right key hb.le
  have e2 : a / b * E b * b = E b * a := by field_simp
  linarith

/-- `e₀ = lim_{c↓0} E(c)/c`, the right derivative of `E` at zero (recall `E 0 = 0`). -/
theorem tendsto_quotient_zero (hE : IsEnergyDensity E) :
    Tendsto (fun c : ℝ => ((E c / c : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (slopeZero E)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact lt_of_lt_of_le ha (slopeZero_le_quotient E hc)
  · intro a ha
    obtain ⟨⟨c0, hc0⟩, hlt⟩ := iInf_lt_iff.1 ha
    have hc0' : (0 : ℝ) < c0 := hc0
    filter_upwards [Ioo_mem_nhdsGT hc0'] with c hc
    exact lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (hE.quotient_mono hc.1 hc.2.le)) hlt

/-- `E'_∞ = lim_{c→∞} E(c)/c`. -/
theorem tendsto_quotient_atTop (hE : IsEnergyDensity E) :
    Tendsto (fun c : ℝ => ((E c / c : ℝ) : EReal)) atTop (𝓝 (slopeInf E)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨⟨c0, hc0⟩, hlt⟩ := lt_iSup_iff.1 ha
    have hc0' : (0 : ℝ) < c0 := hc0
    filter_upwards [eventually_ge_atTop c0] with c hc
    exact lt_of_lt_of_le hlt (EReal.coe_le_coe_iff.2 (hE.quotient_mono hc0' hc))
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    exact lt_of_le_of_lt (quotient_le_slopeInf E hc) ha

/-- **`prelim:eq-Ebounds`** for an energy density: `e₀ c ≤ E c ≤ E'_∞ c`, `c ≥ 0`. -/
theorem prelim_eq_Ebounds (hE : IsEnergyDensity E) {c : ℝ} (hc : 0 ≤ c) :
    slopeZero E * (c : EReal) ≤ (E c : EReal) ∧ (E c : EReal) ≤ slopeInf E * (c : EReal) :=
  ⟨prelim_eq_Ebounds_lower hE.map_zero hc, prelim_eq_Ebounds_upper hE.map_zero hc⟩

end IsEnergyDensity

end Slopes

/-! ### The auxiliary function `N` and the LMS condition -/

theorem convex_positiveQuadrant : Convex ℝ positiveQuadrant :=
  (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))

/-- **Remark `prelim:normalisation`**: `N_{λ,E} = N_{0, E - λc/2}` on `(0,∞)²`. -/
theorem prelim_normalisation_N (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) {z : ℝ × ℝ}
    (hz : z ∈ positiveQuadrant) :
    Nfun d lam E z = Nfun d 0 (fun c : ℝ => E c - lam / 2 * c) z := by
  have hρ : 0 < z.1 := hz.1
  have hγ : 0 < z.2 := hz.2
  have h1 : z.1 ^ d ≠ 0 := pow_ne_zero d hρ.ne'
  have h2 : z.2 ^ d ≠ 0 := pow_ne_zero d hγ.ne'
  have key : (z.1 / z.2) ^ d * (z.2 ^ (d + 2) / z.1 ^ d) = z.2 ^ 2 := by
    rw [div_pow, pow_add]
    field_simp
  simp only [Nfun]
  linear_combination (lam / 2) * key

/-- The LMS condition only depends on the values of `N` on `(0,∞)²`. -/
theorem LMSCondition.congr {d : ℕ} {lam lam' : ℝ} {E E' : ℝ → ℝ}
    (h : LMSCondition d lam E)
    (hN : ∀ z ∈ positiveQuadrant, Nfun d lam E z = Nfun d lam' E' z) :
    LMSCondition d lam' E' := by
  refine ⟨h.1.congr hN, fun γ hγ ρ hρ σ hσ hρσ => ?_⟩
  have key := h.2 γ hγ hρ hσ hρσ
  show ((d : ℝ) - 1) * Nfun d lam' E' (σ, γ) ≤ ((d : ℝ) - 1) * Nfun d lam' E' (ρ, γ)
  rw [← hN (ρ, γ) (Set.mk_mem_prod hρ hγ), ← hN (σ, γ) (Set.mk_mem_prod hσ hγ)]
  exact key

/-- **Remark `prelim:normalisation`** at the level of the condition: `E` satisfies the LMS
condition with constant `λ` iff `E - λc/2` satisfies it with constant `0`. -/
theorem prelim_normalisation (d : ℕ) (lam : ℝ) (E : ℝ → ℝ) :
    LMSCondition d lam E ↔ LMSCondition d 0 (fun c : ℝ => E c - lam / 2 * c) :=
  ⟨fun h => h.congr (fun _ hz => prelim_normalisation_N d lam E hz),
    fun h => h.congr (fun _ hz => (prelim_normalisation_N d lam E hz).symm)⟩


end EVIPaper.Sec2
