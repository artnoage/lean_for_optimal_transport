module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.OneFunction
public import EVIPaper.Sec4.Slopes
public import EVIPaper.Sec4.Mixture
public import Mathlib.Tactic
public import EVIPaper.Sec4.HighDimension.Duality

/-! Free boundary, endpoint slopes, representation by extreme densities and smooth duality.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec4.HighDimension

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec4


/-- Free-boundary threshold `x_d = ((d + 2) / d) * ((d + 2) / 2)^(2 / d)`. -/
def xd (d : ℕ) : ℝ :=
  ((d : ℝ) + 2) / (d : ℝ) * (((d : ℝ) + 2) / 2) ^ (2 / (d : ℝ))

/-- Optimal weight `w_d = 2 / (d + 2)`. -/
def wd (d : ℕ) : ℝ := 2 / ((d : ℝ) + 2)

/-! ### Elementary helper lemmas -/

/-- The free-boundary threshold is positive in dimension at least three. -/
theorem xd_pos {d : ℕ} (hd : 3 ≤ d) : 0 < xd d := by
  have hd0 : (0 : ℝ) < d := by positivity
  unfold xd
  positivity

private lemma wd_mem_Ioo {d : ℕ} (hd : 3 ≤ d) : wd d ∈ Ioo (0 : ℝ) 1 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold wd
  exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

private lemma energyPsiD_nonneg {d : ℕ} (hd : 3 ≤ d) (c : ℝ) : 0 ≤ energyPsiD d c := by
  unfold energyPsiD
  split_ifs with hc
  · exact le_rfl
  · push Not at hc
    exact mul_nonneg (Real.rpow_nonneg hc.le _) (psiD_nonneg hd _)

private lemma energyPsiD_le_quarter {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : 0 ≤ c) :
    energyPsiD d c ≤ c / 4 := by
  have hd0 : (0 : ℝ) < d := by positivity
  rcases hc.eq_or_lt with rfl | hc'
  · simp [energyPsiD]
  · simp only [energyPsiD, not_le.2 hc', ↓reduceIte]
    have hp := psiD_le_quarter d (Real.rpow_nonneg hc'.le (1 / (d : ℝ)))
    calc c ^ (((d : ℝ) - 1) / d) * psiD d (c ^ (1 / (d : ℝ)))
        ≤ c ^ (((d : ℝ) - 1) / d) * (c ^ (1 / (d : ℝ)) / 4) := by gcongr
      _ = (c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ))) / 4 := by ring
      _ = c / 4 := by
          rw [← Real.rpow_add hc',
            show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp [hd0.ne']; ring, Real.rpow_one]

private lemma energyPsiD_div_eq_psiD {d : ℕ} (_hd : 3 ≤ d) {c : ℝ} (hc : 0 < c) :
    energyPsiD d c / c = psiD d (c ^ (1 / (d : ℝ))) / c ^ (1 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  simp only [energyPsiD, not_le.2 hc, ↓reduceIte]
  have hmul : c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ)) = c := by
    rw [← Real.rpow_add hc, show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp [hd0.ne']; ring,
      Real.rpow_one]
  have h1 : c ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have h2 : c ^ (((d : ℝ) - 1) / d) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  rw [div_eq_div_iff hc.ne' h1]
  calc c ^ (((d : ℝ) - 1) / d) * psiD d (c ^ (1 / (d : ℝ))) * c ^ (1 / (d : ℝ))
      = psiD d (c ^ (1 / (d : ℝ))) * (c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ))) := by ring
    _ = psiD d (c ^ (1 / (d : ℝ))) * c := by rw [hmul]

/-! ### Part 1: Theorem B.4(a) items 1–4 — Threshold, slopes, optimal HK constant, 3-piece `h_{E_{Ψ_d}}` -/

/-- Exact AM-GM inequality giving `xd d * (w - w²) ≤ w^(1 - 2/d)` on `(0, 1)`. -/
theorem xd_mul_quad_le {d : ℕ} (hd : 3 ≤ d) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    xd d * (w - w ^ 2) ≤ w ^ (1 - 2 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  set α : ℝ := 2 / ((d : ℝ) + 2)
  set β : ℝ := (d : ℝ) / ((d : ℝ) + 2)
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
    (show 0 ≤ w / α by positivity) (show 0 ≤ (1 - w) / β by positivity) hαβ
  have hrhs : α * (w / α) + β * ((1 - w) / β) = 1 := by
    rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne']; ring
  rw [hrhs] at hgm
  rw [Real.div_rpow hw0.le hα.le, Real.div_rpow (sub_pos.2 hw1).le hβ.le] at hgm
  have hprod : w ^ α * (1 - w) ^ β ≤ α ^ α * β ^ β := by
    have hmul := mul_le_mul_of_nonneg_right hgm (mul_nonneg (Real.rpow_pos_of_pos hα α).le
      (Real.rpow_pos_of_pos hβ β).le)
    have hlhs : w ^ α / α ^ α * ((1 - w) ^ β / β ^ β) * (α ^ α * β ^ β) =
        w ^ α * (1 - w) ^ β := by
      field_simp [(Real.rpow_pos_of_pos hα α).ne', (Real.rpow_pos_of_pos hβ β).ne']
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) hprod (show 0 ≤ 1 / β by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (sub_pos.2 hw1).le _),
    Real.mul_rpow (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le _),
    ← Real.rpow_mul hw0.le, ← Real.rpow_mul (sub_pos.2 hw1).le,
    ← Real.rpow_mul hα.le, ← Real.rpow_mul hβ.le] at hpow
  have e1 : α * (1 / β) = 2 / (d : ℝ) := by simp only [α, β]; field_simp
  have e2 : β * (1 / β) = 1 := by field_simp [hβ.ne']
  rw [e1, e2, Real.rpow_one, Real.rpow_one] at hpow
  have hxd_inv : α ^ (2 / (d : ℝ)) * β = (xd d)⁻¹ := by
    unfold xd
    simp only [α, β]
    rw [mul_inv, Real.div_rpow (by norm_num) hd2.le, Real.div_rpow hd2.le (by norm_num)]
    field_simp [(Real.rpow_pos_of_pos hd2 _).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
  rw [hxd_inv] at hpow
  have hmul_w := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hw0.le (1 - 2 / (d : ℝ)))
  have hw_comb : w ^ (2 / (d : ℝ)) * (1 - w) * w ^ (1 - 2 / (d : ℝ)) = w - w ^ 2 := by
    have : w ^ (2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ)) = w := by
      rw [← Real.rpow_add hw0, show 2 / (d : ℝ) + (1 - 2 / (d : ℝ)) = 1 by ring, Real.rpow_one]
    calc w ^ (2 / (d : ℝ)) * (1 - w) * w ^ (1 - 2 / (d : ℝ))
        = (w ^ (2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ))) * (1 - w) := by ring
      _ = w * (1 - w) := by rw [this]
      _ = w - w ^ 2 := by ring
  rw [hw_comb] at hmul_w
  have hmul_x := mul_le_mul_of_nonneg_left hmul_w (xd_pos hd).le
  have hcancel : xd d * ((xd d)⁻¹ * w ^ (1 - 2 / (d : ℝ))) = w ^ (1 - 2 / (d : ℝ)) := by
    field_simp [(xd_pos hd).ne']
  linarith

/-- Exact equality at `w_d = 2 / (d + 2)`. -/
theorem xd_mul_quad_wd {d : ℕ} (hd : 3 ≤ d) :
    xd d * (wd d - wd d ^ 2) = wd d ^ (1 - 2 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hw0 : 0 < 2 / ((d : ℝ) + 2) := by positivity
  unfold xd wd
  have hquad : 2 / ((d : ℝ) + 2) - (2 / ((d : ℝ) + 2)) ^ 2 = 2 * (d : ℝ) / ((d : ℝ) + 2) ^ 2 := by
    field_simp; ring
  rw [hquad]
  have hrpow : (2 / ((d : ℝ) + 2)) ^ (1 - 2 / (d : ℝ)) =
      (2 / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / 2) ^ (2 / (d : ℝ)) := by
    rw [Real.rpow_sub hw0, Real.rpow_one, Real.div_rpow (by norm_num) hd2.le,
      Real.div_rpow hd2.le (by norm_num)]
    field_simp [(Real.rpow_pos_of_pos hd2 _).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne']
  rw [hrpow]
  field_simp [hd0.ne', hd2.ne']

/-- **Theorem B.4(a), item 1:** `Ψ_d(x) = 0` on `[0, x_d]` and `E_{Ψ_d}(c) = 0` on `[0, x_d^d]`. -/
theorem psiD_eq_zero_of_le {d : ℕ} (hd : 3 ≤ d) {x : ℝ} (hx : x ≤ xd d) :
    psiD d x = 0 := by
  apply le_antisymm _ (psiD_nonneg hd x)
  refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
  have hq : 0 ≤ w - w ^ 2 := by nlinarith
  have h1 : x * (w - w ^ 2) ≤ xd d * (w - w ^ 2) := mul_le_mul_of_nonneg_right hx hq
  linarith [xd_mul_quad_le hd hw0 hw1]

theorem energyPsiD_eq_zero_of_le {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : c ≤ xd d ^ d) :
    energyPsiD d c = 0 := by
  unfold energyPsiD
  split_ifs with hc0
  · rfl
  · push Not at hc0
    have hroot : c ^ (1 / (d : ℝ)) ≤ xd d := by
      have hd0 : (0 : ℝ) < d := by positivity
      have h1 := Real.rpow_le_rpow hc0.le hc (show 0 ≤ 1 / (d : ℝ) by positivity)
      rw [← Real.rpow_natCast (xd d) d, ← Real.rpow_mul (xd_pos hd).le,
        mul_one_div_cancel hd0.ne', Real.rpow_one] at h1
      exact h1
    rw [psiD_eq_zero_of_le hd hroot, mul_zero]

/-- **Theorem B.4(a), item 2 (slopes):** `slopeZero (energyPsiD d) = 0` and
`slopeInf (energyPsiD d) = 1/4`. -/
theorem slopeZero_energyPsiD {d : ℕ} (hd : 3 ≤ d) :
    slopeZero (energyPsiD d) = 0 := by
  apply le_antisymm
  · have hc_pos : 0 < xd d ^ d := pow_pos (xd_pos hd) d
    have h := slopeZero_le_quotient (energyPsiD d) hc_pos
    rw [energyPsiD_eq_zero_of_le hd le_rfl, zero_div] at h
    exact h
  · exact coe_le_slopeZero_iff.2 fun c hc => by
      simpa using energyPsiD_nonneg hd c

theorem slopeInf_energyPsiD {d : ℕ} (hd : 3 ≤ d) :
    slopeInf (energyPsiD d) = ((1 / 4 : ℝ) : EReal) := by
  have hd0 : (0 : ℝ) < d := by positivity
  apply le_antisymm
  · exact slopeInf_le_coe_iff.2 fun c hc => by
      have := energyPsiD_le_quarter hd hc.le
      linarith
  · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 1 / 4 := EReal.coe_lt_coe_iff.1 ha
      set δ : ℝ := 1 / 4 - r with hδ_def
      have hδ : 0 < δ := by linarith
      set s : ℝ := ((1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) / δ) + 1
      have hs : 0 < s := by positivity
      have hc : 0 < s ^ d := pow_pos hs d
      have hroot : (s ^ d) ^ (1 / (d : ℝ)) = s := by
        rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs.le,
          mul_one_div_cancel hd0.ne', Real.rpow_one]
      have hpsi : s * (1 / 4 : ℝ) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ psiD d s := by
        have hmem := le_csSup (psiD_bddAbove d s)
          ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
        change s * (1 / 2 - (1 / 2) ^ 2) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ psiD d s at hmem
        linarith
      have hquot : r ≤ energyPsiD d (s ^ d) / (s ^ d) := by
        rw [energyPsiD_div_eq_psiD hd hc, hroot, le_div_iff₀ hs]
        have hlt : (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) < s * δ := by
          have h1 : (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) / δ < s := by simp only [s]; linarith
          exact (div_lt_iff₀ hδ).1 h1
        rw [hδ_def] at hlt
        linarith
      exact (EReal.coe_le_coe_iff.2 hquot).trans (quotient_le_slopeInf (energyPsiD d) hc)

/-- **Theorem B.4(a), item 4 (optimal HK constant):** `energyPsiD d` satisfies `LMSCondition d lam`
if and only if `lam ≤ 0`. -/
theorem lmsCondition_energyPsiD_iff {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) :
    LMSCondition d lam (energyPsiD d) ↔ lam ≤ 0 := by
  have h0 : LMSCondition d 0 (energyPsiD d) := (energyPsiD_lms_zero hd).2
  constructor
  · intro hlam
    have hge := energy_ge_half_lam_ge_three hd hlam.1 (pow_pos (xd_pos hd) d)
    rw [energyPsiD_eq_zero_of_le hd le_rfl] at hge
    have hpos : 0 < xd d ^ d := pow_pos (xd_pos hd) d
    nlinarith
  · intro hlam
    have hN : ∀ z : ℝ × ℝ, Nfun d lam (energyPsiD d) z =
        Nfun d 0 (energyPsiD d) z + (-lam / 2) * z.2 ^ 2 := fun z => by
      simp only [Nfun]; ring
    refine ⟨?_, ?_⟩
    · have hquad : ConvexOn ℝ positiveQuadrant (fun z : ℝ × ℝ => (-lam / 2) * z.2 ^ 2) := by
        refine ⟨convex_positiveQuadrant, fun p _ q _ a b ha hb hab => ?_⟩
        simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hsq : (a * p.2 + b * q.2) ^ 2 ≤ a * p.2 ^ 2 + b * q.2 ^ 2 := by
          have h1 : a * p.2 ^ 2 + b * q.2 ^ 2 - (a * p.2 + b * q.2) ^ 2 =
              a * b * (p.2 - q.2) ^ 2 := by
            linear_combination (a * p.2 ^ 2 + b * q.2 ^ 2) * hab.symm
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.2 - q.2))]
        have hnn : 0 ≤ -lam / 2 := by linarith
        nlinarith
      exact (h0.1.add hquad).congr fun z _ => (hN z).symm
    · intro γ hγ ρ hρ σ hσ hρσ
      change ((d : ℝ) - 1) * Nfun d lam (energyPsiD d) (σ, γ) ≤
        ((d : ℝ) - 1) * Nfun d lam (energyPsiD d) (ρ, γ)
      rw [hN, hN]
      have hstep := h0.2 γ hγ hρ hσ hρσ
      linarith

/-- Helper for the middle branch `2 < Y ≤ (d+2)/2` of `dualProfile_energyPsiD`:
at `w = 1 / Y ∈ [w_d, 1/2)` and `s = (1 - 2/d) w^(-2/d) / (1 - 2w)`, `Ψ_d(s) = s(w - w²) - w^(1 - 2/d)`. -/
private lemma psiD_eq_at_crit {d : ℕ} (hd : 3 ≤ d) {w : ℝ}
    (hw_lo : wd d ≤ w) (hw_hi : w < 1 / 2) :
    let s : ℝ := (1 - 2 / (d : ℝ)) * w ^ (-(2 / (d : ℝ))) / (1 - 2 * w)
    0 < s ∧ psiD d s = s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)) := by
  intro s
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hp : (0 : ℝ) < 1 - 2 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
  have hw0 : 0 < w := lt_of_lt_of_le (wd_mem_Ioo hd).1 hw_lo
  have h12w : 0 < 1 - 2 * w := by linarith
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  refine ⟨hs_pos, le_antisymm ?_ (le_csSup (psiD_bddAbove d s) ⟨w, ⟨hw0, by linarith⟩, rfl⟩)⟩
  let g : ℝ → ℝ := fun v => s * (v - v ^ 2) - v ^ (1 - 2 / (d : ℝ))
  let h : ℝ → ℝ := fun v => (v / w) ^ (2 / (d : ℝ)) * (1 - 2 * v) - (1 - 2 * w)
  have hg_val_nn : 0 ≤ g w := by
    have hpow : w ^ (-(2 / (d : ℝ))) * w = w ^ (1 - 2 / (d : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one w]
      rw [← Real.rpow_add hw0]; congr 1; ring
    have heq : g w = w ^ (1 - 2 / (d : ℝ)) * (((d : ℝ) + 2) * w - 2) / ((d : ℝ) * (1 - 2 * w)) := by
      dsimp only [g, s]
      have h1 : (1 - 2 / (d : ℝ)) * w ^ (-(2 / (d : ℝ))) / (1 - 2 * w) * (w - w ^ 2) =
          (1 - 2 / (d : ℝ)) * (w ^ (-(2 / (d : ℝ))) * w) * (1 - w) / (1 - 2 * w) := by ring
      rw [h1, hpow]
      field_simp [hd0.ne', h12w.ne']
      ring
    rw [heq]
    have hnum : 0 ≤ ((d : ℝ) + 2) * w - 2 := by
      have := (div_le_iff₀ (show (0 : ℝ) < (d : ℝ) + 2 by positivity)).1 hw_lo
      linarith
    positivity
  have hg_deriv : ∀ v : ℝ, 0 < v →
      HasDerivAt g ((1 - 2 / (d : ℝ)) * v ^ (-(2 / (d : ℝ))) / (1 - 2 * w) * h v) v := by
    intro v hv
    have h1 : HasDerivAt (fun t : ℝ => s * (t - t ^ 2)) (s * (1 - 2 * v)) v := by
      have ha : HasDerivAt (fun t : ℝ => t - t ^ 2) (1 - 2 * v) v :=
        ((hasDerivAt_id' v).sub (hasDerivAt_pow 2 v)).congr_deriv (by norm_num)
      exact ha.const_mul s
    have h2 : HasDerivAt (fun t : ℝ => t ^ (1 - 2 / (d : ℝ)))
        ((1 - 2 / (d : ℝ)) * v ^ (-(2 / (d : ℝ)))) v := by
      have hr := (hasDerivAt_id' v).rpow_const (p := 1 - 2 / (d : ℝ)) (Or.inl hv.ne')
      refine hr.congr_deriv ?_
      have : 1 - 2 / (d : ℝ) - 1 = -(2 / (d : ℝ)) := by ring
      rw [this]; ring
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [s, h]
    rw [Real.div_rpow hv.le hw0.le, Real.rpow_neg hv.le, Real.rpow_neg hw0.le]
    field_simp [(Real.rpow_pos_of_pos hv _).ne', (Real.rpow_pos_of_pos hw0 _).ne', h12w.ne']
  have hh_deriv : ∀ v : ℝ, 0 < v →
      HasDerivAt h ((2 / (d : ℝ)) * w ^ (-(2 / (d : ℝ))) * v ^ (2 / (d : ℝ) - 1) *
        (1 - ((d : ℝ) + 2) * v)) v := by
    intro v hv
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 / (d : ℝ))) ((2 / (d : ℝ)) * v ^ (2 / (d : ℝ) - 1)) v := by
      simpa using (hasDerivAt_id' v).rpow_const (p := 2 / (d : ℝ)) (Or.inl hv.ne')
    have h2 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) v := by
      simpa using ((hasDerivAt_id' v).const_mul 2).const_sub 1
    have hprod := ((h1.mul h2).const_mul (w ^ (-(2 / (d : ℝ))))).sub_const (1 - 2 * w)
    have heq_ev : h =ᶠ[𝓝 v] fun t : ℝ =>
        w ^ (-(2 / (d : ℝ))) * (t ^ (2 / (d : ℝ)) * (1 - 2 * t)) - (1 - 2 * w) := by
      filter_upwards [Ioi_mem_nhds hv] with t ht
      dsimp only [h]
      rw [Real.div_rpow (show 0 ≤ t from ht.le) hw0.le, Real.rpow_neg hw0.le, div_eq_mul_inv]
      ring
    refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
    have hv1 : v ^ (2 / (d : ℝ)) = v ^ (2 / (d : ℝ) - 1) * v := by
      rw [← Real.rpow_add_one hv.ne']; congr 1; ring
    rw [hv1]; field_simp [hd0.ne']; ring
  set v1 : ℝ := 1 / ((d : ℝ) + 2)
  have hv1_pos : 0 < v1 := by positivity
  have hv1_lt_w : v1 < w := by
    have : v1 < wd d := by simp only [v1, wd]; exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  have hh_w : h w = 0 := by
    simp only [h, div_self hw0.ne', Real.one_rpow, one_mul, sub_self]
  have hh_inc : MonotoneOn h (Ioc 0 v1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 v1)
      (fun v hv => (hh_deriv v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hh_deriv v (interior_subset hv).1).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Ioc] at hv
    have hv_pos : 0 < v := hv.1
    rw [(hh_deriv v hv_pos).deriv]
    have hfac : 0 ≤ 1 - ((d : ℝ) + 2) * v := by
      have := (lt_div_iff₀ (show (0 : ℝ) < (d : ℝ) + 2 by positivity)).1 hv.2
      linarith
    positivity
  have hh_dec : AntitoneOn h (Ici v1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici v1)
      (fun v hv => (hh_deriv v (lt_of_lt_of_le hv1_pos hv)).continuousAt.continuousWithinAt)
      (fun v hv => (hh_deriv v (lt_of_lt_of_le hv1_pos (interior_subset hv))).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Ici] at hv
    have hv_pos : 0 < v := lt_trans hv1_pos hv
    rw [(hh_deriv v hv_pos).deriv]
    have hfac : 1 - ((d : ℝ) + 2) * v ≤ 0 := by
      have := (div_lt_iff₀ (show (0 : ℝ) < (d : ℝ) + 2 by positivity)).1 hv
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac
  have hg_inc_mid : MonotoneOn g (Icc v1 w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v1 w)
      (fun v hv => (hg_deriv v (lt_of_lt_of_le hv1_pos hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => (hg_deriv v (lt_of_lt_of_le hv1_pos (interior_subset hv).1)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Icc] at hv
    have hv_pos : 0 < v := lt_trans hv1_pos hv.1
    rw [(hg_deriv v hv_pos).deriv]
    have hhv : 0 ≤ h v := by rw [← hh_w]; exact hh_dec hv.1.le hv1_lt_w.le hv.2.le
    exact mul_nonneg (by positivity) hhv
  have hg_dec_hi : AntitoneOn g (Icc w 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc w 1)
      (fun v hv => (hg_deriv v (lt_of_lt_of_le hw0 hv.1)).continuousAt.continuousWithinAt)
      (fun v hv => (hg_deriv v (lt_of_lt_of_le hw0 (interior_subset hv).1)).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Icc] at hv
    have hv_pos : 0 < v := lt_trans hw0 hv.1
    rw [(hg_deriv v hv_pos).deriv]
    have hhv : h v ≤ 0 := by rw [← hh_w]; exact hh_dec hv1_lt_w.le (hv1_lt_w.le.trans hv.1.le) hv.1.le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hhv
  have hg_cont0 : ContinuousOn g (Icc 0 v1) := by
    intro v _
    exact (((continuous_const.mul (continuous_id.sub (continuous_pow 2))).sub
      (Real.continuous_rpow_const hp.le)).continuousAt).continuousWithinAt
  have hg_zero : g 0 = 0 := by simp [g, Real.zero_rpow hp.ne']
  refine csSup_le ⟨_, w, ⟨hw0, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
  change g v ≤ g w
  rcases le_or_gt v v1 with hv_lo | hv_mid
  · rcases le_or_gt (h v) 0 with hhv | hhv
    · have hdec : AntitoneOn g (Icc 0 v) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 v)
          (hg_cont0.mono (Icc_subset_Icc_right hv_lo))
          (fun t ht => (hg_deriv t (by rw [interior_Icc] at ht; exact ht.1)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := ht.1
        rw [(hg_deriv t ht_pos).deriv]
        have hht : h t ≤ 0 := (hh_inc ⟨ht_pos, ht.2.le.trans hv_lo⟩ ⟨hv0, hv_lo⟩ ht.2.le).trans hhv
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hht
      exact (hdec ⟨le_rfl, hv0.le⟩ ⟨hv0.le, le_rfl⟩ hv0.le).trans (by rw [hg_zero]; exact hg_val_nn)
    · have hinc : MonotoneOn g (Icc v v1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v v1)
          (fun t ht => (hg_deriv t (lt_of_lt_of_le hv0 ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (lt_of_lt_of_le hv0 (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans hv0 ht.1
        rw [(hg_deriv t ht_pos).deriv]
        have hht : 0 ≤ h t := hhv.le.trans (hh_inc ⟨hv0, hv_lo⟩ ⟨ht_pos, ht.2.le⟩ ht.1.le)
        exact mul_nonneg (by positivity) hht
      exact (hinc ⟨le_rfl, hv_lo⟩ ⟨hv_lo, le_rfl⟩ hv_lo).trans
        (hg_inc_mid ⟨le_rfl, hv1_lt_w.le⟩ ⟨hv1_lt_w.le, le_rfl⟩ hv1_lt_w.le)
  · rcases le_or_gt v w with hvw | hvw
    · exact hg_inc_mid ⟨hv_mid.le, hvw⟩ ⟨hv1_lt_w.le, le_rfl⟩ hvw
    · exact hg_dec_hi ⟨le_rfl, hw_hi.le.trans (by norm_num)⟩ ⟨hvw.le, hv1.le⟩ hvw.le

/-- **Theorem B.4(a), item 3:** Exact 3-piece closed form of the canonical dual profile `h_{E_{Ψ_d}}`. -/
theorem dualProfile_energyPsiD {d : ℕ} (hd : 3 ≤ d) {Y : ℝ} (hY : 0 < Y) :
    dualProfile d (energyPsiD d) Y =
      if Y ≤ 2 then Y ^ 2 / 4
      else if Y ≤ ((d : ℝ) + 2) / 2 then Y - 1
      else (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hneg_exp : 2 / (d : ℝ) - 1 < 0 := by rw [sub_neg, div_lt_one hd0]; linarith
  have hdv_eq : ∀ c : ℝ, 0 < c →
      dualVal d (energyPsiD d) Y c =
        Y ^ 2 * (psiD d (c ^ (1 / (d : ℝ))) / c ^ (1 / (d : ℝ))) +
          Y ^ (1 + 2 / (d : ℝ)) / c ^ (1 / (d : ℝ)) := fun c hc => by
    simp only [dualVal, energyPsiD_div_eq_psiD hd hc, Real.rpow_neg hc.le, div_eq_mul_inv]
  have hne : (dualVal d (energyPsiD d) Y '' Ioi 0).Nonempty := ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
  split_ifs with hY2 hYd
  · -- Branch 1: 0 < Y ≤ 2
    have hlb : ∀ c > 0, Y ^ 2 / 4 ≤ dualVal d (energyPsiD d) Y c := by
      intro c hc
      rw [hdv_eq c hc]
      set s := c ^ (1 / (d : ℝ))
      have hs : 0 < s := Real.rpow_pos_of_pos hc _
      have hpsi : s * (1 / 4 : ℝ) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ psiD d s := by
        have hmem := le_csSup (psiD_bddAbove d s) ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
        change s * (1 / 2 - (1 / 2) ^ 2) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ psiD d s at hmem
        linarith
      have hYpow : Y ^ 2 * (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) ≤ Y ^ (1 + 2 / (d : ℝ)) := by
        have h1 : (2 : ℝ) ^ (2 / (d : ℝ) - 1) ≤ Y ^ (2 / (d : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos hY hY2 hneg_exp.le
        have h2 : (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ)) = (2 : ℝ) ^ (2 / (d : ℝ) - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        rw [h2]
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)
        have hYcomb : Y ^ 2 * Y ^ (2 / (d : ℝ) - 1) = Y ^ (1 + 2 / (d : ℝ)) := by
          rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY]; congr 1; ring
        linarith
      have hdiv : Y ^ 2 * ((s * (1 / 4 : ℝ) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ))) / s) +
          Y ^ (1 + 2 / (d : ℝ)) / s =
          Y ^ 2 / 4 + (Y ^ (1 + 2 / (d : ℝ)) - Y ^ 2 * (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ))) / s := by
        field_simp [hs.ne']; ring
      have hstep : Y ^ 2 * ((s * (1 / 4 : ℝ) - (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ))) / s) ≤
          Y ^ 2 * (psiD d s / s) := by gcongr
      have hrem : 0 ≤ (Y ^ (1 + 2 / (d : ℝ)) - Y ^ 2 * (1 / 2 : ℝ) ^ (1 - 2 / (d : ℝ))) / s :=
        div_nonneg (by linarith) hs.le
      linarith
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set s : ℝ := Y ^ (1 + 2 / (d : ℝ)) / ε + 1
      have hs : 0 < s := by positivity
      have hc : 0 < s ^ d := pow_pos hs d
      have hroot : (s ^ d) ^ (1 / (d : ℝ)) = s := by
        rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs.le, mul_one_div_cancel hd0.ne', Real.rpow_one]
      have hbdd1 : BddBelow (dualVal d (energyPsiD d) Y '' Ioi 0) :=
        ⟨Y ^ 2 / 4, by rintro _ ⟨c, hc', rfl⟩; exact hlb c hc'⟩
      have hle : dualProfile d (energyPsiD d) Y ≤ dualVal d (energyPsiD d) Y (s ^ d) :=
        csInf_le hbdd1 ⟨s ^ d, hc, rfl⟩
      rw [hdv_eq (s ^ d) hc, hroot] at hle
      have hq : psiD d s / s ≤ 1 / 4 := (div_le_iff₀ hs).2 (by linarith [psiD_le_quarter d hs.le])
      have hrem : Y ^ (1 + 2 / (d : ℝ)) / s < ε := by
        rw [div_lt_iff₀ hs]
        have : Y ^ (1 + 2 / (d : ℝ)) / ε < s := by simp only [s]; linarith
        linarith [(div_lt_iff₀ hε).1 this]
      have hmul : Y ^ 2 * (psiD d s / s) ≤ Y ^ 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hq (sq_nonneg Y)
      linarith
    · exact le_csInf hne (by rintro _ ⟨c, hc, rfl⟩; exact hlb c hc)
  · -- Branch 2: 2 < Y ≤ (d + 2) / 2
    push Not at hY2
    set w : ℝ := Y⁻¹
    have hw_lo : wd d ≤ w := by
      simp only [wd, w]
      rw [div_le_iff₀ (show (0 : ℝ) < (d : ℝ) + 2 by positivity), mul_comm, ← div_eq_mul_inv,
        le_div_iff₀ hY]
      linarith
    have hw_hi : w < 1 / 2 := by
      simp only [w]; rw [inv_lt_comm₀ hY (by norm_num)]; linarith
    have hw0 : 0 < w := inv_pos.2 hY
    have hw1 : w < 1 := by linarith
    have hY_cancel : Y ^ 2 * w ^ (1 - 2 / (d : ℝ)) = Y ^ (1 + 2 / (d : ℝ)) := by
      simp only [w]
      rw [Real.inv_rpow hY.le, ← Real.rpow_neg hY.le, ← Real.rpow_natCast Y 2, Nat.cast_ofNat,
        ← Real.rpow_add hY]
      congr 1; ring
    have hY_quad : Y ^ 2 * (w - w ^ 2) = Y - 1 := by simp only [w]; field_simp [hY.ne']
    have hlb : ∀ c > 0, Y - 1 ≤ dualVal d (energyPsiD d) Y c := by
      intro c hc
      rw [hdv_eq c hc]
      set s := c ^ (1 / (d : ℝ))
      have hs : 0 < s := Real.rpow_pos_of_pos hc _
      have hpsi : s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)) ≤ psiD d s :=
        le_csSup (psiD_bddAbove d s) ⟨w, ⟨hw0, hw1⟩, rfl⟩
      have hstep : Y ^ 2 * ((s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) / s) ≤
          Y ^ 2 * (psiD d s / s) := by gcongr
      have heq : Y ^ 2 * ((s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) / s) +
          Y ^ (1 + 2 / (d : ℝ)) / s = Y - 1 := by
        have h1 : Y ^ 2 * ((s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) / s) =
            Y ^ 2 * (w - w ^ 2) - Y ^ 2 * w ^ (1 - 2 / (d : ℝ)) / s := by field_simp [hs.ne']
        rw [h1, hY_quad, hY_cancel]; ring
      linarith
    apply le_antisymm
    · obtain ⟨hs_pos, hpsi_eq⟩ := psiD_eq_at_crit hd hw_lo hw_hi
      set s : ℝ := (1 - 2 / (d : ℝ)) * w ^ (-(2 / (d : ℝ))) / (1 - 2 * w)
      have hc : 0 < s ^ d := pow_pos hs_pos d
      have hroot : (s ^ d) ^ (1 / (d : ℝ)) = s := by
        rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs_pos.le, mul_one_div_cancel hd0.ne', Real.rpow_one]
      have hbdd2 : BddBelow (dualVal d (energyPsiD d) Y '' Ioi 0) :=
        ⟨Y - 1, by rintro _ ⟨c, hc', rfl⟩; exact hlb c hc'⟩
      have hle : dualProfile d (energyPsiD d) Y ≤ dualVal d (energyPsiD d) Y (s ^ d) :=
        csInf_le hbdd2 ⟨s ^ d, hc, rfl⟩
      rw [hdv_eq (s ^ d) hc, hroot, hpsi_eq] at hle
      have heq : Y ^ 2 * ((s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) / s) +
          Y ^ (1 + 2 / (d : ℝ)) / s = Y - 1 := by
        have h1 : Y ^ 2 * ((s * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) / s) =
            Y ^ 2 * (w - w ^ 2) - Y ^ 2 * w ^ (1 - 2 / (d : ℝ)) / s := by field_simp [hs_pos.ne']
        rw [h1, hY_quad, hY_cancel]; ring
      linarith
    · exact le_csInf hne (by rintro _ ⟨c, hc, rfl⟩; exact hlb c hc)
  · -- Branch 3: Y > (d + 2) / 2
    push Not at hYd
    have hlb : ∀ c > 0, (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) ≤ dualVal d (energyPsiD d) Y c := by
      intro c hc
      rw [hdv_eq c hc]
      set s := c ^ (1 / (d : ℝ))
      have hs : 0 < s := Real.rpow_pos_of_pos hc _
      rcases le_or_gt s (xd d) with hs_le | hs_gt
      · have h1 : 0 ≤ Y ^ 2 * (psiD d s / s) :=
          mul_nonneg (sq_nonneg Y) (div_nonneg (psiD_nonneg hd s) hs.le)
        have h2 : (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) ≤ Y ^ (1 + 2 / (d : ℝ)) / s := by
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hY.le _) hs hs_le
        linarith
      · have hpsi : s * (wd d - wd d ^ 2) - wd d ^ (1 - 2 / (d : ℝ)) ≤ psiD d s :=
          le_csSup (psiD_bddAbove d s) ⟨wd d, wd_mem_Ioo hd, rfl⟩
        rw [← xd_mul_quad_wd hd] at hpsi
        have hstep : Y ^ 2 * ((s - xd d) * (wd d - wd d ^ 2) / s) ≤ Y ^ 2 * (psiD d s / s) := by
          have : (s - xd d) * (wd d - wd d ^ 2) = s * (wd d - wd d ^ 2) - xd d * (wd d - wd d ^ 2) := by ring
          rw [this]; gcongr
        have hYcmp : Y ^ (1 + 2 / (d : ℝ)) ≤ Y ^ 2 * wd d ^ (1 - 2 / (d : ℝ)) := by
          have h1 : Y ^ (2 / (d : ℝ) - 1) ≤ (((d : ℝ) + 2) / 2) ^ (2 / (d : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hYd.le hneg_exp.le
          have h2 : wd d ^ (1 - 2 / (d : ℝ)) = (((d : ℝ) + 2) / 2) ^ (2 / (d : ℝ) - 1) := by
            have : wd d = (((d : ℝ) + 2) / 2)⁻¹ := by unfold wd; field_simp
            rw [this, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 1; ring
          rw [h2]
          have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)
          have hYcomb : Y ^ 2 * Y ^ (2 / (d : ℝ) - 1) = Y ^ (1 + 2 / (d : ℝ)) := by
            rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY]; congr 1; ring
          linarith
        have hquad_eq : wd d - wd d ^ 2 = (xd d)⁻¹ * wd d ^ (1 - 2 / (d : ℝ)) := by
          rw [← xd_mul_quad_wd hd]; field_simp [(xd_pos hd).ne']
        have hbrack : 0 ≤ Y ^ 2 * (wd d - wd d ^ 2) - (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) := by
          rw [hquad_eq]
          have := mul_le_mul_of_nonneg_left hYcmp (inv_nonneg.2 (xd_pos hd).le)
          linarith
        have hid : Y ^ 2 * ((s - xd d) * (wd d - wd d ^ 2) / s) + Y ^ (1 + 2 / (d : ℝ)) / s =
            (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) +
              ((s - xd d) / s) * (Y ^ 2 * (wd d - wd d ^ 2) - (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ))) := by
          field_simp [hs.ne', (xd_pos hd).ne']; ring
        have hrem : 0 ≤ ((s - xd d) / s) * (Y ^ 2 * (wd d - wd d ^ 2) - (xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ))) :=
          mul_nonneg (div_nonneg (by linarith) hs.le) hbrack
        linarith
    apply le_antisymm
    · have hc : 0 < xd d ^ d := pow_pos (xd_pos hd) d
      have hroot : (xd d ^ d) ^ (1 / (d : ℝ)) = xd d := by
        rw [← Real.rpow_natCast (xd d) d, ← Real.rpow_mul (xd_pos hd).le,
          mul_one_div_cancel hd0.ne', Real.rpow_one]
      have hbdd3 : BddBelow (dualVal d (energyPsiD d) Y '' Ioi 0) :=
        ⟨(xd d)⁻¹ * Y ^ (1 + 2 / (d : ℝ)), by rintro _ ⟨c, hc', rfl⟩; exact hlb c hc'⟩
      have hle : dualProfile d (energyPsiD d) Y ≤ dualVal d (energyPsiD d) Y (xd d ^ d) :=
        csInf_le hbdd3 ⟨xd d ^ d, hc, rfl⟩
      rw [hdv_eq (xd d ^ d) hc, hroot, psiD_eq_zero_of_le hd le_rfl] at hle
      simpa [div_eq_mul_inv, mul_comm] using hle
    · exact le_csInf hne (by rintro _ ⟨c, hc, rfl⟩; exact hlb c hc)

/-! ### Part 2: Theorem B.4(b) — Complete Dual-Profile Parametrization & Slope Readouts -/

private lemma dualProfile_div_sq_eq {d : ℕ} (E : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    dualProfile d E Y / Y ^ 2 =
      sInf ((fun c : ℝ => E c / c + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) '' Ioi 0) := by
  have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hY
  have hset : (fun v => (Y ^ 2)⁻¹ * v) '' (dualVal d E Y '' Ioi 0) =
      (fun c : ℝ => E c / c + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) '' Ioi 0 := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      refine ⟨c, hc, ?_⟩
      simp only [dualVal]
      have hpow : (Y ^ 2)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) = Y ^ (2 / (d : ℝ) - 1) := by
        rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_neg hY.le, ← Real.rpow_add hY]
        congr 1; ring
      rw [mul_add, inv_mul_cancel_left₀ hY2.ne', ← mul_assoc, hpow]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨dualVal d E Y c, ⟨c, hc, rfl⟩, ?_⟩
      simp only [dualVal]
      have hpow : (Y ^ 2)⁻¹ * Y ^ (1 + 2 / (d : ℝ)) = Y ^ (2 / (d : ℝ) - 1) := by
        rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_neg hY.le, ← Real.rpow_add hY]
        congr 1; ring
      rw [mul_add, inv_mul_cancel_left₀ hY2.ne', ← mul_assoc, hpow]
  rw [div_eq_inv_mul, dualProfile, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (inv_nonneg.2 hY2.le),
    ← Set.image_smul]
  simpa only [smul_eq_mul] using congrArg sInf hset

/-- **Theorem B.4(b) (Antitonicity of `h_E(Y) / Y²` in `d ≥ 3`).** -/
theorem dualProfile_div_sq_antitone {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (hLMS : LMSCondition d lam E) :
    AntitoneOn (fun Y => dualProfile d E Y / Y ^ 2) (Ioi 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hneg : 2 / (d : ℝ) - 1 < 0 := by rw [sub_neg, div_lt_one hd0]; linarith
  intro Y₁ hY₁ Y₂ hY₂ hle
  have hY₁' : 0 < Y₁ := hY₁
  have hY₂' : 0 < Y₂ := hY₂
  dsimp only
  rw [dualProfile_div_sq_eq E hY₁', dualProfile_div_sq_eq E hY₂']
  have hbdd : BddBelow ((fun c : ℝ => E c / c + Y₂ ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) '' Ioi 0) := by
    refine ⟨lam / 2, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hEc := energy_ge_half_lam_ge_three hd hLMS.1 hc
    have h1 : lam / 2 ≤ E c / c := (le_div_iff₀ hc).2 hEc
    have h2 : 0 ≤ Y₂ ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) :=
      mul_nonneg (Real.rpow_nonneg hY₂'.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
    linarith
  refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  have hstep : E c / c + Y₂ ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) ≤
      E c / c + Y₁ ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hY₁' hle hneg.le
    have hcp : 0 ≤ c ^ (-(1 / (d : ℝ))) := Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _
    gcongr
  exact (csInf_le hbdd ⟨c, hc, rfl⟩).trans hstep

/-- Exact bidual identity for `E(c) - (λ/2) c` from `H(Y) = h_E(Y) - (λ/2) Y²`. -/
private lemma bidual_recovery_ge_three {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (_hE : IsEnergyDensity E) (hLMS : LMSCondition d lam E) {c : ℝ} (hc : 0 < c) :
    E c = lam / 2 * c +
      sSup ((fun Y : ℝ => (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c -
        Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hEc_ge : ∀ u > 0, lam / 2 ≤ E u / u := fun u hu =>
    (le_div_iff₀ hu).2 (energy_ge_half_lam_ge_three hd hLMS.1 hu)
  have hbdd_dual : ∀ Y > 0, BddBelow (dualVal d E Y '' Ioi 0) := fun Y hY => by
    refine ⟨lam / 2 * Y ^ 2, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    simp only [dualVal]
    have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * u ^ (-(1 / (d : ℝ))) := by
      exact mul_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg (show (0 : ℝ) < u from hu).le _)
    nlinarith [hEc_ge u hu, sq_nonneg Y]
  -- Upper bound for every Y > 0:
  have hterm_le : ∀ Y > 0,
      (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c -
        Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) ≤ E c - lam / 2 * c := by
    intro Y hY
    have hle : dualProfile d E Y ≤ dualVal d E Y c := csInf_le (hbdd_dual Y hY) ⟨c, hc, rfl⟩
    have hY2 : 0 < Y ^ 2 := sq_pos_of_pos hY
    have h1 : (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 ≤
        E c / c - lam / 2 + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) := by
      rw [div_le_iff₀ hY2]
      simp only [dualVal] at hle
      have hYcomb : Y ^ (2 / (d : ℝ) - 1) * Y ^ 2 = Y ^ (1 + 2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY]; congr 1; ring
      have : (E c / c - lam / 2 + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) * Y ^ 2 =
          Y ^ 2 * (E c / c) + (Y ^ (2 / (d : ℝ) - 1) * Y ^ 2) * c ^ (-(1 / (d : ℝ))) - lam / 2 * Y ^ 2 := by ring
      rw [this, hYcomb]; linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hc.le
    have hcc : c ^ (-(1 / (d : ℝ))) * c = c ^ (((d : ℝ) - 1) / d) := by
      conv_lhs => arg 2; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc]; congr 1; field_simp [hd0.ne']; ring
    have : (E c / c - lam / 2 + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) * c =
        E c - lam / 2 * c + Y ^ (2 / (d : ℝ) - 1) * (c ^ (-(1 / (d : ℝ))) * c) := by
      field_simp [hc.ne']
    rw [this, hcc] at hmul
    linarith
  have hbdd_sup : BddAbove ((fun Y : ℝ => (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c -
      Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) :=
    ⟨E c - lam / 2 * c, by rintro _ ⟨Y, hY, rfl⟩; exact hterm_le Y hY⟩
  have hle_eq : E c - lam / 2 * c =
      sSup ((fun Y : ℝ => (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c -
        Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) := by
    apply le_antisymm
    · -- Use subgradient of convex antitone ρ ↦ Nfun d 0 E (ρ, 1) at ρ₀ = c^(-1/d)
      set φ : ℝ → ℝ := fun ρ => Nfun d 0 E (ρ, 1)
      have hconv_φ : ConvexOn ℝ (Ioi 0) φ := by
        have h1 : ConvexOn ℝ (Ioi 0) (fun ρ => Nfun d lam E (ρ, 1)) := by
          refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab => ?_⟩
          have h := hLMS.1.2 (show (ρ₁, (1 : ℝ)) ∈ positiveQuadrant from ⟨hρ₁, mem_Ioi.2 one_pos⟩)
            (show (ρ₂, (1 : ℝ)) ∈ positiveQuadrant from ⟨hρ₂, mem_Ioi.2 one_pos⟩) ha hb hab
          simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_mul, hab] using h
        exact (h1.add (convexOn_const (lam / 2) (convex_Ioi (0 : ℝ)))).congr
          fun ρ _ => by simp [φ, Nfun]
      have hanti_φ : AntitoneOn φ (Ioi 0) := by
        intro ρ₁ hρ₁ ρ₂ hρ₂ hle
        have h := hLMS.2 1 one_pos hρ₁ hρ₂ hle
        simp only [Nfun, one_pow, mul_one] at h
        have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        have hsub : ((d : ℝ) - 1) * (φ ρ₂ - lam / 2) ≤ ((d : ℝ) - 1) * (φ ρ₁ - lam / 2) := by
          simpa [φ, Nfun] using h
        nlinarith
      set ρ₀ : ℝ := c ^ (-(1 / (d : ℝ)))
      have hρ₀ : 0 < ρ₀ := Real.rpow_pos_of_pos hc _
      have hρ₀_pow : ρ₀ ^ d = c⁻¹ := by
        simp only [ρ₀, ← Real.rpow_natCast _ d, ← Real.rpow_mul hc.le]
        rw [show -(1 / (d : ℝ)) * d = -1 by field_simp [hd0.ne'], Real.rpow_neg_one]
      have hφ_val : φ ρ₀ = E c / c := by
        simp only [φ, Nfun, div_one, one_pow, zero_div, zero_mul, sub_zero, hρ₀_pow, one_div, inv_inv]
        rw [div_eq_inv_mul]
      -- Construct a ≤ 0 subgradient of φ at ρ₀
      set S_sec : Set ℝ := (fun ρ => (φ ρ - φ ρ₀) / (ρ - ρ₀)) '' Ioi ρ₀
      have hS_ne : S_sec.Nonempty := ⟨_, ρ₀ + 1, mem_Ioi.2 (by linarith), rfl⟩
      have hleft_right : ∀ ρ₁ > 0, ρ₁ < ρ₀ → ∀ ρ₂ > ρ₀,
          (φ ρ₁ - φ ρ₀) / (ρ₁ - ρ₀) ≤ (φ ρ₂ - φ ρ₀) / (ρ₂ - ρ₀) := fun ρ₁ h1 h10 ρ₂ h02 =>
        hconv_φ.secant_mono hρ₀ h1 (hρ₀.trans h02) h10.ne h02.ne' (h10.trans h02).le
      have hS_bdd : BddBelow S_sec := ⟨(φ (ρ₀ / 2) - φ ρ₀) / (ρ₀ / 2 - ρ₀), by
        rintro _ ⟨ρ₂, h02, rfl⟩; exact hleft_right (ρ₀ / 2) (by linarith) (by linarith) ρ₂ h02⟩
      set a := sInf S_sec
      have ha_nonpos : a ≤ 0 := by
        have hle := csInf_le hS_bdd ⟨ρ₀ + 1, mem_Ioi.2 (by linarith), rfl⟩
        have hnum : φ (ρ₀ + 1) - φ ρ₀ ≤ 0 := sub_nonpos.2 (hanti_φ hρ₀ (mem_Ioi.2 (by linarith)) (by linarith))
        exact hle.trans (div_nonpos_of_nonpos_of_nonneg hnum (by linarith))
      have hsubgrad : ∀ ρ > 0, φ ρ₀ + a * (ρ - ρ₀) ≤ φ ρ := by
        intro ρ hρ
        rcases lt_trichotomy ρ ρ₀ with hlt | rfl | hgt
        · have hle : (φ ρ - φ ρ₀) / (ρ - ρ₀) ≤ a := le_csInf hS_ne
            (by rintro _ ⟨ρ₂, h02, rfl⟩; exact hleft_right ρ hρ hlt ρ₂ h02)
          have hmul := mul_le_mul_of_nonpos_right hle (by linarith : ρ - ρ₀ ≤ 0)
          rw [div_mul_cancel₀ _ (by linarith : ρ - ρ₀ ≠ 0)] at hmul; linarith
        · simp
        · have hle : a ≤ (φ ρ - φ ρ₀) / (ρ - ρ₀) := csInf_le hS_bdd ⟨ρ, hgt, rfl⟩
          have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ ρ - ρ₀)
          rw [div_mul_cancel₀ _ (by linarith : ρ - ρ₀ ≠ 0)] at hmul; linarith
      refine le_of_forall_pos_le_add fun ε hε => ?_
      -- Pick t > 0 with t = -a if a < 0, or t = ε / (c * ρ₀) if a = 0
      set t : ℝ := if a < 0 then -a else ε / (c * ρ₀)
      have ht : 0 < t := by
        by_cases ha : a < 0
        · simp only [t, ha, ↓reduceIte]; linarith
        · simp only [t, ha, ↓reduceIte]; positivity
      set Y : ℝ := t ^ (-((d : ℝ) / ((d : ℝ) - 2)))
      have hY : 0 < Y := Real.rpow_pos_of_pos ht _
      have hYpow : Y ^ (2 / (d : ℝ) - 1) = t := by
        simp only [Y, ← Real.rpow_mul ht.le]
        rw [show -((d : ℝ) / ((d : ℝ) - 2)) * (2 / (d : ℝ) - 1) = 1 by field_simp [hd0.ne', hd2.ne']; ring,
          Real.rpow_one]
      have hdual_ge : ∀ u > 0, E c / c + t * ρ₀ - ε / c ≤
          E u / u + Y ^ (2 / (d : ℝ) - 1) * u ^ (-(1 / (d : ℝ))) := by
        intro u hu
        rw [hYpow]
        set ρ := u ^ (-(1 / (d : ℝ)))
        have hρ : 0 < ρ := Real.rpow_pos_of_pos hu _
        have hρ_pow : ρ ^ d = u⁻¹ := by
          simp only [ρ, ← Real.rpow_natCast _ d, ← Real.rpow_mul hu.le]
          rw [show -(1 / (d : ℝ)) * d = -1 by field_simp [hd0.ne'], Real.rpow_neg_one]
        have hφρ : φ ρ = E u / u := by
          simp only [φ, Nfun, div_one, one_pow, zero_div, zero_mul, sub_zero, hρ_pow, one_div, inv_inv]
          rw [div_eq_inv_mul]
        have hsg := hsubgrad ρ hρ
        rw [hφ_val, hφρ] at hsg
        by_cases ha : a < 0
        · have ht_eq : t = -a := by simp [t, ha]
          rw [ht_eq]
          have : 0 ≤ ε / c := div_nonneg hε.le hc.le
          have hlin : E c / c + (-a) * ρ₀ = E c / c + a * (ρ - ρ₀) + (-a) * ρ := by ring
          linarith
        · have ha0 : a = 0 := le_antisymm ha_nonpos (not_lt.1 ha)
          have ht_eq : t = ε / (c * ρ₀) := by simp [t, ha]
          rw [ha0, zero_mul, add_zero] at hsg
          have htρ₀ : t * ρ₀ = ε / c := by rw [ht_eq]; field_simp [hc.ne', hρ₀.ne']
          have htu : 0 ≤ t * ρ := mul_nonneg ht.le hρ.le
          linarith
      have hinf_ge : E c / c + t * ρ₀ - ε / c ≤ dualProfile d E Y / Y ^ 2 := by
        rw [dualProfile_div_sq_eq E hY]
        refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hdual_ge u hu
      have hterm_ge : E c - lam / 2 * c - ε ≤
          (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c -
            Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
        have h1 : (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 =
            dualProfile d E Y / Y ^ 2 - lam / 2 := by field_simp [hY.ne']
        rw [h1, hYpow]
        have hmul := mul_le_mul_of_nonneg_right hinf_ge hc.le
        have hcc : ρ₀ * c = c ^ (((d : ℝ) - 1) / d) := by
          simp only [ρ₀]
          conv_lhs => arg 2; rw [← Real.rpow_one c]
          rw [← Real.rpow_add hc]; congr 1; field_simp [hd0.ne']; ring
        have h2 : (E c / c + t * ρ₀ - ε / c) * c = E c + t * (ρ₀ * c) - ε := by
          field_simp [hc.ne']
        rw [h2, hcc] at hmul
        have h3 : (dualProfile d E Y / Y ^ 2 - lam / 2) * c =
            dualProfile d E Y / Y ^ 2 * c - lam / 2 * c := by ring
        linarith
      have hsup_ge := le_csSup hbdd_sup ⟨Y, hY, rfl⟩
      linarith
    · exact csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact hterm_le Y hY)
  linarith

/-- **Theorem B.4(b) (Exact slope readouts from `h_E` in `d ≥ 3`).** -/
theorem slopeZero_eq_dualProfile_lim {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (_hE : IsEnergyDensity E) (hLMS : LMSCondition d lam E) :
    Tendsto (fun Y : ℝ => dualProfile d E Y / Y ^ 2) atTop (𝓝 (slopeZero E).toReal) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hneg : 2 / (d : ℝ) - 1 < 0 := by rw [sub_neg, div_lt_one hd0]; linarith
  have he0_ge : ((lam / 2 : ℝ) : EReal) ≤ slopeZero E :=
    coe_le_slopeZero_iff.2 fun c hc => energy_ge_half_lam_ge_three hd hLMS.1 hc
  have he0_ne_bot : slopeZero E ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe _) he0_ge).ne'
  have he0_coe : (((slopeZero E).toReal : ℝ) : EReal) = slopeZero E :=
    EReal.coe_toReal (slopeZero_lt_top E).ne he0_ne_bot
  set e0 := (slopeZero E).toReal
  have hlb : ∀ Y > 0, e0 ≤ dualProfile d E Y / Y ^ 2 := by
    intro Y hY
    rw [dualProfile_div_sq_eq E hY]
    refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    have hc' : (0 : ℝ) < c := hc
    have h1 : e0 ≤ E c / c := by
      have := slopeZero_le_quotient E hc'
      rw [← he0_coe] at this
      exact EReal.coe_le_coe_iff.1 this
    have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) := by positivity
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    exact lt_of_lt_of_le ha (hlb Y hY)
  · intro b hb
    have hlt : slopeZero E < (b : EReal) := by rw [← he0_coe]; exact EReal.coe_lt_coe_iff.2 hb
    obtain ⟨⟨c0, hc0⟩, hc0_lt⟩ := iInf_lt_iff.1 hlt
    have hc0' : (0 : ℝ) < c0 := hc0
    have hq_lt : E c0 / c0 < b := EReal.coe_lt_coe_iff.1 hc0_lt
    have htend : Tendsto (fun Y : ℝ => E c0 / c0 + Y ^ (2 / (d : ℝ) - 1) * c0 ^ (-(1 / (d : ℝ))))
        atTop (𝓝 (E c0 / c0)) := by
      have h1 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ) - 1)) atTop (𝓝 0) := by
        simpa [neg_sub] using tendsto_rpow_neg_atTop (show 0 < 1 - 2 / (d : ℝ) by linarith)
      simpa using tendsto_const_nhds.add (h1.mul_const (c0 ^ (-(1 / (d : ℝ)))))
    filter_upwards [eventually_gt_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hq_lt)] with Y hY hYlt
    have hbdd : BddBelow ((fun c : ℝ => E c / c + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) '' Ioi 0) :=
      ⟨e0, by
        rintro _ ⟨c, hc, rfl⟩
        have h1 : e0 ≤ E c / c := by
          have := slopeZero_le_quotient E hc
          rw [← he0_coe] at this; exact EReal.coe_le_coe_iff.1 this
        have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
        linarith⟩
    have hle : dualProfile d E Y / Y ^ 2 ≤ E c0 / c0 + Y ^ (2 / (d : ℝ) - 1) * c0 ^ (-(1 / (d : ℝ))) := by
      rw [dualProfile_div_sq_eq E hY]
      exact csInf_le hbdd ⟨c0, hc0', rfl⟩
    exact hle.trans_lt hYlt

theorem slopeInf_eq_dualProfile_lim {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (hE : IsEnergyDensity E) (hLMS : LMSCondition d lam E) :
    Tendsto (fun Y : ℝ => ((dualProfile d E Y / Y ^ 2 : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (slopeInf E)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hanti := dualProfile_div_sq_antitone hd hLMS
  have hub : ∀ Y > 0, ((dualProfile d E Y / Y ^ 2 : ℝ) : EReal) ≤ slopeInf E := by
    intro Y hY
    cases hL : slopeInf E using EReal.rec with
    | top => exact le_top
    | bot => exact absurd hL (bot_lt_slopeInf E).ne'
    | coe L =>
      rw [EReal.coe_le_coe_iff]
      have hEc_le : ∀ c > 0, E c / c ≤ L := fun c hc => by
        have := quotient_le_slopeInf E hc
        rw [hL] at this; exact EReal.coe_le_coe_iff.1 this
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 : Tendsto (fun c : ℝ => c ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by positivity)
      have h2 : Tendsto (fun c : ℝ => Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ)))) atTop (𝓝 0) := by
        simpa using h1.const_mul (Y ^ (2 / (d : ℝ) - 1))
      obtain ⟨c, hc0, hc_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (h2.eventually (gt_mem_nhds hε))).exists
      have hbdd : BddBelow ((fun u : ℝ => E u / u + Y ^ (2 / (d : ℝ) - 1) * u ^ (-(1 / (d : ℝ)))) '' Ioi 0) := by
        refine ⟨lam / 2, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have h1' : lam / 2 ≤ E u / u := (le_div_iff₀ hu).2 (energy_ge_half_lam_ge_three hd hLMS.1 hu)
        have h2' : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * u ^ (-(1 / (d : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg (show (0 : ℝ) < u from hu).le _)
        linarith
      have hle : dualProfile d E Y / Y ^ 2 ≤ E c / c + Y ^ (2 / (d : ℝ) - 1) * c ^ (-(1 / (d : ℝ))) := by
        rw [dualProfile_div_sq_eq E hY]; exact csInf_le hbdd ⟨c, hc0, rfl⟩
      linarith [hEc_le c hc0]
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨⟨c0, hc0⟩, hc0_gt⟩ := lt_iSup_iff.1 ha
    have hc0' : (0 : ℝ) < c0 := hc0
    induction a using EReal.rec with
    | top => exact absurd hc0_gt (not_lt_of_ge le_top)
    | bot =>
      filter_upwards [self_mem_nhdsWithin] with _ _
      exact EReal.bot_lt_coe _
    | coe r =>
      have hr : r < E c0 / c0 := EReal.coe_lt_coe_iff.1 hc0_gt
      have hbid := bidual_recovery_ge_three hd hE hLMS hc0'
      -- From E c0 / c0 = lam/2 + sSup_{Y > 0} ((h_E(Y) - lam/2 Y^2)/Y^2 - Y^(2/d - 1) c0^(-1/d)),
      -- there exists Y0 > 0 with r < dualProfile d E Y0 / Y0 ^ 2!
      have hexY : ∃ Y0 > 0, r < dualProfile d E Y0 / Y0 ^ 2 := by
        by_contra! hall
        have hle_all : ∀ Y > 0,
            (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c0 -
              Y ^ (2 / (d : ℝ) - 1) * c0 ^ (((d : ℝ) - 1) / d) ≤ (r - lam / 2) * c0 := by
          intro Y hY
          have h1 : (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 =
              dualProfile d E Y / Y ^ 2 - lam / 2 := by field_simp [hY.ne']
          rw [h1]
          have hY_le := hall Y hY
          have hneg_t : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c0 ^ (((d : ℝ) - 1) / d) := by positivity
          nlinarith
        have hsup_le : sSup ((fun Y : ℝ => (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 * c0 -
            Y ^ (2 / (d : ℝ) - 1) * c0 ^ (((d : ℝ) - 1) / d)) '' Ioi 0) ≤ (r - lam / 2) * c0 :=
          csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ (by rintro _ ⟨Y, hY, rfl⟩; exact hle_all Y hY)
        have hEc0 : E c0 ≤ r * c0 := by linarith
        have := (div_le_iff₀ hc0').2 hEc0
        linarith
      obtain ⟨Y0, hY0, hY0_gt⟩ := hexY
      filter_upwards [Ioo_mem_nhdsGT hY0] with Y hY
      exact EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le hY0_gt (hanti hY.1 hY0 hY.2.le))
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact lt_of_le_of_lt (hub Y hY) hb

/-- **Theorem B.4(b) (Complete parametrization of `d ≥ 3` `LMSCondition` by convex dual profiles `H`).** -/
theorem lmsCondition_iff_dualProfile_param {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) (E : ℝ → ℝ) :
    (IsEnergyDensity E ∧ LMSCondition d lam E) ↔
      ∃ H : ℝ → ℝ,
        ConvexOn ℝ (Ioi 0) H ∧
        (∀ Y > 0, 0 ≤ H Y) ∧
        Tendsto (fun Y : ℝ => Y ^ (-(1 + 2 / (d : ℝ))) * H Y) (𝓝[>] 0) (𝓝 0) ∧
        BddAbove ((fun Y : ℝ => H Y / Y ^ 2) '' Ici 1) ∧
        E 0 = 0 ∧
        ∀ c > 0, E c = lam / 2 * c +
          sSup ((fun Y : ℝ => H Y / Y ^ 2 * c -
            Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h1m2d : (0 : ℝ) < 1 - 2 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
  have h2dm1 : 2 / (d : ℝ) - 1 < 0 := by linarith
  constructor
  · rintro ⟨hE, hLMS⟩
    refine ⟨fun Y => dualProfile d E Y - lam / 2 * Y ^ 2, ?_, ?_, ?_, ?_, hE.map_zero,
      fun c hc => bidual_recovery_ge_three hd hE hLMS hc⟩
    · -- Convexity of H(Y) = h_E(Y) - (lam/2) Y^2 on (0, ∞) (same 15-line proof as Theorem B.2)
      refine ⟨convex_Ioi 0, fun Y₁ hY₁ Y₂ hY₂ a b ha hb hab => ?_⟩
      have hY₁' : 0 < Y₁ := hY₁
      have hY₂' : 0 < Y₂ := hY₂
      set Y := a * Y₁ + b * Y₂
      have hY : 0 < Y := convex_comb_pos hY₁' hY₂' ha hb hab
      have hset_eq : ∀ y > 0,
          (fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0 =
            (fun v => v - lam / 2 * y ^ 2) '' (dualVal d E y '' Ioi 0) := by
        intro y hy
        ext w; simp only [mem_image]
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          have hρ' : 0 < ρ := hρ
          set c := y ^ (d + 2) / ρ ^ d
          have hc : 0 < c := by positivity
          have ⟨h1, h2⟩ := rpow_rho_c_identities (by omega : d ≠ 0) E hy hρ'
          refine ⟨dualVal d E y c, ⟨c, hc, rfl⟩, ?_⟩
          simp only [Nfun, dualVal]; rw [h1, ← h2]; ring
        · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
          have hc' : 0 < c := hc
          set ρ := y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))
          have hρ : 0 < ρ := by positivity
          have hρpow : y ^ (d + 2) / ρ ^ d = c := by
            have h1 : ρ ^ d = y ^ (d + 2) * c⁻¹ := by
              dsimp only [ρ]
              rw [mul_pow, ← Real.rpow_natCast _ d, ← Real.rpow_natCast _ d,
                ← Real.rpow_mul hy.le, ← Real.rpow_mul hc'.le]
              rw [show (1 + 2 / (d : ℝ)) * d = ((d + 2 : ℕ) : ℝ) by push_cast; field_simp,
                show -(1 / (d : ℝ)) * d = -1 by field_simp, Real.rpow_natCast, Real.rpow_neg_one]
            rw [h1]; have : y ^ (d + 2) ≠ 0 := pow_ne_zero _ hy.ne'; field_simp
          have ⟨h1, h2⟩ := rpow_rho_c_identities (by omega : d ≠ 0) E hy hρ
          rw [hρpow] at h1 h2
          refine ⟨ρ, hρ, ?_⟩
          simp only [Nfun, dualVal, hρpow]; rw [h1, ← h2]; ring
      have hrepr : ∀ y > 0, dualProfile d E y - lam / 2 * y ^ 2 =
          sInf ((fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0) := by
        intro y hy
        have hbdd : BddBelow (dualVal d E y '' Ioi 0) := ⟨lam / 2 * y ^ 2, by
          rintro _ ⟨c, hc, rfl⟩
          have hEc := energy_ge_half_lam_ge_three hd hLMS.1 hc
          have hdiv : lam / 2 ≤ E c / c := (le_div_iff₀ hc).2 hEc
          have hpos : 0 ≤ y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) :=
            mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
          simp only [dualVal]; nlinarith [sq_nonneg y]⟩
        rw [hset_eq y hy, dualProfile]
        apply le_antisymm
        · refine le_csInf ⟨_, _, ⟨1, mem_Ioi.2 one_pos, rfl⟩, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩; exact sub_le_sub_right (csInf_le hbdd hv) _
        · rw [le_sub_iff_add_le]
          refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
          rintro _ ⟨c, hc, rfl⟩
          have hbdd2 : BddBelow ((fun v => v - lam / 2 * y ^ 2) '' (dualVal d E y '' Ioi 0)) := by
            obtain ⟨m, hm⟩ := hbdd
            exact ⟨m - lam / 2 * y ^ 2, by rintro _ ⟨v, hv, rfl⟩; exact sub_le_sub_right (hm hv) _⟩
          have := csInf_le hbdd2 ⟨dualVal d E y c, ⟨c, hc, rfl⟩, rfl⟩
          linarith
      have hbddY : BddBelow ((fun ρ => Nfun d lam E (ρ, Y) + ρ) '' Ioi 0) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨ρ, hρ, rfl⟩
        have hρ' : 0 < ρ := hρ
        dsimp only
        linarith [Nfun_nonneg_of_convexOn_ge_three hd hLMS.1 hρ' hY]
      have hpair : ∀ ρ₁ > 0, ∀ ρ₂ > 0,
          dualProfile d E Y - lam / 2 * Y ^ 2 ≤
            a * (Nfun d lam E (ρ₁, Y₁) + ρ₁) + b * (Nfun d lam E (ρ₂, Y₂) + ρ₂) := by
        intro ρ₁ hρ₁ ρ₂ hρ₂
        rw [hrepr Y hY]
        set ρ := a * ρ₁ + b * ρ₂
        have hρ : 0 < ρ := convex_comb_pos hρ₁ hρ₂ ha hb hab
        calc sInf ((fun r => Nfun d lam E (r, Y) + r) '' Ioi 0)
            ≤ Nfun d lam E (ρ, Y) + ρ := csInf_le hbddY ⟨ρ, hρ, rfl⟩
          _ ≤ a * Nfun d lam E (ρ₁, Y₁) + b * Nfun d lam E (ρ₂, Y₂) + (a * ρ₁ + b * ρ₂) := by
              have h := hLMS.1.2 (show (ρ₁, Y₁) ∈ positiveQuadrant from ⟨hρ₁, hY₁⟩)
                (show (ρ₂, Y₂) ∈ positiveQuadrant from ⟨hρ₂, hY₂⟩) ha hb hab
              simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
              change Nfun d lam E (a * ρ₁ + b * ρ₂, a * Y₁ + b * Y₂) + (a * ρ₁ + b * ρ₂) ≤ _
              linarith
          _ = _ := by ring
      dsimp only; simp only [smul_eq_mul]
      rw [hrepr Y₁ hY₁', hrepr Y₂ hY₂']
      set S₁ := (fun ρ => Nfun d lam E (ρ, Y₁) + ρ) '' Ioi 0
      set S₂ := (fun ρ => Nfun d lam E (ρ, Y₂) + ρ) '' Ioi 0
      have hstep1 : ∀ ρ₂ > 0,
          dualProfile d E Y - lam / 2 * Y ^ 2 - b * (Nfun d lam E (ρ₂, Y₂) + ρ₂) ≤ a * sInf S₁ := by
        intro ρ₂ hρ₂
        rcases ha.eq_or_lt with rfl | ha'
        · simp only [zero_mul]; linarith [hpair 1 one_pos ρ₂ hρ₂]
        · rw [← div_le_iff₀' ha']
          refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
          rintro _ ⟨ρ₁, hρ₁, rfl⟩; rw [div_le_iff₀' ha']; linarith [hpair ρ₁ hρ₁ ρ₂ hρ₂]
      rcases hb.eq_or_lt with rfl | hb'
      · simp only [zero_mul, add_zero]
        have hY_eq : Y = a * Y₁ := by simp only [Y]; ring
        have := hstep1 1 one_pos; simp only [zero_mul, sub_zero] at this; rwa [← hY_eq]
      · have hle2 : (dualProfile d E Y - lam / 2 * Y ^ 2 - a * sInf S₁) / b ≤ sInf S₂ := by
          refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
          rintro _ ⟨ρ₂, hρ₂, rfl⟩; rw [div_le_iff₀ hb']; linarith [hstep1 ρ₂ hρ₂]
        rw [div_le_iff₀ hb'] at hle2; linarith
    · -- Nonnegativity H(Y) ≥ 0
      intro Y hY
      have hge : lam / 2 * Y ^ 2 ≤ dualProfile d E Y := by
        refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
        rintro _ ⟨c, hc, rfl⟩
        have hEc := energy_ge_half_lam_ge_three hd hLMS.1 hc
        have hdiv : lam / 2 ≤ E c / c := (le_div_iff₀ hc).2 hEc
        have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
        simp only [dualVal]; nlinarith [sq_nonneg Y]
      linarith
    · -- Y^{-(1+2/d)} H(Y) → 0 as Y ↓ 0
      have hnn : ∀ Y > 0, 0 ≤ Y ^ (-(1 + 2 / (d : ℝ))) * (dualProfile d E Y - lam / 2 * Y ^ 2) := by
        intro Y hY
        have hge : lam / 2 * Y ^ 2 ≤ dualProfile d E Y := by
          refine le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
          rintro _ ⟨c, hc, rfl⟩
          have hdiv : lam / 2 ≤ E c / c := (le_div_iff₀ hc).2 (energy_ge_half_lam_ge_three hd hLMS.1 hc)
          have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) :=
            mul_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
          simp only [dualVal]; nlinarith [sq_nonneg Y]
        exact mul_nonneg (Real.rpow_nonneg hY.le _) (by linarith)
      rw [Metric.tendsto_nhds]
      intro ε hε
      set c0 : ℝ := (2 / ε) ^ d
      have hc0 : 0 < c0 := by positivity
      have hc0_inv : c0 ^ (-(1 / (d : ℝ))) = ε / 2 := by
        simp only [c0, ← Real.rpow_natCast _ d, ← Real.rpow_mul (show 0 ≤ 2 / ε by positivity)]
        rw [show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp [hd0.ne'], Real.rpow_neg_one, inv_div]
      have hM : 0 ≤ E c0 / c0 - lam / 2 := by
        have := (le_div_iff₀ hc0).2 (energy_ge_half_lam_ge_three hd hLMS.1 hc0); linarith
      have htend : Tendsto (fun Y : ℝ => Y ^ (1 - 2 / (d : ℝ)) * (E c0 / c0 - lam / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h := ((continuousAt_id (x := (0 : ℝ))).rpow_const (p := 1 - 2 / (d : ℝ))
          (Or.inr h1m2d.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [Real.zero_rpow h1m2d.ne'] using h.mul_const (E c0 / c0 - lam / 2)
      filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by linarith))]
        with Y hY hYlt
      have hY' : 0 < Y := hY
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn Y hY')]
      have hbdd : BddBelow (dualVal d E Y '' Ioi 0) := ⟨lam / 2 * Y ^ 2, by
        rintro _ ⟨c, hc, rfl⟩
        have hdiv : lam / 2 ≤ E c / c := (le_div_iff₀ hc).2 (energy_ge_half_lam_ge_three hd hLMS.1 hc)
        have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hY'.le _) (Real.rpow_nonneg (show (0 : ℝ) < c from hc).le _)
        simp only [dualVal]; nlinarith [sq_nonneg Y]⟩
      have hle : dualProfile d E Y ≤ dualVal d E Y c0 := csInf_le hbdd ⟨c0, hc0, rfl⟩
      simp only [dualVal] at hle
      have hmul := mul_le_mul_of_nonneg_left (show dualProfile d E Y - lam / 2 * Y ^ 2 ≤
          Y ^ 2 * (E c0 / c0 - lam / 2) + Y ^ (1 + 2 / (d : ℝ)) * c0 ^ (-(1 / (d : ℝ))) by linarith)
        (Real.rpow_nonneg hY'.le (-(1 + 2 / (d : ℝ))))
      have hp1 : Y ^ (-(1 + 2 / (d : ℝ))) * Y ^ 2 = Y ^ (1 - 2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY']; congr 1; ring
      have hp2 : Y ^ (-(1 + 2 / (d : ℝ))) * Y ^ (1 + 2 / (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hY', neg_add_cancel, Real.rpow_zero]
      have hrhs : Y ^ (-(1 + 2 / (d : ℝ))) * (Y ^ 2 * (E c0 / c0 - lam / 2) +
          Y ^ (1 + 2 / (d : ℝ)) * c0 ^ (-(1 / (d : ℝ)))) =
          Y ^ (1 - 2 / (d : ℝ)) * (E c0 / c0 - lam / 2) + ε / 2 := by
        rw [mul_add, ← mul_assoc, hp1, ← mul_assoc, hp2, one_mul, hc0_inv]
      linarith
    · -- BddAbove of H(Y)/Y^2 on [1, ∞)
      refine ⟨dualProfile d E 1 / 1 ^ 2 - lam / 2, ?_⟩
      rintro _ ⟨Y, hY1, rfl⟩
      have hY : 0 < Y := lt_of_lt_of_le one_pos hY1
      have h1 : (dualProfile d E Y - lam / 2 * Y ^ 2) / Y ^ 2 = dualProfile d E Y / Y ^ 2 - lam / 2 := by
        field_simp [hY.ne']
      dsimp only
      rw [h1]
      linarith [dualProfile_div_sq_antitone hd hLMS (mem_Ioi.2 one_pos) (mem_Ioi.2 hY) hY1]
  · -- Sufficiency: given H, prove IsEnergyDensity E ∧ LMSCondition d lam E
    rintro ⟨H, hH_conv, hH_nn, hH_lim0, ⟨M_hi, hM_hi⟩, hE0, hE_sup⟩
    have hH_cont : ContinuousOn H (Ioi 0) := hH_conv.continuousOn isOpen_Ioi
    -- Step 1: On (0, 1], Y^{-(1+2/d)} H(Y) is bounded above by some K0 ≥ 1
    obtain ⟨δ, hδ_pos, hδ_le1, hδ_bd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ Y ∈ Ioo 0 δ, Y ^ (-(1 + 2 / (d : ℝ))) * H Y ≤ 1 := by
      have hev := hH_lim0.eventually (gt_mem_nhds one_pos)
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun Y hY => ?_⟩
      have hdist : dist Y 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hY.1]
        exact lt_of_lt_of_le hY.2 (min_le_left _ _)
      exact (hball ⟨Metric.mem_ball.2 hdist, hY.1⟩).le
    have hcont_mid : ContinuousOn (fun Y : ℝ => Y ^ (-(1 + 2 / (d : ℝ))) * H Y) (Icc (δ / 2) 1) := by
      refine ContinuousOn.mul ?_ (hH_cont.mono fun Y hY => lt_of_lt_of_le (by linarith) hY.1)
      intro Y hY
      exact (continuousAt_id.rpow_const (Or.inl (show Y ≠ 0 by linarith [hY.1]))).continuousWithinAt
    obtain ⟨M_mid, hM_mid⟩ := (isCompact_Icc.image_of_continuousOn hcont_mid).isBounded.exists_norm_le
    set K0 : ℝ := max 1 (max M_mid 0)
    have hK0_ge1 : 1 ≤ K0 := le_max_left _ _
    have hK0_bd : ∀ Y ∈ Ioc (0 : ℝ) 1, Y ^ (-(1 + 2 / (d : ℝ))) * H Y ≤ K0 := by
      intro Y hY
      by_cases hYδ : Y < δ
      · exact (hδ_bd Y ⟨hY.1, hYδ⟩).trans hK0_ge1
      · push Not at hYδ
        have hmem : Y ∈ Icc (δ / 2) 1 := ⟨by linarith, hY.2⟩
        have hle := hM_mid _ ⟨Y, hmem, rfl⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hY.1.le _) (hH_nn Y hY.1))] at hle
        exact hle.trans ((le_max_left M_mid 0).trans (le_max_right 1 _))
    -- Step 2: Per-c BddAbove and nonnegative supremum for the integrand f c Y
    set M_pos : ℝ := max M_hi 0
    have hM_pos_nn : 0 ≤ M_pos := le_max_right _ _
    have hM_hi' : ∀ Y : ℝ, 1 ≤ Y → H Y / Y ^ 2 ≤ M_pos := fun Y hY =>
      (hM_hi ⟨Y, hY, rfl⟩).trans (le_max_left _ _)
    let f : ℝ → ℝ → ℝ := fun c Y =>
      H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)
    have hf_factor : ∀ c > 0, ∀ Y > 0,
        f c Y = Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) *
          ((Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) - 1) := by
      intro c hc Y hY
      have hp1 : Y ^ (2 / (d : ℝ) - 1) * Y ^ (-(1 + 2 / (d : ℝ))) = (Y ^ 2)⁻¹ := by
        rw [← Real.rpow_add hY, show 2 / (d : ℝ) - 1 + -(1 + 2 / (d : ℝ)) = -2 by ring,
          Real.rpow_neg hY.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hp2 : c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ)) = c := by
        rw [← Real.rpow_add hc, show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp [hd0.ne']; ring,
          Real.rpow_one]
      dsimp only [f]
      calc H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)
          = (Y ^ 2)⁻¹ * H Y * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
            rw [div_eq_inv_mul]
        _ = (Y ^ (2 / (d : ℝ) - 1) * Y ^ (-(1 + 2 / (d : ℝ)))) * H Y *
              (c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ))) -
              Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by rw [hp1, hp2]
        _ = _ := by ring
    have hf_bdd : ∀ c > 0, BddAbove (f c '' Ioi 0) := by
      intro c hc
      have hε : 0 < c ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hc _
      have hev := hH_lim0.eventually (gt_mem_nhds hε)
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      set δc : ℝ := min r 1
      have hδc_pos : 0 < δc := lt_min hr one_pos
      have hcont_c : ContinuousOn (fun Y : ℝ => H Y / Y ^ 2) (Icc (δc / 2) 1) := by
        refine ContinuousOn.div (hH_cont.mono fun Y hY => lt_of_lt_of_le (by linarith) hY.1)
          (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
      obtain ⟨Mc, hMc⟩ := (isCompact_Icc.image_of_continuousOn hcont_c).isBounded.exists_norm_le
      refine ⟨max M_pos (max Mc 0) * c, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩
      have hY' : 0 < Y := hY
      by_cases hY1 : 1 ≤ Y
      · have h1 : H Y / Y ^ 2 * c ≤ M_pos * c := mul_le_mul_of_nonneg_right (hM_hi' Y hY1) hc.le
        have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by positivity
        have h3 : M_pos * c ≤ max M_pos (max Mc 0) * c :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le
        dsimp only [f]; linarith
      · push Not at hY1
        by_cases hYδ : Y < δc
        · have hdist : dist Y 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hY']
            exact lt_of_lt_of_le hYδ (min_le_left _ _)
          have hlt : Y ^ (-(1 + 2 / (d : ℝ))) * H Y < c ^ (-(1 / (d : ℝ))) :=
            hball ⟨Metric.mem_ball.2 hdist, hY'⟩
          have hprod : (Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hc.le (1 / (d : ℝ)))
            rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] at hmul
            exact hmul
          rw [hf_factor c hc Y hY']
          have hle0 : Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) *
              ((Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hnn : 0 ≤ max M_pos (max Mc 0) * c :=
            mul_nonneg (hM_pos_nn.trans (le_max_left _ _)) hc.le
          linarith
        · push Not at hYδ
          have hmem : Y ∈ Icc (δc / 2) 1 := ⟨by linarith, hY1.le⟩
          have hle := hMc _ ⟨Y, hmem, rfl⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hH_nn Y hY') (sq_nonneg Y))] at hle
          have h1 : H Y / Y ^ 2 ≤ max M_pos (max Mc 0) :=
            hle.trans ((le_max_left Mc 0).trans (le_max_right _ _))
          have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by positivity
          have h3 := mul_le_mul_of_nonneg_right h1 hc.le
          dsimp only [f]; linarith
    have hf_sup_nn : ∀ c > 0, 0 ≤ sSup (f c '' Ioi 0) := by
      intro c hc
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ) - 1)) atTop (𝓝 0) := by
        simpa [neg_sub] using tendsto_rpow_neg_atTop h1m2d
      have h2 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) atTop (𝓝 0) := by
        simpa using h1.mul_const (c ^ (((d : ℝ) - 1) / d))
      obtain ⟨Y, hY0, hYlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (h2.eventually (gt_mem_nhds hε))).exists
      have hle := le_csSup (hf_bdd c hc) ⟨Y, hY0, rfl⟩
      have hHpos : 0 ≤ H Y / Y ^ 2 * c := mul_nonneg (div_nonneg (hH_nn Y hY0) (sq_nonneg Y)) hc.le
      dsimp only [f] at hle
      linarith
    -- Step 3: Global representation E c = sSup_{Y > 0} g Y c on Ici 0
    have hp0 : (0 : ℝ) < ((d : ℝ) - 1) / d := div_pos (by linarith) hd0
    have hp1 : ((d : ℝ) - 1) / d < 1 := (div_lt_one hd0).2 (by linarith)
    let g : ℝ → ℝ → ℝ := fun Y c => lam / 2 * c + f c Y
    have hE_all : ∀ c ≥ 0, E c = sSup ((fun Y => g Y c) '' Ioi 0) := by
      intro c hc
      rcases hc.eq_or_lt with rfl | hc'
      · rw [hE0]
        have hset : (fun Y => g Y 0) '' Ioi (0 : ℝ) = {0} := by
          ext x; simp only [mem_image, mem_Ioi, mem_singleton_iff, g, f, mul_zero,
            Real.zero_rpow hp0.ne', sub_self, add_zero]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨1, one_pos, rfl⟩⟩
        rw [hset, csSup_singleton]
      · rw [hE_sup c hc']
        have hne : (f c '' Ioi 0).Nonempty := ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
        have hset : (fun Y => g Y c) '' Ioi 0 = (fun v => lam / 2 * c + v) '' (f c '' Ioi 0) := by
          ext x; simp only [mem_image, g]
          exact ⟨by rintro ⟨Y, hY, rfl⟩; exact ⟨f c Y, ⟨Y, hY, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩; exact ⟨Y, hY, rfl⟩⟩
        rw [hset]
        apply le_antisymm
        · rw [← le_sub_iff_add_le']
          refine csSup_le hne ?_
          intro v hv
          obtain ⟨M, hM⟩ := hf_bdd c hc'
          have hbdd' : BddAbove ((fun v => lam / 2 * c + v) '' (f c '' Ioi 0)) :=
            ⟨lam / 2 * c + M, by rintro _ ⟨w, hw, rfl⟩; linarith [hM hw]⟩
          have := le_csSup hbdd' ⟨v, hv, rfl⟩
          linarith
        · refine csSup_le ⟨_, _, ⟨1, mem_Ioi.2 one_pos, rfl⟩, rfl⟩ ?_
          rintro _ ⟨v, hv, rfl⟩
          linarith [le_csSup (hf_bdd c hc') hv]
    have hg_bdd : ∀ c ≥ 0, BddAbove ((fun Y => g Y c) '' Ioi 0) := by
      intro c hc
      rcases hc.eq_or_lt with rfl | hc'
      · exact ⟨0, by rintro _ ⟨Y, _, rfl⟩; simp [g, f, Real.zero_rpow hp0.ne']⟩
      · obtain ⟨M, hM⟩ := hf_bdd c hc'
        exact ⟨lam / 2 * c + M, by rintro _ ⟨Y, hY, rfl⟩; dsimp only [g]; linarith [hM ⟨Y, hY, rfl⟩]⟩
    have hE_conv : ConvexOn ℝ (Ici 0) E := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      rw [hE_all (a * x + b * y) hxy]
      refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hY' : 0 < Y := hY
      have hgY_conv : ConvexOn ℝ (Ici 0) (g Y) := by
        have h1 : ConvexOn ℝ (Ici 0) (fun c => (lam / 2 + H Y / Y ^ 2) * c) :=
          ⟨convex_Ici 0, fun u _ v _ s t _ _ _ => by simp only [smul_eq_mul]; ring_nf; exact le_rfl⟩
        have h2 : ConvexOn ℝ (Ici 0) (fun c => Y ^ (2 / (d : ℝ) - 1) * -(c ^ (((d : ℝ) - 1) / d))) :=
          ((Real.concaveOn_rpow hp0.le hp1.le).neg).smul (Real.rpow_nonneg hY'.le _)
        exact (h1.add h2).congr fun c _ => by simp only [Pi.add_apply, g, f]; ring
      have hstep := hgY_conv.2 hx hy ha hb hab
      have hx_le : g Y x ≤ E x := by rw [hE_all x hx]; exact le_csSup (hg_bdd x hx) ⟨Y, hY, rfl⟩
      have hy_le : g Y y ≤ E y := by rw [hE_all y hy]; exact le_csSup (hg_bdd y hy) ⟨Y, hY, rfl⟩
      simp only [smul_eq_mul] at hstep
      nlinarith
    -- Step 4: ContinuousWithinAt E (Ici 0) 0 via small-c squeeze
    have hE_cont0 : ContinuousWithinAt E (Ici 0) 0 := by
      have hK0_pos : 0 < K0 := lt_of_lt_of_le one_pos hK0_ge1
      set c_cut : ℝ := K0 ^ (-(d : ℝ))
      have hc_cut : 0 < c_cut := Real.rpow_pos_of_pos hK0_pos _
      have hlo_t : Tendsto (fun c : ℝ => lam / 2 * c) (𝓝[≥] 0) (𝓝 0) := by
        have hc : Continuous (fun c : ℝ => lam / 2 * c) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
      have hhi_t : Tendsto (fun c : ℝ => (lam / 2 + M_pos) * c) (𝓝[≥] 0) (𝓝 0) := by
        have hc : Continuous (fun c : ℝ => (lam / 2 + M_pos) * c) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
      rw [ContinuousWithinAt, hE0]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with c hc
        rcases (show 0 ≤ c from hc).eq_or_lt with rfl | hc'
        · simp [hE0]
        · rw [hE_sup c hc']; linarith [hf_sup_nn c hc']
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hc_cut)] with c hc hclt
        rcases (show 0 ≤ c from hc).eq_or_lt with rfl | hc'
        · simp [hE0]
        · rw [hE_sup c hc']
          have hsup_le : sSup (f c '' Ioi 0) ≤ M_pos * c := by
            refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
            rintro _ ⟨Y, hY, rfl⟩
            have hY' : 0 < Y := hY
            by_cases hY1 : 1 ≤ Y
            · have h1 : H Y / Y ^ 2 * c ≤ M_pos * c := mul_le_mul_of_nonneg_right (hM_hi' Y hY1) hc'.le
              have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by positivity
              dsimp only [f]; linarith
            · push Not at hY1
              have hK := hK0_bd Y ⟨hY', hY1.le⟩
              have hc_pow : c ^ (1 / (d : ℝ)) ≤ K0⁻¹ := by
                have h1 := Real.rpow_le_rpow hc'.le (show c ≤ c_cut from hclt.le)
                  (show 0 ≤ 1 / (d : ℝ) by positivity)
                simp only [c_cut, ← Real.rpow_mul hK0_pos.le] at h1
                rw [show -(d : ℝ) * (1 / (d : ℝ)) = -1 by field_simp [hd0.ne'],
                  Real.rpow_neg_one] at h1
                exact h1
              have hprod : (Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) ≤ 1 := by
                have h1 := mul_le_mul hK hc_pow (Real.rpow_nonneg hc'.le _) hK0_pos.le
                rwa [mul_inv_cancel₀ hK0_pos.ne'] at h1
              rw [hf_factor c hc' Y hY']
              have hle0 : Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) *
                  ((Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) - 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
              linarith [mul_nonneg hM_pos_nn hc'.le]
          linarith
    -- Step 5: LMSCondition d lam E via N_{λ,E}(ρ, γ) = sup_{z > 0} (z^2 H(γ/z) - ρ z^{1 - 2/d})
    have hN_sup : ∀ ρ > 0, ∀ γ > 0,
        Nfun d lam E (ρ, γ) =
          sSup ((fun z : ℝ => z ^ 2 * H (γ / z) - ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) ∧
        BddAbove ((fun z : ℝ => z ^ 2 * H (γ / z) - ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
      intro ρ hρ γ hγ
      set c : ℝ := γ ^ (d + 2) / ρ ^ d
      have hc : 0 < c := by positivity
      have ⟨h1, h2⟩ := rpow_rho_c_identities (by omega : d ≠ 0) E hγ hρ
      have hN_rew : Nfun d lam E (ρ, γ) = γ ^ 2 / c * sSup (f c '' Ioi 0) := by
        simp only [Nfun]
        rw [h1]
        change γ ^ 2 * (E c / c) - lam / 2 * γ ^ 2 = γ ^ 2 / c * sSup (f c '' Ioi 0)
        rw [hE_sup c hc]
        change γ ^ 2 * ((lam / 2 * c + sSup (f c '' Ioi 0)) / c) - lam / 2 * γ ^ 2 =
          γ ^ 2 / c * sSup (f c '' Ioi 0)
        field_simp [hc.ne']; ring
      have hset : (fun z : ℝ => z ^ 2 * H (γ / z) - ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0 =
          (fun v => γ ^ 2 / c * v) '' (f c '' Ioi 0) := by
        ext w; simp only [mem_image]
        have hterm_eq : ∀ z > 0,
            z ^ 2 * H (γ / z) - ρ * z ^ (1 - 2 / (d : ℝ)) = γ ^ 2 / c * f c (γ / z) := by
          intro z hz
          dsimp only [f]
          have hY : 0 < γ / z := div_pos hγ hz
          have h1' : γ ^ 2 / c * (H (γ / z) / (γ / z) ^ 2 * c) = z ^ 2 * H (γ / z) := by
            field_simp [hc.ne', hγ.ne', hz.ne']
          have h2' : γ ^ 2 / c * ((γ / z) ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) =
              ρ * z ^ (1 - 2 / (d : ℝ)) := by
            have hcc : c ^ (((d : ℝ) - 1) / d) / c = c ^ (-(1 / (d : ℝ))) := by
              conv_lhs => arg 2; rw [← Real.rpow_one c]
              rw [← Real.rpow_sub hc]; congr 1; field_simp [hd0.ne']; ring
            have hgz : (γ / z) ^ (2 / (d : ℝ) - 1) = γ ^ (2 / (d : ℝ) - 1) * z ^ (1 - 2 / (d : ℝ)) := by
              rw [Real.div_rpow hγ.le hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le]
              congr 2; ring
            have hgcomb : γ ^ 2 * γ ^ (2 / (d : ℝ) - 1) = γ ^ (1 + 2 / (d : ℝ)) := by
              rw [← Real.rpow_natCast γ 2, Nat.cast_ofNat, ← Real.rpow_add hγ]; congr 1; ring
            calc γ ^ 2 / c * ((γ / z) ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d))
                = (γ ^ 2 * (γ / z) ^ (2 / (d : ℝ) - 1)) * (c ^ (((d : ℝ) - 1) / d) / c) := by ring
              _ = ((γ ^ 2 * γ ^ (2 / (d : ℝ) - 1)) * c ^ (-(1 / (d : ℝ)))) * z ^ (1 - 2 / (d : ℝ)) := by
                  rw [hcc, hgz]; ring
              _ = (γ ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))) * z ^ (1 - 2 / (d : ℝ)) := by
                  rw [hgcomb]
              _ = ρ * z ^ (1 - 2 / (d : ℝ)) := by rw [← h2]
          rw [mul_sub, h1', h2']
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨f c (γ / z), ⟨γ / z, div_pos hγ hz, rfl⟩, (hterm_eq z hz).symm⟩
        · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
          have hz : 0 < γ / Y := div_pos hγ hY
          refine ⟨γ / Y, hz, ?_⟩
          rw [hterm_eq (γ / Y) hz, div_div_cancel₀ hγ.ne']
      have hfac_nn : 0 ≤ γ ^ 2 / c := by positivity
      rw [hset]
      constructor
      · rw [hN_rew, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hfac_nn, ← Set.image_smul]
        rfl
      · obtain ⟨M, hM⟩ := hf_bdd c hc
        exact ⟨γ ^ 2 / c * M, by rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hv) hfac_nn⟩
    refine ⟨⟨hE_conv, hE0, hE_cont0⟩, ⟨?_, ?_⟩⟩
    · refine ⟨convex_positiveQuadrant, fun p hp q hq a b ha hb hab => ?_⟩
      have hρ : 0 < a * p.1 + b * q.1 := convex_comb_pos hp.1 hq.1 ha hb hab
      have hγ : 0 < a * p.2 + b * q.2 := convex_comb_pos hp.2 hq.2 ha hb hab
      change Nfun d lam E (a * p.1 + b * q.1, a * p.2 + b * q.2) ≤
        a * Nfun d lam E p + b * Nfun d lam E q
      rw [(hN_sup (a * p.1 + b * q.1) hρ (a * p.2 + b * q.2) hγ).1]
      refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' : 0 < z := hz
      have hH_comb : H ((a * p.2 + b * q.2) / z) ≤ a * H (p.2 / z) + b * H (q.2 / z) := by
        have harg : (a * p.2 + b * q.2) / z = a * (p.2 / z) + b * (q.2 / z) := by ring
        rw [harg]
        simpa only [smul_eq_mul] using
          hH_conv.2 (div_pos hp.2 hz') (div_pos hq.2 hz') ha hb hab
      have hp_ge : z ^ 2 * H (p.2 / z) - p.1 * z ^ (1 - 2 / (d : ℝ)) ≤ Nfun d lam E p := by
        rw [(hN_sup p.1 hp.1 p.2 hp.2).1]
        exact le_csSup (hN_sup p.1 hp.1 p.2 hp.2).2 ⟨z, hz, rfl⟩
      have hq_ge : z ^ 2 * H (q.2 / z) - q.1 * z ^ (1 - 2 / (d : ℝ)) ≤ Nfun d lam E q := by
        rw [(hN_sup q.1 hq.1 q.2 hq.2).1]
        exact le_csSup (hN_sup q.1 hq.1 q.2 hq.2).2 ⟨z, hz, rfl⟩
      nlinarith [sq_nonneg z]
    · intro γ hγ ρ hρ σ hσ hρσ
      change ((d : ℝ) - 1) * Nfun d lam E (σ, γ) ≤ ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)
      have hstep : Nfun d lam E (σ, γ) ≤ Nfun d lam E (ρ, γ) := by
        rw [(hN_sup σ hσ γ hγ).1, (hN_sup ρ hρ γ hγ).1]
        refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
        rintro _ ⟨z, hz, rfl⟩
        have hzp : 0 ≤ z ^ (1 - 2 / (d : ℝ)) := Real.rpow_nonneg (show 0 < z from hz).le _
        have h1 : z ^ 2 * H (γ / z) - σ * z ^ (1 - 2 / (d : ℝ)) ≤
            z ^ 2 * H (γ / z) - ρ * z ^ (1 - 2 / (d : ℝ)) := by nlinarith
        exact h1.trans (le_csSup (hN_sup ρ hρ γ hγ).2 ⟨z, hz, rfl⟩)
      nlinarith

/-! ### Part 3: Theorem B.4(c) — Universal Extreme-Ray Supremum Representation -/

/-- Exact change-of-variables identity turning a supporting half-line `(a, b)` into a scaled/dilated
atom `α * a_dil * energyPsiD d (c / a_dil)`. -/
private lemma atom_term_eq_line {d : ℕ} (hd : 3 ≤ d) {a b c w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) :
    let α : ℝ := a ^ 2 / b
    let a_dil : ℝ := b ^ 2 / a ^ (d + 2)
    let Y : ℝ := b / (a * w)
    α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) *
        ((c / a_dil) ^ (1 / (d : ℝ)) * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) =
      (a * Y - b) / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
  intro α a_dil Y
  have hd0 : (0 : ℝ) < d := by positivity
  have hα : 0 < α := by positivity
  have ha_dil : 0 < a_dil := by positivity
  have hY : 0 < Y := by positivity
  have hterm1 : α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) *
      ((c / a_dil) ^ (1 / (d : ℝ)) * (w - w ^ 2)) = (a * Y - b) / Y ^ 2 * c := by
    have hpow : (c / a_dil) ^ (((d : ℝ) - 1) / d) * (c / a_dil) ^ (1 / (d : ℝ)) = c / a_dil := by
      rw [← Real.rpow_add (div_pos hc ha_dil),
        show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp [hd0.ne']; ring, Real.rpow_one]
    calc α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) *
            ((c / a_dil) ^ (1 / (d : ℝ)) * (w - w ^ 2))
        = α * a_dil * ((c / a_dil) ^ (((d : ℝ) - 1) / d) * (c / a_dil) ^ (1 / (d : ℝ))) *
            (w - w ^ 2) := by ring
      _ = α * a_dil * (c / a_dil) * (w - w ^ 2) := by rw [hpow]
      _ = (a * Y - b) / Y ^ 2 * c := by
          simp only [α, Y]; field_simp [ha.ne', hb.ne', hw.ne', ha_dil.ne']
  have hterm2 : α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) * w ^ (1 - 2 / (d : ℝ)) =
      Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
    have h1 : α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) =
        α * a_dil ^ (1 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / d) := by
      rw [Real.div_rpow hc.le ha_dil.le]
      have hpow : a_dil / a_dil ^ (((d : ℝ) - 1) / d) = a_dil ^ (1 / (d : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one a_dil]
        rw [← Real.rpow_sub ha_dil]; congr 1; field_simp [hd0.ne']; ring
      calc α * a_dil * (c ^ (((d : ℝ) - 1) / d) / a_dil ^ (((d : ℝ) - 1) / d))
          = α * (a_dil / a_dil ^ (((d : ℝ) - 1) / d)) * c ^ (((d : ℝ) - 1) / d) := by ring
        _ = _ := by rw [hpow]
    have h2 : α * a_dil ^ (1 / (d : ℝ)) = (a / b) ^ (1 - 2 / (d : ℝ)) := by
      simp only [α, a_dil]
      rw [Real.div_rpow (sq_nonneg b) (pow_nonneg ha.le _),
        ← Real.rpow_natCast b 2, ← Real.rpow_natCast a (d + 2),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul ha.le,
        Real.div_rpow ha.le hb.le]
      have ha_comb : a ^ 2 / a ^ (((d + 2 : ℕ) : ℝ) * (1 / (d : ℝ))) = a ^ (1 - 2 / (d : ℝ)) := by
        rw [← Real.rpow_natCast a 2, Nat.cast_ofNat, ← Real.rpow_sub ha]
        congr 1; push_cast; field_simp [hd0.ne']; ring
      have hb_comb : b ^ ((2 : ℕ) * (1 / (d : ℝ))) / b = (b ^ (1 - 2 / (d : ℝ)))⁻¹ := by
        conv_lhs => arg 2; rw [← Real.rpow_one b]
        rw [← Real.rpow_sub hb, ← Real.rpow_neg hb.le]
        congr 1; push_cast; ring
      calc a ^ 2 / b * (b ^ ((2 : ℕ) * (1 / (d : ℝ))) / a ^ (((d + 2 : ℕ) : ℝ) * (1 / (d : ℝ))))
          = (a ^ 2 / a ^ (((d + 2 : ℕ) : ℝ) * (1 / (d : ℝ)))) * (b ^ ((2 : ℕ) * (1 / (d : ℝ))) / b) := by ring
        _ = a ^ (1 - 2 / (d : ℝ)) * (b ^ (1 - 2 / (d : ℝ)))⁻¹ := by rw [ha_comb, hb_comb]
        _ = a ^ (1 - 2 / (d : ℝ)) / b ^ (1 - 2 / (d : ℝ)) := (div_eq_mul_inv _ _).symm
    have h3 : (a / b) ^ (1 - 2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ)) = Y ^ (2 / (d : ℝ) - 1) := by
      rw [← Real.mul_rpow (div_nonneg ha.le hb.le) hw.le]
      have hYinv : a / b * w = Y⁻¹ := by simp only [Y]; field_simp [ha.ne', hb.ne', hw.ne']
      rw [hYinv, Real.inv_rpow hY.le, ← Real.rpow_neg hY.le]
      congr 1; ring
    rw [h1, h2]
    calc (a / b) ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / d) * w ^ (1 - 2 / (d : ℝ))
        = ((a / b) ^ (1 - 2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ))) * c ^ (((d : ℝ) - 1) / d) := by ring
      _ = Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by rw [h3]
  rw [mul_sub, hterm1, hterm2]

/-- Scaling and dilation preserve `IsEnergyDensity` and `LMSCondition d 0` for `energyPsiD d`. -/
private lemma atom_scaled_isEnergyDensity_and_lms {d : ℕ} (hd : 3 ≤ d) {α a : ℝ}
    (hα : 0 < α) (ha : 0 < a) :
    IsEnergyDensity (fun c => α * a * energyPsiD d (c / a)) ∧
    LMSCondition d 0 (fun c => α * a * energyPsiD d (c / a)) := by
  obtain ⟨hE, hLMS⟩ := energyPsiD_lms_zero hd
  have hdil_E : IsEnergyDensity (dilation a (energyPsiD d)) := by
    refine ⟨convexOn_dilation ha hE.convexOn, by simp [dilation, hE.map_zero], ?_⟩
    have h0 : dilation a (energyPsiD d) 0 = 0 := by simp [dilation, hE.map_zero]
    rw [ContinuousWithinAt, h0]
    have hdiv : Tendsto (fun c : ℝ => c / a) (𝓝[≥] 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun c : ℝ => c / a) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
      · filter_upwards [self_mem_nhdsWithin] with c hc
        exact div_nonneg hc ha.le
    have hcomp := (hE.continuousWithinAt_zero.tendsto.comp hdiv).const_mul a
    change Tendsto (fun c : ℝ => a * energyPsiD d (c / a)) (𝓝[≥] 0) (𝓝 0)
    simpa only [Function.comp_def, hE.map_zero, mul_zero] using hcomp
  have hdil_LMS : LMSCondition d 0 (dilation a (energyPsiD d)) :=
    hLMS.dilation (by omega : 1 ≤ d) ha
  refine ⟨?_, ?_⟩
  · refine ⟨?_, by simp [hE.map_zero], ?_⟩
    · exact (hdil_E.convexOn.smul hα.le).congr fun c _ => by simp only [dilation, smul_eq_mul]; ring
    · have h0 : α * a * energyPsiD d (0 / a) = 0 := by simp [hE.map_zero]
      rw [ContinuousWithinAt, h0]
      have h := hdil_E.continuousWithinAt_zero.tendsto.const_mul α
      simpa only [dilation, zero_div, hE.map_zero, mul_zero, mul_assoc] using h
  · have hN : ∀ z : ℝ × ℝ,
        Nfun d 0 (fun c => α * a * energyPsiD d (c / a)) z =
          α * Nfun d 0 (dilation a (energyPsiD d)) z := fun z => by
      simp only [Nfun, dilation, zero_div, zero_mul, sub_zero]; ring
    refine ⟨(hdil_LMS.1.smul hα.le).congr fun z _ => (hN z).symm, ?_⟩
    intro γ hγ ρ hρ σ hσ hρσ
    change ((d : ℝ) - 1) * Nfun d 0 (fun c => α * a * energyPsiD d (c / a)) (σ, γ) ≤
      ((d : ℝ) - 1) * Nfun d 0 (fun c => α * a * energyPsiD d (c / a)) (ρ, γ)
    rw [hN, hN]
    have hstep := hdil_LMS.2 γ hγ hρ hσ hρσ
    have hmul := mul_le_mul_of_nonneg_left hstep hα.le
    linarith

/-- **Theorem B.4(c) (Universal extreme-ray supremum representation in `d ≥ 3`).**
An energy density `E` satisfies `LMSCondition d lam E` if and only if `E` is generated from
`energyPsiD d` by scaling, dilation, pointwise supremum (with `sSup ∅ = 0`), and linear drift. -/
theorem lmsCondition_iff_sup_energyPsiD {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) (E : ℝ → ℝ) :
    (IsEnergyDensity E ∧ LMSCondition d lam E) ↔
      ∃ S : Set (ℝ × ℝ),
        (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) ∧
        (∀ c > 0, BddAbove ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S)) ∧
        ∀ c ≥ 0, E c = lam / 2 * c +
          sSup ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have h1m2d : (0 : ℝ) < 1 - 2 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
  constructor
  · rintro ⟨hE, hLMS⟩
    obtain ⟨H, hH_conv, hH_nn, hH_lim0, ⟨M_hi, hM_hi⟩, hE0, hE_sup⟩ :=
      (lmsCondition_iff_dualProfile_param hd lam E).1 ⟨hE, hLMS⟩
    have hH_cont : ContinuousOn H (Ioi 0) := hH_conv.continuousOn isOpen_Ioi
    set M_pos : ℝ := max M_hi 0
    have hM_pos_nn : 0 ≤ M_pos := le_max_right _ _
    have hM_hi' : ∀ Y : ℝ, 1 ≤ Y → H Y / Y ^ 2 ≤ M_pos := fun Y hY =>
      (hM_hi ⟨Y, hY, rfl⟩).trans (le_max_left _ _)
    have hbdd_H : ∀ c > 0, BddAbove ((fun Y : ℝ => H Y / Y ^ 2 * c -
        Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) := by
      intro c hc
      have hε : 0 < c ^ (-(1 / (d : ℝ))) := Real.rpow_pos_of_pos hc _
      have hev := hH_lim0.eventually (gt_mem_nhds hε)
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := hev
      set δc : ℝ := min r 1
      have hδc_pos : 0 < δc := lt_min hr one_pos
      have hcont_c : ContinuousOn (fun Y : ℝ => H Y / Y ^ 2) (Icc (δc / 2) 1) := by
        refine ContinuousOn.div (hH_cont.mono fun Y hY => lt_of_lt_of_le (by linarith) hY.1)
          (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
      obtain ⟨Mc, hMc⟩ := (isCompact_Icc.image_of_continuousOn hcont_c).isBounded.exists_norm_le
      refine ⟨max M_pos (max Mc 0) * c, ?_⟩
      rintro _ ⟨Y, hY, rfl⟩
      have hY' : 0 < Y := hY
      by_cases hY1 : 1 ≤ Y
      · have h1 : H Y / Y ^ 2 * c ≤ M_pos * c := mul_le_mul_of_nonneg_right (hM_hi' Y hY1) hc.le
        have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by positivity
        have h3 : M_pos * c ≤ max M_pos (max Mc 0) * c :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le
        linarith
      · push Not at hY1
        by_cases hYδ : Y < δc
        · have hdist : dist Y 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hY']
            exact lt_of_lt_of_le hYδ (min_le_left _ _)
          have hlt : Y ^ (-(1 + 2 / (d : ℝ))) * H Y < c ^ (-(1 / (d : ℝ))) :=
            hball ⟨Metric.mem_ball.2 hdist, hY'⟩
          have hprod : (Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) ≤ 1 := by
            have hmul := mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hc.le (1 / (d : ℝ)))
            rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] at hmul
            exact hmul
          have hp1 : Y ^ (2 / (d : ℝ) - 1) * Y ^ (-(1 + 2 / (d : ℝ))) = (Y ^ 2)⁻¹ := by
            rw [← Real.rpow_add hY', show 2 / (d : ℝ) - 1 + -(1 + 2 / (d : ℝ)) = -2 by ring,
              Real.rpow_neg hY'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          have hp2 : c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ)) = c := by
            rw [← Real.rpow_add hc, show ((d : ℝ) - 1) / d + 1 / d = 1 by field_simp [hd0.ne']; ring,
              Real.rpow_one]
          have hfac : H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) =
              Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) *
                ((Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) - 1) := by
            calc H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)
                = (Y ^ 2)⁻¹ * H Y * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
                  rw [div_eq_inv_mul]
              _ = (Y ^ (2 / (d : ℝ) - 1) * Y ^ (-(1 + 2 / (d : ℝ)))) * H Y *
                    (c ^ (((d : ℝ) - 1) / d) * c ^ (1 / (d : ℝ))) -
                    Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by rw [hp1, hp2]
              _ = _ := by ring
          dsimp only
          rw [hfac]
          have hle0 : Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) *
              ((Y ^ (-(1 + 2 / (d : ℝ))) * H Y) * c ^ (1 / (d : ℝ)) - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          have hnn : 0 ≤ max M_pos (max Mc 0) * c :=
            mul_nonneg (hM_pos_nn.trans (le_max_left _ _)) hc.le
          linarith
        · push Not at hYδ
          have hmem : Y ∈ Icc (δc / 2) 1 := ⟨by linarith, hY1.le⟩
          have hle := hMc _ ⟨Y, hmem, rfl⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hH_nn Y hY') (sq_nonneg Y))] at hle
          have h1 : H Y / Y ^ 2 ≤ max M_pos (max Mc 0) :=
            hle.trans ((le_max_left Mc 0).trans (le_max_right _ _))
          have h2 : 0 ≤ Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by positivity
          have h3 := mul_le_mul_of_nonneg_right h1 hc.le
          linarith
    let S_lin : Set (ℝ × ℝ) :=
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ ∀ Y > 0, q.1 * Y - q.2 ≤ H Y}
    let toAtom : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 ^ 2 / q.2, q.2 ^ 2 / q.1 ^ (d + 2))
    let S : Set (ℝ × ℝ) := toAtom '' S_lin
    -- Supporting-line existence at every Y0 > 0 where H Y0 > 0
    have hH_div_lim0 : Tendsto (fun Y : ℝ => H Y / Y) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (show (0 : ℝ) ≤ 2 / d by positivity)).continuousAt (x := (0 : ℝ))
        simpa [Real.zero_rpow (show (2 : ℝ) / d ≠ 0 by positivity)] using
          hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hmul : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ)) * (Y ^ (-(1 + 2 / (d : ℝ))) * H Y))
          (𝓝[>] 0) (𝓝 (0 * 0)) := h1.mul hH_lim0
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Y hY
      have hY' : 0 < Y := hY
      rw [← mul_assoc, ← Real.rpow_add hY',
        show 2 / (d : ℝ) + -(1 + 2 / (d : ℝ)) = -1 by ring, Real.rpow_neg_one, inv_mul_eq_div]
    have hH_val_lim0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun Y : ℝ => Y * (H Y / Y)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hH_div_lim0
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with Y hY
      exact mul_div_cancel₀ _ (show 0 < Y from hY).ne'
    have hsupport : ∀ Y0 > 0, 0 < H Y0 → ∃ q ∈ S_lin, q.1 * Y0 - q.2 = H Y0 := by
      intro Y0 hY0 hHY0
      set Sec : Set ℝ := (fun Y => (H Y - H Y0) / (Y - Y0)) '' Ioi Y0
      have hSec_ne : Sec.Nonempty := ⟨_, Y0 + 1, mem_Ioi.2 (by linarith), rfl⟩
      have hlr : ∀ Y1 > 0, Y1 < Y0 → ∀ Y2 > Y0,
          (H Y1 - H Y0) / (Y1 - Y0) ≤ (H Y2 - H Y0) / (Y2 - Y0) := fun Y1 h1 h10 Y2 h02 =>
        hH_conv.secant_mono hY0 h1 (hY0.trans h02) h10.ne h02.ne' (h10.trans h02).le
      have hSec_bdd : BddBelow Sec := ⟨(H (Y0 / 2) - H Y0) / (Y0 / 2 - Y0), by
        rintro _ ⟨Y2, h02, rfl⟩; exact hlr (Y0 / 2) (by linarith) (by linarith) Y2 h02⟩
      set a := sInf Sec
      set b := a * Y0 - H Y0
      have hline : ∀ Y > 0, a * Y - b ≤ H Y := by
        intro Y hY
        have hsg : H Y0 + a * (Y - Y0) ≤ H Y := by
          rcases lt_trichotomy Y Y0 with hlt | rfl | hgt
          · have hle : (H Y - H Y0) / (Y - Y0) ≤ a := le_csInf hSec_ne
              (by rintro _ ⟨Y2, h02, rfl⟩; exact hlr Y hY hlt Y2 h02)
            have hmul := mul_le_mul_of_nonpos_right hle (by linarith : Y - Y0 ≤ 0)
            rw [div_mul_cancel₀ _ (by linarith : Y - Y0 ≠ 0)] at hmul; linarith
          · simp
          · have hle : a ≤ (H Y - H Y0) / (Y - Y0) := csInf_le hSec_bdd ⟨Y, hgt, rfl⟩
            have hmul := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ Y - Y0)
            rw [div_mul_cancel₀ _ (by linarith : Y - Y0 ≠ 0)] at hmul; linarith
        dsimp only [b]; linarith
      have hb_nn : 0 ≤ b := by
        have hlim : Tendsto (fun Y : ℝ => a * Y - b) (𝓝[>] 0) (𝓝 (-b)) := by
          have hc : Continuous (fun Y : ℝ => a * Y - b) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have hle : -b ≤ 0 := le_of_tendsto_of_tendsto hlim hH_val_lim0
          (by filter_upwards [self_mem_nhdsWithin] with Y hY; exact hline Y hY)
        linarith
      have ha_pos : 0 < a := by
        by_contra! ha0
        have : H Y0 = a * Y0 - b := by dsimp only [b]; ring
        have : a * Y0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0 hY0.le
        linarith
      have hb_pos : 0 < b := by
        rcases hb_nn.eq_or_lt with hb0 | hb0
        · exfalso
          have hle : a ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hH_div_lim0
            (by filter_upwards [self_mem_nhdsWithin] with Y hY
                have hY' : 0 < Y := hY
                have h1 := hline Y hY'
                rw [← hb0, sub_zero] at h1
                exact (le_div_iff₀ hY').2 h1)
          linarith
        · exact hb0
      exact ⟨(a, b), ⟨ha_pos, hb_pos, hline⟩, by dsimp only [b]; ring⟩
    -- Pointwise upper bound: every atom in S is ≤ E c - lam/2 * c
    have hatom_le : ∀ c > 0, ∀ p ∈ S, p.1 * p.2 * energyPsiD d (c / p.2) ≤ E c - lam / 2 * c := by
      intro c hc p hp
      rcases hp with ⟨⟨a, b⟩, ⟨ha, hb, hline⟩, rfl⟩
      simp only [toAtom]
      set α : ℝ := a ^ 2 / b
      set a_dil : ℝ := b ^ 2 / a ^ (d + 2)
      have ha_dil : 0 < a_dil := by positivity
      have hcd : 0 < c / a_dil := div_pos hc ha_dil
      simp only [energyPsiD, not_le.2 hcd, ↓reduceIte, psiD]
      have hfac : 0 ≤ α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) := by positivity
      rw [← mul_assoc (α * a_dil), ← smul_eq_mul,
        ← Real.sSup_smul_of_nonneg hfac, ← Set.image_smul]
      refine csSup_le ⟨_, _, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, rfl⟩ ?_
      rintro _ ⟨_, ⟨w, ⟨hw0, _⟩, rfl⟩, rfl⟩
      simp only [smul_eq_mul]
      rw [atom_term_eq_line hd ha hb hc hw0]
      set Y : ℝ := b / (a * w)
      have hY : 0 < Y := by positivity
      have hstep : (a * Y - b) / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) ≤
          H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) := by
        have h1 : (a * Y - b) / Y ^ 2 ≤ H Y / Y ^ 2 :=
          div_le_div_of_nonneg_right (hline Y hY) (sq_nonneg Y)
        have h2 := mul_le_mul_of_nonneg_right h1 hc.le
        linarith
      have hle_sup := le_csSup (hbdd_H c hc) ⟨Y, hY, rfl⟩
      rw [hE_sup c hc]
      linarith
    have hS_pos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb, _⟩, rfl⟩
      exact ⟨by dsimp only [toAtom]; positivity, by dsimp only [toAtom]; positivity⟩
    have hS_bdd : ∀ c > 0, BddAbove ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) :=
      fun c hc => ⟨E c - lam / 2 * c, by rintro _ ⟨p, hp, rfl⟩; exact hatom_le c hc p hp⟩
    refine ⟨S, hS_pos, hS_bdd, fun c hc => ?_⟩
    rcases hc.eq_or_lt with rfl | hc'
    · rw [hE0, mul_zero, zero_add]
      rcases S.eq_empty_or_nonempty with hS0 | ⟨p0, hp0⟩
      · simp [hS0]
      · have hset : (fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (0 / p.2)) '' S = {0} := by
          ext x; simp only [mem_image, mem_singleton_iff, zero_div, energyPsiD, le_refl, ↓reduceIte, mul_zero]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨p0, hp0, rfl⟩⟩
        rw [hset, csSup_singleton]
    · rcases S_lin.eq_empty_or_nonempty with hSl0 | ⟨q0, hq0⟩
      · have hS0 : S = ∅ := by simp [S, hSl0]
        rw [hS0, image_empty, Real.sSup_empty, add_zero, hE_sup c hc']
        have hH0 : ∀ Y > 0, H Y = 0 := by
          intro Y hY
          rcases (hH_nn Y hY).eq_or_lt with h0 | hpos
          · exact h0.symm
          · obtain ⟨q, hq, _⟩ := hsupport Y hY hpos
            rw [hSl0] at hq; exact hq.elim
        have hsup0 : sSup ((fun Y : ℝ => H Y / Y ^ 2 * c -
            Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) '' Ioi 0) = 0 := by
          apply le_antisymm
          · refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
            rintro _ ⟨Y, hY, rfl⟩
            dsimp only
            rw [hH0 Y hY, zero_div, zero_mul, zero_sub]
            exact neg_nonpos.2 (mul_nonneg (Real.rpow_nonneg (show 0 < Y from hY).le _)
              (Real.rpow_nonneg hc'.le _))
          · refine le_of_forall_pos_le_add fun ε hε => ?_
            have h1 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ) - 1)) atTop (𝓝 0) := by
              simpa [neg_sub] using tendsto_rpow_neg_atTop h1m2d
            have h2 : Tendsto (fun Y : ℝ => Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d))
                atTop (𝓝 0) := by simpa using h1.mul_const (c ^ (((d : ℝ) - 1) / d))
            obtain ⟨Y, hY0, hYlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
              (h2.eventually (gt_mem_nhds hε))).exists
            have hle := le_csSup (hbdd_H c hc') ⟨Y, hY0, rfl⟩
            dsimp only at hle
            rw [hH0 Y hY0, zero_div, zero_mul, zero_sub] at hle
            linarith
        rw [hsup0, add_zero]
      · have hS_ne : ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S).Nonempty :=
          ⟨_, toAtom q0, ⟨q0, hq0, rfl⟩, rfl⟩
        have hsup_eq : E c - lam / 2 * c =
            sSup ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) := by
          apply le_antisymm
          · rw [hE_sup c hc', add_sub_cancel_left]
            refine csSup_le ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ ?_
            rintro _ ⟨Y, hY, rfl⟩
            have hY' : 0 < Y := hY
            dsimp only
            rcases (hH_nn Y hY').eq_or_lt with hHY0 | hHY_pos
            · rw [← hHY0, zero_div, zero_mul, zero_sub]
              have hle0 : -(Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d)) ≤ 0 :=
                neg_nonpos.2 (by positivity)
              have h0_le : 0 ≤ (toAtom q0).1 * (toAtom q0).2 * energyPsiD d (c / (toAtom q0).2) := by
                have hp := hS_pos (toAtom q0) ⟨q0, hq0, rfl⟩
                exact mul_nonneg (mul_nonneg hp.1.le hp.2.le) (energyPsiD_nonneg hd _)
              exact (hle0.trans h0_le).trans (le_csSup (hS_bdd c hc') ⟨toAtom q0, ⟨q0, hq0, rfl⟩, rfl⟩)
            · obtain ⟨⟨a, b⟩, hq_mem, hq_eq⟩ := hsupport Y hY' hHY_pos
              have ha : 0 < a := hq_mem.1
              have hb : 0 < b := hq_mem.2.1
              set w : ℝ := b / (a * Y)
              have hw0 : 0 < w := by positivity
              have hw1 : w < 1 := by
                simp only [w]
                rw [div_lt_one (mul_pos ha hY')]
                linarith
              have hY_eq : b / (a * w) = Y := by simp only [w]; field_simp [ha.ne', hb.ne', hY'.ne']
              set α : ℝ := a ^ 2 / b
              set a_dil : ℝ := b ^ 2 / a ^ (d + 2)
              have ha_dil : 0 < a_dil := by positivity
              have hcd : 0 < c / a_dil := div_pos hc' ha_dil
              have hterm : H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) =
                  α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) *
                    ((c / a_dil) ^ (1 / (d : ℝ)) * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) := by
                rw [← hq_eq, atom_term_eq_line hd ha hb hc' hw0, hY_eq]
              have hpsi_ge : (c / a_dil) ^ (1 / (d : ℝ)) * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)) ≤
                  psiD d ((c / a_dil) ^ (1 / (d : ℝ))) :=
                le_csSup (psiD_bddAbove d ((c / a_dil) ^ (1 / (d : ℝ)))) ⟨w, ⟨hw0, hw1⟩, rfl⟩
              have hatom_eq : (toAtom (a, b)).1 * (toAtom (a, b)).2 * energyPsiD d (c / (toAtom (a, b)).2) =
                  α * a_dil * (c / a_dil) ^ (((d : ℝ) - 1) / d) * psiD d ((c / a_dil) ^ (1 / (d : ℝ))) := by
                change α * a_dil * energyPsiD d (c / a_dil) = _
                simp only [energyPsiD, not_le.2 hcd, ↓reduceIte]
                ring
              have hatom_ge : H Y / Y ^ 2 * c - Y ^ (2 / (d : ℝ) - 1) * c ^ (((d : ℝ) - 1) / d) ≤
                  (toAtom (a, b)).1 * (toAtom (a, b)).2 * energyPsiD d (c / (toAtom (a, b)).2) := by
                rw [hterm, hatom_eq]
                exact mul_le_mul_of_nonneg_left hpsi_ge (by positivity)
              exact hatom_ge.trans (le_csSup (hS_bdd c hc') ⟨toAtom (a, b), ⟨(a, b), hq_mem, rfl⟩, rfl⟩)
          · exact csSup_le hS_ne (by rintro _ ⟨p, hp, rfl⟩; exact hatom_le c hc' p hp)
        linarith
  · -- Sufficiency: pointwise sup of scaled/dilated energyPsiD + linear drift
    rintro ⟨S, hS_pos, hS_bdd, hE_eq⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · have hE_lin : ∀ c ≥ 0, E c = lam / 2 * c := fun c hc => by
        simpa using hE_eq c hc
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => by
          simp only [smul_eq_mul]
          rw [hE_lin x hx, hE_lin y hy, hE_lin (a * x + b * y) (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
          ring_nf; exact le_rfl⟩
      · simpa using hE_lin 0 le_rfl
      · rw [ContinuousWithinAt, hE_lin 0 le_rfl, mul_zero]
        have hcont : Continuous (fun c : ℝ => lam / 2 * c) := by fun_prop
        have ht : Tendsto (fun c : ℝ => lam / 2 * c) (𝓝[≥] 0) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c hc
        exact (hE_lin c hc).symm
      · have hN0 : ∀ z ∈ positiveQuadrant, Nfun d lam E z = 0 := by
          intro z hz
          have hz1 : 0 < z.1 := hz.1
          have hz2 : 0 < z.2 := hz.2
          have hc : 0 < z.2 ^ (d + 2) / z.1 ^ d := div_pos (pow_pos hz2 _) (pow_pos hz1 _)
          simp only [Nfun, hE_lin _ hc.le]
          have h1 : (z.1 / z.2) ^ d * (lam / 2 * (z.2 ^ (d + 2) / z.1 ^ d)) = lam / 2 * z.2 ^ 2 := by
            rw [div_pow, pow_add]; field_simp [hz1.ne', hz2.ne']
          linarith
        exact (convexOn_const 0 convex_positiveQuadrant).congr fun z hz => (hN0 z hz).symm
      · intro γ hγ ρ hρ σ hσ _
        have hN0 : ∀ r > 0, Nfun d lam E (r, γ) = 0 := by
          intro r hr
          have hc : 0 < γ ^ (d + 2) / r ^ d := div_pos (pow_pos hγ _) (pow_pos hr _)
          simp only [Nfun, hE_lin _ hc.le]
          rw [div_pow, pow_add]; field_simp [hr.ne', hγ.ne']; ring
        change ((d : ℝ) - 1) * Nfun d lam E (σ, γ) ≤ ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)
        rw [hN0 σ hσ, hN0 ρ hρ]
    · let E0 : ℝ → ℝ := fun c => sSup ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S)
      have hE0_zero : E0 0 = 0 := by
        have hset : (fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (0 / p.2)) '' S = {0} := by
          ext x; simp only [mem_image, mem_singleton_iff, zero_div, energyPsiD, le_refl, ↓reduceIte, mul_zero]
          exact ⟨by rintro ⟨_, _, rfl⟩; rfl, by rintro rfl; exact ⟨p0, hp0, rfl⟩⟩
        simp only [E0, hset, csSup_singleton]
      have hE0_bdd : ∀ c ≥ 0, BddAbove ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) := by
        intro c hc
        rcases hc.eq_or_lt with rfl | hc'
        · exact ⟨0, by rintro _ ⟨p, _, rfl⟩; simp [energyPsiD]⟩
        · exact hS_bdd c hc'
      have hE0_nn : ∀ c ≥ 0, 0 ≤ E0 c := by
        intro c hc
        have hp := hS_pos p0 hp0
        have h0 : 0 ≤ p0.1 * p0.2 * energyPsiD d (c / p0.2) :=
          mul_nonneg (mul_nonneg hp.1.le hp.2.le) (energyPsiD_nonneg hd _)
        exact h0.trans (le_csSup (hE0_bdd c hc) ⟨p0, hp0, rfl⟩)
      have hE0_conv : ConvexOn ℝ (Ici 0) E0 := by
        refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        have hpp := hS_pos p hp
        have hconv_p := (atom_scaled_isEnergyDensity_and_lms hd hpp.1 hpp.2).1.convexOn
        have hstep := hconv_p.2 hx hy ha hb hab
        have hx_le := le_csSup (hE0_bdd x hx) ⟨p, hp, rfl⟩
        have hy_le := le_csSup (hE0_bdd y hy) ⟨p, hp, rfl⟩
        simp only [smul_eq_mul] at hstep
        nlinarith
      have hE0_cont0 : ContinuousWithinAt E0 (Ici 0) 0 := by
        have hup : Tendsto (fun c : ℝ => c * E0 1) (𝓝[≥] 0) (𝓝 0) := by
          have hc : Continuous (fun c : ℝ => c * E0 1) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
        rw [ContinuousWithinAt, hE0_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with c hc
          exact hE0_nn c hc
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with c hc hc1
          have hc1' : c < 1 := hc1
          have h1 : E0 c ≤ (1 - c) * E0 0 + c * E0 1 := by
            have := hE0_conv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one)
              (show 0 ≤ 1 - c by linarith) hc (by ring)
            simpa [smul_eq_mul] using this
          rw [hE0_zero, mul_zero, zero_add] at h1
          exact h1
      have hN_sup : ∀ ρ > 0, ∀ γ > 0,
          Nfun d lam E (ρ, γ) =
            sSup ((fun p : ℝ × ℝ => Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) (ρ, γ)) '' S) ∧
          BddAbove ((fun p : ℝ × ℝ => Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) (ρ, γ)) '' S) := by
        intro ρ hρ γ hγ
        set c : ℝ := γ ^ (d + 2) / ρ ^ d
        have hc : 0 < c := by positivity
        have hfac_nn : 0 ≤ (ρ / γ) ^ d := by positivity
        have hN_eq : Nfun d lam E (ρ, γ) = (ρ / γ) ^ d * E0 c := by
          change (ρ / γ) ^ d * E c - lam / 2 * γ ^ 2 = (ρ / γ) ^ d * E0 c
          rw [hE_eq c hc.le]
          have hlin : (ρ / γ) ^ d * (lam / 2 * c) = lam / 2 * γ ^ 2 := by
            simp only [c]; rw [div_pow, pow_add]; field_simp [hρ.ne', hγ.ne']
          change (ρ / γ) ^ d * (lam / 2 * c + E0 c) - lam / 2 * γ ^ 2 = (ρ / γ) ^ d * E0 c
          rw [mul_add, hlin]; ring
        have hset : (fun p : ℝ × ℝ => Nfun d 0 (fun u => p.1 * p.2 * energyPsiD d (u / p.2)) (ρ, γ)) '' S =
            (fun v => (ρ / γ) ^ d * v) '' ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) := by
          ext w; simp only [mem_image, Nfun, zero_div, zero_mul, sub_zero, c]
          exact ⟨by rintro ⟨p, hp, rfl⟩; exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩,
            by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩⟩
        rw [hset]
        constructor
        · rw [hN_eq]; dsimp only [E0]
          rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hfac_nn, ← Set.image_smul]; rfl
        · obtain ⟨M, hM⟩ := hS_bdd c hc
          exact ⟨(ρ / γ) ^ d * M, by rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hv) hfac_nn⟩
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have hlin : ConvexOn ℝ (Ici 0) (fun c => lam / 2 * c) :=
          ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; ring_nf; exact le_rfl⟩
        exact (hlin.add hE0_conv).congr fun c hc => (hE_eq c hc).symm
      · rw [hE_eq 0 le_rfl, mul_zero, zero_add]; exact hE0_zero
      · have h0 : E 0 = 0 := by rw [hE_eq 0 le_rfl, mul_zero, zero_add]; exact hE0_zero
        rw [ContinuousWithinAt, h0]
        have hlin : Tendsto (fun c : ℝ => lam / 2 * c) (𝓝[≥] 0) (𝓝 0) := by
          have hc : Continuous (fun c : ℝ => lam / 2 * c) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
        have hadd : Tendsto (fun c : ℝ => lam / 2 * c + E0 c) (𝓝[≥] 0) (𝓝 (0 + 0)) :=
          hlin.add (by simpa [hE0_zero] using hE0_cont0.tendsto)
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c hc
        exact (hE_eq c hc).symm
      · refine ⟨convex_positiveQuadrant, fun x hx y hy a b ha hb hab => ?_⟩
        have hρ : 0 < a * x.1 + b * y.1 := convex_comb_pos hx.1 hy.1 ha hb hab
        have hγ : 0 < a * x.2 + b * y.2 := convex_comb_pos hx.2 hy.2 ha hb hab
        change Nfun d lam E (a * x.1 + b * y.1, a * x.2 + b * y.2) ≤
          a * Nfun d lam E x + b * Nfun d lam E y
        rw [(hN_sup (a * x.1 + b * y.1) hρ (a * x.2 + b * y.2) hγ).1]
        refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        have hpp := hS_pos p hp
        have hLMS_p := (atom_scaled_isEnergyDensity_and_lms hd hpp.1 hpp.2).2
        have hstep := hLMS_p.1.2 hx hy ha hb hab
        have hx_le : Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) x ≤ Nfun d lam E x := by
          rw [(hN_sup x.1 hx.1 x.2 hx.2).1]
          exact le_csSup (hN_sup x.1 hx.1 x.2 hx.2).2 ⟨p, hp, rfl⟩
        have hy_le : Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) y ≤ Nfun d lam E y := by
          rw [(hN_sup y.1 hy.1 y.2 hy.2).1]
          exact le_csSup (hN_sup y.1 hy.1 y.2 hy.2).2 ⟨p, hp, rfl⟩
        have hcomb : a • x + b • y = (a * x.1 + b * y.1, a * x.2 + b * y.2) := by
          ext <;> simp [smul_eq_mul]
        rw [hcomb] at hstep
        simp only [smul_eq_mul] at hstep
        dsimp only
        nlinarith
      · intro γ hγ ρ hρ σ hσ hρσ
        change ((d : ℝ) - 1) * Nfun d lam E (σ, γ) ≤ ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)
        have hstep : Nfun d lam E (σ, γ) ≤ Nfun d lam E (ρ, γ) := by
          rw [(hN_sup σ hσ γ hγ).1, (hN_sup ρ hρ γ hγ).1]
          refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
          rintro _ ⟨p, hp, rfl⟩
          have hpp := hS_pos p hp
          have hLMS_p := (atom_scaled_isEnergyDensity_and_lms hd hpp.1 hpp.2).2
          have hanti := hLMS_p.2 γ hγ hρ hσ hρσ
          have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
          have h1 : Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) (σ, γ) ≤
              Nfun d 0 (fun c => p.1 * p.2 * energyPsiD d (c / p.2)) (ρ, γ) := by nlinarith
          exact h1.trans (le_csSup (hN_sup ρ hρ γ hγ).2 ⟨p, hp, rfl⟩)
        nlinarith

/-- **Theorem B.4(c) (Recession-slope formula in the extreme-ray representation).** -/
theorem slopeInf_of_sup_energyPsiD {d : ℕ} (hd : 3 ≤ d) (lam : ℝ) (E : ℝ → ℝ)
    (S : Set (ℝ × ℝ))
    (hS_pos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2)
    (hS_bdd : ∀ c > 0, BddAbove ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S))
    (hE_eq : ∀ c ≥ 0, E c = lam / 2 * c +
      sSup ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S)) :
    (slopeInf E < ⊤ ↔ BddAbove (Prod.fst '' S)) ∧
    (BddAbove (Prod.fst '' S) →
      slopeInf E = ((lam / 2 + sSup (Prod.fst '' S) / 4 : ℝ) : EReal)) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hS_ub : ∀ M : ℝ, (∀ p ∈ S, p.1 ≤ M) → 0 ≤ M → slopeInf E ≤ ((lam / 2 + M / 4 : ℝ) : EReal) := by
    intro M hM hM0
    refine slopeInf_le_coe_iff.2 fun c hc => ?_
    rw [hE_eq c hc.le]
    have hsup_le : sSup ((fun p : ℝ × ℝ => p.1 * p.2 * energyPsiD d (c / p.2)) '' S) ≤ M / 4 * c := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
      · simp only [image_empty, Real.sSup_empty]; positivity
      · refine csSup_le ⟨_, p0, hp0, rfl⟩ ?_
        rintro _ ⟨p, hp, rfl⟩
        have hpp := hS_pos p hp
        have hle := energyPsiD_le_quarter hd (div_nonneg hc.le hpp.2.le)
        have h1 : p.2 * energyPsiD d (c / p.2) ≤ c / 4 := by
          have := mul_le_mul_of_nonneg_left hle hpp.2.le
          rwa [show p.2 * (c / p.2 / 4) = c / 4 by field_simp [hpp.2.ne']] at this
        have h2 : p.1 * (p.2 * energyPsiD d (c / p.2)) ≤ M * (c / 4) :=
          mul_le_mul (hM p hp) h1 (mul_nonneg hpp.2.le (energyPsiD_nonneg hd _)) hM0
        linarith
    linarith
  have hS_lb : ∀ p ∈ S, ((lam / 2 + p.1 / 4 : ℝ) : EReal) ≤ slopeInf E := by
    intro p hp
    have hpp := hS_pos p hp
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    induction a using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd ha (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < lam / 2 + p.1 / 4 := EReal.coe_lt_coe_iff.1 ha
      have hquot_lt : (r - lam / 2) / p.1 < 1 / 4 := by
        rw [div_lt_iff₀ hpp.1]; linarith
      have hsi : (( (r - lam / 2) / p.1 : ℝ) : EReal) < slopeInf (energyPsiD d) := by
        rw [slopeInf_energyPsiD hd]; exact EReal.coe_lt_coe_iff.2 hquot_lt
      obtain ⟨⟨u, hu⟩, hu_gt⟩ := lt_iSup_iff.1 hsi
      have hu' : 0 < u := hu
      have hu_real : (r - lam / 2) / p.1 < energyPsiD d u / u := EReal.coe_lt_coe_iff.1 hu_gt
      set c : ℝ := p.2 * u
      have hc : 0 < c := mul_pos hpp.2 hu'
      have hle_sup := le_csSup (hS_bdd c hc) ⟨p, hp, rfl⟩
      have hEc : E c / c ≥ r := by
        rw [hE_eq c hc.le]
        have hc_eq : c / p.2 = u := mul_div_cancel_left₀ u hpp.2.ne'
        dsimp only at hle_sup
        rw [hc_eq] at hle_sup
        have h1 : r - lam / 2 < p.1 * (energyPsiD d u / u) := by
          linarith [(div_lt_iff₀ hpp.1).1 hu_real]
        have h2 : p.1 * p.2 * energyPsiD d u / c = p.1 * (energyPsiD d u / u) := by
          simp only [c]; field_simp [hpp.2.ne', hu'.ne']
        have h3 : (lam / 2 * c + sSup ((fun q : ℝ × ℝ => q.1 * q.2 * energyPsiD d (c / q.2)) '' S)) / c =
            lam / 2 + sSup ((fun q : ℝ × ℝ => q.1 * q.2 * energyPsiD d (c / q.2)) '' S) / c := by
          field_simp [hc.ne']
        rw [h3]
        have h4 : p.1 * p.2 * energyPsiD d u / c ≤
            sSup ((fun q : ℝ × ℝ => q.1 * q.2 * energyPsiD d (c / q.2)) '' S) / c :=
          div_le_div_of_nonneg_right hle_sup hc.le
        linarith
      exact (EReal.coe_le_coe_iff.2 hEc).trans (quotient_le_slopeInf E hc)
  have hformula : BddAbove (Prod.fst '' S) →
      slopeInf E = ((lam / 2 + sSup (Prod.fst '' S) / 4 : ℝ) : EReal) := by
    intro hbdd
    rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp only [image_empty, Real.sSup_empty, zero_div, add_zero]
      apply le_antisymm
      · simpa using hS_ub 0 (fun _ h => h.elim) le_rfl
      · refine (EReal.coe_le_coe_iff.2 ?_).trans (quotient_le_slopeInf E one_pos)
        rw [hE_eq 1 zero_le_one]; simp
    · have hM0 : 0 ≤ sSup (Prod.fst '' S) :=
        (hS_pos p0 hp0).1.le.trans (le_csSup hbdd ⟨p0, hp0, rfl⟩)
      apply le_antisymm
      · exact hS_ub (sSup (Prod.fst '' S)) (fun p hp => le_csSup hbdd ⟨p, hp, rfl⟩) hM0
      · refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
        induction a using EReal.rec with
        | bot => exact bot_le
        | top => exact absurd ha (not_lt_of_ge le_top)
        | coe r =>
          have hr : r < lam / 2 + sSup (Prod.fst '' S) / 4 := EReal.coe_lt_coe_iff.1 ha
          have hlt : 4 * (r - lam / 2) < sSup (Prod.fst '' S) := by linarith
          obtain ⟨_, ⟨p, hp, rfl⟩, hp_gt⟩ := (lt_csSup_iff hbdd ⟨p0.1, p0, hp0, rfl⟩).1 hlt
          exact (EReal.coe_le_coe_iff.2 (by linarith)).trans (hS_lb p hp)
  refine ⟨⟨?_, fun hbdd => by rw [hformula hbdd]; exact EReal.coe_lt_top _⟩, hformula⟩
  intro hlt
  cases hsi : slopeInf E using EReal.rec with
  | top => rw [hsi] at hlt; exact absurd hlt (lt_irrefl _)
  | bot => exact absurd hsi (bot_lt_slopeInf E).ne'
  | coe L =>
    refine ⟨4 * (L - lam / 2), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hle := hS_lb p hp
    rw [hsi, EReal.coe_le_coe_iff] at hle
    linarith

/-! ### Part 4: Corollary B.3 — Smooth `C²` Duality and Exact Curvature Identity `h_E''(Y(s)) = Λ_{d, E}(s^d)` -/

/-- Auxiliary `P(s) = s G'(s) - G(s)`. -/
def Pfun (G G1 : ℝ → ℝ) (s : ℝ) : ℝ := s * G1 s - G s

/-- Dual coordinate map `Y(s) = P(s)^{d / (2 - d)}`. -/
def Ymap (d : ℕ) (G G1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  (Pfun G G1 s) ^ ((d : ℝ) / (2 - (d : ℝ)))

/-- First-derivative factor `K(s) = (2 G(s) + ((d + 2) / d) P(s)) / s`. -/
def Kfun (d : ℕ) (G G1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  (2 * G s + ((d : ℝ) + 2) / (d : ℝ) * Pfun G G1 s) / s

/-- Optimal pointwise LMS rate `Λ_{d, E}(s^d)` expressed in `G`. -/
def LambdaG (d : ℕ) (G G1 G2 : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * G1 s - 2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 * (Pfun G G1 s / s) -
    ((d : ℝ) - 2) ^ 2 / (d : ℝ) ^ 2 * (Pfun G G1 s) ^ 2 / (s ^ 3 * G2 s)

/-- **Corollary B.3(1):** If `G'' > 0` and `P ≥ 0` on `(0, ∞)`, then `P` is strictly increasing
and strictly positive on `(0, ∞)`. -/
theorem P_strictMono_pos {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hG2_pos : ∀ s > 0, 0 < G2 s)
    (hP_nn : ∀ s > 0, 0 ≤ Pfun G G1 s) :
    StrictMonoOn (Pfun G G1) (Ioi 0) ∧ ∀ s > 0, 0 < Pfun G G1 s := by
  have hP_deriv : ∀ s > 0, HasDerivAt (Pfun G G1) (s * G2 s) s := by
    intro s hs
    have h1 := ((hasDerivAt_id s).mul (hG2 s hs)).sub (hG1 s hs)
    refine h1.congr_deriv ?_
    simp only [id_eq]; ring
  have hmono : StrictMonoOn (Pfun G G1) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun s hs => (hP_deriv s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ioi] at hs
    rw [(hP_deriv s hs).deriv]
    exact mul_pos hs (hG2_pos s hs)
  refine ⟨hmono, fun s hs => ?_⟩
  exact lt_of_le_of_lt (hP_nn (s / 2) (by linarith)) (hmono (mem_Ioi.2 (by linarith)) (mem_Ioi.2 hs) (by linarith))

/-- **Corollary B.3(2):** In `d ≥ 3`, if `P(s) ≥ P0 > 0` for all `s > 0`, then `dualVal d (Eof d G) Y`
is unbounded below for every `Y > P0^{-(d/(d-2))}`, and `Eof d G` fails `LMSCondition d lam` for every `lam`. -/
theorem not_lms_of_P_pos_limit_ge_three {d : ℕ} (hd : 3 ≤ d) {G G1 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    {P0 : ℝ} (hP0 : 0 < P0) (hP_ge : ∀ s > 0, P0 ≤ Pfun G G1 s) :
    (∀ Y > P0 ^ (-((d : ℝ) / ((d : ℝ) - 2))), ¬ BddBelow (dualVal d (Eof d G) Y '' Ioi 0)) ∧
    ∀ lam : ℝ, ¬ LMSCondition d lam (Eof d G) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have haux_mono : MonotoneOn (fun s : ℝ => G s / s + P0 / s) (Ioc 0 1) := by
    have hderiv : ∀ s > 0, HasDerivAt (fun t : ℝ => G t / t + P0 / t) ((Pfun G G1 s - P0) / s ^ 2) s := by
      intro s hs
      have h1 := (hG1 s hs).div (hasDerivAt_id s) hs.ne'
      have h2 := (hasDerivAt_const s P0).div (hasDerivAt_id s) hs.ne'
      refine (h1.add h2).congr_deriv ?_
      simp only [Pfun, id_eq]; field_simp [hs.ne']; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs).1).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ioc] at hs
    rw [(hderiv s hs.1).deriv]
    exact div_nonneg (by linarith [hP_ge s hs.1]) (sq_nonneg s)
  have hnot_bdd : ∀ Y > P0 ^ (-((d : ℝ) / ((d : ℝ) - 2))),
      ¬ BddBelow (dualVal d (Eof d G) Y '' Ioi 0) := by
    intro Y hY hbdd
    obtain ⟨M, hM⟩ := hbdd
    have hY_pos : 0 < Y := lt_trans (Real.rpow_pos_of_pos hP0 _) hY
    have hY_pow_lt : Y ^ ((2 - (d : ℝ)) / d) < P0 := by
      have hexp : (2 - (d : ℝ)) / d < 0 := div_neg_of_neg_of_pos (by linarith) hd0
      have h1 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hP0 _) hY hexp
      rw [← Real.rpow_mul hP0.le,
        show -((d : ℝ) / ((d : ℝ) - 2)) * ((2 - (d : ℝ)) / d) = 1 by field_simp [hd0.ne', hd2.ne']; ring,
        Real.rpow_one] at h1
      exact h1
    have hcoeff_neg : Y ^ (1 + 2 / (d : ℝ)) - Y ^ 2 * P0 < 0 := by
      have hYcomb : Y ^ (1 + 2 / (d : ℝ)) = Y ^ 2 * Y ^ ((2 - (d : ℝ)) / d) := by
        rw [← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY_pos]
        congr 1; field_simp [hd0.ne']; ring
      rw [hYcomb]
      have := mul_lt_mul_of_pos_left hY_pow_lt (sq_pos_of_pos hY_pos)
      linarith
    set A : ℝ := Y ^ 2 * (G 1 + P0) - M
    set B : ℝ := Y ^ 2 * P0 - Y ^ (1 + 2 / (d : ℝ))
    have hB : 0 < B := by dsimp only [B]; linarith
    set s : ℝ := min 1 (B / (max A 0 + 1) / 2)
    have hs_pos : 0 < s := lt_min one_pos (by positivity)
    have hs_le1 : s ≤ 1 := min_le_left _ _
    have hs_lt : s < B / (max A 0 + 1) := by
      have h1 : B / (max A 0 + 1) / 2 < B / (max A 0 + 1) := by
        have : 0 < B / (max A 0 + 1) := by positivity
        linarith
      exact lt_of_le_of_lt (min_le_right _ _) h1
    have hGs : G s / s + P0 / s ≤ G 1 + P0 := by
      have := haux_mono ⟨hs_pos, hs_le1⟩ ⟨one_pos, le_rfl⟩ hs_le1
      simpa using this
    have hc : 0 < s ^ d := pow_pos hs_pos d
    have hroot : root (d : ℝ) (s ^ d) = s := root_pow (by omega : d ≠ 0) hs_pos.le
    have hval : dualVal d (Eof d G) Y (s ^ d) = Y ^ 2 * (G s / s) + Y ^ (1 + 2 / (d : ℝ)) / s := by
      simp only [dualVal, Eof, hroot]
      have h1 : s ^ d * G s / s / s ^ d = G s / s := by field_simp [hs_pos.ne', hc.ne']
      have h2 : (s ^ d) ^ (-(1 / (d : ℝ))) = s⁻¹ := by
        rw [← Real.rpow_natCast s d, ← Real.rpow_mul hs_pos.le,
          show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp [hd0.ne'], Real.rpow_neg_one]
      rw [h1, h2, ← div_eq_mul_inv]
    have hM_le := hM ⟨s ^ d, hc, rfl⟩
    rw [hval] at hM_le
    have hbound : Y ^ 2 * (G s / s) + Y ^ (1 + 2 / (d : ℝ)) / s ≤ Y ^ 2 * (G 1 + P0) - B / s := by
      have h1 : G s / s ≤ G 1 + P0 - P0 / s := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Y)
      have h3 : Y ^ 2 * (G 1 + P0 - P0 / s) + Y ^ (1 + 2 / (d : ℝ)) / s =
          Y ^ 2 * (G 1 + P0) - B / s := by
        dsimp only [B]; field_simp [hs_pos.ne']; ring
      linarith
    have hB_gt : max A 0 + 1 < B / s := by
      rw [lt_div_iff₀ hs_pos]
      have := (lt_div_iff₀ (show 0 < max A 0 + 1 by positivity)).1 hs_lt
      linarith
    have hA_le : A ≤ max A 0 := le_max_left _ _
    dsimp only [A] at hA_le
    linarith
  refine ⟨hnot_bdd, fun lam hLMS => ?_⟩
  set Y : ℝ := P0 ^ (-((d : ℝ) / ((d : ℝ) - 2))) + 1
  have hY_gt : P0 ^ (-((d : ℝ) / ((d : ℝ) - 2))) < Y := by dsimp only [Y]; linarith
  have hY_pos : 0 < Y := lt_trans (Real.rpow_pos_of_pos hP0 _) hY_gt
  refine hnot_bdd Y hY_gt ⟨lam / 2 * Y ^ 2, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have hEc := energy_ge_half_lam_ge_three hd hLMS.1 hc
  have hdiv : lam / 2 ≤ Eof d G c / c := (le_div_iff₀ hc).2 hEc
  have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg hY_pos.le _) (Real.rpow_nonneg (show 0 < c from hc).le _)
  simp only [dualVal]; nlinarith [sq_nonneg Y]

/-- **Corollary B.3(3a):** Exact smooth dual profile `h_E(Y(s)) = Y(s)^2 G'(s)` for all `s > 0`
in every dimension `d ≥ 1`, `d ≠ 2`. -/
theorem dualProfile_eq_smooth {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2) {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hG2_pos : ∀ s > 0, 0 < G2 s)
    (hP_nn : ∀ s > 0, 0 ≤ Pfun G G1 s)
    {s : ℝ} (hs : 0 < s) :
    dualProfile d (Eof d G) (Ymap d G G1 s) = (Ymap d G G1 s) ^ 2 * G1 s := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h2md : (2 : ℝ) - d ≠ 0 := by
    intro h; apply hd2
    have : (d : ℝ) = 2 := by linarith
    exact_mod_cast this
  obtain ⟨hP_mono, hP_pos⟩ := P_strictMono_pos hG1 hG2 hG2_pos hP_nn
  set Y : ℝ := Ymap d G G1 s
  have hPs : 0 < Pfun G G1 s := hP_pos s hs
  have hY : 0 < Y := Real.rpow_pos_of_pos hPs _
  have hY_pow : Y ^ ((2 - (d : ℝ)) / d) = Pfun G G1 s := by
    simp only [Y, Ymap, ← Real.rpow_mul hPs.le]
    rw [show (d : ℝ) / (2 - (d : ℝ)) * ((2 - (d : ℝ)) / d) = 1 by field_simp [hd0.ne', h2md],
      Real.rpow_one]
  let φ : ℝ → ℝ := fun t => Y ^ 2 * (G t / t) + Y ^ (1 + 2 / (d : ℝ)) / t
  have hφ_eq : ∀ t > 0, dualVal d (Eof d G) Y (t ^ d) = φ t := by
    intro t ht
    have hroot : root (d : ℝ) (t ^ d) = t := root_pow (by omega : d ≠ 0) ht.le
    have htd : 0 < t ^ d := pow_pos ht d
    simp only [dualVal, Eof, φ, hroot]
    have h1 : t ^ d * G t / t / t ^ d = G t / t := by field_simp [ht.ne', htd.ne']
    have h2 : (t ^ d) ^ (-(1 / (d : ℝ))) = t⁻¹ := by
      rw [← Real.rpow_natCast t d, ← Real.rpow_mul ht.le,
        show (d : ℝ) * -(1 / (d : ℝ)) = -1 by field_simp [hd0.ne'], Real.rpow_neg_one]
    rw [h1, h2, ← div_eq_mul_inv]
  have hφ_deriv : ∀ t > 0, HasDerivAt φ (Y ^ 2 / t ^ 2 * (Pfun G G1 t - Pfun G G1 s)) t := by
    intro t ht
    have h1 := ((hG1 t ht).div (hasDerivAt_id t) ht.ne').const_mul (Y ^ 2)
    have h2 := (hasDerivAt_const t (Y ^ (1 + 2 / (d : ℝ)))).div (hasDerivAt_id t) ht.ne'
    refine (h1.add h2).congr_deriv ?_
    have hYcomb : Y ^ (1 + 2 / (d : ℝ)) = Y ^ 2 * Pfun G G1 s := by
      rw [← hY_pow, ← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY]
      congr 1; field_simp [hd0.ne']; ring
    rw [hYcomb]
    simp only [Pfun, id_eq]; field_simp [ht.ne']; ring
  have hφ_dec : AntitoneOn φ (Ioc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 s)
      (fun t ht => (hφ_deriv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hφ_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hφ_deriv t ht.1).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.2 (hP_mono.monotoneOn ht.1 hs ht.2.le))
  have hφ_inc : MonotoneOn φ (Ici s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun t ht => (hφ_deriv t (lt_of_lt_of_le hs ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hφ_deriv t (lt_of_lt_of_le hs (interior_subset ht))).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hφ_deriv t (lt_trans hs ht)).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hP_mono.monotoneOn hs (lt_trans hs ht) ht.le))
  have hφ_s : φ s = Y ^ 2 * G1 s := by
    dsimp only [φ]
    have hYcomb : Y ^ (1 + 2 / (d : ℝ)) = Y ^ 2 * Pfun G G1 s := by
      rw [← hY_pow, ← Real.rpow_natCast Y 2, Nat.cast_ofNat, ← Real.rpow_add hY]
      congr 1; field_simp [hd0.ne']; ring
    rw [hYcomb]; simp only [Pfun]; field_simp [hs.ne']; ring
  have hlb : ∀ c > 0, Y ^ 2 * G1 s ≤ dualVal d (Eof d G) Y c := by
    intro c hc
    set t : ℝ := c ^ (1 / (d : ℝ))
    have ht : 0 < t := Real.rpow_pos_of_pos hc _
    have htd : t ^ d = c := by
      simp only [t, ← Real.rpow_natCast _ d, ← Real.rpow_mul hc.le,
        one_div_mul_cancel hd0.ne', Real.rpow_one]
    rw [← htd, hφ_eq t ht, ← hφ_s]
    rcases le_or_gt t s with hts | hts
    · exact hφ_dec ⟨ht, hts⟩ ⟨hs, le_rfl⟩ hts
    · exact hφ_inc (mem_Ici.2 le_rfl) (mem_Ici.2 hts.le) hts.le
  apply le_antisymm
  · have hbdd : BddBelow (dualVal d (Eof d G) Y '' Ioi 0) :=
      ⟨Y ^ 2 * G1 s, by rintro _ ⟨c, hc, rfl⟩; exact hlb c hc⟩
    have hle := csInf_le hbdd ⟨s ^ d, pow_pos hs d, rfl⟩
    rwa [hφ_eq s hs, hφ_s] at hle
  · exact le_csInf ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩ (by rintro _ ⟨c, hc, rfl⟩; exact hlb c hc)

/-- Elementary inverse-derivative lemma: a continuous local left inverse of a differentiable function
with nonzero derivative has derivative `g'⁻¹`. -/
private lemma hasDerivAt_of_local_right_inv {f g : ℝ → ℝ} {a b g' : ℝ}
    (hf_cont : ContinuousAt f a) (hf0 : f a = b)
    (hg : HasDerivAt g g' b) (hg' : g' ≠ 0)
    (hfg : ∀ᶠ y in 𝓝 a, g (f y) = y) :
    HasDerivAt f g'⁻¹ a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_ne : ∀ᶠ y in 𝓝[≠] a, f y ≠ b := by
    filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with y hy hne hfb
    have : y = a := by
      have hga : g b = a := by rw [← hf0]; exact hfg.self_of_nhds
      rw [← hy, hfb, hga]
    exact hne this
  have hf_tend : Tendsto f (𝓝[≠] a) (𝓝[≠] b) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hf0 ▸ hf_cont.tendsto.mono_left nhdsWithin_le_nhds, hf_ne⟩
  have hcomp := (hasDerivAt_iff_tendsto_slope.1 hg).comp hf_tend
  have hinv := hcomp.inv₀ hg'
  refine hinv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin, hf_ne] with y hy hne hfb
  have hga : g b = a := by rw [← hf0]; exact hfg.self_of_nhds
  simp only [Function.comp_apply, slope_def_field, hf0, hy, hga]
  field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 hfb]

/-- Local inverse of `Ymap d G G1` near any `s0 > 0`: existence, continuity, and exact derivative. -/
private lemma exists_local_inv_Ymap {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2) {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hG2_pos : ∀ s > 0, 0 < G2 s)
    (hP_nn : ∀ s > 0, 0 ≤ Pfun G G1 s)
    {s0 : ℝ} (hs0 : 0 < s0) :
    ∃ sInv : ℝ → ℝ,
      sInv (Ymap d G G1 s0) = s0 ∧
      (∀ᶠ Y in 𝓝 (Ymap d G G1 s0), 0 < sInv Y ∧ Ymap d G G1 (sInv Y) = Y) ∧
      HasDerivAt sInv
        (((2 - (d : ℝ)) / (d : ℝ)) * Pfun G G1 s0 / (Ymap d G G1 s0 * s0 * G2 s0))
        (Ymap d G G1 s0) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h2md : (2 : ℝ) - d ≠ 0 := by
    intro h; apply hd2
    have : (d : ℝ) = 2 := by linarith
    exact_mod_cast this
  obtain ⟨hP_mono, hP_pos⟩ := P_strictMono_pos hG1 hG2 hG2_pos hP_nn
  have hP_deriv : ∀ s > 0, HasDerivAt (Pfun G G1) (s * G2 s) s := fun s hs => by
    have h1 := ((hasDerivAt_id s).mul (hG2 s hs)).sub (hG1 s hs)
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hY_deriv : ∀ s > 0,
      HasDerivAt (Ymap d G G1)
        ((d : ℝ) / (2 - (d : ℝ)) * Ymap d G G1 s / Pfun G G1 s * (s * G2 s)) s := by
    intro s hs
    have hPs := hP_pos s hs
    have hr := (hP_deriv s hs).rpow_const (p := (d : ℝ) / (2 - (d : ℝ))) (Or.inl hPs.ne')
    refine hr.congr_deriv ?_
    have hpow : (Pfun G G1 s) ^ ((d : ℝ) / (2 - (d : ℝ)) - 1) = Ymap d G G1 s / Pfun G G1 s := by
      simp only [Ymap, Real.rpow_sub hPs, Real.rpow_one]
    rw [hpow]; ring
  have hY_cont : ContinuousOn (Ymap d G G1) (Ioi 0) :=
    fun s hs => (hY_deriv s hs).continuousAt.continuousWithinAt
  set Y0 := Ymap d G G1 s0
  have hY0_pos : 0 < Y0 := Real.rpow_pos_of_pos (hP_pos s0 hs0) _
  have hY'_ne : (d : ℝ) / (2 - (d : ℝ)) * Y0 / Pfun G G1 s0 * (s0 * G2 s0) ≠ 0 := by
    have hPs0 := hP_pos s0 hs0
    have hG20 := hG2_pos s0 hs0
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (div_ne_zero hd0.ne' h2md) hY0_pos.ne') hPs0.ne')
      (mul_pos hs0 hG20).ne'
  -- Ymap is strictly monotone (d = 1) or strictly antitone (d ≥ 3) on Ioi 0
  have h_either : StrictMonoOn (Ymap d G G1) (Ioi 0) ∨ StrictAntiOn (Ymap d G G1) (Ioi 0) := by
    by_cases hsign : 0 < (d : ℝ) / (2 - (d : ℝ))
    · left
      intro s1 hs1 s2 hs2 hlt
      exact Real.rpow_lt_rpow (hP_pos s1 hs1).le (hP_mono hs1 hs2 hlt) hsign
    · right
      have hneg : (d : ℝ) / (2 - (d : ℝ)) < 0 := lt_of_le_of_ne (not_lt.1 hsign) (div_ne_zero hd0.ne' h2md)
      intro s1 hs1 s2 hs2 hlt
      exact Real.rpow_lt_rpow_of_neg (hP_pos s1 hs1) (hP_mono hs1 hs2 hlt) hneg
  -- Construct local inverse on a neighborhood of Y0 via IVT on [s0/2, 2*s0]
  have hmem_img : ∀ a b : ℝ, 0 < a → a < s0 → s0 < b →
      ∃ U : Set ℝ, U ∈ 𝓝 Y0 ∧ U ⊆ Ymap d G G1 '' Ioo a b := by
    intro a b ha has hsb
    have hcont_ab : ContinuousOn (Ymap d G G1) (Icc a b) :=
      hY_cont.mono fun s hs => lt_of_lt_of_le ha hs.1
    rcases h_either with hmono | hanti
    · have hlo : Ymap d G G1 a < Y0 := hmono ha hs0 has
      have hhi : Y0 < Ymap d G G1 b := hmono hs0 (lt_trans hs0 hsb) hsb
      refine ⟨Ioo (Ymap d G G1 a) (Ymap d G G1 b), Ioo_mem_nhds hlo hhi, fun Y hY => ?_⟩
      obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc (by linarith) hcont_ab ⟨hY.1.le, hY.2.le⟩
      have hsa : a < s := lt_of_le_of_ne hs_Icc.1 fun h => by subst h; linarith [hY.1]
      have hsb' : s < b := lt_of_le_of_ne hs_Icc.2 fun h => by subst h; linarith [hY.2]
      exact ⟨s, ⟨hsa, hsb'⟩, hs_eq⟩
    · have hlo : Ymap d G G1 b < Y0 := hanti hs0 (lt_trans hs0 hsb) hsb
      have hhi : Y0 < Ymap d G G1 a := hanti ha hs0 has
      refine ⟨Ioo (Ymap d G G1 b) (Ymap d G G1 a), Ioo_mem_nhds hlo hhi, fun Y hY => ?_⟩
      obtain ⟨s, hs_Icc, hs_eq⟩ := intermediate_value_Icc' (by linarith) hcont_ab ⟨hY.1.le, hY.2.le⟩
      have hsa : a < s := lt_of_le_of_ne hs_Icc.1 fun h => by subst h; linarith [hY.2]
      have hsb' : s < b := lt_of_le_of_ne hs_Icc.2 fun h => by subst h; linarith [hY.1]
      exact ⟨s, ⟨hsa, hsb'⟩, hs_eq⟩
  have hInj : InjOn (Ymap d G G1) (Ioi 0) :=
    h_either.elim (fun h => h.injOn) (fun h => h.injOn)
  open Classical in
  let sInv : ℝ → ℝ := fun Y =>
    if h : ∃ s > 0, Ymap d G G1 s = Y then Classical.choose h else s0
  have hsInv_spec : ∀ Y : ℝ, (∃ s > 0, Ymap d G G1 s = Y) → 0 < sInv Y ∧ Ymap d G G1 (sInv Y) = Y := by
    intro Y h
    change 0 < (if h : ∃ s > 0, Ymap d G G1 s = Y then Classical.choose h else s0) ∧
      Ymap d G G1 (if h : ∃ s > 0, Ymap d G G1 s = Y then Classical.choose h else s0) = Y
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hsInv_eq : ∀ s > 0, sInv (Ymap d G G1 s) = s := by
    intro s hs
    have hex : ∃ t > 0, Ymap d G G1 t = Ymap d G G1 s := ⟨s, hs, rfl⟩
    have hsp := hsInv_spec _ hex
    exact hInj hsp.1 hs hsp.2
  have hsInv0 : sInv Y0 = s0 := hsInv_eq s0 hs0
  obtain ⟨U0, hU0_nhds, hU0_sub⟩ := hmem_img (s0 / 2) (2 * s0) (by linarith) (by linarith) (by linarith)
  have hfg_ev : ∀ᶠ Y in 𝓝 Y0, 0 < sInv Y ∧ Ymap d G G1 (sInv Y) = Y := by
    filter_upwards [hU0_nhds] with Y hY
    obtain ⟨s, hs_Ioo, hs_eq⟩ := hU0_sub hY
    exact hsInv_spec Y ⟨s, lt_trans (by linarith) hs_Ioo.1, hs_eq⟩
  have hsInv_cont : ContinuousAt sInv Y0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (s0 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_s0 : δ < s0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    obtain ⟨U, hU_nhds, hU_sub⟩ := hmem_img (s0 - δ) (s0 + δ) (by linarith) (by linarith) (by linarith)
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨r, hr, hball⟩ := hU_nhds
    refine ⟨r, hr, fun Y hY => ?_⟩
    obtain ⟨s, hs_Ioo, hs_eq⟩ := hU_sub (hball hY)
    have hs_pos : 0 < s := lt_trans (by linarith) hs_Ioo.1
    have hs_inv : sInv Y = s := by rw [← hs_eq]; exact hsInv_eq s hs_pos
    rw [hs_inv, hsInv0, Real.dist_eq, abs_lt]
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩
  have hderiv := hasDerivAt_of_local_right_inv hsInv_cont hsInv0 (hY_deriv s0 hs0) hY'_ne
    (hfg_ev.mono fun _ h => h.2)
  refine ⟨sInv, hsInv0, hfg_ev, hderiv.congr_deriv ?_⟩
  have hPs0 := hP_pos s0 hs0
  have hG20 := hG2_pos s0 hs0
  dsimp only [Y0]
  field_simp [hd0.ne', h2md, hY0_pos.ne', hPs0.ne', hs0.ne', hG20.ne']

/-- **Corollary B.3(3b):** Exact first derivative `h_E'(Y(s)) = Y(s) K(s)` for all `s > 0`
(equation (5) of `A2.md`). -/
theorem hasDerivAt_dualProfile_smooth {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2) {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hG2_pos : ∀ s > 0, 0 < G2 s)
    (hP_nn : ∀ s > 0, 0 ≤ Pfun G G1 s)
    {s0 : ℝ} (hs0 : 0 < s0) :
    HasDerivAt (dualProfile d (Eof d G)) (Ymap d G G1 s0 * Kfun d G G1 s0) (Ymap d G G1 s0) := by
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨_, hP_pos⟩ := P_strictMono_pos hG1 hG2 hG2_pos hP_nn
  obtain ⟨sInv, hsInv0, hfg_ev, hsInv_deriv⟩ :=
    exists_local_inv_Ymap hd1 hd2 hG1 hG2 hG2_pos hP_nn hs0
  set Y0 := Ymap d G G1 s0
  have hY0_pos : 0 < Y0 := Real.rpow_pos_of_pos (hP_pos s0 hs0) _
  have hG20 : 0 < G2 s0 := hG2_pos s0 hs0
  have hG1_comp : HasDerivAt (fun Y => G1 (sInv Y))
      (G2 s0 * (((2 - (d : ℝ)) / (d : ℝ)) * Pfun G G1 s0 / (Y0 * s0 * G2 s0))) Y0 := by
    have houter : HasDerivAt G1 (G2 s0) (sInv Y0) := by rw [hsInv0]; exact hG2 s0 hs0
    exact houter.comp Y0 hsInv_deriv
  have hprod := (hasDerivAt_pow 2 Y0).mul hG1_comp
  have heq_ev : dualProfile d (Eof d G) =ᶠ[𝓝 Y0] fun Y => Y ^ 2 * G1 (sInv Y) := by
    filter_upwards [hfg_ev] with Y ⟨hs_pos, hYs⟩
    have h := dualProfile_eq_smooth hd1 hd2 hG1 hG2 hG2_pos hP_nn hs_pos
    rwa [hYs] at h
  refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
  rw [hsInv0]
  simp only [Kfun, Pfun]
  field_simp [hd0.ne', hY0_pos.ne', hs0.ne', hG20.ne']
  ring

/-- **Corollary B.3(3c):** Exact second-derivative curvature identity
`h_E''(Y(s)) = Λ_{d, E}(s^d)` for all `s > 0` (equation (3) of `A2.md`), using ONLY `C²`
regularity of `G` (no third derivative needed!). -/
theorem hasDerivAt_dualProfile_deriv_smooth {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2) {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hG2_pos : ∀ s > 0, 0 < G2 s)
    (hP_nn : ∀ s > 0, 0 ≤ Pfun G G1 s)
    {s0 : ℝ} (hs0 : 0 < s0) :
    HasDerivAt (deriv (dualProfile d (Eof d G))) (LambdaG d G G1 G2 s0) (Ymap d G G1 s0) := by
  have hd0 : (0 : ℝ) < d := by positivity
  obtain ⟨_, hP_pos⟩ := P_strictMono_pos hG1 hG2 hG2_pos hP_nn
  obtain ⟨sInv, hsInv0, hfg_ev, hsInv_deriv⟩ :=
    exists_local_inv_Ymap hd1 hd2 hG1 hG2 hG2_pos hP_nn hs0
  set Y0 := Ymap d G G1 s0
  have hY0_pos : 0 < Y0 := Real.rpow_pos_of_pos (hP_pos s0 hs0) _
  have hG20 : 0 < G2 s0 := hG2_pos s0 hs0
  have hP_deriv : HasDerivAt (Pfun G G1) (s0 * G2 s0) s0 := by
    have h1 := ((hasDerivAt_id s0).mul (hG2 s0 hs0)).sub (hG1 s0 hs0)
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hK_deriv : HasDerivAt (Kfun d G G1)
      (((d : ℝ) + 2) / (d : ℝ) * G2 s0 + ((d : ℝ) - 2) / (d : ℝ) * (Pfun G G1 s0 / s0 ^ 2)) s0 := by
    have hnum := ((hG1 s0 hs0).const_mul 2).add (hP_deriv.const_mul (((d : ℝ) + 2) / (d : ℝ)))
    refine (hnum.div (hasDerivAt_id s0) hs0.ne').congr_deriv ?_
    simp only [Pfun, id_eq, Pi.add_apply]
    field_simp [hd0.ne', hs0.ne']
    ring
  have hK_comp : HasDerivAt (fun Y => Kfun d G G1 (sInv Y))
      ((((d : ℝ) + 2) / (d : ℝ) * G2 s0 + ((d : ℝ) - 2) / (d : ℝ) * (Pfun G G1 s0 / s0 ^ 2)) *
        (((2 - (d : ℝ)) / (d : ℝ)) * Pfun G G1 s0 / (Y0 * s0 * G2 s0))) Y0 := by
    have houter : HasDerivAt (Kfun d G G1)
        (((d : ℝ) + 2) / (d : ℝ) * G2 s0 + ((d : ℝ) - 2) / (d : ℝ) * (Pfun G G1 s0 / s0 ^ 2))
        (sInv Y0) := by rw [hsInv0]; exact hK_deriv
    exact houter.comp Y0 hsInv_deriv
  have hprod := (hasDerivAt_id Y0).mul hK_comp
  have heq_ev : deriv (dualProfile d (Eof d G)) =ᶠ[𝓝 Y0] fun Y => Y * Kfun d G G1 (sInv Y) := by
    filter_upwards [hfg_ev] with Y ⟨hs_pos, hYs⟩
    have h := (hasDerivAt_dualProfile_smooth hd1 hd2 hG1 hG2 hG2_pos hP_nn hs_pos).deriv
    rwa [hYs] at h
  refine (hprod.congr_of_eventuallyEq heq_ev).congr_deriv ?_
  rw [hsInv0]
  simp only [id_eq, Kfun, LambdaG, Pfun]
  field_simp [hd0.ne', hY0_pos.ne', hs0.ne', hG20.ne']
  ring

/-- Exact bridge between `LambdaG d G G1 G2 s` and canonical `EVIPaper.Sec4.Fq`. -/
theorem Fq_ofG_eq_LambdaG {d : ℕ} (hd : d ≠ 0) {G G1 G2 : ℝ → ℝ} (lam : ℝ) {s : ℝ}
    (hs : 0 < s) (hG2 : G2 s ≠ 0) :
    Fq d lam (Eof d G) (E1of d G G1) (E2of d G G1 G2) (s ^ d) =
      s ^ (2 * d + 1) * G2 s / (d : ℝ) * (LambdaG d G G1 G2 s - lam) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hu : 0 < s ^ d := pow_pos hs d
  rw [Fq_ofG hd hu lam, root_pow hd hs.le]
  simp only [LambdaG, Pfun]
  rw [div_pow, ← pow_mul, mul_comm d 2, pow_succ]
  field_simp [hd0, hs.ne', hG2]
  ring

/-- **Corollary B.3(3d):** Exact characterization `LMSCondition d lam (Eof d G) ↔ ∀ s > 0, lam ≤ LambdaG d G G1 G2 s`,
equivalently `lam ≤ h_E''(Y(s))` for all `s > 0` (`Λ_HK^max = inf h_E'' = inf Λ_{d, E}`). -/
theorem lmsCondition_iff_LambdaG {d : ℕ} (hd : d ≠ 0) {G G1 G2 : ℝ → ℝ} (lam : ℝ)
    (hG1 : ∀ s > 0, HasDerivAt G (G1 s) s)
    (hG2 : ∀ s > 0, HasDerivAt G1 (G2 s) s)
    (hP : ∀ s > 0, 0 ≤ ((d : ℝ) - 1) * Pfun G G1 s)
    (hG2_pos : ∀ s > 0, 0 < G2 s) :
    LMSCondition d lam (Eof d G) ↔ ∀ s > 0, lam ≤ LambdaG d G G1 G2 s := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  rw [ex_Cd_iff hd hG1 hG2 (fun s hs => by simpa [Pfun] using hP s hs) hG2_pos]
  constructor
  · intro h s hs
    have hC := h s hs
    have hG2s := hG2_pos s hs
    simp only [LambdaG, Pfun]
    have hdenom : 0 < (d : ℝ) ^ 2 * s ^ 3 * G2 s := by positivity
    have hdiff : ((d : ℝ) ^ 2 * s ^ 3 * G2 s) * (2 * G1 s -
        2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 * ((s * G1 s - G s) / s) -
        ((d : ℝ) - 2) ^ 2 / (d : ℝ) ^ 2 * (s * G1 s - G s) ^ 2 / (s ^ 3 * G2 s) - lam) =
        s ^ 2 * G2 s * ((d : ℝ) ^ 2 * s * (2 * G1 s - lam) -
          2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) * (s * G1 s - G s)) -
        ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2 := by
      field_simp [hd0.ne', hs.ne', hG2s.ne']; ring
    have hnn : 0 ≤ ((d : ℝ) ^ 2 * s ^ 3 * G2 s) * (2 * G1 s -
        2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 * ((s * G1 s - G s) / s) -
        ((d : ℝ) - 2) ^ 2 / (d : ℝ) ^ 2 * (s * G1 s - G s) ^ 2 / (s ^ 3 * G2 s) - lam) := by
      rw [hdiff]; linarith
    have := nonneg_of_mul_nonneg_right hnn hdenom
    linarith
  · intro h s hs
    have hL := h s hs
    have hG2s := hG2_pos s hs
    simp only [LambdaG, Pfun] at hL
    have hdenom : 0 < (d : ℝ) ^ 2 * s ^ 3 * G2 s := by positivity
    have hdiff : ((d : ℝ) ^ 2 * s ^ 3 * G2 s) * (2 * G1 s -
        2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 * ((s * G1 s - G s) / s) -
        ((d : ℝ) - 2) ^ 2 / (d : ℝ) ^ 2 * (s * G1 s - G s) ^ 2 / (s ^ 3 * G2 s) - lam) =
        s ^ 2 * G2 s * ((d : ℝ) ^ 2 * s * (2 * G1 s - lam) -
          2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) * (s * G1 s - G s)) -
        ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2 := by
      field_simp [hd0.ne', hs.ne', hG2s.ne']; ring
    have hnn : 0 ≤ ((d : ℝ) ^ 2 * s ^ 3 * G2 s) * (2 * G1 s -
        2 * ((d : ℝ) - 2) * ((d : ℝ) + 1) / (d : ℝ) ^ 2 * ((s * G1 s - G s) / s) -
        ((d : ℝ) - 2) ^ 2 / (d : ℝ) ^ 2 * (s * G1 s - G s) ^ 2 / (s ^ 3 * G2 s) - lam) :=
      mul_nonneg hdenom.le (by linarith)
    rw [hdiff] at hnn
    linarith

end EVIPaper.Sec4.HighDimension
