module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.ReducedConverse

/-! codex. The nonsmooth dimension-two characterization and the endpoint secant
slopes in Theorem 4.3. The direct convexity argument is due to antigravity.
The secant and recession proofs are due to codex. -/

@[expose] public section

namespace EVIPaper.Sec4.NonsmoothSecants

open Set Sec2

private theorem quotient_mono_of_convexOn {E : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) E) (h0 : E 0 = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    E a / a ≤ E b / b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hkey := hconv.2 (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hb.le)
    (sub_nonneg.mpr ((div_le_one hb).mpr hab)) (div_nonneg ha.le hb.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at hkey
  rw [div_mul_cancel₀ a hb.ne'] at hkey
  rw [div_le_div_iff₀ ha hb]
  have h3 := mul_le_mul_of_nonneg_right hkey hb.le
  have e2 : a / b * E b * b = E b * a := by field_simp [hb.ne']
  linarith

/-- A convex density vanishing at zero satisfies the dimension-two scalar condition
exactly when its transformed profile is convex and its affine shift is nondecreasing. -/
theorem ex_d2_nonsmooth_iff {E : ℝ → ℝ} {lam : ℝ}
    (hconv : ConvexOn ℝ (Ici 0) E) (h0 : E 0 = 0) :
    LMSCondition 2 lam E ↔
      ConvexOn ℝ (Ioi 0) (Gof2 E) ∧
        MonotoneOn (fun s ↦ Gof2 E s - lam / 2 * s) (Ioi 0) := by
  let G := Gof2 E
  let Gt := fun s ↦ G s - lam / 2 * s
  have hN : ∀ ρ > (0 : ℝ), ∀ γ > (0 : ℝ), Nfun 2 lam E (ρ, γ) = ρ * Gt (γ ^ 2 / ρ) := by
    intro ρ hρ γ hγ
    simp only [Nfun, Gt, G, Gof2]
    have h1 : (γ ^ 2 / ρ) ^ 2 = γ ^ 4 / ρ ^ 2 := by ring
    rw [h1]
    field_simp [hρ.ne', hγ.ne']
  constructor
  · intro ⟨hNc, _⟩
    have hGconv : ConvexOn ℝ (Ioi 0) G := by
      refine ⟨convex_Ioi 0, fun s₀ hs₀ s₁ hs₁ a b ha hb hab ↦ ?_⟩
      have hs₀' : 0 < s₀ := mem_Ioi.mp hs₀
      have hs₁' : 0 < s₁ := mem_Ioi.mp hs₁
      have hs : 0 < a * s₀ + b * s₁ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hs₁'
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs₀') (mul_nonneg hb hs₁'.le)
      have hα : 0 ≤ a * s₀ / (a * s₀ + b * s₁) := div_nonneg (mul_nonneg ha hs₀'.le) hs.le
      have hβ : 0 ≤ b * s₁ / (a * s₀ + b * s₁) := div_nonneg (mul_nonneg hb hs₁'.le) hs.le
      have hαβ : a * s₀ / (a * s₀ + b * s₁) + b * s₁ / (a * s₀ + b * s₁) = 1 := by
        rw [← add_div, div_self hs.ne']
      have hpt := hNc.2 (show (s₀⁻¹, (1 : ℝ)) ∈ positiveQuadrant from ⟨mem_Ioi.mpr (inv_pos.mpr hs₀'), mem_Ioi.mpr one_pos⟩)
        (show (s₁⁻¹, (1 : ℝ)) ∈ positiveQuadrant from ⟨mem_Ioi.mpr (inv_pos.mpr hs₁'), mem_Ioi.mpr one_pos⟩) hα hβ hαβ
      have hfst : a * s₀ / (a * s₀ + b * s₁) * s₀⁻¹ + b * s₁ / (a * s₀ + b * s₁) * s₁⁻¹ =
          (a * s₀ + b * s₁)⁻¹ := by
        field_simp [hs.ne', hs₀'.ne', hs₁'.ne']
        linarith
      have hsnd : a * s₀ / (a * s₀ + b * s₁) * 1 + b * s₁ / (a * s₀ + b * s₁) * 1 = 1 := by
        simp only [mul_one]; exact hαβ
      change Nfun 2 lam E (a * s₀ / (a * s₀ + b * s₁) * s₀⁻¹ + b * s₁ / (a * s₀ + b * s₁) * s₁⁻¹,
          a * s₀ / (a * s₀ + b * s₁) * 1 + b * s₁ / (a * s₀ + b * s₁) * 1) ≤
        a * s₀ / (a * s₀ + b * s₁) * Nfun 2 lam E (s₀⁻¹, 1) +
        b * s₁ / (a * s₀ + b * s₁) * Nfun 2 lam E (s₁⁻¹, 1) at hpt
      rw [hfst, hsnd, hN _ (inv_pos.mpr hs) 1 one_pos, hN _ (inv_pos.mpr hs₀') 1 one_pos,
        hN _ (inv_pos.mpr hs₁') 1 one_pos] at hpt
      simp only [one_pow, one_div, inv_inv] at hpt
      have hmul := mul_le_mul_of_nonneg_left hpt hs.le
      have eL : (a * s₀ + b * s₁) * ((a * s₀ + b * s₁)⁻¹ * Gt (a * s₀ + b * s₁)) = Gt (a * s₀ + b * s₁) := by
        field_simp [hs.ne']
      have eR : (a * s₀ + b * s₁) * (a * s₀ / (a * s₀ + b * s₁) * (s₀⁻¹ * Gt s₀) +
          b * s₁ / (a * s₀ + b * s₁) * (s₁⁻¹ * Gt s₁)) = a * Gt s₀ + b * Gt s₁ := by
        field_simp [hs.ne', hs₀'.ne', hs₁'.ne']
      rw [eL, eR] at hmul
      simp only [Gt, smul_eq_mul] at hmul ⊢
      linarith
    have hGtmono : MonotoneOn Gt (Ioi 0) := by
      intro s₁ hs₁ s₂ hs₂ h12
      have hs₁' : 0 < s₁ := mem_Ioi.mp hs₁
      have hs₂' : 0 < s₂ := mem_Ioi.mp hs₂
      rcases h12.eq_or_lt with rfl | hlt
      · exact le_rfl
      set r := s₁ / s₂
      have hr0 : 0 < r := div_pos hs₁' hs₂'
      have hr1 : r < 1 := (div_lt_one hs₂').mpr hlt
      set w := Real.sqrt (1 - r)
      have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
      have hwsq : w ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
      have hw1 : w < 1 := by nlinarith
      set u := (1 - w) / (1 + w)
      have hu0 : 0 < u := div_pos (by linarith) (by linarith)
      set a := (1 - w) / 2
      set b := (1 + w) / 2
      have ha : 0 ≤ a := by dsimp [a]; linarith
      have hb : 0 ≤ b := by dsimp [b]; linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hpt := hNc.2 (show (s₂⁻¹, (1 : ℝ)) ∈ positiveQuadrant from ⟨mem_Ioi.mpr (inv_pos.mpr hs₂'), mem_Ioi.mpr one_pos⟩)
        (show (u ^ 2 / s₂, u) ∈ positiveQuadrant from ⟨mem_Ioi.mpr (div_pos (pow_pos hu0 2) hs₂'), mem_Ioi.mpr hu0⟩) ha hb hab
      have hfst : a * s₂⁻¹ + b * (u ^ 2 / s₂) = u / s₂ := by
        dsimp [a, b, u]; field_simp [hs₂'.ne', (show 1 + w ≠ 0 by linarith)]; ring
      have hsnd : a * 1 + b * u = 1 - w := by
        dsimp [a, b, u]; field_simp [(show 1 + w ≠ 0 by linarith)]; ring
      change Nfun 2 lam E (a * s₂⁻¹ + b * (u ^ 2 / s₂), a * 1 + b * u) ≤
        a * Nfun 2 lam E (s₂⁻¹, 1) + b * Nfun 2 lam E (u ^ 2 / s₂, u) at hpt
      rw [hfst, hsnd, hN _ (div_pos hu0 hs₂') _ (by linarith : 0 < 1 - w),
        hN _ (inv_pos.mpr hs₂') 1 one_pos, hN _ (div_pos (pow_pos hu0 2) hs₂') u hu0] at hpt
      have harg1 : (1 - w) ^ 2 / (u / s₂) = s₁ := by
        have h1 : (1 - w) ^ 2 / (u / s₂) = (1 - w ^ 2) * s₂ := by
          dsimp [u]; field_simp [hs₂'.ne', (show 1 - w ≠ 0 by linarith), (show 1 + w ≠ 0 by linarith)]; ring
        rw [h1, hwsq]; dsimp [r]; field_simp [hs₂'.ne']; ring
      have harg2 : (1 : ℝ) ^ 2 / s₂⁻¹ = s₂ := by field_simp [hs₂'.ne']
      have harg3 : u ^ 2 / (u ^ 2 / s₂) = s₂ := by field_simp [hs₂'.ne', hu0.ne']
      rw [harg1, harg2, harg3] at hpt
      have hcomb : a * (s₂⁻¹ * Gt s₂) + b * (u ^ 2 / s₂ * Gt s₂) = (u / s₂) * Gt s₂ := by
        linear_combination Gt s₂ * hfst
      rw [hcomb] at hpt
      exact le_of_mul_le_mul_left hpt (div_pos hu0 hs₂')
    exact ⟨hGconv, hGtmono⟩
  · intro ⟨hGconv, hGtmono⟩
    have hGtconv : ConvexOn ℝ (Ioi 0) Gt := by
      refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have h := hGconv.2 hx hy ha hb hab
      simp only [Gt, G, smul_eq_mul] at h ⊢
      linarith
    constructor
    · refine ⟨convex_positiveQuadrant, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ ?_⟩
      have hz₀1 : 0 < z₀.1 := mem_Ioi.mp hz₀.1
      have hz₀2 : 0 < z₀.2 := mem_Ioi.mp hz₀.2
      have hz₁1 : 0 < z₁.1 := mem_Ioi.mp hz₁.1
      have hz₁2 : 0 < z₁.2 := mem_Ioi.mp hz₁.2
      have hρ : 0 < a * z₀.1 + b * z₁.1 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hz₁1
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₀1) (mul_nonneg hb hz₁1.le)
      have hγ : 0 < a * z₀.2 + b * z₁.2 := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simp at hab; subst hab; simpa using hz₁2
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₀2) (mul_nonneg hb hz₁2.le)
      change Nfun 2 lam E (a * z₀.1 + b * z₁.1, a * z₀.2 + b * z₁.2) ≤
        a * Nfun 2 lam E z₀ + b * Nfun 2 lam E z₁
      rw [hN _ hρ _ hγ, hN _ hz₀1 _ hz₀2, hN _ hz₁1 _ hz₁2]
      have hsq : (a * z₀.2 + b * z₁.2) ^ 2 ≤ a * z₀.2 ^ 2 + b * z₁.2 ^ 2 := by
        nlinarith [sq_nonneg (z₀.2 - z₁.2), mul_nonneg ha hb]
      have hv : 0 < a * z₀.2 ^ 2 + b * z₁.2 ^ 2 := lt_of_lt_of_le (pow_pos hγ 2) hsq
      have hstep1 : Gt ((a * z₀.2 + b * z₁.2) ^ 2 / (a * z₀.1 + b * z₁.1)) ≤
          Gt ((a * z₀.2 ^ 2 + b * z₁.2 ^ 2) / (a * z₀.1 + b * z₁.1)) :=
        hGtmono (mem_Ioi.mpr (div_pos (pow_pos hγ 2) hρ)) (mem_Ioi.mpr (div_pos hv hρ))
          (div_le_div_of_nonneg_right hsq hρ.le)
      have hα : 0 ≤ a * z₀.1 / (a * z₀.1 + b * z₁.1) := div_nonneg (mul_nonneg ha hz₀1.le) hρ.le
      have hβ : 0 ≤ b * z₁.1 / (a * z₀.1 + b * z₁.1) := div_nonneg (mul_nonneg hb hz₁1.le) hρ.le
      have hαβ : a * z₀.1 / (a * z₀.1 + b * z₁.1) + b * z₁.1 / (a * z₀.1 + b * z₁.1) = 1 := by
        rw [← add_div, div_self hρ.ne']
      have hcomb : (a * z₀.2 ^ 2 + b * z₁.2 ^ 2) / (a * z₀.1 + b * z₁.1) =
          (a * z₀.1 / (a * z₀.1 + b * z₁.1)) * (z₀.2 ^ 2 / z₀.1) +
          (b * z₁.1 / (a * z₀.1 + b * z₁.1)) * (z₁.2 ^ 2 / z₁.1) := by
        field_simp [hρ.ne', hz₀1.ne', hz₁1.ne']
      have hstep2 := hGtconv.2 (mem_Ioi.mpr (div_pos (pow_pos hz₀2 2) hz₀1))
        (mem_Ioi.mpr (div_pos (pow_pos hz₁2 2) hz₁1)) hα hβ hαβ
      simp only [smul_eq_mul] at hstep2
      rw [← hcomb] at hstep2
      have htot := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hρ.le
      have eR : (a * z₀.1 + b * z₁.1) * (a * z₀.1 / (a * z₀.1 + b * z₁.1) * Gt (z₀.2 ^ 2 / z₀.1) +
          b * z₁.1 / (a * z₀.1 + b * z₁.1) * Gt (z₁.2 ^ 2 / z₁.1)) =
          a * (z₀.1 * Gt (z₀.2 ^ 2 / z₀.1)) + b * (z₁.1 * Gt (z₁.2 ^ 2 / z₁.1)) := by
        field_simp [hρ.ne']
      linarith [htot, eR]
    · intro γ hγ ρ hρ σ hσ hρσ
      have hρ' : 0 < ρ := mem_Ioi.mp hρ
      have hσ' : 0 < σ := mem_Ioi.mp hσ
      simp only [Nat.cast_ofNat, show ((2 : ℝ) - 1) = 1 by norm_num, one_mul]
      rw [hN _ hσ' _ hγ, hN _ hρ' _ hγ]
      have hle : (γ ^ 2 / σ) ^ 2 ≤ (γ ^ 2 / ρ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (sq_nonneg γ) hσ'.le)
          (div_le_div_of_nonneg_left (pow_nonneg hγ.le 2) hρ' hρσ) 2
      have hquot := quotient_mono_of_convexOn hconv h0 (pow_pos (div_pos (pow_pos hγ 2) hσ') 2) hle
      have hGquot : G (γ ^ 2 / σ) / (γ ^ 2 / σ) ≤ G (γ ^ 2 / ρ) / (γ ^ 2 / ρ) := by
        simpa [G, Gof2, div_div, sq] using hquot
      have hGtquot : Gt (γ ^ 2 / σ) / (γ ^ 2 / σ) ≤ Gt (γ ^ 2 / ρ) / (γ ^ 2 / ρ) := by
        simp only [Gt, sub_div, mul_div_cancel_right₀ _ (div_pos (pow_pos hγ 2) hσ').ne',
          mul_div_cancel_right₀ _ (div_pos (pow_pos hγ 2) hρ').ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hGtquot (pow_nonneg hγ.le 2)
      have e1 : γ ^ 2 * (Gt (γ ^ 2 / σ) / (γ ^ 2 / σ)) = σ * Gt (γ ^ 2 / σ) := by
        field_simp [hγ.ne', hσ'.ne']
      have e2 : γ ^ 2 * (Gt (γ ^ 2 / ρ) / (γ ^ 2 / ρ)) = ρ * Gt (γ ^ 2 / ρ) := by
        field_simp [hγ.ne', hρ'.ne']
      linarith [hmul, e1, e2]

variable {E E₁ : ℝ → ℝ}

/-- A first derivative suffices for the pointwise version of Theorem 4.3. -/
theorem lms_iff_first_derivative {lam : ℝ} (hc : ConvexOn ℝ (Ici 0) E) (hzero : E 0 = 0)
    (hd : ∀ x > 0, HasDerivAt E (E₁ x) x) :
    LMSCondition 2 lam E ↔ ConvexOn ℝ (Ioi 0) (Gof2 E) ∧
      ∀ s > 0, lam ≤ 2 * G1of2 E E₁ s := by
  rw [ex_d2_nonsmooth_iff hc hzero]
  apply and_congr_right
  intro _
  let H := fun s : ℝ ↦ Gof2 E s - lam / 2 * s
  have hder {s : ℝ} (hs : 0 < s) : HasDerivAt H (G1of2 E E₁ s - lam / 2) s := by
    have hline : HasDerivAt (fun x : ℝ ↦ lam / 2 * x) (lam / 2) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (lam / 2)
    exact (hasDerivAt_Gof2 hd hs).sub hline
  constructor
  · intro hm s hs
    have h : 0 ≤ derivWithin H (Ioi 0) s := hm.derivWithin_nonneg
    rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hs), (hder hs).deriv] at h
    linarith
  · intro hb
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun s hs ↦ (hder hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hder (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hpos : 0 < s := interior_subset hs
      change 0 ≤ deriv H s
      rw [(hder hpos).deriv]
      linarith [hb s hpos]

/-- All slopes between ordered positive arguments. -/
def secants (G : ℝ → ℝ) : Set ℝ :=
  {q | ∃ s t : ℝ, 0 < s ∧ s < t ∧ q = (G t - G s) / (t - s)}

private theorem secant_mem (G : ℝ → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (G t - G s) / (t - s) ∈ secants G := ⟨s, t, hs, hst, rfl⟩

private theorem secants_nonempty (G : ℝ → ℝ) : (secants G).Nonempty :=
  ⟨_, secant_mem G (s := 1) (t := 2) one_pos (by norm_num)⟩

private theorem secants_bounded {G : ℝ → ℝ} {K : NNReal}
    (hLip : LipschitzOnWith K G (Ioi 0)) : BddBelow (secants G) ∧ BddAbove (secants G) := by
  have hbounds : ∀ q ∈ secants G, -(K : ℝ) ≤ q ∧ q ≤ K := by
    rintro _ ⟨s, t, hs, hst, rfl⟩
    have h := hLip.dist_le_mul t (hs.trans hst) s hs
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)] at h
    have hr := abs_le.mp h
    constructor
    · apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
      linarith [hr.1]
    · exact (div_le_iff₀ (sub_pos.mpr hst)).mpr hr.2
  exact ⟨⟨-K, fun q hq ↦ (hbounds q hq).1⟩, ⟨K, fun q hq ↦ (hbounds q hq).2⟩⟩

/-- The dimension-two scalar condition is equivalent to convexity of G and a lower
bound on every secant. -/
theorem lms_iff_secants {lam : ℝ} (hc : ConvexOn ℝ (Ici 0) E) (hzero : E 0 = 0) :
    LMSCondition 2 lam E ↔ ConvexOn ℝ (Ioi 0) (Gof2 E) ∧
      ∀ q ∈ secants (Gof2 E), lam / 2 ≤ q := by
  rw [ex_d2_nonsmooth_iff hc hzero]
  apply and_congr_right
  intro _
  constructor
  · rintro hm _ ⟨s, t, hs, hst, rfl⟩
    have h := hm hs (hs.trans hst) hst.le
    dsimp at h
    apply (le_div_iff₀ (sub_pos.mpr hst)).mpr
    linarith
  · intro hb s hs t _ hst
    rcases hst.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have h := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hb _ (secant_mem _ hs hlt))
      dsimp
      linarith

/-- The infimum of the secant slopes gives the greatest scalar LMS constant. -/
theorem greatest_lms (hE : IsEnergyDensity E) (hG : ConvexOn ℝ (Ioi 0) (Gof2 E))
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    IsGreatest {lam : ℝ | LMSCondition 2 lam E} (2 * sInf (secants (Gof2 E))) := by
  constructor
  · apply (lms_iff_secants hE.convexOn hE.map_zero).mpr
    refine ⟨hG, fun q hq ↦ ?_⟩
    linarith [csInf_le (secants_bounded hLip).1 hq]
  · intro lam hlam
    have h := le_csInf (secants_nonempty _) ((lms_iff_secants hE.convexOn hE.map_zero).mp hlam).2
    linarith

private theorem scaled_quotient (s : ℝ) : Gof2 E s / s = E (s ^ 2) / s ^ 2 := by
  simp only [Gof2, div_div, pow_two]

private theorem quotient_mono (hE : IsEnergyDensity E) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Gof2 E s / s ≤ Gof2 E t / t := by
  rw [scaled_quotient, scaled_quotient]
  exact hE.quotient_mono (sq_pos_of_pos hs) (sq_le_sq' (by linarith) hst)

/-- The supremum of the secant slopes of G equals the recession slope of E. -/
theorem recession (hE : IsEnergyDensity E) (hG : ConvexOn ℝ (Ioi 0) (Gof2 E))
    {K : NNReal} (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    slopeInf E = ((sSup (secants (Gof2 E)) : ℝ) : EReal) := by
  let M := sSup (secants (Gof2 E))
  have hub := (secants_bounded hLip).2
  have hup : slopeInf E ≤ (M : EReal) := by
    apply slopeInf_le_coe_iff.mpr
    intro c hc
    let s := Real.sqrt c
    have hs : 0 < s := Real.sqrt_pos.mpr hc
    have hst : s < 2 * s := by linarith
    have hq := (div_le_div_iff₀ hs (hs.trans hst)).mp (quotient_mono hE hs hst.le)
    have hdbl : 2 * Gof2 E s ≤ Gof2 E (2 * s) := by
      apply le_of_mul_le_mul_right _ hs
      linarith only [hq]
    have hsec : (Gof2 E (2 * s) - Gof2 E s) / (2 * s - s) ≤ M :=
      le_csSup hub (secant_mem _ hs hst)
    have hlin := (div_le_iff₀ (sub_pos.mpr hst)).mp hsec
    have hGs : Gof2 E s ≤ M * s := by linarith only [hdbl, hlin]
    have hsquare : s ^ 2 = c := Real.sq_sqrt hc.le
    have hEs := (div_le_iff₀ hs).mp hGs
    calc
      E c = E (s ^ 2) := congrArg E hsquare.symm
      _ ≤ M * s * s := hEs
      _ = M * c := by rw [← hsquare]; ring
  let L := (slopeInf E).toReal
  have hL : (L : EReal) = slopeInf E :=
    EReal.coe_toReal (lt_of_le_of_lt hup (EReal.coe_lt_top _)).ne (bot_lt_slopeInf E).ne'
  have hgrowth {s : ℝ} (hs : 0 < s) : Gof2 E s ≤ L * s := by
    apply (div_le_iff₀ hs).mpr
    have h := slopeInf_le_coe_iff.mp hL.ge (s ^ 2) (sq_pos_of_pos hs)
    linarith only [h]
  apply le_antisymm hup
  rw [← hL, EReal.coe_le_coe_iff]
  apply csSup_le (secants_nonempty _)
  rintro q ⟨s, t, hs, hst, heq⟩
  by_contra! hLq
  obtain ⟨u, hu⟩ := exists_gt (max t ((q * s - Gof2 E s) / (q - L)))
  have htu := (le_max_left _ _).trans_lt hu
  have hu₀ := (hs.trans hst).trans htu
  have hsec := hG.secant_mono_aux2 hs hu₀ hst htu
  rw [← heq] at hsec
  have hlow := (le_div_iff₀ (sub_pos.mpr (hst.trans htu))).mp hsec
  have hbig := (div_lt_iff₀ (sub_pos.mpr hLq)).mp ((le_max_right _ _).trans_lt hu)
  linarith only [hlow, hbig, hgrowth hu₀]

/-- The transferred rate vanishes exactly for the square-root affine family. -/
theorem zero_iff_sqrt (hE : IsEnergyDensity E) {K : NNReal}
    (hLip : LipschitzOnWith K (Gof2 E) (Ioi 0)) :
    let Q := secants (Gof2 E)
    2 * (sInf Q - sSup Q) = 0 ↔
      ∃ α β : ℝ, 0 ≤ α ∧ ∀ c ≥ 0, E c = -α * Real.sqrt c + β * c := by
  intro Q
  obtain ⟨hb, ha⟩ := secants_bounded hLip
  constructor
  · intro hz
    let β := sSup Q
    have heq : sInf Q = β := by dsimp [β]; linarith only [hz]
    have hsec {s t : ℝ} (hs : 0 < s) (hst : s < t) :
        Gof2 E t - Gof2 E s = β * (t - s) := by
      have hmem := secant_mem (Gof2 E) hs hst
      have hb' : β ≤ (Gof2 E t - Gof2 E s) / (t - s) := heq ▸ csInf_le hb hmem
      have ht' := le_csSup ha hmem
      exact (div_eq_iff (sub_ne_zero.mpr hst.ne')).mp (le_antisymm ht' hb')
    let α := β - Gof2 E 1
    have hform {s : ℝ} (hs : 0 < s) : Gof2 E s = β * s - α := by
      dsimp only [α]
      rcases lt_trichotomy s 1 with h | rfl | h
      · linarith only [hsec hs h]
      · ring
      · linarith only [hsec one_pos h]
    have hsign := quotient_mono hE (s := 1) (t := 2) one_pos (by norm_num)
    rw [hform one_pos, hform (by norm_num : (0 : ℝ) < 2)] at hsign
    refine ⟨α, β, by linarith, fun c hc ↦ ?_⟩
    rcases hc.eq_or_lt with rfl | hc
    · simp [hE.map_zero]
    have h := (div_eq_iff (Real.sqrt_pos.mpr hc).ne').mp (hform (Real.sqrt_pos.mpr hc))
    rw [Real.sq_sqrt hc.le] at h
    calc
      E c = (β * Real.sqrt c - α) * Real.sqrt c := h
      _ = -α * Real.sqrt c + β * c := by
        linear_combination β * (Real.mul_self_sqrt hc.le)
  · rintro ⟨α, β, _, he⟩
    have hf {s : ℝ} (hs : 0 < s) : Gof2 E s = β * s - α := by
      rw [Gof2, he _ (sq_nonneg s), Real.sqrt_sq hs.le, div_eq_iff hs.ne']
      ring
    have hsub : ∀ q ∈ Q, q = β := by
      rintro q ⟨s, t, hs, hst, rfl⟩
      rw [hf hs, hf (hs.trans hst), div_eq_iff (sub_ne_zero.mpr hst.ne')]
      ring
    obtain ⟨q, hq⟩ := secants_nonempty (Gof2 E)
    have hβ : β ∈ Q := hsub q hq ▸ hq
    have hQ : Q = {β} := Set.Subset.antisymm (fun q hq ↦ hsub q hq)
      (Set.singleton_subset_iff.mpr hβ)
    simp [hQ]

end EVIPaper.Sec4.NonsmoothSecants
