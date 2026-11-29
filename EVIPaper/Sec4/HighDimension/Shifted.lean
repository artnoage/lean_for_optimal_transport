module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.ShiftedPowers
public import Mathlib.Tactic

/-! Sharp shifted powers and the entropy threshold through dimension nineteen.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec4.HighDimension

open Set Real EVIPaper.Sec2 EVIPaper.Sec4

/-! ### Part 1: Exact Dimension Monotonicity Identity -/

theorem Fq_dim_identity {d₁ d₂ : ℕ} (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    Qq d₂ E E1 E2 u * Fq d₁ lam E E1 E2 u - Qq d₁ E E1 E2 u * Fq d₂ lam E E1 E2 u =
      ((d₂ : ℝ) - (d₁ : ℝ)) * Rq E E1 u * (2 * Aq E2 u - Rq E E1 u) ^ 2 := by
  simp only [Fq, Qq]
  ring

theorem Fq_dim_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u : ℝ}
    (hR : 0 ≤ Rq E E1 u) (hQ1 : 0 < Qq d₁ E E1 E2 u) (hQ2 : 0 < Qq d₂ E E1 E2 u)
    (hF2 : 0 ≤ Fq d₂ lam E E1 E2 u) :
    0 ≤ Fq d₁ lam E E1 E2 u := by
  have hid := Fq_dim_identity (d₁ := d₁) (d₂ := d₂) lam E E1 E2 u
  have hd' : (0 : ℝ) ≤ (d₂ : ℝ) - (d₁ : ℝ) := sub_nonneg.2 (by exact_mod_cast hd)
  have hrhs : 0 ≤ ((d₂ : ℝ) - (d₁ : ℝ)) * Rq E E1 u * (2 * Aq E2 u - Rq E E1 u) ^ 2 := by positivity
  have h1 : 0 ≤ Qq d₁ E E1 E2 u * Fq d₂ lam E E1 E2 u := mul_nonneg hQ1.le hF2
  have h2 : 0 ≤ Qq d₂ E E1 E2 u * Fq d₁ lam E E1 E2 u := by linarith
  exact nonneg_of_mul_nonneg_right h2 hQ2

theorem Fq_dim_neg_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u : ℝ}
    (hR : 0 ≤ Rq E E1 u) (hQ1 : 0 < Qq d₁ E E1 E2 u) (hQ2 : 0 < Qq d₂ E E1 E2 u)
    (hF1 : Fq d₁ lam E E1 E2 u < 0) :
    Fq d₂ lam E E1 E2 u < 0 := by
  by_contra! hF2
  exact not_lt.2 (Fq_dim_mono hd hR hQ1 hQ2 hF2) hF1

/-! ### Part 2: Global Sharp-Exponent Lower Bound for Shifted Powers (Theorem A.1) -/

/-- The auxiliary residual `Θ_q(u) = (A - q R)/q = 1 - (2 - q)(1+u)^{q-1} + (1 - q)(1+u)^{q-2}`. -/
noncomputable def thetaQ (q u : ℝ) : ℝ :=
  1 - (2 - q) * (1 + u) ^ (q - 1) + (1 - q) * (1 + u) ^ (q - 2)

theorem shA_sub_q_shR_eq (q u : ℝ) (hu : 0 < u) :
    shA q u - q * shR q u = q * thetaQ q u := by
  have hrel := shifted_power_relations q u (by linarith)
  simp only [shA, shR, thetaQ]
  rw [hrel.1, hrel.2]
  ring

theorem thetaQ_ge_sq {q u : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 < u) :
    (1 - q) ^ 2 * (u / (1 + u)) ^ 2 ≤ thetaQ q u := by
  have hw : 0 < 1 + u := by linarith
  set s : ℝ := u / (1 + u)
  have hs0 : 0 < s := div_pos hu hw
  have hs1 : s < 1 := (div_lt_one hw).2 (by linarith)
  have h1ms : 1 - s = (1 + u)⁻¹ := by simp only [s]; field_simp; ring
  have hpow1 : (1 + u) ^ (q - 1) = (1 - s) ^ (1 - q) := by
    rw [h1ms, Real.inv_rpow hw.le, ← Real.rpow_neg hw.le]
    congr 1; ring
  have hpow2 : (1 + u) ^ (q - 2) = (1 - s) ^ (1 - q) * (1 - s) := by
    rw [← hpow1, h1ms]
    have : (1 + u) ^ (q - 1) * (1 + u)⁻¹ = (1 + u) ^ (q - 2) := by
      rw [← Real.rpow_neg_one (1 + u), ← Real.rpow_add hw]; congr 1; ring
    exact this.symm
  have hrew : thetaQ q u = 1 - (1 - s) ^ (1 - q) * (1 + (1 - q) * s) := by
    simp only [thetaQ, hpow1, hpow2]; ring
  -- Weighted AM-GM: (1 - s)^(1 - q) * 1^q ≤ (1 - q) * (1 - s) + q * 1 = 1 - (1 - q) * s.
  have hber : (1 - s) ^ (1 - q) ≤ 1 - (1 - q) * s := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - q by linarith) hq0.le
      (show 0 ≤ 1 - s by linarith) zero_le_one (by ring : (1 - q) + q = 1)
    have hgm' : (1 - s) ^ (1 - q) ≤ (1 - q) * (1 - s) + q := by
      simpa [Real.one_rpow] using hgm
    linarith
  rw [hrew]
  have hpos : 0 ≤ 1 + (1 - q) * s := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hber hpos
  nlinarith

/-- Closed-form global lower bound `Λ_bound(d, q)` with the sharp blow-up exponent `-(2q - 1)/q`. -/
noncomputable def lamBound (d : ℕ) (q : ℝ) : ℝ :=
  let ε := q - ((d : ℝ) - 1) / (d : ℝ);
  let θ := (1 - q) / q;
  (-2 * q) - max ((d : ℝ) - 4 * q) 0 * (1 - q) / ((d : ℝ) * q ^ (2 * θ)) *
    ((2 * q - 1) / (q * ε)) ^ ((2 * q - 1) / q)

/-- **Theorem A.1(a) (Global Sharp-Exponent Bound).**
For every `d ≥ 3` and every `q ∈ ((d-1)/d, 1)`, `E_q(c) = 1 - (1 + c)^q` satisfies
`LMSCondition d (lamBound d q) (shifted q)`, improving Theorem `ex:shifted`(a) from
`ε⁻¹` to the exact blow-up exponent `ε^{-(2q-1)/q} ~ ε^{-(d-2)/(d-1)}`. -/
theorem shifted_global_sharp_bound {d : ℕ} (hd : 3 ≤ d) {q : ℝ}
    (hq_lo : ((d : ℝ) - 1) / (d : ℝ) < q) (hq_hi : q < 1) :
    LMSCondition d (lamBound d q) (shifted q) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_half : 1 / 2 < q := by
    have : (1 / 2 : ℝ) < ((d : ℝ) - 1) / (d : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hd_pos]; linarith
    linarith
  have hq0 : 0 < q := by linarith
  have h1mq : 0 < 1 - q := by linarith
  have h2q1 : 0 < 2 * q - 1 := by linarith
  set ε : ℝ := q - ((d : ℝ) - 1) / (d : ℝ)
  have hε : 0 < ε := sub_pos.2 hq_lo
  set θ : ℝ := (1 - q) / q
  have hθ0 : 0 < θ := div_pos h1mq hq0
  have h1mθ : 1 - θ = (2 * q - 1) / q := by simp only [θ]; field_simp; ring
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; positivity
  have h1pθ : 1 + θ = 1 / q := by simp only [θ]; field_simp; ring
  refine ex_reduced_sufficient (by omega) (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith)) (fun u hu => ?_) (fun u hu => ?_)
  · rw [Rq_shifted]
    exact mul_nonneg (by linarith) (shR_pos hq0 hq_hi hu).le
  · have hRpos : 0 < shR q u := shR_pos hq0 hq_hi hu
    have hTh_pos : 0 < thetaQ q u :=
      lt_of_lt_of_le (by positivity) (thetaQ_ge_sq hq0 hq_hi hu)
    have hA_eq : shA q u = q * shR q u + q * thetaQ q u := by
      linarith [shA_sub_q_shR_eq q u hu]
    have hQ_eq : Qq d (shifted q) (shifted1 q) (shifted2 q) u =
        (d : ℝ) * (q * thetaQ q u + ε * shR q u) := by
      simp only [Qq, Rq_shifted, Aq_shifted, hA_eq, ε]
      field_simp; ring
    have hQpos : 0 < Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
      rw [hQ_eq]; positivity
    have hF_nonneg : 0 ≤ Fq d (lamBound d q) (shifted q) (shifted1 q) (shifted2 q) u := by
      simp only [Fq, Rq_shifted, Aq_shifted]
      rw [hQ_eq]
      -- Lower bound 2 * shifted1 q u - lamBound d q ≥ C_pen := (-2*q - lamBound d q)
      set pen : ℝ := max ((d : ℝ) - 4 * q) 0 * (1 - q) / ((d : ℝ) * q ^ (2 * θ)) *
        ((2 * q - 1) / (q * ε)) ^ ((2 * q - 1) / q)
      have hlam_eq : lamBound d q = -2 * q - pen := rfl
      have hEp_ge : -q ≤ shifted1 q u := by
        simp only [shifted1]
        have hle1 : (1 + u) ^ (q - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        nlinarith
      have h2Ep : pen ≤ 2 * shifted1 q u - lamBound d q := by linarith
      have hnum_le : shR q u * ((d : ℝ) * shR q u - 4 * shA q u) ≤
          max ((d : ℝ) - 4 * q) 0 * shR q u ^ 2 := by
        have h1 : (d : ℝ) * shR q u - 4 * shA q u =
            ((d : ℝ) - 4 * q) * shR q u - 4 * q * thetaQ q u := by linarith [hA_eq]
        rw [h1]
        have h2 : ((d : ℝ) - 4 * q) * shR q u - 4 * q * thetaQ q u ≤
            max ((d : ℝ) - 4 * q) 0 * shR q u := by
          have : 0 ≤ 4 * q * thetaQ q u := by positivity
          nlinarith [le_max_left ((d : ℝ) - 4 * q) 0]
        nlinarith
      -- It suffices to show max(d - 4q, 0) * R^2 ≤ pen * d * u * (q * Θ + ε * R)!
      suffices hmain : max ((d : ℝ) - 4 * q) 0 * shR q u ^ 2 ≤
          pen * ((d : ℝ) * (q * thetaQ q u + ε * shR q u) * u) by
        have hpos_du : 0 ≤ (d : ℝ) * (q * thetaQ q u + ε * shR q u) * u := by positivity
        have hstep := mul_le_mul_of_nonneg_left h2Ep hpos_du
        linarith
      -- Apply weighted AM-GM to q * Θ + ε * R with weights θ and 1 - θ:
      have hamgm : (q * thetaQ q u / θ) ^ θ * (ε * shR q u / (1 - θ)) ^ (1 - θ) ≤
          q * thetaQ q u + ε * shR q u := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1mθ_pos.le
          (show 0 ≤ q * thetaQ q u / θ by positivity)
          (show 0 ≤ ε * shR q u / (1 - θ) by positivity) (by ring : θ + (1 - θ) = 1)
        have h1 : θ * (q * thetaQ q u / θ) = q * thetaQ q u := mul_div_cancel₀ _ hθ0.ne'
        have h2 : (1 - θ) * (ε * shR q u / (1 - θ)) = ε * shR q u := mul_div_cancel₀ _ h1mθ_pos.ne'
        linarith
      -- Key 3-line bound: R^{1/q} / (u * Θ^θ) ≤ (1 - q)^{1 - θ}
      have hR_lt : shR q u ≤ (1 - q) * u ^ 2 * (1 + u) ^ (q - 2) := by
        have h1 : q * shR q u ≤ shA q u := by linarith [hA_eq, mul_pos hq0 hTh_pos]
        simp only [shA] at h1
        nlinarith
      have hTh_ge := thetaQ_ge_sq hq0 hq_hi hu
      have hR_ratio : shR q u ^ (1 / q) ≤ (1 - q) ^ (1 - θ) * u * thetaQ q u ^ θ := by
        have hw : 0 < 1 + u := by linarith
        have h1 : shR q u ^ (1 / q) ≤ ((1 - q) * u ^ 2 * (1 + u) ^ (q - 2)) ^ (1 / q) :=
          Real.rpow_le_rpow hRpos.le hR_lt (by positivity)
        have h2 : ((1 - q) ^ 2 * (u / (1 + u)) ^ 2) ^ θ ≤ thetaQ q u ^ θ :=
          Real.rpow_le_rpow (by positivity) hTh_ge hθ0.le
        have hRHS_eq : (1 - q) ^ (1 - θ) * u * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2) ^ θ =
            ((1 - q) * u ^ 2 * (1 + u) ^ (q - 2)) ^ (1 / q) * ((1 + u) / u) := by
          rw [div_pow, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.div_rpow (sq_nonneg u) (sq_nonneg (1 + u))]
          simp only [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1mq.le,
            ← Real.rpow_mul hu.le, ← Real.rpow_mul hw.le]
          have e1 : (1 - θ) + 2 * θ = 1 / q := by simp only [θ]; field_simp; ring
          have e2 : 1 + 2 * θ + 1 = 2 * (1 / q) := by simp only [θ]; field_simp; ring
          have e3 : (q - 2) * (1 / q) + 1 = -(2 * θ) := by simp only [θ]; field_simp; ring
          have hp1 : (1 - q) ^ (1 - θ) * (1 - q) ^ (2 * θ) = (1 - q) ^ (1 / q) := by
            rw [← Real.rpow_add h1mq, e1]
          have hp2 : u ^ (2 * (1 / q)) / u = u * u ^ (2 * θ) := by
            have : u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
            nth_rw 2 [this]; nth_rw 3 [this]
            rw [← Real.rpow_sub hu, ← Real.rpow_add hu]
            congr 1; linarith
          have hp3 : (1 + u) ^ ((q - 2) * (1 / q)) * (1 + u) = ((1 + u) ^ (2 * θ))⁻¹ := by
            have : (1 + u) = (1 + u) ^ (1 : ℝ) := (Real.rpow_one _).symm
            nth_rw 2 [this]
            rw [← Real.rpow_add hw, e3, Real.rpow_neg hw.le]
          calc (1 - q) ^ (1 - θ) * u * ((1 - q) ^ (2 * θ) * (u ^ (2 * θ) / (1 + u) ^ (2 * θ)))
              = ((1 - q) ^ (1 - θ) * (1 - q) ^ (2 * θ)) * (u * u ^ (2 * θ)) *
                ((1 + u) ^ (2 * θ))⁻¹ := by ring
            _ = (1 - q) ^ (1 / q) * (u ^ (2 * (1 / q)) / u) *
                ((1 + u) ^ ((q - 2) * (1 / q)) * (1 + u)) := by rw [hp1, ← hp2, ← hp3]
            _ = _ := by ring
        have hge1 : 1 ≤ (1 + u) / u := by rw [one_le_div hu]; linarith
        calc shR q u ^ (1 / q)
            ≤ ((1 - q) * u ^ 2 * (1 + u) ^ (q - 2)) ^ (1 / q) := h1
          _ ≤ ((1 - q) * u ^ 2 * (1 + u) ^ (q - 2)) ^ (1 / q) * ((1 + u) / u) :=
              le_mul_of_one_le_right (by positivity) hge1
          _ = (1 - q) ^ (1 - θ) * u * ((1 - q) ^ 2 * (u / (1 + u)) ^ 2) ^ θ := hRHS_eq.symm
          _ ≤ (1 - q) ^ (1 - θ) * u * thetaQ q u ^ θ := by gcongr
      -- Multiply hR_ratio by R^{1-θ} and combine with hamgm!
      have hR2 : shR q u ^ 2 = shR q u ^ (1 / q) * shR q u ^ (1 - θ) := by
        rw [← Real.rpow_add hRpos, ← Real.rpow_natCast _ 2]
        congr 1; simp only [h1mθ]; field_simp; ring
      have hcoef : max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 - θ) =
          pen * (d : ℝ) * (q / θ) ^ θ * (ε / (1 - θ)) ^ (1 - θ) := by
        simp only [pen, ← h1mθ]
        rw [Real.div_rpow hq0.le hθ0.le, Real.div_rpow hε.le h1mθ_pos.le,
          Real.div_rpow h2q1.le (by positivity),
          Real.mul_rpow hq0.le hε.le]
        have hθ_eq : θ ^ θ = (1 - q) ^ θ / q ^ θ := by
          simp only [θ]; exact Real.div_rpow h1mq.le hq0.le _
        have h1mθ_eq : (1 - θ) ^ (1 - θ) = (2 * q - 1) ^ (1 - θ) / q ^ (1 - θ) := by
          rw [h1mθ]; exact Real.div_rpow h2q1.le hq0.le _
        have hq_2θ : q ^ (2 * θ) = q ^ θ * q ^ θ := by
          rw [← Real.rpow_add hq0]; congr 1; ring
        have h1mq_sum : (1 - q) ^ (1 - θ) * (1 - q) ^ θ = 1 - q := by
          rw [← Real.rpow_add h1mq, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
        rw [hθ_eq, h1mθ_eq, hq_2θ]
        have hne1 : (d : ℝ) ≠ 0 := hd_pos.ne'
        have hne2 : q ^ θ ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
        have hne3 : q ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
        have hne4 : ε ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
        have hne5 : (1 - q) ^ θ ≠ 0 := (Real.rpow_pos_of_pos h1mq _).ne'
        have hne6 : (2 * q - 1) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos h2q1 _).ne'
        field_simp
        have hq21 : q * 2 - 1 = 2 * q - 1 := by ring
        rw [hq21, mul_div_cancel_right₀ _ hne6, mul_assoc, h1mq_sum]
      have hamgm_exp : (q / θ) ^ θ * (ε / (1 - θ)) ^ (1 - θ) * (thetaQ q u ^ θ * shR q u ^ (1 - θ)) ≤
          q * thetaQ q u + ε * shR q u := by
        have h1 : (q * thetaQ q u / θ) ^ θ = (q / θ) ^ θ * thetaQ q u ^ θ := by
          rw [mul_div_right_comm, Real.mul_rpow (by positivity) hTh_pos.le]
        have h2 : (ε * shR q u / (1 - θ)) ^ (1 - θ) = (ε / (1 - θ)) ^ (1 - θ) * shR q u ^ (1 - θ) := by
          rw [mul_div_right_comm, Real.mul_rpow (by positivity) hRpos.le]
        rw [h1, h2] at hamgm
        linarith
      calc max ((d : ℝ) - 4 * q) 0 * shR q u ^ 2
          = max ((d : ℝ) - 4 * q) 0 * (shR q u ^ (1 / q) * shR q u ^ (1 - θ)) := by rw [hR2]
        _ ≤ max ((d : ℝ) - 4 * q) 0 * (((1 - q) ^ (1 - θ) * u * thetaQ q u ^ θ) * shR q u ^ (1 - θ)) := by
            gcongr
        _ = (max ((d : ℝ) - 4 * q) 0 * (1 - q) ^ (1 - θ)) * (thetaQ q u ^ θ * shR q u ^ (1 - θ)) * u := by
            ring
        _ = pen * (d : ℝ) * ((q / θ) ^ θ * (ε / (1 - θ)) ^ (1 - θ) *
              (thetaQ q u ^ θ * shR q u ^ (1 - θ))) * u := by
            rw [hcoef]; ring
        _ ≤ pen * (d : ℝ) * (q * thetaQ q u + ε * shR q u) * u := by
            have hpen_nn : 0 ≤ pen := by positivity
            gcongr
        _ = pen * ((d : ℝ) * (q * thetaQ q u + ε * shR q u) * u) := by ring
    refine ⟨hQpos.le, hF_nonneg, ?_⟩
    -- Third condition Tq ≥ 0 follows automatically from Q > 0 and F ≥ 0!
    have hdet := det_Bform (d := d) (lam := lamBound d q) (E := shifted q)
      (E1 := shifted1 q) (E2 := shifted2 q) (u := u) (by omega)
    have hcoeff : Aq (shifted2 q) u - ((d : ℝ) - 1) / (d : ℝ) * Rq (shifted q) (shifted1 q) u =
        Qq d (shifted q) (shifted1 q) (shifted2 q) u / (d : ℝ) := by
      simp only [Qq]; field_simp
    rw [hcoeff] at hdet
    have hprod : 0 ≤ Qq d (shifted q) (shifted1 q) (shifted2 q) u / (d : ℝ) *
        Tq (lamBound d q) (shifted1 q) (shifted2 q) u := by
      have : 0 ≤ Fq d (lamBound d q) (shifted q) (shifted1 q) (shifted2 q) u / (4 * (d : ℝ)) :=
        div_nonneg hF_nonneg (by positivity)
      nlinarith [sq_nonneg (Aq (shifted2 q) u - Rq (shifted q) (shifted1 q) u / 2)]
    exact nonneg_of_mul_nonneg_right hprod (div_pos hQpos hd_pos)

/-! ### Part 3: Critical Dimension `d = 19` vs `d = 20` for Shifted Entropy & Shifted Powers (Theorem A.2) -/

/-- Shifted Boltzmann entropy `E_ent(c) = (1 + c) log(1 + c) - c`. -/
noncomputable def shiftedEntropy (c : ℝ) : ℝ := (1 + c) * Real.log (1 + c) - c
noncomputable def shiftedEntropy1 (c : ℝ) : ℝ := Real.log (1 + c)
noncomputable def shiftedEntropy2 (c : ℝ) : ℝ := (1 + c)⁻¹

theorem hasDerivAt_shiftedEntropy {c : ℝ} (hc : -1 < c) :
    HasDerivAt shiftedEntropy (shiftedEntropy1 c) c := by
  have hw : 0 < 1 + c := by linarith
  have h1 : HasDerivAt (fun x => 1 + x) 1 c := (hasDerivAt_id c).const_add 1
  have h2 : HasDerivAt (fun x => Real.log (1 + x)) (1 + c)⁻¹ c := by
    simpa using h1.log hw.ne'
  exact ((h1.mul h2).sub (hasDerivAt_id c)).congr_deriv (by simp [shiftedEntropy1, hw.ne'])

theorem hasDerivAt_shiftedEntropy1 {c : ℝ} (hc : -1 < c) :
    HasDerivAt shiftedEntropy1 (shiftedEntropy2 c) c := by
  have hw : 0 < 1 + c := by linarith
  show HasDerivAt (fun x => Real.log (1 + x)) (1 + c)⁻¹ c
  simpa using ((hasDerivAt_id c).const_add 1).log hw.ne'

/-- Exact polynomial identity for `F_0` of shifted Boltzmann entropy (`(1 + u) F_0 = P_d(u, log(1+u))`). -/
theorem Fq_shiftedEntropy_eq (d : ℕ) {u : ℝ} (hu : 0 < u) :
    (1 + u) * Fq d 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u =
      u ^ 3 * (2 * Real.log (1 + u) - ((d : ℝ) - 4)) +
      u ^ 2 * (2 * ((d : ℝ) - 1) * Real.log (1 + u) ^ 2 - 2 * Real.log (1 + u) - (d : ℝ)) +
      u * (((d : ℝ) - 2) * Real.log (1 + u) ^ 2 + 2 * (d : ℝ) * Real.log (1 + u)) -
      (d : ℝ) * Real.log (1 + u) ^ 2 := by
  have hw : (1 + u) ≠ 0 := by linarith
  simp only [Fq, Qq, Aq, Rq, shiftedEntropy, shiftedEntropy1, shiftedEntropy2]
  field_simp
  ring

private theorem Rq_shiftedEntropy_pos {u : ℝ} (hu : 0 < u) :
    0 < Rq shiftedEntropy shiftedEntropy1 u := by
  simp only [Rq, shiftedEntropy, shiftedEntropy1]
  have hlog : Real.log (1 + u) < u := by
    have h1 := Real.log_lt_sub_one_of_pos (show 0 < 1 + u by linarith) (by linarith)
    linarith
  linarith

private theorem Qq_shiftedEntropy_pos (d : ℕ) (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    0 < Qq d shiftedEntropy shiftedEntropy1 shiftedEntropy2 u := by
  have hw : 0 < 1 + u := by linarith
  simp only [Qq, Aq, Rq, shiftedEntropy, shiftedEntropy1, shiftedEntropy2]
  -- A - R = log(1 + u) - u/(1 + u) > 0 since log(1 + u) = -log(1/(1+u)) > 1 - 1/(1+u) = u/(1+u)!
  have hAR : u - Real.log (1 + u) < u ^ 2 * (1 + u)⁻¹ := by
    have hinv : 0 < (1 + u)⁻¹ := inv_pos.2 hw
    have hlog := Real.log_lt_sub_one_of_pos hinv (by
      intro h; have : 1 + u = 1 := inv_eq_one.1 h; linarith)
    rw [Real.log_inv] at hlog
    have h1 : u / (1 + u) < Real.log (1 + u) := by
      have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
      linarith
    have h2 : u - u / (1 + u) = u ^ 2 * (1 + u)⁻¹ := by field_simp; ring
    linarith
  have hR : 0 < u - Real.log (1 + u) := by
    have := Rq_shiftedEntropy_pos hu
    simp only [Rq, shiftedEntropy, shiftedEntropy1] at this; linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub : (d : ℝ) * (u ^ 2 * (1 + u)⁻¹) - ((d : ℝ) - 1) * (u - Real.log (1 + u)) =
      (d : ℝ) * (u ^ 2 * (1 + u)⁻¹ - (u - Real.log (1 + u))) + (u - Real.log (1 + u)) := by ring
  nlinarith

/-- Elementary rational bounds on `exp 1`: `2.7182 < exp 1 < 2.7183`. -/
private theorem exp_one_bounds : (27182 / 10000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 27183 / 10000 := by
  constructor
  · exact lt_trans (by norm_num) Real.exp_one_gt_d9
  · exact lt_trans Real.exp_one_lt_d9 (by norm_num)

private theorem exp_13_bounds : (3 : ℝ) < Real.exp (13 / 10) ∧ Real.exp (13 / 10) < 39 / 10 := by
  have he_lo := exp_one_bounds.1
  have he_hi := exp_one_bounds.2
  have hsplit : Real.exp (13 / 10) = Real.exp 1 * Real.exp (3 / 10) := by
    rw [← Real.exp_add]; norm_num
  have h3_lo : (13 / 10 : ℝ) ≤ Real.exp (3 / 10) := by linarith [Real.add_one_le_exp (3 / 10 : ℝ)]
  have h3_hi : Real.exp (3 / 10) ≤ 10 / 7 := by
    have hneg : (7 / 10 : ℝ) ≤ Real.exp (-(3 / 10)) := by linarith [Real.add_one_le_exp (-(3 / 10) : ℝ)]
    rw [Real.exp_neg] at hneg
    have hinv := (le_inv_comm₀ (by norm_num) (Real.exp_pos (3 / 10))).1 hneg
    linarith
  rw [hsplit]
  constructor <;> nlinarith

private theorem exp_6_bounds : (4033 / 10 : ℝ) < Real.exp 6 ∧ Real.exp 6 < 4035 / 10 := by
  have he_lo := exp_one_bounds.1
  have he_hi := exp_one_bounds.2
  rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  constructor
  · calc (4033 / 10 : ℝ) < (27182 / 10000 : ℝ) ^ 6 := by norm_num
      _ < Real.exp 1 ^ 6 := by gcongr
  · calc Real.exp 1 ^ 6 < (27183 / 10000 : ℝ) ^ 6 := by gcongr
      _ < 4035 / 10 := by norm_num

private theorem exp_4_hi : Real.exp 4 < 55 := by
  rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  calc Real.exp 1 ^ 4 < (27183 / 10000 : ℝ) ^ 4 := by gcongr; exact exp_one_bounds.2
    _ < 55 := by norm_num

private theorem exp_61_lo : (443 : ℝ) < Real.exp (61 / 10) := by
  have hsplit : Real.exp (61 / 10) = Real.exp 6 * Real.exp (1 / 10) := by
    rw [← Real.exp_add]; norm_num
  have h6 := exp_6_bounds.1
  have h1 : (11 / 10 : ℝ) ≤ Real.exp (1 / 10) := by linarith [Real.add_one_le_exp (1 / 10 : ℝ)]
  rw [hsplit]; nlinarith

/-- Key lower envelope positivity for `d = 19` shifted entropy on `L > 1.3`. -/
private theorem ent_h_pos {L : ℝ} (hLsmall : 13 / 10 < L) :
    0 < (2 * L - 15) + (36 * L ^ 2 - 4 * L - 4) * Real.exp (-L) := by
  let h : ℝ → ℝ := fun x => (2 * x - 15) + (36 * x ^ 2 - 4 * x - 4) * Real.exp (-x)
  let h1 : ℝ → ℝ := fun x => 2 - 4 * x * (9 * x - 19) * Real.exp (-x)
  let h2 : ℝ → ℝ := fun x => 4 * (9 * x ^ 2 - 37 * x + 19) * Real.exp (-x)
  have hh_d : ∀ x : ℝ, HasDerivAt h (h1 x) x := by
    intro x
    have ha : HasDerivAt (fun t => 2 * t - 15) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).sub_const 15
    have hb : HasDerivAt (fun t => 36 * t ^ 2 - 4 * t - 4) (72 * x - 4) x := by
      have hp : HasDerivAt (fun t => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      exact (((hp.const_mul 36).sub ((hasDerivAt_id x).const_mul 4)).sub_const 4).congr_deriv (by ring)
    have he : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact (ha.add (hb.mul he)).congr_deriv (by simp only [h1]; ring)
  have hh1_d : ∀ x : ℝ, HasDerivAt h1 (h2 x) x := by
    intro x
    have hp : HasDerivAt (fun t => 4 * t * (9 * t - 19)) (72 * x - 76) x := by
      have h1' : HasDerivAt (fun t => 4 * t) 4 x := by simpa using (hasDerivAt_id x).const_mul 4
      have h2' : HasDerivAt (fun t => 9 * t - 19) 9 x := by
        simpa using ((hasDerivAt_id x).const_mul 9).sub_const 19
      exact (h1'.mul h2').congr_deriv (by ring)
    have he : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    exact ((hp.mul he).const_sub 2).congr_deriv (by simp only [h2]; ring)
  have he6_lo := exp_6_bounds.1
  have he6_hi := exp_6_bounds.2
  have he4_hi := exp_4_hi
  have he13_hi := exp_13_bounds.2
  have he61_lo := exp_61_lo
  have hh_13 : 0 < h (13 / 10) := by
    simp only [h, Real.exp_neg]
    have hinv : (10 / 39 : ℝ) < (Real.exp (13 / 10))⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith)
    nlinarith
  have hh_4 : 0 < h 4 := by
    simp only [h, Real.exp_neg]
    have hinv : (1 / 55 : ℝ) < (Real.exp 4)⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith)
    nlinarith
  have hh_6 : 14 / 100 < h 6 := by
    simp only [h, Real.exp_neg]
    have hinv : (10 / 4035 : ℝ) < (Real.exp 6)⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith)
    nlinarith
  have hh1_6_lo : -(1 / 10 : ℝ) < h1 6 := by
    simp only [h1, Real.exp_neg]
    have hinv : (Real.exp 6)⁻¹ < 10 / 4033 :=
      (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
    nlinarith
  have hh1_6_neg : h1 6 < 0 := by
    simp only [h1, Real.exp_neg]
    have hinv : (10 / 4035 : ℝ) < (Real.exp 6)⁻¹ :=
      (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith)
    nlinarith
  have hh1_61_pos : 0 < h1 (61 / 10) := by
    simp only [h1, Real.exp_neg]
    have hinv : (Real.exp (61 / 10))⁻¹ < 1 / 443 :=
      (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
    nlinarith
  have hh1_mono : MonotoneOn h1 (Ici 4) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 4)
      (fun x _ => (hh1_d x).continuousAt.continuousWithinAt)
      (fun x _ => (hh1_d x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Ici] at hx
    rw [(hh1_d x).deriv]
    simp only [h2]
    have hquad : 0 ≤ 9 * x ^ 2 - 37 * x + 19 := by nlinarith [show (4 : ℝ) < x from hx]
    positivity
  by_cases hL4 : L ≤ 4
  · have hh1_35_neg : ∀ x ∈ Icc (35 / 10 : ℝ) 4, h1 x ≤ 0 := by
      intro x ⟨hx1, hx2⟩
      have hexp : Real.exp x < 55 := (Real.exp_le_exp.2 hx2).trans_lt he4_hi
      have hinv : (1 / 55 : ℝ) < (Real.exp x)⁻¹ :=
        (lt_inv_comm₀ (by norm_num) (Real.exp_pos _)).2 (by linarith)
      simp only [h1, Real.exp_neg]
      have hpoly : 175 ≤ 4 * x * (9 * x - 19) := by nlinarith
      nlinarith
    have hh_dec35 : AntitoneOn h (Icc (35 / 10 : ℝ) 4) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Icc] at hx; rw [(hh_d x).deriv]; exact hh1_35_neg x ⟨hx.1.le, hx.2.le⟩)
    have hh_35 : 0 < h (35 / 10) := hh_4.trans_le (hh_dec35 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num))
    by_cases hL35 : L ≤ 35 / 10
    · have hh1_anti : AntitoneOn h1 (Icc (13 / 10 : ℝ) (35 / 10)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun x _ => (hh1_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hh1_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx; rw [(hh1_d x).deriv]; simp only [h2]
            have hx1 : (13 / 10 : ℝ) < x := hx.1
            have hx2 : x < 35 / 10 := hx.2
            have hq : 9 * x ^ 2 - 37 * x + 19 ≤ 0 := by nlinarith
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
      rcases le_or_gt 0 (h1 L) with hh1L | hh1L
      · have hinc : MonotoneOn h (Icc (13 / 10 : ℝ) L) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
            (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx; rw [(hh_d x).deriv]
              exact hh1L.trans (hh1_anti ⟨hx.1.le, hx.2.le.trans hL35⟩ ⟨hLsmall.le, hL35⟩ hx.2.le))
        exact hh_13.trans_le (hinc ⟨le_rfl, hLsmall.le⟩ ⟨hLsmall.le, le_rfl⟩ hLsmall.le)
      · have hdec : AntitoneOn h (Icc L (35 / 10 : ℝ)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
            (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx; rw [(hh_d x).deriv]
              exact (hh1_anti ⟨hLsmall.le, hL35⟩ ⟨hLsmall.le.trans hx.1.le, hx.2.le⟩ hx.1.le).trans hh1L.le)
        exact hh_35.trans_le (hdec ⟨le_rfl, hL35⟩ ⟨hL35, le_rfl⟩ hL35)
    · push Not at hL35
      exact hh_4.trans_le (hh_dec35 ⟨hL35.le, hL4⟩ ⟨by norm_num, le_rfl⟩ hL4)
  · push Not at hL4
    by_cases hL6 : L ≤ 6
    · have hdec : AntitoneOn h (Icc 4 6) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 4 6)
          (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx; rw [(hh_d x).deriv]
            exact (hh1_mono (mem_Ici.2 hx.1.le) (mem_Ici.2 (by norm_num)) hx.2.le).trans hh1_6_neg.le)
      have := hdec ⟨hL4.le, hL6⟩ ⟨by norm_num, le_rfl⟩ hL6
      linarith
    · push Not at hL6
      have hfd : ∀ x : ℝ, HasDerivAt (fun t => h t - h1 6 * t) (h1 x - h1 6) x := fun x => by
        have h' := (hh_d x).sub ((hasDerivAt_id x).const_mul (h1 6))
        exact (h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
      have hmono61 : MonotoneOn (fun x => h x - h1 6 * x) (Icc 6 (61 / 10)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ => (hfd x).continuousAt.continuousWithinAt)
          (fun x _ => (hfd x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hfd x).deriv]
            linarith [hh1_mono (mem_Ici.2 (by norm_num)) (mem_Ici.2 (le_trans (by norm_num) hx.1.le)) hx.1.le])
      by_cases hL61 : L ≤ 61 / 10
      · have hstep := hmono61 ⟨le_rfl, by norm_num⟩ ⟨hL6.le, hL61⟩ hL6.le
        nlinarith
      · push Not at hL61
        have hh_61 : 0 < h (61 / 10) := by
          have hstep := hmono61 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
          nlinarith
        have hinc : MonotoneOn h (Ici (61 / 10)) :=
          monotoneOn_of_deriv_nonneg (convex_Ici _)
            (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
            (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Ici] at hx; rw [(hh_d x).deriv]
              have hx' : (61 / 10 : ℝ) < x := hx
              exact hh1_61_pos.le.trans (hh1_mono (mem_Ici.2 (by norm_num)) (mem_Ici.2 (by linarith)) hx'.le))
        exact hh_61.trans_le (hinc (mem_Ici.2 le_rfl) (mem_Ici.2 hL61.le) hL61.le)

/-- Strict positivity of `F_0` for shifted Boltzmann entropy in `d = 19` on `(0, ∞)`. -/
theorem shiftedEntropy_F19_pos {u : ℝ} (hu : 0 < u) :
    0 < Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u := by
  have hw : 0 < 1 + u := by linarith
  set L : ℝ := Real.log (1 + u)
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hu_eq : u = Real.exp L - 1 := by rw [Real.exp_log hw]; ring
  by_cases hLsmall : L ≤ 13 / 10
  · have hu3 : u < 3 := by
      have h1 : Real.exp L ≤ Real.exp (13 / 10) := Real.exp_le_exp.2 hLsmall
      linarith [exp_13_bounds.2]
    have hAR55 : 55 * (u - L) ≤ 42 * (u ^ 2 * (1 + u)⁻¹) := by
      let g : ℝ → ℝ := fun t => 42 * (t ^ 2 * (1 + t)⁻¹) - 55 * (t - Real.log (1 + t))
      have hg_d : ∀ t ∈ Icc (0 : ℝ) 3,
          HasDerivAt g (t * (29 - 13 * t) / (1 + t) ^ 2) t := by
        intro t ht
        have hwt : 0 < 1 + t := by linarith [ht.1]
        have h1 : HasDerivAt (fun x => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have h2 : HasDerivAt (fun x => (1 + x)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
          have h := ((hasDerivAt_id t).const_add 1).inv hwt.ne'
          exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
            (by simp only [id_eq]; ring)
        have hA : HasDerivAt (fun x => x ^ 2 * (1 + x)⁻¹) (t * (2 + t) / (1 + t) ^ 2) t := by
          refine (h1.mul h2).congr_deriv ?_
          field_simp; ring
        have hR : HasDerivAt (fun x => x - Real.log (1 + x)) (t / (1 + t)) t := by
          have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 + t)⁻¹ t := by
            simpa using ((hasDerivAt_id t).const_add 1).log hwt.ne'
          refine ((hasDerivAt_id t).sub hlog).congr_deriv ?_
          field_simp; ring
        exact ((hA.const_mul 42).sub (hR.const_mul 55)).congr_deriv (by field_simp; ring)
      have h_inc : MonotoneOn g (Icc 0 (29 / 13)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (29 / 13))
          (fun t ht => (hg_d t ⟨ht.1, ht.2.trans (by norm_num)⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hg_d t ⟨(interior_subset ht).1, (interior_subset ht).2.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        rw [(hg_d t ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩).deriv]
        exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (sq_nonneg _)
      have h_dec : AntitoneOn g (Icc (29 / 13) 3) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (29 / 13) 3)
          (fun t ht => (hg_d t ⟨le_trans (by norm_num) ht.1, ht.2⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hg_d t ⟨le_trans (by norm_num) (interior_subset ht).1, (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        rw [interior_Icc] at ht
        rw [(hg_d t ⟨le_trans (by norm_num) ht.1.le, ht.2.le⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.1])) (sq_nonneg _)
      have hg0 : g 0 = 0 := by simp [g]
      have hg3 : 0 ≤ g 3 := by
        have hlog4 : (13 / 10 : ℝ) < Real.log 4 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          linarith [exp_13_bounds.2]
        simp only [g]
        norm_num
        linarith
      have hgu : 0 ≤ g u := by
        by_cases hle : u ≤ 29 / 13
        · rw [← hg0]; exact h_inc ⟨le_rfl, by norm_num⟩ ⟨hu.le, hle⟩ hu.le
        · push Not at hle
          exact hg3.trans (h_dec ⟨hle.le, hu3.le⟩ ⟨by norm_num, le_rfl⟩ hu3.le)
      simp only [g] at hgu; linarith
    have hA_ge : (55 / 42 : ℝ) * Rq shiftedEntropy shiftedEntropy1 u ≤ Aq shiftedEntropy2 u := by
      simp only [Aq, Rq, shiftedEntropy, shiftedEntropy1, shiftedEntropy2]; linarith
    have hR_nn : 0 ≤ Rq shiftedEntropy shiftedEntropy1 u := (Rq_shiftedEntropy_pos hu).le
    have hE_pos : 0 < shiftedEntropy u := by
      have h1 : u / (1 + u) < Real.log (1 + u) := by
        have hinv : 0 < (1 + u)⁻¹ := inv_pos.2 hw
        have hlog := Real.log_lt_sub_one_of_pos hinv (by intro h; have := inv_eq_one.1 h; linarith)
        rw [Real.log_inv] at hlog
        have : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
        linarith
      have h2 := (div_lt_iff₀ hw).1 h1
      simp only [shiftedEntropy]; linarith
    have hdet := det_Bform (d := 19) (lam := 0) (E := shiftedEntropy)
      (E1 := shiftedEntropy1) (E2 := shiftedEntropy2) (u := u) (by norm_num)
    set α := Aq shiftedEntropy2 u - ((19 : ℝ) - 1) / 19 * Rq shiftedEntropy shiftedEntropy1 u
    set β := Aq shiftedEntropy2 u - Rq shiftedEntropy shiftedEntropy1 u / 2
    set τ := Tq 0 shiftedEntropy1 shiftedEntropy2 u
    have hα_pos : 0 < α := by
      have hQ := Qq_shiftedEntropy_pos 19 (by omega) hu
      have : α = Qq 19 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u / 19 := by
        simp only [α, Qq]; push_cast; field_simp
      rw [this]; positivity
    have hquad : 0 < Bform 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u (-β) α := by
      have hsos : Bform 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u (-β) α =
          (Aq shiftedEntropy2 u - (55 / 42 : ℝ) * Rq shiftedEntropy shiftedEntropy1 u) * (-β + α) ^ 2 +
          Rq shiftedEntropy shiftedEntropy1 u / (2 * 19 * 21) * (17 * (-β) + 38 * α) ^ 2 +
          shiftedEntropy u / 2 * α ^ 2 := by
        simp only [Bform, Tq, Rq]; ring
      rw [hsos]
      have ht1 : 0 ≤ (Aq shiftedEntropy2 u - (55 / 42 : ℝ) * Rq shiftedEntropy shiftedEntropy1 u) * (-β + α) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have ht2 : 0 ≤ Rq shiftedEntropy shiftedEntropy1 u / (2 * 19 * 21) * (17 * (-β) + 38 * α) ^ 2 := by positivity
      have ht3 : 0 < shiftedEntropy u / 2 * α ^ 2 := by positivity
      linarith
    have hq_eq : Bform 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u (-β) α =
        α * (α * τ - β ^ 2) := by
      simp only [Bform, α, β, τ]; ring
    rw [hq_eq] at hquad
    have hdet_pos : 0 < α * τ - β ^ 2 := pos_of_mul_pos_right hquad hα_pos.le
    have : α * τ - β ^ 2 = Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u / (4 * 19) := by
      simpa [α, β, τ] using hdet
    linarith
  · push Not at hLsmall
    have hu_ge : 2 < u := by
      have h1 : Real.exp (13 / 10) < Real.exp L := Real.exp_lt_exp.2 hLsmall
      linarith [exp_13_bounds.1]
    let h : ℝ → ℝ := fun x => (2 * x - 15) + (36 * x ^ 2 - 4 * x - 4) * Real.exp (-x)
    have hP_ge : u ^ 2 * Real.exp L * h L ≤
        (1 + u) * Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u := by
      rw [Fq_shiftedEntropy_eq 19 hu]
      have htail : 0 ≤ u * ((19 - 2 : ℝ) * L ^ 2 + 2 * 19 * L) - 19 * L ^ 2 := by
        nlinarith [sq_nonneg L]
      have he_mul : Real.exp L * Real.exp (-L) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmain : u ^ 2 * Real.exp L * h L =
          u ^ 3 * (2 * L - (19 - 4 : ℝ)) + u ^ 2 * (2 * (19 - 1 : ℝ) * L ^ 2 - 2 * L - 19) := by
        simp only [h]
        calc u ^ 2 * Real.exp L * ((2 * L - 15) + (36 * L ^ 2 - 4 * L - 4) * Real.exp (-L))
            = u ^ 2 * (Real.exp L * (2 * L - 15)) +
              u ^ 2 * (36 * L ^ 2 - 4 * L - 4) * (Real.exp L * Real.exp (-L)) := by ring
          _ = u ^ 2 * ((u + 1) * (2 * L - 15)) + u ^ 2 * (36 * L ^ 2 - 4 * L - 4) * 1 := by
              rw [he_mul, show Real.exp L = u + 1 by linarith]
          _ = _ := by ring
      norm_num at htail hmain ⊢
      linarith
    have hh_pos : 0 < h L := ent_h_pos hLsmall
    have hpos_lhs : 0 < u ^ 2 * Real.exp L * h L := by positivity
    exact pos_of_mul_pos_right (hpos_lhs.trans_le hP_ge) hw.le

/-- **Theorem A.2(a): Shifted Boltzmann entropy is `0`-convex on HK for ALL `1 ≤ d ≤ 19`!** -/
theorem shiftedEntropy_lms_le_19 {d : ℕ} (hd1 : 1 ≤ d) (hd19 : d ≤ 19) :
    LMSCondition d 0 shiftedEntropy := by
  refine ex_reduced_sufficient (by omega) (fun u hu => hasDerivAt_shiftedEntropy (by linarith))
    (fun u hu => hasDerivAt_shiftedEntropy1 (by linarith)) (fun u hu => ?_) (fun u hu => ?_)
  · exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hd1)) (Rq_shiftedEntropy_pos hu).le
  · have hQ := Qq_shiftedEntropy_pos d hd1 hu
    have hQ19 := Qq_shiftedEntropy_pos 19 (by omega) hu
    have hF := Fq_dim_mono hd19 (Rq_shiftedEntropy_pos hu).le hQ hQ19 (shiftedEntropy_F19_pos hu).le
    refine ⟨hQ.le, hF, ?_⟩
    simp only [Tq, Aq, shiftedEntropy1, shiftedEntropy2, sub_zero]
    have : 0 ≤ Real.log (1 + u) := (Real.log_pos (by linarith)).le
    positivity

/-- **Theorem A.2(b): Shifted Boltzmann entropy FAILS `0`-convexity on HK for ALL `d ≥ 20`!** -/
theorem shiftedEntropy_not_lms_ge_20 {d : ℕ} (hd : 20 ≤ d) :
    ¬ LMSCondition d 0 shiftedEntropy := by
  intro h
  have hF_nn := (ex_reduced_iff (by omega : d ≠ 0)
    (fun u hu => hasDerivAt_shiftedEntropy (by linarith))
    (fun u hu => hasDerivAt_shiftedEntropy1 (by linarith))).1 h |>.2 (Real.exp 6 - 1) (by
      have : (1 : ℝ) < Real.exp 6 := Real.one_lt_exp_iff.2 (by norm_num)
      linarith) |>.2.1
  set u0 : ℝ := Real.exp 6 - 1
  have he6_lo : (403 : ℝ) < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (403 : ℝ) < (27182 / 10000 : ℝ) ^ 6 := by norm_num
      _ < Real.exp 1 ^ 6 := by gcongr; exact exp_one_bounds.1
  have he6_hi : Real.exp 6 < 404 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 6 < (27183 / 10000 : ℝ) ^ 6 := by gcongr; exact exp_one_bounds.2
      _ < 404 := by norm_num
  have hu0 : 0 < u0 := by linarith
  have hF20_neg : Fq 20 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u0 < 0 := by
    have hP := Fq_shiftedEntropy_eq 20 hu0
    have hlog : Real.log (1 + u0) = 6 := by simp only [u0, add_sub_cancel, Real.log_exp]
    rw [hlog] at hP
    have hneg : (1 + u0) * Fq 20 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u0 < 0 := by
      rw [hP]
      norm_num
      have hu_lo : 402 < u0 := by linarith
      have h3 : u0 ^ 3 * (-4) + u0 ^ 2 * 1336 = u0 ^ 2 * (1336 - 4 * u0) := by ring
      have h3_neg : u0 ^ 2 * (1336 - 4 * u0) < -272 * u0 ^ 2 := by
        nlinarith [sq_pos_of_pos hu0]
      nlinarith [h3, h3_neg, sq_pos_of_pos hu0]
    exact neg_of_mul_neg_right hneg (by linarith)
  have hFd_neg := Fq_dim_neg_mono hd (Rq_shiftedEntropy_pos hu0).le
    (Qq_shiftedEntropy_pos 20 (by omega) hu0) (Qq_shiftedEntropy_pos d (by omega) hu0) hF20_neg
  linarith

/-- Elementary alternating Taylor sandwich for `exp (-x)` on `[0, ∞)`. -/
private theorem exp_neg_taylor {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    intro t ht
    let g : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
    have hmono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => by dsimp [g]; fun_prop)
        (fun s _ => by dsimp [g]; fun_prop)
        (fun s hs => by
          have hs0 : (0 : ℝ) ≤ s := (interior_subset hs)
          have hd : HasDerivAt g (Real.exp (-s) - (1 - s)) s := by
            have hA : HasDerivAt (fun r => 1 - r + r ^ 2 / 2) (-1 + s) s := by
              have hsq : HasDerivAt (fun r => r ^ 2 / 2) s s := by
                convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
              exact (((hasDerivAt_id s).const_sub 1).add hsq).congr_deriv (by ring)
            have hB : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
              simpa using (hasDerivAt_id s).neg.exp
            exact (hA.sub hB).congr_deriv (by ring)
          rw [hd.deriv]; linarith [h1 s hs0])
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, neg_zero, Real.exp_zero, sub_self] at this
    linarith
  refine ⟨?_, h2 x hx⟩
  let g3 : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  have hmono3 : MonotoneOn g3 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => by dsimp [g3]; fun_prop)
      (fun s _ => by dsimp [g3]; fun_prop)
      (fun s hs => by
        have hs0 : (0 : ℝ) ≤ s := interior_subset hs
        have hd : HasDerivAt g3 (1 - s + s ^ 2 / 2 - Real.exp (-s)) s := by
          have hA : HasDerivAt (fun r => Real.exp (-r)) (-Real.exp (-s)) s := by
            simpa using (hasDerivAt_id s).neg.exp
          have hB : HasDerivAt (fun r => 1 - r + r ^ 2 / 2 - r ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
            have h2' : HasDerivAt (fun r => r ^ 2 / 2) s s := by
              convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
            have h3' : HasDerivAt (fun r => r ^ 3 / 6) (s ^ 2 / 2) s := by
              convert (hasDerivAt_pow 3 s).div_const 6 using 1; ring
            exact ((((hasDerivAt_id s).const_sub 1).add h2').sub h3').congr_deriv (by ring)
          exact (hA.sub hB).congr_deriv (by ring)
        rw [hd.deriv]; linarith [h2 s hs0])
  have := hmono3 (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [g3, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at this
  linarith

/-- Uniform `O(1 - q)` approximation of `F_{-2q, 19}(u) / (1 - q)²` to `F_0^{ent, 19}(u)` on `[2, e^{11} - 1]`. -/
private theorem shifted_F19_approx_ent {q u : ℝ} (hq99 : 99 / 100 ≤ q) (hq_lt : q < 1)
    (hu2 : 2 ≤ u) (huU : u ≤ Real.exp 11 - 1) :
    |Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u / (1 - q) ^ 2 -
      Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u| ≤
      16000 * Real.exp 11 ^ 2 * (1 - q) := by
  set U : ℝ := Real.exp 11
  have hU12 : (12 : ℝ) ≤ U := by linarith [Real.add_one_le_exp (11 : ℝ)]
  have hu : 0 < u := by linarith
  have hw : 0 < 1 + u := by linarith
  have hu_le_U : u ≤ U := by linarith
  set δ : ℝ := 1 - q
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ 1 / 100 := by linarith
  have hq0 : 0 < q := by linarith
  set L : ℝ := Real.log (1 + u)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL11 : L ≤ 11 := by
    simp only [L]; rw [Real.log_le_iff_le_exp hw]; linarith
  set t : ℝ := δ * L
  have ht_pos : 0 < t := mul_pos hδ_pos hL_pos
  have ht_le : t ≤ 11 * δ := by linarith [mul_le_mul_of_nonneg_left hL11 hδ_pos.le]
  set E : ℝ := Real.exp (-t)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨_, hE_hi⟩ := exp_neg_taylor ht_pos.le
  have h1mE_lo : 1 - t ≤ E := by linarith [Real.add_one_le_exp (-t)]
  have hw1 : (1 + u) ^ (q - 1) = E := by
    rw [Real.rpow_def_of_pos hw]; simp only [E, t, L, δ]; congr 1; ring
  have hw2 : (1 + u) ^ (q - 2) = (1 + u)⁻¹ * E := by
    rw [← hw1, show q - 2 = (q - 1) + (-1) by ring, Real.rpow_add hw, Real.rpow_neg_one]; ring
  have hwq : (1 + u) ^ q = (1 + u) * E := by
    rw [← hw1, show q = (q - 1) + 1 by ring, Real.rpow_add hw, Real.rpow_one]; ring
  set a_q := q * (u ^ 2 * (1 + u)⁻¹) * E
  set a_0 := u ^ 2 * (1 + u)⁻¹
  set om_q := (1 - E) / δ
  set r_q := u * E - om_q
  set r_0 := u - L
  have hA_eq : shA q u = δ * a_q := by simp only [shA, a_q, hw2, δ]; ring
  have hR_eq : shR q u = δ * r_q := by
    simp only [shR, r_q, om_q, hwq, hw1]
    have hδ' : δ ≠ 0 := hδ_pos.ne'
    have h1 : (1 + u) - q * u = 1 + δ * u := by simp only [δ]; ring
    calc (1 + u) * E - 1 - q * u * E = (1 + δ * u) * E - 1 := by linear_combination E * h1
      _ = δ * (u * E - (1 - E) / δ) := by field_simp; ring
  have hF_q : Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u / δ ^ 2 =
      u * (2 * q * om_q) * (19 * a_q - 18 * r_q) + r_q * (4 * a_q - 19 * r_q) := by
    have hnum : Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u =
        δ ^ 2 * (u * (2 * q * om_q) * (19 * a_q - 18 * r_q) + r_q * (4 * a_q - 19 * r_q)) := by
      simp only [Fq, Qq, Rq_shifted, Aq_shifted, shifted1, hw1, hA_eq, hR_eq]
      have h2E : 2 * (-q * E) - -2 * q = δ * (2 * q * om_q) := by
        simp only [om_q]; field_simp; ring
      rw [h2E]; norm_num; ring
    rw [hnum, mul_div_cancel_left₀ _ (sq_pos_of_pos hδ_pos).ne']
  have hF_0 : Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u =
      u * (2 * L) * (19 * a_0 - 18 * r_0) + r_0 * (4 * a_0 - 19 * r_0) := by
    simp only [Fq, Qq, Aq, Rq, shiftedEntropy, shiftedEntropy1, shiftedEntropy2, L, a_0, r_0]
    norm_num; ring
  have ha0_nn : 0 ≤ a_0 := by positivity
  have ha0_le : a_0 ≤ U := by
    have : u * (1 + u)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hw]; linarith
    calc a_0 = u * (u * (1 + u)⁻¹) := by simp only [a_0]; ring
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left this hu.le
      _ ≤ U := by linarith
  have haq_nn : 0 ≤ a_q := by positivity
  have hqE_le1 : q * E ≤ 1 :=
    (mul_le_mul_of_nonneg_left hE_le1 hq0.le).trans (by linarith)
  have haq_le : a_q ≤ U := by
    calc a_q = (q * E) * a_0 := by simp only [a_q, a_0]; ring
      _ ≤ 1 * a_0 := mul_le_mul_of_nonneg_right hqE_le1 ha0_nn
      _ ≤ U := by linarith
  have ha_diff : |a_q - a_0| ≤ 12 * U * δ := by
    have hle : a_q ≤ a_0 := by
      calc a_q = (q * E) * a_0 := by simp only [a_q, a_0]; ring
        _ ≤ 1 * a_0 := mul_le_mul_of_nonneg_right hqE_le1 ha0_nn
        _ = a_0 := one_mul _
    have hqE_ge : 1 - 12 * δ ≤ q * E := by
      have h1 : q * (1 - 11 * δ) ≤ q * E := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      have h2 : q * (1 - 11 * δ) = 1 - 12 * δ + 11 * δ ^ 2 := by simp only [δ]; ring
      linarith [sq_nonneg δ]
    have hge : a_0 - 12 * U * δ ≤ a_q := by
      have h1 : (1 - 12 * δ) * a_0 ≤ a_q := by
        calc (1 - 12 * δ) * a_0 ≤ (q * E) * a_0 := mul_le_mul_of_nonneg_right hqE_ge ha0_nn
          _ = a_q := by simp only [a_q, a_0]; ring
      have h2 : 12 * δ * a_0 ≤ 12 * δ * U := mul_le_mul_of_nonneg_left ha0_le (by positivity)
      linarith
    rw [abs_le]; constructor <;> linarith
  have hom_lo : L - 61 * δ ≤ om_q := by
    simp only [om_q]
    rw [le_div_iff₀ hδ_pos]
    have ht2 : t ^ 2 ≤ (11 * δ) ^ 2 := sq_le_sq' (by linarith) ht_le
    have hsub : t - t ^ 2 / 2 ≤ 1 - E := by linarith [hE_hi]
    have htl : t = δ * L := rfl
    have hsq : (11 * δ) ^ 2 / 2 = 121 / 2 * δ ^ 2 := by ring
    have h61 : 121 / 2 * δ ^ 2 ≤ 61 * δ ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg δ)
    linarith
  have hom_hi : om_q ≤ L := by
    simp only [om_q]; rw [div_le_iff₀ hδ_pos]; linarith [h1mE_lo]
  have hom_nn : 0 ≤ om_q := div_nonneg (by linarith) hδ_pos.le
  have h2qom_diff : |2 * q * om_q - 2 * L| ≤ 144 * δ := by
    have hle : 2 * q * om_q ≤ 2 * L := by
      have h1 : 2 * q * om_q ≤ 2 * q * L := mul_le_mul_of_nonneg_left hom_hi (by positivity)
      have h2 : 2 * q * L ≤ 2 * 1 * L := mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
      linarith
    have hge : 2 * L - 144 * δ ≤ 2 * q * om_q := by
      have h1 : 2 * q * (L - 61 * δ) ≤ 2 * q * om_q :=
        mul_le_mul_of_nonneg_left hom_lo (by positivity)
      have h2 : 2 * q * (L - 61 * δ) = 2 * L - 2 * (δ * L) - 122 * δ + 122 * δ ^ 2 := by
        simp only [δ]; ring
      have h3 : δ * L ≤ 11 * δ := ht_le
      linarith [sq_nonneg δ]
    rw [abs_le]; constructor <;> linarith
  have hr_diff : |r_q - r_0| ≤ 18 * U * δ := by
    have hE1 : |E - 1| ≤ 11 * δ := by rw [abs_le]; constructor <;> linarith
    have h1 : |u * (E - 1)| ≤ 11 * U * δ := by
      rw [abs_mul, abs_of_pos hu]
      calc u * |E - 1| ≤ U * (11 * δ) := mul_le_mul hu_le_U hE1 (abs_nonneg _) (by linarith)
        _ = 11 * U * δ := by ring
    have h2 : |L - om_q| ≤ 61 * δ := by rw [abs_le]; constructor <;> linarith
    have h61U : 61 * δ ≤ 7 * U * δ := by
      have : (61 : ℝ) ≤ 7 * U := by linarith
      exact (mul_le_mul_of_nonneg_right this hδ_pos.le).trans_eq (by ring)
    have heq : r_q - r_0 = u * (E - 1) + (L - om_q) := by simp only [r_q, r_0]; ring
    rw [heq]
    calc |u * (E - 1) + (L - om_q)| ≤ |u * (E - 1)| + |L - om_q| := abs_add_le _ _
      _ ≤ 11 * U * δ + 61 * δ := add_le_add h1 h2
      _ ≤ 18 * U * δ := by linarith
  have hrq_nn : 0 ≤ r_q := by
    have := shR_pos hq0 hq_lt hu
    rw [hR_eq] at this; exact (pos_of_mul_pos_right this hδ_pos.le).le
  have hrq_le : r_q ≤ U := by
    have h1 : u * E ≤ U := (mul_le_mul_of_nonneg_left hE_le1 hu.le).trans (by linarith)
    simp only [r_q]; linarith
  have hr0_nn : 0 ≤ r_0 := by
    have := Rq_shiftedEntropy_pos hu
    simp only [Rq, shiftedEntropy, shiftedEntropy1] at this
    simp only [r_0, L]; linarith
  have hr0_le : r_0 ≤ U := by simp only [r_0]; linarith
  set Q_q := 19 * a_q - 18 * r_q
  set Q_0 := 19 * a_0 - 18 * r_0
  set D_q := 4 * a_q - 19 * r_q
  set D_0 := 4 * a_0 - 19 * r_0
  have hQq_abs : |Q_q| ≤ 19 * U := by
    rw [abs_le]; constructor <;> simp only [Q_q] <;> linarith
  have hQ_diff : |Q_q - Q_0| ≤ 552 * U * δ := by
    have heq : Q_q - Q_0 = 19 * (a_q - a_0) - 18 * (r_q - r_0) := by simp only [Q_q, Q_0]; ring
    rw [heq]
    have h1 := abs_sub (19 * (a_q - a_0)) (18 * (r_q - r_0))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 19),
      abs_of_pos (by norm_num : (0 : ℝ) < 18)] at h1
    linarith
  have hDq_abs : |D_q| ≤ 19 * U := by
    rw [abs_le]; constructor <;> simp only [D_q] <;> linarith
  have hD_diff : |D_q - D_0| ≤ 390 * U * δ := by
    have heq : D_q - D_0 = 4 * (a_q - a_0) - 19 * (r_q - r_0) := by simp only [D_q, D_0]; ring
    rw [heq]
    have h1 := abs_sub (4 * (a_q - a_0)) (19 * (r_q - r_0))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 19)] at h1
    linarith
  have hT1 : |u * (2 * q * om_q) * Q_q - u * (2 * L) * Q_0| ≤ 14880 * U ^ 2 * δ := by
    have heq : u * (2 * q * om_q) * Q_q - u * (2 * L) * Q_0 =
        u * ((2 * q * om_q - 2 * L) * Q_q + (2 * L) * (Q_q - Q_0)) := by ring
    rw [heq, abs_mul, abs_of_pos hu]
    have hinner : |(2 * q * om_q - 2 * L) * Q_q + (2 * L) * (Q_q - Q_0)| ≤ 14880 * U * δ := by
      calc |(2 * q * om_q - 2 * L) * Q_q + (2 * L) * (Q_q - Q_0)|
          ≤ |(2 * q * om_q - 2 * L) * Q_q| + |(2 * L) * (Q_q - Q_0)| := abs_add_le _ _
        _ = |2 * q * om_q - 2 * L| * |Q_q| + (2 * L) * |Q_q - Q_0| := by
            rw [abs_mul, abs_mul, abs_of_pos (show 0 < 2 * L by linarith)]
        _ ≤ (144 * δ) * (19 * U) + 22 * (552 * U * δ) := by
            have hA := mul_le_mul h2qom_diff hQq_abs (abs_nonneg _) (by positivity)
            have hB := mul_le_mul (show 2 * L ≤ 22 by linarith) hQ_diff (abs_nonneg _) (by norm_num)
            linarith
        _ = 14880 * U * δ := by ring
    calc u * |(2 * q * om_q - 2 * L) * Q_q + (2 * L) * (Q_q - Q_0)|
        ≤ U * (14880 * U * δ) := mul_le_mul hu_le_U hinner (abs_nonneg _) (by linarith)
      _ = 14880 * U ^ 2 * δ := by ring
  have hT2 : |r_q * D_q - r_0 * D_0| ≤ 732 * U ^ 2 * δ := by
    have heq : r_q * D_q - r_0 * D_0 = (r_q - r_0) * D_q + r_0 * (D_q - D_0) := by ring
    rw [heq]
    calc |(r_q - r_0) * D_q + r_0 * (D_q - D_0)|
        ≤ |(r_q - r_0) * D_q| + |r_0 * (D_q - D_0)| := abs_add_le _ _
      _ = |r_q - r_0| * |D_q| + r_0 * |D_q - D_0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0_nn]
      _ ≤ (18 * U * δ) * (19 * U) + U * (390 * U * δ) := by
          have hA := mul_le_mul hr_diff hDq_abs (abs_nonneg _) (by positivity)
          have hB := mul_le_mul hr0_le hD_diff (abs_nonneg _) (by linarith)
          linarith
      _ = 732 * U ^ 2 * δ := by ring
  rw [hF_q, hF_0]
  have heq : (u * (2 * q * om_q) * Q_q + r_q * D_q) - (u * (2 * L) * Q_0 + r_0 * D_0) =
      (u * (2 * q * om_q) * Q_q - u * (2 * L) * Q_0) + (r_q * D_q - r_0 * D_0) := by ring
  rw [heq]
  have hadd := abs_add_le (u * (2 * q * om_q) * Q_q - u * (2 * L) * Q_0) (r_q * D_q - r_0 * D_0)
  have hU2δ : 0 ≤ U ^ 2 * δ := by positivity
  linarith

/-- **Theorem A.2(d): Nonempty sharp `-2q` window for ALL `1 ≤ d ≤ 19`!**
For every `1 ≤ d ≤ 19`, there exists `q₀ ∈ ((d-1)/d, 1)` such that for every `q ∈ [q₀, 1)`,
`E_q(c) = 1 - (1 + c)^q` satisfies `LMSCondition d (-2 * q) (shifted q)`. -/
theorem shifted_sharp_window_nonempty_le_19 {d : ℕ} (hd1 : 1 ≤ d) (hd19 : d ≤ 19) :
    ∃ q₀ : ℝ, ((d : ℝ) - 1) / (d : ℝ) < q₀ ∧ q₀ < 1 ∧
      ∀ q : ℝ, q₀ ≤ q → q < 1 → LMSCondition d (-2 * q) (shifted q) := by
  set U : ℝ := Real.exp 11
  have hU12 : (12 : ℝ) ≤ U := by linarith [Real.add_one_le_exp (11 : ℝ)]
  have h2U : (2 : ℝ) ≤ U - 1 := by linarith
  have hcont : ContinuousOn (fun u => Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u)
      (Icc 2 (U - 1)) := by
    have hcontP : ContinuousOn (fun u =>
        (u ^ 3 * (2 * Real.log (1 + u) - ((19 : ℝ) - 4)) +
         u ^ 2 * (2 * ((19 : ℝ) - 1) * Real.log (1 + u) ^ 2 - 2 * Real.log (1 + u) - (19 : ℝ)) +
         u * (((19 : ℝ) - 2) * Real.log (1 + u) ^ 2 + 2 * (19 : ℝ) * Real.log (1 + u)) -
         (19 : ℝ) * Real.log (1 + u) ^ 2) / (1 + u)) (Icc 2 (U - 1)) := by
      have hlog : ContinuousOn (fun u => Real.log (1 + u)) (Icc 2 (U - 1)) :=
        ContinuousOn.log (continuous_const.add continuous_id).continuousOn
          (fun u hu => by linarith [hu.1])
      refine ContinuousOn.div ?_ (continuous_const.add continuous_id).continuousOn
        (fun u hu => by linarith [hu.1])
      have hid := continuousOn_id (s := Icc (2 : ℝ) (U - 1))
      exact (((hid.pow 3).mul ((continuousOn_const.mul hlog).sub continuousOn_const)).add
        ((hid.pow 2).mul (((continuousOn_const.mul (hlog.pow 2)).sub (continuousOn_const.mul hlog)).sub
          continuousOn_const))).add
        (hid.mul ((continuousOn_const.mul (hlog.pow 2)).add (continuousOn_const.mul hlog)))
        |>.sub (continuousOn_const.mul (hlog.pow 2))
    refine hcontP.congr (fun u hu => ?_)
    have hu0 : 0 < u := by linarith [hu.1]
    have hw : (1 + u) ≠ 0 := by linarith
    have hP := Fq_shiftedEntropy_eq 19 hu0
    exact (eq_div_iff hw).2 (by rw [mul_comm]; simpa using hP)
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := isCompact_Icc.exists_isMinOn ⟨2, le_rfl, h2U⟩ hcont
  set m : ℝ := Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u_min
  have hm : 0 < m := shiftedEntropy_F19_pos (by linarith [hu_min_mem.1])
  set C : ℝ := 16000 * U ^ 2
  have hC : 0 < C := by positivity
  set δ₀ : ℝ := min (1 / 100) (m / (2 * C))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le1 : δ₀ ≤ 1 / 100 := min_le_left _ _
  have hδ₀_le2 : δ₀ ≤ m / (2 * C) := min_le_right _ _
  refine ⟨1 - δ₀, ?_, by linarith, fun q hq_ge hq_lt => ?_⟩
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd19' : (d : ℝ) ≤ 19 := by exact_mod_cast hd19
    have h1 : ((d : ℝ) - 1) / (d : ℝ) ≤ 18 / 19 := by
      rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
    linarith
  · set δ : ℝ := 1 - q
    have hδ_pos : 0 < δ := by linarith
    have hδ_le : δ ≤ δ₀ := by linarith
    have hq99 : (99 / 100 : ℝ) ≤ q := by linarith
    have hq0 : 0 < q := by linarith
    have hF19 : ∀ u : ℝ, 0 < u → 0 ≤ Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u := by
      intro u hu
      have hw : 0 < 1 + u := by linarith
      set L : ℝ := Real.log (1 + u)
      have hL_pos : 0 < L := Real.log_pos (by linarith)
      by_cases hu2 : u ≤ 2
      · -- Regime 1: 0 < u ≤ 2, apply ex:Kd SOS with κ_19 = 55/42!
        have hAR55 : 55 * shR q u ≤ 42 * shA q u := by
          let g : ℝ → ℝ := fun t => 42 * shA q t - 55 * shR q t
          have hg_d : ∀ t ∈ Icc (0 : ℝ) 2,
              HasDerivAt g (q * (1 - q) * t * (1 + t) ^ (q - 3) * (29 - (55 - 42 * q) * t)) t := by
            intro t ht
            have hwt : 0 < 1 + t := by linarith [ht.1]
            have h1x : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
              ((hasDerivAt_id t).const_add 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
            have hA_d : HasDerivAt (shA q) (q * (1 - q) * t * (1 + t) ^ (q - 3) * (2 + q * t)) t := by
              have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
              have h2 : HasDerivAt (fun x : ℝ => (1 + x) ^ (q - 2)) ((q - 2) * (1 + t) ^ (q - 3)) t := by
                refine (h1x.rpow_const (p := q - 2) (Or.inl hwt.ne')).congr_deriv ?_
                rw [show q - 2 - 1 = q - 3 by ring]; ring
              have h3 := (h1.mul h2).const_mul (q * (1 - q))
              have hpow : (1 + t) ^ (q - 2) = (1 + t) * (1 + t) ^ (q - 3) := by
                rw [show q - 2 = 1 + (q - 3) by ring, Real.rpow_add hwt, Real.rpow_one]
              have hfun : shA q = fun x => q * (1 - q) * (x ^ 2 * (1 + x) ^ (q - 2)) := by
                ext x; simp only [shA]; ring
              rw [hfun]
              exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
                (by rw [hpow]; ring)
            have hR_d : HasDerivAt (shR q) (q * (1 - q) * t * (1 + t) ^ (q - 3) * (1 + t)) t := by
              have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + t) ^ (q - 1)) t :=
                (h1x.rpow_const (p := q) (Or.inl hwt.ne')).congr_deriv (by ring)
              have hrp : HasDerivAt (fun x : ℝ => (1 + x) ^ (q - 1)) ((q - 1) * (1 + t) ^ (q - 2)) t := by
                refine (h1x.rpow_const (p := q - 1) (Or.inl hwt.ne')).congr_deriv ?_
                rw [show q - 1 - 1 = q - 2 by ring]; ring
              have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
              have h2 : HasDerivAt (fun x : ℝ => x * (1 + x) ^ (q - 1))
                  ((1 + t) ^ (q - 1) + t * ((q - 1) * (1 + t) ^ (q - 2))) t :=
                ((hid.mul hrp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
                  (by ring)
              have hfun : shR q = fun x => (1 + x) ^ q - 1 - q * (x * (1 + x) ^ (q - 1)) := by
                ext x; simp only [shR]; ring
              rw [hfun]
              have hpow : (1 + t) ^ (q - 2) = (1 + t) * (1 + t) ^ (q - 3) := by
                rw [show q - 2 = 1 + (q - 3) by ring, Real.rpow_add hwt, Real.rpow_one]
              exact (((h1.sub_const 1).sub (h2.const_mul q)).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by rw [hpow]; ring)
            exact (((hA_d.const_mul 42).sub (hR_d.const_mul 55)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
          have h_inc : MonotoneOn g (Icc 0 2) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
              (fun t ht => (hg_d t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [interior_Icc] at ht
                rw [(hg_d t ⟨ht.1.le, ht.2.le⟩).deriv]
                have hwt : 0 < 1 + t := by linarith [ht.1]
                have h1mq : 0 ≤ 1 - q := hδ_pos.le
                have ht0 : 0 ≤ t := ht.1.le
                have hfac : 0 ≤ 29 - (55 - 42 * q) * t := by nlinarith [ht.2]
                have hp : 0 ≤ (1 + t) ^ (q - 3) := Real.rpow_nonneg hwt.le _
                positivity)
          have hg0 : g 0 = 0 := by simp [g, shA, shR]
          have hgu : 0 ≤ g u := by rw [← hg0]; exact h_inc ⟨le_rfl, by norm_num⟩ ⟨hu.le, hu2⟩ hu.le
          simp only [g] at hgu; linarith
        have hH_nn : 0 ≤ shifted q u + q * u := by
          have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le hδ_pos.le hw.le zero_le_one (by ring)
          have hgm' : (1 + u) ^ q ≤ q * (1 + u) + δ := by simpa [Real.one_rpow] using hgm
          simp only [shifted]; linarith
        have hB : ∀ x y : ℝ, 0 ≤ Bform 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u x y := by
          intro x y
          have hsos : Bform 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u x y =
              (Aq (shifted2 q) u - (55 / 42 : ℝ) * Rq (shifted q) (shifted1 q) u) * (x + y) ^ 2 +
              Rq (shifted q) (shifted1 q) u / (2 * 19 * 21) * (17 * x + 38 * y) ^ 2 +
              (shifted q u + q * u) / 2 * y ^ 2 := by
            simp only [Bform, Tq, Rq]; ring
          rw [hsos]
          have hA55 : 0 ≤ Aq (shifted2 q) u - (55 / 42 : ℝ) * Rq (shifted q) (shifted1 q) u := by
            rw [Aq_shifted, Rq_shifted]; linarith
          have hR_nn : 0 ≤ Rq (shifted q) (shifted1 q) u := by
            rw [Rq_shifted]; exact (shR_pos hq0 hq_lt hu).le
          positivity
        have hdet := det_Bform (d := 19) (lam := -2 * q) (E := shifted q)
          (E1 := shifted1 q) (E2 := shifted2 q) (u := u) (by norm_num)
        set α := Aq (shifted2 q) u - ((19 : ℝ) - 1) / 19 * Rq (shifted q) (shifted1 q) u
        set β := Aq (shifted2 q) u - Rq (shifted q) (shifted1 q) u / 2
        set τ := Tq (-2 * q) (shifted1 q) (shifted2 q) u
        have hα_pos : 0 < α := by
          have hAgt := shA_gt_mul_shR hq0 hq_lt hu
          have hRpos := shR_pos hq0 hq_lt hu
          simp only [α, Aq_shifted, Rq_shifted]
          nlinarith
        have hquad := hB (-β) α
        have hq_eq : Bform 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u (-β) α =
            α * (α * τ - β ^ 2) := by
          simp only [Bform, α, β, τ]; ring
        rw [hq_eq] at hquad
        have hdet_nn : 0 ≤ α * τ - β ^ 2 := nonneg_of_mul_nonneg_right hquad hα_pos
        have : α * τ - β ^ 2 = Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u / (4 * 19) := by
          simpa [α, β, τ] using hdet
        linarith
      · push Not at hu2
        by_cases huU : u ≤ U - 1
        · -- Regime 2: 2 < u ≤ U - 1, use standalone uniform O(δ) approximation lemma!
          have happ := shifted_F19_approx_ent hq99 hq_lt hu2.le huU
          have hm_le : m ≤ Fq 19 0 shiftedEntropy shiftedEntropy1 shiftedEntropy2 u :=
            hu_min ⟨hu2.le, huU⟩
          have hCδ : C * δ ≤ m / 2 := by
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).1 (hδ_le.trans hδ₀_le2)
            linarith
          have hlo := (abs_le.1 happ).1
          have hdiv_nn : 0 ≤ Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u / δ ^ 2 := by
            simp only [C, U, δ] at hCδ ⊢; linarith
          exact (div_nonneg_iff.1 hdiv_nn).elim (fun h => h.1)
            (fun h => absurd h.2 (not_le.2 (sq_pos_of_pos hδ_pos)))
        · -- Regime 3: u > U - 1 (so L > 11), direct 5-line lower bound!
          push Not at huU
          have hL11 : 11 < L := by
            simp only [L]
            rw [Real.lt_log_iff_exp_lt hw]
            linarith
          have hw1 : (1 + u) ^ (q - 1) = Real.exp (-(δ * L)) := by
            rw [Real.rpow_def_of_pos hw]; simp only [L, δ]; congr 1; ring
          have hwq : (1 + u) ^ q = (1 + u) * Real.exp (-(δ * L)) := by
            rw [← hw1, show q = (q - 1) + 1 by ring, Real.rpow_add hw, Real.rpow_one]; ring
          have hR_pos : 0 < shR q u := shR_pos hq0 hq_lt hu
          have hR_lt : shR q u < δ * u * Real.exp (-(δ * L)) := by
            simp only [shR, hwq, hw1]
            have he_lt1 : Real.exp (-(δ * L)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
            have : (1 + u) * Real.exp (-(δ * L)) - 1 - q * u * Real.exp (-(δ * L)) =
                δ * u * Real.exp (-(δ * L)) - (1 - Real.exp (-(δ * L))) := by simp only [δ]; ring
            linarith
          have hA_gt : q * shR q u < shA q u := shA_gt_mul_shR hq0 hq_lt hu
          have hQ_gt : (19 * q - 18) * shR q u < Qq 19 (shifted q) (shifted1 q) (shifted2 q) u := by
            simp only [Qq, Rq_shifted, Aq_shifted]; norm_num; linarith
          have hD_gt : -(19 - 4 * q) * shR q u < 4 * shA q u - 19 * shR q u := by linarith
          have h2Ep : 2 * shifted1 q u - -2 * q = 2 * q * (1 - Real.exp (-(δ * L))) := by
            simp only [shifted1, hw1]; ring
          have h1me_pos : 0 < 1 - Real.exp (-(δ * L)) := by
            linarith [Real.exp_lt_one_iff.2 (show -(δ * L) < 0 by nlinarith)]
          have hF_lb : shR q u * (2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) -
              (19 - 4 * q) * shR q u) ≤ Fq 19 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u := by
            simp only [Fq, Rq_shifted, Aq_shifted, h2Ep]
            norm_num
            have h1 : 2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) * shR q u ≤
                Qq 19 (shifted q) (shifted1 q) (shifted2 q) u * u *
                  (2 * q * (1 - Real.exp (-(δ * L)))) := by
              have hfac : 0 ≤ u * (2 * q * (1 - Real.exp (-(δ * L)))) := by positivity
              have := mul_le_mul_of_nonneg_right hQ_gt.le hfac
              linarith
            have h2 : -(19 - 4 * q) * shR q u ^ 2 ≤ shR q u * (4 * shA q u - 19 * shR q u) := by
              nlinarith
            nlinarith
          have hbrack : 0 ≤ 2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) -
              (19 - 4 * q) * shR q u := by
            have hstep1 : 2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) -
                (19 - 4 * q) * (δ * u * Real.exp (-(δ * L))) ≤
                2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) - (19 - 4 * q) * shR q u := by
              nlinarith
            have he_mul : Real.exp (δ * L) * Real.exp (-(δ * L)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hrew : 2 * q * (19 * q - 18) * u * (1 - Real.exp (-(δ * L))) -
                (19 - 4 * q) * (δ * u * Real.exp (-(δ * L))) =
                u * Real.exp (-(δ * L)) *
                  (2 * q * (19 * q - 18) * (Real.exp (δ * L) - 1) - (19 - 4 * q) * δ) := by
              linear_combination -(2 * q * (19 * q - 18) * u) * he_mul
            have hexp_ge : δ * L ≤ Real.exp (δ * L) - 1 := by linarith [Real.add_one_le_exp (δ * L)]
            have hcoef_pos : 0 ≤ 2 * q * (19 * q - 18) * (Real.exp (δ * L) - 1) - (19 - 4 * q) * δ := by
              have hfac : (3 / 2 : ℝ) ≤ 2 * q * (19 * q - 18) := by
                have ha : (198 / 100 : ℝ) ≤ 2 * q := by linarith
                have hb : (81 / 100 : ℝ) ≤ 19 * q - 18 := by linarith
                have hmul := mul_le_mul ha hb (by norm_num) (by linarith)
                linarith
              have h1 : 2 * q * (19 * q - 18) * (δ * L) ≤
                  2 * q * (19 * q - 18) * (Real.exp (δ * L) - 1) :=
                mul_le_mul_of_nonneg_left hexp_ge (by linarith)
              have h2 : (19 - 4 * q) ≤ 2 * q * (19 * q - 18) * L := by
                have hmul := mul_le_mul hfac hL11.le (by norm_num) (by linarith)
                linarith
              have h3 : (19 - 4 * q) * δ ≤ (2 * q * (19 * q - 18) * L) * δ :=
                mul_le_mul_of_nonneg_right h2 hδ_pos.le
              have h4 : (2 * q * (19 * q - 18) * L) * δ = 2 * q * (19 * q - 18) * (δ * L) := by ring
              linarith
            have hpos : 0 ≤ u * Real.exp (-(δ * L)) *
                (2 * q * (19 * q - 18) * (Real.exp (δ * L) - 1) - (19 - 4 * q) * δ) := by positivity
            linarith
          exact (mul_nonneg hR_pos.le hbrack).trans hF_lb
    -- Transfer F_{-2q, 19} ≥ 0 down to d ≤ 19 via Fq_dim_mono!
    refine ex_reduced_sufficient (by omega) (fun u hu => hasDerivAt_shifted q u (by linarith))
      (fun u hu => hasDerivAt_shifted1 q u (by linarith)) (fun u hu => ?_) (fun u hu => ?_)
    · rw [Rq_shifted]
      exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast hd1)) (shR_pos hq0 hq_lt hu).le
    · have hR_pos := shR_pos hq0 hq_lt hu
      have hA_gt := shA_gt_mul_shR hq0 hq_lt hu
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hd19' : (d : ℝ) ≤ 19 := by exact_mod_cast hd19
      have hq_gt_d : ((d : ℝ) - 1) / (d : ℝ) < q := by
        have h1 : ((d : ℝ) - 1) / (d : ℝ) ≤ 18 / 19 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num)]; linarith
        linarith
      have hQd : 0 < Qq d (shifted q) (shifted1 q) (shifted2 q) u := by
        simp only [Qq, Rq_shifted, Aq_shifted]
        have : (d : ℝ) - 1 < (d : ℝ) * q := by linarith [(div_lt_iff₀ hd_pos).1 hq_gt_d]
        nlinarith
      have hQ19 : 0 < Qq 19 (shifted q) (shifted1 q) (shifted2 q) u := by
        simp only [Qq, Rq_shifted, Aq_shifted]; norm_num; nlinarith
      have hFd := Fq_dim_mono hd19 (by rw [Rq_shifted]; exact hR_pos.le) hQd hQ19 (hF19 u hu)
      refine ⟨hQd.le, hFd, ?_⟩
      simp only [Tq, Aq_shifted, shifted1]
      have hA_nn : 0 ≤ shA q u := by simp only [shA]; positivity
      have hle1 : (1 + u) ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hterm : 0 ≤ 2 * (-q * (1 + u) ^ (q - 1)) - -2 * q := by nlinarith
      have hterm2 : 0 ≤ u * (2 * (-q * (1 + u) ^ (q - 1)) - -2 * q) / 4 := by positivity
      linarith

end EVIPaper.Sec4.HighDimension
