module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Criterion
public import EVIPaper.Sec4.ShiftedPowers

/-! # The sufficient criterion in profile coordinates and on shifted powers

The comparison of exponent ranges in Remark 4.16(a) is due to antigravity.
Canonical integration and the change of variables in Remark 4.7 are by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology
open EVIPaper.Sec2

/-! ### The threshold `κ_d` of `(4.7)` and its comparison with `q_d` -/

/-- The threshold `κ_d = (3d - 2) / (2(d + 2))` of criterion `(4.7)` (`ex:eq-Kd`). -/
noncomputable def kappaD (d : ℝ) : ℝ := (3 * d - 2) / (2 * (d + 2))

/-! ### Remark 4.7. The sufficient criterion in the profile variable -/

theorem kappaD_lt_three_halves {d : ℝ} (hd : 0 ≤ d) : kappaD d < 3 / 2 := by
  rw [kappaD, div_lt_iff₀ (by linarith : 0 < 2 * (d + 2))]
  linarith

/-- The residual in (4.7) is linear in the density and its derivatives. -/
theorem ex_rem_Kd_linear (d : ℕ) (a u : ℝ) (E E1 E2 H H1 H2 : ℝ → ℝ) :
    Aq (fun c ↦ E2 c + a * H2 c) u -
        kappaD d * Rq (fun c ↦ E c + a * H c) (fun c ↦ E1 c + a * H1 c) u =
      (Aq E2 u - kappaD d * Rq E E1 u) + a * (Aq H2 u - kappaD d * Rq H H1 u) := by
  simp only [Aq, Rq]
  ring

/-- At positive density the two sides have residuals differing by the positive factor
`u / (d² s)`, where `s = u^(1/d)` and `P = sG' - G`. -/
theorem ex_rem_Kd_profile {d : ℕ} (hd : d ≠ 0) {u : ℝ} (hu : 0 < u) (G G1 G2 : ℝ → ℝ) :
    let s := root d u
    kappaD d * Rq (Eof d G) (E1of d G G1) u ≤ Aq (E2of d G G1 G2) u ↔
      ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) / (2 * (d + 2)) ≤ s ^ 2 * G2 s := by
  let s := root d u
  have hs : 0 < s := root_pos hu
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have factor : 0 < u / ((d : ℝ) ^ 2 * s) := by positivity
  have residual :
      Aq (E2of d G G1 G2) u - kappaD d * Rq (Eof d G) (E1of d G G1) u =
        u / ((d : ℝ) ^ 2 * s) *
          (s ^ 2 * G2 s - ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) / (2 * (d + 2))) := by
    rw [Rq_ofG hd hu]
    dsimp only [s, Aq, E2of, kappaD]
    field_simp [show root (d : ℝ) u ≠ 0 from hs.ne']
    ring
  dsimp only
  rw [← sub_nonneg, residual, mul_nonneg_iff_of_pos_left factor, sub_nonneg]

/-- Criterion (4.7) for every positive density, written for every positive profile variable. -/
theorem ex_rem_Kd_profile_iff {d : ℕ} (hd : d ≠ 0) (G G1 G2 : ℝ → ℝ) :
    (∀ u : ℝ, 0 < u → kappaD d * Rq (Eof d G) (E1of d G G1) u ≤ Aq (E2of d G G1 G2) u) ↔
      ∀ s : ℝ, 0 < s →
        ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) / (2 * (d + 2)) ≤ s ^ 2 * G2 s := by
  constructor
  · intro h s hs
    have hu := pow_pos hs d
    simpa only [root_pow hd hs.le] using (ex_rem_Kd_profile hd hu G G1 G2).mp (h _ hu)
  · intro h u hu
    exact (ex_rem_Kd_profile hd hu G G1 G2).mpr (h _ (root_pos hu))

/-- The sufficient estimate on the profile gives the LMS rate twice the finite initial slope
of the density from Theorem 4.6. -/
theorem ex_rem_Kd_of_profile {d : ℕ} (hd : d ≠ 0) {G G1 G2 : ℝ → ℝ}
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s) (hE : IsEnergyDensity (Eof d G))
    {e0 : ℝ} (he0 : slopeZero (Eof d G) = (e0 : EReal))
    (hK : ∀ s : ℝ, 0 < s →
      ((d : ℝ) - 2) ^ 2 * (s * G1 s - G s) / (2 * (d + 2)) ≤ s ^ 2 * G2 s) :
    LMSCondition d (2 * e0) (Eof d G) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hE1 := fun (u : ℝ) (hu : 0 < u) ↦ hasDerivAt_Eof hd' hG1 hu
  exact ex_Kd hd hE1 (fun _ hu ↦ hasDerivAt_E1of hd' hG1 hG2 hu)
    (fun _ hu ↦ Rq_nonneg_of_convexOn hE.convexOn hE.map_zero hE1 hu) he0.ge
    ((ex_rem_Kd_profile_iff hd G G1 G2).mpr hK)

/-- In dimension two the pointwise inequality in (4.7) is exactly `Q ≥ 0`.
The application of Theorem 4.6 retains its finite right slope at zero. -/
theorem ex_rem_Kd_two_iff_Q_nonneg (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    kappaD 2 * Rq E E1 u ≤ Aq E2 u ↔ 0 ≤ Qq 2 E E1 E2 u := by
  norm_num [kappaD, Qq]
  constructor <;> intro h <;> linarith

/-! ### The shifted-power threshold -/

theorem kappaD_pos {d : ℝ} (hd : 1 ≤ d) : 0 < kappaD d := by
  unfold kappaD
  apply div_pos <;> linarith

/-- Explicit values of `κ_d` for `d = 1, …, 7`. -/
theorem kappaD_values :
    kappaD 1 = 1 / 6 ∧ kappaD 2 = 1 / 2 ∧ kappaD 3 = 7 / 10 ∧ kappaD 4 = 5 / 6 ∧
      kappaD 5 = 13 / 14 ∧ kappaD 6 = 1 ∧ kappaD 7 = 19 / 18 := by
  unfold kappaD
  norm_num

/-- Exact gap identity: `κ_d - q_d = (d - 2)² / (4(d + 1)(d + 2))`. -/
theorem kappaD_sub_qd {d : ℝ} (hd : 0 ≤ d) :
    kappaD d - qd d = (d - 2) ^ 2 / (4 * (d + 1) * (d + 2)) := by
  have h1 : d + 1 ≠ 0 := by linarith
  have h2 : d + 2 ≠ 0 := by linarith
  unfold kappaD qd
  field_simp
  ring

theorem qd_le_kappaD {d : ℝ} (hd : 0 ≤ d) : qd d ≤ kappaD d := by
  have h := kappaD_sub_qd hd
  have hnn : 0 ≤ (d - 2) ^ 2 / (4 * (d + 1) * (d + 2)) := by positivity
  linarith

theorem qd_lt_kappaD {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≠ 2) : qd d < kappaD d := by
  have h := kappaD_sub_qd hd
  have hpos : 0 < (d - 2) ^ 2 / (4 * (d + 1) * (d + 2)) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hd2)) (by positivity)
  linarith

theorem kappaD_lt_one_iff {d : ℝ} (hd : 0 ≤ d) : kappaD d < 1 ↔ d < 6 := by
  unfold kappaD
  rw [div_lt_one (by linarith : (0 : ℝ) < 2 * (d + 2))]
  constructor <;> intro h <;> linarith

theorem one_le_kappaD_iff {d : ℝ} (hd : 0 ≤ d) : 1 ≤ kappaD d ↔ 6 ≤ d := by
  unfold kappaD
  rw [one_le_div (by linarith : (0 : ℝ) < 2 * (d + 2))]
  constructor <;> intro h <;> linarith

/-! ### Large-density limit `A(u) / R(u) → q` and linear-ratio equivalence -/

/-- `R(u) → +∞` as `u → +∞` for `0 < q < 1`. -/
theorem tendsto_shR_atTop {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (shR q) atTop atTop := by
  have hpow : Tendsto (fun u : ℝ => (1 + u) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq0).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  rw [tendsto_atTop]
  intro B
  have h1q : 0 < 1 - q := by linarith
  have hev := (tendsto_atTop.1 hpow ((B + 1) / (1 - q))).and (eventually_ge_atTop (0 : ℝ))
  filter_upwards [hev] with u ⟨huB, hu0⟩
  have hmul : B + 1 ≤ (1 - q) * (1 + u) ^ q := by
    have h := (div_le_iff₀ h1q).1 huB
    linarith
  linarith [shR_ge hq0.le hu0]

/-- For `0 < q < 1`, `shA q u / shR q u → q` as `u → ∞`. -/
theorem tendsto_shA_div_shR {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun u : ℝ => shA q u / shR q u) atTop (𝓝 q) := by
  have hhi : Tendsto (fun u : ℝ => q + q / shR q u) atTop (𝓝 q) := by
    simpa only [add_zero] using ((tendsto_shR_atTop hq0 hq1).const_div_atTop q).const_add q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hR := shR_pos hq0 hq1 hu
    exact (le_div_iff₀ hR).2 (shA_gt_mul_shR hq0 hq1 hu).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hR := shR_pos hq0 hq1 hu
    have hsub := shA_sub_mul_shR q u (by linarith)
    have hζ := zeta_le_one (q := q) (c := u) (by linarith) hu.le
    refine (div_le_iff₀ hR).2 ?_
    rw [add_mul, div_mul_cancel₀ _ hR.ne']
    nlinarith

/-- For `0 < q < 1`, `A(u) / R(u) → q` as `u → ∞` for `E_q`. -/
theorem tendsto_Aq_div_Rq_shifted {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun u : ℝ => Aq (shifted2 q) u / Rq (shifted q) (shifted1 q) u) atTop (𝓝 q) := by
  simpa only [Aq_shifted, Rq_shifted] using tendsto_shA_div_shR hq0 hq1

/-- For `0 < q < 1` and any real `κ`, `A(u) ≥ κ R(u)` holds for all `u > 0` if and only if
`κ ≤ q`. -/
theorem shifted_linear_ratio_iff {q κ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ u : ℝ, 0 < u → κ * Rq (shifted q) (shifted1 q) u ≤ Aq (shifted2 q) u) ↔ κ ≤ q := by
  constructor
  · intro h
    refine ge_of_tendsto (tendsto_Aq_div_Rq_shifted hq0 hq1) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hR : 0 < Rq (shifted q) (shifted1 q) u := by
      rw [Rq_shifted]
      exact shR_pos hq0 hq1 hu
    exact (le_div_iff₀ hR).2 (h u hu)
  · intro hκ u hu
    rw [Rq_shifted, Aq_shifted]
    have hR := shR_pos hq0 hq1 hu
    have hA := shA_gt_mul_shR hq0 hq1 hu
    nlinarith

/-- Whenever `0 < q < 1` and `q < κ`, the inequality `A(u) ≥ κ R(u)` fails eventually as
`u → ∞`. -/
theorem eventually_shifted_linear_ratio_lt {q κ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hκ : q < κ) :
    ∀ᶠ u : ℝ in atTop, Aq (shifted2 q) u < κ * Rq (shifted q) (shifted1 q) u := by
  filter_upwards [(tendsto_Aq_div_Rq_shifted hq0 hq1).eventually_lt_const hκ,
    eventually_gt_atTop (0 : ℝ)] with u hu hpos
  have hR : 0 < Rq (shifted q) (shifted1 q) u := by
    rw [Rq_shifted]
    exact shR_pos hq0 hq1 hpos
  exact (div_lt_iff₀ hR).1 hu

/-! ### Remark `ex:rem-shifted`(a): McCann `Q ≥ 0` and criterion `(4.7)` equivalences -/

/-- First sentence of Remark `ex:rem-shifted`(a): for `d ≥ 1` and `0 < q < 1`,
`Q(u) = d(A(u) - ((d-1)/d) R(u)) ≥ 0` on `(0, ∞)` if and only if `q ≥ (d-1)/d`. -/
theorem shifted_Qq_nonneg_iff {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ u : ℝ, 0 < u → 0 ≤ Qq d (shifted q) (shifted1 q) (shifted2 q) u) ↔
      ((d : ℝ) - 1) / d ≤ q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← shifted_linear_ratio_iff (κ := ((d : ℝ) - 1) / d) hq0 hq1]
  refine forall₂_congr fun u _ => ?_
  unfold Qq
  constructor
  · intro hQ
    have hmul : (((d : ℝ) - 1) / d * Rq (shifted q) (shifted1 q) u) * d ≤
        Aq (shifted2 q) u * d := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd0.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hd0
  · intro hA
    have hmul := mul_le_mul_of_nonneg_right hA hd0.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd0.ne'] at hmul
    linarith

/-- **Remark `ex:rem-shifted`(a), condition `(4.7)` equivalence** (in the `Rq`/`Aq` signature
of `ex_Kd`): for `0 < q < 1` and any integer `d ≥ 1`, `E_q` satisfies `(4.7)` on `(0, ∞)`
if and only if `q ≥ κ_d = (3d - 2) / (2(d + 2))`. -/
theorem shifted_Kd_iff (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ u : ℝ, 0 < u →
      (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u ≤
        Aq (shifted2 q) u) ↔
      kappaD d ≤ q :=
  shifted_linear_ratio_iff (κ := kappaD d) hq0 hq1

/-- Literal printed form of `(4.7)` (`u² E_q''(u) ≥ κ_d (u E_q'(u) - E_q(u))` for all `u > 0`)
for `0 < q < 1`. -/
theorem shifted_satisfies_eq_Kd_iff (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ u : ℝ, 0 < u →
      kappaD d * (u * shifted1 q u - shifted q u) ≤ u ^ 2 * shifted2 q u) ↔
      kappaD d ≤ q :=
  shifted_Kd_iff d hq0 hq1

/-- Whenever `0 < q < 1` and `q < κ_d`, criterion `(4.7)` fails eventually as `u → ∞`. -/
theorem eventually_shifted_fails_Kd (d : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hq : q < kappaD d) :
    ∀ᶠ u : ℝ in atTop,
      Aq (shifted2 q) u <
        (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u :=
  eventually_shifted_linear_ratio_lt hq0 hq1 hq

/-- Set description of the exponents `q ∈ (0, 1)` where `E_q` satisfies `(4.7)`:
for integer `d ≥ 1`, it equals `[κ_d, 1)`. -/
theorem shifted_Kd_set_eq {d : ℕ} (hd : 1 ≤ d) :
    {q : ℝ | 0 < q ∧ q < 1 ∧
      ∀ u : ℝ, 0 < u →
        (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u ≤
          Aq (shifted2 q) u} = Ico (kappaD d) 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  ext q
  constructor
  · rintro ⟨hq0, hq1, hK⟩
    exact ⟨(shifted_Kd_iff d hq0 hq1).1 hK, hq1⟩
  · rintro ⟨hκq, hq1⟩
    have hq0 : 0 < q := lt_of_lt_of_le (kappaD_pos hd1) hκq
    exact ⟨hq0, hq1, (shifted_Kd_iff d hq0 hq1).2 hκq⟩

/-- Set description of the exponents `q ∈ (0, 1)` covered by Theorem `ex:shifted`(b):
for integer `d ≥ 1`, it equals `[q_d, 1)`. -/
theorem shifted_qd_set_eq {d : ℕ} (hd : 1 ≤ d) :
    {q : ℝ | 0 < q ∧ q < 1 ∧ qd d ≤ q} = Ico (qd d) 1 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  ext q
  constructor
  · rintro ⟨_, hq1, hqd⟩
    exact ⟨hqd, hq1⟩
  · rintro ⟨hqd, hq1⟩
    exact ⟨lt_of_lt_of_le (qd_pos hd1) hqd, hq1, hqd⟩

/-! ### Dimension-by-dimension comparison of `[κ_d, 1)` and `[q_d, 1)` -/

/-- For every `d : ℕ`, `[κ_d, 1) ⊆ [q_d, 1)`. -/
theorem shifted_Kd_range_subset_qd_range (d : ℕ) :
    Ico (kappaD d) 1 ⊆ Ico (qd d) 1 :=
  Ico_subset_Ico_left (qd_le_kappaD (Nat.cast_nonneg d))

/-- For `d = 2`, `[κ_2, 1) = [q_2, 1) = [1/2, 1)`. -/
theorem shifted_Kd_range_eq_two :
    Ico (kappaD (2 : ℕ)) 1 = Ico (qd (2 : ℕ)) 1 := by
  have h : kappaD (2 : ℕ) = qd (2 : ℕ) := by
    unfold kappaD qd
    norm_num
  rw [h]

/-- For `1 ≤ d < 8` with `d ≠ 2`, `[κ_d, 1) ⊂ [q_d, 1)` (strictly smaller). -/
theorem shifted_Kd_range_ssubset_of_ne_two_lt_eight {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≠ 2)
    (hd8 : d < 8) :
    Ico (kappaD d) 1 ⊂ Ico (qd d) 1 := by
  refine ⟨shifted_Kd_range_subset_qd_range d, fun hsub => ?_⟩
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd8' : (d : ℝ) < 8 := by exact_mod_cast hd8
  have hmem : qd d ∈ Ico (kappaD d) 1 := hsub ⟨le_rfl, qd_lt_one hd1' hd8'⟩
  have hlt : qd d < kappaD d := qd_lt_kappaD (Nat.cast_nonneg d) (by exact_mod_cast hd2)
  linarith [hmem.1]

/-- For `d = 1`, `[κ_1, 1) = [1/6, 1) ⊂ [1/8, 1) = [q_1, 1)`. -/
theorem shifted_Kd_range_ssubset_one :
    Ico (kappaD (1 : ℕ)) 1 ⊂ Ico (qd (1 : ℕ)) 1 :=
  shifted_Kd_range_ssubset_of_ne_two_lt_eight le_rfl (by omega) (by omega)

/-- For `3 ≤ d ≤ 7`, `[κ_d, 1) ⊂ [q_d, 1)` (strictly smaller). -/
theorem shifted_Kd_range_ssubset_three_to_seven {d : ℕ} (hd3 : 3 ≤ d) (hd7 : d ≤ 7) :
    Ico (kappaD d) 1 ⊂ Ico (qd d) 1 :=
  shifted_Kd_range_ssubset_of_ne_two_lt_eight (by omega) (by omega) (by omega)

/-- For `d ≥ 6`, `κ_d ≥ 1`, so `[κ_d, 1) = ∅`: criterion `(4.7)` covers no shifted power
`E_q` (`0 < q < 1`), whereas `[q_d, 1)` remains nonempty for `d = 6, 7`. -/
theorem shifted_Kd_range_empty_ge_six {d : ℕ} (hd6 : 6 ≤ d) :
    Ico (kappaD d) 1 = ∅ :=
  Ico_eq_empty_of_le ((one_le_kappaD_iff (Nat.cast_nonneg d)).2 (by exact_mod_cast hd6))

/-- For `d ≥ 8`, both `[κ_d, 1)` and `[q_d, 1)` are empty. -/
theorem shifted_Kd_and_qd_ranges_empty_ge_eight {d : ℕ} (hd8 : 8 ≤ d) :
    Ico (kappaD d) 1 = ∅ ∧ Ico (qd d) 1 = ∅ :=
  ⟨shifted_Kd_range_empty_ge_six (by omega),
    Ico_eq_empty_of_le (one_le_qd (by exact_mod_cast hd8))⟩

/-- Exact characterization of strict inclusion for integer `d ≥ 1`:
`[κ_d, 1) ⊂ [q_d, 1)` if and only if `d = 1` or `3 ≤ d ≤ 7`. -/
theorem shifted_Kd_range_ssubset_iff {d : ℕ} (hd : 1 ≤ d) :
    Ico (kappaD d) 1 ⊂ Ico (qd d) 1 ↔ d = 1 ∨ (3 ≤ d ∧ d ≤ 7) := by
  constructor
  · intro hss
    by_contra h
    have hcases : d = 2 ∨ 8 ≤ d := by omega
    rcases hcases with rfl | hd8
    · exact hss.ne shifted_Kd_range_eq_two
    · obtain ⟨h1, h2⟩ := shifted_Kd_and_qd_ranges_empty_ge_eight hd8
      exact hss.ne (by rw [h1, h2])
  · rintro (rfl | ⟨hd3, hd7⟩)
    · exact shifted_Kd_range_ssubset_one
    · exact shifted_Kd_range_ssubset_three_to_seven hd3 hd7

/-- Exact characterization of simultaneous emptiness for integer `d ≥ 1`:
`[κ_d, 1) = ∅ ∧ [q_d, 1) = ∅` if and only if `d ≥ 8`. -/
theorem shifted_Kd_and_qd_ranges_empty_iff {d : ℕ} (hd : 1 ≤ d) :
    (Ico (kappaD d) 1 = ∅ ∧ Ico (qd d) 1 = ∅) ↔ 8 ≤ d := by
  constructor
  · rintro ⟨_, hqd⟩
    by_contra h
    have hd8 : d < 8 := by omega
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd8' : (d : ℝ) < 8 := by exact_mod_cast hd8
    have hmem : qd d ∈ Ico (qd d) 1 := ⟨le_rfl, qd_lt_one hd1' hd8'⟩
    rw [hqd] at hmem
    exact hmem
  · exact shifted_Kd_and_qd_ranges_empty_ge_eight

/-- Exact characterization of equality for integer `d ≥ 1`:
`[κ_d, 1) = [q_d, 1)` if and only if `d = 2` (nonempty) or `d ≥ 8` (both empty). -/
theorem shifted_Kd_range_eq_qd_range_iff {d : ℕ} (hd : 1 ≤ d) :
    Ico (kappaD d) 1 = Ico (qd d) 1 ↔ d = 2 ∨ 8 ≤ d := by
  constructor
  · intro heq
    by_contra h
    have hss : Ico (kappaD d) 1 ⊂ Ico (qd d) 1 :=
      (shifted_Kd_range_ssubset_iff hd).2 (by omega)
    exact hss.ne heq
  · rintro (rfl | hd8)
    · exact shifted_Kd_range_eq_two
    · obtain ⟨h1, h2⟩ := shifted_Kd_and_qd_ranges_empty_ge_eight hd8
      rw [h1, h2]

/-- **Remark `ex:rem-shifted`(a) (complete range comparison).**  For integer `d ≥ 1`:
1. The set of `q ∈ (0, 1)` satisfying `(4.7)` is `[κ_d, 1)`, contained in `[q_d, 1)`.
2. `[κ_d, 1) ⊂ [q_d, 1)` iff `d = 1` or `3 ≤ d ≤ 7`.
3. `[κ_2, 1) = [q_2, 1)` (nonempty).
4. Both `[κ_d, 1)` and `[q_d, 1)` are empty iff `d ≥ 8`. -/
theorem ex_rem_shifted_a_range_comparison {d : ℕ} (hd : 1 ≤ d) :
    ({q : ℝ | 0 < q ∧ q < 1 ∧
        ∀ u : ℝ, 0 < u →
          (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u ≤
            Aq (shifted2 q) u} = Ico (kappaD d) 1) ∧
      (Ico (kappaD d) 1 ⊆ Ico (qd d) 1) ∧
      (Ico (kappaD d) 1 ⊂ Ico (qd d) 1 ↔ d = 1 ∨ (3 ≤ d ∧ d ≤ 7)) ∧
      (d = 2 → Ico (kappaD d) 1 = Ico (qd d) 1 ∧ (Ico (kappaD d) 1).Nonempty) ∧
      ((Ico (kappaD d) 1 = ∅ ∧ Ico (qd d) 1 = ∅) ↔ 8 ≤ d) := by
  refine ⟨shifted_Kd_set_eq hd, shifted_Kd_range_subset_qd_range d,
    shifted_Kd_range_ssubset_iff hd, ?_, shifted_Kd_and_qd_ranges_empty_iff hd⟩
  rintro rfl
  refine ⟨shifted_Kd_range_eq_two, 1 / 2, ?_⟩
  have h2 : kappaD (2 : ℕ) = 1 / 2 := by
    unfold kappaD
    norm_num
  rw [h2]
  constructor <;> norm_num

/-! ### Comparison of Theorem `ex:Kd` and Theorem `ex:shifted`(b) on `E_q` -/

/-- Whenever `0 < q < 1` and `E_q` satisfies `(4.7)` in dimension `d ≥ 1`, Theorem `ex:Kd`
yields `LMSCondition d (-2 * q) (shifted q)`. -/
theorem shifted_lms_via_ex_Kd {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hK : ∀ u : ℝ, 0 < u →
      (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u ≤ Aq (shifted2 q) u) :
    LMSCondition d (-2 * q) (shifted q) := by
  have h := ex_Kd (d := d) (E := shifted q) (E1 := shifted1 q) (E2 := shifted2 q)
    (Nat.ne_of_gt hd)
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith))
    (fun u hu => by rw [Rq_shifted]; exact (shR_pos hq0 hq1 hu).le)
    (e0 := -q)
    (by rw [slopeZero_shifted hq0.le hq1.le])
    hK
  simpa only [mul_neg, neg_mul] using h

/-- For shifted powers, the direct estimate of Theorem `ex:shifted`(b) is at least as good
as Theorem `ex:Kd`: every `q ∈ (0, 1)` satisfying `(4.7)` already satisfies `q_d ≤ q`,
so `ex_shifted_b` gives the same constant `-2q`. -/
theorem shifted_Kd_implies_shifted_b {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hK : ∀ u : ℝ, 0 < u →
      (3 * (d : ℝ) - 2) / (2 * (d + 2)) * Rq (shifted q) (shifted1 q) u ≤ Aq (shifted2 q) u) :
    qd d ≤ q ∧ LMSCondition d (-2 * q) (shifted q) := by
  have hκ : kappaD d ≤ q := (shifted_Kd_iff d hq0 hq1).1 hK
  have hqd : qd d ≤ q := (qd_le_kappaD (Nat.cast_nonneg d)).trans hκ
  exact ⟨hqd, ex_shifted_b (Nat.ne_of_gt hd) hqd hq1⟩

end EVIPaper.Sec4
