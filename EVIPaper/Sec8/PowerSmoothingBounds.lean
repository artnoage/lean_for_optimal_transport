module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PowerDensityBarrier
public import EVIPaper.Sec8.Powers
import EVIPaper.Sec8.PowerExtension
import Mathlib.Tactic

/-! Monotonicity in the energy, the two-regime bound in (4.10), and the coefficient of lower powers.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open Set

/-- The instant density envelope `shkPowerInstantBound A P c t` is nondecreasing in `c > 0`. -/
theorem shkPowerInstantBound_mono_energy {A P c₁ c₂ t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) (ht : 0 < t) :
    shkPowerInstantBound A P c₁ t ≤ shkPowerInstantBound A P c₂ t := by
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  let k : ℝ := 4 * P * (P - 1) * t
  have hk : 0 < k := by dsimp [k]; positivity
  -- Show `g x := (1 - exp (-x)) / x` is antitone on `(0, ∞)`.
  have hg_anti : AntitoneOn (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
    · exact (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn).div
        continuousOn_id fun x hx ↦ ne_of_gt hx
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      exact (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).neg.exp)).div
        (hasDerivAt_id x) hx'.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      have hd : HasDerivAt (fun y : ℝ ↦ (1 - Real.exp (-y)) / y)
          (((0 - Real.exp (-x) * (-1)) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x) hx'.ne'
      rw [hd.deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
      have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      linarith
  have hkc₁ : 0 < k * c₁ := mul_pos hk hc₁
  have hkc₂ : 0 < k * c₂ := mul_pos hk (hc₁.trans_le hc12)
  have hanti := hg_anti hkc₁ hkc₂ (mul_le_mul_of_nonneg_left hc12 hk.le)
  have hden1 : 0 < 1 - Real.exp (-(k * c₁)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hkc₁))
  have hden2 : 0 < 1 - Real.exp (-(k * c₂)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hkc₂))
  have hratio : c₁ / (1 - Real.exp (-(k * c₁))) ≤ c₂ / (1 - Real.exp (-(k * c₂))) := by
    have h1 := (div_le_div_iff₀ hkc₂ hkc₁).mp hanti
    have h2 : c₁ * (1 - Real.exp (-(k * c₂))) ≤ c₂ * (1 - Real.exp (-(k * c₁))) := by
      have : k * (c₁ * (1 - Real.exp (-(k * c₂)))) ≤ k * (c₂ * (1 - Real.exp (-(k * c₁)))) := by
        linarith
      exact le_of_mul_le_mul_left this hk
    exact (div_le_div_iff₀ hden1 hden2).mpr h2
  have hinner : c₁ / (A * (1 - Real.exp (-4 * P * (P - 1) * c₁ * t))) ≤
      c₂ / (A * (1 - Real.exp (-4 * P * (P - 1) * c₂ * t))) := by
    have he1 : -4 * P * (P - 1) * c₁ * t = -(k * c₁) := by dsimp [k]; ring
    have he2 : -4 * P * (P - 1) * c₂ * t = -(k * c₂) := by dsimp [k]; ring
    rw [he1, he2, mul_comm A, ← div_div, mul_comm A, ← div_div]
    exact div_le_div_of_nonneg_right hratio hA.le
  unfold shkPowerInstantBound
  exact Real.rpow_le_rpow
    (div_nonneg hc₁.le (mul_pos hA (by
      have he1 : -4 * P * (P - 1) * c₁ * t = -(k * c₁) := by dsimp [k]; ring
      rwa [he1])).le)
    hinner (one_div_pos.mpr hP1).le

/-- Elementary two-regime upper bound in (4.10):
`shkPowerInstantBound A P E (t / 2) ≤ (1 / (2 * A * P * (P - 1) * t) + E / A) ^ (1 / (P - 1))`. -/
theorem shkPowerInstantBound_half_le_twoRegime {A P E t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hE : 0 < E) (ht : 0 < t) :
    shkPowerInstantBound A P E (t / 2) ≤
      (1 / (2 * A * P * (P - 1) * t) + E / A) ^ (1 / (P - 1)) := by
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  let x : ℝ := 2 * P * (P - 1) * E * t
  have hx : 0 < x := by dsimp [x]; positivity
  have halg := PowerExtension.div_one_sub_exp_neg_le hx
  have hexp_eq : -4 * P * (P - 1) * E * (t / 2) = -x := by dsimp [x]; ring
  have hden_pos : 0 < 1 - Real.exp (-x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hbase : E / (A * (1 - Real.exp (-x))) ≤ 1 / (2 * A * P * (P - 1) * t) + E / A := by
    have hrew : E / (A * (1 - Real.exp (-x))) =
        1 / (2 * A * P * (P - 1) * t) * (x / (1 - Real.exp (-x))) := by
      dsimp [x]; field_simp [hA.ne', hP0.ne', hP1.ne', ht.ne', hden_pos.ne']
    rw [hrew]
    calc 1 / (2 * A * P * (P - 1) * t) * (x / (1 - Real.exp (-x)))
        ≤ 1 / (2 * A * P * (P - 1) * t) * (1 + x) :=
          mul_le_mul_of_nonneg_left halg (by positivity)
      _ = 1 / (2 * A * P * (P - 1) * t) + E / A := by
          dsimp [x]; field_simp [hA.ne', hP0.ne', hP1.ne', ht.ne']
  unfold shkPowerInstantBound
  rw [hexp_eq]
  exact Real.rpow_le_rpow (div_nonneg hE.le (mul_pos hA hden_pos).le) hbase (one_div_pos.mpr hP1).le

/-- Sum of coefficients of strictly lower exponents `p i < P` (`0` for single-exponent powers). -/
noncomputable def powerLowCoefficient {ι : Type*} [Fintype ι] (α p : ι → ℝ) (P : ℝ) : ℝ :=
  by classical exact ∑ i ∈ Finset.univ.filter (fun i ↦ p i < P), α i

theorem powerLowCoefficient_nonneg {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (P : ℝ) :
    0 ≤ powerLowCoefficient α p P := by
  classical exact Finset.sum_nonneg fun i _ ↦ hα i

theorem powerLowCoefficient_eq_zero_of_eq {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    (heq : ∀ i, p i = P) : powerLowCoefficient α p P = 0 := by
  classical
  unfold powerLowCoefficient
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hlt : p i < P := (Finset.mem_filter.mp hi).2
  exact absurd (heq i) (ne_of_lt hlt)

/-! ## The constants of D2–D3, Lemma 4.2 (antigravity, codex) -/

/-- Dissipation exponent `k = γ - 1 = 1 + 2 / (d * (P - 1))` of `D2-D3.md` Lemma 4.2. -/
noncomputable def powerDissipationK (d : ℕ) (P : ℝ) : ℝ :=
  1 + 2 / ((d : ℝ) * (P - 1))

theorem one_div_powerDissipationK {d : ℕ} (hd : 1 ≤ d) {P : ℝ} (hP : 1 < P) :
    1 / powerDissipationK d P = ((d : ℝ) * (P - 1)) / ((d : ℝ) * (P - 1) + 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hdp : 0 < (d : ℝ) * (P - 1) := mul_pos hd0 hP1
  unfold powerDissipationK
  field_simp [hdp.ne', show (d : ℝ) * (P - 1) + 2 ≠ 0 by positivity]

/-- Exact paper choice of `η` in `D2-D3.md` Lemma 4.2 (`D2-D3.md:504`):
`η = (powerTopCoefficient α p P)⁻¹` when `powerLowCoefficient α p P = 0` (single active exponent),
and `η = (2 * ∑ i, α i)⁻¹` when `powerLowCoefficient α p P ≠ 0` (genuine mixture). -/
noncomputable def powerDissipationEta {ι : Type*} [Fintype ι] (α p : ι → ℝ) (P : ℝ) : ℝ :=
  if powerLowCoefficient α p P = 0 then (powerTopCoefficient α p P)⁻¹
  else (2 * ∑ i, α i)⁻¹

theorem powerDissipationEta_of_low_zero {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    (h : powerLowCoefficient α p P = 0) :
    powerDissipationEta α p P = (powerTopCoefficient α p P)⁻¹ := by
  simp [powerDissipationEta, h]

theorem powerDissipationEta_of_low_ne_zero {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    (h : powerLowCoefficient α p P ≠ 0) :
    powerDissipationEta α p P = (2 * ∑ i, α i)⁻¹ := by
  simp [powerDissipationEta, h]

theorem powerDissipationEta_pos {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    (hα : ∀ i, 0 ≤ α i) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    0 < powerDissipationEta α p P := by
  obtain ⟨j, hj, hjP⟩ := hatt
  have hAtop : 0 < powerTopCoefficient α p P := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hM : 0 < ∑ i, α i := hj.trans_le (Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ j))
  unfold powerDissipationEta
  split_ifs
  · exact inv_pos.mpr hAtop
  · exact inv_pos.mpr (by positivity)

/-- Exact paper dissipation threshold `E_thr` in `D2-D3.md` Lemma 4.2 (`D2-D3.md:506`). -/
noncomputable def powerDissipationThreshold {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS κ : ℝ) : ℝ :=
  let A_top := powerTopCoefficient α p P
  let A_low := powerLowCoefficient α p P
  let η := powerDissipationEta α p P
  max (2 * A_low) (η⁻¹ * (2 * CS * κ / (A_top * η)) ^ ((d : ℝ) * (P - 1)))

theorem powerDissipationThreshold_nonneg {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (P : ℝ) (d : ℕ) (CS κ : ℝ) :
    0 ≤ powerDissipationThreshold α p P d CS κ :=
  (mul_nonneg zero_le_two (powerLowCoefficient_nonneg hα P)).trans (le_max_left _ _)

theorem powerDissipationThreshold_kappa_zero {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) {P : ℝ} (hP : 1 < P) {d : ℕ} (hd : 1 ≤ d) (CS : ℝ) :
    powerDissipationThreshold α p P d CS 0 = 2 * powerLowCoefficient α p P := by
  have hdp : 0 < (d : ℝ) * (P - 1) := mul_pos (Nat.cast_pos.mpr hd) (sub_pos.mpr hP)
  unfold powerDissipationThreshold
  dsimp only
  rw [mul_zero, zero_div, Real.zero_rpow hdp.ne', mul_zero,
    max_eq_left (mul_nonneg zero_le_two (powerLowCoefficient_nonneg hα P))]

theorem powerDissipationThreshold_eq_zero {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) {P : ℝ} (hP : 1 < P) {d : ℕ} (hd : 1 ≤ d) (CS : ℝ)
    (hlow : powerLowCoefficient α p P = 0) :
    powerDissipationThreshold α p P d CS 0 = 0 := by
  rw [powerDissipationThreshold_kappa_zero hα hP hd CS, hlow, mul_zero]

theorem powerDissipationThreshold_single {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    {P : ℝ} {d : ℕ} {CS κ : ℝ} (hCS : 0 ≤ CS) (hκ : 0 ≤ κ)
    (hAtop : 0 < powerTopCoefficient α p P) (hlow : powerLowCoefficient α p P = 0) :
    powerDissipationThreshold α p P d CS κ =
      powerTopCoefficient α p P * (2 * CS * κ) ^ ((d : ℝ) * (P - 1)) := by
  unfold powerDissipationThreshold
  dsimp only
  rw [hlow, powerDissipationEta_of_low_zero hlow, mul_zero, inv_inv, mul_inv_cancel₀ hAtop.ne',
    div_one, max_eq_right (mul_nonneg hAtop.le (Real.rpow_nonneg (by positivity) _))]

/-- Exact paper slope-squared dissipation prefactor `c_*` in `D2-D3.md` Lemma 4.2 (`D2-D3.md:506–507`):
uses denominator `2 * CS` when `κ ≠ 0`, and drops the factor `2` (denominator `CS`) when `κ = 0`,
since no `κ` absorption term needs to be split off. -/
noncomputable def powerDissipationConst {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS κ : ℝ) : ℝ :=
  let A_top := powerTopCoefficient α p P
  let η := powerDissipationEta α p P
  let denom := if κ = 0 then CS else 2 * CS
  (A_top * (P - 1) * η ^ (1 + 1 / ((d : ℝ) * (P - 1))) / denom) ^ 2

theorem powerDissipationConst_of_kappa_ne_zero {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    powerDissipationConst α p P d CS κ =
      (powerTopCoefficient α p P * (P - 1) *
        (powerDissipationEta α p P) ^ (1 + 1 / ((d : ℝ) * (P - 1))) / (2 * CS)) ^ 2 := by
  simp [powerDissipationConst, hκ]

theorem powerDissipationConst_of_kappa_zero {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS : ℝ) :
    powerDissipationConst α p P d CS 0 =
      (powerTopCoefficient α p P * (P - 1) *
        (powerDissipationEta α p P) ^ (1 + 1 / ((d : ℝ) * (P - 1))) / CS) ^ 2 := by
  simp [powerDissipationConst]

theorem powerDissipationConst_single_kappa_zero {ι : Type*} [Fintype ι]
    {α p : ι → ℝ} {P : ℝ} {d : ℕ} (CS : ℝ)
    (hAtop : 0 < powerTopCoefficient α p P) (hlow : powerLowCoefficient α p P = 0) :
    powerDissipationConst α p P d CS 0 =
      ((P - 1) / (CS * (powerTopCoefficient α p P) ^ (1 / ((d : ℝ) * (P - 1))))) ^ 2 := by
  rw [powerDissipationConst_of_kappa_zero, powerDissipationEta_of_low_zero hlow]
  congr 1
  set A := powerTopCoefficient α p P
  set r := 1 / ((d : ℝ) * (P - 1))
  rw [Real.rpow_add (inv_pos.mpr hAtop), Real.rpow_one, Real.inv_rpow hAtop.le]
  rw [show A * (P - 1) * (A⁻¹ * (A ^ r)⁻¹) = (P - 1) * (A * A⁻¹) * (A ^ r)⁻¹ by ring,
    mul_inv_cancel₀ hAtop.ne', mul_one, ← div_eq_mul_inv, div_div, mul_comm (A ^ r) CS]

theorem powerDissipationConst_pos {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    {d : ℕ} {CS κ : ℝ} (hP : 1 < P) (hCS : 0 < CS)
    (hα : ∀ i, 0 ≤ α i) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    0 < powerDissipationConst α p P d CS κ := by
  obtain ⟨j, hj, hjP⟩ := hatt
  have hAtop : 0 < powerTopCoefficient α p P := hj.trans_le (le_powerTopCoefficient_of_eq hα j hjP)
  have hη : 0 < powerDissipationEta α p P := powerDissipationEta_pos hα ⟨j, hj, hjP⟩
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  unfold powerDissipationConst
  dsimp only
  split_ifs
  · exact sq_pos_of_pos (by positivity)
  · exact sq_pos_of_pos (by positivity)

/-- Exact paper energy prefactor `C_E = ((γ - 1) * c_*) ^ (-α_{d,p}) = (k * C) ^ (-(1 / k))`
of `D2-D3.md` Lemma 4.2(2) (equation `(4.7)`). -/
noncomputable def powerEnergyPrefactor {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS κ : ℝ) : ℝ :=
  (powerDissipationK d P * powerDissipationConst α p P d CS κ) ^ (-(1 / powerDissipationK d P))

theorem powerEnergyPrefactor_pos {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    {d : ℕ} {CS κ : ℝ} (hd : 1 ≤ d) (hP : 1 < P) (hCS : 0 < CS)
    (hα : ∀ i, 0 ≤ α i) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    0 < powerEnergyPrefactor α p P d CS κ := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hk : 0 < powerDissipationK d P := by unfold powerDissipationK; positivity
  have hC : 0 < powerDissipationConst α p P d CS κ := powerDissipationConst_pos hP hCS hα hatt
  exact Real.rpow_pos_of_pos (mul_pos hk hC) _

/-- Exact paper universal energy envelope `E^*(t) = max E_thr (C_E * t ^ (-α_{d,p}))`
of `D2-D3.md` Lemma 4.2(2) and Theorem 4.1(2) (equations `(4.7)` and `(4.9)`). -/
noncomputable def powerEnergyEnvelope {ι : Type*} [Fintype ι]
    (α p : ι → ℝ) (P : ℝ) (d : ℕ) (CS κ t : ℝ) : ℝ :=
  max (powerDissipationThreshold α p P d CS κ)
    (powerEnergyPrefactor α p P d CS κ * t ^ (-(1 / powerDissipationK d P)))

theorem powerEnergyEnvelope_pos {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    {d : ℕ} {CS κ t : ℝ} (hd : 1 ≤ d) (hP : 1 < P) (hCS : 0 < CS) (ht : 0 < t)
    (hα : ∀ i, 0 ≤ α i) (hatt : ∃ j, 0 < α j ∧ p j = P) :
    0 < powerEnergyEnvelope α p P d CS κ t :=
  lt_of_lt_of_le (mul_pos (powerEnergyPrefactor_pos hd hP hCS hα hatt) (Real.rpow_pos_of_pos ht _))
    (le_max_right _ _)

theorem powerEnergyEnvelope_of_low_zero_kappa_zero {ι : Type*} [Fintype ι] {α p : ι → ℝ} {P : ℝ}
    {d : ℕ} {CS t : ℝ} (hd : 1 ≤ d) (hP : 1 < P) (hCS : 0 < CS) (ht : 0 < t)
    (hα : ∀ i, 0 ≤ α i) (hatt : ∃ j, 0 < α j ∧ p j = P) (hlow : powerLowCoefficient α p P = 0) :
    powerEnergyEnvelope α p P d CS 0 t =
      powerEnergyPrefactor α p P d CS 0 * t ^ (-(1 / powerDissipationK d P)) := by
  unfold powerEnergyEnvelope
  rw [powerDissipationThreshold_eq_zero hα hP hd CS hlow,
    max_eq_right (mul_pos (powerEnergyPrefactor_pos hd hP hCS hα hatt) (Real.rpow_pos_of_pos ht _)).le]

end EVIPaper.Sec8
