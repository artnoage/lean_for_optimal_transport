module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec3.Powers
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec7.Growth
public import EVIPaper.Sec7.FarCut
public import EVIPaper.Sec8.Sublevel

/-!
# Section 8.4–8.5: sums of powers, scalar cores

Paper: `sec-sublevel.tex`, Sections `sub:ss-compact` and `sub:ss-unbdd`: the density
`sub:eq-E`, the constants `sub:eq-lam`, the elementary properties `sub:eq-Mbound`,
`sub:eq-cut`, Theorem `sub:resolvent`, Lemma `sub:growth`.

Everything in this file is at the level of real variables, of integrals on an abstract
measure space, or of an abstract cone/sphere; nothing is at the level of `HK`, `SHK` on
measures.

* `powerE α p`, `powerE' α p`: `E(c) = ∑ αᵢ c^{pᵢ}` and `E'(c) = ∑ αᵢ pᵢ c^{pᵢ-1}`
  (`sub:eq-E`), over a finite index type.
* `powerE_scale` (`E(az) ≤ a^p E(z)`, `a ≥ 1`), `powerE_le_mul_deriv` (`E(a) ≤ a E'(a)`),
  `powerE'_mono`, `sub_eq_Mbound` (`sub:eq-Mbound`), `rpow_le_add` (`c^q ≤ c + c^p`),
  `powerE_increment`, `powerE_increment_le` (convexity and monotonicity of `E'`).
* `cut_factor_le`, `sub_eq_cut`, `sub_eq_cut_integral`: the normalisation estimate
  `sub:eq-cut` and the increment bound.
* `powerLam`, `powerG`, `sl_of_tr_powers`: (SL) with `λ_c = -p 2^{p+1} c`, `g(c) = 2^p c`
  (`sub:eq-lam`) for the restriction to the base of a cone, from Sec3 `tr_powers`.
* `sub_resolvent_*`: the scalar core of Theorem `sub:resolvent` (the constants `7/8`,
  `13/16`, `87/256`, `β = 2^{p+2}c`, `τβ ≤ 1/16`, `κ ≥ 3/8`, the bound
  `a ≤ 16ε + (16/3)τδ`), using Sec7 `shk_eq_farcut`; `sub_exists_scheme`: existence of the
  scheme for all steps from the existence of minimisers on the sublevel.
* `sub_G1`, `sub_G2_scalar`, `sub_G2`, `sub_growth_energy`: the verification of (G1), (G2)
  of Lemma `shk:growth` for bounded densities with `ω = E'(M)` (Lemma `sub:growth`).
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.Sec7

/-! ### The density `E(c) = ∑ αᵢ c^{pᵢ}` -/

section Density

variable {ι : Type*} [Fintype ι] {α p : ι → ℝ}

/-- **`sub:eq-E`**: `E(c) = ∑ᵢ αᵢ c^{pᵢ}`. -/
noncomputable def powerE (α p : ι → ℝ) (c : ℝ) : ℝ := ∑ i, α i * c ^ p i

/-- `E'(c) = ∑ᵢ αᵢ pᵢ c^{pᵢ-1}`. -/
noncomputable def powerE' (α p : ι → ℝ) (c : ℝ) : ℝ := ∑ i, α i * p i * c ^ (p i - 1)

/-- The coefficient of the maximal power in the sum `sub:eq-E`, summing all terms of exponent `P`.
Author: codex. -/
noncomputable def powerTopCoefficient (α p : ι → ℝ) (P : ℝ) : ℝ :=
  ∑ i, if p i = P then α i else 0

theorem le_powerTopCoefficient_of_eq (hα : ∀ i, 0 ≤ α i) {P : ℝ} (j : ι) (hj : p j = P) :
    α j ≤ powerTopCoefficient α p P := by
  have hnonneg (i : ι) : 0 ≤ (if p i = P then α i else 0) := by split_ifs <;> simp_all
  simpa only [powerTopCoefficient, ite_eq_left hj] using
    Finset.single_le_sum (f := fun i ↦ if p i = P then α i else 0)
      (fun i _ ↦ hnonneg i) (Finset.mem_univ j)

/-- All terms with exponent `P` contribute to the derivative bound at nonnegative density. -/
theorem powerTopCoefficient_mul_le_powerE' (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 0 ≤ p i)
    (P : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    powerTopCoefficient α p P * P * c ^ (P - 1) ≤ powerE' α p c := by
  simp only [powerTopCoefficient, powerE', Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i = P
  · simp [hi]
  · simp only [ite_eq_right hi, zero_mul]
    exact mul_nonneg (mul_nonneg (hα i) (hp i)) (Real.rpow_nonneg hc _)

theorem powerE_zero (hp : ∀ i, 1 ≤ p i) : powerE α p 0 = 0 := by
  unfold powerE
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Real.zero_rpow (by linarith [hp i]), mul_zero]

theorem powerE_nonneg (hα : ∀ i, 0 ≤ α i) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ powerE α p c :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (Real.rpow_nonneg hc _)

theorem powerE'_nonneg (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ powerE' α p c :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hα i) (by linarith [hp i])) (Real.rpow_nonneg hc _)

/-- `E'` is non-decreasing on `[0,∞)`. -/
theorem powerE'_mono (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : powerE' α p a ≤ powerE' α p b :=
  Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab (by linarith [hp i]))
      (mul_nonneg (hα i) (by linarith [hp i]))

/-- `E'` is continuous. -/
theorem continuous_powerE' (hp : ∀ i, 1 ≤ p i) : Continuous (powerE' α p) :=
  continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Real.continuous_rpow_const (by linarith [hp i]))

/-- **`E(az) ≤ a^p E(z)` for `a ≥ 1`** (`p ≥ pᵢ` for all `i`); used in the proof of Theorem
`tr:powers` and for `sub:eq-cut`. -/
theorem powerE_scale (hα : ∀ i, 0 ≤ α i) {P : ℝ} (hP : ∀ i, p i ≤ P) {a z : ℝ} (ha : 1 ≤ a)
    (hz : 0 ≤ z) : powerE α p (a * z) ≤ a ^ P * powerE α p z := by
  unfold powerE
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ha0 : 0 ≤ a := by linarith
  rw [Real.mul_rpow ha0 hz]
  have h1 : a ^ p i ≤ a ^ P := Real.rpow_le_rpow_of_exponent_le ha (hP i)
  have h2 : 0 ≤ α i * z ^ p i := mul_nonneg (hα i) (Real.rpow_nonneg hz _)
  calc α i * (a ^ p i * z ^ p i) = a ^ p i * (α i * z ^ p i) := by ring
    _ ≤ a ^ P * (α i * z ^ p i) := mul_le_mul_of_nonneg_right h1 h2

/-- **`E(a) ≤ a E'(a)`** (`E(0) = 0`, `E` convex). -/
theorem powerE_le_mul_deriv (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 ≤ p i) {a : ℝ} (ha : 0 ≤ a) :
    powerE α p a ≤ a * powerE' α p a := by
  unfold powerE powerE'
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith [hp i]), mul_zero, zero_mul]
  · have e : a * (α i * p i * a ^ (p i - 1)) = p i * (α i * a ^ p i) := by
      rw [Real.rpow_sub_one hpos.ne']
      field_simp
    rw [e]
    have h2 : 0 ≤ α i * a ^ p i := mul_nonneg (hα i) (Real.rpow_nonneg ha _)
    nlinarith [hp i]

/-- **`sub:eq-Mbound`**: `∫ E(ρ) ≤ ∫ ρ E'(ρ) ≤ E'(M)` for a probability density `ρ ≤ M`, on an
abstract measure space. -/
theorem sub_eq_Mbound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hα : ∀ i, 0 ≤ α i)
    (hp : ∀ i, 1 ≤ p i) {ρ : Ω → ℝ} {M : ℝ} (hρ0 : ∀ᵐ x ∂μ, 0 ≤ ρ x)
    (hρM : ∀ᵐ x ∂μ, ρ x ≤ M) (hρ : Integrable ρ μ) (hmass : ∫ x, ρ x ∂μ = 1) :
    ∫ x, powerE α p (ρ x) ∂μ ≤ powerE' α p M := by
  have hpt : ∀ᵐ x ∂μ, powerE α p (ρ x) ≤ powerE' α p M * ρ x := by
    filter_upwards [hρ0, hρM] with x h0 hM
    have h1 := powerE_le_mul_deriv hα hp h0
    have h2 := powerE'_mono hα hp h0 hM
    have h3 := mul_le_mul_of_nonneg_left h2 h0
    linarith [mul_comm (ρ x) (powerE' α p M)]
  have hnn : ∀ᵐ x ∂μ, 0 ≤ powerE α p (ρ x) := by
    filter_upwards [hρ0] with x h0
    exact powerE_nonneg hα h0
  have h := integral_mono_of_nonneg hnn (hρ.const_mul (powerE' α p M)) hpt
  rw [integral_const_mul, hmass, mul_one] at h
  exact h

/-- The tangent inequality of `c ↦ c^p`: `b^p - a^p ≤ p b^{p-1} (b - a)` for `a, b ≥ 0`,
`p > 1`. -/
theorem rpow_tangent {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ q - a ^ q ≤ q * b ^ (q - 1) * (b - a) := by
  rcases eq_or_lt_of_le hb with h0 | hpos
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have := Real.rpow_nonneg ha q
    linarith
  · have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hpos q
    have h := one_add_mul_self_le_rpow_one_add (s := a / b - 1)
      (by have := div_nonneg ha hpos.le; linarith) hq.le
    have e1 : 1 + (a / b - 1) = a / b := by ring
    rw [e1, Real.div_rpow ha hpos.le, le_div_iff₀ hbq] at h
    rw [Real.rpow_sub_one hpos.ne']
    have e2 : q * (b ^ q / b) * (b - a) = -(q * (a / b - 1)) * b ^ q := by
      field_simp
      ring
    rw [e2]
    have e3 : (1 + q * (a / b - 1)) * b ^ q = b ^ q + q * (a / b - 1) * b ^ q := by ring
    rw [e3] at h
    linarith

/-- **Convexity of `E`**: `E(b) - E(a) ≤ E'(b)(b - a)` for `a, b ≥ 0`. -/
theorem powerE_increment (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : powerE α p b - powerE α p a ≤ powerE' α p b * (b - a) := by
  unfold powerE powerE'
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (rpow_tangent (hp i) ha hb) (hα i)
  calc α i * b ^ p i - α i * a ^ p i = α i * (b ^ p i - a ^ p i) := by ring
    _ ≤ α i * (p i * b ^ (p i - 1) * (b - a)) := h
    _ = α i * p i * b ^ (p i - 1) * (b - a) := by ring

/-- `E(b) - E(a) ≤ E'(B) (b - a)⁺` for `a ≥ 0`, `0 ≤ b ≤ B` (convexity, and `E' ≥ 0` is
non-decreasing); the pointwise inequality in the proof of Lemma `sub:growth`. -/
theorem powerE_increment_le (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {a b B : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hbB : b ≤ B) :
    powerE α p b - powerE α p a ≤ powerE' α p B * max (b - a) 0 := by
  have hp' : ∀ i, 1 ≤ p i := fun i => (hp i).le
  have h1 := powerE_increment hα hp ha hb
  rcases le_total a b with hab | hab
  · rw [max_eq_left (sub_nonneg.2 hab)]
    exact h1.trans (mul_le_mul_of_nonneg_right (powerE'_mono hα hp' hb hbB) (sub_nonneg.2 hab))
  · rw [max_eq_right (sub_nonpos.2 hab), mul_zero]
    have h2 := mul_nonneg (powerE'_nonneg hα hp' hb) (sub_nonneg.2 hab)
    linarith

/-- **Lemma `sub:growth`, the energy estimate**: for two densities `ρᵗ ≤ B` and `ρ₁` with
respect to one reference measure, `∫ E(ρᵗ) - ∫ E(ρ₁) ≤ E'(B) ∫ (ρᵗ - ρ₁)⁺`. -/
theorem sub_growth_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {ρt ρ1 : Ω → ℝ} {B : ℝ} (ht0 : ∀ x, 0 ≤ ρt x)
    (h10 : ∀ x, 0 ≤ ρ1 x) (htB : ∀ x, ρt x ≤ B)
    (hEt : Integrable (fun x => powerE α p (ρt x)) μ)
    (hE1 : Integrable (fun x => powerE α p (ρ1 x)) μ)
    (hpos : Integrable (fun x => max (ρt x - ρ1 x) 0) μ) :
    ∫ x, powerE α p (ρt x) ∂μ - ∫ x, powerE α p (ρ1 x) ∂μ
      ≤ powerE' α p B * ∫ x, max (ρt x - ρ1 x) 0 ∂μ := by
  rw [← integral_sub hEt hE1, ← integral_const_mul]
  exact integral_mono (hEt.sub hE1) (hpos.const_mul _) fun x =>
    powerE_increment_le hα hp (h10 x) (ht0 x) (htB x)

/-- `c^q ≤ c + c^p` for `c ≥ 0`, `1 ≤ q ≤ p` (the remark after `sub:eq-E`: finite energy is
`ρ ∈ L^p`). -/
theorem rpow_le_add {c q P : ℝ} (hc : 0 ≤ c) (hq : 1 ≤ q) (hqP : q ≤ P) : c ^ q ≤ c + c ^ P := by
  rcases le_total c 1 with h1 | h1
  · have h2 : c ^ q ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hc h1 zero_le_one hq
    rw [Real.rpow_one] at h2
    have := Real.rpow_nonneg hc P
    linarith
  · have h2 : c ^ q ≤ c ^ P := Real.rpow_le_rpow_of_exponent_le h1 hqP
    linarith

/-- `E'(M/M_t) → E'(M)` as `t ↑ 1`, `M_t = 1 - (1 - t²) n` (continuity of `E'`). -/
theorem tendsto_powerE'_div (hp : ∀ i, 1 ≤ p i) (M n : ℝ) :
    Tendsto (fun t : ℝ => powerE' α p (M / (1 - (1 - t ^ 2) * n))) (𝓝[<] 1)
      (𝓝 (powerE' α p M)) := by
  have hden : Tendsto (fun t : ℝ => 1 - (1 - t ^ 2) * n) (𝓝[<] 1)
      (𝓝 (1 - (1 - (1 : ℝ) ^ 2) * n)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1)
  have h := (tendsto_const_nhds (x := M)).div hden (by norm_num)
  have e : M / (1 - (1 - (1 : ℝ) ^ 2) * n) = M := by norm_num
  rw [e] at h
  exact ((continuous_powerE' hp).tendsto M).comp h

end Density

/-! ### The normalisation estimate `sub:eq-cut` -/

/-- **`sub:eq-cut`, the factor**: `(1-a)^{-p} ≤ 1 + 2(2^p - 1)a` for `a ∈ [0, ½]`, `p ≥ 1`
(convexity of `a ↦ (1-a)^{-p}`). -/
theorem cut_factor_le {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) :
    (1 - a) ^ (-p) ≤ 1 + 2 * (2 ^ p - 1) * a := by
  have h1a : 0 < 1 - a := by linarith
  have e : (1 - a) ^ (-p) = ((1 - a)⁻¹) ^ p := by
    rw [Real.rpow_neg h1a.le, Real.inv_rpow h1a.le]
  rw [e]
  have hinv : (1 - a)⁻¹ ≤ 1 + 2 * a := by
    rw [inv_eq_one_div, div_le_iff₀ h1a]
    nlinarith
  have h2 : ((1 - a)⁻¹) ^ p ≤ (1 + 2 * a) ^ p :=
    Real.rpow_le_rpow (inv_nonneg.2 h1a.le) hinv (by linarith)
  have hconv : ((1 - 2 * a) * 1 + 2 * a * 2) ^ p
      ≤ (1 - 2 * a) * (1 : ℝ) ^ p + 2 * a * (2 : ℝ) ^ p :=
    (convexOn_rpow hp).2 (by norm_num : (1 : ℝ) ∈ Ici (0 : ℝ))
      (by norm_num : (2 : ℝ) ∈ Ici (0 : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * a)
      (by linarith : (0 : ℝ) ≤ 2 * a) (by ring)
  rw [Real.one_rpow] at hconv
  have e2 : (1 - 2 * a) * 1 + 2 * a * 2 = 1 + 2 * a := by ring
  rw [e2] at hconv
  linarith

/-- **`sub:eq-cut`**: if `E' ≤ (1-a)^{-p} E` with `E ≥ 0`, `a ∈ [0,½]`, then
`E' ≤ (1 + 2(2^p-1)a) E ≤ 2^p E`, and the increase is at most `2^{p+1} a E`. -/
theorem sub_eq_cut {p a E E' : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2) (hE : 0 ≤ E)
    (h : E' ≤ (1 - a) ^ (-p) * E) :
    E' ≤ (1 + 2 * (2 ^ p - 1) * a) * E ∧ (1 + 2 * (2 ^ p - 1) * a) * E ≤ 2 ^ p * E ∧
      E' - E ≤ 2 ^ (p + 1) * a * E := by
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right (cut_factor_le hp ha0 ha) hE
  have h3 : 1 + 2 * (2 ^ p - 1) * a ≤ 2 ^ p := by nlinarith
  have e : (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 := Real.rpow_add_one (by norm_num) p
  refine ⟨h.trans h1, mul_le_mul_of_nonneg_right h3 hE, ?_⟩
  rw [e]
  have h4 : 0 ≤ a * E := mul_nonneg ha0 hE
  nlinarith

/-- **`sub:eq-cut` at the level of densities**: the density of the normalised restriction
`ν|_{Fᶜ}/(1-a)` is `ρ/(1-a)` on `Fᶜ`, and
`∫_{Fᶜ} E(ρ/(1-a)) ≤ (1-a)^{-p} ∫ E(ρ)`. -/
theorem sub_eq_cut_integral {ι : Type*} [Fintype ι] {α p : ι → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (hα : ∀ i, 0 ≤ α i) {P : ℝ} (hP : ∀ i, p i ≤ P)
    {ρ : Ω → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hE : Integrable (fun x => powerE α p (ρ x)) μ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (F : Set Ω) :
    ∫ x in Fᶜ, powerE α p (ρ x / (1 - a)) ∂μ ≤ (1 - a) ^ (-P) * ∫ x, powerE α p (ρ x) ∂μ := by
  have h1a : 0 < 1 - a := by linarith
  have hinv : 1 ≤ (1 - a)⁻¹ := by
    rw [one_le_inv₀ h1a]
    linarith
  have hfac : 0 ≤ (1 - a) ^ (-P) := Real.rpow_nonneg h1a.le _
  have hpt : ∀ x, powerE α p (ρ x / (1 - a)) ≤ (1 - a) ^ (-P) * powerE α p (ρ x) := fun x => by
    have h := powerE_scale hα hP hinv (hρ0 x)
    rw [Real.inv_rpow h1a.le, ← Real.rpow_neg h1a.le] at h
    have e : ρ x / (1 - a) = (1 - a)⁻¹ * ρ x := by rw [div_eq_inv_mul]
    rw [e]
    exact h
  have hg : Integrable (fun x => (1 - a) ^ (-P) * powerE α p (ρ x)) μ := hE.const_mul _
  have h1 : ∫ x in Fᶜ, powerE α p (ρ x / (1 - a)) ∂μ
      ≤ ∫ x in Fᶜ, (1 - a) ^ (-P) * powerE α p (ρ x) ∂μ :=
    integral_mono_of_nonneg
      (ae_of_all _ fun x => powerE_nonneg hα (div_nonneg (hρ0 x) h1a.le)) hg.restrict
      (ae_of_all _ hpt)
  have h2 : ∫ x in Fᶜ, (1 - a) ^ (-P) * powerE α p (ρ x) ∂μ
      ≤ ∫ x, (1 - a) ^ (-P) * powerE α p (ρ x) ∂μ :=
    setIntegral_le_integral hg
      (ae_of_all _ fun x => mul_nonneg hfac (powerE_nonneg hα (hρ0 x)))
  have e := integral_const_mul (μ := μ) ((1 - a) ^ (-P)) (fun x => powerE α p (ρ x))
  rw [e] at h2
  exact h1.trans h2

/-! ### (SL) for power energies, from Theorem `tr:powers` -/

/-- **`sub:eq-lam`**: `λ_c = -p 2^{p+1} c` for `c ≥ 0` (and `0` on the empty levels
`c < 0`). -/
noncomputable def powerLam (p c : ℝ) : ℝ := -(p * 2 ^ (p + 1) * max c 0)

/-- **`sub:eq-lam`**: `g(c) = 2^p c` for `c ≥ 0` (and `c` on the empty levels `c < 0`). -/
noncomputable def powerG (p c : ℝ) : ℝ := max (2 ^ p * c) c

theorem powerLam_of_nonneg (p : ℝ) {c : ℝ} (hc : 0 ≤ c) : powerLam p c = -(p * 2 ^ (p + 1) * c) := by
  unfold powerLam
  rw [max_eq_left hc]

theorem powerG_of_nonneg {p : ℝ} (hp : 0 ≤ p) {c : ℝ} (hc : 0 ≤ c) : powerG p c = 2 ^ p * c := by
  unfold powerG
  have h2p : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp
  exact max_eq_left (by nlinarith)

/-- **Theorem `tr:powers` is hypothesis (SL)** with `λ_c = -p 2^{p+1} c`, `g(c) = 2^p c`
(proof of Theorem `sub:powers-compact`): on the base `P` of a cone with base diameter
`≤ π/2`, for a functional `φ` on the cone satisfying the hypotheses of Sec3 `tr_powers`
(`φ ≥ 0`, lower semicontinuous, strongly geodesically `0`-convex, the dilation bound
`φ(mμ) ≤ m^p φ(μ)` for `m ≥ 1`, and `D_r φ ≤ 2pφ`), the restriction `ν ↦ φ(ν)` to the base
satisfies (SL). -/
theorem sl_of_tr_powers {P C : Type*} [MetricSpace P] [PseudoMetricSpace C]
    (K : MetricCone P C) (hP : BaseDiamLeHalfPi P) {φ : C → EReal} {p : ℝ} (hp : 0 ≤ p)
    (hlsc : LowerSemicontinuous φ) (hnonneg : ∀ z : C, 0 ≤ φ z)
    (hconv : StronglyGeodesicallyConvex φ 0)
    (hdil : ∀ ν : P, ∀ ρ m : ℝ, 0 < ρ → 1 ≤ m → K.scale ρ ν ∈ dom φ →
      φ (K.scale (√m * ρ) ν) ≤ ((m ^ p * (φ (K.scale ρ ν)).toReal : ℝ) : EReal))
    (hDr : ∀ ν : P, K.scale 1 ν ∈ dom φ →
      radialDeriv K φ ν ≤ ((2 * p * (φ (K.scale 1 ν)).toReal : ℝ) : EReal)) :
    SL (fun ν : P => φ (K.scale 1 ν)) (powerLam p) (powerG p) := by
  have h2p1 : (0 : ℝ) ≤ p * 2 ^ (p + 1) := mul_nonneg hp (Real.rpow_nonneg (by norm_num) _)
  have h2p0 : (0 : ℝ) ≤ 2 ^ p := Real.rpow_nonneg (by norm_num) _
  have hc0 : ∀ c : ℝ, ∀ ν : P, φ (K.scale 1 ν) ≤ (c : EReal) → 0 ≤ c := fun c ν h =>
    EReal.coe_nonneg.1 ((hnonneg _).trans h)
  refine ⟨fun c => ?_, fun a b hab => ?_, fun a b hab => ?_, fun c => le_max_right _ _,
    fun c γ hγ h0 h1 s hs => ?_, fun c γ hγ h0 h1 => ?_⟩
  · unfold powerLam
    have := mul_nonneg h2p1 (le_max_right c 0)
    linarith
  · unfold powerLam
    have := mul_le_mul_of_nonneg_left (max_le_max hab (le_refl (0 : ℝ))) h2p1
    linarith
  · unfold powerG
    exact max_le_max (mul_le_mul_of_nonneg_left hab h2p0) hab
  · have h := (tr_powers K hP hp hlsc hnonneg hconv hdil hDr hγ h0 h1).1 s hs
    exact h.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  · have h := (tr_powers K hP hp hlsc hnonneg hconv hdil hDr hγ h0 h1).2
    have e : powerLam p c = -(2 * p * 2 ^ p * c) := by
      rw [powerLam_of_nonneg p (hc0 c _ h0), Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [e]
    exact h

/-! ### Theorem `sub:resolvent`, scalar core -/

/-- **`sub:resolvent`, the minimising sequence**: from
`SHK²/(2τ) + 𝓔(μ_j) ≤ J(ν₀) + δ_j = c + δ_j` with `δ_j ≤ c`: `𝓔(μ_j) ≤ 2c` and
`SHK² ≤ 4τc`. -/
theorem sub_resolvent_bounds {dsq τ E c δ : ℝ} (hτ : 0 < τ) (hdsq : 0 ≤ dsq) (hE : 0 ≤ E)
    (hδ : δ ≤ c) (hmin : dsq / (2 * τ) + E ≤ c + δ) : E ≤ 2 * c ∧ dsq ≤ 4 * τ * c := by
  have h1 : 0 ≤ dsq / (2 * τ) := by positivity
  refine ⟨by linarith, ?_⟩
  have h2 : dsq / (2 * τ) ≤ 2 * c := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith

/-- **The step restriction `sub:eq-tau`**, `2^{p+6} τ c ≤ 1`, gives `τc ≤ 1/128` and
`τβ ≤ 1/16` for `β = 2^{p+2} c`. -/
theorem sub_resolvent_step {p τ c : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ) (hc : 0 ≤ c)
    (hstep : 2 ^ (p + 6) * τ * c ≤ 1) : τ * c ≤ 1 / 128 ∧ τ * (2 ^ (p + 2) * c) ≤ 1 / 16 := by
  have hτc : 0 ≤ τ * c := mul_nonneg hτ.le hc
  have e4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have e7 : (2 : ℝ) ^ (7 : ℝ) = 128 := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h7 : (2 : ℝ) ^ (7 : ℝ) ≤ 2 ^ (p + 6) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have e : (2 : ℝ) ^ (p + 6) = 2 ^ (p + 2) * 16 := by
    rw [show p + 6 = p + 2 + 4 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), e4]
  constructor
  · rw [e7] at h7
    have h1 := mul_le_mul_of_nonneg_right h7 hτc
    nlinarith
  · rw [e] at hstep
    nlinarith

/-- **`sub:resolvent`: `I_j = cos θ_j ≥ 1 - 2τc ≥ 7/8`.** -/
theorem sub_resolvent_I {d τ c : ℝ} (hd : d ^ 2 ≤ 4 * τ * c) (hτc : τ * c ≤ 1 / 128) :
    7 / 8 ≤ Real.cos d := by
  have h := shk_minimiser_I (d := d) (τ := τ) (ω := c) (δ := c) (by linarith)
  linarith

/-- **`sub:resolvent`: the numerator is at least `13/16`, so `a ≤ 87/256 < ½`.**  `cs` stands
for `cos SHK(ν₀, ν')`; the hypothesis `hfar` is `shk:eq-farcut`. -/
theorem sub_resolvent_a_le {I a ε cs : ℝ} (hI : 7 / 8 ≤ I) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hε : ε ≤ 1 / 256) (hfar : (I - √(a * ε)) / √(1 - a) ≤ cs) (hcs : cs ≤ 1) :
    13 / 16 ≤ I - √(a * ε) ∧ a ≤ 87 / 256 := by
  have hs : √(a * ε) ≤ 1 / 16 := by
    have h1 : a * ε ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hnum : 13 / 16 ≤ I - √(a * ε) := by linarith
  refine ⟨hnum, ?_⟩
  have h1a : 0 < 1 - a := by linarith
  have hsq : 0 < √(1 - a) := Real.sqrt_pos.2 h1a
  have h3 : I - √(a * ε) ≤ √(1 - a) := by
    have h4 := hfar.trans hcs
    rwa [div_le_one hsq] at h4
  have h5 : (13 / 16 : ℝ) ^ 2 ≤ √(1 - a) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (hnum.trans h3) 2
  rw [Real.sq_sqrt h1a.le] at h5
  norm_num at h5
  linarith

section Sphere

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} (S : H.Sphere P)

/-- **`sub:resolvent` on a sphere over an `HKSpace`: `a ≤ 87/256`**, from Sec7
`shk_eq_farcut`.  `μ'` is the cut `μ_j|_{Fᶜ}`, of mass `1 - a`, `ν'` its normalisation, and
`hfar` is the far-cut inequality `prelim:eq-farcut` for `HK`. -/
theorem sub_resolvent_far (ν₀ ν ν' : P) {μ' : M} {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hε : ε ≤ 1 / 256) (hmass : H.mass μ' = 1 - a)
    (hfar : dist (S.toM ν₀) μ' ^ 2 ≤ dist (S.toM ν₀) (S.toM ν) ^ 2 - a + 2 * √(a * ε))
    (hν' : S.toM ν' = H.normalise μ') (hI : 7 / 8 ≤ Real.cos (dist ν₀ ν)) : a ≤ 87 / 256 :=
  (sub_resolvent_a_le hI ha0 ha1 hε (shk_eq_farcut S ν₀ ν ν' ha1 hmass hfar hν')
    (Real.cos_le_one _)).2

/-- **`sub:resolvent`: "if `a = 1` …"**: a member `ν` of the minimising sequence cannot have
all its mass in the far set (Sec7 `shk_minimiser_a_lt_one` with `SHK² ≤ 4τc`). -/
theorem sub_resolvent_a_lt_one (ν₀ ν : P) {μ' : M} {a ε τ c : ℝ} (ha1 : a ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 256) (hmass : H.mass μ' = 1 - a)
    (hfar : dist (S.toM ν₀) μ' ^ 2 ≤ dist (S.toM ν₀) (S.toM ν) ^ 2 - a + 2 * √(a * ε))
    (hd : dist ν₀ ν ^ 2 ≤ 4 * τ * c) (hτc : τ * c ≤ 1 / 128) : a < 1 :=
  shk_minimiser_a_lt_one S ν₀ ν (τ := τ) (ω := c) (δ := c) ha1 hε0 (by linarith) hmass hfar
    (by linarith) (by linarith)

end Sphere

/-- **`sub:resolvent`: the energy increase is at most `βa`, `β = 2^{p+2} c`** (from
`sub:eq-cut` and `𝓔(μ_j) ≤ 2c`, once `a ≤ ½`). -/
theorem sub_resolvent_beta {p a E E' c : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 2)
    (hE0 : 0 ≤ E) (hE2 : E ≤ 2 * c) (hcut : E' ≤ (1 - a) ^ (-p) * E) :
    E' ≤ E + 2 ^ (p + 2) * c * a := by
  have h1 := (sub_eq_cut hp ha0 ha hE0 hcut).2.2
  have e : (2 : ℝ) ^ (p + 2) = 2 ^ (p + 1) * 2 := by
    rw [show p + 2 = p + 1 + 1 by ring, Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  have h2 : (0 : ℝ) ≤ 2 ^ (p + 1) * a := mul_nonneg (Real.rpow_nonneg (by norm_num) _) ha0
  have h3 := mul_le_mul_of_nonneg_left hE2 h2
  rw [e]
  nlinarith

/- Sharp far-cut alternatives, codex, 2026-11-18. -/
/-- **`sub:resolvent`, first alternative**: if `aI < 2√(aε)` with `I ≥ 7/8`, then
`a < 4ε/I² < 16ε`. -/
theorem sub_resolvent_caseA {a ε I : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hI : 7 / 8 ≤ I)
    (h : a * I < 2 * √(a * ε)) : a < 16 * ε := by
  have hI0 : 0 < I := by linarith
  have h1 := shk_minimiser_caseA ha hε hI0 h
  have h2 : 4 * ε / I ^ 2 ≤ 16 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : (49 : ℝ) / 64 ≤ I ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **`sub:resolvent`, second alternative**: if `shk:eq-fargain` holds, the energy rises by at
most `βa` and `μ_j` is a `δ_j`-minimiser, then with `I ≥ 7/8` and `τβ ≤ 1/16`:
`κ a - √(aε) ≤ τδ_j` with `κ = I/2 - τβ ≥ 3/8`, hence `a ≤ 16ε + (16/3)τδ_j`. -/
theorem sub_resolvent_caseB {a ε I τ β δ dsq dsq' E E' : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hI : 7 / 8 ≤ I) (hβ : τ * β ≤ 1 / 16)
    (hgain : 1 / 2 * dsq' ≤ 1 / 2 * dsq - (a * I / 2 - √(a * ε)))
    (hE : E' ≤ E + β * a) (hmin : dsq / (2 * τ) + E ≤ dsq' / (2 * τ) + E' + δ) :
    (I / 2 - τ * β) * a - √(a * ε) ≤ τ * δ ∧ 3 / 8 ≤ I / 2 - τ * β ∧
      a ≤ 16 * ε + 16 / 3 * (τ * δ) := by
  have h1 : dsq - dsq' ≤ 2 * τ * (E' - E + δ) := by
    have e1 : dsq / (2 * τ) - dsq' / (2 * τ) = (dsq - dsq') / (2 * τ) := by ring
    have h2 : (dsq - dsq') / (2 * τ) ≤ E' - E + δ := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hs : √(a * ε) ≤ 3 * a / 16 + 4 * ε / 3 := by
    have h3 : a * ε ≤ (3 * a / 16 + 4 * ε / 3) ^ 2 := by
      nlinarith only [sq_nonneg (3 * a / 16 - 4 * ε / 3)]
    have h4 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (by positivity)] at h4
  have hκ : 3 / 8 ≤ I / 2 - τ * β := by linarith
  have key : (I / 2 - τ * β) * a - √(a * ε) ≤ τ * δ := by
    have h5 : 2 * τ * (E' - E + δ) ≤ 2 * τ * (β * a + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  refine ⟨key, hκ, ?_⟩
  have h6 : 3 / 8 * a ≤ (I / 2 - τ * β) * a := mul_le_mul_of_nonneg_right hκ ha
  have hstrong : a ≤ 64 / 9 * ε + 16 / 3 * (τ * δ) := by linarith only [hs, h6, key]
  linarith only [hstrong, hε]

/-- **`sub:resolvent`: "this last bound covers the other cases too"**: in each of the three
cases (`a < ε`; `aI < 2√(aε)`; the profitable cut) `a ≤ 16ε + (16/3)τδ_j`. -/
theorem sub_resolvent_tight {a ε τ δ : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : a < ε ∨ a < 16 * ε ∨ a ≤ 16 * ε + 16 / 3 * (τ * δ)) :
    a ≤ 16 * ε + 16 / 3 * (τ * δ) := by
  have h0 : 0 ≤ τ * δ := mul_nonneg hτ.le hδ
  rcases h with h | h | h
  · linarith
  · linarith
  · exact h

/-- **`sub:resolvent`, last sentence**: if the step functional attains its minimum from every
point of `𝒳_c`, then the scheme with step `τ` started in `𝒳_c` exists for all steps (the
energy of a minimiser is at most `c`, "so the same step restriction permits iteration"). -/
theorem sub_exists_scheme {X : Type*} [MetricSpace X] {φ : X → EReal} {τ c : ℝ} (hτ : 0 < τ)
    (hmin : ∀ y ∈ sublevel φ c, ∃ y' : X, IsMMStep φ τ y y') {x : X} (hx : x ∈ sublevel φ c) :
    ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ τ U :=
  exists_scheme_of_invariant (sublevel_subset_dom φ c)
    (fun _ hy _ hstep => (hstep.energy_le hτ).trans hy) hmin hx

/-! ### Lemma `sub:growth`: (G1) and (G2) for bounded densities -/

/-- **`sub:growth`, (G1)** with `ω = E'(M)`: `𝓔(μ₀) ≤ E'(M)` (`sub:eq-Mbound`) and
`𝓔(μ₁) ≥ 0` give `𝓔(μ₀) - 𝓔(μ₁) ≤ ω` (Sec7 `shk_G1` with `e₀ = 0`). -/
theorem sub_G1 {E0 E1 ω : ℝ} (h0 : E0 ≤ ω) (h1 : 0 ≤ E1) : E0 - E1 ≤ ω := by
  have h := shk_G1 h0 h1
  linarith

/-- **`sub:growth`, (G2), real-variable form with a varying constant**: if
`es t ≤ ω_t (1-t²) n / M_t` for `t < 1` close to `1`, `M_t = 1 - (1-t²)n`, and `ω_t → ω` as
`t ↑ 1`, then for every `ε > 0`, `es t ≤ (2ωn + ε)(1 - t)` for `t < 1` close to `1`.  (Sec7
`shk_G2_scalar_of_tendsto`.) -/
theorem sub_G2_scalar {ω n : ℝ} {es ωt : ℝ → ℝ} (hωt : Tendsto ωt (𝓝[<] 1) (𝓝 ω))
    (hes : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ ωt t * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ (2 * ω * n + ε) * (1 - t) :=
  shk_G2_scalar_of_tendsto hωt hes hε

/-- **`sub:growth`, (G2)** with `ω = E'(M)`: from
`𝓔(νᵗ) - 𝓔(μ₁) ≤ E'(M/M_t)(1-t²)n/M_t` and the continuity of `E'`, the upper limit in (G2) is
at most `2ωn`. -/
theorem sub_G2 {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hp : ∀ i, 1 ≤ p i) {M n : ℝ}
    {es : ℝ → ℝ}
    (hes : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t
      ≤ powerE' α p (M / (1 - (1 - t ^ 2) * n)) * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ (2 * powerE' α p M * n + ε) * (1 - t) :=
  sub_G2_scalar (tendsto_powerE'_div hp M n) hes hε

end EVIPaper.Sec8
