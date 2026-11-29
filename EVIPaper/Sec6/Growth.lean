module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec6.Comparison

/-!
# Sections 6.1–6.2: the one-step growth bound and tightness — first-order and scalar cores

Paper: `sec-hk-unbdd.tex`, Lemma `hk:growth` and Proposition `hk:tight`.

Nothing about `HK` or optimal transport–growth pairs is proved here.  What is proved is the
part of the two proofs that is real analysis or measure theory on an abstract measure space.

## Lemma `hk:growth`

The competitor in which the growth factor on a set `A` is multiplied by `t < 1` enters
through two real functions of `(A, t)`:
`dcost A t = HK²(μ₀,μ₁) - HK²(μ₀,μ₁ᵗ)` and `dE A t = 𝓔(μ₁) - 𝓔(μ₁ᵗ)`, with the three
measure-level facts as hypotheses:

* `hcost` — `dcost A t ≥ (1-t) ∫_A q² (1 + t - 2χ/q) dμ₀` (from `prelim:eq-tg-upper`,
  `prelim:eq-tg-opt`); the integrand is written `q²(1+t) - 2qχ`, which avoids the division;
* `hE` — `dE A t ≥ e₀ (1 - t²) ∫_A q² dμ₀`;
* `hmin` — minimality of `μ₁`: `dcost A t/(2τ) + dE A t ≤ 0`.

`hk_growth` concludes `q ≤ kχ` `μ₀`-a.e., `k = (1 + 2τe₀)⁻¹`, on an arbitrary measure space
`(α, μ₀)`.  `growth_scalar` is the contradiction argument of the paper in real variables
(in the direct form `κ n ≤ c`), `ae_le_of_forall_setIntegral` the passage from "for every
set `A`" to "almost everywhere".  `hk_growth_mass` is `μ₁(X) ≤ k² μ₀(X)`;
`growth_pow_le` is `k^{2n} ≤ e^{5 e₀⁻ nτ} ≤ K_T` for `τ e₀⁻ ≤ 1/10`.

## Proposition `hk:tight`

* `hk_eq_action` — the action bound `hk:eq-action` for an exact scheme in a metric space
  (from Sec2 `IsMMScheme.sum_dist_sq_le`), given the lower bound of the energy.
* `one_sub_cos_ge`, `transport_cost_ge` — `1 + q² - 2q cos ℓ ≥ (8/π²) q ℓ²` for
  `0 ≤ ℓ ≤ π/2` (the inequality `HK² ≥ (8/π²) ∫ q |T - x|²`, pointwise).
* `hk_eq_onestep_scalar` — `hk:eq-onestep` from the three integral inequalities of its proof.
* `hk_eq_cutoff` — the iteration `hk:eq-cutoff`, given `hk:eq-onestep`, the mass bound and
  the action bound; `hk_eq_tail_scalar` — the tail bound `hk:eq-tail` with
  `C₁ = π K_T^{5/2} √(M₀ T D_T)`.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2

/-! ### Lemma `hk:growth` -/

/-- **The contradiction argument of Lemma `hk:growth` in real variables.**  With
`n = ∫_A q² dμ₀ ≥ 0`, `c = ∫_A qχ dμ₀` and `κ = 1 + 2τe₀ > 0`: if for all `t ∈ (0,1)`
`(1-t)[(1+t)n - 2c]/(2τ) + e₀(1-t²)n ≤ 0` (minimality against the competitor `μ₁ᵗ`), then
`κ n ≤ c`. -/
theorem growth_scalar {τ e0 n c : ℝ} (hτ : 0 < τ)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ((1 + t) * n - 2 * c) / (2 * τ) + e0 * (1 - t ^ 2) * n ≤ 0) :
    (1 + 2 * τ * e0) * n ≤ c := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, (1 + t) * ((1 + 2 * τ * e0) * n) ≤ 2 * c := by
    intro t ht
    have h1 := h t ht
    have e : (1 - t) * ((1 + t) * n - 2 * c) / (2 * τ) + e0 * (1 - t ^ 2) * n
        = (1 - t) / (2 * τ) * ((1 + t) * ((1 + 2 * τ * e0) * n) - 2 * c) := by
      field_simp
      ring
    rw [e] at h1
    have hpos : 0 < (1 - t) / (2 * τ) := div_pos (by linarith [ht.2]) (by linarith)
    by_contra hcon
    rw [not_le] at hcon
    have := mul_pos hpos (by linarith : 0 < (1 + t) * ((1 + 2 * τ * e0) * n) - 2 * c)
    linarith
  have ht : Tendsto (fun t : ℝ => (1 + t) * ((1 + 2 * τ * e0) * n)) (𝓝[<] 1)
      (𝓝 ((1 + 1) * ((1 + 2 * τ * e0) * n))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have hle : (1 + 1) * ((1 + 2 * τ * e0) * n) ≤ 2 * c := by
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact key t ht
  linarith

/-- **From "for every set" to "almost everywhere".**  If `q, χ ≥ 0` and
`κ ∫_A q² ≤ ∫_A qχ` for every measurable `A` of finite measure, `κ > 0`, then `q ≤ κ⁻¹ χ`
almost everywhere. -/
theorem ae_le_of_forall_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q χ : α → ℝ} {κ : ℝ} (hκ : 0 < κ) (hq0 : ∀ x, 0 ≤ q x) (hχ0 : ∀ x, 0 ≤ χ x)
    (hq2 : Integrable (fun x => q x ^ 2) μ) (hqχ : Integrable (fun x => q x * χ x) μ)
    (h : ∀ A : Set α, MeasurableSet A → μ A < ⊤ →
      κ * ∫ x in A, q x ^ 2 ∂μ ≤ ∫ x in A, q x * χ x ∂μ) :
    ∀ᵐ x ∂μ, q x ≤ κ⁻¹ * χ x := by
  have hint : Integrable (fun x => q x * χ x - κ * q x ^ 2) μ := hqχ.sub (hq2.const_mul κ)
  have hnn := ae_nonneg_of_forall_setIntegral_nonneg hint (fun A hA hAfin => by
    rw [integral_sub hqχ.integrableOn (hq2.const_mul κ).integrableOn, integral_const_mul]
    linarith [h A hA hAfin])
  filter_upwards [hnn] with x hx
  have hx' : 0 ≤ q x * χ x - κ * q x ^ 2 := hx
  rcases (hq0 x).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (inv_nonneg.2 hκ.le) (hχ0 x)
  · have h1 : κ * q x ≤ χ x := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hκ]
    linarith

/-- **Lemma `hk:growth`, first-order core**, on an abstract measure space `(α, μ₀)`.
`q ≥ 0` is the growth factor and `χ ∈ [0,1]` the transport cosine of an optimal
transport–growth pair from `μ₀` to a minimiser `μ₁`; `dcost A t = HK²(μ₀,μ₁) - HK²(μ₀,μ₁ᵗ)`
and `dE A t = 𝓔(μ₁) - 𝓔(μ₁ᵗ)` for the competitor `μ₁ᵗ = μ₁ - (1-t²) T_#(q² μ₀|_A)`.  Given
the three inequalities of the proof (`hcost`, `hE`, `hmin`), `q ≤ kχ` `μ₀`-a.e. with
`k = (1 + 2τe₀)⁻¹`. -/
theorem hk_growth {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} {q χ : α → ℝ}
    {τ e0 : ℝ} (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e0) (hq0 : ∀ x, 0 ≤ q x)
    (hχ0 : ∀ x, 0 ≤ χ x) (hq2 : Integrable (fun x => q x ^ 2) μ₀)
    (hqχ : Integrable (fun x => q x * χ x) μ₀) (dcost dE : Set α → ℝ → ℝ)
    (hcost : ∀ A : Set α, MeasurableSet A → ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * ((1 + t) * ∫ x in A, q x ^ 2 ∂μ₀ - 2 * ∫ x in A, q x * χ x ∂μ₀) ≤ dcost A t)
    (hE : ∀ A : Set α, MeasurableSet A → ∀ t ∈ Ioo (0 : ℝ) 1,
      e0 * (1 - t ^ 2) * ∫ x in A, q x ^ 2 ∂μ₀ ≤ dE A t)
    (hmin : ∀ A : Set α, MeasurableSet A → ∀ t ∈ Ioo (0 : ℝ) 1,
      dcost A t / (2 * τ) + dE A t ≤ 0) :
    ∀ᵐ x ∂μ₀, q x ≤ (1 + 2 * τ * e0)⁻¹ * χ x := by
  refine ae_le_of_forall_setIntegral hκ hq0 hχ0 hq2 hqχ (fun A hA _ => ?_)
  refine growth_scalar hτ (fun t ht => ?_)
  have h1 := div_le_div_of_nonneg_right (hcost A hA t ht) (by linarith : (0 : ℝ) ≤ 2 * τ)
  linarith [hE A hA t ht, hmin A hA t ht]

/-- **Lemma `hk:growth`, "`μ₁(X) ≤ k² μ₀(X)`"**: if `q ≤ kχ` a.e. with `0 ≤ χ ≤ 1`, then
`∫ q² dμ₀ ≤ k² μ₀(X)`. -/
theorem hk_growth_mass {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [IsFiniteMeasure μ₀]
    {q χ : α → ℝ} {k : ℝ} (hq0 : ∀ x, 0 ≤ q x) (hχ1 : ∀ x, χ x ≤ 1) (hk : 0 ≤ k)
    (hq2 : Integrable (fun x => q x ^ 2) μ₀) (hgrow : ∀ᵐ x ∂μ₀, q x ≤ k * χ x) :
    ∫ x, q x ^ 2 ∂μ₀ ≤ k ^ 2 * μ₀.real univ := by
  have h1 : ∫ x, q x ^ 2 ∂μ₀ ≤ ∫ _x, k ^ 2 ∂μ₀ := by
    refine integral_mono_ae hq2 (integrable_const _) ?_
    filter_upwards [hgrow] with x hx
    have h2 : q x ≤ k := hx.trans (by nlinarith [hχ1 x])
    exact pow_le_pow_left₀ (hq0 x) h2 2
  rw [integral_const, smul_eq_mul] at h1
  linarith

/-- **Lemma `hk:growth`, "`|T(x) - x| < π/2` where `q(x) > 0`"**: `q ≤ kχ` and `q > 0` force
`χ > 0`. -/
theorem transport_cos_pos {q χ k : ℝ} (hk : 0 < k) (hq : 0 < q) (h : q ≤ k * χ) : 0 < χ := by
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-- **`k^{2n} ≤ e^{5 e₀⁻ nτ} ≤ K_T`** (proof of Proposition `hk:tight`), for
`τ e₀⁻ ≤ 1/10`, `nτ ≤ T`, with `e₀⁻ = max{-e₀, 0}` and `K_T = e^{5 e₀⁻ T}`
(`hk:eq-KD`). -/
theorem growth_pow_le {τ e0 T : ℝ} {n : ℕ} (hτ : 0 < τ) (hsmall : τ * max (-e0) 0 ≤ 1 / 10)
    (hn : (n : ℝ) * τ ≤ T) :
    ((1 + 2 * τ * e0)⁻¹) ^ (2 * n) ≤ Real.exp (5 * max (-e0) 0 * T) ∧
      0 < 1 + 2 * τ * e0 := by
  obtain ⟨em, hem⟩ : ∃ em : ℝ, em = max (-e0) 0 := ⟨_, rfl⟩
  rw [← hem] at hsmall ⊢
  have hem0 : 0 ≤ em := by
    rw [hem]
    exact le_max_right _ _
  have hee : -em ≤ e0 := by
    rw [hem]
    linarith [le_max_left (-e0) 0]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = τ * em := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hx1 : x ≤ 1 / 10 := by
    rw [hx]
    exact hsmall
  have hlow : 1 - 2 * x ≤ 1 + 2 * τ * e0 := by
    have := mul_le_mul_of_nonneg_left hee hτ.le
    rw [hx]
    linarith
  have hpos : 0 < 1 + 2 * τ * e0 := by linarith
  refine ⟨?_, hpos⟩
  have hk : (1 + 2 * τ * e0)⁻¹ ≤ Real.exp (5 / 2 * x) := by
    have h1 : (1 + 2 * τ * e0)⁻¹ ≤ 1 + 5 / 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    linarith [Real.add_one_le_exp (5 / 2 * x)]
  have h2 := pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hk (2 * n)
  have h3 : Real.exp (5 / 2 * x) ^ (2 * n) = Real.exp (5 * em * ((n : ℝ) * τ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hx]
    push_cast
    ring
  have h4 : Real.exp (5 * em * ((n : ℝ) * τ)) ≤ Real.exp (5 * em * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn (by positivity))
  linarith

/-- Iteration of the one-step mass bound: `m_{j+1} ≤ k² m_j` gives `m_n ≤ k^{2n} m_0`. -/
theorem mass_iterate {m : ℕ → ℝ} {k : ℝ} {n : ℕ} (h : ∀ j : ℕ, j < n → m (j + 1) ≤ k ^ 2 * m j) :
    m n ≤ k ^ (2 * n) * m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n (Nat.lt_succ_self n)
    have h2 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg k)
    have e : k ^ (2 * (n + 1)) = k ^ 2 * k ^ (2 * n) := by
      rw [← pow_add]
      congr 1
      ring
    rw [e]
    linarith

/-! ### Proposition `hk:tight` -/

/-- **The action bound `hk:eq-action`** for an exact scheme in a metric space: if
`φ(U^n) ≥ -c` (for `HK`: `c = e₀⁻ K_T M₀`, by `prelim:eq-energybounds` and the mass bound),
then `∑_{j<n} d²(U^j, U^{j+1}) ≤ 2τ (φ(U⁰) + c)` (for `HK`: `= 2τ D_T`). -/
theorem hk_eq_action {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ : ℝ} {U : ℕ → X}
    (hU : IsMMScheme φ τ U) (hτ : 0 < τ) (hbot : NeverBot φ) {n : ℕ} {c : ℝ}
    (hlow : -c ≤ (φ (U n)).toReal) :
    ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * ((φ (U 0)).toReal + c) := by
  have h1 := hU.sum_dist_sq_le hτ hbot n
  have h2 : 2 * τ * ((φ (U 0)).toReal - (φ (U n)).toReal) ≤ 2 * τ * ((φ (U 0)).toReal + c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- The chord of `sin` on `[0, π/4]`: `sin y ≥ (2√2/π) y`. -/
theorem sin_ge_chord_quarter {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ Real.pi / 4) :
    2 * √2 / Real.pi * y ≤ Real.sin y := by
  have hπ := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 4 * y / Real.pi := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hπ]
    linarith
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi from ⟨le_rfl, hπ.le⟩)
    (show Real.pi / 4 ∈ Icc (0 : ℝ) Real.pi from ⟨by positivity, by linarith⟩)
    (show (0 : ℝ) ≤ 1 - s by linarith) hs0 (by ring)
  have e1 : (1 - s) • (0 : ℝ) + s • (Real.pi / 4) = y := by
    rw [hs, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e1, Real.sin_zero, Real.sin_pi_div_four, smul_eq_mul, smul_eq_mul] at hconc
  have e2 : (1 - s) * 0 + s * (√2 / 2) = 2 * √2 / Real.pi * y := by
    rw [hs]
    field_simp
    ring
  linarith

/-- `1 - cos ℓ ≥ (4/π²) ℓ²` for `0 ≤ ℓ ≤ π/2`. -/
theorem one_sub_cos_ge {l : ℝ} (hl0 : 0 ≤ l) (hl : l ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * l ^ 2 ≤ 1 - Real.cos l := by
  have hπ := Real.pi_pos
  have h1 := sin_ge_chord_quarter (y := l / 2) (by positivity) (by linarith)
  have h0 : 0 ≤ 2 * √2 / Real.pi * (l / 2) := by positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  have e1 : (2 * √2 / Real.pi * (l / 2)) ^ 2 = 2 / Real.pi ^ 2 * l ^ 2 := by
    have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have h3 := Real.cos_two_mul (l / 2)
  have e2 : 2 * (l / 2) = l := by ring
  rw [e2] at h3
  have h4 := Real.sin_sq_add_cos_sq (l / 2)
  rw [e1] at h2
  have e3 : 4 / Real.pi ^ 2 * l ^ 2 = 2 * (2 / Real.pi ^ 2 * l ^ 2) := by ring
  rw [e3]
  linarith

/-- **"`HK² ≥ (8/π²) ∫ q |T - x|² dμ`", pointwise**: for `q ≥ 0` and transport length
`0 ≤ ℓ ≤ π/2`, `1 + q² - 2q cos ℓ ≥ (8/π²) q ℓ²`. -/
theorem transport_cost_ge {q l : ℝ} (hq : 0 ≤ q) (hl0 : 0 ≤ l) (hl : l ≤ Real.pi / 2) :
    8 / Real.pi ^ 2 * (q * l ^ 2) ≤ 1 + q ^ 2 - 2 * q * Real.cos l := by
  have h1 := mul_le_mul_of_nonneg_left (one_sub_cos_ge hl0 hl) (by linarith : (0 : ℝ) ≤ 2 * q)
  have e : 8 / Real.pi ^ 2 * (q * l ^ 2) = 2 * q * (4 / Real.pi ^ 2 * l ^ 2) := by ring
  rw [e]
  nlinarith [sq_nonneg (1 - q)]

/-- **The one-step cutoff inequality `hk:eq-onestep`, from the three integral inequalities
of its proof.**  `mj = ∫φ dμ_j`, `mp = ∫φ dμ_{j-1}`, `Mp = μ_{j-1}(Ω)`,
`I1 = ∫ q² |T-x| dμ_{j-1}`, `I2 = ∫ q |T-x|² dμ_{j-1}`, `Hd = HK(μ_{j-1}, μ_j)`:
from `mj ≤ k² mp + L I1`, Cauchy–Schwarz `I1 ≤ √(k³ Mp) √I2` and `(8/π²) I2 ≤ Hd²`,
`mj ≤ k² mp + (π/(2√2)) L √(k³ Mp) Hd` (and `√(k³ Mp) = k^{3/2} Mp^{1/2}`). -/
theorem hk_eq_onestep_scalar {mj mp Mp I1 I2 Hd k L : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ Hd)
    (h1 : mj ≤ k ^ 2 * mp + L * I1) (hCS : I1 ≤ √(k ^ 3 * Mp) * √I2)
    (hcost : 8 / Real.pi ^ 2 * I2 ≤ Hd ^ 2) :
    mj ≤ k ^ 2 * mp + Real.pi / (2 * √2) * L * √(k ^ 3 * Mp) * Hd := by
  have hπ := Real.pi_pos
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hI2 : I2 ≤ (Real.pi / (2 * √2) * Hd) ^ 2 := by
    have e : (Real.pi / (2 * √2) * Hd) ^ 2 = Real.pi ^ 2 / 8 * Hd ^ 2 := by
      have hs : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      field_simp
      nlinarith
    rw [e]
    have h2 := mul_le_mul_of_nonneg_left hcost (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 8)
    have e2 : Real.pi ^ 2 / 8 * (8 / Real.pi ^ 2 * I2) = I2 := by
      field_simp
    linarith
  have hsq : √I2 ≤ Real.pi / (2 * √2) * Hd := by
    have h3 := Real.sqrt_le_sqrt hI2
    rwa [Real.sqrt_sq (by positivity)] at h3
  have h4 : √(k ^ 3 * Mp) * √I2 ≤ √(k ^ 3 * Mp) * (Real.pi / (2 * √2) * Hd) :=
    mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left (hCS.trans h4) hL
  nlinarith

/-- `max{1,q}^n ≤ K` if `1 ≤ K` and `q^n ≤ K`, `q ≥ 0`. -/
theorem max_one_pow_le {q K : ℝ} {n : ℕ} (hK : 1 ≤ K) (hqn : q ^ n ≤ K) :
    max 1 q ^ n ≤ K := by
  rcases le_total q 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact hK
  · rw [max_eq_right h]
    exact hqn

/-- **The iteration `hk:eq-cutoff`**, given the one-step inequality `hk:eq-onestep` (with a
general constant `c` in place of `π/(2√2)`), a mass bound `μ_j(Ω) ≤ Mb`, `k^{2n} ≤ K`,
`k^{3/2} ≤ K`, and the action bound `∑ HK²(μ_j, μ_{j+1}) ≤ 2τD`:
`m_n ≤ K m_0 + c √2 L K² √(Mb T D)`.  (For `HK`: `Mb = K_T M₀`, giving `K_T^{5/2}`; on the
sphere `Mb = 1`.) -/
theorem hk_eq_cutoff_scalar {m Mm h : ℕ → ℝ} {k Kc L c τ T Dt Mb : ℝ} {n : ℕ} (hk0 : 0 ≤ k)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hKc : 1 ≤ Kc) (hMb : 0 ≤ Mb) (hDt : 0 ≤ Dt)
    (hstep : ∀ j : ℕ, j < n → m (j + 1) ≤ k ^ 2 * m j + c * L * (k * √k) * √(Mm j) * h j)
    (hm0 : 0 ≤ m 0) (hh : ∀ j : ℕ, j < n → 0 ≤ h j) (hmass : ∀ j : ℕ, j < n → Mm j ≤ Mb)
    (hpow : k ^ (2 * n) ≤ Kc) (hk32 : k * √k ≤ Kc)
    (haction : ∑ j ∈ Finset.range n, h j ^ 2 ≤ 2 * τ * Dt) (hnτ : (n : ℝ) * τ ≤ T) :
    m n ≤ Kc * m 0 + c * √2 * L * Kc ^ 2 * √(Mb * T * Dt) := by
  have hKc0 : 0 ≤ Kc := by linarith
  -- the recurrence for `b j = m j - k^{2j} m 0`
  have hrec := recurrence_sum (b := fun j => m j - k ^ (2 * j) * m 0)
    (r := fun j => c * L * (k * √k) * √(Mm j) * h j) (q := k ^ 2) (N := n) (sq_nonneg k)
    (by simp)
    (fun j hj => by
      have := hh j hj
      have hks : 0 ≤ k * √k := mul_nonneg hk0 (Real.sqrt_nonneg _)
      positivity)
    (fun j hj => by
      have h1 := hstep j hj
      have e : k ^ (2 * (j + 1)) = k ^ 2 * k ^ (2 * j) := by
        rw [← pow_add]
        congr 1
        ring
      show m (j + 1) - k ^ (2 * (j + 1)) * m 0
        ≤ k ^ 2 * (m j - k ^ (2 * j) * m 0) + c * L * (k * √k) * √(Mm j) * h j
      rw [e]
      linarith) n le_rfl
  have hW : max 1 (k ^ 2) ^ n ≤ Kc := by
    refine max_one_pow_le hKc ?_
    rw [← pow_mul]
    exact hpow
  -- the sum of the remainders
  have hsum_h : ∑ j ∈ Finset.range n, h j ≤ √(2 * T * Dt) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) h (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
    have h1 : (∑ j ∈ Finset.range n, h j) ^ 2 ≤ 2 * T * Dt := by
      have h2 : (∑ j ∈ Finset.range n, h j ^ 2) * ((n : ℝ)) ≤ 2 * τ * Dt * (n : ℝ) :=
        mul_le_mul_of_nonneg_right haction (Nat.cast_nonneg n)
      have h3 : 2 * τ * Dt * (n : ℝ) = 2 * Dt * ((n : ℝ) * τ) := by ring
      have h4 : 2 * Dt * ((n : ℝ) * τ) ≤ 2 * Dt * T :=
        mul_le_mul_of_nonneg_left hnτ (by positivity)
      linarith
    exact Real.le_sqrt_of_sq_le h1
  have hsum_r : ∑ j ∈ Finset.range n, c * L * (k * √k) * √(Mm j) * h j
      ≤ c * L * Kc * √Mb * ∑ j ∈ Finset.range n, h j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h1 : √(Mm j) ≤ √Mb := Real.sqrt_le_sqrt (hmass j hj')
    have h2 : (k * √k) * √(Mm j) ≤ Kc * √Mb :=
      mul_le_mul hk32 h1 (Real.sqrt_nonneg _) hKc0
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc hL)
    have h4 := mul_le_mul_of_nonneg_right h3 (hh j hj')
    calc c * L * (k * √k) * √(Mm j) * h j = c * L * (k * √k * √(Mm j)) * h j := by ring
      _ ≤ c * L * (Kc * √Mb) * h j := h4
      _ = c * L * Kc * √Mb * h j := by ring
  have hS0 : 0 ≤ ∑ j ∈ Finset.range n, c * L * (k * √k) * √(Mm j) * h j :=
    Finset.sum_nonneg fun j hj => by
      have := hh j (Finset.mem_range.1 hj)
      have hks : 0 ≤ k * √k := mul_nonneg hk0 (Real.sqrt_nonneg _)
      positivity
  have hcoef : 0 ≤ c * L * Kc * √Mb := by positivity
  have hsq : √Mb * √(2 * T * Dt) = √2 * √(Mb * T * Dt) := by
    rw [← Real.sqrt_mul hMb, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h5 : max 1 (k ^ 2) ^ n * ∑ j ∈ Finset.range n, c * L * (k * √k) * √(Mm j) * h j
      ≤ Kc * (c * L * Kc * √Mb * √(2 * T * Dt)) := by
    have h6 := mul_le_mul_of_nonneg_left hsum_h hcoef
    exact mul_le_mul hW (hsum_r.trans h6) hS0 hKc0
  have h7 : k ^ (2 * n) * m 0 ≤ Kc * m 0 := mul_le_mul_of_nonneg_right hpow hm0
  have e8 : Kc * (c * L * Kc * √Mb * √(2 * T * Dt))
      = c * √2 * L * Kc ^ 2 * √(Mb * T * Dt) := by
    have : Kc * (c * L * Kc * √Mb * √(2 * T * Dt))
        = c * L * Kc ^ 2 * (√Mb * √(2 * T * Dt)) := by ring
    rw [this, hsq]
    ring
  have hrec' : m n - k ^ (2 * n) * m 0
      ≤ max 1 (k ^ 2) ^ n * ∑ j ∈ Finset.range n, c * L * (k * √k) * √(Mm j) * h j := hrec
  linarith

/-- **`hk:eq-cutoff`** with the paper's constant: from `hk:eq-onestep` (constant
`π/(2√2)`), `∫φ dμ_n ≤ K_T ∫φ dμ_0 + (π/2) L K_T^{5/2} √(M₀ T D_T)`. -/
theorem hk_eq_cutoff {m Mm h : ℕ → ℝ} {k Kc L τ T Dt M0 : ℝ} {n : ℕ} (hk0 : 0 ≤ k)
    (hL : 0 ≤ L) (hKc : 1 ≤ Kc) (hM0 : 0 ≤ M0) (hDt : 0 ≤ Dt)
    (hstep : ∀ j : ℕ, j < n →
      m (j + 1) ≤ k ^ 2 * m j + Real.pi / (2 * √2) * L * (k * √k) * √(Mm j) * h j)
    (hm0 : 0 ≤ m 0) (hh : ∀ j : ℕ, j < n → 0 ≤ h j) (hmass : ∀ j : ℕ, j < n → Mm j ≤ Kc * M0)
    (hpow : k ^ (2 * n) ≤ Kc) (hk32 : k * √k ≤ Kc)
    (haction : ∑ j ∈ Finset.range n, h j ^ 2 ≤ 2 * τ * Dt) (hnτ : (n : ℝ) * τ ≤ T) :
    m n ≤ Kc * m 0 + Real.pi / 2 * L * (Kc ^ 2 * √Kc) * √(M0 * T * Dt) := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hKc0 : 0 ≤ Kc := by linarith
  have key := hk_eq_cutoff_scalar hk0 hL (c := Real.pi / (2 * √2))
    (by have := Real.pi_pos; positivity) hKc (mul_nonneg hKc0 hM0) hDt hstep hm0 hh hmass hpow
    hk32 haction hnτ
  have e : Real.pi / (2 * √2) * √2 = Real.pi / 2 := by
    field_simp
  have e2 : √(Kc * M0 * T * Dt) = √Kc * √(M0 * T * Dt) := by
    rw [← Real.sqrt_mul hKc0]
    congr 1
    ring
  rw [e, e2] at key
  linarith

/-- **The tail bound `hk:eq-tail`**: with the cutoff `φ = min{1, (2|x|/ρ - 1)⁺}`
(`L = 2/ρ`, `∫φ dμ₀ = 0` for `ρ ≥ 2R₀`, `1_{Ω∖B_ρ} ≤ φ`), `hk:eq-cutoff` gives
`μ_n(Ω ∖ B_ρ) ≤ C₁/ρ` with `C₁ = π K_T^{5/2} √(M₀ T D_T)`. -/
theorem hk_eq_tail_scalar {tailn mn m0 Kc T Dt M0 ρ : ℝ} (hρ : 0 < ρ) (htail : tailn ≤ mn)
    (hm0 : m0 = 0)
    (hcut : mn ≤ Kc * m0 + Real.pi / 2 * (2 / ρ) * (Kc ^ 2 * √Kc) * √(M0 * T * Dt)) :
    tailn ≤ Real.pi * (Kc ^ 2 * √Kc) * √(M0 * T * Dt) / ρ := by
  rw [hm0, mul_zero, zero_add] at hcut
  have e : Real.pi / 2 * (2 / ρ) * (Kc ^ 2 * √Kc) * √(M0 * T * Dt)
      = Real.pi * (Kc ^ 2 * √Kc) * √(M0 * T * Dt) / ρ := by
    field_simp
  linarith

/-- **`hk:eq-KD`**: `K_T = e^{5 e₀⁻ T} ≥ 1` and `D_T = 𝓔(μ₀) + e₀⁻ K_T M₀ ≥ 0`, the latter
from `𝓔(μ₀) ≥ e₀ M₀` (`prelim:eq-energybounds`). -/
theorem hk_eq_KD {e0 T M0 E0 : ℝ} (hT : 0 ≤ T) (hM0 : 0 ≤ M0) (hE0 : e0 * M0 ≤ E0) :
    1 ≤ Real.exp (5 * max (-e0) 0 * T) ∧
      0 ≤ E0 + max (-e0) 0 * Real.exp (5 * max (-e0) 0 * T) * M0 := by
  have hem0 : 0 ≤ max (-e0) 0 := le_max_right _ _
  have hK : 1 ≤ Real.exp (5 * max (-e0) 0 * T) := Real.one_le_exp (by positivity)
  refine ⟨hK, ?_⟩
  have h1 : -max (-e0) 0 * M0 ≤ e0 * M0 :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left (-e0) 0]) hM0
  have h2 : max (-e0) 0 * M0 ≤ max (-e0) 0 * Real.exp (5 * max (-e0) 0 * T) * M0 := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hem0 hM0)
    nlinarith
  linarith

end EVIPaper.Sec6
