module

/- Part of the formalisation of the CurvatureSign project:
   Transverse cube-root length budget in a square-sum product space and its matching
   sharpness family on ℝ × ℝ (Section `s:rates`, Lemma `l:rate-length` (ii)).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Flows.Endpoint

/-!
# Transverse length budget in a square-sum product

Paper: Section `s:rates`, Lemma `l:rate-length` (ii).

Let `X` be a square-sum product of metric spaces `Y` and `Z` (in particular `WithLp 2 (Y × Z)`),
and let `φ : X → (-∞, +∞]` be proper and `(-ℓ)`-convex in the endpoint sense `MSConvex`. Along
any exact uniform-step minimizing movement `U 0, …, U N` with `0 < τ`, `ℓ τ ≤ 1 / 2`, `N τ ≤ T`,
and finite initial slope `L = |∂φ|(U 0)` (with no `τ ≤ 1` restriction), the transverse length
spent in the tube `{x | d_Y(π_Y x, O) ≤ r}` satisfies:

* `l_rate_length_product_unabsorbed` — for every `r > 0`,
  `∑_{1 ≤ j ≤ N, d_Y(y_j, O) ≤ r} d_Y(y_{j-1}, y_j) ≤ 2 (2 r + M τ) + 2 B^{2/3} (2 r + M τ)^{1/3}`
  with `M = e^{2ℓT} L` and `B = e^{2ℓT} T L + M √((8 e^{8ℓT} + 4) ℓ) T^{3/2}`.
* `l_rate_length_product` — for `0 < r ≤ r_max`, the explicit cube-root bound
  `C_{T, ℓ, L, r_max} (r + τ)^{1/3}`.
* `l_rate_length_withLp`, `l_rate_length_withLp_of_eStanding` — specializations to
  `WithLp 2 (Y × Z)` and `EStanding`.
* `l_rate_length_product_sharp` — matching sharpness family on `WithLp 2 (ℝ × ℝ)` (`T = 1`,
  `λ = 0`): for each `n ≥ 2`, one finite `0`-convex energy `φ` with initial slope `= 2` at
  `(0, 0)` such that for every mesh refinement `m ≥ 1` (`τ = 1 / (n * m)`), an exact scheme
  from `(0, 0)` stays in the open tube of radius `r_n = 2 a / n` with exact transverse length
  `2 ^ (-(5 : ℝ) / 3) * r_n ^ (1 / 3 : ℝ)`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

/-! ### Section 1: Internal Euler standing bundle and algebraic helpers -/

section ProductUpper

variable {X : Type*} [MetricSpace X] {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Internal bundle of the full-range hypotheses of Lemma `l:rate-length` (ii), identical to
`EStanding` without the `τ ≤ 1` cutoff. -/
private structure ProdStanding (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  neverBot : NeverBot φ
  ell_nonneg : 0 ≤ ℓ
  weak : MSConvex φ (-ℓ)
  tau_pos : 0 < τ
  small : ℓ * τ ≤ 1 / 2
  scheme : IsMMSchemeUpTo φ τ N U
  slope_fin : metricSlope φ (U 0) < ⊤

private theorem ProdStanding.half_le {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) : 1 / 2 ≤ 1 - ℓ * τ := by linarith [h.small]

private theorem ProdStanding.mem_dom {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ dom φ :=
  h.scheme.mem_dom h.tau_pos n hn

private theorem ProdStanding.slope_fin_all {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) : ∀ n : ℕ, n ≤ N → metricSlope φ (U n) < ⊤ := by
  intro n
  cases n with
  | zero => exact fun _ => h.slope_fin
  | succ n =>
    exact fun hn => lt_of_le_of_lt (cp_euler_slope_step h.neverBot h.tau_pos
      (h.scheme.step n hn) (h.mem_dom (Nat.le_of_succ_le hn))) (EReal.coe_lt_top _)

private theorem ProdStanding.energy_drop {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ / 2) * (τ * (dist (U n) (U (n + 1)) / τ) ^ 2) ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U (n + 1)) (h.mem_dom hn) (U n) (h.mem_dom hn.le)
  have h1 := ms_step_energy_endpoint h.neverBot h.tau_pos (h.scheme.step n hn)
    (h.mem_dom hn.le) hγ hc
  have hτ := h.tau_pos.ne'
  have e : (1 + -ℓ * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ) =
      (1 - ℓ * τ / 2) * (τ * (dist (U n) (U (n + 1)) / τ) ^ 2) := by
    field_simp; ring
  rwa [e] at h1

private theorem ProdStanding.step_le_slope {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * (dist (U n) (U (n + 1)) / τ) ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U n) (h.mem_dom hn.le) (U (n + 1)) (h.mem_dom hn)
  have h1 := ms_step_dist_le_slope_endpoint h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (h.scheme.step n hn) (h.mem_dom hn.le) (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (dist (U n) (U (n + 1)) / τ) =
      (1 - ℓ * τ) * (dist (U n) (U (n + 1)) / τ) := by ring
  rwa [e] at h1

private theorem ProdStanding.slope_le_speed {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    slopeR φ (U n) ≤ dseq U n / τ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [dseq_succ]
  exact ms_step_slope_toReal_le h.neverBot h.tau_pos (h.scheme.step m (by omega))
    (h.mem_dom (by omega))

private theorem ProdStanding.one_le_pow_mul_exp {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) (n : ℕ) :
    1 ≤ (1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
  have h0 := one_le_one_sub_pow_mul_exp_pow (mul_nonneg h.ell_nonneg h.tau_pos.le) h.small n
  have e : Real.exp (2 * ℓ * ((n : ℝ) * τ)) = Real.exp (2 * (ℓ * τ)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rwa [e]

private theorem ProdStanding.damped_anti {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjN : j ≤ N) :
    (1 - ℓ * τ) ^ j * (dseq U j / τ) ≤ (1 - ℓ * τ) ^ i * (dseq U i / τ) := by
  have h1ℓ : 0 ≤ 1 - ℓ * τ := by linarith [h.half_le]
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hstep1 : (1 - ℓ * τ) * (dseq U (k + 1) / τ) ≤ slopeR φ (U k) := by
      rw [dseq_succ]; exact h.step_le_slope (by omega)
    have hstep2 : slopeR φ (U k) ≤ dseq U k / τ := h.slope_le_speed (by omega) (by omega)
    have hpow : (1 - ℓ * τ) ^ (k + 1) * (dseq U (k + 1) / τ) =
        (1 - ℓ * τ) ^ k * ((1 - ℓ * τ) * (dseq U (k + 1) / τ)) := by ring
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (pow_nonneg h1ℓ k)).trans (ih (by omega))

private theorem ProdStanding.damped_le_slope {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    (1 - ℓ * τ) ^ j * (dseq U j / τ) ≤ slopeR φ (U 0) := by
  have h1 : (1 - ℓ * τ) ^ 1 * (dseq U 1 / τ) ≤ slopeR φ (U 0) := by
    rw [pow_one, dseq_succ]; exact h.step_le_slope (by omega)
  exact (h.damped_anti le_rfl hj1 hjN).trans h1

private theorem ProdStanding.speed_le_M {φ : X → EReal} {ℓ τ T : ℝ} {N : ℕ} {U : ℕ → X}
    (h : ProdStanding φ ℓ τ N U) (hNT : (N : ℝ) * τ ≤ T) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    dseq U j / τ ≤ Real.exp (2 * ℓ * T) * slopeR φ (U 0) := by
  have hτ := h.tau_pos
  have hℓ := h.ell_nonneg
  have h1ℓ_pos : 0 < 1 - ℓ * τ := by linarith [h.half_le]
  have hpow_pos : 0 < (1 - ℓ * τ) ^ j := pow_pos h1ℓ_pos j
  have h1 := h.one_le_pow_mul_exp j
  have hexp_mono : Real.exp (2 * ℓ * ((j : ℝ) * τ)) ≤ Real.exp (2 * ℓ * T) := by
    apply Real.exp_le_exp.2
    have hjT : (j : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hτ.le).trans hNT
    nlinarith
  have hinv : 1 / (1 - ℓ * τ) ^ j ≤ Real.exp (2 * ℓ * T) := by
    rw [div_le_iff₀ hpow_pos, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_mono hpow_pos.le)
  have hd := h.damped_le_slope hj1 hjN
  have hpow_ne : (1 - ℓ * τ) ^ j ≠ 0 := hpow_pos.ne'
  calc dseq U j / τ = (1 / (1 - ℓ * τ) ^ j) * ((1 - ℓ * τ) ^ j * (dseq U j / τ)) := by
        rw [one_div, inv_mul_cancel_left₀ hpow_ne]
    _ ≤ Real.exp (2 * ℓ * T) * slopeR φ (U 0) :=
        mul_le_mul hinv hd (mul_nonneg hpow_pos.le (div_nonneg dist_nonneg hτ.le))
          (Real.exp_pos _).le

private theorem exp_sub_one_le_mul_exp {x : ℝ} :
    Real.exp x - 1 ≤ x * Real.exp x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at h2
  linarith

private theorem one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private theorem telescope_Ioc_sub (g : ℕ → ℝ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ j ∈ Finset.Ioc p q, (g (j - 1) - g j) = g p - g q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [Finset.sum_Ioc_succ_top hpk, ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem dist_le_sum_Ioc (f : ℕ → Z) {p q : ℕ} (hpq : p ≤ q) :
    dist (f p) (f q) ≤ ∑ j ∈ Finset.Ioc p q, dist (f (j - 1)) (f j) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ k hpk ih =>
    rw [Finset.sum_Ioc_succ_top hpk]
    simp only [Nat.add_sub_cancel]
    exact (dist_triangle (f p) (f k) (f (k + 1))).trans (add_le_add ih le_rfl)

/-! ### Section 2: Pairwise visit-interval bound (equation (4)) -/

/-- Auxiliary `W²` and `S` comparison for `product_interval_bound`, factored out to keep
elaboration fast. -/
private theorem product_interval_WS_bound {φ : X → EReal} {ℓ τ T : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : ProdStanding φ ℓ τ N U) (hNT : (N : ℝ) * τ ≤ T)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqN : q ≤ N) :
    let v : ℕ → ℝ := fun j => dseq U j / τ
    let u : ℕ → ℝ := fun j => (1 - ℓ * τ) ^ j * v j
    let D : ℝ := ((q - p : ℕ) : ℝ) * τ
    let M : ℝ := Real.exp (2 * ℓ * T) * slopeR φ (U 0)
    let V : ℝ := v p / (1 - ℓ * τ) ^ (q - p)
    let W : ℝ := V * (1 + ℓ * D / 2) / (1 - ℓ * τ / 2)
    let S : ℝ := ∑ j ∈ Finset.Ioc p q, τ * v j ^ 2
    D ^ 2 * W ^ 2 - D * S ≤
      D ^ 2 * Real.exp (4 * ℓ * T) * (u p ^ 2 - u q ^ 2) +
        D ^ 3 * ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ * M ^ 2) := by
  intro v u D M V W S
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have h1ℓ_pos : 0 < 1 - ℓ * τ := by linarith [hS.half_le]
  have h1ℓ_le : 1 - ℓ * τ ≤ 1 := by nlinarith
  have h1ℓ2_pos : 0 < 1 - ℓ * τ / 2 := by linarith [hS.small]
  have hDpos : 0 < D := mul_pos (by exact_mod_cast (by omega : 0 < q - p)) hτ
  have hDT : D ≤ T := by
    have hq_le : ((q - p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : q - p ≤ N)
    exact (mul_le_mul_of_nonneg_right hq_le hτ.le).trans hNT
  have hτD : τ ≤ D := by
    have h1 : (1 : ℝ) ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - p)
    nlinarith
  have hv_nn : ∀ j, 0 ≤ v j := fun j => div_nonneg dist_nonneg hτ.le
  have hu_nn : ∀ j, 0 ≤ u j := fun j => mul_nonneg (pow_nonneg h1ℓ_pos.le j) (hv_nn j)
  have hu_anti : u q ≤ u p := hS.damped_anti hp1 hpq.le hqN
  have hdiff_nn : 0 ≤ u p ^ 2 - u q ^ 2 := by nlinarith [hu_nn p, hu_nn q, hu_anti]
  have hV_nn : 0 ≤ V := div_nonneg (hv_nn p) (pow_nonneg h1ℓ_pos.le _)
  have hW_nn : 0 ≤ W := div_nonneg (mul_nonneg hV_nn (by positivity)) h1ℓ2_pos.le
  have hW_le : W ≤ Real.exp (4 * ℓ * D) * v p := by
    have hpow_inv : 1 / (1 - ℓ * τ) ^ (q - p) ≤ Real.exp (2 * ℓ * D) := by
      rw [div_le_iff₀ (pow_pos h1ℓ_pos _), mul_comm]
      exact hS.one_le_pow_mul_exp (q - p)
    have hV_le : V ≤ Real.exp (2 * ℓ * D) * v p := by
      rw [show V = (1 / (1 - ℓ * τ) ^ (q - p)) * v p by dsimp only [V]; ring]
      exact mul_le_mul_of_nonneg_right hpow_inv (hv_nn p)
    have hlin : 1 + ℓ * D / 2 ≤ Real.exp (ℓ * D / 2) := by
      linarith [Real.add_one_le_exp (ℓ * D / 2)]
    have hhalf_inv : 1 / (1 - ℓ * τ / 2) ≤ Real.exp (ℓ * D) := by
      have h0 := one_le_one_sub_pow_mul_exp_pow (x := ℓ * τ / 2) (by positivity)
        (by linarith [hS.small]) 1
      simp only [pow_one] at h0
      have hexp_le : Real.exp (2 * (ℓ * τ / 2)) ≤ Real.exp (ℓ * D) :=
        Real.exp_le_exp.2 (by nlinarith)
      rw [div_le_iff₀ h1ℓ2_pos, mul_comm]
      exact h0.trans (mul_le_mul_of_nonneg_left hexp_le h1ℓ2_pos.le)
    have hcomb : V * (1 + ℓ * D / 2) * (1 / (1 - ℓ * τ / 2)) ≤
        (Real.exp (2 * ℓ * D) * v p) * Real.exp (ℓ * D / 2) * Real.exp (ℓ * D) :=
      mul_le_mul
        (mul_le_mul hV_le hlin (by positivity) (mul_nonneg (Real.exp_nonneg _) (hv_nn p)))
        hhalf_inv (div_nonneg zero_le_one h1ℓ2_pos.le)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hv_nn p)) (Real.exp_nonneg _))
    have hW_eq : W = V * (1 + ℓ * D / 2) * (1 / (1 - ℓ * τ / 2)) := by dsimp only [W]; ring
    have hexp_prod : (Real.exp (2 * ℓ * D) * v p) * Real.exp (ℓ * D / 2) * Real.exp (ℓ * D) =
        Real.exp (7 / 2 * ℓ * D) * v p := by
      rw [show (Real.exp (2 * ℓ * D) * v p) * Real.exp (ℓ * D / 2) * Real.exp (ℓ * D) =
        (Real.exp (2 * ℓ * D) * Real.exp (ℓ * D / 2) * Real.exp (ℓ * D)) * v p by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    have hexp_4 : Real.exp (7 / 2 * ℓ * D) ≤ Real.exp (4 * ℓ * D) :=
      Real.exp_le_exp.2 (by nlinarith)
    rw [hW_eq]
    exact hcomb.trans (by rw [hexp_prod]; exact mul_le_mul_of_nonneg_right hexp_4 (hv_nn p))
  have hW_sq : W ^ 2 ≤ Real.exp (8 * ℓ * D) * v p ^ 2 := by
    have h1 := pow_le_pow_left₀ hW_nn hW_le 2
    rw [mul_pow, ← Real.exp_nat_mul] at h1
    have e : ((2 : ℕ) : ℝ) * (4 * ℓ * D) = 8 * ℓ * D := by push_cast; ring
    rwa [e] at h1
  have hS_ge : D * (Real.exp (-4 * ℓ * D) * v q ^ 2) ≤ S := by
    have hv_ge : ∀ j ∈ Finset.Ioc p q, Real.exp (-2 * ℓ * D) * v q ≤ v j := by
      intro j hj
      have hj' := Finset.mem_Ioc.1 hj
      have hu_le : u q ≤ u j := hS.damped_anti (by omega) hj'.2 hqN
      have hpow_split : (1 - ℓ * τ) ^ q = (1 - ℓ * τ) ^ j * (1 - ℓ * τ) ^ (q - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj'.2]
      have h1 : (1 - ℓ * τ) ^ (q - j) * v q ≤ v j := by
        have hmul : (1 - ℓ * τ) ^ j * ((1 - ℓ * τ) ^ (q - j) * v q) ≤ (1 - ℓ * τ) ^ j * v j := by
          rw [← mul_assoc, ← hpow_split]; exact hu_le
        exact le_of_mul_le_mul_left hmul (pow_pos h1ℓ_pos j)
      have hpow_ge : Real.exp (-2 * ℓ * D) ≤ (1 - ℓ * τ) ^ (q - j) := by
        have h2 : (1 - ℓ * τ) ^ (q - p) ≤ (1 - ℓ * τ) ^ (q - j) :=
          pow_le_pow_of_le_one h1ℓ_pos.le h1ℓ_le (by omega)
        have h3 := mul_le_mul_of_nonneg_right (hS.one_le_pow_mul_exp (q - p))
          (Real.exp_pos (-2 * ℓ * D)).le
        have hcancel : Real.exp (2 * ℓ * D) * Real.exp (-2 * ℓ * D) = 1 := by
          rw [← Real.exp_add]; simp
        have h4 : Real.exp (-2 * ℓ * D) ≤ (1 - ℓ * τ) ^ (q - p) := by
          have : (1 - ℓ * τ) ^ (q - p) * Real.exp (2 * ℓ * D) * Real.exp (-2 * ℓ * D) =
              (1 - ℓ * τ) ^ (q - p) := by rw [mul_assoc, hcancel, mul_one]
          linarith
        exact h4.trans h2
      exact (mul_le_mul_of_nonneg_right hpow_ge (hv_nn q)).trans h1
    have hsum_ge : ∑ _j ∈ Finset.Ioc p q, τ * (Real.exp (-4 * ℓ * D) * v q ^ 2) ≤ S := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ hτ.le
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hv_nn q)) (hv_ge j hj) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      have e : ((2 : ℕ) : ℝ) * (-2 * ℓ * D) = -4 * ℓ * D := by push_cast; ring
      rwa [e] at hsq
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_ge
    calc D * (Real.exp (-4 * ℓ * D) * v q ^ 2)
        = ((q - p : ℕ) : ℝ) * (τ * (Real.exp (-4 * ℓ * D) * v q ^ 2)) := by
          dsimp only [D]; ring
      _ ≤ S := hsum_ge
  have hvp_sq_M : v p ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (hv_nn p) (hS.speed_le_M hNT hp1 (by omega)) 2
  have hvq_sq_M : v q ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (hv_nn q) (hS.speed_le_M hNT (by omega) hqN) 2
  have hdiff_vpq : v p ^ 2 - v q ^ 2 ≤ Real.exp (4 * ℓ * T) * (u p ^ 2 - u q ^ 2) := by
    have hpow_le : (1 - ℓ * τ) ^ q ≤ (1 - ℓ * τ) ^ p :=
      pow_le_pow_of_le_one h1ℓ_pos.le h1ℓ_le hpq.le
    have hsq_le : u q ^ 2 ≤ ((1 - ℓ * τ) ^ p * v q) ^ 2 :=
      pow_le_pow_left₀ (hu_nn q) (mul_le_mul_of_nonneg_right hpow_le (hv_nn q)) 2
    have hmul_le : (1 - ℓ * τ) ^ (2 * p) * (v p ^ 2 - v q ^ 2) ≤ u p ^ 2 - u q ^ 2 := by
      have e1 : (1 - ℓ * τ) ^ (2 * p) * (v p ^ 2 - v q ^ 2) =
          u p ^ 2 - ((1 - ℓ * τ) ^ p * v q) ^ 2 := by
        dsimp only [u]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm p 2]; ring
      linarith
    have h1 := hS.one_le_pow_mul_exp (2 * p)
    have hpT : (p : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : p ≤ N)) hτ.le).trans hNT
    have hexp_le : Real.exp (2 * ℓ * ((2 * p : ℕ) * τ)) ≤ Real.exp (4 * ℓ * T) := by
      apply Real.exp_le_exp.2
      have hcast : ((2 * p : ℕ) : ℝ) * τ = 2 * ((p : ℝ) * τ) := by push_cast; ring
      rw [hcast]
      have := mul_le_mul_of_nonneg_left hpT hℓ
      linarith
    have hinv : 1 / (1 - ℓ * τ) ^ (2 * p) ≤ Real.exp (4 * ℓ * T) := by
      rw [div_le_iff₀ (pow_pos h1ℓ_pos _), mul_comm]
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (pow_pos h1ℓ_pos _).le)
    have hdiv : v p ^ 2 - v q ^ 2 ≤ (1 / (1 - ℓ * τ) ^ (2 * p)) * (u p ^ 2 - u q ^ 2) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos h1ℓ_pos _), mul_comm]
      exact hmul_le
    exact hdiv.trans (mul_le_mul_of_nonneg_right hinv hdiff_nn)
  have hWS_bound : W ^ 2 - Real.exp (-4 * ℓ * D) * v q ^ 2 ≤
      Real.exp (4 * ℓ * T) * (u p ^ 2 - u q ^ 2) +
        (8 * Real.exp (8 * ℓ * T) + 4) * ℓ * D * M ^ 2 := by
    have he1 : Real.exp (8 * ℓ * D) - 1 ≤ 8 * ℓ * D * Real.exp (8 * ℓ * T) := by
      have h1 : Real.exp (8 * ℓ * D) - 1 ≤ 8 * ℓ * D * Real.exp (8 * ℓ * D) :=
        exp_sub_one_le_mul_exp
      have h2 : Real.exp (8 * ℓ * D) ≤ Real.exp (8 * ℓ * T) := Real.exp_le_exp.2 (by nlinarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have he2 : 1 - Real.exp (-4 * ℓ * D) ≤ 4 * ℓ * D := by
      simpa [neg_mul] using one_sub_exp_neg_le (x := 4 * ℓ * D)
    have hterm1 : (Real.exp (8 * ℓ * D) - 1) * v p ^ 2 ≤
        8 * ℓ * D * Real.exp (8 * ℓ * T) * M ^ 2 :=
      mul_le_mul he1 hvp_sq_M (sq_nonneg _) (by positivity)
    have hterm2 : (1 - Real.exp (-4 * ℓ * D)) * v q ^ 2 ≤ 4 * ℓ * D * M ^ 2 :=
      mul_le_mul he2 hvq_sq_M (sq_nonneg _) (by positivity)
    have hdecomp : Real.exp (8 * ℓ * D) * v p ^ 2 - Real.exp (-4 * ℓ * D) * v q ^ 2 =
        (v p ^ 2 - v q ^ 2) + (Real.exp (8 * ℓ * D) - 1) * v p ^ 2 +
          (1 - Real.exp (-4 * ℓ * D)) * v q ^ 2 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hWS_bound (sq_nonneg D)
  have hDS : D ^ 2 * (Real.exp (-4 * ℓ * D) * v q ^ 2) ≤ D * S := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hS_ge hDpos.le
  linarith

/-- **Interval transverse length bound**: between any two visits `1 ≤ p < q ≤ N` to the tube
`{x | dist (πY x) O ≤ r}`, the full transverse length over `Ioc p q` (including any excursions
outside the tube) is bounded by
`2 r + D e^{2ℓT} √(u_p² - u_q²) + M √((8 e^{8ℓT} + 4) ℓ) D^{3/2}`
where `D = (q - p) τ`, `u_j = (1 - ℓτ)^j v_j`, and `M = e^{2ℓT} L`. -/
private theorem product_interval_bound {φ : X → EReal} {ℓ τ T r : ℝ} {N : ℕ} {U : ℕ → X}
    (πY : X → Y) (πZ : X → Z)
    (hprod : ∀ x x' : X, dist x x' ^ 2 = dist (πY x) (πY x') ^ 2 + dist (πZ x) (πZ x') ^ 2)
    (hS : ProdStanding φ ℓ τ N U) (hNT : (N : ℝ) * τ ≤ T) {O : Y} (hr : 0 ≤ r)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqN : q ≤ N)
    (hpO : dist (πY (U p)) O ≤ r) (hqO : dist (πY (U q)) O ≤ r) :
    let v : ℕ → ℝ := fun j => dseq U j / τ
    let u : ℕ → ℝ := fun j => (1 - ℓ * τ) ^ j * v j
    let D : ℝ := ((q - p : ℕ) : ℝ) * τ
    let M : ℝ := Real.exp (2 * ℓ * T) * slopeR φ (U 0)
    ∑ j ∈ Finset.Ioc p q, dist (πY (U (j - 1))) (πY (U j)) ≤
      2 * r + D * Real.exp (2 * ℓ * T) * Real.sqrt (u p ^ 2 - u q ^ 2) +
        M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * D ^ ((3 : ℝ) / 2) := by
  intro v u D M
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have h1ℓ_pos : 0 < 1 - ℓ * τ := by linarith [hS.half_le]
  have h1ℓ_le : 1 - ℓ * τ ≤ 1 := by nlinarith
  have h1ℓ2_pos : 0 < 1 - ℓ * τ / 2 := by linarith [hS.small]
  have hDpos : 0 < D := mul_pos (by exact_mod_cast (by omega : 0 < q - p)) hτ
  have hDT : D ≤ T := by
    have hq_le : ((q - p : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : q - p ≤ N)
    exact (mul_le_mul_of_nonneg_right hq_le hτ.le).trans hNT
  have hτD : τ ≤ D := by
    have h1 : (1 : ℝ) ≤ ((q - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - p)
    nlinarith
  have hL0 : 0 ≤ slopeR φ (U 0) := slopeR_nonneg φ (U 0)
  have hM0 : 0 ≤ M := by positivity
  have hv_nn : ∀ j, 0 ≤ v j := fun j => div_nonneg dist_nonneg hτ.le
  have hu_nn : ∀ j, 0 ≤ u j := fun j => mul_nonneg (pow_nonneg h1ℓ_pos.le j) (hv_nn j)
  have hu_anti : u q ≤ u p := hS.damped_anti hp1 hpq.le hqN
  have hdiff_nn : 0 ≤ u p ^ 2 - u q ^ 2 := by
    nlinarith [hu_nn p, hu_nn q, hu_anti]
  set w : ℕ → ℝ := fun j => dist (πY (U (j - 1))) (πY (U j)) / τ
  have hw_nn : ∀ j, 0 ≤ w j := fun j => div_nonneg dist_nonneg hτ.le
  have hw_le_v : ∀ j, 1 ≤ j → w j ≤ v j := by
    intro j hj
    have hsq : dist (πY (U (j - 1))) (πY (U j)) ^ 2 ≤ dseq U j ^ 2 := by
      have hpr := hprod (U (j - 1)) (U j)
      have hd_eq : dseq U j = dist (U (j - 1)) (U j) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        simp [dseq_succ]
      rw [hd_eq, hpr]
      linarith [sq_nonneg (dist (πZ (U (j - 1))) (πZ (U j)))]
    have hle : dist (πY (U (j - 1))) (πY (U j)) ≤ dseq U j :=
      (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    exact div_le_div_of_nonneg_right hle hτ.le
  -- Case 1: `v p = 0` implies every subsequent step vanishes.
  rcases (hv_nn p).eq_or_lt with hvp0 | hvp_pos
  · have hzero : ∀ j ∈ Finset.Ioc p q, dist (πY (U (j - 1))) (πY (U j)) = 0 := by
      intro j hj
      have hj' := Finset.mem_Ioc.1 hj
      have huj : u j ≤ u p := hS.damped_anti hp1 hj'.1.le (hj'.2.trans hqN)
      have hup0 : u p = 0 := by simp [u, ← hvp0]
      have huj0 : u j = 0 := le_antisymm (huj.trans hup0.le) (hu_nn j)
      have hvj0 : v j = 0 := by
        have := mul_eq_zero.1 huj0
        exact this.resolve_left (pow_pos h1ℓ_pos j).ne'
      have hwj0 : w j = 0 := le_antisymm ((hw_le_v j (by omega)).trans hvj0.le) (hw_nn j)
      have : dist (πY (U (j - 1))) (πY (U j)) = w j * τ := by dsimp [w]; field_simp
      rw [this, hwj0, zero_mul]
    rw [Finset.sum_eq_zero hzero]
    positivity
  -- Case 2: `0 < v p`.
  set S : ℝ := ∑ j ∈ Finset.Ioc p q, τ * v j ^ 2
  set Sp : ℝ := ∑ j ∈ Finset.Ioc p q, τ * w j ^ 2
  set d : ℝ := dist (U p) (U q)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun _ _ => by positivity
  -- Step 1: Pythagoras + Cauchy–Schwarz in `Z` gives `d² ≤ 4 r² + D (S - Sp)`.
  have hpyth : d ^ 2 ≤ 4 * r ^ 2 + D * (S - Sp) := by
    have hd_prod := hprod (U p) (U q)
    have hY_le : dist (πY (U p)) (πY (U q)) ≤ 2 * r := by
      have htri := dist_triangle_right (πY (U p)) (πY (U q)) O
      linarith
    have hY_sq : dist (πY (U p)) (πY (U q)) ^ 2 ≤ 4 * r ^ 2 := by
      have h1 := pow_le_pow_left₀ dist_nonneg hY_le 2
      linarith
    have hZ_tri := dist_le_sum_Ioc (fun k => πZ (U k)) hpq.le
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc p q) (fun _ => (1 : ℝ))
      (fun j => dist (πZ (U (j - 1))) (πZ (U j)))
    simp only [one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hZ_sum_eq : ∑ j ∈ Finset.Ioc p q, dist (πZ (U (j - 1))) (πZ (U j)) ^ 2 =
        τ * (S - Sp) := by
      rw [show S - Sp = ∑ j ∈ Finset.Ioc p q, τ * (v j ^ 2 - w j ^ 2) by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hpr := hprod (U (j - 1)) (U j)
      have hd_eq : dseq U j = dist (U (j - 1)) (U j) := by
        obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        simp [dseq_succ]
      have hτne : τ ≠ 0 := hτ.ne'
      dsimp only [v, w]
      rw [hd_eq]
      have : dist (πZ (U (j - 1))) (πZ (U j)) ^ 2 =
          dist (U (j - 1)) (U j) ^ 2 - dist (πY (U (j - 1))) (πY (U j)) ^ 2 := by linarith
      rw [this]
      field_simp
    have hZ_sq : dist (πZ (U p)) (πZ (U q)) ^ 2 ≤ D * (S - Sp) := by
      calc dist (πZ (U p)) (πZ (U q)) ^ 2
          ≤ (∑ j ∈ Finset.Ioc p q, dist (πZ (U (j - 1))) (πZ (U j))) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hZ_tri 2
        _ ≤ ((q - p : ℕ) : ℝ) * ∑ j ∈ Finset.Ioc p q, dist (πZ (U (j - 1))) (πZ (U j)) ^ 2 := hcs
        _ = ((q - p : ℕ) : ℝ) * (τ * (S - Sp)) := by rw [hZ_sum_eq]
        _ = D * (S - Sp) := by dsimp only [D]; ring
    rw [show d ^ 2 = dist (U p) (U q) ^ 2 from rfl, hd_prod]
    linarith
  -- Step 2: Energy drop and global slope inequality give `S ≤ W d`.
  set V : ℝ := v p / (1 - ℓ * τ) ^ (q - p)
  have hVpos : 0 < V := div_pos hvp_pos (pow_pos h1ℓ_pos _)
  have hv_le_V : ∀ j ∈ Finset.Ioc p q, v j ≤ V := by
    intro j hj
    have hj' := Finset.mem_Ioc.1 hj
    have hu_le : u j ≤ u p := hS.damped_anti hp1 hj'.1.le (hj'.2.trans hqN)
    have hpow_le : (1 - ℓ * τ) ^ (q - p) ≤ (1 - ℓ * τ) ^ (j - p) :=
      pow_le_pow_of_le_one h1ℓ_pos.le h1ℓ_le (by omega)
    have hpow_split : (1 - ℓ * τ) ^ j = (1 - ℓ * τ) ^ p * (1 - ℓ * τ) ^ (j - p) := by
      rw [← pow_add, Nat.add_sub_of_le hj'.1.le]
    have h1 : (1 - ℓ * τ) ^ (j - p) * v j ≤ v p := by
      have hmul : (1 - ℓ * τ) ^ p * ((1 - ℓ * τ) ^ (j - p) * v j) ≤ (1 - ℓ * τ) ^ p * v p := by
        rw [← mul_assoc, ← hpow_split]; exact hu_le
      exact le_of_mul_le_mul_left hmul (pow_pos h1ℓ_pos p)
    have h2 : (1 - ℓ * τ) ^ (q - p) * v j ≤ v p :=
      (mul_le_mul_of_nonneg_right hpow_le (hv_nn j)).trans h1
    exact (le_div_iff₀ (pow_pos h1ℓ_pos _)).2 (by linarith)
  have hd_le_DV : d ≤ D * V := by
    have htri := dist_le_sum_Ioc U hpq.le
    calc d ≤ ∑ j ∈ Finset.Ioc p q, dist (U (j - 1)) (U j) := htri
      _ = ∑ j ∈ Finset.Ioc p q, τ * v j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.1 hj).1; omega
          have hd_eq : dseq U j = dist (U (j - 1)) (U j) := by
            obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            simp [dseq_succ]
          dsimp only [v]; rw [hd_eq]; field_simp
      _ ≤ ∑ _j ∈ Finset.Ioc p q, τ * V :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hv_le_V j hj) hτ.le
      _ = D * V := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; dsimp only [D]; ring
  set W : ℝ := V * (1 + ℓ * D / 2) / (1 - ℓ * τ / 2)
  have hWpos : 0 < W := div_pos (mul_pos hVpos (by positivity)) h1ℓ2_pos
  have hS_le_Wd : S ≤ W * d := by
    have hdrop_sum : (1 - ℓ * τ / 2) * S ≤ (φ (U p)).toReal - (φ (U q)).toReal := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.Ioc p q, (1 - ℓ * τ / 2) * (τ * v j ^ 2)
          ≤ ∑ j ∈ Finset.Ioc p q, ((φ (U (j - 1))).toReal - (φ (U j)).toReal) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' := Finset.mem_Ioc.1 hj
            obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            have := hS.energy_drop (n := m) (by omega)
            simpa only [v, dseq_succ] using this
        _ = (φ (U p)).toReal - (φ (U q)).toReal :=
            telescope_Ioc_sub (fun k => (φ (U k)).toReal) hpq.le
    have hslope_eq := cp_euler_slope_endpoint hS.neverBot hℓ hS.weak
      (hS.mem_dom (by omega)) (hS.slope_fin_all p (by omega)) (hS.mem_dom hqN)
    have hsp : slopeR φ (U p) ≤ v p := hS.slope_le_speed hp1 (by omega)
    have hvp_le_V : v p ≤ V := by
      have hpow_le : (1 - ℓ * τ) ^ (q - p) ≤ 1 := pow_le_one₀ h1ℓ_pos.le h1ℓ_le
      exact (le_div_iff₀ (pow_pos h1ℓ_pos _)).2 (mul_le_of_le_one_right (hv_nn p) hpow_le)
    have hE_le : (φ (U p)).toReal - (φ (U q)).toReal ≤ V * (1 + ℓ * D / 2) * d := by
      have h1 : slopeR φ (U p) * d ≤ V * d :=
        mul_le_mul_of_nonneg_right (hsp.trans hvp_le_V) dist_nonneg
      have h2 : ℓ / 2 * d ^ 2 ≤ ℓ / 2 * (D * V * d) := by
        have : d ^ 2 ≤ D * V * d := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hd_le_DV dist_nonneg
        exact mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have h3 : (1 - ℓ * τ / 2) * S ≤ V * (1 + ℓ * D / 2) * d := hdrop_sum.trans hE_le
    rw [show W * d = V * (1 + ℓ * D / 2) * d / (1 - ℓ * τ / 2) by dsimp only [W]; ring]
    exact (le_div_iff₀ h1ℓ2_pos).2 (by linarith)
  -- Step 3: Substituting `S² / W² ≤ d²` into Pythagoras gives `D Sp ≤ 4 r² + D² W² - D S`.
  have hDSp : D * Sp ≤ 4 * r ^ 2 + D ^ 2 * W ^ 2 - D * S := by
    have hSW_sq : (S / W) ^ 2 ≤ d ^ 2 := by
      have h1 : S / W ≤ d := (div_le_iff₀ hWpos).2 (by linarith)
      exact pow_le_pow_left₀ (div_nonneg hS_nn hWpos.le) h1 2
    have hquad : D * S - (S / W) ^ 2 ≤ D ^ 2 * W ^ 2 - D * S := by
      have hmul : D * W * (S / W) = D * S := by field_simp
      nlinarith [sq_nonneg (D * W - S / W)]
    linarith
  -- Steps 4–5: Bound `D² W² - D S` via `product_interval_WS_bound`.
  have hWS := product_interval_WS_bound hS hNT hp1 hpq hqN
  have hDSp_final : D * Sp ≤
      4 * r ^ 2 + D ^ 2 * Real.exp (4 * ℓ * T) * (u p ^ 2 - u q ^ 2) +
        D ^ 3 * ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ * M ^ 2) := by
    linarith
  -- Step 6: Cauchy–Schwarz on transverse steps and `a² + b² + c² ≤ (a + b + c)²`.
  have hcsY := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc p q) (fun _ => (1 : ℝ))
    (fun j => dist (πY (U (j - 1))) (πY (U j)))
  simp only [one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, one_mul] at hcsY
  have hY_sum_sq : ((q - p : ℕ) : ℝ) *
      ∑ j ∈ Finset.Ioc p q, dist (πY (U (j - 1))) (πY (U j)) ^ 2 = D * Sp := by
    dsimp only [D, Sp, w]
    rw [Finset.mul_sum, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp
  have hLHS_sq : (∑ j ∈ Finset.Ioc p q, dist (πY (U (j - 1))) (πY (U j))) ^ 2 ≤ D * Sp := by
    rwa [hY_sum_sq] at hcsY
  set A₁ : ℝ := 2 * r
  set A₂ : ℝ := D * Real.exp (2 * ℓ * T) * Real.sqrt (u p ^ 2 - u q ^ 2)
  set A₃ : ℝ := M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * D ^ ((3 : ℝ) / 2)
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have hA₁_sq : A₁ ^ 2 = 4 * r ^ 2 := by dsimp only [A₁]; ring
  have hA₂_sq : A₂ ^ 2 = D ^ 2 * Real.exp (4 * ℓ * T) * (u p ^ 2 - u q ^ 2) := by
    dsimp only [A₂]
    rw [mul_pow, mul_pow, Real.sq_sqrt hdiff_nn, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (2 * ℓ * T) = 4 * ℓ * T by push_cast; ring]
  have hA₃_sq : A₃ ^ 2 = D ^ 3 * ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ * M ^ 2) := by
    dsimp only [A₃]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show (D ^ ((3 : ℝ) / 2)) ^ 2 = D ^ 3 by
        rw [← Real.rpow_natCast (D ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hDpos.le]
        norm_num]
    ring
  have hsq_le : (∑ j ∈ Finset.Ioc p q, dist (πY (U (j - 1))) (πY (U j))) ^ 2 ≤
      (A₁ + A₂ + A₃) ^ 2 := by
    have hcross : 0 ≤ 2 * A₁ * A₂ + 2 * A₁ * A₃ + 2 * A₂ * A₃ := by positivity
    have hexp : (A₁ + A₂ + A₃) ^ 2 =
        A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + (2 * A₁ * A₂ + 2 * A₁ * A₃ + 2 * A₂ * A₃) := by ring
    linarith [hLHS_sq, hDSp_final, hA₁_sq, hA₂_sq, hA₃_sq, hcross, hexp]
  exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => dist_nonneg)
    (by positivity) two_ne_zero).1 hsq_le

/-! ### Section 3: Time-binning partition and optimization over `K` -/

/-- For an antitone nonnegative sequence `g` on `Icc 1 N` and a strictly ordered family of
intervals `p_m ≤ q_m` indexed by `s : Finset ℕ` (`m₁ < m₂ → q_{m₁} < p_{m₂}`), the sum of
drops `∑_{m ∈ s} (g (p m) - g (q m))` is at most `g 1`. -/
private theorem sum_ordered_drops_le {g : ℕ → ℝ} {N : ℕ}
    (hnn : ∀ j, 0 ≤ g j) (hanti : ∀ {i j}, 1 ≤ i → i ≤ j → j ≤ N → g j ≤ g i)
    (s : Finset ℕ) (p q : ℕ → ℕ)
    (hbd : ∀ m ∈ s, 1 ≤ p m ∧ p m ≤ q m ∧ q m ≤ N)
    (hord : ∀ m₁ ∈ s, ∀ m₂ ∈ s, m₁ < m₂ → q m₁ ≤ p m₂) :
    ∑ m ∈ s, (g (p m) - g (q m)) ≤ g 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp [hnn 1]
  | insert a s hmax ih =>
    have ha := hbd a (Finset.mem_insert_self a s)
    by_cases hs : s.Nonempty
    · set b := s.max' hs
      have hb_mem : b ∈ s := Finset.max'_mem s hs
      have hba : b < a := hmax b hb_mem
      have hb := hbd b (Finset.mem_insert_of_mem hb_mem)
      have hqb_pa : q b ≤ p a := hord b (Finset.mem_insert_of_mem hb_mem) a
        (Finset.mem_insert_self a s) hba
      -- Strengthened telescoping via a direct inductive bound `≤ g 1 - g (q (max))`.
      have hstrong : ∀ t : Finset ℕ, ∀ ht : t.Nonempty,
          (∀ m ∈ t, 1 ≤ p m ∧ p m ≤ q m ∧ q m ≤ N) →
          (∀ m₁ ∈ t, ∀ m₂ ∈ t, m₁ < m₂ → q m₁ ≤ p m₂) →
          ∑ m ∈ t, (g (p m) - g (q m)) ≤ g 1 - g (q (t.max' ht)) := by
        intro t
        induction t using Finset.induction_on_max with
        | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
        | insert x t' hx ih' =>
          intro hne hbd' hord'
          have hx_mem : x ∈ insert x t' := Finset.mem_insert_self x t'
          have hxmax : (insert x t').max' hne = x := by
            apply le_antisymm
            · exact Finset.max'_le _ _ _ fun y hy => by
                rcases Finset.mem_insert.1 hy with rfl | hy'
                · exact le_rfl
                · exact (hx y hy').le
            · exact Finset.le_max' _ _ hx_mem
          rw [hxmax, Finset.sum_insert (fun h => lt_irrefl x (hx x h))]
          have hxbd := hbd' x hx_mem
          by_cases ht'ne : t'.Nonempty
          · set y := t'.max' ht'ne
            have hy_mem : y ∈ t' := Finset.max'_mem t' ht'ne
            have hyx : y < x := hx y hy_mem
            have hqy_px : q y ≤ p x := hord' y (Finset.mem_insert_of_mem hy_mem) x hx_mem hyx
            have hybd := hbd' y (Finset.mem_insert_of_mem hy_mem)
            have hstep := ih' ht'ne (fun m hm => hbd' m (Finset.mem_insert_of_mem hm))
              (fun m₁ hm₁ m₂ hm₂ hlt =>
                hord' m₁ (Finset.mem_insert_of_mem hm₁) m₂ (Finset.mem_insert_of_mem hm₂) hlt)
            have hdrop : g (p x) ≤ g (q y) := hanti (by omega) hqy_px (hxbd.2.1.trans hxbd.2.2)
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.1 ht'ne, Finset.sum_empty, add_zero]
            have h1 : g (p x) ≤ g 1 := hanti le_rfl hxbd.1 (hxbd.2.1.trans hxbd.2.2)
            linarith
      have hres := hstrong (insert a s) (Finset.insert_nonempty a s) hbd hord
      linarith [hnn (q ((insert a s).max' (Finset.insert_nonempty a s)))]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs, Finset.sum_insert (Finset.notMem_empty a),
        Finset.sum_empty, add_zero]
      have h1 : g (p a) ≤ g 1 := hanti le_rfl ha.1 (ha.2.1.trans ha.2.2)
      linarith [hnn (q a)]

/-- **Ordered disjoint subintervals of `[0, T]` have total duration at most `T`.** -/
private theorem sum_ordered_sub_le {N : ℕ} (s : Finset ℕ) (p q : ℕ → ℕ)
    (hbd : ∀ m ∈ s, p m ≤ q m ∧ q m ≤ N)
    (hord : ∀ m₁ ∈ s, ∀ m₂ ∈ s, m₁ < m₂ → q m₁ ≤ p m₂) :
    ∑ m ∈ s, ((q m - p m : ℕ) : ℝ) ≤ (N : ℝ) := by
  have hstrong : ∀ t : Finset ℕ, ∀ ht : t.Nonempty,
      (∀ m ∈ t, p m ≤ q m ∧ q m ≤ N) →
      (∀ m₁ ∈ t, ∀ m₂ ∈ t, m₁ < m₂ → q m₁ ≤ p m₂) →
      ∑ m ∈ t, ((q m - p m : ℕ) : ℝ) ≤ (q (t.max' ht) : ℝ) := by
    intro t
    induction t using Finset.induction_on_max with
    | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
    | insert x t' hx ih' =>
      intro hne hbd' hord'
      have hx_mem : x ∈ insert x t' := Finset.mem_insert_self x t'
      have hxmax : (insert x t').max' hne = x := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun y hy => by
            rcases Finset.mem_insert.1 hy with rfl | hy'
            · exact le_rfl
            · exact (hx y hy').le
        · exact Finset.le_max' _ _ hx_mem
      rw [hxmax, Finset.sum_insert (fun h => lt_irrefl x (hx x h))]
      have hxbd := hbd' x hx_mem
      have hsub_x : ((q x - p x : ℕ) : ℝ) = (q x : ℝ) - (p x : ℝ) := Nat.cast_sub hxbd.1
      rw [hsub_x]
      by_cases ht'ne : t'.Nonempty
      · set y := t'.max' ht'ne
        have hy_mem : y ∈ t' := Finset.max'_mem t' ht'ne
        have hqy_px : (q y : ℝ) ≤ (p x : ℝ) := by
          exact_mod_cast hord' y (Finset.mem_insert_of_mem hy_mem) x hx_mem (hx y hy_mem)
        have hstep := ih' ht'ne (fun m hm => hbd' m (Finset.mem_insert_of_mem hm))
          (fun m₁ hm₁ m₂ hm₂ hlt =>
            hord' m₁ (Finset.mem_insert_of_mem hm₁) m₂ (Finset.mem_insert_of_mem hm₂) hlt)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.1 ht'ne, Finset.sum_empty, add_zero]
        linarith [Nat.cast_nonneg (α := ℝ) (p x)]
  by_cases hne : s.Nonempty
  · have h1 := hstrong s hne hbd hord
    have h2 : (q (s.max' hne) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (hbd _ (Finset.max'_mem s hne)).2
    exact h1.trans h2
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    exact Nat.cast_nonneg N

/-- **Block-partition bound (equation (5))** for every positive integer `K ≥ 1`. -/
private theorem product_block_bound {φ : X → EReal} {ℓ τ T r : ℝ} {N : ℕ} {U : ℕ → X}
    (πY : X → Y) (πZ : X → Z)
    (hprod : ∀ x x' : X, dist x x' ^ 2 = dist (πY x) (πY x') ^ 2 + dist (πZ x) (πZ x') ^ 2)
    (hS : ProdStanding φ ℓ τ N U) (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) {O : Y} (hr : 0 ≤ r)
    {K : ℕ} (hK : 1 ≤ K) :
    let L := slopeR φ (U 0)
    let M := Real.exp (2 * ℓ * T) * L
    let B := Real.exp (2 * ℓ * T) * T * L +
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2)
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => dist (πY (U j)) O ≤ r),
        dist (πY (U (j - 1))) (πY (U j)) ≤
      (K : ℝ) * (2 * r + M * τ) + B / Real.sqrt K := by
  classical
  intro L M B
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have hL0 : 0 ≤ L := slopeR_nonneg φ (U 0)
  have hM0 : 0 ≤ M := by positivity
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set visits := (Finset.Icc 1 N).filter (fun j => dist (πY (U j)) O ≤ r)
  set bin : ℕ → Finset ℕ := fun m =>
    visits.filter (fun j =>
      (m : ℝ) * (T / K) < (j : ℝ) * τ ∧ (j : ℝ) * τ ≤ ((m + 1 : ℕ) : ℝ) * (T / K))
  -- Every visit lands in some bin `m ∈ range K`.
  have hcov : visits ⊆ (Finset.range K).biUnion bin := by
    intro j hj
    have hj_Icc : j ∈ Finset.Icc 1 N := (Finset.mem_filter.1 hj).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj_Icc).1
    have hjN : j ≤ N := (Finset.mem_Icc.1 hj_Icc).2
    have hjt_pos : 0 < (j : ℝ) * τ := mul_pos (by exact_mod_cast (by omega : 0 < j)) hτ
    have hjt_le : (j : ℝ) * τ ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hτ.le).trans hNT
    set q_idx : ℕ := ⌈(j : ℝ) * τ / (T / K)⌉₊
    have hq_pos : 1 ≤ q_idx := Nat.ceil_pos.2 (div_pos hjt_pos (div_pos hT hKpos))
    have hq_le : q_idx ≤ K := by
      refine Nat.ceil_le.2 ?_
      rw [div_le_iff₀ (div_pos hT hKpos)]
      have : (K : ℝ) * (T / K) = T := by field_simp
      linarith
    set m : ℕ := q_idx - 1
    have hmK : m ∈ Finset.range K := Finset.mem_range.2 (by omega)
    refine Finset.mem_biUnion.2 ⟨m, hmK, Finset.mem_filter.2 ⟨hj, ?_, ?_⟩⟩
    · have hlt : (m : ℝ) < (j : ℝ) * τ / (T / K) := by
        have h1 : (q_idx : ℝ) < (j : ℝ) * τ / (T / K) + 1 :=
          Nat.ceil_lt_add_one (div_nonneg hjt_pos.le (div_pos hT hKpos).le)
        have h2 : (m : ℝ) = (q_idx : ℝ) - 1 := by
          rw [Nat.cast_sub hq_pos, Nat.cast_one]
        linarith
      exact (lt_div_iff₀ (div_pos hT hKpos)).1 hlt
    · have hle : (j : ℝ) * τ / (T / K) ≤ (q_idx : ℝ) := Nat.le_ceil _
      have h2 : ((m + 1 : ℕ) : ℝ) = (q_idx : ℝ) := by exact_mod_cast (by omega : m + 1 = q_idx)
      rw [h2]
      exact (div_le_iff₀ (div_pos hT hKpos)).1 hle
  -- Set of nonempty bins.
  set active := (Finset.range K).filter (fun m => (bin m).Nonempty)
  have hsum_split : ∑ j ∈ visits, dist (πY (U (j - 1))) (πY (U j)) ≤
      ∑ m ∈ active, ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov
      (fun j _ _ => dist_nonneg (x := πY (U (j - 1))) (y := πY (U j)))
    have h2 : ∑ j ∈ (Finset.range K).biUnion bin, dist (πY (U (j - 1))) (πY (U j)) ≤
        ∑ m ∈ Finset.range K, ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) := by
      have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) bin := by
        intro m₁ _ m₂ _ hne
        change Disjoint (bin m₁) (bin m₂)
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        have h1 := (Finset.mem_filter.1 hj₁).2
        have h2 := (Finset.mem_filter.1 hj₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
          have hmul := mul_le_mul_of_nonneg_right this (div_pos hT hKpos).le
          linarith
        · have : ((m₂ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hgt
          have hmul := mul_le_mul_of_nonneg_right this (div_pos hT hKpos).le
          linarith
      rw [Finset.sum_biUnion hdisj]
    have h3 : ∑ m ∈ Finset.range K, ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) =
        ∑ m ∈ active, ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
      have hempty : ¬ (bin m).Nonempty := by
        intro hne; exact hnot (Finset.mem_filter.2 ⟨hm, hne⟩)
      rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sum_empty]
    exact h1.trans (h2.trans h3.le)
  -- Define `p m` and `q m` as the first and last visits in each active bin.
  let p : ℕ → ℕ := fun m => if hne : (bin m).Nonempty then (bin m).min' hne else 1
  let q : ℕ → ℕ := fun m => if hne : (bin m).Nonempty then (bin m).max' hne else 1
  set v : ℕ → ℝ := fun j => dseq U j / τ
  set u : ℕ → ℝ := fun j => (1 - ℓ * τ) ^ j * v j
  have hpq_props : ∀ m ∈ active,
      1 ≤ p m ∧ p m ≤ q m ∧ q m ≤ N ∧
      dist (πY (U (p m))) O ≤ r ∧ dist (πY (U (q m))) O ≤ r ∧
      ((q m - p m : ℕ) : ℝ) * τ ≤ T / K := by
    intro m hm
    have hne : (bin m).Nonempty := (Finset.mem_filter.1 hm).2
    have hpm : p m = (bin m).min' hne := dite_eq_left hne
    have hqm : q m = (bin m).max' hne := dite_eq_left hne
    have hp_bin : p m ∈ bin m := hpm ▸ Finset.min'_mem _ hne
    have hq_bin : q m ∈ bin m := hqm ▸ Finset.max'_mem _ hne
    have hp_vis := (Finset.mem_filter.1 hp_bin).1
    have hq_vis := (Finset.mem_filter.1 hq_bin).1
    have hp_time := (Finset.mem_filter.1 hp_bin).2
    have hq_time := (Finset.mem_filter.1 hq_bin).2
    have hp_le_q : p m ≤ q m := by rw [hpm, hqm]; exact Finset.min'_le _ _ (Finset.max'_mem _ hne)
    refine ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hp_vis).1).1, hp_le_q,
      (Finset.mem_Icc.1 (Finset.mem_filter.1 hq_vis).1).2,
      (Finset.mem_filter.1 hp_vis).2, (Finset.mem_filter.1 hq_vis).2, ?_⟩
    rw [Nat.cast_sub hp_le_q, sub_mul]
    have e : ((m + 1 : ℕ) : ℝ) * (T / K) - (m : ℝ) * (T / K) = T / K := by push_cast; ring
    linarith
  have hpq_ord : ∀ m₁ ∈ active, ∀ m₂ ∈ active, m₁ < m₂ → q m₁ ≤ p m₂ := by
    intro m₁ hm₁ m₂ hm₂ hlt
    have hne₁ : (bin m₁).Nonempty := (Finset.mem_filter.1 hm₁).2
    have hne₂ : (bin m₂).Nonempty := (Finset.mem_filter.1 hm₂).2
    have hq₁_time := (Finset.mem_filter.1 (show q m₁ ∈ bin m₁ by
      simp only [q, dite_eq_left hne₁]; exact Finset.max'_mem _ hne₁)).2
    have hp₂_time := (Finset.mem_filter.1 (show p m₂ ∈ bin m₂ by
      simp only [p, dite_eq_left hne₂]; exact Finset.min'_mem _ hne₂)).2
    have h1 : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    have h2 : ((m₁ + 1 : ℕ) : ℝ) * (T / K) ≤ (m₂ : ℝ) * (T / K) :=
      mul_le_mul_of_nonneg_right h1 (div_pos hT hKpos).le
    have h3 : (q m₁ : ℝ) * τ < (p m₂ : ℝ) * τ := by linarith
    have h4 : (q m₁ : ℝ) < (p m₂ : ℝ) := lt_of_mul_lt_mul_right h3 hτ.le
    exact_mod_cast h4.le
  -- Bound each active bin.
  have hbin_le : ∀ m ∈ active,
      ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) ≤
        (2 * r + M * τ) +
          (T / K) * Real.exp (2 * ℓ * T) * Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) +
          M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) *
            Real.sqrt (T / K) * (((q m - p m : ℕ) : ℝ) * τ) := by
    intro m hm
    have hne : (bin m).Nonempty := (Finset.mem_filter.1 hm).2
    have hpm : p m = (bin m).min' hne := dite_eq_left hne
    have hqm : q m = (bin m).max' hne := dite_eq_left hne
    obtain ⟨hp1, hpq, hqN, hpO, hqO, hDm_le⟩ := hpq_props m hm
    -- Split `bin m` into `{p m}` and the rest (subset of `Ioc (p m) (q m)`).
    have hsub : bin m ⊆ insert (p m) (Finset.Ioc (p m) (q m)) := by
      intro j hj
      have hge : p m ≤ j := hpm ▸ Finset.min'_le _ _ hj
      have hle : j ≤ q m := hqm ▸ Finset.le_max' _ _ hj
      rcases hge.eq_or_lt with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ioc.2 ⟨hlt, hle⟩)
    have hfirst : dist (πY (U (p m - 1))) (πY (U (p m))) ≤ M * τ := by
      have hpr := hprod (U (p m - 1)) (U (p m))
      have hd_eq : dseq U (p m) = dist (U (p m - 1)) (U (p m)) := by
        obtain ⟨k, hk⟩ : ∃ k, p m = k + 1 := ⟨p m - 1, by omega⟩
        rw [hk]; simp [dseq_succ]
      have hY_le : dist (πY (U (p m - 1))) (πY (U (p m))) ≤ dseq U (p m) := by
        rw [hd_eq]
        refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
        rw [hpr]; linarith [sq_nonneg (dist (πZ (U (p m - 1))) (πZ (U (p m))))]
      have hsp := hS.speed_le_M hNT hp1 (hpq.trans hqN)
      exact hY_le.trans ((div_le_iff₀ hτ).1 hsp)
    have hsum_ins : ∑ j ∈ bin m, dist (πY (U (j - 1))) (πY (U j)) ≤
        dist (πY (U (p m - 1))) (πY (U (p m))) +
          ∑ j ∈ Finset.Ioc (p m) (q m), dist (πY (U (j - 1))) (πY (U j)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => dist_nonneg (x := πY (U (j - 1))) (y := πY (U j)))
      rwa [Finset.sum_insert (by simp)] at h1
    rcases hpq.eq_or_lt with heq | hlt
    · rw [← heq, Finset.Ioc_self, Finset.sum_empty, add_zero] at hsum_ins
      have hterm2 : 0 ≤ (T / K) * Real.exp (2 * ℓ * T) * Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) := by
        positivity
      have hterm3 : 0 ≤ M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) *
          Real.sqrt (T / K) * (((q m - p m : ℕ) : ℝ) * τ) := by positivity
      linarith
    · have hint := product_interval_bound πY πZ hprod hS hNT hr hp1 hlt hqN hpO hqO
      set Dm : ℝ := ((q m - p m : ℕ) : ℝ) * τ
      have hDm0 : 0 ≤ Dm := by positivity
      have hpow32 : Dm ^ ((3 : ℝ) / 2) ≤ Real.sqrt (T / K) * Dm := by
        have h1 : Dm ^ ((3 : ℝ) / 2) = Real.sqrt Dm * Dm := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hDm0 (by norm_num)]
          congr 1; norm_num
        rw [h1]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hDm_le) hDm0
      have h2 : Dm * Real.exp (2 * ℓ * T) * Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) ≤
          (T / K) * Real.exp (2 * ℓ * T) * Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) := by
        have : 0 ≤ Real.exp (2 * ℓ * T) * Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) := by positivity
        nlinarith
      have h3 : M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * Dm ^ ((3 : ℝ) / 2) ≤
          M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * Real.sqrt (T / K) * Dm := by
        rw [mul_assoc (M * Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left hpow32 (by positivity)
      linarith
  -- Sum over `active`.
  have hcard : (active.card : ℝ) ≤ (K : ℝ) := by
    have hle : active.card ≤ (Finset.range K).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at hle
    exact_mod_cast hle
  have hsum_active := Finset.sum_le_sum hbin_le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum_active
  -- Term 1: `active.card * (2 r + M τ) ≤ K * (2 r + M τ)`.
  have hT1 : (active.card : ℝ) * (2 * r + M * τ) ≤ (K : ℝ) * (2 * r + M * τ) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  -- Term 2: Cauchy–Schwarz on `∑ √(u(p m)² - u(q m)²)`.
  have hu_sq_nn : ∀ j, 0 ≤ u j ^ 2 := fun _ => sq_nonneg _
  have hu_sq_anti : ∀ {i j}, 1 ≤ i → i ≤ j → j ≤ N → u j ^ 2 ≤ u i ^ 2 := by
    intro i j hi hij hjN
    have h1 := hS.damped_anti hi hij hjN
    have hnn : 0 ≤ u j := mul_nonneg (pow_nonneg (by linarith [hS.half_le]) j)
      (div_nonneg dist_nonneg hτ.le)
    exact pow_le_pow_left₀ hnn h1 2
  have hdrop_sum : ∑ m ∈ active, (u (p m) ^ 2 - u (q m) ^ 2) ≤ L ^ 2 := by
    have h1 := sum_ordered_drops_le hu_sq_nn hu_sq_anti active p q
      (fun m hm => let ⟨a, b, c, _⟩ := hpq_props m hm; ⟨a, b, c⟩) hpq_ord
    by_cases hN1 : 1 ≤ N
    · have hu1 : u 1 ≤ L := hS.damped_le_slope le_rfl hN1
      have hu1_nn : 0 ≤ u 1 := mul_nonneg (pow_nonneg (by linarith [hS.half_le]) 1)
        (div_nonneg dist_nonneg hτ.le)
      exact h1.trans (pow_le_pow_left₀ hu1_nn hu1 2)
    · have hact_empty : active = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have := (hpq_props m hm).1
        have := (hpq_props m hm).2.1
        have := (hpq_props m hm).2.2.1
        omega
      rw [hact_empty, Finset.sum_empty]
      positivity
  have hcs_u : ∑ m ∈ active, Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) ≤ Real.sqrt K * L := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq active (fun _ => (1 : ℝ))
      (fun m => Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsq_eq : ∑ m ∈ active, Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) ^ 2 =
        ∑ m ∈ active, (u (p m) ^ 2 - u (q m) ^ 2) := by
      refine Finset.sum_congr rfl fun m hm => Real.sq_sqrt ?_
      have ⟨hp1, hpq, hqN, _⟩ := hpq_props m hm
      exact sub_nonneg.2 (hu_sq_anti hp1 hpq hqN)
    rw [hsq_eq] at hcs
    have hsq_le : (∑ m ∈ active, Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2)) ^ 2 ≤
        (Real.sqrt K * L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKpos.le]
      exact hcs.trans (mul_le_mul hcard hdrop_sum
        (Finset.sum_nonneg fun m hm => by
          have ⟨hp1, hpq, hqN, _⟩ := hpq_props m hm
          exact sub_nonneg.2 (hu_sq_anti hp1 hpq hqN)) hKpos.le)
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
      (by positivity) two_ne_zero).1 hsq_le
  have hT2 : (T / K) * Real.exp (2 * ℓ * T) *
      ∑ m ∈ active, Real.sqrt (u (p m) ^ 2 - u (q m) ^ 2) ≤
      Real.exp (2 * ℓ * T) * T * L / Real.sqrt K := by
    have h1 := mul_le_mul_of_nonneg_left hcs_u (by positivity : 0 ≤ (T / K) * Real.exp (2 * ℓ * T))
    have e : (T / K) * Real.exp (2 * ℓ * T) * (Real.sqrt K * L) =
        Real.exp (2 * ℓ * T) * T * L / Real.sqrt K := by
      have hne : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hKpos).ne'
      field_simp
      rw [Real.sq_sqrt hKpos.le]
    linarith
  -- Term 3: total duration `∑ D_m ≤ T`.
  have hdur_sum : ∑ m ∈ active, ((q m - p m : ℕ) : ℝ) * τ ≤ T := by
    rw [← Finset.sum_mul]
    have h1 := sum_ordered_sub_le active p q
      (fun m hm => let ⟨_, b, c, _⟩ := hpq_props m hm; ⟨b, c⟩) hpq_ord
    exact (mul_le_mul_of_nonneg_right h1 hτ.le).trans hNT
  have hT3 : M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * Real.sqrt (T / K) *
      ∑ m ∈ active, ((q m - p m : ℕ) : ℝ) * τ ≤
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2) / Real.sqrt K := by
    have h1 := mul_le_mul_of_nonneg_left hdur_sum
      (by positivity : 0 ≤ M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * Real.sqrt (T / K))
    have e : Real.sqrt (T / K) * T = T ^ ((3 : ℝ) / 2) / Real.sqrt K := by
      rw [Real.sqrt_div hT.le, div_mul_eq_mul_div, Real.sqrt_eq_rpow,
        ← Real.rpow_add_one' hT.le (by norm_num)]
      congr 2; norm_num
    have e2 : M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * Real.sqrt (T / K) * T =
        M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2) / Real.sqrt K := by
      rw [mul_assoc (M * Real.sqrt _), e, mul_div_assoc]
    linarith
  have hBsplit : B / Real.sqrt K =
      Real.exp (2 * ℓ * T) * T * L / Real.sqrt K +
        M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2) / Real.sqrt K := by
    dsimp only [B]; ring
  linarith

/-! ### Section 4: Public product length-budget theorems (`l:rate-length` (ii)) -/

/-- **Lemma `l:rate-length` (ii) (unabsorbed explicit form)**: for any square-sum product `X` of
`Y` and `Z`, any `r > 0`, and any exact scheme `U 0, …, U N` with `0 < τ`, `ℓ τ ≤ 1/2`, `N τ ≤ T`
(no `τ ≤ 1` cutoff, no `r_max` needed),
`∑_{1 ≤ j ≤ N, d_Y(π_Y(U j), O) ≤ r} d_Y(π_Y(U(j-1)), π_Y(U j))`
is at most `2 (2r + Mτ) + 2 B^{2/3} (2r + Mτ)^{1/3}`. -/
theorem l_rate_length_product_unabsorbed {φ : X → EReal} {ℓ τ T r : ℝ} {N : ℕ} {U : ℕ → X}
    (πY : X → Y) (πZ : X → Z)
    (hprod : ∀ x x' : X, dist x x' ^ 2 = dist (πY x) (πY x') ^ 2 + dist (πZ x) (πZ x') ^ 2)
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hτ : 0 < τ)
    (hsmall : ℓ * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤)
    (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (O : Y) (hr : 0 < r) :
    let L := slopeR φ (U 0)
    let M := Real.exp (2 * ℓ * T) * L
    let B := Real.exp (2 * ℓ * T) * T * L +
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2)
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => dist (πY (U j)) O ≤ r),
        dist (πY (U (j - 1))) (πY (U j)) ≤
      2 * (2 * r + M * τ) + 2 * B ^ ((2 : ℝ) / 3) * (2 * r + M * τ) ^ ((1 : ℝ) / 3) := by
  intro L M B
  have hS : ProdStanding φ ℓ τ N U := ⟨hbot, hℓ, hw, hτ, hsmall, hsch, hfin⟩
  have hL0 : 0 ≤ L := slopeR_nonneg φ (U 0)
  have hM0 : 0 ≤ M := by positivity
  have hB0 : 0 ≤ B := by positivity
  set a : ℝ := 2 * r + M * τ
  have ha : 0 < a := by positivity
  set x : ℝ := (B / a) ^ ((2 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg (div_nonneg hB0 ha.le) _
  set K : ℕ := ⌈x⌉₊ + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hKx : x ≤ (K : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_succ ⌈x⌉₊)
  have hKle : (K : ℝ) ≤ x + 2 := by
    have h1 := Nat.ceil_lt_add_one hx0
    have h2 : (K : ℝ) = (⌈x⌉₊ : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    linarith
  have hblk := product_block_bound πY πZ hprod hS hT hNT (O := O) hr.le hK1
  have hxa : x * a = B ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
    dsimp only [x]
    rw [Real.div_rpow hB0 ha.le, div_mul_eq_mul_div, mul_div_assoc,
      show a / a ^ ((2 : ℝ) / 3) = a ^ ((1 : ℝ) / 3) by
        rw [div_eq_iff (Real.rpow_pos_of_pos ha _).ne', ← Real.rpow_add ha]
        norm_num]
  have hterm1 : (K : ℝ) * a ≤ 2 * a + B ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_right hKle ha.le
    linarith
  have hterm2 : B / Real.sqrt K ≤ B ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
    rcases hB0.eq_or_lt with hBzero | hBpos
    · rw [← hBzero, zero_div]; positivity
    · have hxpos : 0 < x := Real.rpow_pos_of_pos (div_pos hBpos ha) _
      have hsqK : Real.sqrt x ≤ Real.sqrt K := Real.sqrt_le_sqrt hKx
      have hsqx : Real.sqrt x = (B / a) ^ ((1 : ℝ) / 3) := by
        dsimp only [x]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hBpos.le ha.le)]
        congr 1; norm_num
      have hdiv_le : B / Real.sqrt K ≤ B / (B / a) ^ ((1 : ℝ) / 3) := by
        rw [← hsqx]
        exact div_le_div_of_nonneg_left hBpos.le (Real.sqrt_pos.2 hxpos) hsqK
      have heq : B / (B / a) ^ ((1 : ℝ) / 3) = B ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) := by
        rw [Real.div_rpow hBpos.le ha.le, div_div_eq_mul_div,
          show B * a ^ ((1 : ℝ) / 3) / B ^ ((1 : ℝ) / 3) =
            (B / B ^ ((1 : ℝ) / 3)) * a ^ ((1 : ℝ) / 3) by ring,
          show B / B ^ ((1 : ℝ) / 3) = B ^ ((2 : ℝ) / 3) by
            rw [div_eq_iff (Real.rpow_pos_of_pos hBpos _).ne', ← Real.rpow_add hBpos]
            norm_num]
      exact hdiv_le.trans heq.le
  linarith

/-- **Lemma `l:rate-length` (ii)** (paper `C_{T, ℓ, L, r_max} (r + τ)^{1/3}` form):
for `0 < r ≤ r_max`, the transverse length in the closed tube of radius `r` is bounded by
`C * (r + τ) ^ (1 / 3)` with an explicit constant depending only on `T, ℓ, L, r_max`. -/
theorem l_rate_length_product {φ : X → EReal} {ℓ τ T r r_max : ℝ} {N : ℕ} {U : ℕ → X}
    (πY : X → Y) (πZ : X → Z)
    (hprod : ∀ x x' : X, dist x x' ^ 2 = dist (πY x) (πY x') ^ 2 + dist (πZ x) (πZ x') ^ 2)
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hτ : 0 < τ)
    (hsmall : ℓ * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤)
    (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (O : Y) (hr : 0 < r) (hrmax : r ≤ r_max) :
    let L := slopeR φ (U 0)
    let M := Real.exp (2 * ℓ * T) * L
    let B := Real.exp (2 * ℓ * T) * T * L +
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2)
    let C := 2 * (max 2 M) * (r_max + T) ^ ((2 : ℝ) / 3) +
      2 * B ^ ((2 : ℝ) / 3) * (max 2 M) ^ ((1 : ℝ) / 3)
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => dist (πY (U j)) O ≤ r),
        dist (πY (U (j - 1))) (πY (U j)) ≤ C * (r + τ) ^ ((1 : ℝ) / 3) := by
  intro L M B C
  have hL0 : 0 ≤ L := slopeR_nonneg φ (U 0)
  have hM0 : 0 ≤ M := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by
    have : 0 ≤ max (2 : ℝ) M := le_trans (by norm_num) (le_max_left 2 M)
    have : 0 ≤ r_max + T := by linarith
    positivity
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp; positivity
  have hτT : τ ≤ T := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
    nlinarith
  have hun := l_rate_length_product_unabsorbed πY πZ hprod hbot hℓ hw hτ hsmall hsch hfin
    hT hNT O hr
  set a : ℝ := 2 * r + M * τ
  set K₀ : ℝ := max 2 M
  have hK₀ : 0 < K₀ := lt_of_lt_of_le (by norm_num) (le_max_left 2 M)
  have ha_le : a ≤ K₀ * (r + τ) := by
    have h1 : 2 ≤ K₀ := le_max_left 2 M
    have h2 : M ≤ K₀ := le_max_right 2 M
    dsimp only [a]; nlinarith
  have ha_pow : a ^ ((1 : ℝ) / 3) ≤ K₀ ^ ((1 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.mul_rpow hK₀.le (by linarith)]
    exact Real.rpow_le_rpow (by positivity) ha_le (by norm_num)
  have hrt_pow : (r + τ) = (r + τ) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hrt23 : (r + τ) ^ ((2 : ℝ) / 3) ≤ (r_max + T) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hterm1 : 2 * a ≤ 2 * K₀ * (r_max + T) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by
    calc 2 * a ≤ 2 * (K₀ * (r + τ)) := by linarith
      _ = 2 * K₀ * ((r + τ) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3)) := by rw [← hrt_pow]; ring
      _ ≤ 2 * K₀ * ((r_max + T) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrt23 (Real.rpow_nonneg (by linarith) _)) (by positivity)
      _ = 2 * K₀ * (r_max + T) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by ring
  have hterm2 : 2 * B ^ ((2 : ℝ) / 3) * a ^ ((1 : ℝ) / 3) ≤
      2 * B ^ ((2 : ℝ) / 3) * K₀ ^ ((1 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by
    rw [mul_assoc (2 * B ^ ((2 : ℝ) / 3))]
    exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
  have hCeq : C * (r + τ) ^ ((1 : ℝ) / 3) =
      2 * K₀ * (r_max + T) ^ ((2 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) +
        2 * B ^ ((2 : ℝ) / 3) * K₀ ^ ((1 : ℝ) / 3) * (r + τ) ^ ((1 : ℝ) / 3) := by
    dsimp only [C, K₀]; ring
  linarith

end ProductUpper

section WithLpSpec

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

/-- The square-sum distance identity on `WithLp 2 (Y × Z)`. -/
theorem withLp2_prod_dist_sq (x x' : WithLp 2 (Y × Z)) :
    dist x x' ^ 2 = dist x.fst x'.fst ^ 2 + dist x.snd x'.snd ^ 2 := by
  have h := WithLp.prod_dist_eq_add (p := (2 : ENNReal)) (by norm_num) x x'
  rw [h]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- **Lemma `l:rate-length` (ii)** specialized to `WithLp 2 (Y × Z)`. -/
theorem l_rate_length_withLp {φ : WithLp 2 (Y × Z) → EReal} {ℓ τ T r r_max : ℝ} {N : ℕ}
    {U : ℕ → WithLp 2 (Y × Z)}
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hτ : 0 < τ)
    (hsmall : ℓ * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤)
    (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (O : Y) (hr : 0 < r) (hrmax : r ≤ r_max) :
    let L := slopeR φ (U 0)
    let M := Real.exp (2 * ℓ * T) * L
    let B := Real.exp (2 * ℓ * T) * T * L +
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2)
    let C := 2 * (max 2 M) * (r_max + T) ^ ((2 : ℝ) / 3) +
      2 * B ^ ((2 : ℝ) / 3) * (max 2 M) ^ ((1 : ℝ) / 3)
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => dist (U j).fst O ≤ r),
        dist (U (j - 1)).fst (U j).fst ≤ C * (r + τ) ^ ((1 : ℝ) / 3) :=
  l_rate_length_product (fun p : WithLp 2 (Y × Z) => p.fst) (fun p => p.snd)
    withLp2_prod_dist_sq hbot hℓ hw hτ hsmall hsch hfin hT hNT O hr hrmax

/-- `EStanding` specialization of `l_rate_length_withLp`. -/
theorem l_rate_length_withLp_of_eStanding {φ : WithLp 2 (Y × Z) → EReal} {ℓ τ T r r_max : ℝ}
    {N : ℕ} {U : ℕ → WithLp 2 (Y × Z)} (hS : EStanding φ ℓ τ N U) (hT : 0 < T)
    (hNT : (N : ℝ) * τ ≤ T) (O : Y) (hr : 0 < r) (hrmax : r ≤ r_max) :
    let L := slopeR φ (U 0)
    let M := Real.exp (2 * ℓ * T) * L
    let B := Real.exp (2 * ℓ * T) * T * L +
      M * Real.sqrt ((8 * Real.exp (8 * ℓ * T) + 4) * ℓ) * T ^ ((3 : ℝ) / 2)
    let C := 2 * (max 2 M) * (r_max + T) ^ ((2 : ℝ) / 3) +
      2 * B ^ ((2 : ℝ) / 3) * (max 2 M) ^ ((1 : ℝ) / 3)
    ∑ j ∈ (Finset.Icc 1 N).filter (fun j => dist (U j).fst O ≤ r),
        dist (U (j - 1)).fst (U j).fst ≤ C * (r + τ) ^ ((1 : ℝ) / 3) :=
  l_rate_length_withLp hS.neverBot hS.ell_nonneg hS.weak hS.tau_pos hS.small hS.scheme
    hS.slope_fin hT hNT O hr hrmax

end WithLpSpec

/-! ### Section 5: Sharpness of the `1/3` exponent on `ℝ × ℝ` -/

section Sharpness

@[simp] private lemma toLp_fst (a b : ℝ) : (WithLp.toLp 2 (a, b)).fst = a := rfl
@[simp] private lemma toLp_snd (a b : ℝ) : (WithLp.toLp 2 (a, b)).snd = b := rfl

private noncomputable def sharpA (n : ℕ) : ℝ := 1 / (4 * Real.sqrt n)

private noncomputable def sharpB (n i : ℕ) : ℝ :=
  Real.sqrt (4 - sharpA n ^ 2) - 4 * (i : ℝ) * sharpA n ^ 2

private noncomputable def sharpVx (n i : ℕ) : ℝ := (-1 : ℝ) ^ i * sharpA n

/-- Vertex coordinates `(x_k, z_k)` after `k` legs of duration `1/n` starting at `(0, 0)`. -/
private noncomputable def sharpVertX (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, sharpVx n i / n

private noncomputable def sharpVertZ (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, sharpB n i / n

/-- Polygonal trajectory `P(t) = (P_x(t), P_z(t))` on `[0, 1]` with `n` legs of duration `1/n`. -/
private noncomputable def sharpPath (n : ℕ) (t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  let k : ℕ := min (n - 1) ⌊t * n⌋₊
  let s : ℝ := t - (k : ℝ) / n
  WithLp.toLp 2 (sharpVertX n k + s * sharpVx n k, sharpVertZ n k + s * sharpB n k)

/-- Constant offset `c_i` of the `i`-th affine function `A_i(x, z) = c_i - (Vx_i x + B_i z)`,
chosen recursively so `A_{i+1}(P((i+1)/n)) = A_i(P((i+1)/n))`. -/
private noncomputable def sharpOffset (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
      sharpOffset n i +
        (sharpVx n (i + 1) - sharpVx n i) * sharpVertX n (i + 1) +
        (sharpB n (i + 1) - sharpB n i) * sharpVertZ n (i + 1)

private noncomputable def sharpAff (n i : ℕ) (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  sharpOffset n i - (sharpVx n i * p.fst + sharpB n i * p.snd)

/-- Extensionality for `WithLp 2 (ℝ × ℝ)`. -/
private theorem withLp2_ext {p q : WithLp 2 (ℝ × ℝ)} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 h2

/-- The real-valued finite convex energy `max_{0 ≤ i < n} A_i` on `WithLp 2 (ℝ × ℝ)`. -/
private noncomputable def sharpEnergyR (n : ℕ) (hn : 0 < n) (p : WithLp 2 (ℝ × ℝ)) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => sharpAff n i p)

/-- The `EReal`-valued finite convex energy `φ_n = max_{0 ≤ i < n} A_i` on `WithLp 2 (ℝ × ℝ)`. -/
private noncomputable def sharpEnergy (n : ℕ) (hn : 0 < n) (p : WithLp 2 (ℝ × ℝ)) : EReal :=
  (sharpEnergyR n hn p : EReal)

private theorem sharpA_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sharpA n := by
  unfold sharpA
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

private theorem sharpA_sq {n : ℕ} : sharpA n ^ 2 = 1 / (16 * (n : ℝ)) := by
  unfold sharpA
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn0]
  ring

private theorem sharpB_gt_one {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : 1 < sharpB n i := by
  unfold sharpB
  have ha2 : sharpA n ^ 2 = 1 / (16 * (n : ℝ)) := sharpA_sq
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha_le : sharpA n ^ 2 ≤ 1 / 32 := by
    rw [ha2, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsq : 3 / 2 < Real.sqrt (4 - sharpA n ^ 2) := by
    have : (3 / 2 : ℝ) ^ 2 < 4 - sharpA n ^ 2 := by linarith
    calc (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (4 - sharpA n ^ 2) := Real.sqrt_lt_sqrt (by positivity) this
  have hi_le : 4 * (i : ℝ) * sharpA n ^ 2 < 1 / 4 := by
    rw [ha2]
    have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast hi
    have hnpos : (0 : ℝ) < n := by linarith
    have : 4 * (i : ℝ) * (1 / (16 * (n : ℝ))) = (i : ℝ) / (4 * (n : ℝ)) := by ring
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  linarith

private theorem sharpVertX_eq {n k : ℕ} :
    sharpVertX n k = if Even k then 0 else sharpA n / n := by
  induction k with
  | zero => simp [sharpVertX]
  | succ k ih =>
    unfold sharpVertX at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold sharpVx
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [ite_eq_left hk, ite_eq_right hk1, hk.neg_one_pow, one_mul, zero_add]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      have hodd : Odd k := Nat.not_even_iff_odd.1 hk
      rw [ite_eq_right hk, ite_eq_left hk1, hodd.neg_one_pow]
      ring

private theorem sharpVertX_bounds {n k : ℕ} (hn : 2 ≤ n) :
    0 ≤ sharpVertX n k ∧ sharpVertX n k ≤ sharpA n / n := by
  rw [sharpVertX_eq]
  have ha := (sharpA_pos hn).le
  have hnpos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs
  · exact ⟨le_rfl, div_nonneg ha hnpos⟩
  · exact ⟨div_nonneg ha hnpos, le_rfl⟩

private theorem sharpAff_diff_step {n i k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    0 < (sharpVx n i - sharpVx n (i + 1)) * sharpVx n k +
      (sharpB n i - sharpB n (i + 1)) * sharpB n k := by
  have hVx : sharpVx n i - sharpVx n (i + 1) = 2 * (-1 : ℝ) ^ i * sharpA n := by
    unfold sharpVx; rw [pow_succ]; ring
  have hB : sharpB n i - sharpB n (i + 1) = 4 * sharpA n ^ 2 := by
    unfold sharpB; push_cast; ring
  rw [hVx, hB]
  unfold sharpVx
  have hprod : 2 * (-1 : ℝ) ^ i * sharpA n * ((-1 : ℝ) ^ k * sharpA n) =
      2 * (-1 : ℝ) ^ (i + k) * sharpA n ^ 2 := by rw [pow_add]; ring
  rw [hprod]
  have hpm : -1 ≤ (-1 : ℝ) ^ (i + k) := by
    rcases Nat.even_or_odd (i + k) with h | h
    · rw [h.neg_one_pow]; norm_num
    · rw [h.neg_one_pow]
  have ha2 : 0 < sharpA n ^ 2 := pow_pos (sharpA_pos hn) 2
  have hbk := sharpB_gt_one hn hk
  nlinarith

private theorem sharpPath_leg_coords {n m j : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hj : j ≤ n * m) :
    let τ : ℝ := 1 / ((n * m : ℕ) : ℝ)
    let k : ℕ := min (n - 1) (j / m)
    let s : ℝ := (j : ℝ) * τ - (k : ℝ) / n
    (sharpPath n ((j : ℝ) * τ)).fst = sharpVertX n k + s * sharpVx n k ∧
    (sharpPath n ((j : ℝ) * τ)).snd = sharpVertZ n k + s * sharpB n k ∧
    0 ≤ s ∧ s ≤ 1 / (n : ℝ) := by
  intro τ k s
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmul : (j : ℝ) * τ * (n : ℝ) = (j : ℝ) / (m : ℝ) := by
    dsimp only [τ]; push_cast; field_simp
  have hfloor : ⌊(j : ℝ) * τ * (n : ℝ)⌋₊ = j / m := by
    rw [hmul, Nat.floor_div_eq_div]
  have hk_eq : min (n - 1) ⌊(j : ℝ) * τ * (n : ℝ)⌋₊ = k := by rw [hfloor]
  have hfst : (sharpPath n ((j : ℝ) * τ)).fst = sharpVertX n k + s * sharpVx n k := by
    simp only [sharpPath, hk_eq]; rfl
  have hsnd : (sharpPath n ((j : ℝ) * τ)).snd = sharpVertZ n k + s * sharpB n k := by
    simp only [sharpPath, hk_eq]; rfl
  refine ⟨hfst, hsnd, ?_, ?_⟩
  · have hdiv_le : (k : ℝ) ≤ (j : ℝ) / (m : ℝ) := by
      have h1 : k ≤ j / m := Nat.min_le_right _ _
      have h2 : (j / m : ℕ) * m ≤ j := Nat.div_mul_le_self j m
      have h3 : ((j / m : ℕ) : ℝ) * (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast h2
      exact (by exact_mod_cast h1 : (k : ℝ) ≤ (j / m : ℕ)).trans ((le_div_iff₀ hmpos).2 h3)
    dsimp only [s]
    rw [sub_nonneg, div_le_iff₀ hnpos]
    linarith [hmul]
  · dsimp only [s]
    by_cases hlt : j < n * m
    · have hjm : j / m ≤ n - 1 := by
        have : j / m < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        omega
      have hk_val : k = j / m := Nat.min_eq_right hjm
      have hlt_m : j < (j / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := j) (b := m) (by omega)
        linarith
      have hdiv_lt : (j : ℝ) / (m : ℝ) ≤ (k : ℝ) + 1 := by
        rw [hk_val, div_le_iff₀ hmpos]
        have : (j : ℝ) ≤ (((j / m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hlt_m.le
        push_cast at this; linarith
      rw [sub_le_iff_le_add, ← add_div, ← mul_le_mul_iff_left₀ hnpos, hmul,
        div_mul_cancel₀ _ hnpos.ne']
      linarith
    · have hj_eq : j = n * m := by omega
      have hk_val : k = n - 1 := by
        dsimp only [k]
        rw [hj_eq, Nat.mul_div_cancel n (by omega)]
        exact Nat.min_eq_left (by omega)
      have hjt1 : (j : ℝ) * τ = 1 := by
        dsimp only [τ]; rw [hj_eq]; push_cast; field_simp
      rw [hjt1, hk_val, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp; ring_nf; exact le_rfl

/-- At grid point `j = (k * m + r)` with `0 ≤ r ≤ m`, `sharpPath n (j * τ)` is on leg `k`. -/
private theorem sharpPath_on_leg {n m k r : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hk : k < n)
    (hr : r ≤ m) :
    let τ : ℝ := 1 / ((n * m : ℕ) : ℝ)
    let t : ℝ := ((k * m + r : ℕ) : ℝ) * τ
    let s : ℝ := (r : ℝ) * τ
    (sharpPath n t).fst = sharpVertX n k + s * sharpVx n k ∧
    (sharpPath n t).snd = sharpVertZ n k + s * sharpB n k := by
  intro τ t s
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle : k * m + r ≤ n * m := by nlinarith
  have hcoords := sharpPath_leg_coords hn hm hle
  dsimp only at hcoords
  rcases hr.eq_or_lt with hrm | hrlt
  · -- At the right endpoint `r = m`, `k * m + m = (k + 1) * m`.
    have hdiv : (k * m + r) / m = k + 1 := by
      rw [hrm, show k * m + m = (k + 1) * m by ring, Nat.mul_div_cancel _ (by omega)]
    by_cases hk1 : k + 1 < n
    · have hmin : min (n - 1) ((k * m + r) / m) = k + 1 := by rw [hdiv]; omega
      have hs0 : ((k * m + r : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)) - ((k + 1 : ℕ) : ℝ) / n = 0 := by
        rw [hrm]; push_cast; field_simp; ring
      have hst : s = 1 / (n : ℝ) := by dsimp only [s, τ]; rw [hrm]; push_cast; field_simp
      rw [hmin, hs0, zero_mul, add_zero, zero_mul, add_zero] at hcoords
      change (sharpPath n (((k * m + r : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).fst = _ ∧
        (sharpPath n (((k * m + r : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).snd = _
      rw [hcoords.1, hcoords.2.1, hst]
      unfold sharpVertX sharpVertZ
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      constructor <;> ring
    · have hk_last : k = n - 1 := by omega
      have hmin : min (n - 1) ((k * m + r) / m) = k := by rw [hdiv]; omega
      have hs_eq : ((k * m + r : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)) - (k : ℝ) / n = s := by
        dsimp only [s, τ]; push_cast; field_simp; ring
      rw [hmin, hs_eq] at hcoords
      exact ⟨hcoords.1, hcoords.2.1⟩
  · have hdiv : (k * m + r) / m = k := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hrlt, zero_add]
    have hmin : min (n - 1) ((k * m + r) / m) = k := by rw [hdiv]; omega
    have hs_eq : ((k * m + r : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)) - (k : ℝ) / n = s := by
      dsimp only [s, τ]; push_cast; field_simp; ring
    rw [hmin, hs_eq] at hcoords
    exact ⟨hcoords.1, hcoords.2.1⟩

/-- Value of `A_{i+1} - A_i` at a point on leg `k` with local parameter `s ∈ [0, 1/n]`. -/
private theorem sharpAff_diff_at_vert {n i k : ℕ} (hn : 2 ≤ n) (hi : i + 1 < n) (hk : k ≤ n) :
    let p_k : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (sharpVertX n k, sharpVertZ n k)
    (k ≤ i + 1 → sharpAff n (i + 1) p_k ≤ sharpAff n i p_k) ∧
    (k < i + 1 → sharpAff n (i + 1) p_k < sharpAff n i p_k) ∧
    (i + 1 ≤ k → sharpAff n i p_k ≤ sharpAff n (i + 1) p_k) := by
  intro p_k
  -- Express `A_{i+1}(p_k) - A_i(p_k)` as a signed sum of positive step increments.
  have hdiff_eq : ∀ q : ℕ, sharpAff n (i + 1) (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q)) -
      sharpAff n i (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q)) =
      (sharpVx n i - sharpVx n (i + 1)) * (sharpVertX n q - sharpVertX n (i + 1)) +
      (sharpB n i - sharpB n (i + 1)) * (sharpVertZ n q - sharpVertZ n (i + 1)) := by
    intro q
    simp only [sharpAff, toLp_fst, toLp_snd]
    rw [sharpOffset]
    ring
  have hinc : ∀ q < n,
      (sharpAff n (i + 1) (WithLp.toLp 2 (sharpVertX n (q + 1), sharpVertZ n (q + 1))) -
        sharpAff n i (WithLp.toLp 2 (sharpVertX n (q + 1), sharpVertZ n (q + 1)))) -
      (sharpAff n (i + 1) (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q)) -
        sharpAff n i (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q))) > 0 := by
    intro q hq
    rw [hdiff_eq (q + 1), hdiff_eq q]
    have hX : sharpVertX n (q + 1) - sharpVertX n q = sharpVx n q / n := by
      unfold sharpVertX; rw [Finset.sum_range_succ]; ring
    have hZ : sharpVertZ n (q + 1) - sharpVertZ n q = sharpB n q / n := by
      unfold sharpVertZ; rw [Finset.sum_range_succ]; ring
    have hstep_pos := sharpAff_diff_step (i := i) hn hq
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcomb :
        ((sharpVx n i - sharpVx n (i + 1)) * (sharpVertX n (q + 1) - sharpVertX n (i + 1)) +
        (sharpB n i - sharpB n (i + 1)) * (sharpVertZ n (q + 1) - sharpVertZ n (i + 1))) -
        ((sharpVx n i - sharpVx n (i + 1)) * (sharpVertX n q - sharpVertX n (i + 1)) +
        (sharpB n i - sharpB n (i + 1)) * (sharpVertZ n q - sharpVertZ n (i + 1))) =
        ((sharpVx n i - sharpVx n (i + 1)) * (sharpVertX n (q + 1) - sharpVertX n q) +
          (sharpB n i - sharpB n (i + 1)) * (sharpVertZ n (q + 1) - sharpVertZ n q)) := by ring
    rw [hcomb, hX, hZ, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_pos hstep_pos hnpos
  have hzero : sharpAff n (i + 1) (WithLp.toLp 2 (sharpVertX n (i + 1), sharpVertZ n (i + 1))) -
      sharpAff n i (WithLp.toLp 2 (sharpVertX n (i + 1), sharpVertZ n (i + 1))) = 0 := by
    rw [hdiff_eq]; ring
  set g : ℕ → ℝ := fun q =>
    sharpAff n (i + 1) (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q)) -
    sharpAff n i (WithLp.toLp 2 (sharpVertX n q, sharpVertZ n q))
  have hstrict : ∀ a b : ℕ, a < b → b ≤ n → g a < g b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => linarith [hinc a (by omega)]
    | succ q haq ih => linarith [ih (by omega), hinc q (by omega)]
  refine ⟨fun hle => ?_, fun hlt => ?_, fun hge => ?_⟩
  · rcases hle.eq_or_lt with rfl | hlt
    · linarith [hzero]
    · linarith [hstrict k (i + 1) hlt hi.le, hzero]
  · linarith [hstrict k (i + 1) hlt hi.le, hzero]
  · rcases hge.eq_or_lt with rfl | hlt
    · linarith [hzero]
    · linarith [hstrict (i + 1) k hlt hk, hzero]

/-- On leg `k` (`s ∈ [0, 1/n]`), the `k`-th affine function `A_k` is active (maximal among all
`A_i`, `i < n`). -/
private theorem sharpAff_active_on_leg {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / (n : ℝ)) :
    let p : WithLp 2 (ℝ × ℝ) :=
      WithLp.toLp 2 (sharpVertX n k + s * sharpVx n k, sharpVertZ n k + s * sharpB n k)
    ∀ i : Fin n, sharpAff n i p ≤ sharpAff n k p := by
  intro p i
  have hlin : ∀ j : ℕ, j + 1 < n →
      sharpAff n (j + 1) p - sharpAff n j p =
        (sharpAff n (j + 1) (WithLp.toLp 2 (sharpVertX n k, sharpVertZ n k)) -
          sharpAff n j (WithLp.toLp 2 (sharpVertX n k, sharpVertZ n k))) +
        s * ((sharpVx n j - sharpVx n (j + 1)) * sharpVx n k +
          (sharpB n j - sharpB n (j + 1)) * sharpB n k) := by
    intro j _; simp only [sharpAff, p, toLp_fst, toLp_snd]; ring
  have hlin_right : ∀ j : ℕ, j + 1 < n →
      sharpAff n (j + 1) p - sharpAff n j p =
        (sharpAff n (j + 1) (WithLp.toLp 2 (sharpVertX n (k + 1), sharpVertZ n (k + 1))) -
          sharpAff n j (WithLp.toLp 2 (sharpVertX n (k + 1), sharpVertZ n (k + 1)))) -
        (1 / (n : ℝ) - s) * ((sharpVx n j - sharpVx n (j + 1)) * sharpVx n k +
          (sharpB n j - sharpB n (j + 1)) * sharpB n k) := by
    intro j _
    have hX : sharpVertX n (k + 1) = sharpVertX n k + (1 / (n : ℝ)) * sharpVx n k := by
      unfold sharpVertX; rw [Finset.sum_range_succ]; ring
    have hZ : sharpVertZ n (k + 1) = sharpVertZ n k + (1 / (n : ℝ)) * sharpB n k := by
      unfold sharpVertZ; rw [Finset.sum_range_succ]; ring
    simp only [sharpAff, p, toLp_fst, toLp_snd, hX, hZ]; ring
  -- Direct induction on `i.1` splitting `i.1 ≤ k` vs `k ≤ i.1`.
  rcases le_total i.1 k with hik | hki
  · -- `i.1 ≤ k`: step from `i.1` up to `k` using `A_j(p) ≤ A_{j+1}(p)` for `j < k`.
    have hstep_up : ∀ j : ℕ, j < k → sharpAff n j p ≤ sharpAff n (j + 1) p := by
      intro j hj
      have h1 := hlin j (by omega)
      have h2 := (sharpAff_diff_at_vert (i := j) (k := k) hn (by omega) hk.le).2.2 (by omega)
      have h3 := sharpAff_diff_step (i := j) hn hk
      nlinarith
    have hall : ∀ d : ℕ, i.1 + d ≤ k → sharpAff n i.1 p ≤ sharpAff n (i.1 + d) p := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep_up (i.1 + d) (by omega))
    simpa [Nat.add_sub_of_le hik] using hall (k - i.1) (by omega)
  · -- `k ≤ i.1`: step from `i.1` down to `k` using `A_{j+1}(p) ≤ A_j(p)` for `k ≤ j < n - 1`.
    have hstep_dn : ∀ j : ℕ, k ≤ j → j + 1 < n → sharpAff n (j + 1) p ≤ sharpAff n j p := by
      intro j hkj hj1
      have h1 := hlin_right j hj1
      have h2 := (sharpAff_diff_at_vert (i := j) (k := k + 1) hn hj1 (by omega)).1 (by omega)
      have h3 := sharpAff_diff_step (i := j) hn hk
      nlinarith
    have hall : ∀ d : ℕ, k + d < n → sharpAff n (k + d) p ≤ sharpAff n k p := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hstep_dn (k + d) (by omega) hd).trans (ih (by omega))
    simpa [Nat.add_sub_of_le hki] using hall (i.1 - k) (by omega)

/-- On `WithLp 2 (ℝ × ℝ)`, `sharpEnergy n hn` is `0`-convex in the sense of `MSConvex`. -/
private theorem sharpEnergy_msConvex {n : ℕ} (hn : 0 < n) : MSConvex (sharpEnergy n hn) 0 := by
  intro x _ y _
  let γ : ℝ → WithLp 2 (ℝ × ℝ) := fun s =>
    WithLp.toLp 2 ((1 - s) * x.fst + s * y.fst, (1 - s) * x.snd + s * y.snd)
  have hγ0 : γ 0 = x := withLp2_ext (by simp [γ]) (by simp [γ])
  have hγ1 : γ 1 = y := withLp2_ext (by simp [γ]) (by simp [γ])
  have hγ : IsGeodesicBetween γ x y := by
    refine ⟨⟨fun s _ t _ => ?_⟩, hγ0, hγ1⟩
    rw [hγ0, hγ1]
    have hsq : dist (γ s) (γ t) ^ 2 = (|t - s| * dist x y) ^ 2 := by
      rw [withLp2_prod_dist_sq, mul_pow, sq_abs, withLp2_prod_dist_sq]
      simp only [γ, toLp_fst, toLp_snd, Real.dist_eq, sq_abs]
      ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
  refine ⟨γ, hγ, fun _ _ s hs => ?_⟩
  unfold sharpEnergy
  rw [hγ.2.1, hγ.2.2]
  simp only [EReal.toReal_coe, zero_div, zero_mul, sub_zero, EReal.coe_le_coe_iff]
  unfold sharpEnergyR
  refine Finset.sup'_le _ _ fun i hi => ?_
  have haff : sharpAff n i (γ s) = (1 - s) * sharpAff n i x + s * sharpAff n i y := by
    simp only [sharpAff, γ, toLp_fst, toLp_snd]; ring
  rw [haff]
  have hx_le : sharpAff n i x ≤ sharpEnergyR n hn x :=
    Finset.le_sup' (fun j : Fin n => sharpAff n j x) hi
  have hy_le : sharpAff n i y ≤ sharpEnergyR n hn y :=
    Finset.le_sup' (fun j : Fin n => sharpAff n j y) hi
  have h1 := mul_le_mul_of_nonneg_left hx_le (sub_nonneg.2 hs.2)
  have h2 := mul_le_mul_of_nonneg_left hy_le hs.1
  dsimp only [sharpEnergyR] at h1 h2
  linarith

/-- At the origin `0 = (0, 0)`, `sharpEnergy n` coincides with `A_0` in a ball, so its metric
slope is at most `2` (in fact equal to `2`). -/
private theorem sharpEnergy_slope_zero {n : ℕ} (hn : 2 ≤ n) :
    let h0 : 0 < n := by omega
    metricSlope (sharpEnergy n h0) (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) ≤ (2 : ℝ) := by
  intro h0
  set p0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
  have hp0_val : sharpEnergy n h0 p0 = (0 : ℝ) := by
    unfold sharpEnergy
    congr 1
    unfold sharpEnergyR
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      have hact := sharpAff_active_on_leg (k := 0) hn (by omega) le_rfl (by positivity) i
      simpa [p0, sharpVertX, sharpVertZ, sharpAff, sharpOffset] using hact
    · have hle := Finset.le_sup' (f := fun j : Fin n => sharpAff n j p0)
        (Finset.mem_univ ⟨0, h0⟩)
      simpa [p0, sharpAff, sharpOffset] using hle
  -- Global lower bound `A_0(q) ≥ -2 dist(q, p0)` gives `φ(p0) - φ(q) ≤ 2 dist(q, p0)`.
  have hlip : ∀ q : WithLp 2 (ℝ × ℝ),
      (sharpEnergy n h0 p0).toReal - (sharpEnergy n h0 q).toReal ≤ 2 * dist p0 q := by
    intro q
    have hA0_le : sharpAff n 0 q ≤ (sharpEnergy n h0 q).toReal := by
      unfold sharpEnergy
      rw [EReal.toReal_coe]
      exact Finset.le_sup' (f := fun j : Fin n => sharpAff n j q) (Finset.mem_univ ⟨0, h0⟩)
    have hV0_sq : sharpVx n 0 ^ 2 + sharpB n 0 ^ 2 = 4 := by
      unfold sharpVx sharpB
      have ha2 : sharpA n ^ 2 ≤ 4 := by
        rw [sharpA_sq]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_iff₀ (by positivity)]; linarith
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      rw [Real.sq_sqrt (by linarith)]; ring
    have hcs : sharpVx n 0 * q.fst + sharpB n 0 * q.snd ≤ 2 * dist p0 q := by
      have hsq : (sharpVx n 0 * q.fst + sharpB n 0 * q.snd) ^ 2 ≤ (2 * dist p0 q) ^ 2 := by
        rw [mul_pow, withLp2_prod_dist_sq]
        have h1 : dist p0.fst q.fst ^ 2 = q.fst ^ 2 := by simp [p0, Real.dist_eq]
        have h2 : dist p0.snd q.snd ^ 2 = q.snd ^ 2 := by simp [p0, Real.dist_eq]
        rw [h1, h2]
        nlinarith [sq_nonneg (sharpVx n 0 * q.snd - sharpB n 0 * q.fst), hV0_sq]
      exact le_of_sq_le_sq hsq (by positivity)
    have hA0_eq : sharpAff n 0 q = -(sharpVx n 0 * q.fst + sharpB n 0 * q.snd) := by
      unfold sharpAff sharpOffset; ring
    rw [hp0_val, EReal.toReal_coe]
    linarith
  have hdom : p0 ∈ dom (sharpEnergy n h0) := by
    show sharpEnergy n h0 p0 < ⊤
    rw [hp0_val]; exact EReal.coe_lt_top 0
  rw [metricSlope, ite_eq_left hdom]
  refine max_le (by norm_num) ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hdpos : 0 < dist p0 q := dist_pos.2 (Ne.symm (Set.mem_compl_singleton_iff.1 hq))
  rw [slopeQuotient, ite_eq_right hdpos.ne']
  have h1 := hlip q
  rw [hp0_val, EReal.toReal_coe] at h1
  rw [hp0_val]
  unfold sharpEnergy at h1 ⊢
  simp only [EReal.toReal_coe] at h1
  have hmax : max (((0 - sharpEnergyR n h0 q : ℝ) : EReal)) ((0 : ℝ) : EReal) =
      ((max (0 - sharpEnergyR n h0 q) 0 : ℝ) : EReal) :=
    (EReal.coe_strictMono.monotone.map_max).symm
  rw [← EReal.coe_sub, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, hmax,
    ← EReal.coe_div, EReal.coe_le_coe_iff]
  exact (div_le_iff₀ hdpos).2 (max_le (by linarith) (by positivity))

/-- **Lemma `l:rate-length` (ii) (sharpness on `ℝ × ℝ`)**: for every `n ≥ 2`, there is a single
finite `0`-convex energy `φ` on `WithLp 2 (ℝ × ℝ)` with initial slope **exactly** `2` at `(0, 0)`
such that for every mesh refinement `m ≥ 1` (step `τ = 1 / (n * m)`, horizon `T = 1`, `N = n * m`
steps), there is an exact minimizing movement `U` starting at `(0, 0)` whose nodes all lie in the
open tube of radius `r_n = 2 * sharpA n / n = 1 / (2 * n * √n)` around `0 ∈ ℝ`, with transverse
length **exactly** `2 ^ (-(5 : ℝ) / 3) * r_n ^ ((1 : ℝ) / 3)`. -/
theorem l_rate_length_product_sharp {n : ℕ} (hn : 2 ≤ n) :
    let r_n : ℝ := 2 * (1 / (4 * Real.sqrt n)) / (n : ℝ)
    let p0 : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
    ∃ φ : WithLp 2 (ℝ × ℝ) → EReal,
      NeverBot φ ∧ LowerSemicontinuous φ ∧ MSConvex φ 0 ∧
      metricSlope φ p0 = (2 : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m →
        let τ : ℝ := 1 / ((n * m : ℕ) : ℝ)
        ∃ U : ℕ → WithLp 2 (ℝ × ℝ),
          U 0 = p0 ∧
          IsMMSchemeUpTo φ τ (n * m) U ∧
          (∀ j ≤ n * m, dist (U j).fst (0 : ℝ) < r_n) ∧
          ∑ j ∈ (Finset.Icc 1 (n * m)).filter (fun j => dist (U j).fst (0 : ℝ) ≤ r_n),
              dist (U (j - 1)).fst (U j).fst =
            (2 : ℝ) ^ (-(5 : ℝ) / 3) * r_n ^ ((1 : ℝ) / 3) := by
  intro r_n p0
  have h0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast h0
  have hbot : NeverBot (sharpEnergy n h0) := by
    intro p; unfold sharpEnergy; exact EReal.coe_ne_bot _
  have hconv : MSConvex (sharpEnergy n h0) 0 := sharpEnergy_msConvex h0
  have hlsc : LowerSemicontinuous (sharpEnergy n h0) := by
    have hf : Continuous (fun p : WithLp 2 (ℝ × ℝ) => p.fst) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [NNReal.coe_one, one_mul]
      refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [withLp2_prod_dist_sq]; linarith [sq_nonneg (dist x.snd y.snd)]
    have hs : Continuous (fun p : WithLp 2 (ℝ × ℝ) => p.snd) := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [NNReal.coe_one, one_mul]
      refine (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [withLp2_prod_dist_sq]; linarith [sq_nonneg (dist x.fst y.fst)]
    have hcont_aff : ∀ i : Fin n, Continuous (fun p : WithLp 2 (ℝ × ℝ) => sharpAff n i p) := by
      intro i; unfold sharpAff; fun_prop
    have hcont_sup : Continuous (sharpEnergyR n h0) := by
      have hfin : ∀ s : Finset (Fin n), ∀ hs : s.Nonempty,
          Continuous (fun p : WithLp 2 (ℝ × ℝ) => s.sup' hs (fun i => sharpAff n i p)) := by
        intro s hs
        induction s using Finset.induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | insert a s' ha ih =>
          rcases Finset.eq_empty_or_nonempty s' with rfl | hs'
          · simpa using hcont_aff a
          · have heq : (fun p => (insert a s').sup' hs (fun i => sharpAff n i p)) =
                fun p => max (sharpAff n a p) (s'.sup' hs' (fun i => sharpAff n i p)) := by
              ext p; exact Finset.sup'_insert hs' _
            rw [heq]
            exact (hcont_aff a).max (ih hs')
      exact hfin Finset.univ ⟨⟨0, h0⟩, Finset.mem_univ _⟩
    exact (continuous_coe_real_ereal.comp hcont_sup).lowerSemicontinuous
  -- Exact scheme on every mesh refinement `m ≥ 1`.
  have hscheme_all : ∀ m : ℕ, 1 ≤ m →
      IsMMSchemeUpTo (sharpEnergy n h0) (1 / ((n * m : ℕ) : ℝ)) (n * m)
        (fun j => sharpPath n ((j : ℝ) * (1 / ((n * m : ℕ) : ℝ)))) := by
    intro m hm
    set τ : ℝ := 1 / ((n * m : ℕ) : ℝ)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hτpos : 0 < τ := by dsimp only [τ]; positivity
    refine ⟨by unfold sharpEnergy; exact EReal.coe_lt_top _, fun j hj => ?_⟩
    set k : ℕ := j / m
    set r : ℕ := j % m
    have hk : k < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr_lt : r < m := Nat.mod_lt j (by omega)
    have hj_eq : j = k * m + r := by rw [mul_comm]; exact (Nat.div_add_mod j m).symm
    have hj1_eq : j + 1 = k * m + (r + 1) := by omega
    have hprev := sharpPath_on_leg hn hm hk hr_lt.le
    have hnext := sharpPath_on_leg hn hm hk (by omega : r + 1 ≤ m)
    dsimp only at hprev hnext
    rw [← hj_eq] at hprev
    rw [← hj1_eq] at hnext
    set x_prev := sharpPath n ((j : ℝ) * τ)
    set x_next := sharpPath n (((j + 1 : ℕ) : ℝ) * τ)
    have hdx : x_next.fst - x_prev.fst = τ * sharpVx n k := by
      change (sharpPath n (((j + 1 : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).fst -
          (sharpPath n ((j : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).fst = _
      rw [hnext.1, hprev.1]; dsimp only [τ]; push_cast; ring
    have hdz : x_next.snd - x_prev.snd = τ * sharpB n k := by
      change (sharpPath n (((j + 1 : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).snd -
          (sharpPath n ((j : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).snd = _
      rw [hnext.2, hprev.2]; dsimp only [τ]; push_cast; ring
    have hs_le : ((r + 1 : ℕ) : ℝ) * τ ≤ 1 / (n : ℝ) := by
      dsimp only [τ]
      have h1 : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ m)
      have h2 := mul_le_mul_of_nonneg_right h1 hnpos.le
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hnpos]
      push_cast at h2 ⊢; linarith
    have hact_next : sharpEnergy n h0 x_next = (sharpAff n k x_next : EReal) := by
      unfold sharpEnergy
      congr 1
      unfold sharpEnergyR
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        have hact := sharpAff_active_on_leg hn hk (s := ((r + 1 : ℕ) : ℝ) * τ)
          (by positivity) hs_le i
        have hp_eq : x_next = WithLp.toLp 2
            (sharpVertX n k + ((r + 1 : ℕ) : ℝ) * τ * sharpVx n k,
              sharpVertZ n k + ((r + 1 : ℕ) : ℝ) * τ * sharpB n k) :=
          withLp2_ext hnext.1 hnext.2
        rwa [← hp_eq] at hact
      · exact Finset.le_sup' (f := fun i : Fin n => sharpAff n i x_next)
          (Finset.mem_univ ⟨k, hk⟩)
    intro w
    have hAw_le : (sharpAff n k w : EReal) ≤ sharpEnergy n h0 w := by
      unfold sharpEnergy sharpEnergyR
      exact EReal.coe_le_coe_iff.2
        (Finset.le_sup' (f := fun i : Fin n => sharpAff n i w) (Finset.mem_univ ⟨k, hk⟩))
    unfold mmFunctional
    rw [hact_next]
    refine le_trans ?_ (add_le_add hAw_le le_rfl)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [withLp2_prod_dist_sq x_prev x_next, withLp2_prod_dist_sq x_prev w]
    simp only [Real.dist_eq, sq_abs]
    have haff_diff : sharpAff n k w - sharpAff n k x_next =
        -(sharpVx n k * (w.fst - x_next.fst) + sharpB n k * (w.snd - x_next.snd)) := by
      unfold sharpAff; ring
    have hsq_x : (x_prev.fst - w.fst) ^ 2 - (x_prev.fst - x_next.fst) ^ 2 =
        (w.fst - x_next.fst) ^ 2 + 2 * (τ * sharpVx n k) * (w.fst - x_next.fst) := by
      have h1 : x_prev.fst - w.fst = -((w.fst - x_next.fst) + (x_next.fst - x_prev.fst)) := by ring
      have h2 : x_prev.fst - x_next.fst = -(x_next.fst - x_prev.fst) := by ring
      rw [h1, h2, hdx]; ring
    have hsq_z : (x_prev.snd - w.snd) ^ 2 - (x_prev.snd - x_next.snd) ^ 2 =
        (w.snd - x_next.snd) ^ 2 + 2 * (τ * sharpB n k) * (w.snd - x_next.snd) := by
      have h1 : x_prev.snd - w.snd = -((w.snd - x_next.snd) + (x_next.snd - x_prev.snd)) := by ring
      have h2 : x_prev.snd - x_next.snd = -(x_next.snd - x_prev.snd) := by ring
      rw [h1, h2, hdz]; ring
    have hquad : 0 ≤ ((w.fst - x_next.fst) ^ 2 + (w.snd - x_next.snd) ^ 2) / (2 * τ) := by
      positivity
    have halg : (sharpAff n k w + ((x_prev.fst - w.fst) ^ 2 + (x_prev.snd - w.snd) ^ 2) / (2 * τ)) -
        (sharpAff n k x_next + ((x_prev.fst - x_next.fst) ^ 2 + (x_prev.snd - x_next.snd) ^ 2) /
          (2 * τ)) =
        ((w.fst - x_next.fst) ^ 2 + (w.snd - x_next.snd) ^ 2) / (2 * τ) := by
      have e : ((x_prev.fst - w.fst) ^ 2 + (x_prev.snd - w.snd) ^ 2) / (2 * τ) -
          ((x_prev.fst - x_next.fst) ^ 2 + (x_prev.snd - x_next.snd) ^ 2) / (2 * τ) =
          (((x_prev.fst - w.fst) ^ 2 - (x_prev.fst - x_next.fst) ^ 2) +
            ((x_prev.snd - w.snd) ^ 2 - (x_prev.snd - x_next.snd) ^ 2)) / (2 * τ) := by ring
      have hcancel : (2 * (τ * sharpVx n k) * (w.fst - x_next.fst) +
          2 * (τ * sharpB n k) * (w.snd - x_next.snd)) / (2 * τ) =
          sharpVx n k * (w.fst - x_next.fst) + sharpB n k * (w.snd - x_next.snd) := by
        rw [show 2 * (τ * sharpVx n k) * (w.fst - x_next.fst) +
            2 * (τ * sharpB n k) * (w.snd - x_next.snd) =
            (2 * τ) * (sharpVx n k * (w.fst - x_next.fst) + sharpB n k * (w.snd - x_next.snd)) by
          ring, mul_div_cancel_left₀ _ (by positivity)]
      have hsplit : (((w.fst - x_next.fst) ^ 2 + 2 * (τ * sharpVx n k) * (w.fst - x_next.fst)) +
          ((w.snd - x_next.snd) ^ 2 + 2 * (τ * sharpB n k) * (w.snd - x_next.snd))) / (2 * τ) =
          ((w.fst - x_next.fst) ^ 2 + (w.snd - x_next.snd) ^ 2) / (2 * τ) +
          (2 * (τ * sharpVx n k) * (w.fst - x_next.fst) +
            2 * (τ * sharpB n k) * (w.snd - x_next.snd)) / (2 * τ) := by ring
      rw [hsq_x, hsq_z, hsplit, hcancel] at e
      linarith [haff_diff, e]
    linarith
  -- Exact initial slope `= 2`, using the first step at `m = 1` for the lower bound.
  have hslope_eq : metricSlope (sharpEnergy n h0) p0 = (2 : ℝ) := by
    have hle := sharpEnergy_slope_zero hn
    apply le_antisymm hle
    have hfin : metricSlope (sharpEnergy n h0) p0 < ⊤ := lt_of_le_of_lt hle (EReal.coe_lt_top 2)
    have hτ1 : (0 : ℝ) < 1 / ((n * 1 : ℕ) : ℝ) := by positivity
    have hst := (hscheme_all 1 le_rfl).step 0 (by omega)
    have hp0_eq : sharpPath n ((0 : ℕ) * (1 / ((n * 1 : ℕ) : ℝ))) = p0 :=
      withLp2_ext (by simp [p0, sharpPath, sharpVertX]) (by simp [p0, sharpPath, sharpVertZ])
    rw [hp0_eq] at hst
    have hdom0 : p0 ∈ dom (sharpEnergy n h0) := by
      show sharpEnergy n h0 p0 < ⊤; unfold sharpEnergy; exact EReal.coe_lt_top _
    have hdom1 : sharpPath n (((0 + 1 : ℕ) : ℝ) * (1 / ((n * 1 : ℕ) : ℝ))) ∈
        dom (sharpEnergy n h0) := hst.mem_dom hτ1 hdom0
    obtain ⟨γ, hγ, hcv⟩ := hconv p0 hdom0 _ hdom1
    have hlow := ms_step_dist_le_slope_endpoint hbot le_rfl hτ1 hst hdom0 hfin hγ hcv
    rw [zero_mul, add_zero, one_mul] at hlow
    have h1 := sharpPath_on_leg hn (m := 1) le_rfl (k := 0) h0 (r := 1) le_rfl
    dsimp only at h1
    have hV0_sq : sharpVx n 0 ^ 2 + sharpB n 0 ^ 2 = 4 := by
      unfold sharpVx sharpB
      have ha2 : sharpA n ^ 2 ≤ 4 := by
        rw [sharpA_sq]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_le_iff₀ (by positivity)]; linarith
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
      rw [Real.sq_sqrt (by linarith)]; ring
    have hd_sq : dist p0 (sharpPath n (((0 + 1 : ℕ) : ℝ) * (1 / ((n * 1 : ℕ) : ℝ)))) ^ 2 =
        (2 * (1 / ((n * 1 : ℕ) : ℝ))) ^ 2 := by
      rw [withLp2_prod_dist_sq]
      have hf : (sharpPath n (((0 + 1 : ℕ) : ℝ) * (1 / ((n * 1 : ℕ) : ℝ)))).fst =
          (1 / ((n * 1 : ℕ) : ℝ)) * sharpVx n 0 := by
        simpa [sharpVertX] using h1.1
      have hs : (sharpPath n (((0 + 1 : ℕ) : ℝ) * (1 / ((n * 1 : ℕ) : ℝ)))).snd =
          (1 / ((n * 1 : ℕ) : ℝ)) * sharpB n 0 := by
        simpa [sharpVertZ] using h1.2
      rw [hf, hs]
      simp only [p0, toLp_fst, toLp_snd, Real.dist_eq, zero_sub, abs_neg, sq_abs]
      nlinarith [hV0_sq]
    have hd_eq : dist p0 (sharpPath n (((0 + 1 : ℕ) : ℝ) * (1 / ((n * 1 : ℕ) : ℝ)))) =
        2 * (1 / ((n * 1 : ℕ) : ℝ)) :=
      (sq_eq_sq₀ dist_nonneg (by positivity)).1 hd_sq
    rw [hd_eq, mul_div_cancel_right₀ _ hτ1.ne'] at hlow
    have hcoe : (((metricSlope (sharpEnergy n h0) p0).toReal : ℝ) : EReal) =
        metricSlope (sharpEnergy n h0) p0 :=
      EReal.coe_toReal hfin.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg _ _)).ne'
    rw [← hcoe, EReal.coe_le_coe_iff]
    exact hlow
  refine ⟨sharpEnergy n h0, hbot, hlsc, hconv, hslope_eq, fun m hm => ?_⟩
  intro τ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hτpos : 0 < τ := by dsimp only [τ]; positivity
  have hball_all : ∀ j ≤ n * m, dist (sharpPath n ((j : ℝ) * τ)).fst (0 : ℝ) < r_n := by
    intro j hj
    have hcoords := sharpPath_leg_coords hn hm hj
    dsimp only at hcoords
    set k := min (n - 1) (j / m)
    set s := (j : ℝ) * τ - (k : ℝ) / n
    rw [hcoords.1, Real.dist_eq, sub_zero]
    have hs_mul : s * sharpA n ≤ sharpA n / n := by
      have h1 := mul_le_mul_of_nonneg_right hcoords.2.2.2 (sharpA_pos hn).le
      have h2 : 1 / (n : ℝ) * sharpA n = sharpA n / n := by ring
      linarith
    have hVx_abs : 0 ≤ sharpVertX n k + s * sharpVx n k ∧
        sharpVertX n k + s * sharpVx n k ≤ sharpA n / n := by
      rw [sharpVertX_eq]
      unfold sharpVx
      have ha := sharpA_pos hn
      by_cases hk : Even k
      · rw [ite_eq_left hk, hk.neg_one_pow, one_mul, zero_add]
        exact ⟨mul_nonneg hcoords.2.2.1 ha.le, hs_mul⟩
      · have hodd : Odd k := Nat.not_even_iff_odd.1 hk
        rw [ite_eq_right hk, hodd.neg_one_pow]
        exact ⟨by linarith, by nlinarith [hcoords.2.2.1, ha]⟩
    rw [abs_of_nonneg hVx_abs.1]
    have hr_eq : r_n = 2 * (sharpA n / n) := by dsimp only [r_n, sharpA]; ring
    rw [hr_eq]
    have hpos : 0 < sharpA n / n := div_pos (sharpA_pos hn) hnpos
    linarith
  refine ⟨fun j => sharpPath n ((j : ℝ) * τ), ?_, hscheme_all m hm, hball_all, ?_⟩
  · exact withLp2_ext (by simp [p0, sharpPath, sharpVertX]) (by simp [p0, sharpPath, sharpVertZ])
  · -- Exact transverse length `= 2 ^ (-5/3) * r_n ^ (1/3)`.
    have hall : (Finset.Icc 1 (n * m)).filter
        (fun j : ℕ => dist (sharpPath n ((j : ℝ) * τ)).fst (0 : ℝ) ≤ r_n) =
        Finset.Icc 1 (n * m) := by
      rw [Finset.filter_eq_self]
      intro j hj
      exact (hball_all j (Finset.mem_Icc.1 hj).2).le
    rw [hall]
    have hstep : ∀ j ∈ Finset.Icc 1 (n * m),
        dist (sharpPath n (((j - 1 : ℕ) : ℝ) * τ)).fst (sharpPath n ((j : ℝ) * τ)).fst =
          sharpA n * τ := by
      intro j hj
      have hj' := Finset.mem_Icc.1 hj
      obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      set k : ℕ := q / m
      set r : ℕ := q % m
      have hqlt : q < n * m := by omega
      have hk : k < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr_lt : r < m := Nat.mod_lt q (by omega)
      have hq_eq : q = k * m + r := by rw [mul_comm]; exact (Nat.div_add_mod q m).symm
      have hq1_eq : q + 1 = k * m + (r + 1) := by omega
      have hprev := sharpPath_on_leg hn hm hk hr_lt.le
      have hnext := sharpPath_on_leg hn hm hk (by omega : r + 1 ≤ m)
      dsimp only at hprev hnext
      rw [← hq_eq] at hprev
      rw [← hq1_eq] at hnext
      change dist (sharpPath n ((q : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).fst
        (sharpPath n (((q + 1 : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)))).fst = _
      rw [hprev.1, hnext.1, Real.dist_eq]
      have hdiff : sharpVertX n k + (r : ℝ) * (1 / ((n * m : ℕ) : ℝ)) * sharpVx n k -
          (sharpVertX n k + ((r + 1 : ℕ) : ℝ) * (1 / ((n * m : ℕ) : ℝ)) * sharpVx n k) =
          -(τ * sharpVx n k) := by
        dsimp only [τ]; push_cast; ring
      rw [hdiff, abs_neg, abs_mul, abs_of_pos hτpos]
      unfold sharpVx
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (sharpA_pos hn),
        mul_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : n * m + 1 - 1 = n * m := by omega
    rw [hcard]
    have hlhs : ((n * m : ℕ) : ℝ) * (sharpA n * τ) = sharpA n := by
      dsimp only [τ]; push_cast; field_simp
    rw [hlhs]
    -- Show `sharpA n = 2 ^ (-5/3) * r_n ^ (1/3)` by cubing both positive sides.
    have ha := sharpA_pos hn
    have hrpos : 0 < r_n := by dsimp only [r_n]; positivity
    have hcube : sharpA n ^ 3 = ((2 : ℝ) ^ (-(5 : ℝ) / 3) * r_n ^ ((1 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(5 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (r_n ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul hrpos.le]
      norm_num
      have ha3 : sharpA n ^ 3 = sharpA n * sharpA n ^ 2 := by ring
      rw [ha3, sharpA_sq]
      dsimp only [r_n, sharpA]
      ring
    exact (pow_left_inj₀ ha.le (by positivity) (by norm_num : 3 ≠ 0)).1 hcube

end Sharpness

end CurvatureSign
