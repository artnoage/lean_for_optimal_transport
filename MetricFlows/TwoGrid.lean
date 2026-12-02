module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   The two-grid Cauchy estimate for two sequences satisfying the discrete EVI with errors.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import MetricFlows.DiscreteEVI

/-!
# The two-grid Cauchy estimate

Two sequences `U` (step `τ`) and `V` (step `σ`) satisfy the discrete EVI with errors
(`DiscreteEVI`). Each is used as the observer for the other over one block of time. Over a
block from the nodes `U J, V K` to the nodes `U J', V K'` (`block_step`),
`½d²(U J', V K') - ½d²(U J, V K)` is bounded by:

* the mismatch `(a - b)(φ(V K') - φ(U J'))` of the two block lengths `a = τ(J'-J)`,
  `b = σ(K'-K)`;
* the energy drop `b (φ(U J) - φ(U J'))`;
* the `ℓ`-terms;
* the errors of the two blocks.

The energies are exchanged using only that they do not increase along each sequence.

* `block_step`: the estimate over one block.
* `gridIdx`, `blockErr`, `gridDist`: the bookkeeping of a common grid of block length `h`.
* `grid_block`, `recursion_step`, `growth_le`: the recursion over the blocks and its solution.
* `two_grid`: the two-grid Cauchy estimate for the piecewise-constant interpolants.
* `pcInterp_dist_le`: distances along a piecewise-constant interpolant with bounded steps.
-/

@[expose] public section

namespace MetricFlows

open Filter Topology Finset
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [PseudoMetricSpace X]

section Basic

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {e : ℕ → ℝ} {β : ℝ}

/-- Along a sequence with the discrete EVI the real energies do not increase. -/
theorem DiscreteEVI.toReal_anti (h : DiscreteEVI φ ℓ τ N U e β) (hbot : NeverBot φ)
    {n n' : ℕ} (hnn' : n ≤ n') (hn' : n' ≤ N) : (φ (U n')).toReal ≤ (φ (U n)).toReal := by
  induction n', hnn' using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ (ih (by omega))
    exact EReal.toReal_le_toReal (h.energy_anti k (by omega)) (hbot _)
      (ne_of_lt (h.mem_dom k (by omega)))

end Basic

/-- Distances between nodes are at most `Mτ` times the number of steps. -/
theorem dist_le_steps {U : ℕ → X} {N : ℕ} {M τ : ℝ}
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) {n n' : ℕ} (hnn' : n ≤ n')
    (hn' : n' ≤ N) : dist (U n) (U n') ≤ M * τ * ((n' - n : ℕ) : ℝ) := by
  calc dist (U n) (U n') ≤ ∑ i ∈ Ico n n', dist (U i) (U (i + 1)) := dist_le_Ico_sum_dist U hnn'
    _ ≤ ∑ _i ∈ Ico n n', M * τ :=
        sum_le_sum fun i hi => hM i (by have := (mem_Ico.1 hi).2; omega)
    _ = M * τ * ((n' - n : ℕ) : ℝ) := by
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring

/-- The sum of `τ c` over the nodes `J+1, …, J'` is `τ (J' - J) c`. -/
theorem sum_Icc_const_mul (J J' : ℕ) (τ c : ℝ) :
    ∑ _n ∈ Icc (J + 1) J', τ * c = τ * ((J' - J : ℕ) : ℝ) * c := by
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
  have : J' + 1 - (J + 1) = J' - J := by omega
  rw [this]; ring

section Block

variable {φ : X → EReal} {ℓ τ σ M : ℝ} {N N' : ℕ} {U V : ℕ → X} {e e' : ℕ → ℝ} {β β' : ℝ}

/-- **One block of the two-grid argument.** For `J < J' ≤ N` and `K < K' ≤ N'`, with
`a = τ(J'-J)` and `b = σ(K'-K)`:
`F(J',K') - F(J,K) ≤ (a-b)(φ(V K') - φ(U J')) + b(φ(U J) - φ(U J'))
  + (ℓ/2) a (4F(J',K') + 2M²a²) + (ℓ/2) b (4F(J,K) + 2M²b²) + errors`,
where `F(J,K) = ½ d²(U J, V K)`. -/
theorem block_step (hU : DiscreteEVI φ ℓ τ N U e β) (hV : DiscreteEVI φ ℓ σ N' V e' β')
    (hbot : NeverBot φ)
    (hMU : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ)
    (hMV : ∀ n : ℕ, n < N' → dist (V n) (V (n + 1)) ≤ M * σ) (hM0 : 0 ≤ M)
    {J J' K K' : ℕ} (hJ : J < J') (hJ' : J' ≤ N) (hK : K < K') (hK' : K' ≤ N') :
    Fsq (V K') (U J') - Fsq (V K) (U J)
      ≤ (τ * ((J' - J : ℕ) : ℝ) - σ * ((K' - K : ℕ) : ℝ))
            * ((φ (V K')).toReal - (φ (U J')).toReal)
        + σ * ((K' - K : ℕ) : ℝ) * ((φ (U J)).toReal - (φ (U J')).toReal)
        + ℓ / 2 * (τ * ((J' - J : ℕ) : ℝ))
            * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * (τ * ((J' - J : ℕ) : ℝ)) ^ 2)
        + ℓ / 2 * (σ * ((K' - K : ℕ) : ℝ))
            * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * (σ * ((K' - K : ℕ) : ℝ)) ^ 2)
        + (∑ n ∈ Icc (J + 1) J', e n + β) + (∑ k ∈ Icc (K + 1) K', e' k + β') := by
  have hτ := hU.tau_pos
  have hσ := hV.tau_pos
  have hℓ := hU.ell_nonneg
  set a : ℝ := τ * ((J' - J : ℕ) : ℝ) with ha
  set b : ℝ := σ * ((K' - K : ℕ) : ℝ) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  -- the two discrete inequalities
  have hIU := hU.ineq (V K') (hV.mem_dom K' hK') (J + 1) J' (by omega) (by omega) hJ'
  have hIV := hV.ineq (U J) (hU.mem_dom J (by omega)) (K + 1) K' (by omega) (by omega) hK'
  simp only [Nat.add_sub_cancel] at hIU hIV
  rw [sum_add_distrib] at hIU hIV
  -- split the sums
  have sU : ∑ n ∈ Icc (J + 1) J',
      τ * ((φ (V K')).toReal - (φ (U n)).toReal + ℓ / 2 * dist (U n) (V K') ^ 2)
      = a * (φ (V K')).toReal - ∑ n ∈ Icc (J + 1) J', τ * (φ (U n)).toReal
        + ∑ n ∈ Icc (J + 1) J', τ * (ℓ / 2 * dist (U n) (V K') ^ 2) := by
    rw [← sum_Icc_const_mul J J' τ ((φ (V K')).toReal), ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have sV : ∑ k ∈ Icc (K + 1) K',
      σ * ((φ (U J)).toReal - (φ (V k)).toReal + ℓ / 2 * dist (V k) (U J) ^ 2)
      = b * (φ (U J)).toReal - ∑ k ∈ Icc (K + 1) K', σ * (φ (V k)).toReal
        + ∑ k ∈ Icc (K + 1) K', σ * (ℓ / 2 * dist (V k) (U J) ^ 2) := by
    rw [← sum_Icc_const_mul K K' σ ((φ (U J)).toReal), ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  -- energies: monotonicity along each sequence
  have eU : a * (φ (U J')).toReal ≤ ∑ n ∈ Icc (J + 1) J', τ * (φ (U n)).toReal := by
    rw [← sum_Icc_const_mul J J' τ]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (hU.toReal_anti hbot (mem_Icc.1 hn).2 hJ') hτ.le
  have eV : b * (φ (V K')).toReal ≤ ∑ k ∈ Icc (K + 1) K', σ * (φ (V k)).toReal := by
    rw [← sum_Icc_const_mul K K' σ]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
      (hV.toReal_anti hbot (mem_Icc.1 hn).2 hK') hσ.le
  -- the `ℓ`-terms
  have dU : ∀ n ∈ Icc (J + 1) J',
      dist (U n) (V K') ^ 2 ≤ 4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2 := by
    intro n hn
    have hn' := mem_Icc.1 hn
    have h1 : dist (U n) (U J') ≤ M * a := by
      have h := dist_le_steps hMU hn'.2 hJ'
      have hc : ((J' - n : ℕ) : ℝ) ≤ ((J' - J : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc dist (U n) (U J') ≤ M * τ * ((J' - n : ℕ) : ℝ) := h
        _ ≤ M * τ * ((J' - J : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = M * a := by rw [ha]; ring
    have h2 : dist (U n) (V K') ≤ M * a + dist (U J') (V K') := by
      linarith [dist_triangle (U n) (U J') (V K')]
    have h3 : 0 ≤ dist (U n) (V K') := dist_nonneg
    unfold Fsq
    nlinarith [sq_nonneg (M * a - dist (U J') (V K')), dist_nonneg (x := U J') (y := V K')]
  have dV : ∀ k ∈ Icc (K + 1) K',
      dist (V k) (U J) ^ 2 ≤ 4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2 := by
    intro k hk
    have hk' := mem_Icc.1 hk
    have h1 : dist (V K) (V k) ≤ M * b := by
      have h := dist_le_steps hMV (by omega : K ≤ k) (by omega : k ≤ N')
      have hc : ((k - K : ℕ) : ℝ) ≤ ((K' - K : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc dist (V K) (V k) ≤ M * σ * ((k - K : ℕ) : ℝ) := h
        _ ≤ M * σ * ((K' - K : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = M * b := by rw [hb]; ring
    have h2 : dist (V k) (U J) ≤ M * b + dist (U J) (V K) := by
      linarith [dist_triangle (V k) (V K) (U J), dist_comm (V k) (V K), dist_comm (V K) (U J)]
    have h3 : 0 ≤ dist (V k) (U J) := dist_nonneg
    unfold Fsq
    nlinarith [sq_nonneg (M * b - dist (U J) (V K)), dist_nonneg (x := U J) (y := V K)]
  have lU : ∑ n ∈ Icc (J + 1) J', τ * (ℓ / 2 * dist (U n) (V K') ^ 2)
      ≤ ℓ / 2 * a * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2) := by
    calc ∑ n ∈ Icc (J + 1) J', τ * (ℓ / 2 * dist (U n) (V K') ^ 2)
        ≤ ∑ _n ∈ Icc (J + 1) J', τ * (ℓ / 2 * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2)) :=
          sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dU n hn) (by positivity)) hτ.le
      _ = ℓ / 2 * a * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2) := by
          rw [sum_Icc_const_mul, ha]; ring
  have lV : ∑ k ∈ Icc (K + 1) K', σ * (ℓ / 2 * dist (V k) (U J) ^ 2)
      ≤ ℓ / 2 * b * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2) := by
    calc ∑ k ∈ Icc (K + 1) K', σ * (ℓ / 2 * dist (V k) (U J) ^ 2)
        ≤ ∑ _k ∈ Icc (K + 1) K', σ * (ℓ / 2 * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2)) :=
          sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (dV n hn) (by positivity)) hσ.le
      _ = ℓ / 2 * b * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2) := by
          rw [sum_Icc_const_mul, hb]; ring
  -- the cross terms of the two left sides cancel
  have cross1 : Fsq (V K') (U J) = Fsq (U J) (V K') := by unfold Fsq; rw [dist_comm]
  have cross2 : Fsq (U J) (V K) = Fsq (V K) (U J) := by unfold Fsq; rw [dist_comm]
  rw [sU] at hIU
  rw [sV] at hIV
  rw [← cross1] at hIV
  rw [cross2] at hIV
  nlinarith

end Block

/-! ### Grid bookkeeping -/

theorem Icc_succ_eq_Ioc (a b : ℕ) : Icc (a + 1) b = Ioc a b := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega

/-- Ceiling gaps: for `0 ≤ x ≤ y`, `τ(⌈y/τ⌉ - ⌈x/τ⌉)` lies within `τ` of `y - x`. -/
theorem ceil_gap {τ x y : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ⌈x / τ⌉₊ ≤ ⌈y / τ⌉₊ ∧
      τ * ((⌈y / τ⌉₊ - ⌈x / τ⌉₊ : ℕ) : ℝ) ≤ y - x + τ ∧
      y - x - τ ≤ τ * ((⌈y / τ⌉₊ - ⌈x / τ⌉₊ : ℕ) : ℝ) := by
  have hle : ⌈x / τ⌉₊ ≤ ⌈y / τ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hxy hτ.le)
  have hx0 : 0 ≤ x / τ := div_nonneg hx hτ.le
  have hy0 : 0 ≤ y / τ := div_nonneg (hx.trans hxy) hτ.le
  have a1 := Nat.le_ceil (x / τ)
  have a2 := Nat.ceil_lt_add_one hx0
  have b1 := Nat.le_ceil (y / τ)
  have b2 := Nat.ceil_lt_add_one hy0
  refine ⟨hle, ?_, ?_⟩
  · rw [Nat.cast_sub hle, mul_sub]
    have e1 : τ * (y / τ) = y := by field_simp
    have e2 : τ * (x / τ) = x := by field_simp
    nlinarith
  · rw [Nat.cast_sub hle, mul_sub]
    have e1 : τ * (y / τ) = y := by field_simp
    have e2 : τ * (x / τ) = x := by field_simp
    nlinarith

/-- With `τ ≤ h` consecutive grid indices are distinct. -/
theorem ceil_lt_ceil_add {τ x h : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) (hτh : τ ≤ h) :
    ⌈x / τ⌉₊ < ⌈(x + h) / τ⌉₊ := by
  have h1 : x / τ + 1 ≤ (x + h) / τ := by
    rw [add_div]; have : 1 ≤ h / τ := (one_le_div hτ).2 hτh; linarith
  have h2 : ⌈x / τ + 1⌉₊ = ⌈x / τ⌉₊ + 1 := Nat.ceil_add_one (div_nonneg hx hτ.le)
  have h3 := Nat.ceil_mono h1
  omega

section TwoGrid

variable {φ : X → EReal} {ℓ τ σ M h T m₀ : ℝ} {N N' : ℕ} {U V : ℕ → X} {e e' : ℕ → ℝ}
  {β β' : ℝ}

/-- The grid index `⌈m h / τ⌉₊` of the time `m h` for the step `τ`. -/
noncomputable def gridIdx (h τ : ℝ) (m : ℕ) : ℕ := ⌈(m * h) / τ⌉₊

theorem gridIdx_zero (h τ : ℝ) : gridIdx h τ 0 = 0 := by simp [gridIdx]

theorem gridIdx_props {h τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) (m : ℕ) :
    gridIdx h τ m < gridIdx h τ (m + 1) ∧
      τ * ((gridIdx h τ (m + 1) - gridIdx h τ m : ℕ) : ℝ) ≤ h + τ ∧
      h - τ ≤ τ * ((gridIdx h τ (m + 1) - gridIdx h τ m : ℕ) : ℝ) := by
  have hh : 0 < h := hτ.trans_le hτh
  have hx : 0 ≤ (m : ℝ) * h := by positivity
  have e : ((m + 1 : ℕ) : ℝ) * h = m * h + h := by push_cast; ring
  unfold gridIdx
  rw [e]
  have g := ceil_gap hτ hx (by linarith : (m : ℝ) * h ≤ m * h + h)
  refine ⟨ceil_lt_ceil_add hτ hx hτh, ?_, ?_⟩
  · linarith [g.2.1]
  · linarith [g.2.2]

theorem gridIdx_mono {h τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) : Monotone (gridIdx h τ) :=
  monotone_nat_of_le_succ fun m => (gridIdx_props hτ hτh m).1.le

/-- The last grid index stays within the scheme when `T + h ≤ N τ`. -/
theorem gridIdx_le {h τ T : ℝ} {N : ℕ} (hτ : 0 < τ) (hh : 0 < h) (hT : 0 ≤ T)
    (hN : T + h ≤ N * τ) {m : ℕ} (hm : m ≤ ⌈T / h⌉₊) : gridIdx h τ m ≤ N := by
  unfold gridIdx
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hτ]
  have h1 : (m : ℝ) ≤ ⌈T / h⌉₊ := by exact_mod_cast hm
  have h2 : (⌈T / h⌉₊ : ℝ) < T / h + 1 := Nat.ceil_lt_add_one (div_nonneg hT hh.le)
  have h3 : (m : ℝ) * h < T + h := by
    calc (m : ℝ) * h ≤ ⌈T / h⌉₊ * h := mul_le_mul_of_nonneg_right h1 hh.le
      _ < (T / h + 1) * h := mul_lt_mul_of_pos_right h2 hh
      _ = T + h := by field_simp
  linarith

/-- The block error of one sequence over the grid block `m`. -/
noncomputable def blockErr (h τ : ℝ) (e : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ Icc (gridIdx h τ m + 1) (gridIdx h τ (m + 1)), e n + β

theorem sum_blockErr {h τ : ℝ} (hτ : 0 < τ) (hτh : τ ≤ h) (e : ℕ → ℝ) (β : ℝ) (P : ℕ) :
    ∑ m ∈ range P, blockErr h τ e β m = ∑ n ∈ Ioc 0 (gridIdx h τ P), e n + P * β := by
  induction P with
  | zero => simp [gridIdx_zero]
  | succ P ih =>
    rw [sum_range_succ, ih, blockErr, Icc_succ_eq_Ioc,
      ← sum_Ioc_consecutive e (Nat.zero_le _) (gridIdx_props hτ hτh P).1.le]
    push_cast; ring

/-- The two-grid quantity `D_m = ½ d²(U J_m, V K_m)` at the grid time `m h`. -/
noncomputable def gridDist (h τ σ : ℝ) (U V : ℕ → X) (m : ℕ) : ℝ :=
  Fsq (V (gridIdx h σ m)) (U (gridIdx h τ m))

end TwoGrid

section Cauchy

variable {φ : X → EReal} {ℓ τ σ M h T m₀ : ℝ} {N N' : ℕ} {U V : ℕ → X} {e e' : ℕ → ℝ}
  {β β' : ℝ}

/-- The one-block recursion `(1-c) D_{m+1} ≤ (1+c) D_m + ε` gives
`D_{m+1} ≤ (1+4c) D_m + 2ε` for `0 ≤ c ≤ ½`. -/
theorem recursion_step {c D D' ε : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (h : D' - D ≤ c * D' + c * D + ε) : D' ≤ (1 + 4 * c) * D + 2 * ε := by
  have h1 : (1 - c) * D' ≤ (1 + c) * D + ε := by linarith
  have h2 : (1 + c) * D + ε ≤ (1 - c) * ((1 + 4 * c) * D + 2 * ε) := by
    have : 0 ≤ D * (2 * c - 4 * c ^ 2) := mul_nonneg hD (by nlinarith)
    have : 0 ≤ ε * (1 - 2 * c) := mul_nonneg hε (by linarith)
    nlinarith
  have h3 : 0 < 1 - c := by linarith
  exact le_of_mul_le_mul_left (h1.trans h2) h3

/-- The block error is nonnegative. -/
theorem blockErr_nonneg {φ : X → EReal} {ℓ τ h : ℝ} {N : ℕ} {U : ℕ → X} {e : ℕ → ℝ} {β : ℝ}
    (hU : DiscreteEVI φ ℓ τ N U e β) (m : ℕ) : 0 ≤ blockErr h τ e β m :=
  add_nonneg (sum_nonneg fun n _ => hU.e_nonneg n) hU.beta_nonneg

/-- **One block, with constants.** For `m < ⌈T/h⌉₊`,
`D_{m+1} - D_m ≤ c D_{m+1} + c D_m + ε_m` with `c = 4ℓh` and
`ε_m = (τ+σ)(E₀ - m₀) + 2h (φ(U J_m) - φ(U J_{m+1})) + 16 ℓ M² h³ + (block errors)`. -/
theorem grid_block (hU : DiscreteEVI φ ℓ τ N U e β) (hV : DiscreteEVI φ ℓ σ N' V e' β')
    (hbot : NeverBot φ) (h0 : U 0 = V 0)
    (hMU : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ)
    (hMV : ∀ n : ℕ, n < N' → dist (V n) (V (n + 1)) ≤ M * σ) (hM0 : 0 ≤ M)
    (hm : ∀ n : ℕ, n ≤ N → m₀ ≤ (φ (U n)).toReal)
    (hm' : ∀ n : ℕ, n ≤ N' → m₀ ≤ (φ (V n)).toReal)
    (hτh : τ ≤ h) (hσh : σ ≤ h) (hT : 0 ≤ T) (hN : T + h ≤ N * τ) (hN' : T + h ≤ N' * σ)
    {m : ℕ} (hmP : m < ⌈T / h⌉₊) :
    gridDist h τ σ U V (m + 1) - gridDist h τ σ U V m
      ≤ 4 * ℓ * h * gridDist h τ σ U V (m + 1) + 4 * ℓ * h * gridDist h τ σ U V m
        + ((τ + σ) * ((φ (U 0)).toReal - m₀)
          + 2 * h * ((φ (U (gridIdx h τ m))).toReal - (φ (U (gridIdx h τ (m + 1)))).toReal)
          + 16 * ℓ * M ^ 2 * h ^ 3 + blockErr h τ e β m + blockErr h σ e' β' m) := by
  have hτ := hU.tau_pos
  have hσ := hV.tau_pos
  have hℓ := hU.ell_nonneg
  have hh : 0 < h := hτ.trans_le hτh
  set J := gridIdx h τ m
  set J' := gridIdx h τ (m + 1)
  set K := gridIdx h σ m
  set K' := gridIdx h σ (m + 1)
  have gU := gridIdx_props hτ hτh m
  have gV := gridIdx_props hσ hσh m
  have hJ' : J' ≤ N := gridIdx_le hτ hh hT hN hmP
  have hK' : K' ≤ N' := gridIdx_le hσ hh hT hN' hmP
  have hb := block_step hU hV hbot hMU hMV hM0 gU.1 hJ' gV.1 hK'
  set a : ℝ := τ * ((J' - J : ℕ) : ℝ)
  set b : ℝ := σ * ((K' - K : ℕ) : ℝ)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha2 : a ≤ 2 * h := by linarith [gU.2.1]
  have hb2 : b ≤ 2 * h := by linarith [gV.2.1]
  -- energies of the block endpoints lie in `[m₀, E₀]`
  have hE0 : (φ (V 0)).toReal = (φ (U 0)).toReal := by rw [h0]
  have eU' : (φ (U J')).toReal ≤ (φ (U 0)).toReal := hU.toReal_anti hbot (Nat.zero_le _) hJ'
  have eV' : (φ (V K')).toReal ≤ (φ (U 0)).toReal := by
    rw [← hE0]; exact hV.toReal_anti hbot (Nat.zero_le _) hK'
  have mU' := hm J' hJ'
  have mV' := hm' K' hK'
  have drop : 0 ≤ (φ (U J)).toReal - (φ (U J')).toReal :=
    sub_nonneg.2 (hU.toReal_anti hbot gU.1.le hJ')
  -- the mismatch of the block lengths
  have hab : |a - b| ≤ τ + σ := by
    rw [abs_le]; constructor <;> linarith [gU.2.1, gU.2.2, gV.2.1, gV.2.2]
  have hE : |(φ (V K')).toReal - (φ (U J')).toReal| ≤ (φ (U 0)).toReal - m₀ := by
    rw [abs_le]; constructor <;> linarith
  have t1 : (a - b) * ((φ (V K')).toReal - (φ (U J')).toReal)
      ≤ (τ + σ) * ((φ (U 0)).toReal - m₀) := by
    calc (a - b) * ((φ (V K')).toReal - (φ (U J')).toReal)
        ≤ |(a - b) * ((φ (V K')).toReal - (φ (U J')).toReal)| := le_abs_self _
      _ = |a - b| * |(φ (V K')).toReal - (φ (U J')).toReal| := abs_mul _ _
      _ ≤ (τ + σ) * ((φ (U 0)).toReal - m₀) :=
          mul_le_mul hab hE (abs_nonneg _) (by positivity)
  have t2 : b * ((φ (U J)).toReal - (φ (U J')).toReal)
      ≤ 2 * h * ((φ (U J)).toReal - (φ (U J')).toReal) := mul_le_mul_of_nonneg_right hb2 drop
  -- the `ℓ`-terms
  have hD' : 0 ≤ Fsq (V K') (U J') := by unfold Fsq; positivity
  have hD : 0 ≤ Fsq (V K) (U J) := by unfold Fsq; positivity
  have t3 : ℓ / 2 * a * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2)
      ≤ 4 * ℓ * h * Fsq (V K') (U J') + 8 * ℓ * M ^ 2 * h ^ 3 := by
    have i1 : a * Fsq (V K') (U J') ≤ 2 * h * Fsq (V K') (U J') :=
      mul_le_mul_of_nonneg_right ha2 hD'
    have i2 : a ^ 3 ≤ (2 * h) ^ 3 := pow_le_pow_left₀ ha0 ha2 3
    have e1 : ℓ / 2 * a * (4 * Fsq (V K') (U J') + 2 * M ^ 2 * a ^ 2)
        = 2 * ℓ * (a * Fsq (V K') (U J')) + ℓ * M ^ 2 * a ^ 3 := by ring
    rw [e1]
    have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 2 * ℓ)
    have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ ℓ * M ^ 2)
    nlinarith
  have t4 : ℓ / 2 * b * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2)
      ≤ 4 * ℓ * h * Fsq (V K) (U J) + 8 * ℓ * M ^ 2 * h ^ 3 := by
    have i1 : b * Fsq (V K) (U J) ≤ 2 * h * Fsq (V K) (U J) :=
      mul_le_mul_of_nonneg_right hb2 hD
    have i2 : b ^ 3 ≤ (2 * h) ^ 3 := pow_le_pow_left₀ hb0 hb2 3
    have e1 : ℓ / 2 * b * (4 * Fsq (V K) (U J) + 2 * M ^ 2 * b ^ 2)
        = 2 * ℓ * (b * Fsq (V K) (U J)) + ℓ * M ^ 2 * b ^ 3 := by ring
    rw [e1]
    have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 2 * ℓ)
    have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ ℓ * M ^ 2)
    nlinarith
  unfold gridDist blockErr
  linarith

end Cauchy

section Final

variable {φ : X → EReal} {ℓ τ σ M h T m₀ : ℝ} {N N' : ℕ} {U V : ℕ → X} {e e' : ℕ → ℝ}
  {β β' : ℝ}

/-- `(1 + 4c)^m ≤ e^{16 ℓ (T+1)}` for `c = 4ℓh`, `m ≤ ⌈T/h⌉₊` and `h ≤ 1`. -/
theorem growth_le {ℓ h T : ℝ} (hℓ : 0 ≤ ℓ) (hh : 0 < h) (hh1 : h ≤ 1) (hT : 0 ≤ T) {m : ℕ}
    (hm : m ≤ ⌈T / h⌉₊) : (1 + 4 * (4 * ℓ * h)) ^ m ≤ Real.exp (16 * ℓ * (T + 1)) := by
  have h1 : 1 + 4 * (4 * ℓ * h) ≤ Real.exp (16 * ℓ * h) := by
    have := Real.add_one_le_exp (16 * ℓ * h); linarith
  have h2 : (1 + 4 * (4 * ℓ * h)) ^ m ≤ Real.exp (16 * ℓ * h) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans (Real.exp_le_exp.2 ?_)
  have hm' : (m : ℝ) ≤ ⌈T / h⌉₊ := by exact_mod_cast hm
  have hc : (⌈T / h⌉₊ : ℝ) < T / h + 1 := Nat.ceil_lt_add_one (div_nonneg hT hh.le)
  have : (m : ℝ) * h ≤ T + 1 := by
    have : (m : ℝ) * h < (T / h + 1) * h :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm' hh.le) (mul_lt_mul_of_pos_right hc hh)
    have e : (T / h + 1) * h = T + h := by field_simp
    linarith
  nlinarith

/-- **The two-grid Cauchy estimate.** Two sequences with the discrete EVI, started at the same
point, with steps at most `Mτ`, `Mσ` and energies at least `m₀`, satisfy for every block
length `h` with `τ, σ ≤ h ≤ 1` and `4ℓh ≤ ½`, and every `t ∈ [0,T]`:
`d²(ū^τ(t), ū^σ(t)) ≤ 32 M² h² + 8 e^{16ℓ(T+1)} Ε`, where
`Ε = ⌈T/h⌉ ((τ+σ)(E₀ - m₀) + 16ℓM²h³ + β + β') + 2h(E₀ - m₀) + ∑ e + ∑ e'` and
`E₀ = φ(U 0)`. -/
theorem two_grid (hU : DiscreteEVI φ ℓ τ N U e β) (hV : DiscreteEVI φ ℓ σ N' V e' β')
    (hbot : NeverBot φ) (h0 : U 0 = V 0)
    (hMU : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ)
    (hMV : ∀ n : ℕ, n < N' → dist (V n) (V (n + 1)) ≤ M * σ) (hM0 : 0 ≤ M)
    (hm : ∀ n : ℕ, n ≤ N → m₀ ≤ (φ (U n)).toReal)
    (hm' : ∀ n : ℕ, n ≤ N' → m₀ ≤ (φ (V n)).toReal)
    (hτh : τ ≤ h) (hσh : σ ≤ h) (hh1 : h ≤ 1) (hc : 4 * ℓ * h ≤ 1 / 2) (hT : 0 ≤ T)
    (hN : T + h ≤ N * τ) (hN' : T + h ≤ N' * σ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    dist (pcInterp τ U t) (pcInterp σ V t) ^ 2
      ≤ 32 * M ^ 2 * h ^ 2 + 8 * Real.exp (16 * ℓ * (T + 1))
        * (⌈T / h⌉₊ * ((τ + σ) * ((φ (U 0)).toReal - m₀) + 16 * ℓ * M ^ 2 * h ^ 3 + β + β')
          + 2 * h * ((φ (U 0)).toReal - m₀) + ∑ n ∈ Ioc 0 N, e n + ∑ n ∈ Ioc 0 N', e' n) := by
  have hτ := hU.tau_pos
  have hσ := hV.tau_pos
  have hℓ := hU.ell_nonneg
  have hh : 0 < h := hτ.trans_le hτh
  set P := ⌈T / h⌉₊
  set c := 4 * ℓ * h
  have hc0 : 0 ≤ c := by positivity
  set E₀ := (φ (U 0)).toReal
  have hE₀ : m₀ ≤ E₀ := hm 0 (Nat.zero_le _)
  set ε : ℕ → ℝ := fun m => (τ + σ) * (E₀ - m₀)
      + 2 * h * ((φ (U (gridIdx h τ m))).toReal - (φ (U (gridIdx h τ (m + 1)))).toReal)
      + 16 * ℓ * M ^ 2 * h ^ 3 + blockErr h τ e β m + blockErr h σ e' β' m with hε
  set D := gridDist h τ σ U V
  have hεnn : ∀ m, m < P → 0 ≤ ε m := by
    intro m hmP
    have hJ' : gridIdx h τ (m + 1) ≤ N := gridIdx_le hτ hh hT hN hmP
    have drop : 0 ≤ (φ (U (gridIdx h τ m))).toReal - (φ (U (gridIdx h τ (m + 1)))).toReal :=
      sub_nonneg.2 (hU.toReal_anti hbot (gridIdx_props hτ hτh m).1.le hJ')
    have := blockErr_nonneg (h := h) hU m
    have := blockErr_nonneg (h := h) hV m
    simp only [hε]
    have : 0 ≤ (τ + σ) * (E₀ - m₀) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ 16 * ℓ * M ^ 2 * h ^ 3 := by positivity
    have : 0 ≤ 2 * h * ((φ (U (gridIdx h τ m))).toReal - (φ (U (gridIdx h τ (m + 1)))).toReal) :=
      mul_nonneg (by positivity) drop
    linarith
  have hDnn : ∀ m, 0 ≤ D m := fun m => by
    simp only [D, gridDist, Fsq]; positivity
  -- Gronwall
  have hgron : ∀ m, m ≤ P → D m ≤ (1 + 4 * c) ^ m * (2 * ∑ i ∈ range m, ε i) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [D, gridDist, gridIdx_zero, h0, Fsq, dist_self]
      simp
    | succ m ih =>
      intro hmP
      have hstep := grid_block hU hV hbot h0 hMU hMV hM0 hm hm' hτh hσh hT hN hN'
        (by omega : m < P)
      have hrec := recursion_step hc0 hc (hDnn m) (hεnn m (by omega)) hstep
      have ih' := ih (by omega)
      have hg1 : 1 ≤ (1 + 4 * c) := by linarith
      have hpow : (1 + 4 * c) ^ m ≤ (1 + 4 * c) ^ (m + 1) := pow_le_pow_right₀ hg1 (by omega)
      have hp1 : 1 ≤ (1 + 4 * c) ^ (m + 1) := one_le_pow₀ hg1
      have hsnn : 0 ≤ ∑ i ∈ range m, ε i :=
        sum_nonneg fun i hi => hεnn i (by have := mem_range.1 hi; omega)
      have hεm := hεnn m (by omega)
      rw [sum_range_succ]
      calc D (m + 1) ≤ (1 + 4 * c) * D m + 2 * ε m := hrec
        _ ≤ (1 + 4 * c) * ((1 + 4 * c) ^ m * (2 * ∑ i ∈ range m, ε i)) + 2 * ε m :=
            by gcongr
        _ = (1 + 4 * c) ^ (m + 1) * (2 * ∑ i ∈ range m, ε i) + 2 * ε m := by ring
        _ ≤ (1 + 4 * c) ^ (m + 1) * (2 * ∑ i ∈ range m, ε i) + (1 + 4 * c) ^ (m + 1) * (2 * ε m) :=
            by nlinarith
        _ = (1 + 4 * c) ^ (m + 1) * (2 * (∑ i ∈ range m, ε i + ε m)) := by ring
  -- the total error
  have hsumε : ∑ i ∈ range P, ε i ≤ P * ((τ + σ) * (E₀ - m₀) + 16 * ℓ * M ^ 2 * h ^ 3 + β + β')
      + 2 * h * (E₀ - m₀) + ∑ n ∈ Ioc 0 N, e n + ∑ n ∈ Ioc 0 N', e' n := by
    have hsplit : ∑ i ∈ range P, ε i = P * ((τ + σ) * (E₀ - m₀) + 16 * ℓ * M ^ 2 * h ^ 3)
        + 2 * h * ∑ i ∈ range P, ((φ (U (gridIdx h τ i))).toReal
            - (φ (U (gridIdx h τ (i + 1)))).toReal)
        + ∑ i ∈ range P, blockErr h τ e β i + ∑ i ∈ range P, blockErr h σ e' β' i := by
      simp only [hε, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      ring
    have htel : ∑ i ∈ range P, ((φ (U (gridIdx h τ i))).toReal
        - (φ (U (gridIdx h τ (i + 1)))).toReal) ≤ E₀ - m₀ := by
      rw [sum_range_sub' (fun i => (φ (U (gridIdx h τ i))).toReal), gridIdx_zero]
      linarith [hm (gridIdx h τ P) (gridIdx_le hτ hh hT hN le_rfl)]
    have hbU : ∑ i ∈ range P, blockErr h τ e β i ≤ ∑ n ∈ Ioc 0 N, e n + P * β := by
      rw [sum_blockErr hτ hτh]
      have := sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right (a := 0) (gridIdx_le hτ hh hT hN le_rfl)) (fun n _ _ => hU.e_nonneg n)
      linarith
    have hbV : ∑ i ∈ range P, blockErr h σ e' β' i ≤ ∑ n ∈ Ioc 0 N', e' n + P * β' := by
      rw [sum_blockErr hσ hσh]
      have := sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc_right (a := 0) (gridIdx_le hσ hh hT hN' le_rfl))
        (fun n _ _ => hV.e_nonneg n)
      linarith
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left htel (by positivity : (0 : ℝ) ≤ 2 * h)
    nlinarith
  -- the grid time below `t`
  set m := ⌊t / h⌋₊
  have ht0 := ht.1
  have hmP : m ≤ P := (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hh.le)).trans
    (Nat.floor_le_ceil _)
  have hmt : (m : ℝ) * h ≤ t := by
    have := Nat.floor_le (div_nonneg ht0 hh.le)
    rw [le_div_iff₀ hh] at this; exact this
  have htm : t < (m : ℝ) * h + h := by
    have := Nat.lt_floor_add_one (t / h)
    rw [div_lt_iff₀ hh] at this; linarith
  have hDm : D m ≤ Real.exp (16 * ℓ * (T + 1)) * (2 * ∑ i ∈ range P, ε i) := by
    have hpart : ∑ i ∈ range m, ε i ≤ ∑ i ∈ range P, ε i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hmP)
        (fun i hi _ => hεnn i (mem_range.1 hi))
    have hsnn : 0 ≤ ∑ i ∈ range m, ε i :=
      sum_nonneg fun i hi => hεnn i (by have := mem_range.1 hi; omega)
    calc D m ≤ (1 + 4 * c) ^ m * (2 * ∑ i ∈ range m, ε i) := hgron m hmP
      _ ≤ Real.exp (16 * ℓ * (T + 1)) * (2 * ∑ i ∈ range P, ε i) := by
          gcongr
          exact growth_le hℓ hh hh1 hT hmP
  -- from the grid time to `t`
  have hside : ∀ {ρ : ℝ} {L : ℕ} {W : ℕ → X}, 0 < ρ → ρ ≤ h → T + h ≤ L * ρ →
      (∀ n : ℕ, n < L → dist (W n) (W (n + 1)) ≤ M * ρ) →
      dist (W (gridIdx h ρ m)) (pcInterp ρ W t) ≤ 2 * M * h := by
    intro ρ L W hρ hρh hL hMW
    have g := ceil_gap hρ (by positivity : (0 : ℝ) ≤ m * h) hmt
    have hceil : ⌈t / ρ⌉₊ ≤ L := by
      apply Nat.ceil_le.2; rw [div_le_iff₀ hρ]; linarith [ht.2]
    have hd := dist_le_steps hMW g.1 hceil
    unfold pcInterp gridIdx
    calc dist (W ⌈↑m * h / ρ⌉₊) (W ⌈t / ρ⌉₊)
        ≤ M * ρ * ((⌈t / ρ⌉₊ - ⌈↑m * h / ρ⌉₊ : ℕ) : ℝ) := hd
      _ = M * (ρ * ((⌈t / ρ⌉₊ - ⌈↑m * h / ρ⌉₊ : ℕ) : ℝ)) := by ring
      _ ≤ M * (t - m * h + ρ) := mul_le_mul_of_nonneg_left g.2.1 hM0
      _ ≤ 2 * M * h := by nlinarith
  have s1 := hside hτ hτh hN hMU
  have s2 := hside hσ hσh hN' hMV
  have hr : dist (U (gridIdx h τ m)) (V (gridIdx h σ m)) ^ 2 = 2 * D m := by
    simp only [D, gridDist, Fsq]; rw [dist_comm]; ring
  have htri : dist (pcInterp τ U t) (pcInterp σ V t)
      ≤ 4 * M * h + dist (U (gridIdx h τ m)) (V (gridIdx h σ m)) := by
    have a1 := dist_triangle (pcInterp τ U t) (U (gridIdx h τ m)) (pcInterp σ V t)
    have a2 := dist_triangle (U (gridIdx h τ m)) (V (gridIdx h σ m)) (pcInterp σ V t)
    rw [dist_comm (pcInterp τ U t) (U (gridIdx h τ m))] at a1
    linarith
  have hsq : dist (pcInterp τ U t) (pcInterp σ V t) ^ 2 ≤ 32 * M ^ 2 * h ^ 2 + 4 * D m := by
    have h0' : 0 ≤ dist (pcInterp τ U t) (pcInterp σ V t) := dist_nonneg
    have hr0 : 0 ≤ dist (U (gridIdx h τ m)) (V (gridIdx h σ m)) := dist_nonneg
    nlinarith [sq_nonneg (4 * M * h - dist (U (gridIdx h τ m)) (V (gridIdx h σ m)))]
  have hexp : 0 ≤ Real.exp (16 * ℓ * (T + 1)) := (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_left hsumε
    (by positivity : (0 : ℝ) ≤ 8 * Real.exp (16 * ℓ * (T + 1)))
  nlinarith

end Final

/-- Distances along the piecewise-constant interpolant: if the steps up to the index `L` are at
most `Mτ`, then `d(ū^τ(s), ū^τ(t)) ≤ M(t - s + τ)` for `0 ≤ s ≤ t ≤ Lτ`. -/
theorem pcInterp_dist_le {τ M : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) {U : ℕ → X} {L : ℕ}
    (hstep : ∀ n : ℕ, n < L → dist (U n) (U (n + 1)) ≤ M * τ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (htL : ⌈t / τ⌉₊ ≤ L) :
    dist (pcInterp τ U s) (pcInterp τ U t) ≤ M * (t - s + τ) := by
  have g := ceil_gap hτ hs hst
  have hd := dist_le_steps hstep g.1 htL
  unfold pcInterp
  calc _ ≤ M * τ * ((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : ℝ) := hd
    _ = M * (τ * ((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : ℝ)) := by ring
    _ ≤ M * (t - s + τ) := mul_le_mul_of_nonneg_left g.2.1 hM

end MetricFlows
