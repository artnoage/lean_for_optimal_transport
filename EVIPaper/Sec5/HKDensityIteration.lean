module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.RealTools

/-! codex. Iteration of the one-step HK density bounds in Proposition 5.5(iii). -/

@[expose] public section

namespace EVIPaper.Sec5

private theorem div_pow_two_mul_succ (a d : ℝ) (n : ℕ) :
    a / d ^ (2 * n) / d ^ 2 = a / d ^ (2 * (n + 1)) := by
  rw [div_div, Nat.mul_add, Nat.mul_one, pow_add]

/-- The rational bounds in `cp:eq-iter` follow by keeping the original two contact levels
fixed while propagating the current bounds through each of the first `N` steps. -/
theorem cp_density_hk_iterate (Good : ℕ → ℝ → ℝ → Prop) {N : ℕ} {ℓ u L U τ : ℝ}
    (hℓ : 0 < ℓ) (hℓu : ℓ ≤ u) (hL : 0 ≤ L) (hU : 0 ≤ U) (hτ : 0 < τ) (hτU : 2 * τ * U < 1)
    (hzero : Good 0 ℓ u)
    (hstep : ∀ n < N, ∀ a b : ℝ, 0 < a → a ≤ ℓ → u ≤ b → Good n a b →
      Good (n + 1) (min ℓ (a / (1 + 2 * τ * L) ^ 2)) (max u (b / (1 - 2 * τ * U) ^ 2))) :
    ∀ n ≤ N, Good n (ℓ / (1 + 2 * τ * L) ^ (2 * n)) (u / (1 - 2 * τ * U) ^ (2 * n)) := by
  let d := 1 + 2 * τ * L
  let k := 1 - 2 * τ * U
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd₀ := zero_lt_one.trans_le hd
  have hk₀ : 0 < k := sub_pos.mpr hτU
  have hk : k ≤ 1 := sub_le_self _ (by positivity)
  have hlower (n : ℕ) : ℓ / d ^ (2 * n) ≤ ℓ := div_le_self hℓ.le (one_le_pow₀ hd)
  have hupper (n : ℕ) : u ≤ u / k ^ (2 * n) :=
    le_div_self (hℓ.le.trans hℓu) (pow_pos hk₀ _) (pow_le_one₀ hk₀.le hk)
  change ∀ n < N, ∀ a b : ℝ, 0 < a → a ≤ ℓ → u ≤ b → Good n a b →
    Good (n + 1) (min ℓ (a / d ^ 2)) (max u (b / k ^ 2)) at hstep
  change ∀ n ≤ N, Good n (ℓ / d ^ (2 * n)) (u / k ^ (2 * n))
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have h := hstep n hn' _ _ (div_pos hℓ (pow_pos hd₀ _)) (hlower n) (hupper n) (ih hn'.le)
    rwa [div_pow_two_mul_succ, div_pow_two_mul_succ, min_eq_right (hlower (n + 1)),
      max_eq_right (hupper (n + 1))] at h

/-- The lower bound in `cp:eq-iterexp` holds for every nonnegative time step. -/
theorem cp_density_hk_exp_lower {ℓ L τ : ℝ} (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (n : ℕ) :
    ℓ * Real.exp (-4 * L * (n : ℝ) * τ) ≤ ℓ / (1 + 2 * τ * L) ^ (2 * n) := by
  let x := 2 * τ * L
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hbase : 1 + x ≤ Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x) hbase (2 * n)
  have hexp : Real.exp (-4 * L * (n : ℝ) * τ) = (Real.exp x ^ (2 * n))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hexp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hℓ (pow_pos (by positivity : 0 < 1 + x) _) hpow

/-- The upper bound in `cp:eq-iterexp` for `τ U ≤ 1/4`. -/
theorem cp_density_hk_exp_upper {u U τ : ℝ} (hu : 0 ≤ u) (hU : 0 ≤ U) (hτ : 0 ≤ τ)
    (hsmall : τ * U ≤ 1 / 4) (n : ℕ) :
    u / (1 - 2 * τ * U) ^ (2 * n) ≤ u * Real.exp (8 * U * (n : ℝ) * τ) := by
  let x := 2 * τ * U
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hhalf : x ≤ 1 / 2 := by dsimp [x]; linarith
  have h := Sec2.one_le_one_sub_pow_mul_exp_pow hx hhalf (2 * n)
  have hexp : Real.exp (2 * x) ^ (2 * n) = Real.exp (8 * U * (n : ℝ) * τ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hexp] at h
  change u / (1 - x) ^ (2 * n) ≤ _
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < 1 - x) _)).mpr
  linarith only [mul_le_mul_of_nonneg_left h hu]

/-- With a supporting slope at the new threshold `s²`, the radius bound
`s = r + 2τK` absorbs the signed denominator in the upper one-step estimate. -/
theorem cp_density_hk_quadratic_step {r s τ K e : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hτ : 0 < τ) (hK : 0 ≤ K) (hstep : s = r + 2 * τ * K) (he : -K / s ≤ e) :
    0 < 1 + 2 * τ * e ∧ r ^ 2 / (1 + 2 * τ * min e 0) ^ 2 ≤ s ^ 2 := by
  have hmin : -K / s ≤ min e 0 := le_min he (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hs.le)
  have hscaled := (div_le_iff₀ hs).mp hmin
  have hτ₂ : 0 ≤ 2 * τ := by positivity
  have h : r ≤ (1 + 2 * τ * min e 0) * s := by
    linarith only [hstep, mul_le_mul_of_nonneg_left hscaled hτ₂]
  have hd := pos_of_mul_pos_left (hr.trans_le h) hs.le
  refine ⟨hd.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left e 0) hτ₂) 1), ?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hd), ← mul_pow, mul_comm s]
  exact pow_le_pow_left₀ hr.le h 2

end EVIPaper.Sec5
