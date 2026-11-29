module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI

/-!
# Section 6.3: comparison with truncated observers (Lemma `hk:comparison`)

Paper: `sec-hk-unbdd.tex`, Lemma `hk:comparison` and the choice of `N` in the proof of
Proposition `hk:cauchy`.

The lemma is proved here **in full**, in a pseudometric space, as the paper states it:
two curves `u, v` with the same initial value, a map `P` on the points of `v` with
`d(P v(s), v(s)) ≤ δ √ε` and `φ(P v(s)) ≤ φ(v(s)) + K ε`, the exponential EVI
`prelim:eq-expEVI` (Sec2 `ExpEVIInequality`) for `u` with observers `P v(s)` and for `v`
with observers `u(t)`.  Conclusion `hk:eq-aN`:
`d²(u(t), v(t)) ≤ C(T, λ, δ, K) (N² ε + D/N + ε)` for every integer `N ≥ 1`, with the
explicit constant `compConst`.

* `young_shift` — `(x + η)² ≤ (1 + 1/N) x² + (1 + N) η²`.
* `comparison_step` — the one-step recurrence of the proof (displayed inequality).
* `recurrence_sum` — summation of `b_{k+1} ≤ q b_k + r_k`.
* `comparison_total` — the bound of the summed remainders.
* `hk_comparison` — Lemma `hk:comparison`.
* `rate_choice` — `N = ⌈R^{1/3}⌉`, `ε = C₁/R`, `R ≥ 1` give
  `N² ε + D/N + ε ≤ (5 C₁ + D) R^{-1/3}`.
* `hk_comparison_rate` — the resulting bound `d(u(t), v(t)) ≤ C R^{-1/6}` used in
  Propositions `hk:cauchy` and `shk:cauchy`.

Hypotheses that turn out not to be needed are recorded in the project's working notes (not part of this repository) (Findings, Section 6):
monotonicity of `t ↦ φ(u(t))`; the EVI of `u` is used only on intervals `[s,t]` with the
observer `P v(s)` and that of `v` only on `[s,t]` with the observer `u(t)`.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology
open EVIPaper.Sec2

/-- Young's inequality in the form used in the proof of Lemma `hk:comparison`:
`(x + η)² ≤ (1 + 1/N) x² + (1 + N) η²`, with `ν = 1/N`. -/
theorem young_shift {x η ν N : ℝ} (hν : ν * N = 1) (hN : 0 < N) :
    (x + η) ^ 2 ≤ (1 + ν) * x ^ 2 + (1 + N) * η ^ 2 := by
  have e : N * (ν * x - η) ^ 2 = ν * x ^ 2 - 2 * x * η + N * η ^ 2 := by
    linear_combination (ν * x ^ 2 - 2 * x * η) * hν
  have h := mul_nonneg hN.le (sq_nonneg (ν * x - η))
  nlinarith

/-- **The one-step recurrence in the proof of Lemma `hk:comparison`.**  With
`a = d(u_k, v_k)`, `a' = d(u_{k+1}, v_{k+1})`, `p = d(u_k, P v_k)`, `p' = d(u_{k+1}, P v_k)`,
`cc = d(v_k, u_{k+1})`, `η = δ √ε`, `e = e^{-λh}`, `M = M_λ(h)`, `ν = 1/N`, `κε = K ε` and
`θ = e (1 + 1/N)`:
`½ a'² ≤ ½ θ² a² + ½ e (1 + θ)(1 + N) η² + M [φ(v_k) - φ(v_{k+1})] + M [|θ - 1| D + θ K ε]`. -/
theorem comparison_step {a a' p p' cc η e M ν N κε D φu' φv φv' φP : ℝ}
    (hν : ν * N = 1) (hN : 0 < N) (he : 0 < e) (hM : 0 ≤ M) (hp0 : 0 ≤ p) (hcc0 : 0 ≤ cc)
    (h1 : 1 / 2 * p' ^ 2 ≤ 1 / 2 * e * p ^ 2 + M * (φP - φu'))
    (h2 : 1 / 2 * a' ^ 2 ≤ 1 / 2 * e * cc ^ 2 + M * (φu' - φv'))
    (hc : cc ≤ p' + η) (hp : p ≤ a + η) (hφP : φP ≤ φv + κε) (hD : |φv - φu'| ≤ D) :
    1 / 2 * a' ^ 2 ≤ 1 / 2 * (e * (1 + ν)) ^ 2 * a ^ 2
      + 1 / 2 * e * (1 + e * (1 + ν)) * (1 + N) * η ^ 2 + M * (φv - φv')
      + M * (|e * (1 + ν) - 1| * D + e * (1 + ν) * κε) := by
  have hν0 : 0 < ν := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = e * (1 + ν) := ⟨_, rfl⟩
  rw [← hθ]
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  have y1 : cc ^ 2 ≤ (1 + ν) * p' ^ 2 + (1 + N) * η ^ 2 :=
    (pow_le_pow_left₀ hcc0 hc 2).trans (young_shift hν hN)
  have y2 : p ^ 2 ≤ (1 + ν) * a ^ 2 + (1 + N) * η ^ 2 :=
    (pow_le_pow_left₀ hp0 hp 2).trans (young_shift hν hN)
  have s1 : 1 / 2 * e * cc ^ 2 ≤ θ * (1 / 2 * p' ^ 2) + 1 / 2 * e * (1 + N) * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_left y1 (by positivity : (0 : ℝ) ≤ 1 / 2 * e)
    rw [hθ]
    linarith
  have s2 : θ * (1 / 2 * p' ^ 2) ≤ θ * (1 / 2 * e * p ^ 2 + M * (φP - φu')) :=
    mul_le_mul_of_nonneg_left h1 hθ0.le
  have s3 : θ * (1 / 2 * e * p ^ 2)
      ≤ 1 / 2 * θ ^ 2 * a ^ 2 + 1 / 2 * e * θ * (1 + N) * η ^ 2 := by
    have h := mul_le_mul_of_nonneg_left y2 (by positivity : (0 : ℝ) ≤ θ * (1 / 2 * e))
    have e1 : θ * (1 / 2 * e) * ((1 + ν) * a ^ 2 + (1 + N) * η ^ 2)
        = 1 / 2 * θ ^ 2 * a ^ 2 + 1 / 2 * e * θ * (1 + N) * η ^ 2 := by
      rw [hθ]
      ring
    linarith
  have s4 : θ * (M * (φP - φu')) ≤ θ * (M * (φv + κε - φu')) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hM) hθ0.le
  have s5 : (θ - 1) * (φv - φu') ≤ |θ - 1| * D :=
    calc (θ - 1) * (φv - φu') ≤ |(θ - 1) * (φv - φu')| := le_abs_self _
      _ = |θ - 1| * |φv - φu'| := abs_mul _ _
      _ ≤ |θ - 1| * D := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have s6 := mul_le_mul_of_nonneg_left s5 hM
  linarith

/-- Summation of the recurrence `b_{k+1} ≤ q b_k + r_k`, `b_0 ≤ 0`, `r_k ≥ 0`:
`b_n ≤ max{1,q}^n ∑_{k<n} r_k`. -/
theorem recurrence_sum {b r : ℕ → ℝ} {q : ℝ} {N : ℕ} (hq : 0 ≤ q) (hb0 : b 0 ≤ 0)
    (hr : ∀ k : ℕ, k < N → 0 ≤ r k) (hstep : ∀ k : ℕ, k < N → b (k + 1) ≤ q * b k + r k) :
    ∀ n : ℕ, n ≤ N → b n ≤ max 1 q ^ n * ∑ k ∈ Finset.range n, r k := by
  intro n
  induction n with
  | zero =>
    intro _
    simpa using hb0
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have hW1 : (1 : ℝ) ≤ max 1 q := le_max_left _ _
    have hWq : q ≤ max 1 q := le_max_right _ _
    have hWn : (1 : ℝ) ≤ max 1 q ^ n := one_le_pow₀ hW1
    have hS : 0 ≤ ∑ k ∈ Finset.range n, r k :=
      Finset.sum_nonneg fun k hk => hr k (lt_trans (Finset.mem_range.1 hk) hn')
    have h1 := hstep n hn'
    have h2 := mul_le_mul_of_nonneg_left (ih hn'.le) hq
    have h3 : q * (max 1 q ^ n * ∑ k ∈ Finset.range n, r k)
        ≤ max 1 q * (max 1 q ^ n * ∑ k ∈ Finset.range n, r k) :=
      mul_le_mul_of_nonneg_right hWq (mul_nonneg (by linarith) hS)
    have h4 : r n ≤ max 1 q ^ (n + 1) * r n := by
      have h5 : (1 : ℝ) ≤ max 1 q ^ (n + 1) := one_le_pow₀ hW1
      have := mul_le_mul_of_nonneg_right h5 (hr n hn')
      linarith
    have e : max 1 q ^ (n + 1) = max 1 q * max 1 q ^ n := pow_succ' _ _
    have h3' : q * (max 1 q ^ n * ∑ k ∈ Finset.range n, r k)
        ≤ max 1 q ^ (n + 1) * ∑ k ∈ Finset.range n, r k := by
      rw [e, mul_assoc]
      exact h3
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- **The bound of the summed remainders in the proof of Lemma `hk:comparison`.**
`A = e^{|λ|T}`, `e = e^{-λh} ≤ A`, `θ = e(1+1/N) ≤ 2A`, `M = M_λ(h) ≤ (T/N) A`,
`|θ - 1| ≤ (2|λ|TA + 1)/N`, and the energy drops telescope to `drop ≤ D`. -/
theorem comparison_total {A T l e θ M Nr ε D δ K drop absθ : ℝ} (hNr : 1 ≤ Nr) (hA : 1 ≤ A)
    (hT : 0 ≤ T) (hl : 0 ≤ l) (heA : e ≤ A) (hθ0 : 0 ≤ θ) (hθA : θ ≤ 2 * A)
    (hM0 : 0 ≤ M) (hMA : M * Nr ≤ T * A) (habs0 : 0 ≤ absθ)
    (habs : absθ * Nr ≤ 2 * l * T * A + 1) (hε : 0 ≤ ε) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hdrop : drop ≤ D) :
    Nr * (1 / 2 * e * (1 + θ) * (1 + Nr) * (δ ^ 2 * ε)) + M * drop
        + Nr * (M * (absθ * D + θ * (K * ε)))
      ≤ (A * (1 + 2 * A) * δ ^ 2 + 2 * A * T * (1 + l * T * A) + 2 * A ^ 2 * T * K)
        * (Nr ^ 2 * ε + D / Nr + ε) := by
  have hNr0 : 0 < Nr := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = D / Nr := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    positivity
  have hYD : Y * Nr = D := by
    rw [hY]
    field_simp
  rw [← hY]
  have hδε : 0 ≤ δ ^ 2 * ε := mul_nonneg (sq_nonneg _) hε
  -- first term
  have t1 : Nr * (1 / 2 * e * (1 + θ) * (1 + Nr) * (δ ^ 2 * ε))
      ≤ A * (1 + 2 * A) * δ ^ 2 * (Nr ^ 2 * ε) := by
    have h1 : e * (1 + θ) ≤ A * (1 + 2 * A) :=
      mul_le_mul heA (by linarith) (by linarith) hA0
    have h2 : Nr * (1 + Nr) ≤ 2 * Nr ^ 2 := by nlinarith
    have h3 : e * (1 + θ) * (Nr * (1 + Nr)) ≤ A * (1 + 2 * A) * (2 * Nr ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hδε
    nlinarith
  -- second term
  have t2 : M * drop ≤ A * T * Y := by
    have h1 : M * drop ≤ M * D := mul_le_mul_of_nonneg_left hdrop hM0
    have h2 : M * D = M * Nr * Y := by
      rw [← hYD]
      ring
    have h3 : M * Nr * Y ≤ T * A * Y := mul_le_mul_of_nonneg_right hMA hY0
    linarith
  -- third term
  have t3 : Nr * (M * (absθ * D)) ≤ A * T * (2 * l * T * A + 1) * Y := by
    have h1 : Nr * (M * (absθ * D)) = (M * Nr) * (absθ * Nr) * Y := by
      rw [← hYD]
      ring
    have h2 : (M * Nr) * (absθ * Nr) ≤ (T * A) * (2 * l * T * A + 1) :=
      mul_le_mul hMA habs (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 hY0
    linarith
  -- fourth term
  have t4 : Nr * (M * (θ * (K * ε))) ≤ 2 * A ^ 2 * T * K * ε := by
    have h1 : (M * Nr) * θ ≤ (T * A) * (2 * A) := mul_le_mul hMA hθA hθ0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hK hε)
    nlinarith
  have hX0 : 0 ≤ Nr ^ 2 * ε := by positivity
  have c1 : 0 ≤ A * (1 + 2 * A) * δ ^ 2 := by positivity
  have c2 : 0 ≤ 2 * A * T * (1 + l * T * A) := by positivity
  have c3 : 0 ≤ 2 * A ^ 2 * T * K := by positivity
  have e1 : A * T * Y + A * T * (2 * l * T * A + 1) * Y = 2 * A * T * (1 + l * T * A) * Y := by
    ring
  have m1 := mul_nonneg c1 hY0
  have m2 := mul_nonneg c1 hε
  have m3 := mul_nonneg c2 hX0
  have m4 := mul_nonneg c2 hε
  have m5 := mul_nonneg c3 hX0
  have m6 := mul_nonneg c3 hY0
  nlinarith

/-- **The constant `C(T, λ, δ, K)` of `hk:eq-aN`.** -/
noncomputable def compConst (T lam δ K : ℝ) : ℝ :=
  2 * Real.exp (2 * |lam| * T + 2)
    * (Real.exp (|lam| * T) * (1 + 2 * Real.exp (|lam| * T)) * δ ^ 2
      + 2 * Real.exp (|lam| * T) * T * (1 + |lam| * T * Real.exp (|lam| * T))
      + 2 * Real.exp (|lam| * T) ^ 2 * T * K)

theorem compConst_nonneg {T lam δ K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) :
    0 ≤ compConst T lam δ K := by
  unfold compConst
  have := abs_nonneg lam
  positivity

/-- **Lemma `hk:comparison`** (comparison with truncated observers), with the conclusion
`hk:eq-aN` for every integer `N ≥ 1` and the explicit constant `compConst T λ δ K`.

Hypotheses, in the order of the paper: `u` and `v` have the same initial value; the
energies along both curves lie in one interval `[c₀, c₀ + D]` and the energy along `v` is
non-increasing; `d(P v(s), v(s)) ≤ δ √ε` and `φ(P v(s)) ≤ φ(v(s)) + K ε`; `u` satisfies the
exponential EVI on `[s,t]` for the observer `P v(s)`, and `v` satisfies it on `[s,t]` for the
observer `u(t)`. -/
theorem hk_comparison {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {u v : ℝ → X}
    {P : X → X} {lam T D ε δ K c₀ : ℝ} (hD : 0 ≤ D) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (h0 : u 0 = v 0)
    (hEu : ∀ t ∈ Icc (0 : ℝ) T, c₀ ≤ (φ (u t)).toReal ∧ (φ (u t)).toReal ≤ c₀ + D)
    (hEv : ∀ t ∈ Icc (0 : ℝ) T, c₀ ≤ (φ (v t)).toReal ∧ (φ (v t)).toReal ≤ c₀ + D)
    (hvmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → (φ (v t)).toReal ≤ (φ (v s)).toReal)
    (hPd : ∀ s ∈ Icc (0 : ℝ) T, dist (P (v s)) (v s) ≤ δ * √ε)
    (hPφ : ∀ s ∈ Icc (0 : ℝ) T, (φ (P (v s))).toReal ≤ (φ (v s)).toReal + K * ε)
    (hu : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ExpEVIInequality φ lam u (P (v s)) s t)
    (hv : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ExpEVIInequality φ lam v (u t) s t)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (u t) (v t) ^ 2 ≤ compConst T lam δ K * ((N : ℝ) ^ 2 * ε + D / N + ε) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hXYZ : 0 ≤ (N : ℝ) ^ 2 * ε + D / N + ε := by positivity
  have hC := compConst_nonneg (lam := lam) (δ := δ) hT hK
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · rw [← ht0, h0, dist_self]
    simpa using mul_nonneg hC hXYZ
  -- the grid
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = t / N := ⟨_, rfl⟩
  have hh0 : 0 < h := by
    rw [hh]
    positivity
  have hNh : (N : ℝ) * h = t := by
    rw [hh]
    field_simp
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => (k : ℝ) * h := ⟨_, rfl⟩
  have hg0 : g 0 = 0 := by simp [hg]
  have hgN : g N = t := by
    rw [hg]
    exact hNh
  have hgd : ∀ k : ℕ, g (k + 1) - g k = h := by
    intro k
    rw [hg]
    push_cast
    ring
  have hgnn : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    rw [hg]
    positivity
  have hgle : ∀ k : ℕ, k ≤ N → g k ≤ t := by
    intro k hk
    rw [← hNh, hg]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0.le
  have hgmem : ∀ k : ℕ, k ≤ N → g k ∈ Icc (0 : ℝ) T := fun k hk =>
    ⟨hgnn k, (hgle k hk).trans ht.2⟩
  -- the scalar data
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-lam * h) := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = expWeight lam h := ⟨_, rfl⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = 1 / (N : ℝ) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = e * (1 + ν) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Real.exp (|lam| * T) := ⟨_, rfl⟩
  have hl0 : 0 ≤ |lam| := abs_nonneg lam
  have hA1 : 1 ≤ A := by
    rw [hAdef]
    exact Real.one_le_exp (mul_nonneg hl0 hT)
  have he0 : 0 < e := by
    rw [he]
    exact Real.exp_pos _
  have hν : ν * (N : ℝ) = 1 := by
    rw [hνdef]
    field_simp
  have hν0 : 0 < ν := by
    rw [hνdef]
    positivity
  have hν1 : ν ≤ 1 := by
    rw [hνdef, div_le_one hNr0]
    exact hNr
  have hhT : h ≤ T := by
    have h1 : h ≤ (N : ℝ) * h := by nlinarith
    linarith [ht.2]
  have hlh : |lam| * h ≤ |lam| * T := mul_le_mul_of_nonneg_left hhT hl0
  have heA : e ≤ A := by
    rw [he, hAdef]
    refine Real.exp_le_exp.2 ?_
    have h1 : -lam * h ≤ |lam| * h := mul_le_mul_of_nonneg_right (neg_le_abs lam) hh0.le
    linarith
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  have hθA : θ ≤ 2 * A := by
    rw [hθ]
    have h1 : e * (1 + ν) ≤ A * 2 := mul_le_mul heA (by linarith) (by linarith) (by linarith)
    linarith
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact expWeight_nonneg lam hh0.le
  have hMA : M * (N : ℝ) ≤ T * A := by
    have h1 : M ≤ h * A := by
      rw [hMdef, hAdef]
      refine (expWeight_le lam hh0.le).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlh) hh0.le
    have h2 := mul_le_mul_of_nonneg_right h1 hNr0.le
    have h3 : h * A * (N : ℝ) = t * A := by
      rw [← hNh]
      ring
    have h4 : t * A ≤ T * A := mul_le_mul_of_nonneg_right ht.2 (by linarith)
    linarith
  have hid : e = 1 - lam * M := by
    rw [he, hMdef]
    exact exp_eq_one_sub_mul_expWeight lam h
  have habs : |θ - 1| * (N : ℝ) ≤ 2 * |lam| * T * A + 1 := by
    have h1 : θ - 1 = -(lam * M) * (1 + ν) + ν := by
      rw [hθ, hid]
      ring
    have h2 : |θ - 1| ≤ |lam| * M * (1 + ν) + ν := by
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hM0, abs_of_pos hν0,
        abs_of_pos (by linarith : (0 : ℝ) < 1 + ν)]
    have h3 := mul_le_mul_of_nonneg_right h2 hNr0.le
    have h4 : (|lam| * M * (1 + ν) + ν) * (N : ℝ) = |lam| * (M * (N : ℝ)) * (1 + ν) + 1 := by
      rw [← hν]
      ring
    have h5 : |lam| * (M * (N : ℝ)) ≤ |lam| * (T * A) := mul_le_mul_of_nonneg_left hMA hl0
    have h6 : |lam| * (M * (N : ℝ)) * (1 + ν) ≤ |lam| * (T * A) * 2 :=
      mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    linarith
  -- the sequences
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun k => 1 / 2 * dist (u (g k)) (v (g k)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun k =>
      1 / 2 * e * (1 + θ) * (1 + (N : ℝ)) * (δ ^ 2 * ε)
        + M * ((φ (v (g k))).toReal - (φ (v (g (k + 1)))).toReal)
        + M * (|θ - 1| * D + θ * (K * ε)) := ⟨_, rfl⟩
  have hηsq : (δ * √ε) ^ 2 = δ ^ 2 * ε := by
    rw [mul_pow, Real.sq_sqrt hε]
  have hdrop : ∀ k : ℕ, k < N →
      0 ≤ (φ (v (g k))).toReal - (φ (v (g (k + 1)))).toReal := by
    intro k hk
    have h1 : g k ≤ g (k + 1) := by linarith [hgd k]
    have := hvmono (g k) (g (k + 1)) (hgnn k) h1 ((hgle (k + 1) hk).trans ht.2)
    linarith
  have hr0 : ∀ k : ℕ, k < N → 0 ≤ r k := by
    intro k hk
    rw [hr]
    have h1 := hdrop k hk
    have h2 : 0 ≤ 1 / 2 * e * (1 + θ) * (1 + (N : ℝ)) * (δ ^ 2 * ε) := by positivity
    have h3 : 0 ≤ M * ((φ (v (g k))).toReal - (φ (v (g (k + 1)))).toReal) := mul_nonneg hM0 h1
    have h4 : 0 ≤ M * (|θ - 1| * D + θ * (K * ε)) := by positivity
    show 0 ≤ 1 / 2 * e * (1 + θ) * (1 + (N : ℝ)) * (δ ^ 2 * ε)
        + M * ((φ (v (g k))).toReal - (φ (v (g (k + 1)))).toReal)
        + M * (|θ - 1| * D + θ * (K * ε))
    linarith
  have hstep : ∀ k : ℕ, k < N → b (k + 1) ≤ θ ^ 2 * b k + r k := by
    intro k hk
    have hk1 : k + 1 ≤ N := hk
    have hlt : g k < g (k + 1) := by linarith [hgd k]
    have hT1 : g (k + 1) ≤ T := (hgle (k + 1) hk1).trans ht.2
    have e1 := hu (g k) (g (k + 1)) (hgnn k) hlt hT1
    have e2 := hv (g k) (g (k + 1)) (hgnn k) hlt hT1
    unfold ExpEVIInequality at e1 e2
    rw [hgd k, ← he, ← hMdef] at e1 e2
    rw [dist_comm (v (g (k + 1))) (u (g (k + 1)))] at e2
    have hmk := hgmem k hk.le
    have hmk1 := hgmem (k + 1) hk1
    have hc : dist (v (g k)) (u (g (k + 1)))
        ≤ dist (u (g (k + 1))) (P (v (g k))) + δ * √ε := by
      have h1 := dist_triangle (v (g k)) (P (v (g k))) (u (g (k + 1)))
      rw [dist_comm (v (g k)) (P (v (g k))), dist_comm (P (v (g k))) (u (g (k + 1)))] at h1
      linarith [hPd (g k) hmk]
    have hp : dist (u (g k)) (P (v (g k))) ≤ dist (u (g k)) (v (g k)) + δ * √ε := by
      have h1 := dist_triangle (u (g k)) (v (g k)) (P (v (g k)))
      rw [dist_comm (v (g k)) (P (v (g k)))] at h1
      linarith [hPd (g k) hmk]
    have hDk : |(φ (v (g k))).toReal - (φ (u (g (k + 1)))).toReal| ≤ D := by
      rw [abs_le]
      have h1 := hEv (g k) hmk
      have h2 := hEu (g (k + 1)) hmk1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have key := comparison_step hν hNr0 he0 hM0 dist_nonneg dist_nonneg e1 e2 hc hp
      (hPφ (g k) hmk) hDk
    rw [← hθ, hηsq] at key
    rw [hb, hr]
    show 1 / 2 * dist (u (g (k + 1))) (v (g (k + 1))) ^ 2
      ≤ θ ^ 2 * (1 / 2 * dist (u (g k)) (v (g k)) ^ 2)
        + (1 / 2 * e * (1 + θ) * (1 + (N : ℝ)) * (δ ^ 2 * ε)
          + M * ((φ (v (g k))).toReal - (φ (v (g (k + 1)))).toReal)
          + M * (|θ - 1| * D + θ * (K * ε)))
    linarith
  have hb0 : b 0 ≤ 0 := by
    rw [hb]
    show 1 / 2 * dist (u (g 0)) (v (g 0)) ^ 2 ≤ 0
    rw [hg0, h0, dist_self]
    norm_num
  have hsum := recurrence_sum (sq_nonneg θ) hb0 hr0 hstep N le_rfl
  -- the sum of the remainders
  have hSr : ∑ k ∈ Finset.range N, r k
      = (N : ℝ) * (1 / 2 * e * (1 + θ) * (1 + (N : ℝ)) * (δ ^ 2 * ε))
        + M * ((φ (v (g 0))).toReal - (φ (v (g N))).toReal)
        + (N : ℝ) * (M * (|θ - 1| * D + θ * (K * ε))) := by
    rw [hr]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_range_sub' (fun k => (φ (v (g k))).toReal)]
  have hdropD : (φ (v (g 0))).toReal - (φ (v (g N))).toReal ≤ D := by
    have h1 := hEv (g 0) (hgmem 0 (Nat.zero_le N))
    have h2 := hEv (g N) (hgmem N le_rfl)
    linarith [h1.2, h2.1]
  have htot := comparison_total (δ := δ) hNr hA1 hT hl0 heA hθ0.le hθA hM0 hMA
    (abs_nonneg (θ - 1)) habs hε hD hK hdropD
  -- the weight
  have hW : max 1 (θ ^ 2) ^ N ≤ Real.exp (2 * |lam| * T + 2) := by
    have hρ : θ ≤ Real.exp (|lam| * h + ν) := by
      rw [hθ, Real.exp_add]
      have h1 : e ≤ Real.exp (|lam| * h) := by
        rw [he]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_abs lam) hh0.le)
      have h2 : 1 + ν ≤ Real.exp ν := by linarith [Real.add_one_le_exp ν]
      exact mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
    have hρ2 : max 1 (θ ^ 2) ≤ Real.exp (2 * (|lam| * h + ν)) := by
      refine max_le (Real.one_le_exp (by positivity)) ?_
      have h1 := pow_le_pow_left₀ hθ0.le hρ 2
      have h2 : Real.exp (|lam| * h + ν) ^ 2 = Real.exp (2 * (|lam| * h + ν)) := by
        rw [← Real.exp_nat_mul]
        norm_num
      linarith
    have h3 := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 (θ ^ 2))) hρ2 N
    have h4 : Real.exp (2 * (|lam| * h + ν)) ^ N = Real.exp (2 * |lam| * t + 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have h5 : (N : ℝ) * (2 * (|lam| * h + ν)) = 2 * |lam| * ((N : ℝ) * h) + 2 * (ν * (N : ℝ)) := by
        ring
      rw [h5, hNh, hν]
      ring
    have h6 : Real.exp (2 * |lam| * t + 2) ≤ Real.exp (2 * |lam| * T + 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ 2 * |lam|)
      linarith
    linarith
  have hSr0 : 0 ≤ ∑ k ∈ Finset.range N, r k :=
    Finset.sum_nonneg fun k hk => hr0 k (Finset.mem_range.1 hk)
  have hbN : b N = 1 / 2 * dist (u t) (v t) ^ 2 := by
    rw [hb]
    show 1 / 2 * dist (u (g N)) (v (g N)) ^ 2 = _
    rw [hgN]
  rw [hbN] at hsum
  rw [← hSr] at htot
  have h7 : max 1 (θ ^ 2) ^ N * ∑ k ∈ Finset.range N, r k
      ≤ Real.exp (2 * |lam| * T + 2) * ∑ k ∈ Finset.range N, r k :=
    mul_le_mul_of_nonneg_right hW hSr0
  have h8 := mul_le_mul_of_nonneg_left htot (Real.exp_pos (2 * |lam| * T + 2)).le
  unfold compConst
  rw [← hAdef]
  linarith

/-- **The choice `N = ⌈R^{1/3}⌉`** in the proof of Proposition `hk:cauchy`: for `R ≥ 1` and
`ε = C₁/R`, `N² ε + D/N + ε ≤ (5 C₁ + D) R^{-1/3}`. -/
theorem rate_choice {R C₁ D : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C₁) (hD : 0 ≤ D) :
    ((⌈R ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ) ^ 2 * (C₁ / R) + D / ((⌈R ^ (1 / 3 : ℝ)⌉₊ : ℕ) : ℝ) + C₁ / R
      ≤ (5 * C₁ + D) * R ^ (-(1 / 3) : ℝ) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = R ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hρ1 : 1 ≤ ρ := by
    rw [hρ]
    exact Real.one_le_rpow hR (by norm_num)
  have hρ0 : 0 < ρ := by linarith
  have hρ3 : ρ ^ 3 = R := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have hinv : R ^ (-(1 / 3) : ℝ) = ρ⁻¹ := by
    rw [Real.rpow_neg hR0.le, hρ]
  rw [← hρ, hinv, ← hρ3]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((⌈ρ⌉₊ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hn]
  have hn1 : ρ ≤ n := by
    rw [hn]
    exact Nat.le_ceil ρ
  have hn2 : n ≤ 2 * ρ := by
    have := Nat.ceil_lt_add_one hρ0.le
    rw [hn]
    linarith
  have hn0 : 0 < n := by linarith
  have t1 : n ^ 2 * (C₁ / ρ ^ 3) ≤ 4 * C₁ * ρ⁻¹ := by
    have h1 : n ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith
    have h2 : 0 ≤ C₁ / ρ ^ 3 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : 4 * ρ ^ 2 * (C₁ / ρ ^ 3) = 4 * C₁ * ρ⁻¹ := by
      field_simp
    linarith
  have t2 : D / n ≤ D * ρ⁻¹ := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hD hρ0 hn1
  have t3 : C₁ / ρ ^ 3 ≤ C₁ * ρ⁻¹ := by
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left hC hρ0 ?_
    nlinarith [sq_nonneg ρ]
  linarith

/-- **The rate used in Propositions `hk:cauchy` and `shk:cauchy`**: Lemma `hk:comparison`
with `ε = C₁/R`, `R ≥ 1`, `N = ⌈R^{1/3}⌉` gives
`d(u(t), v(t)) ≤ √(C(T,λ,δ,K) (5 C₁ + D)) R^{-1/6}` on `[0,T]`. -/
theorem hk_comparison_rate {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {u v : ℝ → X}
    {P : X → X} {lam T D δ K c₀ R C₁ : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R) (hC₁ : 0 ≤ C₁)
    (hK : 0 ≤ K) (h0 : u 0 = v 0)
    (hEu : ∀ t ∈ Icc (0 : ℝ) T, c₀ ≤ (φ (u t)).toReal ∧ (φ (u t)).toReal ≤ c₀ + D)
    (hEv : ∀ t ∈ Icc (0 : ℝ) T, c₀ ≤ (φ (v t)).toReal ∧ (φ (v t)).toReal ≤ c₀ + D)
    (hvmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → (φ (v t)).toReal ≤ (φ (v s)).toReal)
    (hPd : ∀ s ∈ Icc (0 : ℝ) T, dist (P (v s)) (v s) ≤ δ * √(C₁ / R))
    (hPφ : ∀ s ∈ Icc (0 : ℝ) T, (φ (P (v s))).toReal ≤ (φ (v s)).toReal + K * (C₁ / R))
    (hu : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ExpEVIInequality φ lam u (P (v s)) s t)
    (hv : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ T → ExpEVIInequality φ lam v (u t) s t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (u t) (v t) ≤ √(compConst T lam δ K * (5 * C₁ + D)) * R ^ (-(1 / 6) : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hN : 1 ≤ ⌈R ^ (1 / 3 : ℝ)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hR0 _)).ne'
  have key := hk_comparison hD (by positivity : (0 : ℝ) ≤ C₁ / R) hK h0 hEu hEv hvmono hPd
    hPφ hu hv hN ht
  have hrate := rate_choice hR hC₁ hD
  have hC := compConst_nonneg (lam := lam) (δ := δ) hT hK
  have h1 : dist (u t) (v t) ^ 2
      ≤ compConst T lam δ K * (5 * C₁ + D) * R ^ (-(1 / 3) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrate hC
    linarith
  have h2 : (R ^ (-(1 / 6) : ℝ)) ^ 2 = R ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have h3 : 0 ≤ R ^ (-(1 / 6) : ℝ) := Real.rpow_nonneg hR0.le _
  have h4 : 0 ≤ compConst T lam δ K * (5 * C₁ + D) := by positivity
  have h5 : dist (u t) (v t) ^ 2
      ≤ (√(compConst T lam δ K * (5 * C₁ + D)) * R ^ (-(1 / 6) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h4, h2]
    exact h1
  exact (abs_le_of_sq_le_sq' h5 (by positivity)).2

end EVIPaper.Sec6
