module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Slope
public import EVIPaper.Sec2.MS.Regular
public import EVIPaper.Sec2.MS.Apriori

/-!
# Section 2.4: the error estimate for initial data in `dom φ`

Paper: `sec-prelim.tex`, Theorem `prelim:MS-error`(a), first estimate `prelim:eq-MSerror`.
Source: Muratori–Savaré, arXiv:1810.03939v1, Theorem 5.9 (`thm:Error_Estimate`, uniform error
estimate for data in `Dom φ`), with `η = 0` there (exact minimisers), so that `β = -λ` and
`γ = -3λ`.

## Statement

`ms_error_estimate`: let `φ : X → (-∞, +∞]` be lower semicontinuous, `λ ≤ 0`, `S` an `EVI_λ`
flow in a set `D`, `τ > 0` with `-12 λ τ ≤ 1`, and `(Uⁿ)` a sequence in `D ∩ dom φ` with, for
all `n ≥ 0` and `d_n = d(Uⁿ, Uⁿ⁺¹)`,

* `|∂φ|(Uⁿ⁺¹) ≤ d_n / τ`                                  (\cite[Lemma 5.3]{MuS20}, `eq:5`),
* `(1 + λτ/2) d_n² / τ ≤ φ(Uⁿ) - φ(Uⁿ⁺¹)`                 (`eq:6`),
* `(1 + λτ) d_{n+1} ≤ d_n`                                (`eq:5` and the first of `eq:cap4:2a`).

Then for `u₀ ∈ D`, `t ≥ 0`, `t_τ = ⌈t/τ⌉ τ`, `σ = ∫_0^{3√(τ t_τ)} e^{λ r} dr`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + 10 (τ t_τ)^{1/4} e^{-6λ t_τ} √(φ(U⁰) - φ_σ(U⁰))`.

The three inequalities are the a priori estimates of \cite[Lemma 5.3]{MuS20} for an exact
scheme and an approximately `λ`-convex functional; like Theorem 5.5
(`prelim_MS_regular`), the theorem is stated for sequences that satisfy them, and neither
minimality nor convexity is used otherwise.

`prelim_eq_MSerror`: the same estimate for an exact scheme (Sec2 `IsMMScheme`) of a weakly
geodesically `λ`-convex functional, with a flow in a set `D ⊇ dom φ`.  This is Theorem
`prelim:MS-error`(a), first estimate; the three inequalities are supplied by
`Sec2/MS/Apriori.lean` (\cite[Lemma 5.3]{MuS20} with `η = 0`).

`prelim_eq_MSslope`: Theorem `prelim:MS-error`(a), second estimate `prelim:eq-MSslope`
(\cite[Cor. 5.6]{MuS20} with `η = 0`), for an exact scheme whose initial point has finite slope:
Theorem 5.5 (`prelim_MS_regular`) with the two inequalities supplied by `Sec2/MS/Apriori.lean`.

## Proof

As in the source, the scheme is compared with the scheme restarted from a later node `U^m`,
`m ≥ 1`, which has finite slope, and Theorem 5.5 is applied to the restarted scheme with the
initial point `U⁰` for the flow:
`d(S_t u₀, Uⁿ) ≤ d(S_t u₀, S_t U⁰) + d(S_t U⁰, U^{n+m}) + d(U^{n+m}, Uⁿ)`.
The three quantities `d(U⁰, U^m)`, `|∂φ|(U^m)`, `d(U^{n+m}, Uⁿ)` are bounded by the
Moreau–Yosida difference `G = φ(U⁰) - φ_σ(U⁰)`.

The source takes `m = ⌈√(t_τ/τ)⌉` and bounds the three quantities by Proposition 5.8, whose
proof uses sums with the weights `(1 + λτ)^k` and a recursion for the weighted energies.
Here the proposition is replaced by an unweighted argument, which needs a different choice
of the restart index:

* `ms_discrete_stability`: if `N τ ≤ (1 + λτ/2) σ` then, with `L = ∑_{k<N} d_k`,
  `L² ≤ 2σ G` and `(1 + λτ/2) ∑_{k<N} d_k² ≤ 2τ G`.  (Sum `eq:6`, use the Cauchy–Schwarz
  inequality and `φ_σ(U⁰) ≤ φ(U^N) + d²(U⁰, U^N)/(2σ)`; the condition on `N` lets the last
  term be absorbed.)
* `N = ⌊(1 + λτ/2) σ / τ⌋ ≥ 2`, and `m = j + 1` for an index `j < N` at which `d_j` is
  smallest.  Then `|∂φ|(U^m) ≤ d_j/τ` and `N d_j² ≤ ∑_{k<N} d_k²`.
* `d(U^{n+m}, Uⁿ) ≤ ∑_{k<m} d_{n+k} ≤ (1 + λτ)^{-n} L ≤ e^{-2λ t_τ} L` by the third
  inequality.
* `ms_envelope_ge`: the envelope is finite, `φ_σ(x) ≥ φ(u(T))` for `σ = ∫_0^T e^{λr} dr` and
  a solution `u` starting at `x` (the regularising estimate of \cite[Thm. 3.5]{MuS20}).
  Without this the Lean statement, in which `(φ_σ(U⁰)).toReal` is `0` when the envelope is
  `-∞`, could not be proved.
* `ms_envelope_tendsto`: `φ_σ(x) → φ(x)` as `σ ↓ 0` at every initial point of a solution.
* `ms_error_scalar`: the final numerical step.  The proof gives the constant
  `5 + 48/23 < 7.1` instead of `10` and the exponent `e^{-(9/2)λ t_τ}` instead of
  `e^{-6λ t_τ}`.

The hypotheses `τ < 1` and `D ⊆ closure (dom φ)` of the source are not used, and the space
need not be geodesic.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

/-! ### The time scale `∫_0^T e^{λ r} dr` -/

/-- `∫_0^T e^{λ r} dr = e^{λ T} M_λ(T)`, where `M_λ(T) = ∫_0^T e^{-λ r} dr`. -/
theorem integral_exp_mul_eq (lam T : ℝ) :
    ∫ r in (0 : ℝ)..T, Real.exp (lam * r) = Real.exp (lam * T) * expWeight lam T := by
  unfold expWeight
  rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := T)
    (fun x : ℝ => Real.exp (lam * x)) T
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  show Real.exp (lam * (T - r)) = Real.exp (lam * T) * Real.exp (-lam * r)
  rw [← Real.exp_add]
  congr 1
  ring

/-- `∫_0^T e^{λ r} dr ≤ T` for `λ ≤ 0`, `T ≥ 0`. -/
theorem integral_exp_mul_le {lam T : ℝ} (hlam : lam ≤ 0) (hT : 0 ≤ T) :
    ∫ r in (0 : ℝ)..T, Real.exp (lam * r) ≤ T := by
  have h : ∫ r in (0 : ℝ)..T, Real.exp (lam * r) ≤ ∫ _r in (0 : ℝ)..T, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on hT
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const (fun r hr => ?_)
    have h1 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg hlam hr.1)
    rw [Real.exp_zero] at h1
    exact h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- `T e^{λ T} ≤ ∫_0^T e^{λ r} dr` for `λ ≤ 0`, `T ≥ 0`. -/
theorem le_integral_exp_mul {lam T : ℝ} (hlam : lam ≤ 0) (hT : 0 ≤ T) :
    T * Real.exp (lam * T) ≤ ∫ r in (0 : ℝ)..T, Real.exp (lam * r) := by
  have h : ∫ _r in (0 : ℝ)..T, Real.exp (lam * T) ≤ ∫ r in (0 : ℝ)..T, Real.exp (lam * r) := by
    refine intervalIntegral.integral_mono_on hT intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r hr => ?_)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hr.2 hlam)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- `T ↦ ∫_0^T e^{λ r} dr` is non-decreasing on `[0, ∞)`. -/
theorem integral_exp_mul_mono (lam : ℝ) {T T' : ℝ} (hTT' : T ≤ T') :
    ∫ r in (0 : ℝ)..T, Real.exp (lam * r) ≤ ∫ r in (0 : ℝ)..T', Real.exp (lam * r) := by
  have hc : Continuous fun r : ℝ => Real.exp (lam * r) := by fun_prop
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (0 : ℝ) T) (hc.intervalIntegrable (μ := volume) T T')
  have h2 : 0 ≤ ∫ r in T..T', Real.exp (lam * r) :=
    intervalIntegral.integral_nonneg hTT' fun _ _ => (Real.exp_pos _).le
  linarith

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-! ### The Moreau–Yosida envelope along a solution -/

/-- **The envelope is finite along the flow** (\cite[Thm. 3.5]{MuS20}, a priori estimate
`eq:2`, in the form used at the end of the proof of \cite[Thm. 5.9]{MuS20}): for an `EVI_λ`
solution `u` starting at `x` and `T > 0`, `φ(u(T)) ≤ φ_σ(x)` with `σ = ∫_0^T e^{λ r} dr`.  In
particular `φ_σ(x) > -∞`. -/
theorem ms_envelope_ge (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {u : ℝ → X}
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) {T : ℝ} (hT : 0 < T) :
    φ (u T) ≤ moreauYosida φ (∫ r in (0 : ℝ)..T, Real.exp (lam * r)) x := by
  rw [moreauYosida_of_ne_zero φ (show (∫ r in (0 : ℝ)..T, Real.exp (lam * r)) ≠ 0 from by
    rw [integral_exp_mul_eq]
    exact (mul_pos (Real.exp_pos _) (expWeight_pos lam hT)).ne')]
  refine le_iInf fun w => ?_
  unfold mmFunctional
  rcases eq_or_lt_of_le (le_top : φ w ≤ ⊤) with htop | hw
  · rw [htop, EReal.top_add_coe]
    exact le_top
  have hw' : w ∈ dom φ := hw
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom T hT), ← coe_toReal_of_mem_dom hbot hw',
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h := hu.energy_le_of_startsAt hbot hlsc hx hw' hT
  have hM : 0 < expWeight lam T := expWeight_pos lam hT
  have hE : 0 < Real.exp (lam * T) := Real.exp_pos _
  rw [integral_exp_mul_eq]
  have e : dist x w ^ 2 / (2 * (Real.exp (lam * T) * expWeight lam T))
      = Real.exp (-lam * T) * dist x w ^ 2 / (2 * expWeight lam T) := by
    have h1 : Real.exp (-lam * T) = (Real.exp (lam * T))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h1]
    field_simp
  rw [e]
  exact h

/-- The defining inequality of the envelope in real numbers, when the envelope is finite:
`φ_σ(x) ≤ φ(y) + d²(x,y)/(2σ)`. -/
theorem moreauYosida_toReal_le (hbot : NeverBot φ) {σ : ℝ} {x y : X}
    (hfin : moreauYosida φ σ x ≠ ⊥) (hx : x ∈ dom φ) (hy : y ∈ dom φ) (hσ : σ ≠ 0) :
    (moreauYosida φ σ x).toReal ≤ (φ y).toReal + dist x y ^ 2 / (2 * σ) := by
  have h := moreauYosida_le_mmFunctional φ σ x y hσ
  unfold mmFunctional at h
  have htop : moreauYosida φ σ x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (moreauYosida_le φ σ x) hx)
  rw [← EReal.coe_toReal htop hfin, ← coe_toReal_of_mem_dom hbot hy, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  exact h

/-- **The envelope converges at every initial point of a solution**: if an `EVI_λ` solution
starts at `x`, then `φ_σ(x) → φ(x)` as `σ ↓ 0`.  (By `ms_envelope_ge` with `T = 1` the
functional has the quadratic lower bound `φ(y) ≥ φ(u(1)) - d²(x,y)/(2σ₁)`,
`σ₁ = ∫_0^1 e^{λ r} dr`, and Lemma `prelim:envelope` applies.)  Consequently, for `U⁰ = u₀`
the right-hand side of `prelim:eq-MSerror` tends to zero as `τ ↓ 0`, for each `t`. -/
theorem ms_envelope_tendsto (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {u : ℝ → X}
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) :
    Tendsto (fun σ : ℝ => moreauYosida φ σ x) (𝓝[>] (0 : ℝ)) (𝓝 (φ x)) := by
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℝ, σ₁ = ∫ r in (0 : ℝ)..1, Real.exp (lam * r) := ⟨_, rfl⟩
  have hσ₁pos : 0 < σ₁ := by
    rw [hσ₁]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ => Real.exp_pos _) one_pos
  have h1 := ms_envelope_ge hbot hlsc hu hx one_pos
  rw [← hσ₁] at h1
  refine prelim_envelope_tendsto hlsc (a := -(φ (u 1)).toReal) (b := 1 / (2 * σ₁))
    (by positivity) (fun y => ?_)
  have h2 := h1.trans (moreauYosida_le_mmFunctional φ σ₁ x y hσ₁pos.ne')
  unfold mmFunctional at h2
  rcases eq_or_lt_of_le (le_top : φ y ≤ ⊤) with htop | hy
  · rw [htop]
    exact le_top
  have hy' : y ∈ dom φ := hy
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom 1 one_pos), ← coe_toReal_of_mem_dom hbot hy',
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  rw [← coe_toReal_of_mem_dom hbot hy', EReal.coe_le_coe_iff]
  have e : 1 / (2 * σ₁) * dist x y ^ 2 = dist x y ^ 2 / (2 * σ₁) := by ring
  linarith

/-! ### Discrete stability -/

/-- **Discrete stability in terms of the envelope** (replaces \cite[Prop. 5.8]{MuS20},
estimate `mm-c-1`).  Let `d_k ≥ 0` be the step lengths and `f_k` the energies of a sequence,
with `a d_k²/τ ≤ f_k - f_{k+1}` (`a > 0`), let `N τ ≤ a σ`, and let `e ≤ f_N + L²/(2σ)` for
`L = ∑_{k<N} d_k` (this holds for `e = φ_σ(U⁰)`).  Then `L² ≤ 2σ (f_0 - e)` and
`a ∑_{k<N} d_k² ≤ 2τ (f_0 - e)`. -/
theorem ms_discrete_stability {d f : ℕ → ℝ} {τ a σ e : ℝ} {N : ℕ} (hτ : 0 < τ) (ha : 0 < a)
    (hσ : 0 < σ) (hE : ∀ k, a * (d k ^ 2 / τ) ≤ f k - f (k + 1)) (hN : (N : ℝ) * τ ≤ a * σ)
    (henv : e ≤ f N + (∑ k ∈ Finset.range N, d k) ^ 2 / (2 * σ)) :
    (∑ k ∈ Finset.range N, d k) ^ 2 ≤ 2 * σ * (f 0 - e) ∧
      a * ∑ k ∈ Finset.range N, d k ^ 2 ≤ 2 * τ * (f 0 - e) := by
  -- Step 1: the telescoped energy inequality
  have hsum : ∀ n : ℕ, a * ∑ k ∈ Finset.range n, d k ^ 2 ≤ τ * (f 0 - f n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h2 : a * d n ^ 2 ≤ τ * (f n - f (n + 1)) := by
        have h3 := mul_le_mul_of_nonneg_left (hE n) hτ.le
        have e1 : τ * (a * (d n ^ 2 / τ)) = a * d n ^ 2 := by field_simp
        rw [e1] at h3
        exact h3
      linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ k ∈ Finset.range N, d k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ k ∈ Finset.range N, d k ^ 2 := ⟨_, rfl⟩
  have hs := hsum N
  rw [← hL] at henv ⊢
  rw [← hQ] at hs ⊢
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  -- Step 2: the Cauchy–Schwarz inequality
  have hCS : L ^ 2 ≤ N * Q := by
    have h3 : (∑ i ∈ Finset.range N, d i) ^ 2
        ≤ (Finset.range N).card * ∑ i ∈ Finset.range N, d i ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [Finset.card_range] at h3
    rw [hL, hQ]
    exact h3
  have hg0 : 0 ≤ f 0 - f N := by
    have h3 : 0 ≤ a * Q := mul_nonneg ha.le hQ0
    have h4 : τ * 0 ≤ τ * (f 0 - f N) := by linarith
    exact le_of_mul_le_mul_left h4 hτ
  -- Step 3: `L² ≤ σ (f_0 - f_N)`
  have hLσ : L ^ 2 ≤ σ * (f 0 - f N) := by
    have h5 : a * L ^ 2 ≤ a * (σ * (f 0 - f N)) := by
      calc a * L ^ 2 ≤ a * (N * Q) := mul_le_mul_of_nonneg_left hCS ha.le
        _ = N * (a * Q) := by ring
        _ ≤ N * (τ * (f 0 - f N)) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
        _ = (N * τ) * (f 0 - f N) := by ring
        _ ≤ (a * σ) * (f 0 - f N) := mul_le_mul_of_nonneg_right hN hg0
        _ = a * (σ * (f 0 - f N)) := by ring
    exact le_of_mul_le_mul_left h5 ha
  -- Step 4: absorb the distance term of the envelope
  have hdrop : f 0 - f N ≤ 2 * (f 0 - e) := by
    have h6 : L ^ 2 / (2 * σ) ≤ (f 0 - f N) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : (f 0 - f N) / 2 * (2 * σ) = σ * (f 0 - f N) := by ring
      rw [e2]
      exact hLσ
    linarith
  constructor
  · calc L ^ 2 ≤ σ * (f 0 - f N) := hLσ
      _ ≤ σ * (2 * (f 0 - e)) := mul_le_mul_of_nonneg_left hdrop hσ.le
      _ = 2 * σ * (f 0 - e) := by ring
  · calc a * Q ≤ τ * (f 0 - f N) := hs
      _ ≤ τ * (2 * (f 0 - e)) := mul_le_mul_of_nonneg_left hdrop hτ.le
      _ = 2 * τ * (f 0 - e) := by ring

/-! ### The final numerical step -/

/-- **The numerical simplification at the end of the proof of \cite[Thm. 5.9]{MuS20}.**
With `β = -λ ≥ 0`, `s = √(τ t_τ) ≤ T = t_τ`, `G` the Moreau–Yosida difference, `L` the length
of the first `N` steps and `ς` the slope at the restart node:
if `L² ≤ 6 s G` and `s ς² ≤ (576/529) G e^{3βs}` then
`e^{βT} L + 2 s e^{3βT} ς + e^{2βT} L ≤ 10 √s e^{6βT} √G`.
(The proof gives `(5 + 48/23) √s e^{(9/2)βT} √G`.) -/
theorem ms_error_scalar {β s T G L ς : ℝ} (hβ : 0 ≤ β) (hs : 0 < s) (hsT : s ≤ T) (hG : 0 ≤ G)
    (hL0 : 0 ≤ L) (hL : L ^ 2 ≤ 6 * s * G)
    (hς : s * ς ^ 2 ≤ 576 / 529 * G * Real.exp (3 * β * s)) :
    Real.exp (β * T) * L + 2 * s * Real.exp (3 * β * T) * ς + Real.exp (2 * β * T) * L
      ≤ 10 * Real.sqrt s * Real.exp (6 * β * T) * Real.sqrt G := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt s := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.sqrt G := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact Real.sqrt_pos.2 hs
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Real.sqrt_nonneg _
  have ha2 : a ^ 2 = s := by
    rw [ha]
    exact Real.sq_sqrt hs.le
  have hg2 : g ^ 2 = G := by
    rw [hg]
    exact Real.sq_sqrt hG
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (3 / 2 * β * s) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact Real.exp_pos _
  have hw2 : w ^ 2 = Real.exp (3 * β * s) := by
    rw [hw, sq, ← Real.exp_add]
    congr 1
    ring
  rw [← ha, ← hg]
  have hag : 0 ≤ a * g := mul_nonneg ha0.le hg0
  have hgw : 0 ≤ g * w := mul_nonneg hg0 hw0.le
  -- `L ≤ (5/2) √s √G`
  have h1 : L ≤ 5 / 2 * (a * g) := by
    have h2 : L ^ 2 ≤ (5 / 2 * (a * g)) ^ 2 := by
      have e1 : (5 / 2 * (a * g)) ^ 2 = 25 / 4 * (a ^ 2 * g ^ 2) := by ring
      rw [e1, ha2, hg2]
      have h3 : 0 ≤ s * G := mul_nonneg hs.le hG
      linarith
    exact (abs_le_of_sq_le_sq' h2 (by positivity)).2
  -- `√s ς ≤ (24/23) √G e^{(3/2)βs}`
  have h3 : a * ς ≤ 24 / 23 * (g * w) := by
    have h4 : (a * ς) ^ 2 ≤ (24 / 23 * (g * w)) ^ 2 := by
      have e1 : (a * ς) ^ 2 = s * ς ^ 2 := by rw [mul_pow, ha2]
      have e2 : (24 / 23 * (g * w)) ^ 2 = 576 / 529 * G * Real.exp (3 * β * s) := by
        rw [← hg2, ← hw2]
        ring
      rw [e1, e2]
      exact hς
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  -- the exponentials
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (6 * β * T) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  have hT0 : 0 ≤ T := hs.le.trans hsT
  have hβT : 0 ≤ β * T := mul_nonneg hβ hT0
  have hE1 : Real.exp (β * T) ≤ E := by
    rw [hE]
    exact Real.exp_le_exp.2 (by linarith)
  have hE2 : Real.exp (2 * β * T) ≤ E := by
    rw [hE]
    exact Real.exp_le_exp.2 (by linarith)
  have hE3 : Real.exp (3 * β * T) * w ≤ E := by
    rw [hE, hw, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : β * s ≤ β * T := mul_le_mul_of_nonneg_left hsT hβ
    linarith
  rw [← hE]
  have hexp3 : 0 < Real.exp (3 * β * T) := Real.exp_pos _
  have t2 : 2 * s * Real.exp (3 * β * T) * ς ≤ 48 / 23 * (a * g) * E := by
    calc 2 * s * Real.exp (3 * β * T) * ς
        = 2 * a * Real.exp (3 * β * T) * (a * ς) := by
          rw [← ha2]
          ring
      _ ≤ 2 * a * Real.exp (3 * β * T) * (24 / 23 * (g * w)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 48 / 23 * (a * g) * (Real.exp (3 * β * T) * w) := by ring
      _ ≤ 48 / 23 * (a * g) * E := mul_le_mul_of_nonneg_left hE3 (by positivity)
  have t1 : Real.exp (β * T) * L ≤ E * (5 / 2 * (a * g)) := mul_le_mul hE1 h1 hL0 hE0.le
  have t3 : Real.exp (2 * β * T) * L ≤ E * (5 / 2 * (a * g)) := mul_le_mul hE2 h1 hL0 hE0.le
  have hEag : 0 ≤ a * g * E := mul_nonneg hag hE0.le
  nlinarith [t1, t2, t3, hEag]


/-! ### The restart index and the distance to the restarted scheme -/

/-- `1 ≤ (1 + λτ)^n e^{-2λ nτ}` for `-1/12 ≤ λτ ≤ 0`. -/
theorem one_le_pow_mul_exp_neg {lam τ : ℝ} (hx : -1 / 12 ≤ lam * τ) (hx0 : lam * τ ≤ 0)
    (n : ℕ) : 1 ≤ (1 + lam * τ) ^ n * Real.exp (2 * -lam * ((n : ℝ) * τ)) := by
  have h0 := one_le_one_sub_pow_mul_exp_pow (x := -lam * τ) (by linarith) (by linarith) n
  have e0 : (1 : ℝ) - -lam * τ = 1 + lam * τ := by ring
  rw [e0] at h0
  have e1 : Real.exp (2 * -lam * ((n : ℝ) * τ)) = Real.exp (2 * (-lam * τ)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e1]
  exact h0

/-- **The restart index.**  Under the hypotheses of `ms_discrete_stability` for every index
(`23/24 ≤ a`, `σ ≥ (9/4) τ`, and `e ≤ f_k + (∑_{i<k} d_i)²/(2σ)` for all `k`), there are
`j < N` with `(∑_{k<N} d_k)² ≤ 2σ (f_0 - e)` and `(529/864) σ (d_j/τ)² ≤ 2 (f_0 - e)`:
take `N = ⌊aσ/τ⌋ ≥ 2` and `j` an index at which `d_j` is smallest among the first `N`
steps. -/
theorem ms_restart {d f : ℕ → ℝ} {τ a σ e : ℝ} (hτ : 0 < τ) (ha : 23 / 24 ≤ a)
    (hσ : 9 / 4 * τ ≤ σ) (hE : ∀ k, a * (d k ^ 2 / τ) ≤ f k - f (k + 1))
    (henv : ∀ k, e ≤ f k + (∑ i ∈ Finset.range k, d i) ^ 2 / (2 * σ)) :
    ∃ N j : ℕ, j < N ∧ (∑ k ∈ Finset.range N, d k) ^ 2 ≤ 2 * σ * (f 0 - e) ∧
      529 / 864 * σ * (d j / τ) ^ 2 ≤ 2 * (f 0 - e) := by
  have ha0 : 0 < a := by linarith
  have hσpos : 0 < σ := by linarith
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌊a * σ / τ⌋₊ := ⟨_, rfl⟩
  have haσ : 2 * τ ≤ a * σ := by
    have h1 : 23 / 24 * σ ≤ a * σ := mul_le_mul_of_nonneg_right ha hσpos.le
    linarith
  have hNle : (N : ℝ) * τ ≤ a * σ := by
    have h1 : (N : ℝ) ≤ a * σ / τ := by
      rw [hNdef]
      exact Nat.floor_le (div_nonneg (mul_nonneg ha0.le hσpos.le) hτ.le)
    rwa [le_div_iff₀ hτ] at h1
  have hNgt : a * σ < ((N : ℝ) + 1) * τ := by
    have h1 : a * σ / τ < (N : ℝ) + 1 := by
      rw [hNdef]
      exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hτ] at h1
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : ((2 : ℕ) : ℝ) ≤ a * σ / τ := by
      rw [le_div_iff₀ hτ]
      push_cast
      exact haσ
    have h2 : 2 ≤ N := by
      rw [hNdef]
      exact Nat.le_floor h1
    exact_mod_cast h2
  have hNpos : 0 < N := by
    have h1 : (0 : ℝ) < N := by linarith
    exact_mod_cast h1
  obtain ⟨hstab1, hstab2⟩ := ms_discrete_stability hτ ha0 hσpos hE hNle (henv N)
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range N) (fun k => d k ^ 2)
    (Finset.nonempty_range_iff.2 hNpos.ne')
  refine ⟨N, j, Finset.mem_range.1 hjmem, hstab1, ?_⟩
  have hmin : (N : ℝ) * d j ^ 2 ≤ ∑ k ∈ Finset.range N, d k ^ 2 := by
    have h1 := Finset.card_nsmul_le_sum (Finset.range N) (fun k => d k ^ 2) (d j ^ 2) hjmin
    rw [Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have h1 : a * ((N : ℝ) * τ) * (d j / τ) ^ 2 ≤ 2 * (f 0 - e) := by
    have h2 : a * ((N : ℝ) * d j ^ 2) ≤ 2 * τ * (f 0 - e) :=
      (mul_le_mul_of_nonneg_left hmin ha0.le).trans hstab2
    have e1 : a * ((N : ℝ) * τ) * (d j / τ) ^ 2 = a * ((N : ℝ) * d j ^ 2) / τ := by
      field_simp
    rw [e1, div_le_iff₀ hτ]
    linarith
  have h3 : 23 / 36 * σ ≤ (N : ℝ) * τ := by
    have h4 : 2 / 3 * (((N : ℝ) + 1) * τ) ≤ (N : ℝ) * τ := by
      have h5 := mul_le_mul_of_nonneg_right
        (by linarith : 2 / 3 * ((N : ℝ) + 1) ≤ (N : ℝ)) hτ.le
      linarith
    have h5 : 23 / 24 * σ ≤ a * σ := mul_le_mul_of_nonneg_right ha hσpos.le
    linarith
  have h7 : 23 / 24 * (23 / 36 * σ) ≤ a * ((N : ℝ) * τ) :=
    mul_le_mul ha h3 (by positivity) ha0.le
  have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg (d j / τ))
  linarith

/-- **Distance between the scheme and the restarted scheme** (replaces
\cite[Prop. 5.8]{MuS20}, estimate `mm-c-2`): if `q d_{k+1} ≤ d_k` for all `k`, `q ≥ 0`, then
`qⁿ d(Uⁿ, U^{n+m}) ≤ ∑_{k<m} d_k`. -/
theorem ms_shift_dist {U : ℕ → X} {q : ℝ} (hq : 0 ≤ q)
    (hD : ∀ k, q * dist (U (k + 1)) (U (k + 2)) ≤ dist (U k) (U (k + 1))) (n m : ℕ) :
    q ^ n * dist (U n) (U (n + m)) ≤ ∑ k ∈ Finset.range m, dist (U k) (U (k + 1)) := by
  have hpow : ∀ i k : ℕ,
      q ^ i * dist (U (i + k)) (U (i + k + 1)) ≤ dist (U k) (U (k + 1)) := by
    intro i
    induction i with
    | zero =>
      intro k
      simp
    | succ i ih =>
      intro k
      have h2 := mul_le_mul_of_nonneg_left (hD (i + k)) (pow_nonneg hq i)
      have e1 : i + 1 + k = i + k + 1 := by omega
      rw [e1, pow_succ, mul_assoc]
      exact h2.trans (ih k)
  have h1 : dist (U n) (U (n + m))
      ≤ ∑ k ∈ Finset.range m, dist (U (n + k)) (U (n + k + 1)) :=
    dist_le_range_sum_dist (fun k => U (n + k)) m
  calc q ^ n * dist (U n) (U (n + m))
      ≤ q ^ n * ∑ k ∈ Finset.range m, dist (U (n + k)) (U (n + k + 1)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hq n)
    _ = ∑ k ∈ Finset.range m, q ^ n * dist (U (n + k)) (U (n + k + 1)) := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range m, dist (U k) (U (k + 1)) := Finset.sum_le_sum fun k _ => hpow n k

/-! ### Theorem 5.9 -/

/-- **\cite[Thm. 5.9]{MuS20} with `η = 0`** (Theorem `prelim:MS-error`(a), first estimate
`prelim:eq-MSerror`), for a sequence satisfying the a priori estimates of
\cite[Lemma 5.3]{MuS20}.  Let `φ : X → (-∞, +∞]` be lower semicontinuous, `λ ≤ 0`, `S` an
`EVI_λ` flow in `D`, `τ > 0`, `-12 λ τ ≤ 1`, and `(Uⁿ)` a sequence in `D ∩ dom φ` with
`|∂φ|(Uⁿ⁺¹) ≤ d_n/τ`, `(1 + λτ/2) d_n²/τ ≤ φ(Uⁿ) - φ(Uⁿ⁺¹)`, `(1 + λτ) d_{n+1} ≤ d_n`,
`d_n = d(Uⁿ, Uⁿ⁺¹)`.  Then for `u₀ ∈ D`, `t ≥ 0`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + 10 (τ t_τ)^{1/4} e^{-6λ t_τ} √(φ(U⁰) - φ_σ(U⁰))`,
`t_τ = ⌈t/τ⌉ τ`, `σ = ∫_0^{3√(τ t_τ)} e^{λ r} dr`. -/
theorem ms_error_estimate (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    {D : Set X} {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → X} (hUD : ∀ n, U n ∈ D) (hUdom : ∀ n, U n ∈ dom φ)
    (hslope : ∀ n, metricSlope φ (U (n + 1)) ≤ ((dist (U n) (U (n + 1)) / τ : ℝ) : EReal))
    (henergy : ∀ n, (1 + lam * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ)
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal)
    (hstep : ∀ n, (1 + lam * τ) * dist (U (n + 1)) (U (n + 2)) ≤ dist (U n) (U (n + 1)))
    {u₀ : X} (hu₀ : u₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t) ≤ Real.exp (-lam * t) * dist u₀ (U 0)
      + 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
        * Real.exp (-6 * lam * ((⌈t / τ⌉₊ : ℝ) * τ))
        * Real.sqrt ((φ (U 0)).toReal - (moreauYosida φ
            (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)), Real.exp (lam * r))
            (U 0)).toReal) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈t / τ⌉₊ := ⟨_, rfl⟩
  have hpc : piecewiseConstant τ U t = U n := by
    rw [hn]
    rfl
  rw [hpc, ← hn]
  -- the flow
  have hmap0 : ∀ x ∈ D, S 0 x = x := hS.map_zero
  have T1 : dist (S t u₀) (S t (U 0)) ≤ Real.exp (-lam * t) * dist u₀ (U 0) :=
    evi_flow_contraction hS hu₀ (hUD 0) ht
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · -- `t = 0`
    subst hn0
    have ht0 : t = 0 := by
      have h1 : t / τ ≤ 0 := Nat.ceil_eq_zero.1 hn.symm
      have h2 := (div_le_iff₀ hτ).1 h1
      rw [zero_mul] at h2
      exact le_antisymm h2 ht
    subst ht0
    have h0 : dist (S 0 u₀) (U 0) = dist u₀ (U 0) := by rw [hmap0 u₀ hu₀]
    have h1 : Real.exp (-lam * 0) = 1 := by rw [mul_zero, Real.exp_zero]
    rw [h0, h1, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le) (Real.sqrt_nonneg _))
  -- `t > 0`: the times `T = t_τ` and `s = √(τ t_τ)`
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = (n : ℝ) * τ := ⟨_, rfl⟩
  rw [← hTdef]
  have htT : t ≤ T := by
    have h3 : t / τ ≤ (n : ℝ) := by
      rw [hn]
      exact Nat.le_ceil _
    rw [hTdef]
    rwa [div_le_iff₀ hτ] at h3
  have hTt : T - t ≤ τ := by
    have h3 : (n : ℝ) < t / τ + 1 := by
      rw [hn]
      exact Nat.ceil_lt_add_one (div_nonneg ht hτ.le)
    have h4 : (n : ℝ) * τ < (t / τ + 1) * τ := mul_lt_mul_of_pos_right h3 hτ
    have e1 : (t / τ + 1) * τ = t + τ := by field_simp
    rw [hTdef]
    linarith only [h4, e1]
  have hτT : τ ≤ T := by
    have h3 := mul_le_mul_of_nonneg_right hn1 hτ.le
    rw [hTdef]
    linarith only [h3]
  have hT0 : 0 < T := lt_of_lt_of_le hτ hτT
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (τ * T) := ⟨_, rfl⟩
  rw [← hsdef]
  have hs_τ : τ ≤ s := by
    rw [hsdef, Real.le_sqrt' hτ, sq]
    exact mul_le_mul_of_nonneg_left hτT hτ.le
  have hs_T : s ≤ T := by
    rw [hsdef, Real.sqrt_le_left hT0.le, sq]
    exact mul_le_mul_of_nonneg_right hτT hT0.le
  have hs0 : 0 < s := lt_of_lt_of_le hτ hs_τ
  have hrpow : (τ * T) ^ (1 / 4 : ℝ) = Real.sqrt s := by
    rw [hsdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_nonneg hτ.le hT0.le)]
    norm_num
  -- the parameter `σ` of the envelope
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∫ r in (0 : ℝ)..3 * s, Real.exp (lam * r) := ⟨_, rfl⟩
  rw [← hσdef]
  have h3s : 0 < 3 * s := by linarith only [hs0]
  have hσle : σ ≤ 3 * s := by
    rw [hσdef]
    exact integral_exp_mul_le hlam h3s.le
  obtain ⟨w', hw'⟩ : ∃ w' : ℝ, w' = Real.exp (lam * (3 * s)) := ⟨_, rfl⟩
  have hσge : 3 * s * w' ≤ σ := by
    rw [hσdef, hw']
    exact le_integral_exp_mul hlam h3s.le
  have hx : -1 / 12 ≤ lam * τ := by linarith only [hsmall]
  have hx0 : lam * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hτ.le
  have hσge' : 9 / 4 * τ ≤ σ := by
    have h1 : ∫ r in (0 : ℝ)..3 * τ, Real.exp (lam * r) ≤ σ := by
      rw [hσdef]
      exact integral_exp_mul_mono lam (by linarith only [hs_τ])
    have h2 := le_integral_exp_mul hlam (by positivity : (0 : ℝ) ≤ 3 * τ)
    have h3 : 1 + lam * (3 * τ) ≤ Real.exp (lam * (3 * τ)) := by
      have := Real.add_one_le_exp (lam * (3 * τ))
      linarith only [this]
    have h4 : 3 * τ * (1 + lam * (3 * τ)) ≤ 3 * τ * Real.exp (lam * (3 * τ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 3 * τ * (3 / 4) ≤ 3 * τ * (1 + lam * (3 * τ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hx]) (by positivity)
    linarith only [h1, h2, h4, h5]
  have hσpos : 0 < σ := by linarith only [hσge', hτ]
  -- the envelope is finite
  have hfin : moreauYosida φ σ (U 0) ≠ ⊥ := by
    have h1 := ms_envelope_ge hbot hlsc (hS.solution _ (hUD 0)) (hS.startsAt _ (hUD 0)) h3s
    rw [← hσdef] at h1
    intro hb
    rw [hb] at h1
    exact hbot _ (le_bot_iff.1 h1)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (moreauYosida φ σ (U 0)).toReal := ⟨_, rfl⟩
  rw [← he]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun k => (φ (U k)).toReal := ⟨_, rfl⟩
  have hfv : ∀ k, f k = (φ (U k)).toReal := fun k => by rw [hf]
  rw [← hfv 0]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = fun k => dist (U k) (U (k + 1)) := ⟨_, rfl⟩
  have hdv : ∀ k, d k = dist (U k) (U (k + 1)) := fun k => by rw [hd]
  have hd0 : ∀ k, 0 ≤ d k := fun k => by
    rw [hdv]
    exact dist_nonneg
  have hpath : ∀ m : ℕ, dist (U 0) (U m) ≤ ∑ k ∈ Finset.range m, d k := fun m => by
    rw [hd]
    exact dist_le_range_sum_dist U m
  have henv : ∀ k, e ≤ f k + (∑ i ∈ Finset.range k, d i) ^ 2 / (2 * σ) := fun k => by
    have h1 : e ≤ f k + dist (U 0) (U k) ^ 2 / (2 * σ) := by
      rw [he, hfv]
      exact moreauYosida_toReal_le hbot hfin (hUdom 0) (hUdom k) hσpos.ne'
    have h2 : dist (U 0) (U k) ^ 2 ≤ (∑ i ∈ Finset.range k, d i) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hpath k) 2
    have h3 : dist (U 0) (U k) ^ 2 / (2 * σ) ≤ (∑ i ∈ Finset.range k, d i) ^ 2 / (2 * σ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    linarith only [h1, h3]
  have he0 : e ≤ f 0 := by
    have h1 := henv 0
    simpa using h1
  -- the restart index `m = j + 1`
  have hE : ∀ k, (1 + lam * τ / 2) * (d k ^ 2 / τ) ≤ f k - f (k + 1) := fun k => by
    rw [hdv k, hfv k, hfv (k + 1)]
    exact henergy k
  obtain ⟨N, j, hjN, hstab1, hstab3⟩ :=
    ms_restart hτ (by linarith only [hx] : 23 / 24 ≤ 1 + lam * τ / 2) hσge' hE henv
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ k ∈ Finset.range N, d k := ⟨_, rfl⟩
  rw [← hL] at hstab1
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = f 0 - e := ⟨_, rfl⟩
  rw [← hG] at hstab1 hstab3 ⊢
  have hG0 : 0 ≤ G := by
    rw [hG]
    linarith only [he0]
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact Finset.sum_nonneg fun k _ => hd0 k
  have hL2 : L ^ 2 ≤ 6 * s * G := by
    calc L ^ 2 ≤ 2 * σ * G := hstab1
      _ ≤ 2 * (3 * s) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσle (by norm_num)) hG0
      _ = 6 * s * G := by ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = j + 1 := ⟨_, rfl⟩
  have hmN : m ≤ N := by omega
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = d j / τ := ⟨_, rfl⟩
  rw [← hς] at hstab3
  have hςbound : s * ς ^ 2 ≤ 576 / 529 * G * Real.exp (3 * -lam * s) := by
    have hw'0 : 0 < w' := by
      rw [hw']
      exact Real.exp_pos _
    have h6 : 529 / 864 * (3 * s * w') * ς ^ 2 ≤ 529 / 864 * σ * ς ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσge (by norm_num)) (sq_nonneg ς)
    have h8 : s * ς ^ 2 * w' ≤ 576 / 529 * G := by linarith only [h6, hstab3]
    have hinv : w' * Real.exp (3 * -lam * s) = 1 := by
      rw [hw', ← Real.exp_add]
      have e2 : lam * (3 * s) + 3 * -lam * s = 0 := by ring
      rw [e2, Real.exp_zero]
    calc s * ς ^ 2 = s * ς ^ 2 * (w' * Real.exp (3 * -lam * s)) := by rw [hinv, mul_one]
      _ = s * ς ^ 2 * w' * Real.exp (3 * -lam * s) := by ring
      _ ≤ 576 / 529 * G * Real.exp (3 * -lam * s) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
  have hslm : (metricSlope φ (U m)).toReal ≤ ς := by
    have h1 : metricSlope φ (U m) ≤ ((ς : ℝ) : EReal) := by
      rw [hm, hς, hdv j]
      exact hslope j
    exact metricSlope_toReal_le h1
  have hsumm : ∑ k ∈ Finset.range m, d k ≤ L := by
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN) (fun k _ _ => hd0 k)
  have hLm : dist (U 0) (U m) ≤ L := (hpath m).trans hsumm
  -- Theorem 5.5 for the scheme restarted at `U^m`
  have hVfin : ∀ k, metricSlope φ (U (k + m)) < ⊤ := fun k => by
    have e1 : k + m = (k + j) + 1 := by omega
    rw [e1]
    exact lt_of_le_of_lt (hslope (k + j)) (EReal.coe_lt_top _)
  have hV1 : ∀ k, τ * (metricSlope φ (U (k + 1 + m))).toReal ^ 2
      ≤ dist (U (k + m)) (U (k + 1 + m)) ^ 2 / τ := fun k => by
    have e1 : k + 1 + m = (k + m) + 1 := by omega
    rw [e1]
    exact tau_mul_metricSlope_sq_le hτ (hslope (k + m))
  have hV2 : ∀ k, (1 + lam * τ / 2) * (dist (U (k + m)) (U (k + 1 + m)) ^ 2 / τ)
      ≤ (φ (U (k + m))).toReal - (φ (U (k + 1 + m))).toReal := fun k => by
    have e1 : k + 1 + m = (k + m) + 1 := by omega
    rw [e1]
    exact henergy (k + m)
  have hreg : dist (S t (U 0)) (U (n + m)) ≤ Real.exp (-lam * t) * dist (U 0) (U m)
      + (s + (T - t)) * Real.exp (-3 * lam * T) * (metricSlope φ (U m)).toReal := by
    have h : dist (S t (U 0)) (U (⌈t / τ⌉₊ + m)) ≤ Real.exp (-lam * t) * dist (U 0) (U (0 + m))
        + (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t))
          * Real.exp (-3 * lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * (metricSlope φ (U (0 + m))).toReal :=
      prelim_MS_regular hbot hlsc hlam hS hτ hsmall (U := fun k => U (k + m))
        (fun k => hUD _) (fun k => hUdom _) hVfin hV1 hV2 (hUD 0) ht
    rw [← hn, ← hTdef, ← hsdef, zero_add] at h
    exact h
  -- the distance between the scheme and the restarted scheme
  have hshift : dist (U (n + m)) (U n) ≤ Real.exp (2 * -lam * T) * L := by
    have h1 := ms_shift_dist (U := U) (by linarith only [hx] : (0 : ℝ) ≤ 1 + lam * τ) hstep n m
    have h2 : (1 + lam * τ) ^ n * dist (U n) (U (n + m)) ≤ L := by
      rw [hd] at hsumm
      exact h1.trans hsumm
    have h5 := one_le_pow_mul_exp_neg hx hx0 n
    rw [← hTdef] at h5
    have hE0 : 0 < Real.exp (2 * -lam * T) := Real.exp_pos _
    rw [dist_comm]
    calc dist (U n) (U (n + m)) = 1 * dist (U n) (U (n + m)) := (one_mul _).symm
      _ ≤ (1 + lam * τ) ^ n * Real.exp (2 * -lam * T) * dist (U n) (U (n + m)) :=
          mul_le_mul_of_nonneg_right h5 dist_nonneg
      _ = Real.exp (2 * -lam * T) * ((1 + lam * τ) ^ n * dist (U n) (U (n + m))) := by ring
      _ ≤ Real.exp (2 * -lam * T) * L := mul_le_mul_of_nonneg_left h2 hE0.le
  -- conclusion
  have htri := dist_triangle4 (S t u₀) (S t (U 0)) (U (n + m)) (U n)
  have hscal := ms_error_scalar (β := -lam) (T := T) (by linarith only [hlam]) hs0 hs_T hG0 hL0
    hL2 hςbound
  have hexp_t : Real.exp (-lam * t) ≤ Real.exp (-lam * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by linarith only [hlam]))
  have c1 : Real.exp (-lam * t) * dist (U 0) (U m) ≤ Real.exp (-lam * T) * L :=
    mul_le_mul hexp_t hLm dist_nonneg (Real.exp_pos _).le
  have c2 : (s + (T - t)) * Real.exp (-3 * lam * T) * (metricSlope φ (U m)).toReal
      ≤ 2 * s * Real.exp (3 * -lam * T) * ς := by
    have e1 : -3 * lam * T = 3 * -lam * T := by ring
    rw [e1]
    have h1 : s + (T - t) ≤ 2 * s := by linarith only [hTt, hs_τ]
    have h2 : (s + (T - t)) * Real.exp (3 * -lam * T) ≤ 2 * s * Real.exp (3 * -lam * T) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact mul_le_mul h2 hslm (EReal.toReal_nonneg (metricSlope_nonneg φ _))
      (mul_nonneg (by linarith only [hs0]) (Real.exp_pos _).le)
  have e6 : -6 * lam * T = 6 * -lam * T := by ring
  rw [hrpow, e6]
  linarith only [htri, T1, hreg, hshift, hscal, c1, c2]

/-- **Theorem `prelim:MS-error`(a), first estimate `prelim:eq-MSerror`**
(\cite[Thm. 5.9]{MuS20} with `η = 0`).  Let `λ ≤ 0`, let `φ : X → (-∞, +∞]` be lower
semicontinuous and weakly geodesically `λ`-convex, let `S` be an `EVI_λ` flow in a set
`D ⊇ dom φ`, and let `U` be an exact minimizing movement scheme with step `τ > 0`,
`-12 λ τ ≤ 1`.  Then for `u₀ ∈ D`, `t ≥ 0`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + 10 (τ t_τ)^{1/4} e^{-6λ t_τ} √(φ(U⁰) - φ_σ(U⁰))`,
`t_τ = ⌈t/τ⌉ τ`, `σ = ∫_0^{3√(τ t_τ)} e^{λ r} dr`.

The space need not be geodesic, `τ < 1` is not needed, and `D` need not be contained in
`closure (dom φ)`. -/
theorem prelim_eq_MSerror (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {D : Set X} {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U) {u₀ : X} (hu₀ : u₀ ∈ D)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t) ≤ Real.exp (-lam * t) * dist u₀ (U 0)
      + 10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ)
        * Real.exp (-6 * lam * ((⌈t / τ⌉₊ : ℝ) * τ))
        * Real.sqrt ((φ (U 0)).toReal - (moreauYosida φ
            (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)), Real.exp (lam * r))
            (U 0)).toReal) :=
  ms_error_estimate hbot hlsc hlam hS hτ hsmall (fun n => hD (hU.mem_dom hτ n)) (hU.mem_dom hτ)
    (fun n => ms_step_slope_le hbot hτ (hU.step n) (hU.mem_dom hτ n))
    (fun n => ms_step_energy hbot hw hτ (hU.step n) (hU.mem_dom hτ n))
    (fun n => ms_step_dist_mono hbot hlam hw hτ (hU.step n) (hU.step (n + 1))
      (hU.mem_dom hτ n))
    hu₀ ht

/-- **Theorem `prelim:MS-error`(a), second estimate `prelim:eq-MSslope`**
(\cite[Cor. 5.6]{MuS20} with `η = 0`): let `λ ≤ 0`, let `φ : X → (-∞, +∞]` be lower
semicontinuous and weakly geodesically `λ`-convex, let `S` be an `EVI_λ` flow in a set
`D ⊇ dom φ`, and let `U` be an exact minimizing movement scheme with step `τ`,
`-12 λ τ ≤ 1`, whose initial point has finite slope.  Then for `u₀ ∈ D`, `t ≥ 0`,
`d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + (√(τ t_τ) + t_τ - t) e^{-3λ t_τ} |∂φ|(U⁰)`.

Proved from `prelim_MS_regular` (\cite[Thm. 5.5]{MuS20}); the two inequalities
`prelim:eq-MSreg` are `ms_step_slope_le` and `ms_step_energy` (\cite[Lemma 5.3]{MuS20}).  The
space need not be geodesic. -/
theorem prelim_eq_MSslope (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hw : WeaklyGeodesicallyConvex φ lam) {D : Set X} {S : ℝ → X → X}
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U)
    (hfin : metricSlope φ (U 0) < ⊤) {u₀ : X} (hu₀ : u₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t)
      ≤ Real.exp (-lam * t) * dist u₀ (U 0)
        + (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t))
          * Real.exp (-3 * lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * (metricSlope φ (U 0)).toReal := by
  have hdom : ∀ n, U n ∈ dom φ := hU.mem_dom hτ
  have hsl : ∀ n, metricSlope φ (U (n + 1)) ≤ ((dist (U n) (U (n + 1)) / τ : ℝ) : EReal) :=
    fun n => ms_step_slope_le hbot hτ (hU.step n) (hdom n)
  have hfinall : ∀ n, metricSlope φ (U n) < ⊤ := by
    intro n
    cases n with
    | zero => exact hfin
    | succ n => exact lt_of_le_of_lt (hsl n) (EReal.coe_lt_top _)
  exact prelim_MS_regular hbot hlsc hlam hS hτ hsmall (fun n => hD (hdom n)) hdom hfinall
    (fun n => tau_mul_metricSlope_sq_le hτ (hsl n))
    (fun n => ms_step_energy hbot hw hτ (hU.step n) (hdom n)) hu₀ ht

end EVIPaper.Sec2
