module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Regular
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec8.Generation

/-!
# Section 8.3: minimising movements from finite-energy data

Paper: `sec-sublevel.tex`, Section `sub:ss-mm`: Theorem `sub:mm`, `sub:eq-scheme`,
`sub:eq-rate`, `sub:eq-sum`.

The estimate for data of finite slope, Theorem `prelim:MS-regular` (Sec2
`prelim_MS_regular`, \cite[Thm. 5.5]{MuS20}), is applied to the functional restricted to the
sublevel `𝒳_c` (Sec6 `restrictTo φ (sublevel φ c)`, see `Sec8/Sublevel.lean`) and to the scheme
shifted by `j` steps, where `j ≤ N = ⌈τ^{-1/2}⌉` is a step with small slope.

* `metricSlope_restrictTo_le`: the slope of the restricted functional is at most the slope of
  `φ`.
* `sub_step_slope`, `sub_step_energy`: the two inequalities `prelim:eq-MSreg` for an exact
  scheme in the ambient space: the first from minimality (Sec5 `cp_euler_slope_step`), the
  second from minimality against the points of a geodesic between consecutive nodes and (SL)
  (Sec5 `cp_euler_energy_on` with `K = 𝒳_c`).
* `sub_eq_sum`: the action bound `∑ d_n² ≤ 2τB` (`sub:eq-sum`); `scheme_dist_le`:
  `d(U^n, U^{n+k}) ≤ √(2kτB)`; `exists_small_step`: a step with `d_j² ≤ 2τB/N`.
* `rate_scalar`: the arithmetic leading to the constant `C_{T,ℓ}` of `sub:eq-rate`.
* `sub_mm`: Theorem `sub:mm` for the piecewise constant interpolant; `sub_mm_geodesic`: for
  geodesic interpolants.
-/

@[expose] public section

namespace EVIPaper.Sec8

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6

variable {X : Type*} [MetricSpace X]

/-! ### The slope of the restricted functional -/

/-- **The slope of the functional restricted to `A` is at most the slope of `φ`**, at points
of `A`: points outside `A` do not contribute to the upper limit. -/
theorem metricSlope_restrictTo_le {φ : X → EReal} {A : Set X} {y : X} (hy : y ∈ A) :
    metricSlope (restrictTo φ A) y ≤ metricSlope φ y := by
  by_cases hyφ : y ∈ dom φ
  swap
  · rw [metricSlope_of_not_mem_dom φ hyφ]
    exact le_top
  rw [metricSlope_eq_of_mem_dom (show y ∈ dom (restrictTo φ A) from by
    rw [dom_restrictTo]; exact ⟨hy, hyφ⟩), metricSlope_eq_of_mem_dom hyφ]
  refine max_le_max le_rfl (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun z => ?_))
  show max (restrictTo φ A y - restrictTo φ A z) 0 / ((dist y z : ℝ) : EReal)
    ≤ max (φ y - φ z) 0 / ((dist y z : ℝ) : EReal)
  refine EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 dist_nonneg)
    (max_le_max ?_ le_rfl)
  rw [restrictTo_of_mem hy]
  refine EReal.sub_le_sub le_rfl ?_
  by_cases hz : z ∈ A
  · rw [restrictTo_of_mem hz]
  · have e : restrictTo φ A z = ⊤ := by simp [restrictTo, hz]
    rw [e]
    exact le_top

/-! ### The two step inequalities, proved in the ambient space -/

section Steps

variable {φ : X → EReal} {τ c : ℝ} {U : ℕ → X}

/-- The nodes of a scheme started in `𝒳_c` stay in `𝒳_c`. -/
theorem scheme_mem_sublevel (hU : IsMMScheme φ τ U) (hτ : 0 < τ)
    (hc : φ (U 0) ≤ (c : EReal)) (n : ℕ) : U n ∈ sublevel φ c :=
  (hU.energy_le_init hτ n).trans hc

/-- **`sub:eq-sum`, slope bound; first inequality of `prelim:eq-MSreg`**: after an exact step
in the ambient space the slope of the restricted functional is at most `d_n/τ`. -/
theorem sub_step_slope (hbot : NeverBot φ) (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hc : φ (U 0) ≤ (c : EReal)) (n : ℕ) :
    metricSlope (restrictTo φ (sublevel φ c)) (U (n + 1))
      ≤ ((dist (U n) (U (n + 1)) / τ : ℝ) : EReal) :=
  (metricSlope_restrictTo_le (scheme_mem_sublevel hU hτ hc (n + 1))).trans
    (cp_euler_slope_step hbot hτ (hU.step n) (hU.mem_dom hτ n))

/-- The slope bound in real numbers. -/
theorem sub_step_slope_real (hbot : NeverBot φ) (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hc : φ (U 0) ≤ (c : EReal)) (n : ℕ) :
    0 ≤ (metricSlope (restrictTo φ (sublevel φ c)) (U (n + 1))).toReal ∧
      (metricSlope (restrictTo φ (sublevel φ c)) (U (n + 1))).toReal
        ≤ dist (U n) (U (n + 1)) / τ := by
  have h1 := sub_step_slope hbot hτ hU hc n
  have h0 := metricSlope_nonneg (restrictTo φ (sublevel φ c)) (U (n + 1))
  exact ⟨EReal.toReal_nonneg h0, metricSlope_toReal_le h1⟩

/-- **Second inequality of `prelim:eq-MSreg`**: `(1 - ℓτ/2) d_{n+1}²/τ ≤ φ(U^n) - φ(U^{n+1})`,
`ℓ = -λ_c`.  The competitors are the points of a geodesic from `U^{n+1}` to `U^n` in the
ambient minimisation; the geodesic may leave `𝒳_c`, but (SL) applies to its endpoints. -/
theorem sub_step_energy [GeodesicSpace X] {lamc g : ℝ → ℝ} (hbot : NeverBot φ)
    (hSL : SL φ lamc g) (hτ : 0 < τ) (hU : IsMMScheme φ τ U) (hc : φ (U 0) ≤ (c : EReal))
    (n : ℕ) :
    (1 + lamc c * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ)
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  have h := cp_euler_energy_on (ℓ := -lamc c) hbot (sublevel_subset_dom φ c)
    (by rw [neg_neg]; exact hSL.weaklyConvexOn c) hτ (hU.step n)
    (scheme_mem_sublevel hU hτ hc n) (scheme_mem_sublevel hU hτ hc (n + 1))
  have e : (1 + lamc c * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ)
      = (1 / τ - -lamc c / 2) * dist (U n) (U (n + 1)) ^ 2 := by
    field_simp
    ring
  rw [e]
  exact h

/-- **`sub:eq-sum`, action bound**: `∑_{i<N} d²(U^{n+i}, U^{n+i+1}) ≤ 2τ(c - m)` for a scheme
started in `𝒳_c`, where `m` is a lower bound of `φ` on `𝒳_c`. -/
theorem sub_eq_sum (hbot : NeverBot φ) (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hc : φ (U 0) ≤ (c : EReal)) {m : ℝ} (hm : ∀ y ∈ sublevel φ c, (m : EReal) ≤ φ y)
    (n N : ℕ) :
    ∑ i ∈ Finset.range N, dist (U (n + i)) (U (n + i + 1)) ^ 2 ≤ 2 * τ * (c - m) := by
  have hW : IsMMScheme φ τ (fun i => U (n + i)) := ⟨hU.mem_dom hτ n, fun i => hU.step (n + i)⟩
  have h1 := hW.sum_dist_sq_le hτ hbot N
  have h2 : (φ (U (n + 0))).toReal ≤ c :=
    toReal_le_of_le_coe hbot (scheme_mem_sublevel hU hτ hc n)
  have h3 : m ≤ (φ (U (n + N))).toReal :=
    coe_le_toReal (hm _ (scheme_mem_sublevel hU hτ hc (n + N))) (hU.mem_dom hτ (n + N))
  have h4 : 2 * τ * ((φ (U (n + 0))).toReal - (φ (U (n + N))).toReal) ≤ 2 * τ * (c - m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  exact h1.trans h4

/-- `d(U^n, U^{n+k}) ≤ √(2kτ(c - m))` (Cauchy–Schwarz and the action bound). -/
theorem scheme_dist_le (hbot : NeverBot φ) (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hc : φ (U 0) ≤ (c : EReal)) {m : ℝ} (hm : ∀ y ∈ sublevel φ c, (m : EReal) ≤ φ y)
    (n k : ℕ) : dist (U n) (U (n + k)) ≤ Real.sqrt (2 * k * τ * (c - m)) := by
  have h1 := dist_le_range_sum_dist (fun i => U (n + i)) k
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range k)
    (f := fun i => dist (U (n + i)) (U (n + i + 1)))
  have h3 := sub_eq_sum hbot hτ hU hc hm n k
  rw [Finset.card_range] at h2
  have hs0 : 0 ≤ ∑ i ∈ Finset.range k, dist (U (n + i)) (U (n + i + 1)) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  have h1' : dist (U n) (U (n + k))
      ≤ ∑ i ∈ Finset.range k, dist (U (n + i)) (U (n + i + 1)) := h1
  have h4 : dist (U n) (U (n + k)) ^ 2 ≤ 2 * k * τ * (c - m) := by
    have h5 := pow_le_pow_left₀ dist_nonneg h1' 2
    have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  have h7 := Real.sqrt_le_sqrt h4
  rwa [Real.sqrt_sq dist_nonneg] at h7

/-- Among the first `N` steps there is one with `d² ≤ 2τ(c - m)/N`. -/
theorem exists_small_step (hbot : NeverBot φ) (hτ : 0 < τ) (hU : IsMMScheme φ τ U)
    (hc : φ (U 0) ≤ (c : EReal)) {m : ℝ} (hm : ∀ y ∈ sublevel φ c, (m : EReal) ≤ φ y)
    {N : ℕ} (hN : 0 < N) :
    ∃ i : ℕ, i < N ∧ dist (U i) (U (i + 1)) ^ 2 ≤ 2 * τ * (c - m) / N := by
  by_contra hcon
  push Not at hcon
  have h3 := sub_eq_sum hbot hτ hU hc hm 0 N
  simp only [zero_add] at h3
  have hlt : ∑ _i ∈ Finset.range N, 2 * τ * (c - m) / N
      < ∑ i ∈ Finset.range N, dist (U i) (U (i + 1)) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN.ne')
      fun i hi => hcon i (Finset.mem_range.1 hi)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne'] at hlt
  linarith

end Steps

/-! ### The constant and the arithmetic of the rate -/

/-- **The constant `C_{T,ℓ}` of `sub:eq-rate`**:
`2(e^{ℓT} + 1) + √2 (√(T+1) + 1) e^{3ℓ(T+1)}`. -/
noncomputable def rateConst (T ℓ : ℝ) : ℝ :=
  2 * (Real.exp (ℓ * T) + 1) + Real.sqrt 2 * (Real.sqrt (T + 1) + 1) * Real.exp (3 * ℓ * (T + 1))

/-- **The arithmetic of `sub:eq-rate`.**  `q = τ^{1/4}`, `Nτ ∈ [√τ, 2√τ]`, `D² ≤ 2NτB` bounds
the two distances to the shifted scheme, `ς² ≤ 2B/(Nτ)` is the slope at the shifted initial
point, `tτ = ⌈t/τ⌉τ`. -/
theorem rate_scalar {τ q B ℓ t T tτ Nτ d0 d1 D ς dd : ℝ} (hq : 0 < q) (hq4 : q ^ 4 = τ)
    (hτ1 : τ ≤ 1) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (ht0 : 0 ≤ t) (htT : t ≤ T) (htτ1 : t ≤ tτ)
    (htτ2 : tτ ≤ t + τ) (hN1 : q ^ 2 ≤ Nτ) (hN2 : Nτ ≤ 2 * q ^ 2) (hD0 : 0 ≤ D)
    (hD : D ^ 2 ≤ 2 * Nτ * B) (hd0 : d0 ≤ D) (hd1 : d1 ≤ D) (hd00 : 0 ≤ d0) (hς0 : 0 ≤ ς)
    (hς : ς ^ 2 * Nτ ≤ 2 * B)
    (hmain : dd ≤ Real.exp (ℓ * t) * d0
      + (Real.sqrt (τ * tτ) + (tτ - t)) * Real.exp (3 * ℓ * tτ) * ς + d1) :
    dd ≤ rateConst T ℓ * Real.sqrt B * q := by
  have hτ0 : 0 ≤ τ := by rw [← hq4]; positivity
  have hq1 : q ≤ 1 := by
    by_contra hcon
    have : 1 < q ^ 4 := one_lt_pow₀ (not_le.1 hcon) (by norm_num)
    linarith
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
  obtain ⟨sB, hsB⟩ : ∃ sB : ℝ, sB = Real.sqrt B := ⟨_, rfl⟩
  have hsB0 : 0 ≤ sB := by rw [hsB]; exact Real.sqrt_nonneg B
  have hsB2 : sB ^ 2 = B := by rw [hsB]; exact Real.sq_sqrt hB
  obtain ⟨r2, hr2⟩ : ∃ r2 : ℝ, r2 = Real.sqrt 2 := ⟨_, rfl⟩
  have hr20 : 0 ≤ r2 := by rw [hr2]; exact Real.sqrt_nonneg 2
  have hr22 : r2 ^ 2 = 2 := by rw [hr2]; exact Real.sq_sqrt (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (T + 1) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
  have hR2 : R ^ 2 = T + 1 := by rw [hR]; exact Real.sq_sqrt (by linarith)
  -- `D ≤ 2 √B q`
  have hDle : D ≤ 2 * sB * q := by
    have h1 : D ^ 2 ≤ (2 * sB * q) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_right hN2 hB
      have e : (2 * sB * q) ^ 2 = 4 * (q ^ 2 * sB ^ 2) := by ring
      rw [e, hsB2]
      linarith
    have h3 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hD0, Real.sqrt_sq (by positivity)] at h3
  -- `ς q ≤ √2 √B`
  have hςle : ς * q ≤ r2 * sB := by
    have h1 : (ς * q) ^ 2 ≤ (r2 * sB) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hN1 (sq_nonneg ς)
      have e1 : (ς * q) ^ 2 = ς ^ 2 * q ^ 2 := by ring
      have e2 : (r2 * sB) ^ 2 = r2 ^ 2 * sB ^ 2 := by ring
      rw [e1, e2, hr22, hsB2]
      linarith
    have h3 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h3
  -- `√(τ tτ) ≤ q² √(T+1)`
  have hsq : Real.sqrt (τ * tτ) ≤ q ^ 2 * R := by
    have h1 : τ * tτ ≤ (q ^ 2 * R) ^ 2 := by
      have e : (q ^ 2 * R) ^ 2 = q ^ 4 * R ^ 2 := by ring
      rw [e, hq4, hR2]
      exact mul_le_mul_of_nonneg_left (by linarith) hτ0
    have h3 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h3
  have hgap : tτ - t ≤ q ^ 2 := by
    have e : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    have h1 : q ^ 2 * q ^ 2 ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left hq2 (by positivity)
    linarith
  have hE1 : Real.sqrt (τ * tτ) + (tτ - t) ≤ q ^ 2 * (R + 1) := by linarith
  have hE10 : 0 ≤ Real.sqrt (τ * tτ) + (tτ - t) :=
    add_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hexp3 : Real.exp (3 * ℓ * tτ) ≤ Real.exp (3 * ℓ * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hexp1 : Real.exp (ℓ * t) ≤ Real.exp (ℓ * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hℓ)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ * T) := ⟨_, rfl⟩
  obtain ⟨E3, hE3⟩ : ∃ E3 : ℝ, E3 = Real.exp (3 * ℓ * (T + 1)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hE30 : 0 ≤ E3 := by rw [hE3]; exact (Real.exp_pos _).le
  rw [← hE] at hexp1
  rw [← hE3] at hexp3
  have t1 : Real.exp (ℓ * t) * d0 ≤ E * (2 * sB * q) :=
    mul_le_mul hexp1 (hd0.trans hDle) hd00 hE0
  have t3 : d1 ≤ 2 * sB * q := hd1.trans hDle
  have t2 : (Real.sqrt (τ * tτ) + (tτ - t)) * Real.exp (3 * ℓ * tτ) * ς
      ≤ q ^ 2 * (R + 1) * E3 * ς :=
    mul_le_mul_of_nonneg_right (mul_le_mul hE1 hexp3 (Real.exp_pos _).le (by positivity)) hς0
  have t2' : q ^ 2 * (R + 1) * E3 * ς ≤ (R + 1) * E3 * q * (r2 * sB) := by
    have h1 := mul_le_mul_of_nonneg_left hςle (by positivity : 0 ≤ (R + 1) * E3 * q)
    have e : q ^ 2 * (R + 1) * E3 * ς = (R + 1) * E3 * q * (ς * q) := by ring
    rw [e]
    exact h1
  unfold rateConst
  rw [← hsB, ← hr2, ← hR, ← hE, ← hE3]
  have e : (2 * (E + 1) + r2 * (R + 1) * E3) * sB * q
      = E * (2 * sB * q) + (R + 1) * E3 * q * (r2 * sB) + 2 * sB * q := by ring
  rw [e]
  linarith

/-! ### Theorem `sub:mm` -/

section Main

variable [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}

/-- **Theorem `sub:mm`: convergence of the scheme from finite-energy data**, piecewise
constant interpolant.  Let `φ : X → (-∞,+∞]` be lower semicontinuous with (SL) on a geodesic
metric space, `x ∈ dom φ`, `c = φ(x)`, `ℓ = -λ_c`, and assume

* (a) maps `S t`, `t ≥ 0`, with `S 0 = id` and `S (s+t) = S s ∘ S t` on `𝒳_c`, whose
  trajectories from points of `𝒳_c` satisfy `sub:eq-base` with `C = c`, `κ = λ_c`;
* (b) `φ ≥ m` on `𝒳_c`; `B = c - m`;
* (c) `0 < τ ≤ 1`, `12ℓτ ≤ 1`, and `U` is an exact scheme in `X` with step `τ`, `U 0 = x`.

Then `d(S_t x, Ū_τ(t)) ≤ C_{T,ℓ} √B τ^{1/4}` for `0 ≤ t ≤ T` (`sub:eq-rate`). -/
theorem sub_mm (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g) {x : X}
    {c : ℝ} (hc : φ x = (c : EReal)) {S : ℝ → X → X} (hS0 : ∀ y ∈ sublevel φ c, S 0 y = y)
    (hSsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ y ∈ sublevel φ c, S (s + t) y = S s (S t y))
    (hSsol : ∀ y ∈ sublevel φ c, IsBaseSolution φ c (lamc c) (fun t : ℝ => S t y))
    {m : ℝ} (hm : ∀ y ∈ sublevel φ c, (m : EReal) ≤ φ y) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * (-lamc c) * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x)
    {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (S t x) (piecewiseConstant τ U t)
      ≤ rateConst T (-lamc c) * Real.sqrt (c - m) * τ ^ ((1 : ℝ) / 4) := by
  have hc' : φ (U 0) ≤ (c : EReal) := by rw [hU0, hc]
  have hmem : ∀ n : ℕ, U n ∈ sublevel φ c := scheme_mem_sublevel hU hτ hc'
  have hxc : x ∈ sublevel φ c := le_of_eq hc
  have hB : 0 ≤ c - m := by
    have h1 := hm x hxc
    rw [hc] at h1
    exact sub_nonneg.2 (EReal.coe_le_coe_iff.1 h1)
  have hψbot := neverBot_restrictTo hbot (sublevel φ c)
  have hψlsc := lowerSemicontinuous_restrictTo hlsc (isClosed_sublevel hlsc c)
  have hlam : lamc c ≤ 0 := hSL.lam_nonpos c
  have hℓ : 0 ≤ -lamc c := neg_nonneg.2 hlam
  -- by Lemma `sub:restrict`, `S` is an `EVI_{λ_c}` flow of the restricted functional in `𝒳_c`
  have hflow : IsEVIFlow (restrictTo φ (sublevel φ c)) (lamc c) (sublevel φ c) S := by
    refine ⟨fun t ht y hy => (hSsol y hy).mem t ht, hS0,
      fun s t hs ht y hy => hSsemi s t hs ht y hy, fun t ht => ?_,
      fun y hy => (hSsol y hy).isEVISolution hbot hlsc, fun y hy => ?_⟩
    · have hlip : LipschitzOnWith (Real.toNNReal (Real.exp (-lamc c * t))) (S t)
          (sublevel φ c) := by
        refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
        rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
        have h : dist (S t y) (S t z)
            ≤ Real.exp (-lamc c * (t - 0)) * dist (S 0 y) (S 0 z) :=
          (hSsol y hy).dist_le hbot hlsc (hSsol z hz) le_rfl ht
        rw [sub_zero, hS0 y hy, hS0 z hz] at h
        exact h
      exact hlip.continuousOn
    · have h : StartsAt (fun t : ℝ => S t y) (S 0 y) := (hSsol y hy).startsAt
      rw [hS0 y hy] at h
      exact h
  -- `q = τ^{1/4}` and `N = ⌈τ^{-1/2}⌉`
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = τ ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hqdef]; exact Real.rpow_pos_of_pos hτ _
  have hq4 : q ^ 4 = τ := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hq2pos : 0 < q ^ 2 := by positivity
  have hq1 : q ≤ 1 := by
    by_contra hcon
    have : 1 < q ^ 4 := one_lt_pow₀ (not_le.1 hcon) (by norm_num)
    linarith
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1 / q ^ 2⌉₊ := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hNdef]
    exact Nat.ceil_pos.2 (by positivity)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have eτ : τ = q ^ 2 * q ^ 2 := by rw [← hq4]; ring
  have hN1 : q ^ 2 ≤ (N : ℝ) * τ := by
    have h1 : 1 / q ^ 2 ≤ (N : ℝ) := by rw [hNdef]; exact Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hτ.le
    have e : 1 / q ^ 2 * τ = q ^ 2 := by
      rw [eτ]
      field_simp
    linarith
  have hN2 : (N : ℝ) * τ ≤ 2 * q ^ 2 := by
    have h1 : (N : ℝ) < 1 / q ^ 2 + 1 := by
      rw [hNdef]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1.le hτ.le
    have e : (1 / q ^ 2 + 1) * τ = q ^ 2 + τ := by
      rw [add_mul, one_mul]
      congr 1
      rw [eτ]
      field_simp
    have h3 : τ ≤ q ^ 2 := by
      have := mul_le_mul_of_nonneg_left hq2 hq2pos.le
      linarith
    linarith
  -- a step with small slope among the first `N`
  obtain ⟨i, hiN, hi⟩ := exists_small_step hbot hτ hU hc' hm hNpos
  have hiN' : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hiN
  -- the estimate for data of finite slope, for the scheme shifted by `i + 1` steps
  have key := prelim_MS_regular hψbot hψlsc hlam hflow hτ (by linarith)
    (U := fun n => U (i + 1 + n)) (fun n => hmem _)
    (fun n => by
      rw [dom_restrictTo]
      exact ⟨hmem _, hU.mem_dom hτ _⟩)
    (fun n => by
      have h := sub_step_slope hbot hτ hU hc' (i + n)
      rw [show i + n + 1 = i + 1 + n by omega] at h
      exact lt_of_le_of_lt h (EReal.coe_lt_top _))
    (fun n => by
      obtain ⟨h0, h1⟩ := sub_step_slope_real hbot hτ hU hc' (i + 1 + n)
      have h2 := pow_le_pow_left₀ h0 h1 2
      have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
      have e : τ * (dist (U (i + 1 + n)) (U (i + 1 + n + 1)) / τ) ^ 2
          = dist (U (i + 1 + n)) (U (i + 1 + n + 1)) ^ 2 / τ := by
        field_simp
      rw [e] at h3
      exact h3)
    (fun n => by
      have h1 := sub_step_energy hbot hSL hτ hU hc' (i + 1 + n)
      show (1 + lamc c * τ / 2) * (dist (U (i + 1 + n)) (U (i + 1 + n + 1)) ^ 2 / τ)
        ≤ (restrictTo φ (sublevel φ c) (U (i + 1 + n))).toReal
          - (restrictTo φ (sublevel φ c) (U (i + 1 + n + 1))).toReal
      rw [restrictTo_of_mem (hmem _), restrictTo_of_mem (hmem _)]
      exact h1)
    hxc ht.1
  -- the quantities of `rate_scalar`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ⌈t / τ⌉₊ = k := ⟨_, rfl⟩
  have hpcV : piecewiseConstant τ (fun n => U (i + 1 + n)) t = U (i + 1 + k) := by
    rw [← hk]
    rfl
  have hpcU : piecewiseConstant τ U t = U k := by
    rw [← hk]
    rfl
  rw [hpcV, hk] at key
  rw [hpcU]
  have htτ1 : t ≤ (k : ℝ) * τ := by
    have h1 : t / τ ≤ ((⌈t / τ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    rw [hk] at h1
    rwa [div_le_iff₀ hτ] at h1
  have htτ2 : (k : ℝ) * τ ≤ t + τ := by
    have h1 : ((⌈t / τ⌉₊ : ℕ) : ℝ) < t / τ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg ht.1 hτ.le)
    rw [hk] at h1
    have h2 := mul_le_mul_of_nonneg_right h1.le hτ.le
    have e : (t / τ + 1) * τ = t + τ := by field_simp
    linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = Real.sqrt (2 * ((N : ℝ) * τ) * (c - m)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact Real.sqrt_nonneg _
  have hD : D ^ 2 ≤ 2 * ((N : ℝ) * τ) * (c - m) := by
    rw [hDdef, Real.sq_sqrt (by positivity)]
  have hstep : ∀ n : ℕ, dist (U n) (U (n + (i + 1))) ≤ D := fun n => by
    have h1 := scheme_dist_le hbot hτ hU hc' hm n (i + 1)
    refine h1.trans ?_
    rw [hDdef]
    refine Real.sqrt_le_sqrt ?_
    have h2 : 2 * ((i + 1 : ℕ) : ℝ) * τ * (c - m) = ((i + 1 : ℕ) : ℝ) * (2 * τ * (c - m)) := by
      ring
    have h3 : 2 * ((N : ℝ) * τ) * (c - m) = (N : ℝ) * (2 * τ * (c - m)) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right hiN' (by positivity)
  have hd0 : dist x (U (i + 1 + 0)) ≤ D := by
    have h1 := hstep 0
    rw [zero_add, hU0] at h1
    exact h1
  have hd1 : dist (U (i + 1 + k)) (U k) ≤ D := by
    have h1 := hstep k
    rw [Nat.add_comm k (i + 1), dist_comm] at h1
    exact h1
  -- the slope at the shifted initial point
  obtain ⟨hς0, hς1⟩ := sub_step_slope_real hbot hτ hU hc' i
  have hς : (metricSlope (restrictTo φ (sublevel φ c)) (U (i + 1))).toReal ^ 2
      * ((N : ℝ) * τ) ≤ 2 * (c - m) := by
    have h2 := pow_le_pow_left₀ hς0 hς1 2
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (N : ℝ) * τ)
    have h4 : (dist (U i) (U (i + 1)) / τ) ^ 2 * ((N : ℝ) * τ)
        = dist (U i) (U (i + 1)) ^ 2 * N / τ := by
      field_simp
    have h5 : dist (U i) (U (i + 1)) ^ 2 * N ≤ 2 * τ * (c - m) := by
      rwa [le_div_iff₀ hNR] at hi
    have h6 : dist (U i) (U (i + 1)) ^ 2 * N / τ ≤ 2 * (c - m) := by
      rw [div_le_iff₀ hτ]
      linarith
    linarith
  have e3 : -3 * lamc c * ((k : ℝ) * τ) = 3 * -lamc c * ((k : ℝ) * τ) := by ring
  rw [e3] at key
  have hmain : dist (S t x) (U k)
      ≤ Real.exp (-lamc c * t) * dist x (U (i + 1 + 0))
        + (Real.sqrt (τ * ((k : ℝ) * τ)) + ((k : ℝ) * τ - t))
          * Real.exp (3 * -lamc c * ((k : ℝ) * τ))
          * (metricSlope (restrictTo φ (sublevel φ c)) (U (i + 1 + 0))).toReal
        + dist (U (i + 1 + k)) (U k) := by
    have h1 := dist_triangle (S t x) (U (i + 1 + k)) (U k)
    linarith
  rw [← hqdef]
  exact rate_scalar hq hq4 hτ1 hB hℓ ht.1 ht.2 htτ1 htτ2 hN1 hN2 hD0 hD hd0 hd1 dist_nonneg
    hς0 hς hmain

omit [GeodesicSpace X] in
/-- A geodesic interpolant is within one step of the piecewise constant interpolant. -/
theorem geodesicInterpolant_dist_le {τ : ℝ} (hτ : 0 < τ) {U : ℕ → X} {w : ℝ → X}
    (hw : IsGeodesicInterpolant τ U w) {t : ℝ} (ht : 0 ≤ t) :
    ∃ n : ℕ, dist (w t) (piecewiseConstant τ U t) ≤ dist (U n) (U (n + 1)) := by
  rcases Nat.eq_zero_or_pos ⌈t / τ⌉₊ with h0 | hpos
  · have ht0 : t = 0 := by
      have h1 : t / τ ≤ 0 := Nat.ceil_eq_zero.1 h0
      have h2 := (div_le_iff₀ hτ).1 h1
      linarith
    obtain ⟨γ, hγ, hγw⟩ := hw 0
    refine ⟨0, ?_⟩
    have h3 := hγw 0 zero_mem_unit
    have e : (((0 : ℕ) : ℝ) + 0) * τ = 0 := by simp
    rw [e, hγ.2.1] at h3
    unfold piecewiseConstant
    rw [h0, ht0, h3, dist_self]
    exact dist_nonneg
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈t / τ⌉₊ = n + 1 := ⟨⌈t / τ⌉₊ - 1, by omega⟩
    obtain ⟨γ, hγ, hγw⟩ := hw n
    have h1 : (n : ℝ) < t / τ := Nat.lt_ceil.1 (by omega)
    have h2 : t / τ ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [← hn]
      exact Nat.le_ceil _
    push_cast at h2
    have hθ : t / τ - n ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h3 := hγw (t / τ - n) hθ
    have e : ((n : ℝ) + (t / τ - n)) * τ = t := by
      field_simp
      ring
    rw [e] at h3
    refine ⟨n, ?_⟩
    unfold piecewiseConstant
    rw [hn, h3]
    have h4 := hγ.1.dist_one_right hθ
    rw [hγ.2.1, hγ.2.2] at h4
    rw [h4]
    have h5 : (1 - (t / τ - n)) * dist (U n) (U (n + 1)) ≤ 1 * dist (U n) (U (n + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith

/-- **Theorem `sub:mm`, geodesic interpolants**: under the assumptions of `sub_mm`, every
geodesic interpolant `w` of the scheme satisfies
`d(S_t x, w(t)) ≤ C_{T,ℓ} √B τ^{1/4} + √(2τB)` for `0 ≤ t ≤ T`. -/
theorem sub_mm_geodesic (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    {x : X} {c : ℝ} (hc : φ x = (c : EReal)) {S : ℝ → X → X}
    (hS0 : ∀ y ∈ sublevel φ c, S 0 y = y)
    (hSsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ y ∈ sublevel φ c, S (s + t) y = S s (S t y))
    (hSsol : ∀ y ∈ sublevel φ c, IsBaseSolution φ c (lamc c) (fun t : ℝ => S t y))
    {m : ℝ} (hm : ∀ y ∈ sublevel φ c, (m : EReal) ≤ φ y) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * (-lamc c) * τ ≤ 1) {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x)
    {w : ℝ → X} (hw : IsGeodesicInterpolant τ U w) {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    dist (S t x) (w t)
      ≤ rateConst T (-lamc c) * Real.sqrt (c - m) * τ ^ ((1 : ℝ) / 4)
        + Real.sqrt (2 * τ * (c - m)) := by
  have h1 := sub_mm hbot hlsc hSL hc hS0 hSsemi hSsol hm hτ hτ1 hsmall hU hU0 ht
  obtain ⟨n, hn⟩ := geodesicInterpolant_dist_le hτ hw ht.1
  have hc' : φ (U 0) ≤ (c : EReal) := by rw [hU0, hc]
  have h2 := scheme_dist_le hbot hτ hU hc' hm n 1
  have e : 2 * ((1 : ℕ) : ℝ) * τ * (c - m) = 2 * τ * (c - m) := by
    push_cast
    ring
  rw [e] at h2
  have h3 := dist_triangle (S t x) (piecewiseConstant τ U t) (w t)
  rw [dist_comm (piecewiseConstant τ U t) (w t)] at h3
  linarith

end Main

end EVIPaper.Sec8
