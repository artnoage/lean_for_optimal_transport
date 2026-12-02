module

/- Part of the formalisation of the CurvatureSign project: the total node error of a scheme with
   bounded steps.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.NodeSum

/-!
# The total node error

Paper: proof of Theorem `t:patch`, the bound on the errors of Step 2.

Let `U 0, …, U N` be an exact scheme (`EStanding ψ ℓ τ N U`) with forward geodesics `fwd n`
along which the endpoint inequality holds (`IsEAdmInterp`), and whose steps are at most `Mτ`.
The node errors `e_n = C (Δ_n + d_n² + d_{n+1}²) + d_n ω(d_n)` of `nodeError` add up to at most
`C (Mτ √N √(1 + 2ℓNτ) + 2N(Mτ)²) + N Mτ ω(Mτ)` (`sum_nodeError_le`).

* The squared turn defects telescope (`EStanding.cp_eq_telescope`):
  `∑ Δ_n² ≤ d_1² + 2ℓτ ∑ d_{n+1}² ≤ (Mτ)² (1 + 2ℓNτ)` (`sum_DeltaSq_le`).
* The Cauchy–Schwarz inequality gives `∑ Δ_n ≤ √N √(∑ Δ_n²)`.
* Monotonicity of `ω` gives `d_n ω(d_n) ≤ Mτ ω(Mτ)`.
-/

@[expose] public section

namespace CurvatureSign

open Filter Topology Finset
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

section Errors

variable {ψ : X → EReal} {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ : ℝ} {ω : ℝ → ℝ}
  {ℓ τ M : ℝ} {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {u : ℝ → X}

/-- The incoming direction at a node `1 ≤ n < N` is a geodesic from `U n` back to `U (n-1)`. -/
theorem backGeod_between (hI : IsEAdmInterp ψ ℓ τ N U fwd u) {n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n < N) :
    IsGeodesicBetween (backGeod fwd n) (U n) (U (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (hI.between m (by omega)).reverse
  show IsGeodesicBetween (fun t => fwd (m + 1 - 1) (1 - t)) (U (m + 1)) (U (m + 1 - 1))
  simpa using h

/-- The squared turn defect at a node `1 ≤ n < N` is nonnegative. -/
theorem DeltaSq_backGeod_nonneg (hI : IsEAdmInterp ψ ℓ τ N U fwd u) {n : ℕ} (hn1 : 1 ≤ n)
    (hnN : n < N) : 0 ≤ DeltaSq (backGeod fwd n) (fwd n) := by
  have hb := backGeod_between hI hn1 hnN
  have hf := hI.between n hnN
  exact DeltaSq_nonneg hb.1 hf.1 (by rw [hb.2.1, hf.2.1])

/-- The telescoped turn defects: for `k < N`,
`∑_{n=1}^{k} Δ_n² ≤ d_1² - d_{k+1}² + 2ℓτ ∑_{n=1}^{k} d_{n+1}²`. -/
theorem sum_DeltaSq_telescope (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u) :
    ∀ k : ℕ, k < N →
      ∑ n ∈ Icc 1 k, DeltaSq (backGeod fwd n) (fwd n)
        ≤ dseq U 1 ^ 2 - dseq U (k + 1) ^ 2 + 2 * ℓ * τ * ∑ n ∈ Icc 1 k, dseq U (n + 1) ^ 2 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have ht := hS.cp_eq_telescope hI hI.backChoice (n := k) hk
    have e : Dseq fwd (fun n t => fwd (n - 1) (1 - t)) (k + 1)
        = DeltaSq (backGeod fwd (k + 1)) (fwd (k + 1)) := rfl
    rw [e] at ht
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    nlinarith

/-- The total squared turn defect: `∑_{n=1}^{N-1} Δ_n² ≤ (Mτ)² (1 + 2ℓNτ)`. -/
theorem sum_DeltaSq_le (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) :
    ∑ n ∈ Icc 1 (N - 1), DeltaSq (backGeod fwd n) (fwd n)
      ≤ (M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ)) := by
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one]
    simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, sum_empty]
    positivity
  have hMτ : 0 ≤ M * τ := le_trans dist_nonneg (hM 0 hpos)
  have ht := sum_DeltaSq_telescope hS hI (N - 1) (by omega)
  have hd : ∀ n : ℕ, n < N → dseq U (n + 1) ^ 2 ≤ (M * τ) ^ 2 := by
    intro n hn
    rw [dseq_succ]
    exact pow_le_pow_left₀ dist_nonneg (hM n hn) 2
  have h1 : dseq U 1 ^ 2 ≤ (M * τ) ^ 2 := hd 0 hpos
  have hsum : ∑ n ∈ Icc 1 (N - 1), dseq U (n + 1) ^ 2 ≤ N * (M * τ) ^ 2 := by
    calc ∑ n ∈ Icc 1 (N - 1), dseq U (n + 1) ^ 2 ≤ ∑ _n ∈ Icc 1 (N - 1), (M * τ) ^ 2 :=
          sum_le_sum fun n hn => hd n (by have := (mem_Icc.1 hn).2; omega)
      _ = ((N - 1 : ℕ) : ℝ) * (M * τ) ^ 2 := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ N * (M * τ) ^ 2 := by
          gcongr; exact_mod_cast Nat.sub_le N 1
  have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * ℓ * τ)
  have h3 : 0 ≤ dseq U (N - 1 + 1) ^ 2 := sq_nonneg _
  nlinarith

/-- **The total node error.** For an exact scheme with endpoint-admissible forward geodesics and
steps at most `Mτ`, `∑_{n=1}^{N-1} e_n ≤ C (Mτ √N √(1 + 2ℓNτ) + 2N(Mτ)²) + N Mτ ω(Mτ)`. -/
theorem sum_nodeError_le (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hs : SplitComparison K A r₀ C Λ ω)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) :
    ∑ n ∈ Icc 1 (N - 1), nodeError C ω U fwd n
      ≤ C * (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ)) + 2 * N * (M * τ) ^ 2)
        + N * (M * τ) * ω (M * τ) := by
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have hC := hs.C_nonneg
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  have hMτ : 0 ≤ M * τ := le_trans dist_nonneg (hM 0 hpos)
  have hω : 0 ≤ M * τ * ω (M * τ) := mul_modulus_nonneg hs.ω_mono hs.ω_lim hMτ
  set s := Icc 1 (N - 1)
  set Δ : ℕ → ℝ := fun n => DeltaSq (backGeod fwd n) (fwd n)
  -- the bound at one node
  have hnode : ∀ n ∈ s, nodeError C ω U fwd n
      ≤ C * Real.sqrt (Δ n) + (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hnN : n < N := by have := (mem_Icc.1 hn).2; omega
    have hd1 : dseq U n ≤ M * τ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [dseq_succ]; exact hM m (by omega)
    have hd2 : dseq U (n + 1) ≤ M * τ := by rw [dseq_succ]; exact hM n hnN
    have hd0 : 0 ≤ dseq U n := dist_nonneg
    have hd0' : 0 ≤ dseq U (n + 1) := dist_nonneg
    have hsq1 : dseq U n ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
    have hsq2 : dseq U (n + 1) ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ hd0' hd2 2
    have hdω : dseq U n * ω (dseq U n) ≤ M * τ * ω (M * τ) := by
      rcases hd0.eq_or_lt with h | h
      · rw [← h, zero_mul]; exact hω
      · have hωd := modulus_nonneg hs.ω_mono hs.ω_lim h
        have hmono : ω (dseq U n) ≤ ω (M * τ) :=
          hs.ω_mono (Set.mem_Ici.2 hd0) (Set.mem_Ici.2 hMτ) hd1
        calc dseq U n * ω (dseq U n) ≤ dseq U n * ω (M * τ) :=
              mul_le_mul_of_nonneg_left hmono hd0
          _ ≤ M * τ * ω (M * τ) :=
              mul_le_mul_of_nonneg_right hd1 (hωd.trans hmono)
    have e : nodeError C ω U fwd n
        = C * (Real.sqrt (Δ n) + dseq U n ^ 2 + dseq U (n + 1) ^ 2) + dseq U n * ω (dseq U n) := by
      have hn0 : n ≠ 0 := by omega
      simp only [nodeError, Δ, hn0, ite_false]
    rw [e]
    have := mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hC
    nlinarith
  -- Cauchy–Schwarz for the turn defects
  have hcard : ((s.card : ℕ) : ℝ) ≤ N := by
    simp only [s, Nat.card_Icc]; exact_mod_cast (by omega : N - 1 + 1 - 1 ≤ N)
  have hΔnn : ∀ n ∈ s, 0 ≤ Δ n := fun n hn =>
    DeltaSq_backGeod_nonneg hI (mem_Icc.1 hn).1 (by have := (mem_Icc.1 hn).2; omega)
  have hΔsum : ∑ n ∈ s, Δ n ≤ (M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ)) := sum_DeltaSq_le hS hI hM
  have hCS : ∑ n ∈ s, Real.sqrt (Δ n)
      ≤ M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ)) := by
    have h1 := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun n => Real.sqrt (Δ n))
    simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at h1
    have h2 : ∑ n ∈ s, Real.sqrt (Δ n) ^ 2 = ∑ n ∈ s, Δ n :=
      sum_congr rfl fun n hn => Real.sq_sqrt (hΔnn n hn)
    rw [h2] at h1
    have h3 : (∑ n ∈ s, Real.sqrt (Δ n)) ^ 2
        ≤ (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ))) ^ 2 := by
      have e : (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ))) ^ 2
          = N * ((M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ))) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
          Real.sq_sqrt (by positivity)]
        ring
      rw [e]
      calc _ ≤ (s.card : ℝ) * ∑ n ∈ s, Δ n := h1
        _ ≤ N * ((M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ))) :=
            mul_le_mul hcard hΔsum (sum_nonneg hΔnn) (Nat.cast_nonneg N)
    exact (pow_le_pow_iff_left₀ (sum_nonneg fun n _ => Real.sqrt_nonneg _)
      (by positivity) two_ne_zero).1 h3
  -- assemble
  calc ∑ n ∈ s, nodeError C ω U fwd n
      ≤ ∑ n ∈ s, (C * Real.sqrt (Δ n) + (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ))) :=
        sum_le_sum hnode
    _ = C * ∑ n ∈ s, Real.sqrt (Δ n) + s.card * (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ C * (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ)))
          + N * (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ)) := by
        gcongr
    _ = _ := by ring

end Errors

end CurvatureSign
