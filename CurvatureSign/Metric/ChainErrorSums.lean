module

public import CurvatureSign.Metric.ChainDiscrete

/-!
# Summed errors on a relaxed grid

The square of the turn telescopes up to an error of order mesh times squared speed.
Cauchy–Schwarz then bounds the sum of turns uniformly on bounded time intervals.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ ρ r Λ c M D T : ℝ} {K : Set X}
  {ω : ℝ → ℝ} {back : X → X → ℝ → X} {U : ℕ → X} {fwd : ℕ → ℝ → X} {N : ℕ}

/-- Sum of the turns, with the chosen backward chord at every node. The extra forward edge
is used at node `N` and both `N = 0` and zero speeds are allowed. -/
theorem sum_relaxed_turns_le (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hU : IsRelaxedMMScheme φ τ ρ U) (hM : 0 ≤ M)
    (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hb : ∀ n < N, IsGeodesicBetween (back (U (n + 1)) (U n)) (U (n + 1)) (U n))
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ (-ℓ) (fwd n))
    (hT : (N : ℝ) * τ ≤ T) :
    ∑ n ∈ Finset.Icc 1 N, Real.sqrt (DeltaSq (back (U n) (U (n - 1))) (fwd n)) ≤
      M * Real.sqrt τ * Real.sqrt T * Real.sqrt (1 + 2 * (ℓ + ρ) * T) := by
  let Δ := fun n ↦ DeltaSq (back (U n) (U (n - 1))) (fwd n)
  let d := fun n ↦ dist (U n) (U (n + 1))
  let B := M * τ
  have hB : 0 ≤ B := mul_nonneg hM hτ.le
  have hT0 := (mul_nonneg (Nat.cast_nonneg N) hτ.le).trans hT
  have dsq (n : ℕ) (hn : n ≤ N) : d n ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ dist_nonneg (speed n hn) 2
  have turn (n : ℕ) (hn : n < N) : Δ (n + 1) ≤ d n ^ 2 - d (n + 1) ^ 2 +
      2 * (ℓ + ρ) * τ * B ^ 2 := by
    have ht := relaxed_turn_le (hU.step n) (hU.step (n + 1)) hbot hτ hℓ (hU.mem_dom hτ n)
      (hb n hn) (hf (n + 1)).1 (hf (n + 1)).2
    have hk := mul_le_mul_of_nonneg_left (dsq (n + 1) hn)
      (show 0 ≤ (2 * ℓ + ρ) * τ by positivity)
    have hcross : d n * d (n + 1) ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul (speed n hn.le) (speed (n + 1) hn) dist_nonneg hB
    change Δ (n + 1) ≤ d n ^ 2 - d (n + 1) ^ 2 + (2 * ℓ + ρ) * τ * d (n + 1) ^ 2 +
      ρ * τ * d n * d (n + 1) at ht
    linarith only [ht, hk, mul_le_mul_of_nonneg_left hcross (mul_nonneg hρ hτ.le)]
  have tel (k : ℕ) (hk : k ≤ N) : ∑ n ∈ Finset.Icc 1 k, Δ n ≤ d 0 ^ 2 - d k ^ 2 +
      k * (2 * (ℓ + ρ) * τ * B ^ 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
      linarith only [ih (by omega), turn k (by omega)]
  have htotal : ∑ n ∈ Finset.Icc 1 N, Δ n ≤ B ^ 2 * (1 + 2 * (ℓ + ρ) * T) := by
    have ht := mul_le_mul_of_nonneg_right hT (mul_nonneg (by positivity : 0 ≤ 2 * (ℓ + ρ))
      (sq_nonneg B))
    linarith only [tel N le_rfl, dsq 0 (Nat.zero_le _), sq_nonneg (d N), ht]
  have hnon (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : 0 ≤ Δ n := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hξ := hb m hh
    have hζ := (hf (m + 1)).1
    exact DeltaSq_nonneg hξ.1 hζ.1 (hξ.2.1.trans hζ.2.1.symm)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ ↦ (1 : ℝ))
    (fun n ↦ Real.sqrt (Δ n))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_one_sub_one] at cs
  rw [Finset.sum_congr rfl fun n hn ↦ Real.sq_sqrt (hnon n hn)] at cs
  have hc := cs.trans (mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg N))
  change ∑ n ∈ Finset.Icc 1 N, Real.sqrt (Δ n) ≤ _
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt hτ.le, Real.sq_sqrt hT0,
    Real.sq_sqrt (show 0 ≤ 1 + 2 * (ℓ + ρ) * T by positivity)]
  dsimp only [B] at hc
  nlinarith only [hc, mul_le_mul_of_nonneg_right hT (show
    0 ≤ M ^ 2 * τ * (1 + 2 * (ℓ + ρ) * T) by positivity)]

/-- The sum of the observer-independent errors is bounded by the turn term of order
`√τ`, a term of order `τ`, and the modulus evaluated at the step bound. -/
theorem FiniteChainComparison.sum_chainError_le
    (H : FiniteChainComparison (dom φ ∩ K) φ lam back r Λ c ω)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hU : IsRelaxedMMScheme φ τ ρ U) (hK : ∀ n ≤ N + 1, U n ∈ K) (hM : 0 ≤ M)
    (hshort : M * τ ≤ r) (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ lam (fwd n))
    (hT : (N : ℝ) * τ ≤ T) :
    ∑ n ∈ Finset.Icc 1 N, chainError U back fwd c ω τ ρ D n ≤
      c * (M * Real.sqrt τ * Real.sqrt T * Real.sqrt (1 + 2 * (ell lam + ρ) * T)) +
      T * ((2 * c * M ^ 2 + ρ / 2 * M * D) * τ + M * ω (M * τ)) := by
  let B := M * τ
  have hB : 0 ≤ B := mul_nonneg hM hτ.le
  have hω := H.modulus_nonneg B ⟨hB, hshort⟩
  have hC := H.c_nonneg
  have hmem (n : ℕ) (hn : n ≤ N + 1) : U n ∈ dom φ ∩ K := ⟨hU.mem_dom hτ n, hK n hn⟩
  have hturn := sum_relaxed_turns_le hbot hτ hρ (ell_nonneg lam) hU hM speed
    (fun n hn ↦ H.back_between _ (hmem (n + 1) (by omega)) _ (hmem n (by omega))
      ((dist_comm _ _).trans_le ((speed n hn.le).trans hshort)))
    (fun n ↦ ⟨(hf n).1, endpointInequality_mono (hf n).2 (neg_ell_le lam)⟩) hT
  let Δ := fun n ↦ Real.sqrt (DeltaSq (back (U n) (U (n - 1))) (fwd n))
  let b := (2 * c * M ^ 2 + ρ / 2 * M * D) * τ + M * ω B
  have hbn : 0 ≤ b := by dsimp [b]; positivity
  have each (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      chainError U back fwd c ω τ ρ D n ≤ c * Δ n + τ * b := by
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have hi : dseq U (i + 1) ≤ B := (dseq_succ U i).trans_le (speed i (by omega))
    have hi' : dseq U (i + 2) ≤ B := (dseq_succ U (i + 1)).trans_le (speed (i + 1) hh)
    have hωi := H.modulus_mono ⟨dist_nonneg, hi.trans hshort⟩ ⟨hB, hshort⟩ hi
    have hm := mul_le_mul hi (max_le hω hωi) (le_max_left _ _) hB
    have hs := mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ dist_nonneg hi 2)
      (pow_le_pow_left₀ dist_nonneg hi' 2)) hC
    have hr := mul_le_mul_of_nonneg_right hi (show 0 ≤ τ * (ρ / 2) * D by positivity)
    dsimp only [chainError, Δ, b, B, dseq] at hs hm hr ⊢
    simp only [Nat.add_one_sub_one] at hs hm hr ⊢
    linarith only [hs, hm, hr]
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 N) each
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_one_sub_one, nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hturn hC)
    (by simpa only [b, B, mul_assoc] using mul_le_mul_of_nonneg_right hT hbn))

end CurvatureSign
