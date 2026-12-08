module

public import CurvatureSign.Metric.SpatialChain
public import CurvatureSign.Metric.RelaxedGrid

/-!
# A discrete EVI on a finite-chain patch

Once the moving chords have been chosen, every observer on the patch sees the same sequence of
errors. The restriction of the energy enters only in the conclusion of the comparison.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ ρ r Λ c M D : ℝ} {K : Set X}
  {ω : ℝ → ℝ} {back : X → X → ℝ → X} {U : ℕ → X} {fwd : ℕ → ℝ → X} {N : ℕ}

/-- The observer-independent part of the node error, including the relaxation term.
The maximum extends the modulus nonnegatively to arguments beyond its cutoff. -/
noncomputable def chainError (U : ℕ → X) (back : X → X → ℝ → X) (fwd : ℕ → ℝ → X)
    (c : ℝ) (ω : ℝ → ℝ) (τ ρ D : ℝ) (n : ℕ) : ℝ :=
  c * (Real.sqrt (DeltaSq (back (U n) (U (n - 1))) (fwd n)) +
    dseq U n ^ 2 + dseq U (n + 1) ^ 2) + dseq U n * max 0 (ω (dseq U n)) +
      τ * (ρ / 2 * dseq U n * D)

/-- The finite-chain inequality gives the discrete EVI on every consecutive part of a
trapped ambient relaxed grid. Endpoints through the extra successor belong to the patch. -/
theorem FiniteChainComparison.discreteEVI
    (H : FiniteChainComparison (dom φ ∩ K) φ lam back r Λ c ω)
    (hbot : NeverBot φ) (hw : MSConvex φ lam) (hτ : 0 < τ) (hρ : 0 ≤ ρ)
    (hD : 0 ≤ D) (diam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hU : IsRelaxedMMScheme φ τ ρ U) (hK : ∀ n ≤ N + 1, U n ∈ K)
    (hM : 0 ≤ M) (hshort : M * τ ≤ r) (speed : ∀ n ≤ N, dist (U n) (U (n + 1)) ≤ M * τ)
    (hf : ∀ n, IsGeodesicBetween (fwd n) (U n) (U (n + 1)) ∧ EndpointInequality φ lam (fwd n)) :
    DiscreteEVI (restrictTop φ K) (ell lam) τ N U (chainError U back fwd c ω τ ρ D)
      (2 * Λ * (M * τ)) := by
  have hΛ := H.Λ_nonneg
  have hdom := hU.mem_dom hτ
  have hpatch (n : ℕ) (hn : n ≤ N + 1) : U n ∈ dom φ ∩ K := ⟨hdom n, hK n hn⟩
  refine ⟨hτ, ell_nonneg lam, ?_, ?_, ?_, by positivity, ?_⟩
  · intro n hn
    rw [dom_restrictTop]
    exact hpatch n (by omega)
  · intro n hn
    rw [restrictTop_of_mem (hK _ (by omega)), restrictTop_of_mem (hK _ (by omega))]
    exact (hU.step n).energy_le hτ
  · intro n
    unfold chainError
    have hc := H.c_nonneg
    have hd : 0 ≤ dseq U n := dist_nonneg
    positivity
  intro w hwK j k hj hjk hk
  rw [dom_restrictTop] at hwK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = m + l := ⟨k - m, by omega⟩
  have hl : 0 < l := by omega
  choose obs hobs using fun n ↦ hw (U n) (hdom n) w hwK.1
  let V := fun i ↦ U (m + i)
  let F := fun i ↦ fwd (m + (i + 1))
  let O := fun i ↦ obs (m + (i + 1))
  have hadm : AdmissibleChain (dom φ ∩ K) φ lam r l V w F O := by
    refine ⟨fun i hi ↦ hpatch _ (by omega), hwK, fun i hi ↦ ?_, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · exact (speed (m + i) (by omega)).trans hshort
    · exact hf (m + (i + 1))
    · exact hobs (m + (i + 1))
  have hchain := H.bound l hl V w F O hadm
  let p := fun i ↦ upProd (back (V (i + 1)) (V i)) (O i)
  let geom := fun i ↦ c * (Real.sqrt (DeltaSq (back (V (i + 1)) (V i)) (F i)) +
    dseq V (i + 1) ^ 2 + dseq V (i + 2) ^ 2) + dseq V (i + 1) * ω (dseq V (i + 1))
  let test := fun n ↦ τ * ((restrictTop φ K w).toReal - (restrictTop φ K (U n)).toReal +
    ell lam / 2 * dist (U n) w ^ 2) + chainError U back fwd c ω τ ρ D n
  have point (i : ℕ) (hi : i < l) : p i + geom i ≤ test (m + (i + 1)) := by
    let n := m + i
    have hn : n ≤ N := by dsimp [n]; omega
    have hξ := H.back_between _ (hpatch (n + 1) (by omega)) _ (hpatch n (by omega))
      ((dist_comm _ _).trans_le ((speed n hn).trans hshort))
    have hη := hobs (n + 1)
    have hpair := (hU.step n).pairing_le hbot hτ (ell_nonneg lam) (hdom n)
      hwK.1 hξ hη.1 (endpointInequality_mono hη.2 (neg_ell_le lam))
    have hdis := diam _ (hK (n + 1) (by omega)) _ hwK.2
    have hrho : τ * (ρ / 2 * dist (U n) (U (n + 1)) * dist (U (n + 1)) w) ≤
        τ * (ρ / 2 * dist (U n) (U (n + 1)) * D) := by gcongr
    have hmod := mul_le_mul_of_nonneg_left (le_max_right 0 (ω (dseq U (n + 1))))
      (show 0 ≤ dseq U (n + 1) from dist_nonneg)
    change p i + geom i ≤ test (n + 1)
    dsimp only [test, p, geom, V, F, O, chainError]
    rw [restrictTop_of_mem hwK.2, restrictTop_of_mem (hK _ (by omega))]
    simp only [dseq_succ, Nat.add_one_sub_one, Fsq] at hpair hmod ⊢
    dsimp only [n] at hpair hrho hmod ⊢
    simp only [← Nat.add_assoc] at *
    linarith only [hpair, hrho, hmod]
  have hnodes : (∑ i ∈ Finset.range l, p i) + (∑ i ∈ Finset.range l, geom i) ≤
      ∑ i ∈ Finset.range l, test (m + (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ point i (Finset.mem_range.mp hi)
  have hend : Λ * (dseq V 1 + dseq V (l + 1)) ≤ 2 * Λ * (M * τ) := by
    rw [dseq_one, dseq_succ]
    have hd1 := speed m (by omega)
    have hd2 := speed (m + l) hk
    dsimp [V]
    rw [Nat.add_zero, ← Nat.add_assoc]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hΛ]
  change Fsq w (V l) - Fsq w (V 0) ≤ (∑ i ∈ Finset.range l, p i) + _ +
    ∑ i ∈ Finset.range l, geom i at hchain
  change Fsq w (U (m + l)) - Fsq w (U ((m + 1) - 1)) ≤
    (∑ n ∈ Finset.Icc (m + 1) (m + l), test n) + _
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_one_sub_one, show m + l + 1 - (m + 1) = l by omega,
    show ∀ i, m + 1 + i = m + (i + 1) by intro i; omega]
  simpa only [V, Nat.add_zero] using
    (show Fsq w (V l) - Fsq w (V 0) ≤ _ + 2 * Λ * (M * τ) by linarith only [hchain, hnodes, hend])

end CurvatureSign
