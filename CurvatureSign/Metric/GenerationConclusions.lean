module

public import CurvatureSign.Metric.ChainGeneration
public import CurvatureSign.Metric.RelaxedComparison

/-!
# Flow generation and convergence of all selections

An attained finite prefix can be followed by steps of positive relaxation. This allows
the convergence and rate statements to quantify over any choices on the observation horizon.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ ρ : ℝ} {S : ℝ → X → X}

/-- Every chosen prefix has an infinite continuation with any positive bound at least as
large as its original relaxation. The threshold is uniform over all nodes and parameters. -/
theorem GenerationStanding.extend_prefix (h : GenerationStanding φ lam) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ {ρ ρ' : ℝ}, ρ ≤ ρ' → 0 < ρ' →
      ∀ {U : ℕ → X}, U 0 ∈ dom φ → ∀ N, (∀ n < N, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1))) →
        ∃ V, IsRelaxedMMScheme φ τ ρ' V ∧ ∀ n ≤ N, V n = U n := by
  obtain ⟨τ₀, hτ₀, schemes⟩ := h.exists_relaxedMMScheme
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τ hτ hsmall ρ ρ' hle hρ' U hx N hsteps
  have hdom (n : ℕ) (hn : n ≤ N) : U n ∈ dom φ := by
    induction n with
    | zero => exact hx
    | succ n ih => exact (hsteps n hn).mem_dom hτ (ih (by omega))
  obtain ⟨W, hw0, hw⟩ := schemes τ hτ hsmall ρ' hρ' (U N) (hdom N le_rfl)
  let V := fun n ↦ if n ≤ N then U n else W (n - N)
  have hpre (n : ℕ) (hn : n ≤ N) : V n = U n := by simp [V, hn]
  have htail (n : ℕ) (hn : N ≤ n) : V n = W (n - N) := by
    rcases hn.eq_or_lt with rfl | hn
    · simp [V, hw0]
    · simp [V, hn.not_ge]
  refine ⟨V, ⟨hpre 0 (Nat.zero_le _) ▸ hx, ?_⟩, hpre⟩
  intro n
  by_cases hn : n < N
  · rw [hpre n hn.le, hpre _ hn]
    exact (hsteps n hn).mono hle
  · rw [htail n (by omega), htail (n + 1) (by omega), show n + 1 - N = n - N + 1 by omega]
    exact hw (n - N)

/-- The assertions common to Theorems `t:split`, `t:chain-generation` and Corollary `c:near-straight`. Both error bounds include
finite prefixes, with arbitrary selection and relaxation up to the stated bound. -/
structure MovementConclusions (φ : X → EReal) (lam : ℝ) (S : ℝ → X → X) : Prop where
  flow : GeneratesEVI φ lam S
  existence : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ ρ : ℝ, 0 < ρ → ∀ x ∈ dom φ,
    ∃ U : ℕ → X, U 0 = x ∧ IsRelaxedMMScheme φ τ ρ U
  convergence : ∀ x ∈ dom φ, ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (U : ℕ → X) (N : ℕ), U 0 = x →
      (∀ n < N, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1))) →
      ∀ t ∈ Icc 0 T, ⌈t / τ⌉₊ ≤ N → dist (pcInterp τ U t) (S t x) < ε
  rate : ∀ x ∈ dom φ, metricSlope φ x < ⊤ → ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 ≤ T →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (U : ℕ → X) (N : ℕ), U 0 = x →
      (∀ n < N, IsRelaxedMMStep φ τ ρ (U n) (U (n + 1))) →
      ∀ t ∈ Icc 0 T, ⌈t / τ⌉₊ ≤ N → dist (pcInterp τ U t) (S t x) ≤ C * Real.sqrt τ

/-- Global comparison after generation, including the case of exact steps attained only on a
finite prefix. Bounded step-dependent relaxation is covered by monotonicity of each step. -/
theorem movementConclusions_of_flow (h : GenerationStanding φ lam) (hS : GeneratesEVI φ lam S) :
    MovementConclusions φ lam S := by
  obtain ⟨v, hv, extend⟩ := h.extend_prefix
  refine ⟨hS, ?_, ?_, ?_⟩
  · obtain ⟨v', hv', hs⟩ := h.exists_relaxedMMScheme
    refine ⟨v', hv', ?_⟩
    intro τ hτ hτv ρ hρ x hx
    obtain ⟨U, hU0, step⟩ := hs τ hτ hτv ρ hρ x hx
    exact ⟨U, hU0, hU0 ▸ hx, step⟩
  · intro x hx ρ hρ T hT ε hε
    have hpos : 0 < ρ + 1 := by linarith
    have hconv := relaxedSchemes_uniform h.neverBot h.lsc h.convex hS.1 hx hpos.le hT hε
    filter_upwards [Ioc_mem_nhdsGT hv, hconv] with τ hτ he U N hU0 hsteps t ht hn
    obtain ⟨V, hV, hagree⟩ := extend τ hτ.1 hτ.2 (by linarith : ρ ≤ ρ + 1) hpos
      (hU0 ▸ hx) N hsteps
    have hbound := he V ((hagree 0 (Nat.zero_le N)).trans hU0) hV t ht
    change dist (V ⌈t / τ⌉₊) _ < ε at hbound
    rwa [hagree _ hn] at hbound
  · intro x hx hfin ρ hρ T hT
    let b := ell lam + 2 * (ρ + 1)
    have hℓ := ell_nonneg lam
    have hpos : 0 < ρ + 1 := by linarith
    let C := (Real.sqrt (T + 1) + 1 + T * (ρ + 1) / 2) *
      Real.exp (3 * b * (T + 1)) * slopeR φ x
    have small : Tendsto (fun τ : ℝ ↦ 12 * b * τ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun τ : ℝ ↦ τ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul
        (12 * b)
    refine ⟨C, by dsimp [C]; have := slopeR_nonneg φ x; positivity, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hv, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
      small.eventually (Iio_mem_nhds zero_lt_one)] with τ hτ hτ1 hs U N hU0 hsteps t ht hn
    obtain ⟨V, hV, hagree⟩ := extend τ hτ.1 hτ.2 (by linarith : ρ ≤ ρ + 1) hpos
      (hU0 ▸ hx) N hsteps
    have hbound := relaxedSchemes_rate h.neverBot h.lsc h.convex hS.1 hx hfin hpos.le ht
      hτ.1 hτ1.2 (le_of_lt hs) hV ((hagree 0 (Nat.zero_le _)).trans hU0)
    change dist (V ⌈t / τ⌉₊) _ ≤ C * Real.sqrt τ at hbound
    rwa [hagree _ hn] at hbound

/-- Theorem `t:chain-generation`. Finite-chain comparison gives all the generation and scheme conclusions. -/
theorem finiteChain_generation (h : GenerationStanding φ lam) (H : FiniteChainPatches φ lam) :
    ∃ S, MovementConclusions φ lam S := by
  obtain ⟨S, hS⟩ := H.flow h
  exact ⟨S, movementConclusions_of_flow h hS⟩

/-- Theorem `t:split`. The spatial split gives all the generation and scheme conclusions. -/
theorem spatial_generation (h : GenerationStanding φ lam) (H : SpatialPatches φ lam) :
    ∃ S, MovementConclusions φ lam S :=
  finiteChain_generation h H.toFiniteChainPatches

end CurvatureSign
