module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.FiniteEnergyError
import Mathlib.Tactic

/-!
# Limits of exact nodes on a fixed time horizon

A positive-time flow value can be approximated by scheme nodes whose mesh times equal the
prescribed time, including the right endpoint of the horizon. This transfers closed-set
bounds from nodes to the finite-energy flow.

Author: codex
-/

@[expose] public section

namespace EVIPaper.Sec5

open Sec2 Set Filter Topology

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {F : ℝ → X → X}
  {x : X} {τe τstar T t : ℝ}

/-- For any positive step cutoff and tolerance, some exact scheme has a node at precisely
time `t` within that tolerance of the finite-energy flow. At time zero the witness is node zero. -/
theorem FiniteEnergyMMFlow.exists_exact_node_near (hF : FiniteEnergyMMFlow φ lam F)
    (hx : x ∈ dom φ) (hτe : 0 < τe)
    (hex : ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ τ U)
    (hstar : 0 < τstar) (ht : t ∈ Icc 0 T) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ τstar ∧ ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ τ U ∧
      ∃ n : ℕ, (n : ℝ) * τ = t ∧ dist (U n) (F t x) < ε := by
  have hsmall : 0 < min τe τstar := lt_min hτe hstar
  rcases ht.1.eq_or_lt with ht0 | htpos
  · subst t
    obtain ⟨U, hU₀, hU⟩ := hex (min τe τstar) hsmall (min_le_left _ _)
    exact ⟨_, hsmall, min_le_right _ _, U, hU₀, hU, 0, by simp,
      by simpa [hU₀, hF.flow.map_zero x (mem_univ x)] using hε⟩
  · let step (n : ℕ) := t / ((n : ℝ) + 1)
    have hstep : Tendsto step atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [step, div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
      · exact Eventually.of_forall fun n ↦ div_pos htpos (by positivity)
    have hcut : 0 < min (1 : ℝ) (1 / (12 * ell lam + 1)) := by
      have := ell_nonneg lam
      positivity
    have hunif := (hF.convergence x hx T (ht.1.trans ht.2)).eventually_uniform hcut hε
    obtain ⟨n, hτ, happrox⟩ := ((hstep.eventually (Ioc_mem_nhdsGT hsmall)).and
      (hstep.eventually hunif)).exists
    obtain ⟨U, hU₀, hU⟩ := hex (step n) hτ.1 (hτ.2.trans (min_le_left _ _))
    have htime : ((n + 1 : ℕ) : ℝ) * step n = t := by
      simp [step, div_eq_mul_inv, mul_left_comm, (by positivity : (n : ℝ) + 1 ≠ 0)]
    have hnode : piecewiseConstant (step n) U t = U (n + 1) :=
      (congrArg (piecewiseConstant (step n) U) htime.symm).trans
        (piecewiseConstant_node hτ.1 U (n + 1))
    exact ⟨step n, hτ.1, hτ.2.trans (min_le_right _ _), U, hU₀, hU, n + 1,
      htime, hnode ▸ (happrox U hU₀ hU t ht).1⟩

/-- A closed set containing all nodes with times at most `T` for sufficiently small steps
contains each flow value on `[0,T]`. The existence and node-bound cutoffs may differ. -/
theorem FiniteEnergyMMFlow.mem_closed_of_scheme_nodes (hF : FiniteEnergyMMFlow φ lam F)
    (hx : x ∈ dom φ) (hτe : 0 < τe)
    (hex : ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∃ U : ℕ → X, U 0 = x ∧ IsMMScheme φ τ U)
    (hstar : 0 < τstar) {C : Set X} (hC : IsClosed C)
    (hnodes : ∀ τ : ℝ, 0 < τ → τ ≤ τstar → ∀ U : ℕ → X, U 0 = x → IsMMScheme φ τ U →
      ∀ n : ℕ, (n : ℝ) * τ ≤ T → U n ∈ C) (ht : t ∈ Icc 0 T) : F t x ∈ C := by
  rw [← hC.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨τ, hτ, hτs, U, hU₀, hU, n, htime, hdist⟩ :=
    hF.exists_exact_node_near hx hτe hex hstar ht hε
  exact ⟨U n, hnodes τ hτ hτs U hU₀ hU n (htime.trans_le ht.2),
    by rwa [dist_comm (F t x) (U n)]⟩

end EVIPaper.Sec5
