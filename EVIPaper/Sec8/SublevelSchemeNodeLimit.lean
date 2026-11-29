module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.Main
import Mathlib.Tactic

/-! codex. Passing a closed bound on exact scheme nodes to a sublevel flow at the same time. -/

@[expose] public section

namespace EVIPaper.Sec8

open Sec2 Set Filter Topology

variable {X : Type*} [MetricSpace X] [GeodesicSpace X] {φ : X → EReal} {lamc g : ℝ → ℝ}

/-- A closed bound at the exact terminal nodes passes to the sublevel flow at that time.
Only schemes at sufficiently small steps are needed. Author: codex. -/
theorem sublevel_mem_closed_of_terminal_nodes (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hnonneg : ∀ y, 0 ≤ φ y) {S : ℝ → X → X}
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    {x : X} (hx : x ∈ dom φ) {τstar T t : ℝ} (hstar : 0 < τstar)
    (hex : ∀ τ : ℝ, 0 < τ → τ ≤ τstar → ∃ U, U 0 = x ∧ IsMMScheme φ τ U)
    {C : Set X} (hC : IsClosed C)
    (hnodes : ∀ τ : ℝ, 0 < τ → τ ≤ τstar → ∀ U, U 0 = x → IsMMScheme φ τ U →
      ∀ n : ℕ, (n : ℝ) * τ = t → U n ∈ C) (ht : t ∈ Icc 0 T) : S t x ∈ C := by
  rcases ht.1.eq_or_lt with ht0 | htpos
  · subst t
    obtain ⟨U, hU₀, hU⟩ := hex τstar hstar le_rfl
    simpa only [(hS x hx).1, hU₀] using hnodes τstar hstar le_rfl U hU₀ hU 0 (by simp)
  rw [← hC.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let step (n : ℕ) := t / ((n : ℝ) + 1)
  have hstep : Tendsto step atTop (𝓝 0) := by
    simpa [step, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  let ℓ := -lamc (φ x).toReal
  have hℓ : 0 ≤ ℓ := neg_nonneg.mpr (hSL.lam_nonpos _)
  have hden : 0 < 12 * ℓ + 1 := by positivity
  have hcut : 0 < min τstar (min 1 (1 / (12 * ℓ + 1))) := lt_min hstar (lt_min zero_lt_one (by positivity))
  have hpow := ((Real.continuous_rpow_const (by norm_num : 0 ≤ (1 : ℝ) / 4)).tendsto 0).comp hstep
  have hrate : Tendsto (fun n ↦ rateConst T ℓ * Real.sqrt (φ x).toReal * step n ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 : ℝ) / 4 ≠ 0), mul_zero]
      using hpow.const_mul (rateConst T ℓ * Real.sqrt (φ x).toReal)
  obtain ⟨n, hτc, hrateε⟩ := ((hstep.eventually_lt_const hcut).and (hrate.eventually_lt_const hε)).exists
  have hτ : 0 < step n := div_pos htpos (by positivity)
  obtain ⟨U, hU₀, hU⟩ := hex (step n) hτ (hτc.le.trans (min_le_left _ _))
  have htime : ((n + 1 : ℕ) : ℝ) * step n = t := by
    simp [step, div_eq_mul_inv, mul_left_comm, (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hsmall := (le_div_iff₀ hden).mp (hτc.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdist := (sub_mm_flow hlsc hSL hnonneg hS hsemi hx hτ
    (hτc.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (by change 12 * ℓ * step n ≤ 1; nlinarith)
    hU hU₀ ht).1
  have hnode : piecewiseConstant (step n) U t = U (n + 1) :=
    (congrArg (piecewiseConstant (step n) U) htime.symm).trans (piecewiseConstant_node hτ U _)
  rw [hnode] at hdist
  exact ⟨U (n + 1), hnodes _ hτ (hτc.le.trans (min_le_left _ _)) U hU₀ hU _ htime,
    hdist.trans_lt hrateε⟩

/-- A closed set containing all exact nodes on a fixed horizon for sufficiently small steps
contains the values of the generated sublevel flow, including the right endpoint. -/
theorem sublevel_mem_closed_of_scheme_nodes (hlsc : LowerSemicontinuous φ) (hSL : SL φ lamc g)
    (hnonneg : ∀ y, 0 ≤ φ y) {S : ℝ → X → X}
    (hS : ∀ x ∈ dom φ, S 0 x = x ∧ IsSublevelSolution φ lamc (fun t ↦ S t x))
    (hsemi : ∀ x ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) x = S t (S s x))
    {x : X} (hx : x ∈ dom φ) (hex : ∀ τ : ℝ, 0 < τ → ∃ U, U 0 = x ∧ IsMMScheme φ τ U)
    {τstar T t : ℝ} (hstar : 0 < τstar) {C : Set X} (hC : IsClosed C)
    (hnodes : ∀ τ : ℝ, 0 < τ → τ ≤ τstar → ∀ U, U 0 = x → IsMMScheme φ τ U →
      ∀ n : ℕ, (n : ℝ) * τ ≤ T → U n ∈ C) (ht : t ∈ Icc 0 T) : S t x ∈ C := by
  apply sublevel_mem_closed_of_terminal_nodes hlsc hSL hnonneg hS hsemi hx hstar
    (fun τ hτ _ ↦ hex τ hτ) hC _ ht
  intro τ hτ hsmall U h₀ hU n hn
  exact hnodes τ hτ hsmall U h₀ hU n (hn.trans_le ht.2)

end EVIPaper.Sec8
