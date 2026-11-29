module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# Recovering two time derivatives from a cubic remainder

codex, 2026-11-21. The values of the linear and quadratic coefficients of a
vector-valued curve agree with its derivatives at the base time by uniqueness
of its second Taylor polynomial.
-/

@[expose] public section

namespace EVIPaper

open Asymptotics Filter Metric Set
open scoped Topology

/-- A two-sided cubic remainder determines the first and second derivatives at zero. -/
theorem deriv_eq_of_isBigO_sub_quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {v₀ a b : V} (hf : ContDiffAt ℝ 2 f 0)
    (hR : (fun h : ℝ ↦ f h - (v₀ + h • a + h ^ 2 • b)) =O[𝓝 0] (fun h : ℝ ↦ |h| ^ 3)) :
    deriv f 0 = a ∧ deriv (deriv f) 0 = (2 : ℝ) • b := by
  have h0 : f 0 = v₀ := by
    have hz := mem_of_mem_nhds hR.eq_zero_imp
    apply sub_eq_zero.mp
    simpa using hz (by simp)
  have h3 : (fun h : ℝ ↦ f h - (v₀ + h • a + h ^ 2 • b)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) := by
    apply isBigO_norm_right.mp
    simpa only [Real.norm_eq_abs, abs_pow] using hR
  have hlin : deriv f 0 = a := by
    have hb : (fun h : ℝ ↦ h ^ 2 • b) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
      simpa only [smul_eq_mul, mul_one] using
        (isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).smul (isBigO_const_one ℝ b (𝓝 (0 : ℝ)))
    have H := (h3.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 3))).add
      (hb.trans_isLittleO (isLittleO_pow_id (by norm_num : 1 < 2)))
    apply HasDerivAt.deriv
    apply HasDerivAt.of_isLittleO
    refine H.congr (fun h ↦ ?_) (fun h ↦ (sub_zero h).symm)
    rw [sub_zero, h0]
    abel
  refine ⟨hlin, ?_⟩
  obtain ⟨U, hU, hUdiff⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hx : (0 : ℝ) ∈ ball 0 r := mem_ball_self hr
  have hu : UniqueDiffOn ℝ (ball (0 : ℝ) r) := isOpen_ball.uniqueDiffOn
  have h₁ := iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu (hf.of_le (by norm_num)) hx
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (n := 2) hu hf hx
  let c := (2 : ℝ)⁻¹ • deriv (deriv f) 0
  have heval (h : ℝ) : taylorWithinEval f 2 (ball 0 r) 0 h = v₀ + h • a + h ^ 2 • c := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h₁, h₂]
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, h0, hlin]
    norm_num [c, smul_smul]
    module
  have ht := taylor_isLittleO (n := 2) (convex_ball (0 : ℝ) r) hx (hUdiff.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (ball_mem_nhds 0 hr)] at ht
  have ht' : (fun h : ℝ ↦ f h - (v₀ + h • a + h ^ 2 • c)) =o[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    simpa only [heval, sub_zero] using ht
  have hdiff : (fun h : ℝ ↦ h ^ 2 • (c - b)) =o[𝓝 0] (fun h : ℝ ↦ h ^ 2) := by
    apply ((h3.trans_isLittleO (isLittleO_pow_pow (by norm_num : 2 < 3))).sub ht').congr_left
    intro h
    rw [smul_sub]
    abel
  have hc : Tendsto (fun _ : ℝ ↦ c - b) (𝓝[>] 0) (𝓝 0) := by
    apply (hdiff.tendsto_inv_smul_nhds_zero.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact inv_smul_smul₀ (pow_ne_zero 2 (show 0 < h from hh).ne') _
  have hcb : c = b := sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)
  have H := congrArg (fun z : V ↦ (2 : ℝ) • z) hcb
  simpa only [c, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using H

end EVIPaper
