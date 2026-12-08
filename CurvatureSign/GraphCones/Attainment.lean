module

public import CurvatureSign.GraphCones.Split

/-!
# Exact proximal attainment on a finite graph cone

A quadratic minorant at one finite-energy point gives a common small-mesh threshold.
At each anchor every finite sublevel of the proximal objective is then compact.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

include G in
theorem exact_steps {φ : PhysicalCone Γ → EReal} {lam : ℝ} (hbot : NeverBot φ)
    (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam) :
    ∃ τ₀ > (0 : ℝ), ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ a : PhysicalCone Γ,
      (∀ b : ℝ, IsCompact {z | mmFunctional φ τ a z ≤ (b : EReal)}) ∧
      ∃ z, z ∈ dom φ ∧ IsMMStep φ τ a z := by
  let : ProperSpace (PhysicalCone Γ) := G.cone_proper
  obtain ⟨x, hx⟩ := hdom
  obtain ⟨A, B, _, hB, _, hminor⟩ := exists_quadratic_lower_bound hbot hlsc hconv hx
  have hden : 0 < 4 * B + 2 := by linarith
  refine ⟨1 / (4 * B + 2), by positivity, ?_⟩
  intro τ hτ hsmall a
  have hcoef : 2 * B + 1 ≤ 1 / (2 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hden] at hsmall
    linarith only [hsmall]
  let K := A + 2 * B * dist a x ^ 2
  have hlow (z : PhysicalCone Γ) : ((dist a z ^ 2 - K : ℝ) : EReal) ≤ mmFunctional φ τ a z := by
    have hsq : dist z x ^ 2 ≤ 2 * dist a z ^ 2 + 2 * dist a x ^ 2 := by
      have h := dist_triangle z a x
      rw [dist_comm z a] at h
      nlinarith only [pow_le_pow_left₀ dist_nonneg h 2, sq_nonneg (dist a z - dist a x)]
    unfold mmFunctional
    refine le_trans ?_ (add_le_add (hminor z) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, div_eq_mul_inv]
    rw [one_div] at hcoef
    dsimp [K]
    linarith only [mul_le_mul_of_nonneg_left hsq hB,
      mul_le_mul_of_nonneg_right hcoef (sq_nonneg (dist a z))]
  have flsc := lowerSemicontinuous_mmFunctional hlsc τ a
  have compact (b : ℝ) : IsCompact {z | mmFunctional φ τ a z ≤ (b : EReal)} := by
    apply (isCompact_closedBall a (1 + |b + K|)).of_isClosed_subset (flsc.isClosed_preimage b)
    intro z hz
    have h := EReal.coe_le_coe_iff.mp ((hlow z).trans hz)
    rw [Metric.mem_closedBall, dist_comm z a]
    nlinarith only [h, le_abs_self (b + K), sq_nonneg (dist a z - 1 / 2)]
  refine ⟨compact, ?_⟩
  let b := (φ x).toReal + dist a x ^ 2 / (2 * τ)
  let U := {z | mmFunctional φ τ a z ≤ (b : EReal)}
  have hxU : x ∈ U := by
    change φ x + _ ≤ (((φ x).toReal + dist a x ^ 2 / (2 * τ) : ℝ) : EReal)
    rw [EReal.coe_add, coe_toReal_of_mem_dom hbot hx]
  obtain ⟨z, hz, hmin⟩ := (flsc.lowerSemicontinuousOn U).exists_isMinOn ⟨x, hxU⟩ (compact b)
  have hobj : mmFunctional φ τ a z ≤ (b : EReal) := hz
  have hφz : φ z ≤ mmFunctional φ τ a z := by
    apply le_add_of_nonneg_right
    exact_mod_cast div_nonneg (sq_nonneg _) (by positivity : 0 ≤ 2 * τ)
  refine ⟨z, (hφz.trans hobj).trans_lt (EReal.coe_lt_top b), fun y ↦ ?_⟩
  by_cases hy : y ∈ U
  · exact hmin hy
  · exact hobj.trans (le_of_not_ge hy)

end CurvatureSign.GraphCone.FiniteMetricLink
