/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# The logarithmic marginal perspective in LMS23, Remark 2.11

Author: codex

The variables are nonnegative radii and a nonnegative transported mass θ.
The overlap k is the truncated cosine. The closed entropy perspective includes
zero reference mass, and zero transported mass has zero transportation cost.
-/

namespace Codex.LMS23.MarginalPerspective

open Filter InformationTheory Real Set
open scoped Topology

/-- This gives the infinite recession cost for positive transport from zero reference mass. -/
theorem entropy_recession : Tendsto (fun u : ℝ ↦ klFun u / u) atTop atTop := by
  have h : Tendsto (fun u : ℝ ↦ log u + (-1)) atTop atTop :=
    tendsto_log_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  apply (le_div_iff₀ hu).2
  unfold klFun
  nlinarith

private noncomputable def entropy (m θ : ℝ) : EReal :=
  if m = 0 then (if θ = 0 then 0 else ⊤) else ((m * klFun (θ / m) : ℝ) : EReal)

private noncomputable def transport (k θ : ℝ) : EReal :=
  if θ = 0 then 0 else if k = 0 then ⊤ else ((-2 * θ * log k : ℝ) : EReal)

/-- The two marginal terms plus the linear transport cost. -/
noncomputable def objective (r₀ r₁ k θ : ℝ) : EReal :=
  entropy (r₀ ^ 2) θ + entropy (r₁ ^ 2) θ + transport k θ

private def coneValue (r₀ r₁ k : ℝ) : ℝ := r₀ ^ 2 + r₁ ^ 2 - 2 * (r₀ * r₁ * k)

private theorem marginal_at_zero (m : ℝ) : entropy m 0 = (m : EReal) := by
  by_cases hm : m = 0 <;> simp [entropy, hm, klFun_zero]

theorem zero_transport (r₀ r₁ k : ℝ) : objective r₀ r₁ k 0 = ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : EReal) := by
  simp [objective, marginal_at_zero, transport, EReal.coe_add]

private theorem degenerate {r₀ r₁ k θ : ℝ} (h : r₀ * r₁ * k = 0) (hθ : θ ≠ 0) :
    objective r₀ r₁ k θ = ⊤ := by
  by_cases ha : r₀ = 0 <;> by_cases hb : r₁ = 0 <;> by_cases hk : k = 0 <;>
    simp_all [objective, entropy, transport, -EReal.coe_mul, -EReal.coe_pow,
      -EReal.coe_neg, ← EReal.coe_add]

private noncomputable def finiteCost (r₀ r₁ k θ : ℝ) : ℝ :=
  r₀ ^ 2 * klFun (θ / r₀ ^ 2) + r₁ ^ 2 * klFun (θ / r₁ ^ 2) + (-2 * θ * log k)

private theorem positive_cost {r₀ r₁ k θ : ℝ} (ha : r₀ ≠ 0) (hb : r₁ ≠ 0)
    (hk : k ≠ 0) (hθ : θ ≠ 0) : objective r₀ r₁ k θ = (finiteCost r₀ r₁ k θ : EReal) := by
  simp [objective, entropy, transport, ha, hb, hk, hθ, finiteCost, EReal.coe_add]

/-- For positive arguments the difference from the cone cost is one logarithmic entropy. -/
private theorem entropy_gap {r₀ r₁ k θ : ℝ} (ha : r₀ ≠ 0) (hb : r₁ ≠ 0)
    (hk : k ≠ 0) (hθ : θ ≠ 0) :
    finiteCost r₀ r₁ k θ =
      coneValue r₀ r₁ k + 2 * (r₀ * r₁ * k) * klFun (θ / (r₀ * r₁ * k)) := by
  unfold finiteCost coneValue klFun
  rw [log_div hθ (pow_ne_zero 2 ha), log_div hθ (pow_ne_zero 2 hb),
    log_div hθ (mul_ne_zero (mul_ne_zero ha hb) hk), log_pow, log_pow,
    log_mul (mul_ne_zero ha hb) hk, log_mul ha hb]
  field_simp [ha, hb, hk]
  ring

/-- A minimizing transported mass, and the lower bound for every competitor, including θ=0. -/
theorem optimum (r₀ r₁ k : ℝ) (ha : 0 ≤ r₀) (hb : 0 ≤ r₁) (hk : 0 ≤ k) :
    objective r₀ r₁ k (r₀ * r₁ * k) = (coneValue r₀ r₁ k : EReal) ∧
    ∀ θ ≥ 0, (coneValue r₀ r₁ k : EReal) ≤ objective r₀ r₁ k θ := by
  have hq : 0 ≤ r₀ * r₁ * k := mul_nonneg (mul_nonneg ha hb) hk
  have hz : (coneValue r₀ r₁ k : EReal) ≤ objective r₀ r₁ k 0 := by
    rw [zero_transport, EReal.coe_le_coe_iff]
    unfold coneValue
    linarith
  by_cases h : r₀ * r₁ * k = 0
  · constructor
    · rw [h, zero_transport]
      simp [coneValue, h]
    · intro θ _
      by_cases hθ : θ = 0
      · simpa [hθ] using hz
      · rw [degenerate h hθ]
        exact le_top
  · obtain ⟨h₀, h₁, hₖ⟩ : r₀ ≠ 0 ∧ r₁ ≠ 0 ∧ k ≠ 0 := by
      simpa [mul_eq_zero, not_or, and_assoc] using h
    constructor
    · rw [positive_cost h₀ h₁ hₖ h, entropy_gap h₀ h₁ hₖ h, div_self h, klFun_one]
      simp
    · intro θ hθ
      by_cases ht : θ = 0
      · simpa [ht] using hz
      · rw [positive_cost h₀ h₁ hₖ ht, entropy_gap h₀ h₁ hₖ ht, EReal.coe_le_coe_iff]
        have hf := klFun_nonneg (div_nonneg hθ hq)
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) hf)

/-- The infimum printed in the source, with θ restricted to be strictly positive. -/
theorem positive_only_infimum {r₀ r₁ k : ℝ} (ha : 0 ≤ r₀) (hb : 0 ≤ r₁) (hk : 0 ≤ k) :
    (⨅ θ : Ioi (0 : ℝ), objective r₀ r₁ k θ.val) =
      if r₀ * r₁ * k = 0 then ⊤ else (coneValue r₀ r₁ k : EReal) := by
  by_cases h : r₀ * r₁ * k = 0
  · rw [ite_eq_left h]
    exact iInf_eq_top.mpr (fun θ ↦ degenerate h θ.property.ne')
  · rw [ite_eq_right h]
    have hq : 0 < r₀ * r₁ * k := lt_of_le_of_ne (mul_nonneg (mul_nonneg ha hb) hk) (Ne.symm h)
    obtain ⟨hat, hmin⟩ := optimum r₀ r₁ k ha hb hk
    apply le_antisymm
    · exact (iInf_le (fun θ : Ioi (0 : ℝ) ↦ objective r₀ r₁ k θ.val) ⟨_, hq⟩).trans hat.le
    · exact le_iInf (fun θ ↦ hmin θ.val θ.property.le)

/-- The corrected minimum is attained on the entire metric cone, including the apex and cutoff. -/
theorem squared_cone_minimum {r₀ r₁ d : ℝ} (ha : 0 ≤ r₀) (hb : 0 ≤ r₁) (hd : 0 ≤ d) :
    let k := cos (min d (π / 2))
    IsLeast (objective r₀ r₁ k '' Ici 0) ((r₀ ^ 2 + r₁ ^ 2 - 2 * (r₀ * r₁ * k) : ℝ) : EReal) := by
  dsimp only
  let k := cos (min d (π / 2))
  have hmin : 0 ≤ min d (π / 2) := le_min hd pi_div_two_pos.le
  have hk : 0 ≤ k := cos_nonneg_of_mem_Icc
    ⟨le_trans (neg_nonpos.mpr pi_div_two_pos.le) hmin, min_le_right _ _⟩
  obtain ⟨heq, hbound⟩ := optimum r₀ r₁ k ha hb hk
  refine ⟨⟨r₀ * r₁ * k, mul_nonneg (mul_nonneg ha hb) hk, heq⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact hbound θ hθ

/-- Coincident base points give k=1. The strictly positive-mass infimum at the apex is infinite. -/
theorem finite_cost_apex_counterexample :
    (⨅ θ : Ioi (0 : ℝ), objective 0 1 1 θ.val) = ⊤ ∧
    objective 0 1 1 0 = 1 ∧ coneValue 0 1 1 = 1 := by
  constructor
  · exact iInf_eq_top.mpr (fun θ ↦ degenerate (by norm_num) θ.property.ne')
  · rw [zero_transport]
    norm_num [coneValue]

/-- The finite-cost positive-θ infima from positive radii approach 1 at the apex. -/
theorem raw_infimum_limit_at_apex :
    Tendsto (fun r : ℝ ↦ ⨅ θ : Ioi (0 : ℝ), objective r 1 1 θ.val) (𝓝[>] 0) (𝓝 (1 : EReal)) := by
  have hc : Continuous (fun r : ℝ ↦ ((coneValue r 1 1 : ℝ) : EReal)) := by
    apply EReal.continuous_coe_iff.mpr
    unfold coneValue
    fun_prop
  have hlim : Tendsto (fun r : ℝ ↦ ((coneValue r 1 1 : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (1 : EReal)) := by
    simpa [coneValue] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  simpa [hr'.ne'] using (positive_only_infimum hr'.le zero_le_one zero_le_one).symm

#print axioms entropy_recession
#print axioms zero_transport
#print axioms optimum
#print axioms positive_only_infimum
#print axioms squared_cone_minimum
#print axioms finite_cost_apex_counterexample
#print axioms raw_infimum_limit_at_apex

end Codex.LMS23.MarginalPerspective
