module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.RadialTrigonometry
public import EVIPaper.Found.Defs.LogEntropyTransport
public import Mathlib.Data.EReal.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# First-order identification of finite LET contact points

codex, 2026-11-21. On the interaction ball the gradient of the scaled logarithmic
cost is the radial tangent divided by the scale. At a finite contact, differentiating
the contact inequality in the source variable identifies its destination.
-/

@[expose] public section

namespace EVIPaper

open Asymptotics Filter InnerProductSpace
open scoped Topology ENNReal

/-- Finite branch of the scaled logarithmic cosine cost, used on the open cutoff ball. -/
noncomputable def shortLogCosCost {E : Type*} [Norm E] (τ : ℝ) (v : E) : ℝ :=
  -Real.log (Real.cos ‖v‖) / τ

private theorem hasDerivAt_logCosProfile (τ r : ℝ) (hc : Real.cos r ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -Real.log (Real.cos t) / τ) (Real.tan r / τ) r := by
  simpa only [Real.tan_eq_sin_div_cos, Pi.neg_apply, neg_div, neg_neg] using
    (((Real.hasDerivAt_cos r).log hc).neg.div_const τ)

/-- The gradient throughout the open interaction ball, including at its centre. -/
theorem hasGradientAt_shortLogCosCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {τ : ℝ} {v : E}
    (hτ : 0 < τ) (hv : ‖v‖ < Real.pi / 2) :
    HasGradientAt (shortLogCosCost τ) (τ⁻¹ • radialTan v) v := by
  by_cases hz : v = 0
  · subst v
    have hscalar : HasDerivAt (fun t : ℝ ↦ -Real.log (Real.cos t) / τ) 0 0 := by
      simpa using hasDerivAt_logCosProfile τ 0 (by simp)
    have hsmall : (fun r : ℝ ↦ -Real.log (Real.cos r) / τ) =o[𝓝 0] fun r : ℝ ↦ r := by
      simpa using hasDerivAt_iff_isLittleO_nhds_zero.mp hscalar
    have hnorm : Tendsto (fun z : E ↦ ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : E))
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    simpa [shortLogCosCost, radialTan, Function.comp_def] using
      (hsmall.comp_tendsto hnorm).of_norm_right
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hnorm : HasFDerivAt (fun z : E ↦ ‖z‖)
        ((1 / (2 * ‖v‖)) • (2 • innerSL ℝ v)) v := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using
        (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    have hc : 0 < Real.cos ‖v‖ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, norm_nonneg v], hv⟩
    have hdual : toDual ℝ E (τ⁻¹ • radialTan v) =
        (Real.tan ‖v‖ / τ) • ((1 / (2 * ‖v‖)) • (2 • innerSL ℝ v)) := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [radialTan, toDual_apply_apply, real_inner_smul_left, smul_apply,
        innerSL_apply_apply, two_smul, add_apply, smul_eq_mul]
      field_simp [hτ.ne', hn]
      ring
    rw [hasGradientAt_iff_hasFDerivAt, hdual]
    exact (hasDerivAt_logCosProfile τ ‖v‖ hc.ne').comp_hasFDerivAt v hnorm


section Cost

variable {E : Type*} [NormedAddCommGroup E]

/-- On the open interaction ball the real branch is the ordinary LET cost divided by `2τ`. -/
theorem shortLogCosCost_eq_letCost {x y : E} (τ : ℝ) (h : ‖y - x‖ < Real.pi / 2) :
    shortLogCosCost τ (y - x) = (LogEntropyTransport.cost (x, y)).toReal / (2 * τ) := by
  have hd : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
  have hc : 0 < Real.cos ‖y - x‖ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [norm_nonneg (y - x), Real.pi_pos], h⟩
  have hn : 0 ≤ -2 * Real.log (Real.cos ‖y - x‖) := by
    linarith [Real.log_nonpos hc.le (Real.cos_le_one ‖y - x‖)]
  rw [LogEntropyTransport.cost, hd, ite_eq_left h, ENNReal.toReal_ofReal hn, shortLogCosCost]
  ring

/-- The fibre of finite contact points for the canonically defined scaled LET cost.
The strict cutoff prevents taking a real representative of an infinite cost. -/
def finiteLETContactSet (τ : ℝ) (ψ₀ ψ₁ : E → EReal) (x : E) : Set E :=
  {y | ‖y - x‖ < Real.pi / 2 ∧ ∃ b : ℝ, ψ₁ y = (b : EReal) ∧
    ψ₀ x + (((LogEntropyTransport.cost (x, y)).toReal / (2 * τ) : ℝ) : EReal) = b}

end Cost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At an interior contact, differentiating the source objective in its source
variable identifies the two gradients. Finiteness of the potential is local. -/
theorem gradient_eq_of_finite_contact {ψ : E → EReal} {c : E → ℝ}
    {x y p v : E} {R b : ℝ} (hxy : ‖y - x‖ < R)
    (hfin : ∀ᶠ z in 𝓝 x, ψ z ≠ ⊤ ∧ ψ z ≠ ⊥)
    (hψ : HasGradientAt (fun z ↦ (ψ z).toReal) p x) (hc : HasGradientAt c v (y - x))
    (hbelow : ∀ z, ‖y - z‖ < R → (b : EReal) ≤ ψ z + (c (y - z) : EReal))
    (htouch : ψ x + (c (y - x) : EReal) = (b : EReal)) : p = v := by
  have hshort : ∀ᶠ z in 𝓝 x, ‖y - z‖ < R :=
    ((continuous_const.sub continuous_id).norm.continuousAt).eventually_lt_const hxy
  have hval : (ψ x).toReal + c (y - x) = b := by
    apply EReal.coe_injective
    rw [EReal.coe_add, EReal.coe_toReal hfin.self_of_nhds.1 hfin.self_of_nhds.2]
    exact htouch
  have hm : IsLocalMin (fun z ↦ (ψ z).toReal + c (y - z)) x := by
    filter_upwards [hfin, hshort] with z hz hzR
    change (ψ x).toReal + c (y - x) ≤ (ψ z).toReal + c (y - z)
    rw [hval]
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_add, EReal.coe_toReal hz.1 hz.2]
    exact hbelow z hzR
  have hzero := hm.hasFDerivAt_eq_zero
    (hψ.hasFDerivAt.add (hc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_sub y)))
  apply ext_inner_right ℝ
  intro w
  have hw := DFunLike.congr_fun hzero w
  simpa [InnerProductSpace.toDual_apply_apply, ← sub_eq_add_neg, sub_eq_zero] using hw

/-- For a finite short contact of the scaled logarithmic cost, the source gradient
determines the target. The extended potential need only be finite near the source. -/
theorem gradient_and_eq_add_radialArctan_of_contact {τ : ℝ} (hτ : 0 < τ)
    {ψ : E → EReal} {x y p : E} {b : ℝ}
    (hxy : ‖y - x‖ < Real.pi / 2)
    (hfin : ∀ᶠ z in 𝓝 x, ψ z ≠ ⊤ ∧ ψ z ≠ ⊥)
    (hψ : HasGradientAt (fun z ↦ (ψ z).toReal) p x)
    (hbelow : ∀ z, ‖y - z‖ < Real.pi / 2 →
      (b : EReal) ≤ ψ z + (shortLogCosCost τ (y - z) : EReal))
    (htouch : ψ x + (shortLogCosCost τ (y - x) : EReal) = (b : EReal)) :
    p = τ⁻¹ • radialTan (y - x) ∧ y = x + radialArctan (τ • p) := by
  have hp := gradient_eq_of_finite_contact hxy hfin hψ
    (hasGradientAt_shortLogCosCost hτ hxy) hbelow htouch
  refine ⟨hp, ?_⟩
  rw [hp, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, radialArctan_radialTan _ hxy]
  abel

/-- At a differentiability point, every finite contact is the target given by (3.15a)
with the corrected orientation. This inclusion also covers an empty contact fibre. -/
theorem finiteLETContactSet_subset_singleton {τ : ℝ} (hτ : 0 < τ)
    {ψ₀ ψ₁ : E → EReal} {x : E}
    (hfin : ∀ᶠ z in 𝓝 x, ψ₀ z ≠ ⊤ ∧ ψ₀ z ≠ ⊥)
    (hψ : DifferentiableAt ℝ (fun z ↦ (ψ₀ z).toReal) x)
    (hadm : ∀ z y, ‖y - z‖ < Real.pi / 2 →
      ψ₁ y ≤ ψ₀ z + (((LogEntropyTransport.cost (z, y)).toReal / (2 * τ) : ℝ) : EReal)) :
    finiteLETContactSet τ ψ₀ ψ₁ x ⊆ {x + radialArctan (τ • gradient (fun z ↦ (ψ₀ z).toReal) x)} := by
  rintro y ⟨hy, b, hb, heq⟩
  apply (gradient_and_eq_add_radialArctan_of_contact hτ hy hfin hψ.hasGradientAt
    (b := b) ?_ ?_).2
  · intro z hz
    rw [← hb, shortLogCosCost_eq_letCost τ hz]
    exact hadm z y hz
  · rwa [shortLogCosCost_eq_letCost τ hy]

end EVIPaper
