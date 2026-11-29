module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicDifferential
import Mathlib.Tactic

/-!
# Small-time expansion of the characteristic Jacobian

codex, 2026-11-21. For fixed potential, gradient and relative derivative of the
gradient, the error after the quadratic term in the characteristic Jacobian is
cubic in operator norm.
-/

@[expose] public section

namespace EVIPaper

open Asymptotics Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem isBigO_pow_smul_continuousAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (n : ℕ) {G : ℝ → V} (hG : ContinuousAt G 0) :
    (fun h : ℝ ↦ h ^ n • G h) =O[𝓝 0] (fun h : ℝ ↦ h ^ n) := by
  simpa only [smul_eq_mul, mul_one] using
    (isBigO_refl (fun h : ℝ ↦ h ^ n) (𝓝 0)).smul (hG.tendsto.isBigO_one ℝ)

/-- The second-order expansion of the spatial Jacobian, in operator norm and for signed time. -/
theorem isBigO_hopfLaxJacobianOperator_sub_quadratic (a : ℝ) (p : E) (A : E →L[ℝ] E) :
    (fun h : ℝ ↦ hopfLaxJacobianOperator h a p A -
      (ContinuousLinearMap.id ℝ E + h • A -
        (2 * h ^ 2) • (a • A + (innerSL ℝ p).smulRight p))) =O[𝓝 0]
      (fun h : ℝ ↦ |h| ^ 3) := by
  let d (h : ℝ) := 1 + 2 * h * a
  let b (h : ℝ) := (d h)⁻¹
  let c (h : ℝ) := h * b h
  let R := (innerSL ℝ p).smulRight p
  let B (h : ℝ) := c h • A - (2 * c h ^ 2) • R
  let D (h : ℝ) := fderiv ℝ (radialArctan : E → E) (c h • p)
  have hd : ContinuousAt d 0 := by dsimp [d]; fun_prop
  have hd₀ : d 0 ≠ 0 := by simp [d]
  have hb : ContinuousAt b 0 := hd.inv₀ hd₀
  have hV : (fun h ↦ c h • p) =O[𝓝 0] (fun h : ℝ ↦ h) := by
    have hbp : ContinuousAt (fun h ↦ b h • p) 0 := by fun_prop
    have hs := isBigO_pow_smul_continuousAt 1 hbp
    simpa only [pow_one, smul_smul, c] using hs
  have hV₀ : Tendsto (fun h ↦ c h • p) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun h ↦ c h • p) 0 := by dsimp only [c]; fun_prop
    simpa only [c, zero_mul, zero_smul] using hc.tendsto
  -- The radial derivative differs from the identity by order two, and its argument
  -- in the composition is a linear operator of order one.
  have hD : (fun h ↦ D h - 1) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
    ((isBigO_fderiv_radialArctan_sub_id (E := E)).comp_tendsto hV₀).trans (hV.norm_left.pow 2)
  have hB : B =O[𝓝 0] (fun h : ℝ ↦ h) := by
    have h₁ : ContinuousAt (fun h ↦ b h • A - (2 * h * b h ^ 2) • R) 0 := by fun_prop
    have hs := isBigO_pow_smul_continuousAt 1 h₁
    simp only [pow_one] at hs
    apply hs.congr_left
    intro h
    dsimp only [B, c]
    module
  have hDB : (fun h ↦ (D h - 1) * B h) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) :=
    (hD.mul hB).congr_right fun h ↦ (pow_succ h 2).symm
  -- After removing the quadratic polynomial, the rational scalar factors in B
  -- leave h³ times a coefficient continuous at zero.
  let C (h : ℝ) := (4 * a ^ 2 * b h) • A + (8 * a * (1 + a * h) * b h ^ 2) • R
  have hC : ContinuousAt C 0 := by dsimp only [C]; fun_prop
  have hsum := hDB.add (isBigO_pow_smul_continuousAt 3 hC)
  suffices H : (fun h : ℝ ↦ hopfLaxJacobianOperator h a p A -
      (1 + h • A - (2 * h ^ 2) • (a • A + R))) =O[𝓝 0] (fun h : ℝ ↦ h ^ 3) by
    simpa only [ContinuousLinearMap.one_def, R, Real.norm_eq_abs, abs_pow] using H.norm_right
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [hd.tendsto.eventually_ne hd₀] with h hn
  have hJ : hopfLaxJacobianOperator h a p A = 1 + D h * B h := by
    have hr : 2 * h ^ 2 / (hopfLaxCharFactor h a) ^ 2 = 2 * c h ^ 2 := by
      simp only [c, b, d, hopfLaxCharFactor, div_eq_mul_inv, inv_pow, mul_pow]
      ring
    rw [hopfLaxJacobianOperator, hr]
    simp only [c, b, d, D, B, R, hopfLaxCharFactor, div_eq_mul_inv]
    rfl
  have hA : h ^ 3 * (4 * a ^ 2 * b h) = c h - h + 2 * h ^ 2 * a := by
    dsimp only [c, b]
    field_simp [hn]
    dsimp only [d]
    ring
  have hR : h ^ 3 * (8 * a * (1 + a * h) * b h ^ 2) = 2 * (h ^ 2 - c h ^ 2) := by
    dsimp only [c, b]
    field_simp [hn]
    dsimp only [d]
    ring
  change (D h - 1) * B h + h ^ 3 • C h =
    hopfLaxJacobianOperator h a p A - (1 + h • A - (2 * h ^ 2) • (a • A + R))
  rw [hJ, sub_mul, one_mul]
  simp only [C, smul_add, smul_smul, hA, hR]
  dsimp only [B]
  module

/-- At a differentiability point of the contact gradient, the actual relative differential
of the characteristic to time `s + h` has this expansion on both sides of `h = 0`. -/
theorem isBigO_hopfLaxCharacteristicDifferential_sub_quadratic [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    let a := (forwardHopfLax s u x).toReal
    let p := hopfLaxContactGradient s u x
    let A := hopfLaxContactDifferential s u v x
    (fun h : ℝ ↦ hopfLaxCharacteristicDifferential s (s + h) u v x -
      (ContinuousLinearMap.id ℝ E + h • A -
        (2 * h ^ 2) • (a • A + (innerSL ℝ p).smulRight p))) =O[𝓝 0]
      (fun h : ℝ ↦ |h| ^ 3) := by
  intro a p A
  have hfac : ContinuousAt (fun h : ℝ ↦ hopfLaxCharFactor h a) 0 := by
    unfold hopfLaxCharFactor
    fun_prop
  have h₀ : hopfLaxCharFactor 0 a ≠ 0 := by simp [hopfLaxCharFactor]
  refine (isBigO_hopfLaxJacobianOperator_sub_quadratic a p A).congr' ?_ EventuallyEq.rfl
  filter_upwards [hfac.tendsto.eventually_ne h₀] with h hh
  have he := hopfLaxCharacteristicDifferential_eq_jacobianOperator (t := s + h) hs hs'
    hu huv hx (by simpa only [add_sub_cancel_left] using hh)
  simp only [add_sub_cancel_left] at he
  rw [he]

end EVIPaper
