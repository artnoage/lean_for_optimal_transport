module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxJacobianExpansion
public import EVIPaper.Found.E.HopfLaxJacobianTime
public import EVIPaper.Found.E.HopfLaxGrowthAcceleration
public import EVIPaper.Found.G.DeterminantSecondDerivative
public import EVIPaper.Found.G.QuadraticJet
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! codex. Time derivatives of the genuine characteristic determinant, (4.62d).
The formula requires relative differentiability at the starting and intermediate contacts. -/

@[expose] public section

namespace EVIPaper

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The first and second time derivatives of the determinant of (4.59a) at the
origin of elapsed time. The endomorphism A may be arbitrary. -/
theorem hasDerivAt_pair_det_hopfLaxJacobianOperator_zero (a : ℝ) (p : E) (A : E →L[ℝ] E) :
    let trA := LinearMap.trace ℝ E A.toLinearMap
    let δ := fun h ↦ (hopfLaxJacobianOperator h a p A).det
    HasDerivAt δ trA 0 ∧ HasDerivAt (deriv δ)
      (trA ^ 2 - LinearMap.trace ℝ E (A.toLinearMap ^ 2) - 4 * a * trA - 4 * ‖p‖ ^ 2) 0 := by
  intro trA δ
  let B := fun h ↦ hopfLaxJacobianOperator h a p A
  let M := a • A + (innerSL ℝ p).smulRight p
  let b := (-2 : ℝ) • M
  have hc : ContDiffAt ℝ 2 B 0 :=
    (contDiffAt_hopfLaxJacobianOperator p A (show hopfLaxCharFactor 0 a ≠ 0 by simp [hopfLaxCharFactor])).of_le (by simp)
  have hR : (fun h : ℝ ↦ B h - (1 + h • A + h ^ 2 • b)) =O[𝓝 0] (fun h : ℝ ↦ |h| ^ 3) := by
    apply (isBigO_hopfLaxJacobianOperator_sub_quadratic a p A).congr_left
    intro h
    change B h - (1 + h • A - (2 * h ^ 2) • M) = B h - (1 + h • A + h ^ 2 • b)
    dsimp only [b]
    rw [smul_smul]
    module
  obtain ⟨hA, hH⟩ := deriv_eq_of_isBigO_sub_quadratic hc hR
  have hB₀ : B 0 = 1 := hopfLaxJacobianOperator_zero a p A
  have hB₁ : HasDerivAt B A 0 := hA ▸ (hc.differentiableAt (by decide)).hasDerivAt
  have hB₂ : HasDerivAt (deriv B) ((2 : ℝ) • b) 0 := hH ▸
    ((hc.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have htr : LinearMap.trace ℝ E ((innerSL ℝ p).smulRight p).toLinearMap = ‖p‖ ^ 2 := by
    change LinearMap.trace ℝ E ((innerSL ℝ p).toLinearMap.smulRight p) = _
    rw [LinearMap.trace_smulRight]
    exact real_inner_self_eq_norm_sq _
  refine ⟨hasDerivAt_det_endomorphism_at_one hB₀ hB₁, ?_⟩
  convert! hasDerivAt_deriv_det_endomorphism_at_one hc hB₀ hB₁ hB₂ using 1
  have hAA : (A * A).toLinearMap = A.toLinearMap * A.toLinearMap := rfl
  simp only [b, M, trA, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
    map_add, map_smul, htr, smul_eq_mul, pow_two, hAA]
  ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The determinant of the actual spatial derivative satisfies the two equations
(4.62d) at any interior time whose image is in the differentiability domain. -/
theorem hasDerivAt_pair_hopfLaxCharacteristicJacobian {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hy : hopfLaxCharacteristicMap s t u x ∈ hopfLaxDifferentiabilitySet μ t u v) :
    let y := hopfLaxCharacteristicMap s t u x
    let a := (forwardHopfLax t u y).toReal
    let p := hopfLaxContactGradient t u y
    let A := (hopfLaxContactDifferential t u v y).toLinearMap
    let trA := LinearMap.trace ℝ E A
    let δ := fun r ↦ hopfLaxCharacteristicJacobian s r u v x
    HasDerivAt δ (trA * δ t) t ∧ HasDerivAt (deriv δ)
      ((trA ^ 2 - LinearMap.trace ℝ E (A ^ 2) - 4 * a * trA - 4 * ‖p‖ ^ 2) * δ t) t := by
  intro y a p A trA δ
  have hzero := hasDerivAt_pair_det_hopfLaxJacobianOperator_zero a p (hopfLaxContactDifferential t u v y)
  refine hasDerivAt_pair_of_recentered_mul ?_ hzero.1 hzero.2
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo 0 1 from ⟨ht, ht'⟩)] with r hr
  have hcomp := hopfLaxCharacteristicDifferential_comp hs hs' ht ht' hr.1 hr.2 hu huv hx hy
  have hoper := hopfLaxCharacteristicDifferential_eq_jacobianOperator ht ht' hu huv hy
    (hopfLaxCharFactor_forward_pos ht ht' hr.1 hr.2 hu y).ne'
  change (hopfLaxCharacteristicDifferential s r u v x).det = _
  rw [hcomp, hoper]
  exact LinearMap.det_comp _ _

end EVIPaper
