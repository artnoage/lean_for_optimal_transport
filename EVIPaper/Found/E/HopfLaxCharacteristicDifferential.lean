module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicComposition
public import EVIPaper.Found.E.HopfLaxContactDifferential
public import EVIPaper.Found.E.HopfLaxJacobianOperator
public import EVIPaper.Found.G.RadialArctanSmooth
import Mathlib.Tactic

/-! codex. The relative differential of the actual characteristic map, its
Jacobian formula (4.59a), and the conditional spatial chain rule (4.59c). -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the base characteristic within its starting contact set. -/
noncomputable def hopfLaxCharacteristicDifferential [CompleteSpace E]
    (s t : ℝ) (u v : E → EReal) (x : E) : E →L[ℝ] E :=
  fderivWithin ℝ (hopfLaxCharacteristicMap s t u) (hopfLaxContactSet s u v) x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] {μ : Measure E}

/-- The explicit Jacobian differentiates the characteristic at a point of (4.57)
for every real target time at which the denominator is nonzero. -/
theorem hasFDerivWithinAt_hopfLaxCharacteristicMap {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0) :
    HasFDerivWithinAt (hopfLaxCharacteristicMap s t u)
      (hopfLaxJacobianOperator (t - s) (forwardHopfLax s u x).toReal
        (hopfLaxContactGradient s u x) (hopfLaxContactDifferential s u v x))
      (hopfLaxContactSet s u v) x := by
  let b : EReal := ((-1 / 2 : ℝ) : EReal)
  have hv : ∀ z, v z ≤ -b := fun z ↦ (huv z).trans (by
    simpa only [b, neg_div, EReal.coe_neg, neg_neg, mul_one] using forwardHopfLax_le_cap zero_lt_one u z)
  have hgrad := (hopfLaxContactGradient_spec hs hs' (a := b) (b := b)
    le_rfl le_rfl hu hv huv hx.1.1).2.1
  apply hasFDerivWithinAt_hopfLaxCharTarget (f := fun z ↦ (forwardHopfLax s u z).toReal)
    (g := hopfLaxContactGradient s u) hgrad.hasFDerivAt.hasFDerivWithinAt
    (hasFDerivWithinAt_hopfLaxContactGradient hx) hF
  exact contDiff_radialArctan.differentiable (by decide) _

/-- The intrinsic derivative represents the spatial differential wherever the factor is nonzero. -/
theorem hasFDerivWithinAt_hopfLaxCharacteristicDifferential {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0) :
    HasFDerivWithinAt (hopfLaxCharacteristicMap s t u) (hopfLaxCharacteristicDifferential s t u v x)
      (hopfLaxContactSet s u v) x :=
  (hasFDerivWithinAt_hopfLaxCharacteristicMap hs hs' hu huv hx hF).differentiableWithinAt.hasFDerivWithinAt

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- At a full-density point the actual relative differential equals (4.59a).
The statement includes both physical endpoints when their factors are nonzero. -/
theorem hopfLaxCharacteristicDifferential_eq_jacobianOperator {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0) :
    hopfLaxCharacteristicDifferential s t u v x =
      hopfLaxJacobianOperator (t - s) (forwardHopfLax s u x).toReal
        (hopfLaxContactGradient s u x) (hopfLaxContactDifferential s u v x) :=
  (hasFDerivWithinAt_hopfLaxCharacteristicMap hs hs' hu huv hx hF).fderivWithin hx.1.2.uniqueDiffWithinAt

/-- For arbitrary interior times, the spatial chain rule holds when the starting
point and its intermediate image both belong to their differentiability sets. -/
theorem hopfLaxCharacteristicDifferential_comp {s t r : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 < r) (hr' : r < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v)
    (hy : hopfLaxCharacteristicMap s t u x ∈ hopfLaxDifferentiabilitySet μ t u v) :
    hopfLaxCharacteristicDifferential s r u v x =
      (hopfLaxCharacteristicDifferential t r u v (hopfLaxCharacteristicMap s t u x)).comp
        (hopfLaxCharacteristicDifferential s t u v x) := by
  have h₀ := hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne'
  have h₁ := hasFDerivWithinAt_hopfLaxCharacteristicDifferential ht ht' hu huv hy
    (hopfLaxCharFactor_forward_pos ht ht' hr hr' hu _).ne'
  have hcomp := h₁.comp x h₀ (fun _ hz ↦ hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hz)
  have heq : EqOn (hopfLaxCharacteristicMap s r u)
      (hopfLaxCharacteristicMap t r u ∘ hopfLaxCharacteristicMap s t u) (hopfLaxContactSet s u v) :=
    fun _ hz ↦ (hopfLaxCharacteristic_comp_interior hs hs' ht ht' hr hr' hu huv hz).1.symm
  exact (hcomp.congr' heq hx.1.1).fderivWithin hx.1.2.uniqueDiffWithinAt

end EVIPaper
