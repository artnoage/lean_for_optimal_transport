module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGrowthAcceleration
public import EVIPaper.Found.E.HopfLaxJacobianPositive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! codex. The volume and radius variables of LMS23 (5.11) along the actual characteristic. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radius times the dimension root of the spatial Jacobian in (5.11). -/
noncomputable def hopfLaxCharacteristicRho (s t : ℝ) (u v : E → EReal) (x : E) : ℝ :=
  hopfLaxCharacteristicGrowth s t u x *
    (hopfLaxCharacteristicJacobian s t u v x) ^ (1 / (Module.finrank ℝ E : ℝ))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The characteristic variable ρ is positive throughout the interior time interval. -/
theorem hopfLaxCharacteristicRho_pos {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    0 < hopfLaxCharacteristicRho s t u v x :=
  mul_pos (hopfLaxCharacteristicGrowth_pos hs hs' ht ht' hu x)
    (Real.rpow_pos_of_pos (hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx) _)

/-- Because both factors are smooth and the determinant is positive, ρ is smooth in time. -/
theorem contDiffAt_hopfLaxCharacteristicRho {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    ContDiffAt ℝ ∞ (fun r ↦ hopfLaxCharacteristicRho s r u v x) t := by
  have hδ := (contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne').2
  exact (analyticAt_hopfLaxCharacteristic hs hs' ht ht' hu x).2.contDiffAt.mul
    (hδ.rpow_const_of_ne (hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx).ne')

end EVIPaper
