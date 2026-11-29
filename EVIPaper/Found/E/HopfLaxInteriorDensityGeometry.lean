module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxJacobianPositive
public import EVIPaper.Found.E.HopfLaxRationalDifferentiability
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Interior change of variables for the characteristic

codex. The Borel domain of simultaneous rational-time differentiability gives one
full-measure source domain for all interior target times in LMS23 Corollary 5.5.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The density given by (5.6a), in coordinates based at time s. -/
noncomputable def hopfLaxTransportedDensity (s t : ℝ) (u v : E → EReal)
    (c : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  c x * ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2) /
    ENNReal.ofReal (hopfLaxCharacteristicJacobian s t u v x)

variable {s t : ℝ} {u v : E → EReal}

/-- Reversibility gives injectivity on the entire interior contact set. -/
theorem hopfLaxInterior_injOn_contact (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    InjOn (hopfLaxCharacteristicMap s t u) (hopfLaxContactSet s u v) := by
  intro x hx y hy he
  exact (hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv hx).1.symm.trans
    ((congrArg (hopfLaxCharacteristicMap t s u) he).trans
      (hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv hy).1)

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

omit [BorelSpace E] [m.IsAddHaarMeasure] in
/-- The intrinsic derivative acts on the common Borel domain for every interior target. -/
theorem hasFDerivWithinAt_hopfLaxCharacteristicMap_rationalSet
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxRationalDifferentiabilitySet m s u v) :
    HasFDerivWithinAt (hopfLaxCharacteristicMap s t u) (hopfLaxCharacteristicDifferential s t u v x)
      (hopfLaxRationalDifferentiabilitySet m s u v) x :=
  (hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx.1
    (hopfLaxCharFactor_forward_pos hs hs' ht ht' hu x).ne').mono fun _ hz ↦ hz.1.1.1

/-- Change of variables on the image of the common differentiability domain.
The target function may be any nonnegative extended-real function. -/
theorem hopfLaxInterior_lintegral_image (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) (h : E → ℝ≥0∞) :
    ∫⁻ y in hopfLaxCharacteristicMap s t u '' hopfLaxRationalDifferentiabilitySet m s u v, h y ∂m =
      ∫⁻ x in hopfLaxRationalDifferentiabilitySet m s u v,
        h (hopfLaxCharacteristicMap s t u x) * ENNReal.ofReal (hopfLaxCharacteristicJacobian s t u v x) ∂m := by
  have hD := measurableSet_hopfLaxRationalDifferentiabilitySet m hs hs' hu huv
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m hD
    (fun _ hx ↦ hasFDerivWithinAt_hopfLaxCharacteristicMap_rationalSet m hs hs' ht ht' hu huv hx)
    ((hopfLaxInterior_injOn_contact hs hs' ht ht' hu huv).mono fun _ hz ↦ hz.1.1.1)]
  apply setLIntegral_congr_fun hD
  intro x hx
  change ENNReal.ofReal |hopfLaxCharacteristicJacobian s t u v x| * _ = _
  rw [abs_of_pos (hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx.1), mul_comm]

/-- The image of the common differentiability domain fills the target contact set
up to Haar-null sets at every interior target time. -/
theorem hopfLaxInterior_measure_contact_sdiff_image (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) :
    m (hopfLaxContactSet t u v \
      (hopfLaxCharacteristicMap s t u '' hopfLaxRationalDifferentiabilitySet m s u v)) = 0 := by
  have hn := measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet m hs hs' hu huv
  have hL := lipschitzOnWith_hopfLaxCharacteristicMap hs hs' ht ht' hu huv
  apply measure_mono_null _ (measure_image_eq_zero_of_lipschitzOnWith m (hL.mono sdiff_subset) hn)
  rintro y ⟨hy, hbad⟩
  have hx := hopfLaxCharacteristicMap_mem_contactSet ht ht' hs hs' hu huv hy
  have hback := (hopfLaxCharacteristic_inverse ht ht' hs hs' hu huv hy).1
  exact ⟨_, ⟨hx, fun h ↦ hbad ⟨_, h, hback⟩⟩, hback⟩

end EVIPaper
