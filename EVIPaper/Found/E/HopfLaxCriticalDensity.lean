module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicMonge
public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.M.DensityTransportNull

/-! codex. At an absolutely continuous endpoint the zero-Jacobian set off the
collapsed static part is Haar-null wherever the interior density is positive. -/

@[expose] public section

namespace EVIPaper

open Set MeasureTheory Filter
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

/-- The regular-factor points of the supplied source set where the endpoint
spatial derivative has zero determinant. -/
def hopfLaxCriticalDensitySet (G : Set E) (s t : ℝ) (u v : E → EReal) : Set E :=
  {x | x ∈ G ∧ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0 ∧
    hopfLaxCharacteristicJacobian s t u v x = 0}

/-- The source set of the area formula can always be chosen as the common
Borel differentiability set intersected with the strictly positive density set. -/
theorem hopfLaxDensitySource_concentrated {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {c : E → ℝ≥0∞} (hc : Measurable c)
    (hcontact : ∀ᵐ x ∂m.withDensity c, x ∈ hopfLaxContactSet s u v) :
    ∀ᵐ x ∂m.withDensity c, x ∈ hopfLaxRationalDifferentiabilitySet m s u v ∩ {x | 0 < c x} := by
  have hnull := measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet m hs hs' hu huv
  have hpos : ∀ᵐ x ∂m.withDensity c, 0 < c x :=
    (ae_withDensity_iff hc).mpr (.of_forall fun _ hx ↦ pos_iff_ne_zero.mpr hx)
  filter_upwards [hcontact, (withDensity_absolutelyContinuous m c).ae_le
    (measure_eq_zero_iff_ae_notMem.mp hnull), hpos] with x hx hgood hp
  exact ⟨by_contra fun h ↦ hgood ⟨hx, h⟩, hp⟩

/-- An actual weighted image absolutely continuous with respect to Haar measure
forces the critical set to be Haar-null. The image may be tested by outer measure. -/
theorem measure_hopfLaxCriticalDensitySet_eq_zero {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {c : E → ℝ≥0∞} (hc : Measurable c) {ν : Measure E} (hν : ν ≪ m)
    (hpush : transportGrowthMeasure (m.withDensity c) (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) = ν)
    {G : Set E} (hG : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v)
    (hcpos : ∀ x ∈ G, 0 < c x) :
    m (hopfLaxCriticalDensitySet G s t u v) = 0 := by
  let Z := hopfLaxCriticalDensitySet G s t u v
  have hZ (x) (hx : x ∈ Z) := (hG hx.1).1
  have hA (x) (hx : x ∈ Z) := (hasFDerivWithinAt_hopfLaxCharacteristicDifferential
    hs hs' hu huv (hZ x hx) hx.2.1).mono (show Z ⊆ hopfLaxContactSet s u v from
      fun z hz ↦ (hZ z hz).1.1)
  have himage : m (hopfLaxCharacteristicMap s t u '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero m hA fun _ hx ↦ hx.2.2
  have hpos (x) (hx : x ∈ Z) : (hopfLaxCharacteristicGrowth s t u x).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (hopfLaxCharGrowth_pos _ (lt_of_le_of_ne
      (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x) hx.2.1.symm))).ne'
  have hnull := measure_eq_zero_of_transportGrowth_image_eq_zero
    (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t) hpush hpos (hν himage)
  have hsubset : Z ⊆ {x | c x ≠ 0} ∩ Z := fun x hx ↦ ⟨(hcpos x hx.1).ne', hx⟩
  exact measure_mono_null hsubset ((withDensity_apply_eq_zero hc).mp hnull)

end EVIPaper
