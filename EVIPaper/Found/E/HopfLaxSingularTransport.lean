module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxDensityPropagation

/-! codex. Propagation of the singular part in LMS23 Corollary 5.6.
At an endpoint the characteristic is locally Lipschitz off the collapsed static fibre.
Transport gives that fibre zero weight, so the positive-weight image has a Haar-null
Borel carrier also at either endpoint. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A weighted image of a singular measure stays singular when its target map is locally
Lipschitz on a set containing almost every source point with nonzero weight. -/
theorem mutuallySingular_transportGrowthMeasure_of_locallyLipschitzOn
    (m : Measure E) [m.IsAddHaarMeasure] {ν : Measure E} {T : E → E} {q : E → ℝ≥0} {S : Set E}
    (hT : Measurable T) (hq : Measurable q) (hL : LocallyLipschitzOn S T)
    (hS : ∀ᵐ x ∂ν, q x ≠ 0 → x ∈ S) (hν : ν ⟂ₘ m) : transportGrowthMeasure ν T q ⟂ₘ m := by
  let N := hν.nullSetᶜ ∩ S
  have hnull : m N = 0 := measure_mono_null inter_subset_left hν.measure_compl_nullSet
  have himage := measure_image_eq_zero_of_locallyLipschitzOn m (hL.mono inter_subset_right) hnull
  let M := toMeasurable m (T '' N)
  have hm : MeasurableSet M := measurableSet_toMeasurable _ _
  apply Measure.MutuallySingular.symm
  refine ⟨M, hm, (measure_toMeasurable _).trans himage, mem_ae_iff.mp ?_⟩
  change ∀ᵐ z ∂(ν.withDensity (fun x ↦ (q x : ℝ≥0∞) ^ 2)).map T, z ∈ M
  apply (ae_map_iff hT.aemeasurable hm).mpr
  apply (ae_withDensity_iff (hq.coe_nnreal_ennreal.pow_const 2)).mpr
  filter_upwards [hS, compl_mem_ae_iff.mpr hν.measure_nullSet] with x hx hN
  intro hqpos
  have hq' : q x ≠ 0 := fun h ↦ hqpos (by simp [h])
  exact subset_toMeasurable m _ ⟨x, ⟨hN, hx hq'⟩, rfl⟩

/-- The characteristic sends any singular source concentrated on its contact set
to a singular weighted image at every physical time, including at both endpoints. -/
theorem mutuallySingular_hopfLaxTransportGrowth (m : Measure E) [m.IsAddHaarMeasure]
    {ν : Measure E} {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    (hC : ∀ᵐ x ∂ν, x ∈ hopfLaxContactSet s u v) (hν : ν ⟂ₘ m) :
    transportGrowthMeasure ν (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) ⟂ₘ m := by
  apply mutuallySingular_transportGrowthMeasure_of_locallyLipschitzOn m
    (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t)
    (locallyLipschitzOn_hopfLaxCharacteristicMap hs hs' hu huv) _ hν
  filter_upwards [hC] with x hx
  intro hq
  refine ⟨hx, (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x).lt_of_ne fun he ↦ ?_⟩
  have hstatic := (hopfLaxCharFactor_zero_iff_static hs hs' ht hu hls hus huv hx).mp he.symm
  have hz := (hopfLaxCharacteristicGrowth_zero_iff hs hs' ht hu hls hus huv hx).mpr hstatic
  exact hq (by simp [hz])

end EVIPaper
