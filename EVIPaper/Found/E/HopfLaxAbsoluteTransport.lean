module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxMongeBorel
public import EVIPaper.Found.E.HopfLaxRationalDifferentiability
public import EVIPaper.Found.M.TransportGrowth

/-!
# Transport of the absolutely continuous part at interior times

codex. In LMS23 Corollary 5.6, the inverse characteristic carries target null
sets in the contact set to source null sets. This directly applies to the
weighted image of any absolutely continuous measure concentrated on that set.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
  {s t : ℝ} {u v : E → EReal}

/-- On the source contact set the inverse image of every Haar-null set is Haar-null. -/
theorem measure_preimage_hopfLaxCharacteristicMap_inter_contact_eq_zero
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u)
    {N : Set E} (hN : m N = 0) :
    m (hopfLaxCharacteristicMap s t u ⁻¹' N ∩ hopfLaxContactSet s u v) = 0 := by
  have hLip := lipschitzOnWith_hopfLaxCharacteristicMap ht ht' hs hs' hu huv
  have hnull := measure_image_eq_zero_of_lipschitzOnWith m
    (hLip.mono (inter_subset_right (s := N))) (measure_mono_null inter_subset_left hN)
  apply measure_mono_null _ hnull
  rintro x ⟨hTx, hx⟩
  exact ⟨_, ⟨hTx, hopfLaxCharacteristicMap_mem_contactSet hs hs' ht ht' hu huv hx⟩,
    (hopfLaxCharacteristic_inverse hs hs' ht ht' hu huv hx).1⟩

/-- The characteristic weighted image of an absolutely continuous measure remains
absolutely continuous between any two interior times, including the diagonal. -/
theorem hopfLaxCharacteristic_transport_absolutelyContinuous
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (huv : v ≤ forwardHopfLax 1 u)
    {ν : Measure E} (hac : ν ≪ m) (hC : ∀ᵐ x ∂ν, x ∈ hopfLaxContactSet s u v) :
    transportGrowthMeasure ν (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) ≪ m := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hm hN
  rw [transportGrowthMeasure, Measure.map_apply (measurable_hopfLaxCharacteristicMap hs hs' hu t) hm]
  apply withDensity_absolutelyContinuous
  have hn := hac (measure_preimage_hopfLaxCharacteristicMap_inter_contact_eq_zero
    m hs hs' ht ht' hu huv hN)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn, hC] with x hx hxc hTx
  exact hx ⟨hTx, hxc⟩

end EVIPaper
