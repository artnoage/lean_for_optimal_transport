module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxEndpointDensity

/-! codex. The weighted area formula at either absolutely continuous endpoint
of a given HK geodesic, applied to its tight scale-one dual pair. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set MeasureTheory Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- The prescribed Borel endpoint density is the sum of all regular incoming
densities almost everywhere. The critical subset of the positive source away
from the collapsed static part has Haar measure zero. This applies to t=0 and t=1. -/
theorem IsTightOptimalDualPair.characteristic_endpoint_density_sum
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    {cs ct : E → ℝ≥0∞} (mcs : Measurable cs) (mct : Measurable ct)
    (hcs : m.withDensity cs = (γ s).toFiniteMeasure.toMeasure)
    (hct : m.withDensity ct = (γ t).toFiniteMeasure.toMeasure) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let G := hopfLaxRationalDifferentiabilitySet m s u v ∩ {x | 0 < cs x}
    let S := hopfLaxRegularDensitySet G s t u v
    let T := hopfLaxCharacteristicMap s t u
    let w := hopfLaxTransportedDensity s t u v cs
    m (hopfLaxCriticalDensitySet G s t u v) = 0 ∧
      (∀ y, (S ∩ T ⁻¹' {y}).Countable) ∧
      ct =ᵐ[m] (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) ∧
      ∀ᵐ x ∂m.restrict S, w x ≤ ct (T x) := by
  intro u v G S T w
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hG : MeasurableSet G := (measurableSet_hopfLaxRationalDifferentiabilitySet m hs hs' hu huv).inter
    (measurableSet_lt measurable_const mcs)
  have hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v := inter_subset_left
  have hpos (x) (hx : x ∈ G) : 0 < cs x := hx.2
  have hC : ∀ᵐ x ∂m.withDensity cs, x ∈ hopfLaxContactSet s u v := by
    rw [hcs]
    exact h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩
  have hfull := hopfLaxDensitySource_concentrated m hs hs' hu huv mcs hC
  have hpush := (h.characteristic_monge hγ hs hs' ht).weightedImage
  rw [← hcs, ← hct] at hpush
  have hac := withDensity_absolutelyContinuous m ct
  have hz := measure_hopfLaxCriticalDensitySet_eq_zero m hs hs' ht hu huv mcs hac hpush hsub hpos
  have harea := hopfLaxRegularDensitySet_area (t := t) m hs hs' hu huv hG hsub
  have hm := measurable_hopfLaxTransportedDensity_regularSet (t := t) m hs hs' hu huv hsub mcs
  have he := hopfLaxEndpoint_withDensity_fibreSum m hs hs' ht hu
    (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2)
    huv mcs hac hpush hG hsub hpos hfull
  have hmeas := (harea.2 w hm).1
  have hae : ct =ᵐ[m] fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x := by
    have hleft := (Measure.rnDeriv_withDensity m mct).symm
    rw [← he] at hleft
    exact hleft.trans (Measure.rnDeriv_withDensity m hmeas)
  refine ⟨hz, harea.1, hae, ?_⟩
  have hback := transportGrowthMeasure_ae_pullback (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t) hpush (hac.ae_le hae)
  have hS := measurableSet_hopfLaxRegularDensitySet (t := t) m hs hs' hu huv hG hsub
  apply (ae_restrict_iff' hS).mpr
  filter_upwards [(ae_withDensity_iff mcs).mp hback] with x hx hxs
  have hqpos : (hopfLaxCharacteristicGrowth s t u x).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (hopfLaxCharGrowth_pos _ (lt_of_le_of_ne
      (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x) hxs.2.1.symm))).ne'
  rw [hx (hpos x hxs.1).ne' hqpos]
  exact ENNReal.le_tsum (f := fun z : ↥(S ∩ T ⁻¹' {T x}) ↦ w z) ⟨x, hxs, rfl⟩

/-- The multiplicity formula for the canonical Radon–Nikodym representatives
uses only absolute continuity of the source and target measures. -/
theorem IsTightOptimalDualPair.characteristic_endpoint_rnDeriv_sum
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    (hsac : (γ s).toFiniteMeasure.toMeasure ≪ m) (htac : (γ t).toFiniteMeasure.toMeasure ≪ m) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let cs := (γ s).toFiniteMeasure.toMeasure.rnDeriv m
    let G := hopfLaxRationalDifferentiabilitySet m s u v ∩ {x | 0 < cs x}
    let S := hopfLaxRegularDensitySet G s t u v
    let T := hopfLaxCharacteristicMap s t u
    (γ t).toFiniteMeasure.toMeasure.rnDeriv m =ᵐ[m] fun y ↦
      ∑' x : ↥(S ∩ T ⁻¹' {y}), hopfLaxTransportedDensity s t u v cs x :=
  (h.characteristic_endpoint_density_sum hγ m hs hs' ht (Measure.measurable_rnDeriv _ _)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ hsac)
    (Measure.withDensity_rnDeriv_eq _ _ htac)).2.2.1

end EVIPaper.LogEntropyTransport
