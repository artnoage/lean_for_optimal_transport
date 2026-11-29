module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxAbsoluteTransport
public import EVIPaper.Found.E.HopfLaxSingularTransport
public import EVIPaper.Found.E.HopfLaxRestrictionGeodesic
public import EVIPaper.Found.E.HopfLaxGeodesicMonge
public import EVIPaper.Found.M.HKLebesgueParts

/-! codex. LMS23 Corollary 5.6. Propagate the two parts of the actual
Lebesgue decomposition at an interior time along the original characteristics. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal} {s : ℝ}

/-- The weighted images of the two source components are constant-speed HK geodesics.
They add to the given curve throughout the closed interval. The singular component
stays singular up to both endpoints. In the open interval both images agree with
the canonical Lebesgue components at the target time. -/
theorem IsTightOptimalDualPair.characteristic_lebesgue_splitting
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] (hs : 0 < s) (hs' : s < 1) :
    let hu := fun x ↦ half_floor_le_dualSourcePotential_one (f x)
    let a := hopfLaxRestrictionMeasure hs hs' hu ((γ s).acPart m)
    let b := hopfLaxRestrictionMeasure hs hs' hu ((γ s).singularPart m)
    Sec2.IsGeodesic a ∧ Sec2.IsGeodesic b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ t).toFiniteMeasure.toMeasure =
        (a t).toFiniteMeasure.toMeasure + (b t).toFiniteMeasure.toMeasure ∧
        (b t).toFiniteMeasure.toMeasure ⟂ₘ m) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (a t).toFiniteMeasure.toMeasure ≪ m ∧
        a t = (γ t).acPart m ∧ b t = (γ t).singularPart m) := by
  intro hu a b
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
  have ha : ((γ s).acPart m).toFiniteMeasure.toMeasure ≤ (γ s).toFiniteMeasure.toMeasure :=
    Measure.withDensity_rnDeriv_le _ _
  have hb : ((γ s).singularPart m).toFiniteMeasure.toMeasure ≤ (γ s).toFiniteMeasure.toMeasure :=
    Measure.singularPart_le _ _
  have split (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ t).toFiniteMeasure.toMeasure =
      (a t).toFiniteMeasure.toMeasure + (b t).toFiniteMeasure.toMeasure := by
    let T := hopfLaxCharacteristicMap s t u
    let q := fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal
    have hT : Measurable T := measurable_hopfLaxCharacteristicMap hs hs' hu t
    change _ = transportGrowthMeasure _ T q + transportGrowthMeasure _ T q
    rw [← transportGrowthMeasure_add _ _ hT q]
    change _ = transportGrowthMeasure (m.withDensity ((γ s).toFiniteMeasure.toMeasure.rnDeriv m) +
      (γ s).toFiniteMeasure.toMeasure.singularPart m) T q
    rw [Measure.rnDeriv_add_singularPart]
    exact (h.characteristic_monge hγ hs hs' ht).weightedImage.symm
  have singular (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (b t).toFiniteMeasure.toMeasure ⟂ₘ m :=
    mutuallySingular_hopfLaxTransportGrowth m hs hs' ht hu
      (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
      (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv
      (hC.filter_mono (ae_mono hb)) (Measure.mutuallySingular_singularPart _ _)
  refine ⟨h.characteristic_isGeodesic_of_support hγ hs hs' _ (Measure.support_mono ha),
    h.characteristic_isGeodesic_of_support hγ hs hs' _ (Measure.support_mono hb),
    fun t ht ↦ ⟨split t ht, singular t ht⟩, ?_⟩
  intro t ht
  have hac : (a t).toFiniteMeasure.toMeasure ≪ m :=
    hopfLaxCharacteristic_transport_absolutelyContinuous m hs hs' ht.1 ht.2 hu huv
      (withDensity_absolutelyContinuous ..) (hC.filter_mono (ae_mono ha))
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  exact ⟨hac, HKMeasure.eq_lebesgueParts_of_add _ _ _ m (split t ht') hac (singular t ht')⟩

/-- For every given geodesic on the finite-dimensional space there exist split
geodesics as in Corollary 5.6. The tight optimal pair is obtained internally. -/
theorem exists_geodesic_lebesgue_splitting (hγ : Sec2.IsGeodesic γ) (m : Measure E)
    [m.IsAddHaarMeasure] (hs : 0 < s) (hs' : s < 1) :
    ∃ a b : ℝ → HKMeasure E, Sec2.IsGeodesic a ∧ Sec2.IsGeodesic b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ t).toFiniteMeasure.toMeasure =
        (a t).toFiniteMeasure.toMeasure + (b t).toFiniteMeasure.toMeasure ∧
        (b t).toFiniteMeasure.toMeasure ⟂ₘ m) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (a t).toFiniteMeasure.toMeasure ≪ m ∧
        a t = (γ t).acPart m ∧ b t = (γ t).singularPart m) := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  exact ⟨_, _, h.characteristic_lebesgue_splitting hγ m hs hs'⟩

end EVIPaper.LogEntropyTransport
