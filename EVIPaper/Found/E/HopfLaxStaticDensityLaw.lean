module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxStaticDensity
public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.E.HopfLaxGeodesicMonge

/-! codex. LMS23 Corollary 5.5(2). The two static fibres have explicit quadratic
mass rates. The restricted-measure identity also covers singular geodesics. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The characteristic density on each signed fibre obeys its quadratic rate on one
Haar-full set for every interior target time, for an arbitrary initial density representative. -/
theorem ae_hopfLaxTransportedDensity_static (m : Measure E) [m.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) (c : E → ℝ≥0∞) :
    (∀ᵐ x ∂m.restrict (hopfLaxCreationSet v), ∀ t ∈ Ioo (0 : ℝ) 1,
      hopfLaxTransportedDensity s t u v c x = ENNReal.ofReal ((t / s) ^ 2) * c x) ∧
    (∀ᵐ x ∂m.restrict (hopfLaxAnnihilationSet u), ∀ t ∈ Ioo (0 : ℝ) 1,
      hopfLaxTransportedDensity s t u v c x = ENNReal.ofReal (((1-t) / (1-s)) ^ 2) * c x) := by
  have hJ := ae_hopfLaxStaticDensity m hs hs' hu huv
  have hsub := hopfLax_staticSets_subset_zeroGradientSet hs hs' hu hus huv
  have law {S : Set E} (hS : MeasurableSet S) (hSZ : S ⊆ hopfLaxZeroGradientSet s u v)
      (a : ℝ → ℝ) (ha : ∀ x ∈ S, ∀ t ∈ Ioo (0 : ℝ) 1, hopfLaxCharacteristicGrowth s t u x = a t) :
      ∀ᵐ x ∂m.restrict S, ∀ t ∈ Ioo (0 : ℝ) 1,
        hopfLaxTransportedDensity s t u v c x = ENNReal.ofReal ((a t) ^ 2) * c x := by
    filter_upwards [ae_restrict_mem (μ := m) hS, hJ.filter_mono (ae_mono (m.restrict_mono_set hSZ))]
      with x hx hj
    intro t ht
    simp [hopfLaxTransportedDensity, hj.2.1 t ht, ha x hx t ht, mul_comm]
  have hv (x : E) := (huv x).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u x)
  exact ⟨law (isClosed_hopfLaxCreationSet hus hv).measurableSet (fun _ hx ↦ hsub (Or.inl hx)) _
    (fun x hx _ ht ↦ ((hopfLaxCharacteristic_static_fibres hs hs' ⟨ht.1.le, ht.2.le⟩ hu hus huv x).1 hx).2),
    law (isClosed_hopfLaxAnnihilationSet hls hu).measurableSet (fun _ hx ↦ hsub (Or.inr hx)) _
    (fun x hx _ ht ↦ ((hopfLaxCharacteristic_static_fibres hs hs' ⟨ht.1.le, ht.2.le⟩ hu hus huv x).2 hx).2)⟩

private theorem weightedImage_restrict_fixed {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} {q : X → ℝ≥0} {C S : Set X} {a : ℝ≥0}
    (hT : Measurable T) (hS : MeasurableSet S) (hC : ∀ᵐ x ∂μ, x ∈ C)
    (hSC : S ⊆ C) (hi : InjOn T C) (hfix : ∀ x ∈ S, T x = x ∧ q x = a) :
    (transportGrowthMeasure μ T q).restrict S = (a : ℝ≥0∞)^2 • μ.restrict S := by
  have pre : T ⁻¹' S =ᵐ[μ] S := by
    filter_upwards [hC] with x hx
    apply propext
    change T x ∈ S ↔ x ∈ S
    constructor
    · intro h
      simpa only [← hi hx (hSC h) (hfix _ h).1.symm] using h
    · intro h
      simpa only [(hfix x h).1] using h
  rw [transportGrowthMeasure, Measure.restrict_map hT hS, restrict_withDensity (hT hS),
    Measure.restrict_congr_set pre]
  change transportGrowthMeasure (μ.restrict S) T q = _
  have hf := (ae_restrict_mem (μ := μ) hS).mono hfix
  rw [transportGrowthMeasure_congr_ae (S := id) (p := fun _ ↦ a)
    (hf.mono fun _ h ↦ h.1) (hf.mono fun _ h ↦ h.2), transportGrowthMeasure,
    withDensity_const, Measure.map_id]

namespace LogEntropyTransport

variable {γ : ℝ → HKMeasure E} {f g : E → EReal} {s t : ℝ}

/-- The restriction of an arbitrary geodesic to either static fibre scales as a measure. -/
theorem IsTightOptimalDualPair.static_restrict_measure
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun x ↦ dualTargetPotential 1 (g x)
    ((γ t).toFiniteMeasure.toMeasure.restrict (hopfLaxCreationSet v) =
      ENNReal.ofReal ((t / s)^2) • (γ s).toFiniteMeasure.toMeasure.restrict (hopfLaxCreationSet v)) ∧
    ((γ t).toFiniteMeasure.toMeasure.restrict (hopfLaxAnnihilationSet u) =
      ENNReal.ofReal (((1-t) / (1-s))^2) • (γ s).toFiniteMeasure.toMeasure.restrict (hopfLaxAnnihilationSet u)) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hv (x : E) := dualTargetPotential_one_le_half_cap (g x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hls := lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1
  have hus := upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2
  have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
  have hpush := (h.characteristic_weightedImage_and_cost hγ hs hs' ⟨ht.le, ht'.le⟩).1
  have hi := hopfLaxInterior_injOn_contact hs hs' ht ht' hu huv
  have hstatic := hopfLaxCharacteristic_static_fibres hs hs' ⟨ht.le, ht'.le⟩ hu hus huv
  have law {S : Set E} (hS : MeasurableSet S) (hSC : S ⊆ hopfLaxContactSet s u v)
      {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x ∈ S, hopfLaxCharacteristicMap s t u x = x ∧
        hopfLaxCharacteristicGrowth s t u x = a) :
      (γ t).toFiniteMeasure.toMeasure.restrict S =
        ENNReal.ofReal (a ^ 2) • (γ s).toFiniteMeasure.toMeasure.restrict S := by
    rw [← hpush, ENNReal.ofReal_pow ha]
    apply weightedImage_restrict_fixed (measurable_hopfLaxCharacteristicMap hs hs' hu t) hS hC hSC hi
    exact fun x hx ↦ ⟨(hf x hx).1, congrArg Real.toNNReal (hf x hx).2⟩
  exact ⟨law (isClosed_hopfLaxCreationSet hus hv).measurableSet
    (hopfLaxCreationSet_subset_contactSet ⟨hs.le, hs'.le⟩ hu huv) (div_nonneg ht.le hs.le)
    (fun x hx ↦ (hstatic x).1 hx),
    law (isClosed_hopfLaxAnnihilationSet hls hu).measurableSet
    (hopfLaxAnnihilationSet_subset_contactSet ⟨hs.le, hs'.le⟩ hu huv)
    (div_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hs'.le)) (fun x hx ↦ (hstatic x).2 hx)⟩

private theorem rnDeriv_restrict_of_scaled {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m : Measure X) [SigmaFinite m]
    {S : Set X} (hS : MeasurableSet S) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (heq : ν.restrict S = k • μ.restrict S) :
    ∀ᵐ x ∂m.restrict S, ν.rnDeriv m x = k * μ.rnDeriv m x := by
  classical
  have hν := Measure.rnDeriv_restrict ν m hS
  rw [heq] at hν
  have hμ := Measure.rnDeriv_restrict μ m hS
  have hscale := Measure.rnDeriv_smul_left_of_ne_top (μ.restrict S) m hk
  filter_upwards [ae_restrict_mem (μ := m) hS, ae_restrict_of_ae hμ, ae_restrict_of_ae hν,
    ae_restrict_of_ae hscale] with x hx hμx hνx hsx
  simpa [Set.indicator_of_mem hx, hμx, hx] using hνx.symm.trans hsx

/-- For each fixed pair of times, the canonical Radon–Nikodym derivatives satisfy (5.7)
almost everywhere on the respective fibre, for any sigma-finite reference measure. -/
theorem IsTightOptimalDualPair.static_rnDeriv_ae
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [SigmaFinite m] (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun x ↦ dualTargetPotential 1 (g x)
    (∀ᵐ x ∂m.restrict (hopfLaxCreationSet v), (γ t).toFiniteMeasure.toMeasure.rnDeriv m x =
      ENNReal.ofReal ((t / s)^2) * (γ s).toFiniteMeasure.toMeasure.rnDeriv m x) ∧
    (∀ᵐ x ∂m.restrict (hopfLaxAnnihilationSet u), (γ t).toFiniteMeasure.toMeasure.rnDeriv m x =
      ENNReal.ofReal (((1-t) / (1-s))^2) * (γ s).toFiniteMeasure.toMeasure.rnDeriv m x) := by
  have hm := h.static_restrict_measure hγ hs hs' ht ht'
  exact ⟨rnDeriv_restrict_of_scaled m ((isClosed_hopfLaxCreationSet
      (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2)
      (fun x ↦ dualTargetPotential_one_le_half_cap (g x))).measurableSet) ENNReal.ofReal_ne_top hm.1,
    rnDeriv_restrict_of_scaled m ((isClosed_hopfLaxAnnihilationSet
      (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
      (fun x ↦ half_floor_le_dualSourcePotential_one (f x))).measurableSet) ENNReal.ofReal_ne_top hm.2⟩

end LogEntropyTransport
end EVIPaper
