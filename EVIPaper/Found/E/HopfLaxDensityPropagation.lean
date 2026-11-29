module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicMonge
public import EVIPaper.Found.E.HopfLaxRationalDifferentiability
public import EVIPaper.Found.M.DensityTransportNull
import Mathlib.Tactic

/-!
# Absolute continuity at interior times of an HK geodesic

codex. LMS23, Corollary 5.5(1). A locally Lipschitz transport to an absolutely
continuous target detects null sets wherever its source radius is positive.
The initial endpoint detects the noncreation part and the terminal measure
on the creation set detects the remaining part.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- A locally Lipschitz map carries every Haar-null set in its domain to a Haar-null image. -/
theorem measure_image_eq_zero_of_locallyLipschitzOn (L : Measure E) [L.IsAddHaarMeasure]
    {S : Set E} {T : E → E} (hT : LocallyLipschitzOn S T) (hS : L S = 0) :
    L (T '' S) = 0 := by
  have hloc (x : E) (hx : x ∈ S) : ∃ U ∈ 𝓝[S] x, L (T '' U) = 0 := by
    obtain ⟨K, U, hU, hLip⟩ := hT hx
    exact ⟨U ∩ S, inter_mem hU self_mem_nhdsWithin,
      measure_image_eq_zero_of_lipschitzOnWith L (hLip.mono inter_subset_left)
        (measure_mono_null inter_subset_right hS)⟩
  choose! U hU hnull using hloc
  obtain ⟨J, hJS, hJ, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  apply measure_mono_null (image_mono hcover)
  simp only [image_iUnion]
  exact (measure_biUnion_null_iff hJ).mpr fun j hj ↦ hnull j (hJS hj)

/-- On a source set where radii are positive and the transport is locally Lipschitz,
absolute continuity of the target restricted to a set containing the image pulls back. -/
theorem restrict_absolutelyContinuous_of_transportGrowth (L : Measure E) [L.IsAddHaarMeasure]
    {μ ν : Measure E} {T : E → E} {q : E → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ T q = ν) {S D : Set E} (hL : LocallyLipschitzOn S T)
    (hpos : ∀ x ∈ S, q x ≠ 0) (hD : MeasurableSet D) (hmap : MapsTo T S D)
    (hν : ν.restrict D ≪ L) : μ.restrict S ≪ L := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hz
  rw [Measure.restrict_apply hN]
  apply measure_eq_zero_of_transportGrowth_image_eq_zero hT hq hpush
    (fun x hx ↦ hpos x hx.2)
  have hsubset : T '' (N ∩ S) ⊆ D := (hmap.mono_left inter_subset_right).image_subset
  have hnull := hν (measure_image_eq_zero_of_locallyLipschitzOn L (hL.mono inter_subset_right)
    (measure_mono_null (inter_subset_left (s := N) (t := S)) hz))
  rwa [Measure.restrict_apply' hD, inter_eq_left.mpr hsubset] at hnull

namespace LogEntropyTransport

variable {γ : ℝ → HKMeasure E} {f g : E → EReal} {L : Measure E} [L.IsAddHaarMeasure]

/-- Absolute continuity at one interior time of the geodesic propagates to every interior time. -/
theorem IsTightOptimalDualPair.absolutelyContinuous_of_interior
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hac : (γ s).toFiniteMeasure.toMeasure ≪ L) : (γ t).toFiniteMeasure.toMeasure ≪ L := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hcontact := h.ae_mem_hopfLaxContactSet hγ (r := t) ⟨ht.le, ht'.le⟩
  have hpush := (h.characteristic_monge hγ ht ht' ⟨hs.le, hs'.le⟩).weightedImage
  have hLip := lipschitzOnWith_hopfLaxCharacteristicMap ht ht' hs hs' hu huv
  have hloc : LocallyLipschitzOn (hopfLaxContactSet t u v) (hopfLaxCharacteristicMap t s u) :=
    fun _ _ ↦ ⟨_, _, self_mem_nhdsWithin, hLip⟩
  have hpos (x : E) : (hopfLaxCharacteristicGrowth t s u x).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (hopfLaxCharGrowth_pos _ (hopfLaxCharFactor_forward_pos ht ht'
      hs hs' hu x))).ne'
  have hac' := restrict_absolutelyContinuous_of_transportGrowth L
    (measurable_hopfLaxCharacteristicMap ht ht' hu s)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal ht ht' hu s) hpush hloc
    (fun x _ ↦ hpos x) MeasurableSet.univ (fun _ _ ↦ mem_univ _) (by simpa using hac)
  rwa [Measure.restrict_eq_self_of_ae_mem hcontact] at hac'

/-- The initial measure and the terminal measure restricted to the static creation set
suffice for absolute continuity at every interior time. -/
theorem IsTightOptimalDualPair.absolutelyContinuous_of_initial_creation
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hac₀ : (γ 0).toFiniteMeasure.toMeasure ≪ L)
    (hac₁ : (γ 1).toFiniteMeasure.toMeasure.restrict
      (hopfLaxCreationSet (fun x ↦ dualTargetPotential 1 (g x))) ≪ L) :
    (γ t).toFiniteMeasure.toMeasure ≪ L := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun x ↦ dualTargetPotential 1 (g x)
  let X := hopfLaxContactSet t u v
  let C := hopfLaxCreationSet v
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hv (x : E) := dualTargetPotential_one_le_half_cap (g x)
  have hls := lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1
  have hus := upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hP₀ := (h.characteristic_monge hγ ht ht' h₀).weightedImage
  have hP₁ := (h.characteristic_monge hγ ht ht' h₁).weightedImage
  have hq₀ (x : E) (hx : x ∈ X \ C) : (hopfLaxCharacteristicGrowth t 0 u x).toNNReal ≠ 0 := by
    apply (Real.toNNReal_pos.mpr ?_).ne'
    apply lt_of_le_of_ne (hopfLaxCharGrowth_nonneg _ _ _)
    intro hz
    exact hx.2 (by simpa only [zero_ne_one, false_and, or_false, true_and] using
      (hopfLaxCharacteristicGrowth_zero_iff ht ht' h₀ hu hls hus huv hx.1).mp hz.symm)
  have hA : (γ t).toFiniteMeasure.toMeasure.restrict (X \ C) ≪ L :=
    restrict_absolutelyContinuous_of_transportGrowth L
      (measurable_hopfLaxCharacteristicMap ht ht' hu 0)
      (measurable_hopfLaxCharacteristicGrowth_toNNReal ht ht' hu 0) hP₀
      (locallyLipschitzOn_hopfLaxCharacteristicMap_endpoints ht ht' hu hls hus huv).1 hq₀
      MeasurableSet.univ (fun _ _ ↦ mem_univ _) (by simpa using hac₀)
  have hstatic (x : E) (hx : x ∈ C) :=
    (hopfLaxCharacteristic_static_fibres ht ht' h₁ hu hus huv x).1 hx
  have hLip : LipschitzOnWith 1 (hopfLaxCharacteristicMap t 1 u) C := by
    intro x hx y hy
    calc
      _ = edist x y := congrArg₂ edist (hstatic x hx).1 (hstatic y hy).1
      _ ≤ _ := by simp
  have hB : (γ t).toFiniteMeasure.toMeasure.restrict C ≪ L := by
    apply restrict_absolutelyContinuous_of_transportGrowth L
      (measurable_hopfLaxCharacteristicMap ht ht' hu 1)
      (measurable_hopfLaxCharacteristicGrowth_toNNReal ht ht' hu 1) hP₁
      (fun _ _ ↦ ⟨1, C, self_mem_nhdsWithin, hLip⟩) _ (isClosed_hopfLaxCreationSet hus hv).measurableSet
      _ hac₁
    · intro x hx
      rw [(hstatic x hx).2]
      exact (Real.toNNReal_pos.mpr (one_div_pos.mpr ht)).ne'
    · intro x hx
      rwa [(hstatic x hx).1]
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hz
  have ha := hA hz
  have hb := hB hz
  rw [Measure.restrict_apply hN] at ha hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h.ae_mem_hopfLaxContactSet hγ ⟨ht.le, ht'.le⟩,
    measure_eq_zero_iff_ae_notMem.mp ha, measure_eq_zero_iff_ae_notMem.mp hb] with x hx hxA hxB hxN
  by_cases hc : x ∈ C
  · exact hxB ⟨hxN, hc⟩
  · exact hxA ⟨hxN, hx, hc⟩

/-- In particular, absolute continuity of both endpoints gives it at every interior time. -/
theorem IsTightOptimalDualPair.absolutelyContinuous_of_endpoints
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hac₀ : (γ 0).toFiniteMeasure.toMeasure ≪ L) (hac₁ : (γ 1).toFiniteMeasure.toMeasure ≪ L) :
    (γ t).toFiniteMeasure.toMeasure ≪ L :=
  h.absolutelyContinuous_of_initial_creation hγ ht ht' hac₀
    (Measure.restrict_le_self.absolutelyContinuous.trans hac₁)

end LogEntropyTransport

end EVIPaper
