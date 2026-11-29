module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxEnergyChord
public import EVIPaper.Found.E.HopfLaxEnergyEndpoint
import Mathlib.Tactic

/-! codex. Endpoint bounds on the absolutely continuous part of an interior source. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport.IsTightOptimalDualPair

open MeasureTheory Set
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {γ : ℝ → HKMeasure V} {f g : V → EReal} {s i : ℝ}

/-- Finiteness of an endpoint observable pulls back to source points with positive growth. -/
theorem characteristic_specificEnergy_real_pullback
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure V) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (hi : i ∈ Icc 0 1) {F : ℝ → ℝ}
    (hfin : ∀ᵐ y ∂(γ i).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ i) y).toReal : EReal) = hkSpecificEnergy F m (γ i) y) :
    let u := fun y ↦ dualSourcePotential 1 (f y)
    let A := fun x ↦ hkSpecificEnergy F m (γ i) (hopfLaxCharacteristicMap s i u x)
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, 0 < hopfLaxCharacteristicGrowth s i u x →
      ((A x).toReal : EReal) = A x := by
  intro u A
  have hu (y : V) := half_floor_le_dualSourcePotential_one (f y)
  have hp := transportGrowthMeasure_ae_pullback (measurable_hopfLaxCharacteristicMap hs hs' hu i)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu i)
    (h.characteristic_monge hγ hs hs' hi).weightedImage hfin
  exact hp.mono fun x hx hq ↦ hx (Real.toNNReal_pos.mpr hq).ne'

/-- The ac source satisfies one of the three concrete endpoint bounds (regular, singular,
or collapsed) for almost every source point. This also applies to singular endpoints. -/
theorem ae_ac_characteristic_endpoint_bound
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure V) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (hi : i ∈ Icc 0 1) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hfin : ∀ᵐ y ∂(γ i).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ i) y).toReal : EReal) = hkSpecificEnergy F m (γ i) y) :
    let u := fun y ↦ dualSourcePotential 1 (f y)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let c := (γ s).toFiniteMeasure.toMeasure.rnDeriv m
    let p := fun x ↦ (hkSpecificEnergy F m (γ i) (hopfLaxCharacteristicMap s i u x)).toReal
    ∀ᵐ x ∂m.withDensity c, x ∈ hopfLaxRationalDifferentiabilitySet m s u v ∧
      0 < (c x).toReal ∧ HopfLaxEndpointEnergyBound s i u v x F (c x).toReal (p x) := by
  intro u v c p
  let q := hopfLaxCharacteristicGrowth s i u
  let Z := hopfLaxZeroGradientSet s u v
  let μ := (γ s).toFiniteMeasure.toMeasure
  have hu (y : V) := half_floor_le_dualSourcePotential_one (f y)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hls := lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1
  have hus := upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2
  have hac : m.withDensity c ≤ μ := Measure.withDensity_rnDeriv_le _ _
  have hm := (withDensity_absolutelyContinuous m c).ae_le
  have hC := (h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩).filter_mono (ae_mono hac)
  have hG := h.characteristic_acSource_concentrated hγ m hs hs'
  have hZ : ∀ᵐ x ∂m, x ∈ Z → ∀ r ∈ Ioo (0 : ℝ) 1,
      hopfLaxCharacteristicJacobian s r u v x = 1 :=
    (ae_restrict_iff' (measurableSet_hopfLaxZeroGradientSet hs hs' hu huv)).mp
      ((ae_hopfLaxStaticDensity m hs hs' hu huv).mono fun _ hx ↦ hx.2.1)
  have hp := h.characteristic_specificEnergy_real_pullback hγ m hs hs' hi hfin
  filter_upwards [hC, hG, hp.filter_mono (ae_mono hac), hm hZ,
    hm (h.characteristic_endpoint_specificEnergy hγ m hs hs' hi hF)] with x hx hgood hp hZx hE
  obtain ⟨hGx, hcx⟩ := hgood
  refine ⟨hGx.1, ENNReal.toReal_pos hGx.2.ne' hcx.ne, ?_⟩
  have hzero := hopfLaxCharacteristicGrowth_zero_iff hs hs' hi hu hls hus huv hx
  by_cases hq : q x = 0
  · refine Or.inl ⟨hq, hZx ?_⟩
    apply hopfLax_staticSets_subset_zeroGradientSet hs hs' hu hus huv
    exact (hzero.mp hq).elim (fun hh ↦ Or.inl hh.2) (fun hh ↦ Or.inr hh.2)
  have hqpos : 0 < q x := (hopfLaxCharGrowth_nonneg ..).lt_of_ne' hq
  have hreal := hp hqpos
  rcases hE hGx hqpos with ⟨hJ, _, _, _, _, hquot⟩ | ⟨_, _, hcrit⟩
  · have hfac := (hopfLaxCharFactor_zero_iff_static hs hs' hi hu hls hus huv hx).not.mpr
      (hzero.not.mp hq)
    refine Or.inr (Or.inl ⟨hfac, hJ, ?_⟩)
    rw [← hreal] at hquot
    simpa only [p, hopfLaxTransportedDensity, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hJ.le] using
      (EReal.coe_le_coe_iff.mp hquot)
  · exact Or.inr (Or.inr (hcrit.symm.trans hreal.symm).le)

end EVIPaper.LogEntropyTransport.IsTightOptimalDualPair
