module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicMonge
public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.M.InjectiveDensityTransport

/-!
# Interior densities along HK geodesics

codex. For each fixed pair of interior times, (5.6a) in LMS23 Corollary 5.5
holds almost everywhere on the source contact set for any Borel representatives
of the two densities. The formula applies also to the Radon–Nikodym derivatives.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

/-- Formula (5.6a) from the actual weighted image, at any two interior times.
The initial measure need only concentrate on the contact set. -/
theorem hopfLaxInterior_density_ae_of_weightedImage {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : 0 < t) (ht' : t < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    {cs ct : E → ℝ≥0∞} (mcs : Measurable cs) (mct : Measurable ct)
    (hcontact : ∀ᵐ x ∂m.withDensity cs, x ∈ hopfLaxContactSet s u v)
    (hpush : transportGrowthMeasure (m.withDensity cs) (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) = m.withDensity ct) :
    ∀ᵐ x ∂m.restrict (hopfLaxContactSet s u v),
      ct (hopfLaxCharacteristicMap s t u x) = hopfLaxTransportedDensity s t u v cs x := by
  let D := hopfLaxRationalDifferentiabilitySet m s u v
  let C := hopfLaxContactSet s u v
  let T := hopfLaxCharacteristicMap s t u
  let Q (x : E) := ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ≥0∞) ^ 2
  have hQ (x : E) : Q x = ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2) :=
    (ENNReal.ofReal_pow (show 0 ≤ hopfLaxCharacteristicGrowth s t u x from
      hopfLaxCharGrowth_nonneg _ _ _) 2).symm
  have mQ : Measurable Q :=
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).coe_nnreal_ennreal.pow_const 2
  have hDC : D ⊆ C := fun _ hx ↦ hx.1.1.1
  have hD : MeasurableSet D := measurableSet_hopfLaxRationalDifferentiabilitySet m hs hs' hu huv
  have hCD : C =ᵐ[m] D := ae_eq_set.mpr
    ⟨measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet m hs hs' hu huv,
      by rw [sdiff_eq_empty.mpr hDC, measure_empty]⟩
  have hfull : ∀ᵐ x ∂m.withDensity (cs * Q), x ∈ D := by
    rw [withDensity_mul m mcs mQ]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hcontact, (withDensity_absolutelyContinuous m cs).ae_le hCD] with x hx he
    exact he ▸ hx
  have hmap : (m.withDensity (cs * Q)).map T = m.withDensity ct := by
    rw [withDensity_mul m mcs mQ]
    exact hpush
  have hmul := density_mul_abs_det_of_map_withDensity m hD
    (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    (fun _ hx ↦ hasFDerivWithinAt_hopfLaxCharacteristicMap_rationalSet m hs hs' ht ht' hu huv hx)
    ((hopfLaxInterior_injOn_contact hs hs' ht ht' hu huv).mono hDC) (mcs.mul mQ) mct hfull hmap
  change ∀ᵐ x ∂m.restrict C, _
  rw [Measure.restrict_congr_set hCD]
  filter_upwards [hmul, ae_restrict_mem hD] with x he hx
  have hj := hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx.1
  change ENNReal.ofReal |hopfLaxCharacteristicJacobian s t u v x| * ct (T x) = cs x * Q x at he
  rw [abs_of_pos hj, hQ x] at he
  exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hj).ne' ENNReal.ofReal_ne_top).mpr he

namespace LogEntropyTransport

variable {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- For a tight optimal pair on an HK geodesic, the characteristic transports the
two given Borel densities by the positive Jacobian formula (5.6a). -/
theorem IsTightOptimalDualPair.characteristic_density_ae
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    {cs ct : E → ℝ≥0∞} (mcs : Measurable cs) (mct : Measurable ct)
    (hcs : m.withDensity cs = (γ s).toFiniteMeasure.toMeasure)
    (hct : m.withDensity ct = (γ t).toFiniteMeasure.toMeasure) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    ∀ᵐ x ∂m.restrict (hopfLaxContactSet s u v),
      ct (hopfLaxCharacteristicMap s t u x) = hopfLaxTransportedDensity s t u v cs x := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun y ↦ dualTargetPotential 1 (g y)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  apply hopfLaxInterior_density_ae_of_weightedImage m hs hs' ht ht' hu huv mcs mct
  · rw [hcs]
    exact h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩
  · rw [hcs, hct]
    exact (h.characteristic_monge hγ hs hs' ⟨ht.le, ht'.le⟩).weightedImage

/-- Canonical Radon–Nikodym densities satisfy (5.6a) for each fixed interior target time. -/
theorem IsTightOptimalDualPair.characteristic_rnDeriv_ae
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hsac : (γ s).toFiniteMeasure.toMeasure ≪ m) (htac : (γ t).toFiniteMeasure.toMeasure ≪ m) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    ∀ᵐ x ∂m.restrict (hopfLaxContactSet s u v),
      (γ t).toFiniteMeasure.toMeasure.rnDeriv m (hopfLaxCharacteristicMap s t u x) =
        hopfLaxTransportedDensity s t u v ((γ s).toFiniteMeasure.toMeasure.rnDeriv m) x :=
  h.characteristic_density_ae hγ m hs hs' ht ht' (Measure.measurable_rnDeriv _ _)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ hsac)
    (Measure.withDensity_rnDeriv_eq _ _ htac)

/-- The real representatives of the RN densities satisfy the ordinary real quotient
in (5.6a). The denominator is strictly positive almost everywhere on the contact set. -/
theorem IsTightOptimalDualPair.characteristic_rnDeriv_toReal_ae
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure] {s t : ℝ}
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (hsac : (γ s).toFiniteMeasure.toMeasure ≪ m) (htac : (γ t).toFiniteMeasure.toMeasure ≪ m) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    ∀ᵐ x ∂m.restrict (hopfLaxContactSet s u v), 0 < hopfLaxCharacteristicJacobian s t u v x ∧
      ((γ t).toFiniteMeasure.toMeasure.rnDeriv m (hopfLaxCharacteristicMap s t u x)).toReal =
        ((γ s).toFiniteMeasure.toMeasure.rnDeriv m x).toReal * hopfLaxCharacteristicGrowth s t u x ^ 2 /
          hopfLaxCharacteristicJacobian s t u v x := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun y ↦ dualTargetPotential 1 (g y)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hgood : ∀ᵐ x ∂m.restrict (hopfLaxContactSet s u v),
      x ∈ hopfLaxDifferentiabilitySet m s u v := by
    apply (ae_restrict_iff' (measurable_hopfLaxContactSet hs hs' hu huv)).mpr
    have hn := measure_hopfLaxContactSet_sdiff_differentiabilitySet m hs hs' hu huv
    filter_upwards [ae_eq_empty.mpr hn] with x hx hxc
    by_contra hxd
    exact Set.notMem_empty x (hx ▸ ⟨hxc, hxd⟩)
  filter_upwards [hgood, h.characteristic_rnDeriv_ae hγ m hs hs' ht ht' hsac htac] with x hx he
  have hJ := hopfLaxCharacteristicJacobian_pos hs hs' ht ht' hu huv hx
  refine ⟨hJ, ?_⟩
  dsimp only [u, v] at hJ
  simpa only [hopfLaxTransportedDensity, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal hJ.le] using congrArg ENNReal.toReal he

end LogEntropyTransport

end EVIPaper
