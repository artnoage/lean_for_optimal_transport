module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxEnergyEndpointGeometry
public import EVIPaper.Found.E.HopfLaxSingularTransport
public import EVIPaper.Found.M.HKSpecificEnergy
public import EVIPaper.Found.M.HKLebesgueParts

/-!
# Specific energy along characteristics arriving at an endpoint

codex. For the absolutely continuous source component, regular branches
compare with the RN part of the endpoint through monotonicity of the energy
quotient. Positive-mass critical branches arrive on the singular carrier,
where the specific energy is the recession slope. The singular source
component also arrives on this carrier wherever its growth is positive.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open Set MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}
    {s t : ℝ}

/-- The two source Lebesgue components each give a submeasure of the endpoint
after transport by the characteristic of the full geodesic. -/
theorem IsTightOptimalDualPair.characteristic_lebesguePart_images_le
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :
    let ν := (γ s).toFiniteMeasure.toMeasure
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap s t u
    let q := fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal
    transportGrowthMeasure (m.withDensity (ν.rnDeriv m)) T q ≤ (γ t).toFiniteMeasure.toMeasure ∧
      transportGrowthMeasure (ν.singularPart m) T q ≤ (γ t).toFiniteMeasure.toMeasure := by
  intro ν u T q
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have hsum := transportGrowthMeasure_add (m.withDensity (ν.rnDeriv m)) (ν.singularPart m)
    (measurable_hopfLaxCharacteristicMap hs hs' hu t) q
  rw [ν.rnDeriv_add_singularPart m] at hsum
  have hw := (h.characteristic_monge hγ hs hs' ht).weightedImage
  change transportGrowthMeasure ν T q = (γ t).toFiniteMeasure.toMeasure at hw
  rw [← hw, hsum]
  exact ⟨Measure.le_add_right le_rfl, Measure.le_add_left le_rfl⟩

/-- The RN part of the interior source lies almost everywhere in the common
differentiability set, with positive finite source density. -/
theorem IsTightOptimalDualPair.characteristic_acSource_concentrated
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let c := (γ s).toFiniteMeasure.toMeasure.rnDeriv m
    ∀ᵐ x ∂m.withDensity c, x ∈ hopfLaxRationalDifferentiabilitySet m s u v ∩ {x | 0 < c x} ∧
      c x < ⊤ := by
  intro u v c
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
  exact (hopfLaxDensitySource_concentrated m hs hs' hu huv (Measure.measurable_rnDeriv _ _)
    (hC.filter_mono (ae_mono (Measure.withDensity_rnDeriv_le _ _)))).and
    ((withDensity_absolutelyContinuous m c).ae_le (Measure.rnDeriv_lt_top _ _))

/-- At a positive-density source with positive growth, the endpoint Jacobian
is positive or zero. In the first case the finite incoming density and its
specific energy are bounded by the endpoint values. In the second case the
endpoint specific energy equals the recession slope. Both physical endpoints
are included, and the source and target measures may have singular parts. -/
theorem IsTightOptimalDualPair.characteristic_endpoint_specificEnergy
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let c := (γ s).toFiniteMeasure.toMeasure.rnDeriv m
    let d := (γ t).toFiniteMeasure.toMeasure.rnDeriv m
    let G := hopfLaxRationalDifferentiabilitySet m s u v ∩ {x | 0 < c x}
    let A := LSC.carrier (γ t).toFiniteMeasure.toMeasure m
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    let J := hopfLaxCharacteristicJacobian s t u v
    let w := hopfLaxTransportedDensity s t u v c
    ∀ᵐ x ∂m, x ∈ G → 0 < q x →
      (0 < J x ∧ T x ∈ A ∧ 0 < w x ∧ w x ≤ d (T x) ∧ d (T x) < ⊤ ∧
        ((F (w x).toReal / (w x).toReal : ℝ) : EReal) ≤ hkSpecificEnergy F m (γ t) (T x)) ∨
      (J x = 0 ∧ T x ∉ A ∧ hkSpecificEnergy F m (γ t) (T x) = Sec2.slopeInf F) := by
  intro u v c d G A T q J w
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hc : Measurable c := Measure.measurable_rnDeriv _ _
  have hG : MeasurableSet G := (measurableSet_hopfLaxRationalDifferentiabilitySet m hs hs' hu huv).inter
    (measurableSet_lt measurable_const hc)
  have hN : m Aᶜ = 0 := (Measure.mutuallySingular_singularPart _ _).measure_compl_nullSet
  have hNs : (γ t).toFiniteMeasure.toMeasure.singularPart m (Aᶜ)ᶜ = 0 := by
    rw [compl_compl]
    exact (Measure.mutuallySingular_singularPart _ _).measure_nullSet
  obtain ⟨hreg, hcrit⟩ := hopfLaxEndpoint_density_comparison m hs hs' ht hu huv hc
    (h.characteristic_lebesguePart_images_le hγ m hs hs' ht).1 hG inter_subset_left
    (fun _ hx ↦ hx.2) (LSC.measurableSet_carrier _ _).compl hN hNs
  filter_upwards [hreg, hcrit] with x hr hz hx hqx
  have hfactor : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0 := by
    intro hzero
    have hg := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu
      (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
      (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv hx.1.1.1.1 hzero
    exact hqx.ne' ((hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hg).2.trans hzero)
  have hJ : 0 ≤ J x :=
    (hopfLaxCharacteristicJacobian_limit_nonneg hs hs' ht hu huv hx.1.1 hfactor).2
  rcases hJ.eq_or_lt with hj | hj
  · have hsing := hz ⟨hx, hfactor, hj.symm⟩
    exact Or.inr ⟨hj.symm, hsing, hkSpecificEnergy_of_notMem_carrier hsing⟩
  · obtain ⟨hy, hw, hbound, hfin⟩ := hr ⟨hx, hfactor, hj⟩
    have hm : T x ∈ A := not_not.mp hy
    refine Or.inl ⟨hj, hm, hw, hbound, hfin, ?_⟩
    rw [hkSpecificEnergy_of_mem_carrier hm]
    exact EReal.coe_le_coe_iff.mpr (hF.quotient_mono
      (ENNReal.toReal_pos hw.ne' (hbound.trans_lt hfin).ne)
      (ENNReal.toReal_mono hfin.ne hbound))

/-- Almost every source point for the singular part with positive growth
lands on the singular carrier of the full target. The specific energy is the
recession slope at both ends of that characteristic. -/
theorem IsTightOptimalDualPair.characteristic_singular_specificEnergy
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure E) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) (F : ℝ → ℝ) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure.singularPart m, 0 < q x →
      T x ∉ LSC.carrier (γ t).toFiniteMeasure.toMeasure m ∧
      hkSpecificEnergy F m (γ t) (T x) = Sec2.slopeInf F ∧
      hkSpecificEnergy F m (γ s) x = Sec2.slopeInf F := by
  intro u T q
  let v := fun y ↦ dualTargetPotential 1 (g y)
  let ν := (γ t).toFiniteMeasure.toMeasure
  let σ := (γ s).toFiniteMeasure.toMeasure.singularPart m
  let η := transportGrowthMeasure σ T (fun x ↦ (q x).toNNReal)
  have hu (x : E) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hC := h.ae_mem_hopfLaxContactSet hγ (r := s) ⟨hs.le, hs'.le⟩
  have hsing : η ⟂ₘ m := mutuallySingular_hopfLaxTransportGrowth m hs hs' ht hu
    (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv
    (hC.filter_mono (ae_mono (Measure.singularPart_le _ _)))
    (Measure.mutuallySingular_singularPart _ _)
  have hdom : η ≤ ν := (h.characteristic_lebesguePart_images_le hγ m hs hs' ht).2
  have he : η ≪ ν.singularPart m := by
    apply Measure.absolutelyContinuous_of_add_of_mutuallySingular
      (ν₂ := m.withDensity (ν.rnDeriv m))
    · rw [ν.singularPart_add_rnDeriv m]
      exact hdom.absolutelyContinuous
    · exact hsing.symm.withDensity.symm
  have hback := transportGrowthMeasure_ae_pullback
    (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t)
    (show transportGrowthMeasure σ T (fun x ↦ (q x).toNNReal) = η from rfl)
    (he.ae_le (LSC.ae_notMem_carrier ν m))
  filter_upwards [hback, hkSpecificEnergy_ae_singularPart F m (γ s)] with x hx hstart hq
  have hend := hx (Real.toNNReal_pos.mpr hq).ne'
  exact ⟨hend, hkSpecificEnergy_of_notMem_carrier hend, hstart⟩

end EVIPaper.LogEntropyTransport
