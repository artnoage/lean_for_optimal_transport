module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CalibratedGraphDensity
public import EVIPaper.Found.R.DensityBandVariation
public import EVIPaper.Found.R.SubdomainEnergy
public import EVIPaper.Found.E.HKRayEnergy

/-! codex. Identification of the relaxed energy on bounded, compactly supported test
densities, including unbounded domains under the finite lower-slope hypothesis. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The restricted Haar reference gives the density-integral agreement required by
Appendix C for all admissible densities. The compact carrier has finite measure
even on an unbounded domain. -/
theorem relaxedEnergy_agreesOnInteriorDensities (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ Sec2.slopeZero F ≠ ⊥)
    (band : Set ℝ) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    CalibratedGraph.AgreesOnInteriorDensities m Ω band (fun u ↦ (F u : EReal))
      (fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
        (rayEnergy_negative_ne_top _ hF hdom μ)) := by
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ref := m.comap (Subtype.val : Ω → V)
  intro z ρ L C hρ hnonneg hL _ hoff hC _ hval hz
  change z.toFiniteMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) at hz
  change relaxedEnergy F hF ref z _ = _
  simp only [EReal.toReal_coe]
  have heq : (fun x ↦ F (measureDensity z ref x)) =ᵐ[ref] fun x ↦ F (ρ x) := by
    filter_upwards [Measure.rnDeriv_withDensity ref hρ.ennreal_ofReal] with x hx
    change F ((z.toFiniteMeasure.toMeasure.rnDeriv ref x).toReal) = F (ρ x)
    rw [hz, hx, ENNReal.toReal_ofReal (hnonneg x)]
  have hmeas := (energyDensity_measurable hF z ref).aestronglyMeasurable.congr heq
  obtain ⟨u, hu⟩ := (hC.insert 0).bddAbove
  have hcont : ContinuousOn F (Icc 0 u) :=
    (hF.convexOn.continuousOn_Ici hF.continuousWithinAt_zero).mono fun _ hx ↦ hx.1
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image hcont.norm
  let S := (Subtype.val : Ω → V) ⁻¹' L
  have hS : ref S < ⊤ := by
    change m.comap (Subtype.val : Ω → V) S < ⊤
    rw [comap_subtype_coe_apply hΩ.measurableSet]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt hL.measure_lt_top
  have hiS : IntegrableOn (fun x ↦ F (ρ x)) S ref :=
    IntegrableOn.of_bound hS hmeas.restrict b <| Filter.Eventually.of_forall fun x ↦
      hb ⟨ρ x, ⟨hnonneg x, hu (hval x)⟩, rfl⟩
  have hi := hiS.integrable_of_forall_notMem_eq_zero fun x hx ↦ by rw [hoff x hx, hF.map_zero]
  have hac : z.toFiniteMeasure.toMeasure ≪ ref := hz ▸ withDensity_absolutelyContinuous _ _
  rw [relaxedEnergy_ac_eq_integral_of_guard hF ref z _ hac (hi.congr heq.symm),
    integral_congr_ae heq]

end EVIPaper
