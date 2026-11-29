module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.HKSpecificEnergy
public import EVIPaper.Found.E.HopfLaxGeodesicSplitting

/-! codex. The relaxed energy of the singular component in LMS23 Theorem 7.2.
A singular finite measure has no absolutely continuous energy contribution, and
the characteristic transports its singular mass by the squared growth factor. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

section ArbitraryMeasure

variable {X : Type*} [MeasurableSpace X] {F : ℝ → ℝ} {m : Measure X} [SigmaFinite m] {μ : HKMeasure X}

/-- For a pure singular measure both integrals against the reference vanish. -/
theorem energyParts_eq_zero_of_mutuallySingular (hF : Sec2.IsEnergyDensity F)
    (hμ : μ.toFiniteMeasure.toMeasure ⟂ₘ m) : energyPositive F m μ = 0 ∧ energyNegative F m μ = 0 := by
  have hz : ∀ᵐ x ∂m, F (measureDensity μ m x) = 0 := by
    filter_upwards [Measure.rnDeriv_eq_zero_of_mutuallySingular hμ Measure.AbsolutelyContinuous.rfl] with x hx
    simp only [measureDensity, hx, Pi.zero_apply, ENNReal.toReal_zero, hF.map_zero]
  constructor
  · apply (lintegral_eq_zero_iff' (energyDensity_measurable hF μ m).ennreal_ofReal.aemeasurable).mpr
    exact hz.mono fun x hx ↦ by simp [hx]
  · apply (lintegral_eq_zero_iff' (energyDensity_measurable hF μ m).neg.ennreal_ofReal.aemeasurable).mpr
    exact hz.mono fun x hx ↦ by simp [hx]

/-- Exact singular energy, including the zero measure at infinite recession slope. -/
theorem relaxedEnergy_of_mutuallySingular (hF : Sec2.IsEnergyDensity F)
    (hμ : μ.toFiniteMeasure.toMeasure ⟂ₘ m) (hn : energyNegative F m μ ≠ ⊤) :
    relaxedEnergy F hF m μ hn = Sec2.slopeInf F * (μ.toFiniteMeasure.toMeasure univ : EReal) := by
  obtain ⟨hp, hz⟩ := energyParts_eq_zero_of_mutuallySingular hF hμ
  simp only [relaxedEnergy, hp, hz, EReal.coe_ennreal_zero, sub_zero, zero_add, singularMass,
    Measure.singularPart_eq_self.mpr hμ]

end ArbitraryMeasure

section Characteristic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {s t : ℝ} {u v : V → EReal}

/-- The mass of a characteristic restriction is the integral of the squared radius,
for an arbitrary finite source and every real target time. -/
theorem mass_hopfLaxRestrictionMeasure (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (ν : HKMeasure V) (t : ℝ) :
    (hopfLaxRestrictionMeasure hs hs' hu ν t).toFiniteMeasure.toMeasure univ =
      ∫⁻ x, ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2) ∂ν.toFiniteMeasure.toMeasure := by
  rw [toMeasure_hopfLaxRestrictionMeasure, transportGrowthMeasure,
    Measure.map_apply (measurable_hopfLaxCharacteristicMap hs hs' hu t) MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_pow (hopfLaxCharGrowth_nonneg ..) 2).symm

/-- The weighted image of a singular source has exactly recession times its squared-growth
mass at every physical time, including the two endpoints. -/
theorem relaxedEnergy_hopfLaxRestrictionMeasure_of_mutuallySingular (m : Measure V) [m.IsAddHaarMeasure]
    {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F) (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) (ν : HKMeasure V)
    (hC : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet s u v)
    (hν : ν.toFiniteMeasure.toMeasure ⟂ₘ m) :
    let η := hopfLaxRestrictionMeasure hs hs' hu ν t
    ∃ hn : energyNegative F m η ≠ ⊤, relaxedEnergy F hF m η hn =
      Sec2.slopeInf F * ((∫⁻ x, ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2)
        ∂ν.toFiniteMeasure.toMeasure) : EReal) := by
  intro η
  have hη : η.toFiniteMeasure.toMeasure ⟂ₘ m :=
    mutuallySingular_hopfLaxTransportGrowth m hs hs' ht hu hls hus huv hC hν
  have hn : energyNegative F m η ≠ ⊤ := by
    rw [(energyParts_eq_zero_of_mutuallySingular hF hη).2]
    exact ENNReal.zero_ne_top
  exact ⟨hn, (relaxedEnergy_of_mutuallySingular hF hη hn).trans
    (congrArg (fun z : ℝ≥0∞ ↦ Sec2.slopeInf F * (z : EReal)) (mass_hopfLaxRestrictionMeasure hs hs' hu ν t))⟩

end Characteristic
end EVIPaper
