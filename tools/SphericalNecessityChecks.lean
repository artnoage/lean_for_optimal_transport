/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec3.SphericalNecessity

/-! codex. The A1 theorem gives an actual finite real recession coefficient and
a right limit at zero without assuming endpoint continuity or convexity of the domain. -/

open EVIPaper EVIPaper.Sec2 MeasureTheory Set Filter Topology

example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) (hd : 1 ≤ Module.finrank ℝ V)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0) (Φ : SHKMeasure Ω → EReal)
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    WeaklyGeodesicallyConvex Φ lam →
      ∃ L : ℝ, (L : EReal) = slopeInf F ∧
        LMSCondition (Module.finrank ℝ V) (lam + 2 * L) F ∧
        Tendsto F (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun c : ℝ ↦ F c / c) atTop (𝓝 L) ∧
        ∀ e : ℝ, (e : EReal) = slopeZero F → lam ≤ 2 * (e-L) := by
  let _ := hΩ.completeSpace_coe
  intro hw
  obtain ⟨ht,hcriterion,hlim,hbound⟩ := shkchar_nec m hΩ hi hd hconv hzero Φ hagrees lam hw
  refine ⟨(slopeInf F).toReal, EReal.coe_toReal ht.ne (bot_lt_slopeInf F).ne',
    hcriterion, ?_, ?_, hbound⟩
  · simpa only [hzero] using (hlim.mono Ioi_subset_Ici_self).tendsto
  · have hF : IsEnergyDensity F := ⟨hconv, hzero, hlim⟩
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal ht.ne (bot_lt_slopeInf F).ne').comp hF.tendsto_quotient_atTop

#print axioms EVIPaper.shkchar_nec_of_endpoint_geodesics
#print axioms EVIPaper.shkchar_nec
#print axioms EVIPaper.shkchar_nec_relaxedEnergy
