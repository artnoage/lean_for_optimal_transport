module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ApexAngles
public import EVIPaper.Inst.Sec2.HKMeasure

/-! codex. Local angles at the zero finite measure in the concrete HK metric. -/

@[expose] public section

namespace EVIPaper.Sec5

theorem gramLAC_at_zero_measure {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (m : ℕ) : GramLAC m (⟨0⟩ : HKMeasure X) :=
  gramLAC_at_hk_zero HKMeasure.hkSpace m

theorem lac_at_zero_measure {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] : LAC (⟨0⟩ : HKMeasure X) :=
  lac_at_hk_zero HKMeasure.hkSpace

end EVIPaper.Sec5
