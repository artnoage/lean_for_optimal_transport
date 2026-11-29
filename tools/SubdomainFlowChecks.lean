/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec6.SubdomainFlow
import EVIPaper.Inst.Sec8.PowerEnergy

/-! codex. Boundary checks for subdomain transport and the full supported-domain flow fields. -/

namespace SubdomainFlowChecks

open Set MeasureTheory EVIPaper EVIPaper.Sec2 EVIPaper.Sec6

/-- Two distinct labels can have zero distance. The restriction still tests actual membership. -/
theorem pseudometric_restriction :
    letI := PseudoMetricSpace.induced (fun _ : Bool ↦ (0 : ℝ)) inferInstance
    dist false true = 0 ∧ false ∉ ({true} : Set Bool) ∧
      ∀ (φ : Bool → EReal) (u : ℝ → Bool),
        IsEVISolution (restrictTo φ {true}) 0 u ↔
          IsEVISolutionOn φ 0 ({true} ∩ dom φ) u ∧ ∀ t : ℝ, 0 < t → u t ∈ ({true} : Set Bool) := by
  let _ := PseudoMetricSpace.induced (fun _ : Bool ↦ (0 : ℝ)) inferInstance
  exact ⟨dist_self (0 : ℝ), by simp, fun φ u ↦ isEVISolution_restrictTo_iff φ _ 0 u⟩

/-- The image of the probabilities on the empty subdomain is empty. -/
theorem empty_probability_image : range (SHKMeasure.extend (s := (∅ : Set ℝ))) = ∅ := by
  rw [SHKMeasure.range_extend MeasurableSet.empty]
  ext ν
  simp

/-- Extending from the empty probability domain returns the ambient starting point at all times. -/
theorem empty_probability_evolution (S : ℝ → SHKMeasure (∅ : Set ℝ) → SHKMeasure (∅ : Set ℝ))
    (t : ℝ) (ν : SHKMeasure ℝ) : extendFlow SHKMeasure.extend S t ν = ν := by
  apply Function.extend_apply'
  change ν ∉ range (SHKMeasure.extend (s := (∅ : Set ℝ)))
  rw [empty_probability_image]
  exact Set.notMem_empty ν

/-- In HK the zero measure does belong to the empty subdomain. -/
theorem zero_in_empty_HK_image :
    (⟨0⟩ : HKMeasure ℝ) ∈ range (HKMeasure.extend (s := (∅ : Set ℝ))) := by
  rw [HKMeasure.range_extend MeasurableSet.empty]
  change (0 : Measure ℝ) _ = 0
  simp

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] {s : Set X} [hs : IsClosed s]
  {E : ℝ → ℝ} (hE : IsEnergyDensity E) (m : Measure X) [SigmaFinite m] (lam : ℝ)

/-- Whole-domain HK input produces the supported-domain flow used in HK exhaustion. -/
theorem hk_exhaustion_flow (hneg : ∀ μ : HKMeasure X, energyNegative E m μ ≠ ⊤)
    (S : ℝ → HKMeasure s → HKMeasure s)
    (h : IsEVIFlow (fun μ ↦ subdomainRelaxedEnergy m hE hs.measurableSet μ (hneg μ.extend))
      lam univ S) :
    let A := {μ : HKMeasure X | (μ.toFiniteMeasure : Measure X) sᶜ = 0}
    IsEVIFlow (restrictTo (fun μ ↦ relaxedEnergy E hE m μ (hneg μ)) A) lam A
      (extendFlow HKMeasure.extend S) := by
  simpa only [image_univ, HKMeasure.range_extend hs.measurableSet] using
    prelim_normalise_hk_flow hE m hneg h

/-- Whole-domain SHK input produces the supported-domain flow used in SHK exhaustion. -/
theorem shk_exhaustion_flow (hneg : ∀ ν : SHKMeasure X, energyNegative E m ν.toHKMeasure ≠ ⊤)
    (S : ℝ → SHKMeasure s → SHKMeasure s)
    (h : IsEVIFlow (fun ν : SHKMeasure s ↦ subdomainRelaxedEnergy m hE hs.measurableSet
      ν.toHKMeasure (hneg ν.extend)) lam univ S) :
    let A := {ν : SHKMeasure X | (ν.toProbabilityMeasure : Measure X) sᶜ = 0}
    IsEVIFlow (restrictTo (fun ν : SHKMeasure X ↦ relaxedEnergy E hE m ν.toHKMeasure (hneg ν)) A)
      lam A (extendFlow SHKMeasure.extend S) := by
  simpa only [image_univ, SHKMeasure.range_extend hs.measurableSet] using
    prelim_normalise_shk_flow hE m hneg h

#print axioms pseudometric_restriction
#print axioms empty_probability_image
#print axioms empty_probability_evolution
#print axioms zero_in_empty_HK_image
#print axioms hk_exhaustion_flow
#print axioms shk_exhaustion_flow

end SubdomainFlowChecks
