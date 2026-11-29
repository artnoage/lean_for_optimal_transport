module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec6.IsometricFlow

/-! codex. The transported HK and SHK flows for a closed subdomain, following antigravity §136. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Sec2 Sec6
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] {s : Set X} [hs : IsClosed s]

/-- On supported finite measures, ambient evolution is computed using the explicit comap
under the subtype inclusion. This includes the zero measure and the empty subdomain. -/
theorem HKMeasure.extendFlow_supportedComap (S : ℝ → HKMeasure s → HKMeasure s)
    (t : ℝ) (μ : HKMeasure X) (hμ : (μ.toFiniteMeasure : Measure X) sᶜ = 0) :
    extendFlow HKMeasure.extend S t μ =
      (S t ⟨μ.toFiniteMeasure.comap (Subtype.val : s → X)⟩).extend := by
  apply extendFlow_apply_of_preimage (HKMeasure.isometry_extend hs.measurableSet).injective
  apply HKMeasure.equiv.injective
  change (μ.toFiniteMeasure.comap (Subtype.val : s → X)).map Subtype.val = μ.toFiniteMeasure
  rw [FiniteMeasureOps.extend_comap _ hs.measurableSet]
  exact FiniteMeasure.toMeasure_injective (Measure.restrict_eq_self_of_ae_mem hμ)

/-- The comap of a supported probability is the intrinsic probability used by its
ambient evolution. Membership in the supported image supplies its unit mass. -/
theorem SHKMeasure.extendFlow_supportedComap (S : ℝ → SHKMeasure s → SHKMeasure s)
    (ν : SHKMeasure X) (hν : (ν.toProbabilityMeasure : Measure X) sᶜ = 0) :
    ∃ η : SHKMeasure s, (η.toProbabilityMeasure : Measure s) =
      (ν.toProbabilityMeasure : Measure X).comap Subtype.val ∧ η.extend = ν ∧
      ∀ t : ℝ, extendFlow SHKMeasure.extend S t ν = (S t η).extend := by
  have hy : ν ∈ range (SHKMeasure.extend (s := s)) := by
    rwa [SHKMeasure.range_extend hs.measurableSet]
  obtain ⟨η, rfl⟩ := hy
  refine ⟨η, ?_, rfl, fun t ↦
    extendFlow_apply_image (SHKMeasure.isometry_extend hs.measurableSet).injective S t η⟩
  exact ((MeasurableEmbedding.subtype_coe hs.measurableSet).comap_map
    (η.toProbabilityMeasure : Measure s)).symm

namespace Sec6

variable {E : ℝ → ℝ} (hE : IsEnergyDensity E) (m : Measure X) [SigmaFinite m]

/-- Lemma `prelim:normalise` for an HK semigroup on an arbitrary intrinsic domain.
On the whole intrinsic space the image is precisely all ambient measures carried by the set. -/
theorem prelim_normalise_hk_flow (hneg : ∀ μ : HKMeasure X, energyNegative E m μ ≠ ⊤)
    {lam : ℝ} {D : Set (HKMeasure s)} {S : ℝ → HKMeasure s → HKMeasure s}
    (h : IsEVIFlow (fun μ ↦ subdomainRelaxedEnergy m hE hs.measurableSet μ (hneg μ.extend))
      lam D S) :
    IsEVIFlow (restrictTo (fun μ ↦ relaxedEnergy E hE m μ (hneg μ))
      {μ : HKMeasure X | (μ.toFiniteMeasure : Measure X) sᶜ = 0})
      lam (HKMeasure.extend '' D) (extendFlow HKMeasure.extend S) := by
  rw [← HKMeasure.range_extend hs.measurableSet]
  apply isEVIFlow_extendFlow (HKMeasure.isometry_extend hs.measurableSet)
  simpa only [Function.comp_def, subdomainRelaxedEnergy_eq] using h

/-- Lemma `prelim:normalise` for an SHK semigroup. Only probability measures need the
negative-part integrability bound. -/
theorem prelim_normalise_shk_flow
    (hneg : ∀ ν : SHKMeasure X, energyNegative E m ν.toHKMeasure ≠ ⊤)
    {lam : ℝ} {D : Set (SHKMeasure s)} {S : ℝ → SHKMeasure s → SHKMeasure s}
    (h : IsEVIFlow (fun ν : SHKMeasure s ↦ subdomainRelaxedEnergy m hE hs.measurableSet ν.toHKMeasure
      (hneg ν.extend)) lam D S) :
    IsEVIFlow (restrictTo (fun ν : SHKMeasure X ↦ relaxedEnergy E hE m ν.toHKMeasure (hneg ν))
      {ν : SHKMeasure X | (ν.toProbabilityMeasure : Measure X) sᶜ = 0})
      lam (SHKMeasure.extend '' D) (extendFlow SHKMeasure.extend S) := by
  rw [← SHKMeasure.range_extend hs.measurableSet]
  let φ := fun ν : SHKMeasure X ↦ relaxedEnergy E hE m ν.toHKMeasure (hneg ν)
  let ψ := fun ν : SHKMeasure s ↦
    subdomainRelaxedEnergy m hE hs.measurableSet ν.toHKMeasure (hneg ν.extend)
  have he : ψ = φ ∘ SHKMeasure.extend := funext fun ν ↦
    subdomainRelaxedEnergy_eq m hE hs.measurableSet ν.toHKMeasure (hneg ν.extend)
  exact isEVIFlow_extendFlow (SHKMeasure.isometry_extend hs.measurableSet) (φ := φ) (he ▸ h)

end Sec6
end EVIPaper
