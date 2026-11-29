/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Tests of subdomain energies, boundary atoms and both directions of EVI transport. -/

open EVIPaper EVIPaper.Sec2 MeasureTheory Set Filter
open scoped ENNReal

-- An incomplete open interval with the reference induced by Lebesgue measure.
example (μ : HKMeasure (Ioo (0 : ℝ) 1)) {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    (hneg : energyNegative E volume μ.extend ≠ ⊤) :
    subdomainRelaxedEnergy volume hE measurableSet_Ioo μ hneg =
      relaxedEnergy E hE volume μ.extend hneg :=
  subdomainRelaxedEnergy_eq volume hE measurableSet_Ioo μ hneg

-- The empty subtype has no reference mass. A nonzero constant integrand on the ambient
-- unit space shows why the normalized density assumption matters.
example (μ : HKMeasure (∅ : Set Unit)) :
    let reference := Measure.dirac ()
    letI := sigmaFinite_subdomainReference (X := Unit) MeasurableSet.empty reference
    energyPositive (fun _ ↦ 1) reference μ.extend = 1 ∧
      energyPositive (fun _ ↦ 1) (reference.comap Subtype.val) μ = 0 := by
  simp [energyPositive]

-- A Dirac mass at the boundary of a closed half-line is singular for both references.
example :
    let s := Ici (0 : ℝ)
    let _ := sigmaFinite_subdomainReference (s := s) measurableSet_Ici (volume : Measure ℝ)
    let μ : HKMeasure s := ⟨FiniteMeasureOps.pointMass (⟨0, by simp⟩ : Ici (0 : ℝ))⟩
    singularMass (volume.comap (Subtype.val : s → ℝ)) μ = 1 := by
  let x : Ici (0 : ℝ) := ⟨0, by simp⟩
  let μ : HKMeasure (Ici (0 : ℝ)) := ⟨FiniteMeasureOps.pointMass x⟩
  let _ := sigmaFinite_subdomainReference (s := Ici (0 : ℝ)) measurableSet_Ici volume
  change singularMass (volume.comap Subtype.val) μ = 1
  rw [← singularMass_extend volume measurableSet_Ici μ]
  have hm : (μ.extend.toFiniteMeasure : Measure ℝ) = Measure.dirac 0 :=
    Measure.map_dirac' measurable_subtype_coe x
  have hsing : Measure.dirac (0 : ℝ) ⟂ₘ volume :=
    ⟨{(0 : ℝ)}ᶜ, (measurableSet_singleton _).compl, by simp, by simp⟩
  rw [singularMass, hm, Measure.singularPart_eq_self.mpr hsing]
  simp

section

variable {X : Type*} [MeasurableSpace X] {s : Set X}

-- The negative integral can be infinite. Its finiteness is equivalent on the two spaces.
example (reference : Measure X) [SigmaFinite reference] (hs : MeasurableSet s)
    {E : ℝ → ℝ} (h0 : E 0 = 0) (μ : HKMeasure s) :
    let _ := sigmaFinite_subdomainReference hs reference
    energyNegative E reference μ.extend ≠ ⊤ ↔
      energyNegative E (reference.comap Subtype.val) μ ≠ ⊤ := by
  let _ := sigmaFinite_subdomainReference hs reference
  rw [energyNegative_extend reference h0 hs μ]

-- No lower bound on the initial slope is needed when the ambient reference is finite.
example (reference : Measure X) [IsFiniteMeasure reference] (hs : MeasurableSet s)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (ν : SHKMeasure s) :
    let hneg := energyNegative_ne_top_of_finite_reference hE reference ν.extend.toHKMeasure
    subdomainRelaxedEnergy reference hE hs ν.toHKMeasure hneg =
      relaxedEnergy E hE reference ν.extend.toHKMeasure hneg :=
  subdomainRelaxedEnergy_eq reference hE hs ν.toHKMeasure _

-- The abstract EVI domain includes negative infinity for a functional that can attain it.
example {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] {i : A → B}
    (hi : Isometry i) (u : ℝ → A) :
    IsEVISolution (fun _ : A ↦ (⊥ : EReal)) 0 u ↔
      IsEVISolutionOn (fun _ : B ↦ (⊥ : EReal)) 0 (range i) (i ∘ u) := by
  have hd : dom (fun _ : B ↦ (⊥ : EReal)) = univ := by
    ext x
    simp [dom]
  simpa only [hd, inter_univ, Function.comp_def] using
    isEVISolution_isometry_iff hi (fun _ : B ↦ (⊥ : EReal)) 0 u

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [hs : IsClosed s] {E : ℝ → ℝ} (hE : IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]

-- A finite-energy ambient observer carried by the set can observe an intrinsic HK solution.
example (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤)
    {lam : ℝ} {u : ℝ → HKMeasure s}
    (hu : IsEVISolution (fun μ ↦ subdomainRelaxedEnergy reference hE hs.measurableSet μ (hneg μ.extend)) lam u)
    (w : HKMeasure X) (hw : (w.toFiniteMeasure : Measure X) sᶜ = 0)
    (hwE : relaxedEnergy E hE reference w (hneg w) < ⊤) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    EVIInequality (fun μ ↦ relaxedEnergy E hE reference μ (hneg μ)) lam (HKMeasure.extend ∘ u) w a b :=
  ((prelim_normalise_hk_evi hE reference hneg lam u).mp hu).evi w ⟨hw, hwE⟩ a b ha hab

-- Conversely, the restricted family of ambient probability observers gives all intrinsic SHK observers.
example (hneg : ∀ ν : SHKMeasure X, energyNegative E reference ν.toHKMeasure ≠ ⊤)
    (lam : ℝ) (u : ℝ → SHKMeasure s) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure (hneg ν)
    IsEVISolutionOn φ lam
        ({ν : SHKMeasure X | (ν.toProbabilityMeasure : Measure X) sᶜ = 0} ∩ dom φ) (SHKMeasure.extend ∘ u) →
      IsEVISolution (fun ν : SHKMeasure s ↦
        subdomainRelaxedEnergy reference hE hs.measurableSet ν.toHKMeasure (hneg ν.extend)) lam u :=
  (prelim_normalise_shk_evi hE reference hneg lam u).mpr

end
