module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec6.NestedHKDomains
public import EVIPaper.Sec7.SHKMeasureExhaustion

/-!
# Probability measures on nested Euclidean truncations

The ambient intersection and the intrinsic norm sublevel are measurably isometric.
Their induced references, density bounds and conditional probabilities agree. This
identifies the compact EVI flows and their uniform estimates on both truncations.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec7

open MeasureTheory Set Metric Sec2 Sec6

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  (Ω : Set V) (R : ℝ)

local notation "K" => (Ω ∩ closedBall (0 : V) R : Set V)
local notation "A" => hkExhaustionSet (fun z : Ω ↦ ‖(z : V)‖) R
local notation "j" => hkNestedBaseEquiv Ω R

/-- The measurable equivalence from the ambient intersection to the intrinsic sublevel. -/
def shkNestedBaseMeasurableEquiv : K ≃ᵐ A where
  toEquiv := j
  measurable_toFun := (hkNestedBaseEquiv_isometry Ω R).continuous.measurable
  measurable_invFun :=
    (show Isometry ((j).symm : A → K) from fun _ _ ↦ rfl).continuous.measurable

theorem shkNestedBase_measurableEmbedding : MeasurableEmbedding (j : K → A) :=
  (shkNestedBaseMeasurableEquiv Ω R).measurableEmbedding

local notation "bR" => shkNestedBase_measurableEmbedding Ω R

/-- Push an intrinsic probability across the identification of the two truncations. -/
noncomputable def shkNestedMap (ν : SHKMeasure K) : SHKMeasure A :=
  ⟨ν.toProbabilityMeasure.map j⟩

local notation "I" => shkNestedMap Ω R

theorem shkNestedMap_surjective : Function.Surjective I := by
  intro ν
  refine ⟨⟨ν.toProbabilityMeasure.map (j).symm⟩, SHKMeasure.equiv.injective ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν.toProbabilityMeasure.toMeasure.map (j).symm).map j) = ν.toProbabilityMeasure.toMeasure
  have hs : Measurable ((j).symm : A → K) := (shkNestedBaseMeasurableEquiv Ω R).symm.measurable
  rw [Measure.map_map (bR).measurable hs]
  simp [Function.comp_def]

omit [BorelSpace V] in
theorem shkNestedMap_toHKMeasure (ν : SHKMeasure K) :
    (I ν).toHKMeasure = hkNestedMap Ω R ν.toHKMeasure := rfl

/-- Both descriptions of the small domain give the same probability on the ambient space. -/
theorem shkNestedMap_extend (ν : SHKMeasure K) :
    ((I ν).extend : SHKMeasure Ω).extend = ν.extend := by
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  change (((ν.toProbabilityMeasure.toMeasure.map j).map (Subtype.val : A → Ω)).map
    (Subtype.val : Ω → V)) = ν.toProbabilityMeasure.toMeasure.map Subtype.val
  rw [Measure.map_map measurable_subtype_coe measurable_subtype_coe,
    Measure.map_map (measurable_subtype_coe.comp measurable_subtype_coe) (bR).measurable]
  rfl

/-- The supported probabilities are exactly the extensions of probabilities on the
ambient intersection. This includes radii with an empty intersection. -/
theorem shkNestedMap_range_extend :
    range (SHKMeasure.extend ∘ I) = shkExhaustionXR (fun z : Ω ↦ ‖(z : V)‖) R := by
  rw [range_comp, (shkNestedMap_surjective Ω R).range_eq, image_univ,
    SHKMeasure.range_extend (hkNestedSet_isClosed Ω R).measurableSet]
  rfl

/-- Conditioning commutes with the identification on every measurable set of positive
retained mass. -/
theorem shkNestedMap_normalizedRestrict (ν : SHKMeasure K) {s : Set A} (hs : MeasurableSet s)
    (ht : ν.toProbabilityMeasure.toMeasure (j ⁻¹' s)ᶜ < 1) :
    I (ν.normalizedRestrict ((bR).measurable hs) ht) =
      (I ν).normalizedRestrict hs (((bR).map_apply
        ν.toProbabilityMeasure.toMeasure sᶜ).trans_lt ht) := by
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  change ((ν.toProbabilityMeasure.toMeasure (j ⁻¹' s))⁻¹ •
    ν.toProbabilityMeasure.toMeasure.restrict (j ⁻¹' s)).map j =
    ((ν.toProbabilityMeasure.toMeasure.map j) s)⁻¹ •
      (ν.toProbabilityMeasure.toMeasure.map j).restrict s
  rw [Measure.map_smul, (bR).map_apply, (bR).restrict_map]
  exact (bR).measurable.aemeasurable

/-- The Haar or sigma-finite reference induced in two stages equals the transport of
the direct pullback. The identity itself holds for every ambient measure. -/
theorem shkNestedReference_map (hΩ : IsClosed Ω) (m : Measure V) :
    (m.comap (Subtype.val : K → V)).map j =
      (m.comap (Subtype.val : Ω → V)).comap (Subtype.val : A → Ω) := by
  let bK : MeasurableEmbedding (Subtype.val : K → V) :=
    MeasurableEmbedding.subtype_coe (hΩ.inter isClosed_closedBall).measurableSet
  let bΩ := MeasurableEmbedding.subtype_coe hΩ.measurableSet
  let bA := MeasurableEmbedding.subtype_coe (hkNestedSet_isClosed Ω R).measurableSet
  ext1 s _
  rw [(bR).map_apply, bK.comap_apply, bA.comap_apply, bΩ.comap_apply]
  congr 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(j x).1, ⟨j x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(j).symm x, hx, rfl⟩

/-- The reference and probability pushforwards preserve and reflect absolute continuity. -/
theorem shkNestedMap_ac_iff (ν : SHKMeasure K) (mK : Measure K) :
    (I ν).toProbabilityMeasure.toMeasure ≪ mK.map j ↔ ν.toProbabilityMeasure.toMeasure ≪ mK := by
  change ν.toProbabilityMeasure.toMeasure.map j ≪ mK.map j ↔ _
  refine ⟨fun h s hs ↦ ?_, (bR).absolutelyContinuous_map⟩
  have hj : j ⁻¹' (j '' s) = s := (j).injective.preimage_image s
  simpa only [(bR).map_apply, hj] using h
    (show (mK.map j) (j '' s) = 0 by rwa [(bR).map_apply, hj])

/-- The same numerical density cap holds on both probability spaces. -/
theorem shkNestedMap_densityBound_iff (ν : SHKMeasure K) (mK : Measure K) [SigmaFinite mK]
    (mA : Measure A) [SigmaFinite mA] (hmap : mK.map j = mA) (M : ℝ) :
    (∀ᵐ y ∂mA, measureDensity (I ν).toHKMeasure mA y ≤ M) ↔
      ∀ᵐ x ∂mK, measureDensity ν.toHKMeasure mK x ≤ M := by
  subst mA
  rw [(bR).ae_map_iff]
  have h := (bR).rnDeriv_map ν.toProbabilityMeasure.toMeasure mK
  apply Filter.eventually_congr
  filter_upwards [h] with x hx
  exact (congrArg (fun v ↦ v.toReal ≤ M) hx).to_iff

variable [CompleteSpace V] [SecondCountableTopology V] [hΩ : IsClosed Ω]

/-- The spherical metric is preserved by the same identification as the HK metric. -/
theorem shkNestedMap_isometry :
    let : IsClosed K := hΩ.inter isClosed_closedBall
    let : IsClosed A := hkNestedSet_isClosed Ω R
    Isometry I := by
  let : IsClosed K := hΩ.inter isClosed_closedBall
  let : IsClosed A := hkNestedSet_isClosed Ω R
  apply Isometry.of_dist_eq
  intro μ ν
  rw [← (SHKMeasure.isometry_extend (hkNestedSet_isClosed Ω R).measurableSet).dist_eq,
    ← (SHKMeasure.isometry_extend hΩ.measurableSet).dist_eq,
    shkNestedMap_extend, shkNestedMap_extend,
    (SHKMeasure.isometry_extend (hΩ.inter isClosed_closedBall).measurableSet).dist_eq]

omit [CompleteSpace V] [SecondCountableTopology V] in
/-- The intrinsic spherical energy equals the energy of the corresponding probability
on the original domain. -/
theorem shkNestedMap_energy (m : Measure V) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ slopeZero E) (ν : SHKMeasure K) :
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mK := m.comap (Subtype.val : K → V)
    let : SigmaFinite mΩ := sigmaFinite_subdomainReference hΩ.measurableSet m
    let : SigmaFinite mK :=
      sigmaFinite_subdomainReference (hΩ.inter isClosed_closedBall).measurableSet m
    boundedSlopeSHKEnergy hE mΩ he (I ν).extend = boundedSlopeSHKEnergy hE mK he ν :=
  hkNestedMap_energy Ω R m hE he ν.toHKMeasure

/-- Uniform tails for arbitrary one-Lipschitz heights transfer to the intrinsic truncation. -/
theorem shkNestedMap_tight {ω : ℝ} {S : ℝ → SHKMeasure K → SHKMeasure K}
    (h : SHKFlowTightBounds ω S) : SHKFlowTightBounds ω (extendFlow I S) := by
  let : IsClosed K := hΩ.inter isClosed_closedBall
  let : IsClosed A := hkNestedSet_isClosed Ω R
  intro y T t ht g hg R₀ ρ hρ hlarge hinner
  obtain ⟨x, rfl⟩ := shkNestedMap_surjective Ω R y
  rw [extendFlow_apply_image (shkNestedMap_isometry Ω R).injective]
  have hg' : LipschitzWith 1 (g ∘ j) := by
    simpa only [one_mul] using hg.comp (hkNestedBaseEquiv_isometry Ω R).lipschitzWith
  have hin : ∀ᵐ z ∂x.toProbabilityMeasure.toMeasure, (g ∘ j) z ≤ R₀ :=
    (bR).ae_map_iff.mp hinner
  have hout := h x T t ht (g ∘ j) hg' R₀ ρ hρ hlarge hin
  change ((S t x).toProbabilityMeasure.toMeasure.map j).real {z | ρ ≤ g z} ≤ _
  rw [measureReal_def, (bR).map_apply]
  exact hout

/-- A compact spherical flow on the ambient intersection gives the corresponding
intrinsic flow and the same bound on its tails. -/
theorem shk_nested_flow_of_compact (m : Measure V) [SigmaFinite m] {E : ℝ → ℝ}
    (hE : IsEnergyDensity E) {e lam ω : ℝ} (he : (e : EReal) ≤ slopeZero E) :
    let : IsClosed K := hΩ.inter isClosed_closedBall
    let : IsClosed A := hkNestedSet_isClosed Ω R
    let mΩ := m.comap (Subtype.val : Ω → V)
    let mK := m.comap (Subtype.val : K → V)
    let : SigmaFinite mΩ := sigmaFinite_subdomainReference hΩ.measurableSet m
    let : SigmaFinite mK :=
      sigmaFinite_subdomainReference (hΩ.inter isClosed_closedBall).measurableSet m
    let φ := boundedSlopeSHKEnergy hE mK he
    let ψ := boundedSlopeSHKEnergy hE mΩ he ∘ SHKMeasure.extend (s := A)
    (∃ S, IsEVIFlow φ lam univ S ∧ SHKFlowTightBounds ω S) →
      ∃ F, IsEVIFlow ψ lam univ F ∧ SHKFlowTightBounds ω F := by
  intro _ _ mΩ mK _ _ φ ψ
  have hI := shkNestedMap_isometry Ω R
  have heq : φ = ψ ∘ I := funext fun ν ↦ (shkNestedMap_energy Ω R m hE he ν).symm
  rw [heq]
  rintro ⟨S, hS, htight⟩
  refine ⟨extendFlow I S, ?_, shkNestedMap_tight Ω R htight⟩
  have h := isEVIFlow_extendFlow hI hS
  have hrange := (shkNestedMap_surjective Ω R).range_eq
  have hrestrict : restrictTo ψ univ = ψ := funext fun z ↦ restrictTo_of_mem (mem_univ z)
  simpa only [image_univ, hrange, hrestrict] using h

end EVIPaper.Sec7
