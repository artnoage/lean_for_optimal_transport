module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Completeness  -- codex
public import EVIPaper.Found.E.NarrowContinuity
public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.E.Subdomain
public import EVIPaper.Found.E.Truncation
public import EVIPaper.Found.M.ProbabilityMass
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Found.R.SubdomainEnergy
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.IsometricEVI

/-! Author: codex. The Section 2 HK structure for actual finite measures. -/

@[expose] public section

namespace EVIPaper.HKMeasure

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- The HK metric, total mass, zero and squared-radius action realize the Section 2 interface. -/
noncomputable def hkSpace : Sec2.HKSpace (HKMeasure X) where
  mass μ := ((μ.toFiniteMeasure : Measure X) univ).toReal
  zero := ⟨0⟩
  scale r μ := ⟨(r ^ 2).toNNReal • μ.toFiniteMeasure⟩
  scale_one μ := by simp
  dist_sq_zero := hkDistance_zero_right_sq
  dist_sq_le_mass_add := hkDistance_sq_le_mass_add
  scaling r s μ ν hr hs := by
    change hkDistance ⟨(r ^ 2).toNNReal • μ.toFiniteMeasure⟩ ⟨(s ^ 2).toNNReal • ν.toFiniteMeasure⟩ ^ 2 = _
    simpa only [scaleRadius, Real.toNNReal_pow hr, Real.toNNReal_pow hs,
      Real.coe_toNNReal r hr, Real.coe_toNNReal s hs, dist_eq_hkDistance] using
      hkDistance_sq_scaleRadius μ ν r.toNNReal s.toNNReal

end EVIPaper.HKMeasure

/-! codex. The angular metric on probabilities, its metric cone and normalized restriction. -/

namespace EVIPaper

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- Normalizing in the HK structure divides a finite measure by its mass. -/
theorem HKMeasure.normalise_toFiniteMeasure (μ : HKMeasure X) :
    (hkSpace.normalise μ).toFiniteMeasure = μ.toFiniteMeasure.mass⁻¹ • μ.toFiniteMeasure := by
  change ((1 / Real.sqrt ((μ.toFiniteMeasure : Measure X) univ).toReal) ^ 2).toNNReal • _ = _
  rw [div_pow, one_pow, Real.sq_sqrt ENNReal.toReal_nonneg, one_div, Real.toNNReal_inv]
  change ((μ.toFiniteMeasure.mass : ℝ).toNNReal)⁻¹ • _ = _
  simp

namespace SHKMeasure

/-- The angular metric on actual probabilities, pulled back from the mass-one sphere. -/
noncomputable instance instMetricSpace : MetricSpace (SHKMeasure X) :=
  MetricSpace.induced equivMassOne equivMassOne.injective
    (HKMeasure.hkSpace (X := X)).instMetricSpaceUnitSphere

/-- The canonical SHK distance on probabilities is the arccosine of the HK chord expression. -/
theorem dist_eq_arccos (μ ν : SHKMeasure X) :
    dist μ ν = Real.arccos (1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2) := rfl

/-- The Section 2 sphere is realized by ordinary probability measures. -/
noncomputable def sphere : (HKMeasure.hkSpace (X := X)).Sphere (SHKMeasure X) where
  toM := toHKMeasure
  mass_toM ν := (equivMassOne ν).2
  surj μ h := ⟨equivMassOne.symm ⟨μ, h⟩, rfl⟩
  dist_eq := dist_eq_arccos

/-- Every finite measure on a nonempty base is a point of the metric cone over probabilities. -/
noncomputable def metricCone [Nonempty X] : Sec2.MetricCone (SHKMeasure X) (HKMeasure X) :=
  sphere.toMetricCone

/-- Radius r over a probability represents its scalar multiple by r². -/
@[simp] theorem metricCone_scale [Nonempty X] (r : ℝ) (ν : SHKMeasure X) :
    metricCone.scale r ν = ⟨(r ^ 2).toNNReal • ν.toHKMeasure.toFiniteMeasure⟩ := rfl

/-- The cone radius squared is the total mass of the finite measure. -/
theorem radius_sq [Nonempty X] (μ : HKMeasure X) :
    metricCone.radius μ ^ 2 = ((μ.toFiniteMeasure : Measure X) univ).toReal :=
  sphere.radius_sq μ

/-- The paper's normalization formula (2.9) with Mathlib's actual normalized probability. -/
theorem cos_dist_normalize [Nonempty X] (ν : SHKMeasure X) (μ : HKMeasure X)
    (hm : μ.toFiniteMeasure ≠ 0) :
    let M := ((μ.toFiniteMeasure : Measure X) univ).toReal
    Real.cos (dist ν ⟨μ.toFiniteMeasure.normalize⟩) =
      (1 + M - hkDistance ν.toHKMeasure μ ^ 2) / (2 * Real.sqrt M) := by
  have hpos : 0 < HKMeasure.hkSpace.mass μ := by
    change 0 < (μ.toFiniteMeasure.mass : ℝ)
    exact_mod_cast pos_iff_ne_zero.mpr (μ.toFiniteMeasure.mass_nonzero_iff.mpr hm)
  apply sphere.prelim_normalise _ _ hpos
  exact HKMeasure.equiv.injective
    ((μ.toFiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero hm).trans
      μ.normalise_toFiniteMeasure.symm)

end SHKMeasure

/-- Along any given HK geodesic the total mass obeys the quadratic identity (2.6).
On an empty base all three measures are zero. -/
theorem Sec2.prelim_eq_mass_measures {γ : ℝ → HKMeasure X} (hγ : IsGeodesic γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (((γ t).toFiniteMeasure : Measure X) univ).toReal =
      (1 - t) * (((γ 0).toFiniteMeasure : Measure X) univ).toReal +
      t * (((γ 1).toFiniteMeasure : Measure X) univ).toReal -
      t * (1 - t) * hkDistance (γ 0) (γ 1) ^ 2 := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    let _ := h
    have hz (μ : HKMeasure X) : μ = ⟨0⟩ :=
      HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))
    simp [hz (γ t), hz (γ 0), hz (γ 1), hkDistance_self]
  | inr h =>
    exact SHKMeasure.sphere.prelim_eq_mass hγ ht

/-- The SHK truncation estimate `prelim:eq-truncSHK` for any measurable set
of positive retained mass. -/
theorem Sec2.prelim_eq_truncSHK (ν : SHKMeasure X) {s : Set X} (hs : MeasurableSet s)
    (htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1) :
    let ε := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
    dist ν (ν.normalizedRestrict hs htail) ≤ Real.arcsin (Real.sqrt ε) ∧
      Real.arcsin (Real.sqrt ε) ≤ Real.pi / 2 * Real.sqrt ε := by
  let μ : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict s⟩
  apply SHKMeasure.sphere.prelim_eq_truncSHK ν _ (μ := μ)
  · simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 htail
  · change (((ν.toProbabilityMeasure : Measure X).restrict s) univ).toReal = _
    rw [Measure.restrict_apply_univ, prob_compl_eq_one_sub hs,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  · exact hkDistance_restrict_sq_le ν.toHKMeasure hs
  · exact HKMeasure.equiv.injective
      ((ν.normalizedRestrict_toFiniteMeasure hs htail).trans μ.normalise_toFiniteMeasure.symm)

/-! codex. The forward narrow-continuity implications for the concrete metric spaces. -/

open Filter
open scoped Topology

/-- HK convergence of finite measures implies narrow convergence. -/
theorem HKMeasure.continuous_toFiniteMeasure :
    Continuous (HKMeasure.toFiniteMeasure (X := X)) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero
    (μs := id) (tendsto_iff_dist_tendsto_zero.mp (tendsto_id (x := 𝓝 μ)))

/-- The HK metric topology contains every narrowly open set of finite measures. -/
theorem HKMeasure.metricTopology_le_narrowTopology :
    (inferInstance : TopologicalSpace (HKMeasure X)) ≤ HKMeasure.narrowTopology :=
  continuous_iff_le_induced.mp continuous_toFiniteMeasure

/-- The HK chord distance between probabilities is bounded by their angular SHK distance. -/
theorem SHKMeasure.lipschitzWith_toHKMeasure :
    LipschitzWith 1 (SHKMeasure.toHKMeasure (X := X)) :=
  LipschitzWith.mk_one sphere.dist_toM_le

/-- SHK convergence of probabilities implies narrow convergence. -/
theorem SHKMeasure.continuous_toProbabilityMeasure :
    Continuous (SHKMeasure.toProbabilityMeasure (X := X)) := by
  apply continuous_iff_continuousAt.mpr
  intro ν
  apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds (𝓝 ν)).mpr
  exact (HKMeasure.continuous_toFiniteMeasure.comp lipschitzWith_toHKMeasure.continuous).tendsto ν

/-- The SHK metric topology contains every narrowly open set of probabilities. -/
theorem SHKMeasure.metricTopology_le_narrowTopology :
    (inferInstance : TopologicalSpace (SHKMeasure X)) ≤ SHKMeasure.narrowTopology :=
  continuous_iff_le_induced.mp continuous_toProbabilityMeasure

/-! codex. Narrow topology, separability, and compactness of probabilities. -/

open TopologicalSpace

/-- The metric carrier of HK is homeomorphic to finite measures with the narrow topology. -/
noncomputable def HKMeasure.narrowHomeomorph : HKMeasure X ≃ₜ FiniteMeasure X where
  toEquiv := equiv
  continuous_toFun := continuous_toFiniteMeasure
  continuous_invFun := continuous_iff_continuousAt.mpr fun μ ↦
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_hkDistance_of_tendsto_toFiniteMeasure
      (μ := μ) tendsto_id)

/-- The installed HK metric induces exactly the named narrow topology. -/
theorem HKMeasure.metricTopology_eq_narrowTopology :
    (inferInstance : TopologicalSpace (HKMeasure X)) = HKMeasure.narrowTopology :=
  narrowHomeomorph.isInducing.eq_induced

/-- The angular SHK metric on probabilities induces narrow convergence. -/
noncomputable def SHKMeasure.narrowHomeomorph : SHKMeasure X ≃ₜ ProbabilityMeasure X where
  toEquiv := equiv
  continuous_toFun := continuous_toProbabilityMeasure
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro μ
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := tendsto_hkDistance_of_tendsto_toFiniteMeasure
      ((ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.tendsto μ)
    have h' := h.const_mul (Real.pi / (2 * Real.sqrt 2))
    rw [mul_zero] at h'
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun ν ↦ sphere.dist_le_mul_dist_toM ⟨ν⟩ ⟨μ⟩) h'

/-- The installed SHK metric induces exactly the named narrow topology. -/
theorem SHKMeasure.metricTopology_eq_narrowTopology :
    (inferInstance : TopologicalSpace (SHKMeasure X)) = SHKMeasure.narrowTopology :=
  narrowHomeomorph.isInducing.eq_induced

/-- Finite atomic approximations on countably many fixed centers give separability of HK. -/
instance HKMeasure.instSeparableSpace : SeparableSpace (HKMeasure X) := by
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    have : Subsingleton (HKMeasure X) :=
      ⟨fun μ ν ↦ equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))⟩
    infer_instance
  | inr hnonempty =>
    obtain ⟨xs, hdense⟩ := exists_dense_seq X
    have hs (N : ℕ) : Continuous (fun w : ℕ → ℝ≥0 ↦
        (⟨weightedAtoms (Finset.range N) xs w⟩ : HKMeasure X)) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact tendsto_hkDistance_weightedAtoms _ _ (fun j _ ↦ (continuous_apply j).tendsto w)
    have hsep := (IsSeparable.iUnion (fun N ↦ isSeparable_range (hs N))).closure
    rw [(dense_weightedAtoms_range xs hdense).closure_eq] at hsep
    exact isSeparable_univ_iff.mp hsep

/-- The SHK probability sphere is a separable metric space. -/
instance SHKMeasure.instSeparableSpace : SeparableSpace (SHKMeasure X) := by
  have : SecondCountableTopology (FiniteMeasure X) :=
    (HKMeasure.narrowHomeomorph (X := X)).symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (ProbabilityMeasure X) :=
    (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isInducing.secondCountableTopology
  have : SecondCountableTopology (SHKMeasure X) :=
    (SHKMeasure.narrowHomeomorph (X := X)).isInducing.secondCountableTopology
  infer_instance

/-- On a compact base, the SHK space of probabilities is compact. -/
instance SHKMeasure.instCompactSpace [CompactSpace X] : CompactSpace (SHKMeasure X) :=
  narrowHomeomorph.symm.compactSpace

/-! codex. Completeness of the probability sphere with its angular metric. -/

/-- The HK chord and SHK angular distances give the same uniform structure on probabilities. -/
theorem SHKMeasure.isUniformEmbedding_toHKMeasure :
    IsUniformEmbedding (SHKMeasure.toHKMeasure (X := X)) := by
  let C : ℝ≥0 := ⟨Real.pi / (2 * Real.sqrt 2), by positivity⟩
  have h : AntilipschitzWith C (SHKMeasure.toHKMeasure (X := X)) :=
    AntilipschitzWith.of_le_mul_dist (fun μ ν ↦ sphere.dist_le_mul_dist_toM μ ν)
  exact h.isUniformEmbedding lipschitzWith_toHKMeasure.uniformContinuous

/-- The unit-mass condition gives a closed image in the HK metric. -/
theorem SHKMeasure.isClosed_range_toHKMeasure :
    IsClosed (range (SHKMeasure.toHKMeasure (X := X))) := by
  have hr : range (SHKMeasure.toHKMeasure (X := X)) =
      {μ : HKMeasure X | μ.toFiniteMeasure.mass = 1} := by
    ext μ
    constructor
    · rintro ⟨ν, rfl⟩
      exact ν.toProbabilityMeasure.mass_toFiniteMeasure
    · intro hm
      obtain ⟨ν, hν⟩ := (show μ.toFiniteMeasure ∈ range ProbabilityMeasure.toFiniteMeasure by
        rwa [ProbabilityMeasure.range_toFiniteMeasure])
      exact ⟨⟨ν⟩, HKMeasure.equiv.injective hν⟩
  rw [hr]
  exact isClosed_eq (FiniteMeasure.continuous_mass.comp HKMeasure.continuous_toFiniteMeasure)
    continuous_const

/-- The angular SHK metric is complete on every complete second-countable Borel metric base. -/
instance SHKMeasure.instCompleteSpace : CompleteSpace (SHKMeasure X) :=
  isUniformEmbedding_toHKMeasure.isUniformInducing.completeSpace isClosed_range_toHKMeasure.isComplete

/-! codex. The distance and closed-image clauses for restriction to a subdomain. -/

/-- The distance clause of the subdomain lemma for the HK metrics on finite measures. -/
theorem HKMeasure.isometry_extend {s : Set X} [CompleteSpace s] (hs : MeasurableSet s) :
    Isometry (HKMeasure.extend (s := s)) :=
  Isometry.of_dist_eq fun μ ν ↦ hkDistance_extend hs μ ν

/-- The distance clause of the subdomain lemma for the angular metrics on probabilities. -/
theorem SHKMeasure.isometry_extend {s : Set X} [CompleteSpace s] (hs : MeasurableSet s) :
    Isometry (SHKMeasure.extend (s := s)) :=
  Isometry.of_dist_eq fun μ ν ↦ shkAngle_extend hs μ ν

/-- The two distance identities of the paper's subdomain lemma, including empty subdomains. -/
theorem Sec2.prelim_normalise_subdomain_dist {s : Set X} [hs : IsClosed s]
    (μ₀ μ₁ : HKMeasure s) (ν₀ ν₁ : SHKMeasure s) :
    dist μ₀.extend μ₁.extend = dist μ₀ μ₁ ∧ dist ν₀.extend ν₁.extend = dist ν₀ ν₁ :=
  ⟨(HKMeasure.isometry_extend hs.measurableSet).dist_eq μ₀ μ₁,
    (SHKMeasure.isometry_extend hs.measurableSet).dist_eq ν₀ ν₁⟩

/-- A closed subdomain gives a closed isometric copy of its finite measures in ambient HK. -/
theorem HKMeasure.isClosedEmbedding_extend {s : Set X} [hs : IsClosed s] :
    Topology.IsClosedEmbedding (HKMeasure.extend (s := s)) := by
  refine ⟨(isometry_extend hs.measurableSet).isEmbedding, ?_⟩
  rw [range_extend hs.measurableSet]
  exact (FiniteMeasureOps.isClosed_concentrated hs).preimage continuous_toFiniteMeasure

/-- A closed subdomain gives a closed isometric copy of its probabilities in ambient SHK. -/
theorem SHKMeasure.isClosedEmbedding_extend {s : Set X} [hs : IsClosed s] :
    Topology.IsClosedEmbedding (SHKMeasure.extend (s := s)) := by
  refine ⟨(isometry_extend hs.measurableSet).isEmbedding, ?_⟩
  rw [range_extend hs.measurableSet]
  exact (FiniteMeasureOps.isClosed_concentrated hs).preimage
    (HKMeasure.continuous_toFiniteMeasure.comp lipschitzWith_toHKMeasure.continuous)

namespace Sec2

variable {E : ℝ → ℝ} (hE : IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
  {s : Set X} [hs : IsClosed s]

/-- The intrinsic HK EVI for the relaxed energy is precisely the ambient EVI observed
by finite-energy measures that assign zero mass to the complement. -/
theorem prelim_normalise_hk_evi (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤)
    (lam : ℝ) (u : ℝ → HKMeasure s) :
    let φ := fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ (hneg μ)
    let ψ := fun μ : HKMeasure s ↦ subdomainRelaxedEnergy reference hE hs.measurableSet μ (hneg μ.extend)
    IsEVISolution ψ lam u ↔ IsEVISolutionOn φ lam
      ({μ : HKMeasure X | (μ.toFiniteMeasure : Measure X) sᶜ = 0} ∩ dom φ) (HKMeasure.extend ∘ u) := by
  intro φ ψ
  have he : ψ = φ ∘ HKMeasure.extend := funext fun μ ↦
    subdomainRelaxedEnergy_eq reference hE hs.measurableSet μ (hneg μ.extend)
  rw [he, ← HKMeasure.range_extend hs.measurableSet]
  exact isEVISolution_isometry_iff (HKMeasure.isometry_extend hs.measurableSet) φ lam u

/-- The same EVI equivalence for the SHK metric needs the negative-part guard only on
probabilities. Ambient observers are finite-energy probabilities carried by the subdomain. -/
theorem prelim_normalise_shk_evi
    (hneg : ∀ ν : SHKMeasure X, energyNegative E reference ν.toHKMeasure ≠ ⊤)
    (lam : ℝ) (u : ℝ → SHKMeasure s) :
    let φ := fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure (hneg ν)
    let ψ := fun ν : SHKMeasure s ↦
      subdomainRelaxedEnergy reference hE hs.measurableSet ν.toHKMeasure (hneg ν.extend)
    IsEVISolution ψ lam u ↔ IsEVISolutionOn φ lam
      ({ν : SHKMeasure X | (ν.toProbabilityMeasure : Measure X) sᶜ = 0} ∩ dom φ) (SHKMeasure.extend ∘ u) := by
  intro φ ψ
  have he : ψ = φ ∘ SHKMeasure.extend := funext fun ν ↦
    subdomainRelaxedEnergy_eq reference hE hs.measurableSet ν.toHKMeasure (hneg ν.extend)
  rw [he, ← SHKMeasure.range_extend hs.measurableSet]
  exact isEVISolution_isometry_iff (SHKMeasure.isometry_extend hs.measurableSet) φ lam u

end Sec2
end EVIPaper

/-! Lower semicontinuity of the relaxed energy. Proofs by claude, integrated by codex. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction BigOperators

namespace EVIPaper.LSC

section FiniteReference

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]
variable (reference : Measure X) [IsFiniteMeasure reference]

/-- **P2.2 for the HK metric.** Finite reference measure, finite slope at zero. -/
theorem lowerSemicontinuous_relaxedEnergy_hk {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    LowerSemicontinuous fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference μ he) :=
  LowerSemicontinuous.comp (lowerSemicontinuous_relaxedEnergy_narrow reference hE he)
    HKMeasure.continuous_toFiniteMeasure

/-- **P2.2 for the SHK metric.** -/
theorem lowerSemicontinuous_relaxedEnergy_shk {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    LowerSemicontinuous fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference ν.toHKMeasure he) :=
  LowerSemicontinuous.comp (lowerSemicontinuous_relaxedEnergy_hk reference hE he)
    SHKMeasure.lipschitzWith_toHKMeasure.continuous


/-- **P2.2 for the HK metric**, finite reference measure, arbitrary energy density. -/
theorem lowerSemicontinuous_relaxedEnergy_hk_finite {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) :
    LowerSemicontinuous fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ) :=
  LowerSemicontinuous.comp (lowerSemicontinuous_relaxedEnergy_narrow_finite reference hE)
    HKMeasure.continuous_toFiniteMeasure

/-- **P2.2 for the SHK metric**, finite reference measure, arbitrary energy density. -/
theorem lowerSemicontinuous_relaxedEnergy_shk_finite {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) :
    LowerSemicontinuous fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference ν.toHKMeasure) :=
  LowerSemicontinuous.comp (lowerSemicontinuous_relaxedEnergy_hk_finite reference hE)
    SHKMeasure.lipschitzWith_toHKMeasure.continuous

end FiniteReference

section BallFiniteReference

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]
variable (reference : Measure X) [SigmaFinite reference]

/-- **P2.2 for HK and SHK**, reference measure finite on closed balls, finite slope at zero. -/
theorem lowerSemicontinuous_relaxedEnergy_hk_shk_ball
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {e : ℝ} (he : (e : EReal) ≤ Sec2.slopeZero E) :
    LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference μ he)) ∧
    LowerSemicontinuous (fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference ν.toHKMeasure he)) := by
  have h1 : LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_le_slopeZero E hE.map_zero reference μ he)) :=
    LowerSemicontinuous.comp
      (lowerSemicontinuous_relaxedEnergy_narrow_ball reference hball hE he)
      HKMeasure.continuous_toFiniteMeasure
  exact ⟨h1, LowerSemicontinuous.comp h1 SHKMeasure.lipschitzWith_toHKMeasure.continuous⟩

/-- HK and SHK lower semicontinuity with the manuscript's initial-slope hypothesis. -/
theorem lowerSemicontinuous_relaxedEnergy_hk_shk_of_slopeZero_ne_bot
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (h₀ : Sec2.slopeZero E ≠ ⊥) :
    LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference μ h₀)) ∧
    LowerSemicontinuous (fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference ν.toHKMeasure h₀)) :=
  lowerSemicontinuous_relaxedEnergy_hk_shk_ball reference hball hE (EReal.coe_toReal_le h₀)

end BallFiniteReference

end EVIPaper.LSC
