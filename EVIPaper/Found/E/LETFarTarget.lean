module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETScaling

/-! codex. The ordinary logarithmic entropy–transport objective equals its value
after deleting a target set at distance at least π/2 from the source, plus the
deleted mass. This holds for every finite plan, including plans of infinite cost. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

private theorem klDiv_restrict_eq_setLIntegral (m ν : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure ν] (h : m ≪ ν) {F : Set X} (hF : MeasurableSet F) :
    klDiv (m.restrict F) (ν.restrict F) =
      ∫⁻ x in F, ENNReal.ofReal (klFun (m.rnDeriv ν x).toReal) ∂ν := by
  have hre : (ν.restrict F).withDensity (m.rnDeriv ν) = m.restrict F := by
    rw [← restrict_withDensity hF, Measure.withDensity_rnDeriv_eq _ _ h]
  have hd := Measure.rnDeriv_withDensity (ν.restrict F) (Measure.measurable_rnDeriv m ν)
  rw [hre] at hd
  rw [klDiv_eq_lintegral_klFun_of_ac (h.restrict F)]
  apply lintegral_congr_ae
  filter_upwards [hd] with x hx using by rw [hx]

/-- The unnormalized marginal entropy of two finite measures is additive over
a measurable partition, also when the entropy is infinite. -/
theorem klDiv_restrict_add_compl (m ν : Measure X) [IsFiniteMeasure m] [IsFiniteMeasure ν]
    {F : Set X} (hF : MeasurableSet F) :
    klDiv (m.restrict F) (ν.restrict F) + klDiv (m.restrict Fᶜ) (ν.restrict Fᶜ) = klDiv m ν := by
  by_cases h : m ≪ ν
  · rw [klDiv_restrict_eq_setLIntegral m ν h hF, klDiv_restrict_eq_setLIntegral m ν h hF.compl,
      lintegral_add_compl _ hF, klDiv_eq_lintegral_klFun_of_ac h]
  · rw [klDiv_of_not_ac h]
    by_cases hp : m.restrict F ≪ ν.restrict F
    · have hq : ¬ m.restrict Fᶜ ≪ ν.restrict Fᶜ := fun hq ↦ h (by
        simpa only [Measure.restrict_add_restrict_compl hF] using hp.add hq)
      rw [klDiv_of_not_ac hq, add_top]
    · rw [klDiv_of_not_ac hp, top_add]

/-- When the first measure gives a set mass zero, its entropy relative to the full
reference equals the entropy relative to the retained reference plus the deleted mass. -/
theorem klDiv_eq_restrict_compl_add (m ν : Measure X) [IsFiniteMeasure m] [IsFiniteMeasure ν]
    {F : Set X} (hF : MeasurableSet F) (hm : m F = 0) :
    klDiv m ν = klDiv m (ν.restrict Fᶜ) + ν F := by
  have hz : m.restrict F = 0 := Measure.restrict_eq_zero.mpr hm
  have hkeep := Measure.restrict_add_restrict_compl (μ := m) hF
  rw [hz, zero_add] at hkeep
  have h := (klDiv_restrict_add_compl m ν hF).symm
  simpa only [hz, hkeep, klDiv_zero_left, Measure.restrict_apply_univ, add_comm] using h

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {S F : Set X}

/-- A finite-objective ordinary plan sends no mass into a target set separated
from a set carrying the full source by at least π/2. -/
theorem snd_null_farTarget {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (hF : MeasurableSet F) (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y)
    (hμ : (μ : Measure X) Sᶜ = 0) (h : objective μ ν γ ≠ ⊤) :
    (γ : Measure (X × X)).snd F = 0 := by
  have hsrc : ∀ᵐ z ∂(γ : Measure (X × X)), z.1 ∈ S := ae_of_ae_map measurable_fst.aemeasurable
    ((marginals_ac_of_objective_ne_top h).1.ae_le (ae_iff.mpr hμ))
  rw [Measure.snd_apply hF, measure_eq_zero_iff_ae_notMem]
  filter_upwards [hsrc, ae_dist_lt_of_objective_ne_top h] with z hx hd
  exact fun hy ↦ hd.not_ge (hsep z.1 hx z.2 hy)

/-- Full and restricted LET objectives differ by the mass of the far target,
for each finite plan individually. -/
theorem objective_farTarget (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) {μ : FiniteMeasure X}
    (hμ : (μ : Measure X) Sᶜ = 0) (ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    objective μ ν γ = objective μ (ν.restrict Fᶜ) γ + (ν : Measure X) F := by
  by_cases hm : (γ : Measure (X × X)).snd F = 0
  · have he := klDiv_eq_restrict_compl_add (γ : Measure (X × X)).snd (ν : Measure X) hF hm
    simp only [objective, FiniteMeasure.restrict_measure_eq, he]
    ac_rfl
  · have hinf (τ : FiniteMeasure X) : objective μ τ γ = ⊤ := by
      by_contra h
      exact hm (snd_null_farTarget hF hsep hμ h)
    rw [hinf, hinf, top_add]

/-- The corollary's hypothesis in terms of the open π/2-neighborhood of the
deleted set. This formulation also applies to the empty set. -/
theorem objective_farTarget_of_thickening_null (hF : MeasurableSet F) {μ : FiniteMeasure X}
    (hμ : (μ : Measure X) (Metric.thickening (Real.pi / 2) F) = 0)
    (ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    objective μ ν γ = objective μ (ν.restrict Fᶜ) γ + (ν : Measure X) F := by
  apply objective_farTarget (S := (Metric.thickening (Real.pi / 2) F)ᶜ) hF _ _ ν γ
  · intro x hx y hy
    exact le_of_not_gt fun hd ↦ hx (Metric.mem_thickening_iff.mpr ⟨y, hy, hd⟩)
  · simpa only [compl_compl] using hμ

/-- The infimum changes by the mass removed, whether or not it is attained. -/
theorem iInf_objective_farTarget (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) {μ : FiniteMeasure X}
    (hμ : (μ : Measure X) Sᶜ = 0) (ν : FiniteMeasure X) :
    (⨅ γ, objective μ ν γ) = (⨅ γ, objective μ (ν.restrict Fᶜ) γ) + (ν : Measure X) F := by
  rw [ENNReal.iInf_add]
  exact iInf_congr fun γ ↦ objective_farTarget hF hsep hμ ν γ

/-- The same plans minimize before and after deleting a far target. -/
theorem minimizes_farTarget_iff (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) {μ : FiniteMeasure X}
    (hμ : (μ : Measure X) Sᶜ = 0) (ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    (∀ π, objective μ ν γ ≤ objective μ ν π) ↔
      ∀ π, objective μ (ν.restrict Fᶜ) γ ≤ objective μ (ν.restrict Fᶜ) π := by
  apply forall_congr'
  intro π
  rw [objective_farTarget hF hsep hμ ν γ, objective_farTarget hF hsep hμ ν π]
  exact WithTop.add_le_add_iff_right (measure_ne_top (ν : Measure X) F)

/-- A plan realizes the cone-defined squared distance for the full endpoints
exactly when it realizes the squared distance for the retained endpoints. -/
theorem objective_eq_hkDistance_sq_farTarget_iff (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (γ : FiniteMeasure (X × X)) :
    objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2) ↔
      objective μ.toFiniteMeasure (ν.toFiniteMeasure.restrict Fᶜ) γ =
        ENNReal.ofReal (hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2) := by
  rw [objective_farTarget hF hsep hμ, hkDistance_farTarget_sq hS hF hsep μ ν hμ,
    ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact WithTop.add_right_inj (measure_ne_top (ν.toFiniteMeasure : Measure X) F)

private theorem isLeast_range_iff_attained {A : Type*} (J : A → ℝ≥0∞) (v : ℝ≥0∞) :
    IsLeast (range J) v ↔ ∃ γ, J γ = v ∧ ∀ π, J γ ≤ J π := by
  constructor
  · rintro ⟨⟨γ, hγ⟩, hmin⟩
    exact ⟨γ, hγ, fun π ↦ hγ.trans_le (hmin (mem_range_self π))⟩
  · rintro ⟨γ, rfl, hmin⟩
    exact ⟨mem_range_self γ, fun _ ⟨π, hπ⟩ ↦ hπ ▸ hmin π⟩

/-- Attainment of the LET minimum at HK² transfers in both directions across
the deletion. No optimizer is assumed on either side of the equivalence. -/
theorem isLeast_hkDistance_sq_farTarget_iff (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) :
    IsLeast (range (objective μ.toFiniteMeasure ν.toFiniteMeasure))
        (ENNReal.ofReal (hkDistance μ ν ^ 2)) ↔
      IsLeast (range (objective μ.toFiniteMeasure (ν.toFiniteMeasure.restrict Fᶜ)))
        (ENNReal.ofReal (hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2)) := by
  rw [isLeast_range_iff_attained, isLeast_range_iff_attained]
  apply exists_congr
  intro γ
  exact and_congr (objective_eq_hkDistance_sq_farTarget_iff hS hF hsep μ ν hμ γ)
    (minimizes_farTarget_iff hF hsep hμ ν.toFiniteMeasure γ)

/-- Every nonzero ordinary plan has infinite objective for separated endpoints. -/
theorem objective_eq_top_of_separated (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : FiniteMeasure X)
    (hμ : (μ : Measure X) Sᶜ = 0) (hν : (ν : Measure X) Fᶜ = 0)
    {γ : FiniteMeasure (X × X)} (hγ : γ ≠ 0) : objective μ ν γ = ⊤ := by
  have hz : ν.restrict Fᶜ = 0 := FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr hν)
  rw [objective_farTarget hF hsep hμ ν γ, hz, objective_eq_top_of_zero_endpoint (Or.inr rfl) hγ,
    top_add]

/-- For separated endpoints the zero plan is the unique ordinary LET minimizer,
including at exactly the cutoff distance. -/
theorem minimizes_iff_eq_zero_of_separated (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : FiniteMeasure X)
    (hμ : (μ : Measure X) Sᶜ = 0) (hν : (ν : Measure X) Fᶜ = 0) (γ : FiniteMeasure (X × X)) :
    (∀ π, objective μ ν γ ≤ objective μ ν π) ↔ γ = 0 := by
  have hz : ν.restrict Fᶜ = 0 := FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr hν)
  rw [minimizes_farTarget_iff hF hsep hμ ν γ, hz]
  exact minimizes_iff_eq_zero_of_zero_endpoint (Or.inr rfl) γ

/-- For any two separated finite endpoints, ordinary LET attains the cone-defined HK². -/
theorem isLeast_hkDistance_sq_of_separated (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0) :
    IsLeast (range (objective μ.toFiniteMeasure ν.toFiniteMeasure))
      (ENNReal.ofReal (hkDistance μ ν ^ 2)) := by
  apply (isLeast_hkDistance_sq_farTarget_iff hS hF hsep μ ν hμ).mpr
  have hz : ν.toFiniteMeasure.restrict Fᶜ = 0 :=
    FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr hν)
  rw [hz, hkDistance_sq]
  exact isLeast_hkCostInf_of_zero_endpoint _ _ (Or.inr rfl)

end EVIPaper.LogEntropyTransport
