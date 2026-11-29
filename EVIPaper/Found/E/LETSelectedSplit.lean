module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETFarTarget
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! codex. Splitting ordinary logarithmic entropy–transport at the endpoints
prescribed by the Radon–Nikodym derivative in Lemma 2.22. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The finite source μ₀″ assigned to the part of the plan ending in F. -/
noncomputable def selectedFiniteSource (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    (F : Set X) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) : FiniteMeasure X :=
  ⟨selectedSource μ γ F, isFiniteMeasure_of_le _ (selectedSource_le μ γ F h)⟩

/-- The remaining source μ₀′, including source mass unused by the plan. -/
noncomputable def remainingSource (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    (F : Set X) : FiniteMeasure X :=
  ⟨(μ : Measure X) - selectedSource μ γ F, inferInstance⟩

theorem remaining_add_selected (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (F : Set X)
    (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    remainingSource μ γ F + selectedFiniteSource μ γ F h = μ := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.sub_add_cancel_of_le (ν := (selectedFiniteSource μ γ F h : Measure X))
    (selectedSource_le μ γ F h)

private theorem restrictedSource_compl_add (γ : FiniteMeasure (X × X)) {F : Set X}
    (hF : MeasurableSet F) :
    restrictedSource γ Fᶜ + restrictedSource γ F = (γ : Measure (X × X)).fst :=
  Measure.fst_add.symm.trans (congrArg Measure.fst
    (Measure.restrict_compl_add_restrict (μ := (γ : Measure (X × X))) (measurable_snd hF)))

/-- The selected fraction α lies in [0,1] almost everywhere for the source endpoint. -/
theorem selectedDensity_le_one (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (F : Set X)
    (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) : ∀ᵐ x ∂(μ : Measure X), selectedDensity μ γ F x ≤ 1 := by
  have : IsFiniteMeasure (selectedSource μ γ F) := (selectedFiniteSource μ γ F h).property
  have hbound := Measure.rnDeriv_le_one_of_le (selectedSource_le μ γ F h)
  have he := Measure.rnDeriv_withDensity (μ : Measure X) (measurable_selectedDensity μ γ F)
  filter_upwards [hbound, he] with x hx heq using heq ▸ hx

/-- On the remaining source the restricted marginal has the original density σ₀. -/
theorem remainingSource_withDensity_marginal (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {F : Set X} (hF : MeasurableSet F) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    (remainingSource μ γ F : Measure X).withDensity ((γ : Measure (X × X)).fst.rnDeriv μ) =
      restrictedSource γ Fᶜ := by
  have : IsFiniteMeasure (restrictedSource γ F) :=
    isFiniteMeasure_of_le _ (restrictedSource_le γ F)
  have hsum := congrArg (fun p : FiniteMeasure X ↦ (p : Measure X)) (remaining_add_selected μ γ F h)
  change (remainingSource μ γ F : Measure X) + selectedSource μ γ F = (μ : Measure X) at hsum
  apply (Measure.add_left_inj (restrictedSource γ F) _ _).mp
  rw [restrictedSource_compl_add γ hF, ← selectedSource_withDensity_marginal μ γ F h,
    ← withDensity_add_measure, hsum, Measure.withDensity_rnDeriv_eq _ _ h]

private theorem klDiv_of_density {m μ : Measure X} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hm : μ.withDensity f = m) :
    klDiv m μ = ∫⁻ x, ENNReal.ofReal (klFun (f x).toReal) ∂μ := by
  have hac : m ≪ μ := hm ▸ withDensity_absolutelyContinuous μ f
  have hd := Measure.rnDeriv_withDensity μ hf
  rw [hm] at hd
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  apply lintegral_congr_ae
  filter_upwards [hd] with x hx using by rw [hx]

/-- Exact additivity of unnormalized entropy for two pairs with a common density,
including infinite entropy and overlapping reference measures. -/
theorem klDiv_add_of_shared_density {m₁ m₂ μ₁ μ₂ : Measure X}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : X → ℝ≥0∞} (hf : Measurable f) (h₁ : μ₁.withDensity f = m₁)
    (h₂ : μ₂.withDensity f = m₂) :
    klDiv (m₁ + m₂) (μ₁ + μ₂) = klDiv m₁ μ₁ + klDiv m₂ μ₂ := by
  have hsum : (μ₁ + μ₂).withDensity f = m₁ + m₂ := by rw [withDensity_add_measure, h₁, h₂]
  rw [klDiv_of_density hf hsum, klDiv_of_density hf h₁, klDiv_of_density hf h₂, lintegral_add_measure]

/-- The first marginal entropy splits even if both copies of the source charge
the same points. The source endpoint used for Fᶜ is μ₀ − μ₀″. -/
theorem klDiv_split_selected (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {F : Set X} (hF : MeasurableSet F) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    klDiv (γ : Measure (X × X)).fst μ =
      klDiv (restrictedSource γ Fᶜ) (remainingSource μ γ F) +
        klDiv (restrictedSource γ F) (selectedFiniteSource μ γ F h) := by
  have : IsFiniteMeasure (restrictedSource γ F) := isFiniteMeasure_of_le _ (restrictedSource_le γ F)
  have : IsFiniteMeasure (restrictedSource γ Fᶜ) := isFiniteMeasure_of_le _ (restrictedSource_le γ Fᶜ)
  have he := klDiv_add_of_shared_density (Measure.measurable_rnDeriv (γ : Measure (X × X)).fst μ)
    (remainingSource_withDensity_marginal μ γ hF h)
    (μ₂ := (selectedFiniteSource μ γ F h : Measure X)) (selectedSource_withDensity_marginal μ γ F h)
  rwa [restrictedSource_compl_add γ hF, ← FiniteMeasure.toMeasure_add, remaining_add_selected] at he

private theorem split_targetMarginal (γ : FiniteMeasure (X × X)) {F : Set X} (hF : MeasurableSet F) :
    ((γ : Measure (X × X)).restrict (Prod.snd ⁻¹' F)).snd = (γ : Measure (X × X)).snd.restrict F :=
  (Measure.restrict_map measurable_snd hF).symm

/-- The target marginal on either side of a measurable partition keeps its original density σ₁. -/
theorem restrict_target_withDensity_marginal (ν : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {F : Set X} (hF : MeasurableSet F) (h : (γ : Measure (X × X)).snd ≪ (ν : Measure X)) :
    ((ν : Measure X).restrict F).withDensity ((γ : Measure (X × X)).snd.rnDeriv ν) =
      (γ.restrict (Prod.snd ⁻¹' F) : Measure (X × X)).snd := by
  rw [← restrict_withDensity hF, Measure.withDensity_rnDeriv_eq _ _ h,
    FiniteMeasure.restrict_measure_eq, split_targetMarginal γ hF]

/-- Exact ordinary LET splitting for the prescribed pieces of (2.36).
Absolute continuity of the first marginal suffices, even if the objective is infinite. -/
theorem objective_split_selected [Dist X] (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    {F : Set X} (hF : MeasurableSet F) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    objective μ ν γ =
      objective (remainingSource μ γ F) (ν.restrict Fᶜ) (γ.restrict (Prod.snd ⁻¹' Fᶜ)) +
        objective (selectedFiniteSource μ γ F h) (ν.restrict F) (γ.restrict (Prod.snd ⁻¹' F)) := by
  have hs := klDiv_split_selected μ γ hF h
  have ht := klDiv_restrict_add_compl (γ : Measure (X × X)).snd (ν : Measure X) hF
  have hc := lintegral_add_compl (μ := (γ : Measure (X × X))) cost (measurable_snd hF)
  simp only [objective, FiniteMeasure.restrict_measure_eq, split_targetMarginal γ hF,
    split_targetMarginal γ hF.compl]
  rw [hs, ← ht, ← hc]
  simp only [restrictedSource, preimage_compl]
  ac_rfl

private theorem tagged_restrictions (p q : Measure X) :
    let L := (Sum.inl : X → X ⊕ X)
    let R := (Sum.inr : X → X ⊕ X)
    ((p.map L + q.map R).restrict (range L) = p.map L) ∧
      ((p.map L + q.map R).restrict (range L)ᶜ = q.map R) := by
  dsimp only
  have hll : (Sum.inl : X → X ⊕ X) ⁻¹' range Sum.inl = univ := by ext x; simp
  have hrl : (Sum.inr : X → X ⊕ X) ⁻¹' range Sum.inl = ∅ := by ext x; simp
  constructor
  · rw [Measure.restrict_add, Measure.restrict_map measurable_inl measurableSet_range_inl,
      Measure.restrict_map measurable_inr measurableSet_range_inl, hll, hrl]
    simp
  · rw [Measure.restrict_add, Measure.restrict_map measurable_inl measurableSet_range_inl.compl,
      Measure.restrict_map measurable_inr measurableSet_range_inl.compl, preimage_compl,
      preimage_compl, hll, hrl]
    simp

/-- Subadditivity of unnormalized entropy under simultaneous addition of both
measures. Forgetting the label on two disjoint copies is a measurable map. -/
theorem klDiv_add_le (m₁ m₂ μ₁ μ₂ : Measure X)
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    klDiv (m₁ + m₂) (μ₁ + μ₂) ≤ klDiv m₁ μ₁ + klDiv m₂ μ₂ := by
  let L := (Sum.inl : X → X ⊕ X)
  let R := (Sum.inr : X → X ⊕ X)
  let forget := (Sum.elim id id : X ⊕ X → X)
  have hf : Measurable forget := measurable_id.sumElim measurable_id
  have hmap (p q : Measure X) : (p.map L + q.map R).map forget = p + q := by
    rw [Measure.map_add _ _ hf, Measure.map_map hf measurable_inl, Measure.map_map hf measurable_inr]
    change p.map id + q.map id = p + q
    rw [Measure.map_id, Measure.map_id]
  have hsplit := klDiv_restrict_add_compl (m₁.map L + m₂.map R) (μ₁.map L + μ₂.map R)
    (measurableSet_range_inl (α := X) (β := X))
  obtain ⟨hmL, hmR⟩ := tagged_restrictions m₁ m₂
  obtain ⟨hμL, hμR⟩ := tagged_restrictions μ₁ μ₂
  rw [hmL, hmR, hμL, hμR] at hsplit
  calc
    _ = klDiv ((m₁.map L + m₂.map R).map forget) ((μ₁.map L + μ₂.map R).map forget) := by
      rw [hmap, hmap]
    _ ≤ _ := klDiv_map_le _ _ hf
    _ = _ := hsplit.symm
    _ ≤ _ := add_le_add (klDiv_map_le m₁ μ₁ measurable_inl) (klDiv_map_le m₂ μ₂ measurable_inr)

/-- Adding any two ordinary competitors gives a competitor for the sum of the
endpoints with at most their combined objective. -/
theorem objective_add_le [Dist X] (μ₁ μ₂ ν₁ ν₂ : FiniteMeasure X)
    (π₁ π₂ : FiniteMeasure (X × X)) :
    objective (μ₁ + μ₂) (ν₁ + ν₂) (π₁ + π₂) ≤ objective μ₁ ν₁ π₁ + objective μ₂ ν₂ π₂ := by
  simp only [objective, FiniteMeasure.toMeasure_add, Measure.fst_add, Measure.snd_add,
    lintegral_add_measure]
  calc
    _ ≤ _ := add_le_add (add_le_add
      (klDiv_add_le (π₁ : Measure (X × X)).fst (π₂ : Measure (X × X)).fst μ₁ μ₂)
      (klDiv_add_le (π₁ : Measure (X × X)).snd (π₂ : Measure (X × X)).snd ν₁ ν₂))
      (le_refl ((∫⁻ z, cost z ∂(π₁ : Measure (X × X))) + ∫⁻ z, cost z ∂(π₂ : Measure (X × X))))
    _ = _ := by ac_rfl

/-- Both restrictions of a minimizing plan minimize for the prescribed endpoints. -/
theorem minimizes_split_selected [Dist X] {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    {F : Set X} (hF : MeasurableSet F) (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) :
    let h := (marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)).1
    (∀ π, objective (remainingSource μ γ F) (ν.restrict Fᶜ) (γ.restrict (Prod.snd ⁻¹' Fᶜ)) ≤
      objective (remainingSource μ γ F) (ν.restrict Fᶜ) π) ∧
    (∀ π, objective (selectedFiniteSource μ γ F h) (ν.restrict F) (γ.restrict (Prod.snd ⁻¹' F)) ≤
      objective (selectedFiniteSource μ γ F h) (ν.restrict F) π) := by
  let hfin := objective_ne_top_of_minimizes hmin
  let h := (marginals_ac_of_objective_ne_top hfin).1
  let J₁ := objective (remainingSource μ γ F) (ν.restrict Fᶜ)
  let J₂ := objective (selectedFiniteSource μ γ F h) (ν.restrict F)
  let γ₁ := γ.restrict (Prod.snd ⁻¹' Fᶜ)
  let γ₂ := γ.restrict (Prod.snd ⁻¹' F)
  have he : objective μ ν γ = J₁ γ₁ + J₂ γ₂ := objective_split_selected μ ν γ hF h
  have hν : ν.restrict Fᶜ + ν.restrict F = ν := FiniteMeasure.toMeasure_injective
    (Measure.restrict_compl_add_restrict hF)
  have hcomp (π₁ π₂ : FiniteMeasure (X × X)) : J₁ γ₁ + J₂ γ₂ ≤ J₁ π₁ + J₂ π₂ := by
    have hbound := objective_add_le (remainingSource μ γ F) (selectedFiniteSource μ γ F h)
      (ν.restrict Fᶜ) (ν.restrict F) π₁ π₂
    rw [remaining_add_selected, hν] at hbound
    exact he.ge.trans ((hmin _).trans hbound)
  obtain ⟨h₁, h₂⟩ := ENNReal.add_ne_top.mp (he ▸ hfin)
  exact ⟨fun π ↦ (WithTop.add_le_add_iff_right h₂).mp (hcomp π γ₂),
    fun π ↦ (WithTop.add_le_add_iff_left h₁).mp (hcomp γ₁ π)⟩

/-- The ordinary LET minimum splits at the source allocation of any supplied minimizer. -/
theorem iInf_objective_split_of_minimizes [Dist X] {μ ν : FiniteMeasure X}
    {γ : FiniteMeasure (X × X)} {F : Set X} (hF : MeasurableSet F)
    (hmin : ∀ π, objective μ ν γ ≤ objective μ ν π) :
    let h := (marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)).1
    (⨅ π, objective μ ν π) =
      (⨅ π, objective (remainingSource μ γ F) (ν.restrict Fᶜ) π) +
        (⨅ π, objective (selectedFiniteSource μ γ F h) (ν.restrict F) π) := by
  have attained (J : FiniteMeasure (X × X) → ℝ≥0∞) {g : FiniteMeasure (X × X)} (hg : ∀ p, J g ≤ J p) :
      (⨅ p, J p) = J g := le_antisymm (iInf_le _ g) (le_iInf hg)
  obtain ⟨h₁, h₂⟩ := minimizes_split_selected hF hmin
  dsimp only
  rw [attained (objective μ ν) hmin,
    attained (objective (remainingSource μ γ F) (ν.restrict Fᶜ)) h₁,
    attained (objective (selectedFiniteSource μ γ F _) (ν.restrict F)) h₂]
  exact objective_split_selected _ _ _ hF _

/-- Equation (2.37) follows if the given ordinary plan realizes the full squared
HK distance and each restricted objective bounds its squared HK distance from above. -/
theorem hkDistance_sq_split_of_objective_bounds [Dist X] (μ ν : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) {F : Set X} (hF : MeasurableSet F)
    (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    let μ₁ := remainingSource μ γ F
    let μ₂ := selectedFiniteSource μ γ F h
    let ν₁ := ν.restrict Fᶜ
    let ν₂ := ν.restrict F
    objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) →
    ENNReal.ofReal (hkDistance ⟨μ₁⟩ ⟨ν₁⟩ ^ 2) ≤ objective μ₁ ν₁ (γ.restrict (Prod.snd ⁻¹' Fᶜ)) →
    ENNReal.ofReal (hkDistance ⟨μ₂⟩ ⟨ν₂⟩ ^ 2) ≤ objective μ₂ ν₂ (γ.restrict (Prod.snd ⁻¹' F)) →
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = hkDistance ⟨μ₁⟩ ⟨ν₁⟩ ^ 2 + hkDistance ⟨μ₂⟩ ⟨ν₂⟩ ^ 2 := by
  intro μ₁ μ₂ ν₁ ν₂ hval h₁ h₂
  have hμ : μ₁ + μ₂ = μ := remaining_add_selected μ γ F h
  have hν : ν₁ + ν₂ = ν := FiniteMeasure.toMeasure_injective (Measure.restrict_compl_add_restrict hF)
  apply le_antisymm
  · simpa only [hμ, hν] using hkDistance_sq_add_le (⟨μ₁⟩ : HKMeasure X) ⟨ν₁⟩ ⟨μ₂⟩ ⟨ν₂⟩
  · have hlow := add_le_add h₁ h₂
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← objective_split_selected μ ν γ hF h, hval] at hlow
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hlow

end EVIPaper.LogEntropyTransport
