/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETLiftSplit

/-! codex. Endpoint, non-unit density and right-angle checks for the prescribed
target restrictions of the completed inverse-density lift. -/

namespace LETLiftSplitChecks

open EVIPaper EVIPaper.LogEntropyTransport EVIPaper.FiniteMeasureOps MeasureTheory Set
open scoped ENNReal NNReal

/-- Even when every base target is selected, the source-only apex leg stays in
the complement. Its source is exactly the portion unused by the ordinary plan. -/
theorem full_target {X : Type*} [MeasurableSpace X] {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν) :
    let α := conePlanOfOrdinary μ ν γ.1
    let A := activeSet (γ.1 : Measure (X × X)).fst μ
    homogeneousMarginalAt 0 (α.restrict (ConePair.targetOver univ)) = (μ : Measure X).restrict A ∧
      homogeneousMarginalAt 0 (α.restrict (ConePair.targetOver univ)ᶜ) = (μ : Measure X).restrict Aᶜ := by
  let A := activeSet (γ.1 : Measure (X × X)).fst μ
  have hs : selectedSource μ γ.1 univ = (μ : Measure X).restrict A := by
    have h := restrictedSource_withDensity_inverseWeight μ γ.1 univ γ.2.1
    simp only [restrictedSource, preimage_univ, Measure.restrict_univ] at h
    exact h.symm.trans (withDensity_inverseWeight γ.2.1)
  obtain ⟨hp, hc⟩ := conePlanOfOrdinary_splitTarget γ MeasurableSet.univ
  refine ⟨hp.1.trans hs, hc.1.trans ?_⟩
  change (μ : Measure X) - selectedSource μ γ.1 univ = (μ : Measure X).restrict Aᶜ
  rw [hs]
  calc
    _ = ((μ : Measure X).restrict Aᶜ + (μ : Measure X).restrict A) - (μ : Measure X).restrict A :=
      congrArg (· - (μ : Measure X).restrict A)
        (Measure.restrict_compl_add_restrict (μ := (μ : Measure X)) (measurableSet_activeSet _ _)).symm
    _ = _ := by simp

/-- With no ordinary transport, all the selected target is created and the
whole source is assigned to the complement, for any measurable target cut. -/
theorem zero_plan {X : Type*} [MeasurableSpace X] (μ ν : FiniteMeasure X) {F : Set X}
    (hF : MeasurableSet F) :
    let α := conePlanOfOrdinary μ ν 0
    AdmissiblePlan ⟨0⟩ ⟨ν.restrict F⟩ (α.restrict (ConePair.targetOver F)) ∧
      AdmissiblePlan ⟨μ⟩ ⟨ν.restrict Fᶜ⟩ (α.restrict (ConePair.targetOver F)ᶜ) := by
  let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
  have hs : selectedFiniteSource μ γ.1 F γ.2.1 = 0 := by
    apply FiniteMeasure.toMeasure_injective
    change selectedSource μ 0 F = 0
    rw [← restrictedSource_withDensity_inverseWeight μ 0 F (by simp)]
    simp [restrictedSource]
  have hc : remainingSource μ γ.1 F = μ := by
    simpa only [hs, add_zero] using remaining_add_selected μ γ.1 F γ.2.1
  simpa only [hs, hc] using conePlanOfOrdinary_splitTarget γ hF

/-- For source endpoint twice the first marginal, every selected unit of ordinary
transport carries two homogeneous source units. The target endpoint is arbitrary. -/
theorem doubled_source {X : Type*} [MeasurableSpace X] (γ : FiniteMeasure (X × X))
    (ν : FiniteMeasure X) {F : Set X} (hF : MeasurableSet F) :
    let m := FinitePlan.first γ
    homogeneousMarginalAt 0 ((conePlanOfOrdinary (m + m) ν γ).restrict (ConePair.targetOver F)) =
      restrictedSource γ F + restrictedSource γ F := by
  intro m
  have hm : (m : Measure X) = (γ : Measure (X × X)).fst := rfl
  have hμ : ((m + m : FiniteMeasure X) : Measure X) = (2 : ℝ≥0) • (m : Measure X) := by
    rw [FiniteMeasure.toMeasure_add, two_smul]
  have hac : (γ : Measure (X × X)).fst ≪ ((m + m : FiniteMeasure X) : Measure X) := by
    rw [← hm, FiniteMeasure.toMeasure_add]
    exact (Measure.le_add_right le_rfl).absolutelyContinuous
  rw [source_restrict_conePlanOfOrdinary _ _ _ hF hac, ← restrictedSource_withDensity_inverseWeight _ _ _ hac]
  have hcut : restrictedSource γ F ≪ (m : Measure X) := (restrictedSource_le γ F).absolutelyContinuous
  have hweight : (fun x ↦ ENNReal.ofReal (inverseWeight (γ : Measure (X × X)).fst
      (m + m : FiniteMeasure X) x)) =ᵐ[restrictedSource γ F] (fun _ ↦ (2 : ℝ≥0∞)) := by
    rw [← hm, hμ]
    filter_upwards [hcut.ae_le (Measure.rnDeriv_smul_right (m : Measure X) m (by norm_num : (2 : ℝ≥0) ≠ 0)),
      hcut.ae_le (Measure.rnDeriv_self (m : Measure X))] with x hx hself
    rw [inverseWeight, hx, Pi.smul_apply, hself]
    norm_num [ENNReal.smul_def]
  rw [withDensity_congr_ae hweight, withDensity_const, two_smul]

/-- At distance exactly π/2 the lifted ordinary optimizer splits into a creation
of cost one and a destruction of cost one. -/
theorem right_angle :
    let y := Real.pi / 2
    let μ := pointMass (0 : ℝ)
    let ν := pointMass y
    let α := conePlanOfOrdinary μ ν 0
    conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩ ∧
      conePlanCost (α.restrict (ConePair.targetOver {y})) = 1 ∧
      conePlanCost (α.restrict (ConePair.targetOver {y})ᶜ) = 1 := by
  intro y μ ν α
  let F : Set ℝ := {y}
  have hF : MeasurableSet F := measurableSet_singleton _
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ z ∈ F, Real.pi / 2 ≤ dist x z := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = y)
    simp [y, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
  have hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1 := fun π ↦
    (minimizes_iff_eq_zero_of_separated hF hsep μ ν (by simp [μ, pointMass])
      (by simp [ν, pointMass, F]) 0).mpr rfl π.1
  have hν : ν.restrict F = ν := FiniteMeasure.toMeasure_injective (by
    change (Measure.dirac y).restrict {y} = Measure.dirac y
    simp)
  have hν' : ν.restrict Fᶜ = 0 := FiniteMeasure.toMeasure_injective (by
    change (Measure.dirac y).restrict {y}ᶜ = 0
    simp)
  obtain ⟨hp, hc⟩ := zero_plan μ ν hF
  rw [hν] at hp
  rw [hν'] at hc
  exact ⟨conePlanOfOrdinary_optimal_of_minimizes γ hmin,
    hp.cost_zero_left.trans (by simp [ν, pointMass]),
    hc.cost_zero_right.trans (by simp [μ, pointMass])⟩

#print axioms full_target
#print axioms zero_plan
#print axioms doubled_source
#print axioms right_angle

end LETLiftSplitChecks
