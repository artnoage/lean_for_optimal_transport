module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.LETOptimalResidual
public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.E.Separation

/-! Author: codex. Replacing a target cut of positive mass that is null for the source,
as used in the absolute-continuity assertion of Lemma 5.4. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- At fixed target mass, the point on the source ray is strictly closer than every other
target of that mass. -/
theorem hkDistance_sq_scaleRadius_lt_of_mass_eq (α β : HKMeasure X) (r : ℝ≥0)
    (hm : (α.scaleRadius r).toFiniteMeasure.mass = β.toFiniteMeasure.mass)
    (hne : α.scaleRadius r ≠ β) :
    hkDistance α (α.scaleRadius r) ^ 2 < hkDistance α β ^ 2 := by
  have hmass : ((β.toFiniteMeasure : Measure X) univ).toReal =
      (r : ℝ) ^ 2 * ((α.toFiniteMeasure : Measure X) univ).toReal := by
    change (β.toFiniteMeasure.mass : ℝ) = _
    rw [← hm]
    change (((α.scaleRadius r).toFiniteMeasure : Measure X) univ).toReal = _
    rw [HKMeasure.scaleRadius_mass, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_pow]
  have hpos := sq_pos_of_pos (lt_of_le_of_ne (hkDistance_nonneg (α.scaleRadius r) β)
    (Ne.symm (fun h ↦ hne ((hkDistance_eq_zero_iff _ _).mp h))))
  have hscale := hkDistance_sq_scaleRadius α β r 1
  have hray := hkDistance_sq_scaleRadius α α 1 r
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, hkDistance_self, zero_pow two_ne_zero,
    mul_zero, zero_add, one_mul, mul_one, one_pow] at hscale hray
  have hdiff : hkDistance (α.scaleRadius r) β ^ 2 =
      (r : ℝ) * (hkDistance α β ^ 2 - hkDistance α (α.scaleRadius r) ^ 2) := by
    rw [hscale, hray, hmass]
    ring
  rw [hdiff] at hpos
  exact sub_pos.mp (pos_of_mul_pos_right hpos r.coe_nonneg)

namespace LogEntropyTransport

variable [CompleteSpace X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
/-- A nonzero part of the target reached by an ordinary optimal plan has a nonzero
selected source. Only the target marginal needs to dominate the target. -/
theorem selectedFiniteSource_ne_zero_of_target_pos {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν) {B : Set X} (hB : MeasurableSet B)
    (hν : (ν : Measure X) ≪ γ.1.toMeasure.snd) (hn : (ν : Measure X) B ≠ 0) :
    selectedFiniteSource μ γ.1 B γ.2.1 ≠ 0 := by
  intro h
  have hzero : selectedSource μ γ.1 B = 0 :=
    congrArg (fun a : FiniteMeasure X ↦ a.toMeasure) h
  have hfirst := selectedSource_withDensity_marginal μ γ.1 B γ.2.1
  rw [hzero, withDensity_zero_left] at hfirst
  apply hn
  apply hν
  have htest := congrArg (fun a : Measure X ↦ a univ) hfirst.symm
  simpa [restrictedSource, Measure.fst_apply, Measure.snd_apply, hB] using htest

omit [CompleteSpace X] in
/-- For a given optimal plan, a positive selected source disjoint from the target cut supplies
a strictly closer equal-mass target by replacing the cut with a multiple of that source. -/
theorem exists_closer_of_selected_source_ne_zero {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    (hmin' : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {B : Set X} (hB : MeasurableSet B) (hμB : μ.toMeasure B = 0) (hνB : ν.toMeasure B ≠ 0)
    (hsel : selectedFiniteSource μ γ.1 B γ.2.1 ≠ 0) :
    ∃ η : FiniteMeasure X, η.mass = ν.mass ∧
      ν.toMeasure.restrict Bᶜ ≤ η.toMeasure ∧ hkDistance ⟨μ⟩ ⟨η⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  let α := selectedFiniteSource μ γ.1 B γ.2.1
  let β := ν.restrict B
  have hm : α.mass ≠ 0 := α.mass_nonzero_iff.mpr hsel
  let r := NNReal.sqrt (β.mass / α.mass)
  let replacement := (HKMeasure.mk α).scaleRadius r
  have hmass : replacement.toFiniteMeasure.mass = β.mass := by
    change (r ^ 2 • α) univ = β.mass
    rw [FiniteMeasure.smul_apply, smul_eq_mul, NNReal.sq_sqrt]
    exact div_mul_cancel₀ _ hm
  have hoff : (α : Measure X) B = 0 :=
    le_zero_iff.mp ((selectedSource_le μ γ.1 B γ.2.1 B).trans_eq hμB)
  have hne : replacement ≠ ⟨β⟩ := by
    intro heq
    have he := congrArg (fun a : HKMeasure X ↦ (a.toFiniteMeasure : Measure X) B) heq
    apply hνB
    simpa [replacement, β, HKMeasure.scaleRadius, Measure.smul_apply, hoff,
      FiniteMeasure.restrict_measure_eq, Measure.restrict_apply, hB] using he.symm
  have hstrict := hkDistance_sq_scaleRadius_lt_of_mass_eq ⟨α⟩ ⟨β⟩ r hmass hne
  let νrest := ν.restrict Bᶜ
  let η := νrest + replacement.toFiniteMeasure
  have hparts : νrest + β = ν := by
    rw [add_comm]
    exact FiniteMeasureOps.restrict_add_compl ν hB
  refine ⟨η, ?_, ?_, ?_⟩
  · calc
      η.mass = (νrest + β).mass := by
        change (νrest + replacement.toFiniteMeasure) univ = (νrest + β) univ
        simp only [FiniteMeasure.coeFn_add, Pi.add_apply]
        exact congrArg (νrest.mass + ·) hmass
      _ = ν.mass := congrArg FiniteMeasure.mass hparts
  · intro s
    exact le_self_add (a := νrest.toMeasure s) (b := replacement.toFiniteMeasure.toMeasure s)
  · have hcost := hkDistance_sq_add_le
      (HKMeasure.mk (remainingSource μ γ.1 B)) (HKMeasure.mk νrest) ⟨α⟩ replacement
    rw [show remainingSource μ γ.1 B + α = μ from remaining_add_selected μ γ.1 B γ.2.1] at hcost
    have hsquare : hkDistance ⟨μ⟩ ⟨η⟩ ^ 2 < hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 := by
      rw [hkDistance_sq_split_of_minimizes γ hB hmin']
      exact lt_of_le_of_lt hcost (add_lt_add_right hstrict _)
    exact lt_of_not_ge fun h ↦ hsquare.not_ge (pow_le_pow_left₀ (hkDistance_nonneg _ _) h 2)

/-- If the source gives positive mass to balls of radius π/2 about the target support,
a positive target cut null for the source can be replaced at the same total mass.
The replacement contains the entire complementary target and strictly decreases HK. -/
theorem exists_closer_of_null_source_cut (μ ν : FiniteMeasure X)
    (hnear : ∀ y ∈ ν.toMeasure.support, 0 < μ.toMeasure (Metric.ball y (Real.pi / 2)))
    {B : Set X} (hB : MeasurableSet B) (hμB : (μ : Measure X) B = 0)
    (hνB : (ν : Measure X) B ≠ 0) :
    ∃ η : FiniteMeasure X, η.mass = ν.mass ∧
      (ν.toMeasure.restrict Bᶜ ≤ η.toMeasure) ∧ hkDistance ⟨μ⟩ ⟨η⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  have hmin' := (minimizes_on_ordinaryPlans_iff γ).mpr hmin
  have hfar := farSupport_eq_empty_of_positive_balls ν.toMeasure μ.toMeasure le_rfl hnear
  have hres := (singularParts_eq_restrict_farSupport_of_minimizes γ hmin').2
  rw [hfar, Measure.restrict_empty] at hres
  have hν := (Measure.singularPart_eq_zero _ _).mp hres
  exact exists_closer_of_selected_source_ne_zero γ hmin' hB hμB hνB
    (selectedFiniteSource_ne_zero_of_target_pos γ hB hν hνB)

end LogEntropyTransport
end EVIPaper
