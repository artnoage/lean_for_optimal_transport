module

public import CurvatureSign.Transport.FiniteMatching
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability laws for a finite train and a two-site observer

The fixed label carries mass 1−q². Each of the n+1 moving labels carries q²/(n+1).
Sending any one moving label to the far site gives the same observer.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows
open scoped ENNReal BigOperators

/-- One fixed label and n+1 mobile labels. -/
abbrev TrainLabel (n : ℕ) := Unit ⊕ Fin (n+1)

/-- The probability law uses the discrete measurable structure on the finite labels. -/
instance trainLabelMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (TrainLabel n) :=
  ⟨fun _ ↦ measurableSet_sum_iff.mpr ⟨(toFinite _).measurableSet,(toFinite _).measurableSet⟩⟩

/-- Moving mass at a single site when the speed is q. -/
noncomputable def trainWeight (n : ℕ) (q : ℝ) : ℝ := q^2/((n:ℝ)+1)

/-- The atomic weight of a fixed or a mobile label. -/
noncomputable def weightAt (n : ℕ) (q : ℝ) : TrainLabel n → ℝ :=
  Sum.elim (fun _ ↦ 1-q^2) (fun _ ↦ trainWeight n q)

private theorem weightAt_nonneg {n : ℕ} {q : ℝ} (hq : q^2 ≤ 1) (i : TrainLabel n) :
    0 ≤ weightAt n q i := by
  cases i with
  | inl => exact sub_nonneg.mpr hq
  | inr => dsimp [weightAt,trainWeight]; positivity

theorem trainWeight_total (n : ℕ) (q : ℝ) : ((n:ℝ)+1)*trainWeight n q = q^2 :=
  mul_div_cancel₀ _ (by positivity)

/-- Finite probability mass function of the train labels. -/
noncomputable def weightPMF (n : ℕ) (q : ℝ) (hq : q^2 ≤ 1) : PMF (TrainLabel n) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (weightAt n q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ weightAt_nonneg hq i, Fintype.sum_sum_type]
    simp only [weightAt, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, trainWeight_total]
    simp)

/-- The probability distribution on the particle labels. -/
noncomputable def trainWeights (n : ℕ) (q : ℝ) (hq : q^2 ≤ 1) : ProbabilityMeasure (TrainLabel n) :=
  ⟨(weightPMF n q hq).toMeasure, inferInstance⟩

/-- Integration against the train labels with the fixed and moving weights displayed. -/
theorem integral_trainWeights (n : ℕ) (q : ℝ) (hq : q^2 ≤ 1) (h : TrainLabel n → ℝ) :
    ∫ i, h i ∂(trainWeights n q hq : Measure (TrainLabel n)) =
      (1-q^2)*h (.inl ()) + trainWeight n q * ∑ i : Fin (n+1), h (.inr i) := by
  change ∫ i, h i ∂(weightPMF n q hq).toMeasure = _
  rw [PMF.integral_eq_sum]
  simp only [weightPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hq),
    ENNReal.toReal_ofReal (show 0 ≤ trainWeight n q by unfold trainWeight; positivity),
    smul_eq_mul, Fintype.sum_sum_type, weightAt, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique,
    Finset.mul_sum]

/-- Exactly the selected label is assigned to the far site. -/
def trainAssignment {Y : Type*} {n : ℕ} (z far : Y) (j : Fin (n+1)) : TrainLabel n → Y :=
  Sum.elim (fun _ ↦ z) (fun i ↦ if i = j then far else z)

private theorem trainWeights_perm {n : ℕ} {q : ℝ} (hq : q^2 ≤ 1)
    (e : Fin (n+1) ≃ Fin (n+1)) :
    let m := trainWeights n q hq
    m.map ((Equiv.refl Unit).sumCongr e) = m := by
  let f := (Equiv.refl Unit).sumCongr e
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro i
  change ((weightPMF n q hq).toMeasure.map f) {i} = (weightPMF n q hq).toMeasure {i}
  rw [Measure.map_apply (measurable_of_finite f) (measurableSet_singleton i)]
  have pre : f ⁻¹' {i} = {f.symm i} := by
    ext k
    exact f.eq_symm_apply.symm
  rw [pre,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  cases i <;> rfl

/-- All choices of the single mobile label assigned to the far site give the same law. -/
theorem trainAssignment_law {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SeparableSpace Y] {n : ℕ} {q : ℝ} (hq : q^2 ≤ 1) (z far : Y)
    (i j : Fin (n+1)) : labelLaw (trainWeights n q hq) (trainAssignment z far i) =
      labelLaw (trainWeights n q hq) (trainAssignment z far j) := by
  let e := (Equiv.refl Unit).sumCongr (Equiv.swap i j)
  let m := trainWeights n q hq
  have E : trainAssignment z far j ∘ e = trainAssignment z far i := by
    funext k
    cases k with
    | inl => rfl
    | inr k =>
      have h : Equiv.swap i j k = j ↔ k = i := by
        calc
          _ ↔ Equiv.swap i j k = Equiv.swap i j i := by rw [Equiv.swap_apply_left]
          _ ↔ _ := (Equiv.swap i j).apply_eq_iff_eq
      simp only [Function.comp_apply, e, Equiv.sumCongr_apply, Sum.map_inr,
        trainAssignment, Sum.elim_inr, h]
  have keep : (m : Measure (TrainLabel n)).map e = m :=
    congrArg Subtype.val (trainWeights_perm hq (Equiv.swap i j))
  apply Wasserstein.ext'
  apply Subtype.ext
  change (m : Measure (TrainLabel n)).map (trainAssignment z far i) =
    (m : Measure (TrainLabel n)).map (trainAssignment z far j)
  rw [← E, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite e), keep]

end CurvatureSign.Transport
