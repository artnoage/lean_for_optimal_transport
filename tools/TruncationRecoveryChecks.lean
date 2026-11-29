/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Tests for recovery with infinite energy, infinite slopes, and empty tails. -/

open EVIPaper MeasureTheory Set Filter
open scoped ENNReal Topology

-- Omitting E(0)=0 would invalidate the exact density-integral restriction formula.
example (reference : Measure ℕ) [IsProbabilityMeasure reference] :
    energyPositive (fun _ ↦ 1) reference ⟨(0 : FiniteMeasure ℕ).restrict ∅⟩ = 1 ∧
      (reference.withDensity (fun _ ↦ 1)) ∅ = 0 := by simp [energyPositive]

-- Zero singular mass leaves the product zero at infinite slope along the whole exhaustion.
example (μ : HKMeasure ℕ) :
    Tendsto (fun n : ℕ ↦ (⊤ : EReal) *
      (singularMass (μ.toFiniteMeasure : Measure ℕ) ⟨μ.toFiniteMeasure.restrict (Iic n)⟩ : EReal))
      atTop (𝓝 0) := by
  have hu : ⋃ n : ℕ, Iic n = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_Iic.mpr le_rfl⟩
  simpa [singularMass] using tendsto_mul_singularMass_restrict ⊤
    (μ.toFiniteMeasure : Measure ℕ) μ monotone_Iic (fun _ ↦ measurableSet_Iic) hu

-- The concrete quadratic density and a point mass singular to the zero reference give limit +∞.
example :
    ∃ hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ c ^ 2),
      Tendsto (fun n : ℕ ↦ relaxedEnergy _ hE (0 : Measure ℕ)
        ⟨(FiniteMeasureOps.pointMass 1).restrict (Iic n)⟩ (by simp [energyNegative]))
        atTop (𝓝 ⊤) := by
  have hE : Sec2.IsEnergyDensity (fun c : ℝ ↦ c ^ 2) :=
    ⟨convexOn_pow 2, by norm_num, (continuous_id.pow 2).continuousWithinAt⟩
  have hL : Sec2.slopeInf (fun c : ℝ ↦ c ^ 2) = ⊤ := by
    by_contra h
    let L := (Sec2.slopeInf (fun c : ℝ ↦ c ^ 2)).toReal
    have hupper := Sec2.slopeInf_le_coe_iff.mp (EReal.le_coe_toReal h)
    let c := max L 0 + 1
    have hc : 0 < c := by dsimp [c]; linarith [le_max_right L 0]
    have hLc : L < c := by dsimp [c]; linarith [le_max_left L 0]
    have hbad : c ^ 2 ≤ L * c := hupper c hc
    nlinarith only [hbad, mul_pos hc (sub_pos.mpr hLc)]
  have hu : ⋃ n : ℕ, Iic n = univ :=
    eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_Iic.mpr le_rfl⟩
  refine ⟨hE, ?_⟩
  have h := relaxedEnergy_tendsto_restrict hE (0 : Measure ℕ) ⟨FiniteMeasureOps.pointMass 1⟩
    (by simp [energyNegative]) monotone_Iic (fun _ ↦ measurableSet_Iic) hu
  simpa [relaxedEnergy, energyPositive, energyNegative, singularMass, hL,
    Measure.singularPart_zero_right, FiniteMeasureOps.pointMass] using h

-- On a finite reference, recovery applies even to E(c)=-√c, whose zero slope is -∞.
example (reference : Measure ℕ) [IsFiniteMeasure reference] (μ : HKMeasure ℕ) :
    ∃ hE : Sec2.IsEnergyDensity (fun c ↦ -Real.sqrt c),
      Sec2.slopeZero (fun c ↦ -Real.sqrt c) = ⊥ ∧
      Tendsto (fun n : ℕ ↦ relaxedEnergy _ hE reference ⟨μ.toFiniteMeasure.restrict (Iic n)⟩
        (energyNegative_ne_top_of_finite_reference hE _ _)) atTop
        (𝓝 (relaxedEnergy _ hE reference μ
          (energyNegative_ne_top_of_finite_reference hE _ _))) := by
  have hE : Sec2.IsEnergyDensity (fun c ↦ -Real.sqrt c) :=
    ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, by simp, Real.continuous_sqrt.neg.continuousWithinAt⟩
  refine ⟨hE, ?_, ?_⟩
  · by_contra h
    let e := (Sec2.slopeZero (fun c ↦ -Real.sqrt c)).toReal
    have hbound := Sec2.coe_le_slopeZero_iff.mp (EReal.coe_toReal_le h)
    let t := |e| + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have hl : e * (t⁻¹) ^ 2 ≤ -Real.sqrt ((t⁻¹) ^ 2) :=
      hbound _ (sq_pos_of_pos (inv_pos.mpr ht))
    rw [Real.sqrt_sq (inv_nonneg.mpr ht.le)] at hl
    have hmul := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
    have hleft : e * (t⁻¹) ^ 2 * t ^ 2 = e := by field_simp
    have hright : -(t⁻¹) * t ^ 2 = -t := by field_simp
    rw [hleft, hright] at hmul
    dsimp [t] at hmul
    linarith [neg_abs_le e]
  · exact relaxedEnergy_tendsto_restrict hE reference μ
      (energyNegative_ne_top_of_finite_reference hE _ _) monotone_Iic
      (fun _ ↦ measurableSet_Iic) (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, mem_Iic.mpr le_rfl⟩)

-- An empty base has no ball centre. The arbitrary-set result still applies.
example [PseudoMetricSpace Empty] (μ : HKMeasure Empty) :
    Tendsto (fun _ : ℕ ↦ hkDistance μ ⟨μ.toFiniteMeasure.restrict ∅⟩) atTop (𝓝 0) := by
  apply hkDistance_tendsto_restrict (s := fun _ : ℕ ↦ (∅ : Set Empty)) μ monotone_const
    (fun _ ↦ MeasurableSet.empty)
  exact eq_univ_of_forall fun x ↦ x.elim

-- The reverse orientation used for an exhaustion interface also tends to zero at real radii.
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
    (μ : HKMeasure X) (x : X) (hzero : Sec2.slopeZero E ≠ ⊥) :
    Tendsto (fun R : ℝ ↦ hkDistance ⟨μ.toFiniteMeasure.restrict (Metric.closedBall x R)⟩ μ)
      atTop (𝓝 0) := by
  simpa only [hkDistance_comm _ μ] using (Sec2.prelim_trunc_recovery hE reference μ x hzero).1
