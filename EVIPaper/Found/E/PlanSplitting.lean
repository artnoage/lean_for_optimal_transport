module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic

/-! codex. Splitting a given finite cone plan by a measurable set of target
base points. Pairs ending at the apex belong to the complementary piece. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone

variable {X : Type*} [MeasurableSpace X]

namespace ConePair

/-- Pairs with positive target radius and target base point in `F`. -/
def targetOver (F : Set X) : Set (PhysicalCone X × PhysicalCone X) :=
  Prod.snd ⁻¹' (positive '' (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ))))

theorem measurableSet_targetOver {F : Set X} (hF : MeasurableSet F) :
    MeasurableSet (targetOver F) :=
  measurable_snd (embedding_positive.measurableSet_image' (measurable_fst hF))

end ConePair

private theorem targetMarginal_restrict (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {T : Set (PhysicalCone X)} {F : Set X} (hT : MeasurableSet T) (hF : MeasurableSet F)
    (hchart : positive ⁻¹' T = (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ)))) :
    homogeneousMarginalAt 1 (α.restrict (Prod.snd ⁻¹' T)) = (homogeneousMarginalAt 1 α).restrict F := by
  simp only [homogeneousMarginalAt, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
    FiniteMeasure.restrict_measure_eq]
  rw [← Measure.restrict_map measurable_snd hT]
  unfold homogeneousMarginal
  rw [embedding_positive.comap_restrict, hchart, Measure.restrict_map measurable_fst hF,
    restrict_withDensity (measurable_fst hF)]

/-- Splitting any admissible plan produces two finite source measures that add
to the source. The target measures are precisely the two base restrictions. -/
theorem AdmissiblePlan.splitTarget {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α)
    {F : Set X} (hF : MeasurableSet F) :
    ∃ μF μC : HKMeasure X, μF.toFiniteMeasure + μC.toFiniteMeasure = μ.toFiniteMeasure ∧
      AdmissiblePlan μF ⟨ν.toFiniteMeasure.restrict F⟩ (α.restrict (ConePair.targetOver F)) ∧
      AdmissiblePlan μC ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ (α.restrict (ConePair.targetOver F)ᶜ) := by
  let T := positive '' (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ)))
  let A := ConePair.targetOver F
  have hT : MeasurableSet T := embedding_positive.measurableSet_image' (measurable_fst hF)
  have hchart : positive ⁻¹' T = (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ))) :=
    preimage_image_eq _ embedding_positive.injective
  have hchartC : positive ⁻¹' Tᶜ = (Prod.fst ⁻¹' Fᶜ : Set (X × Ioi (0 : ℝ))) := by
    rw [preimage_compl, hchart, preimage_compl]
  have hsum : homogeneousMarginalAt 0 (α.restrict A) + homogeneousMarginalAt 0 (α.restrict Aᶜ) =
      (μ.toFiniteMeasure : Measure X) := by
    rw [← homogeneousMarginalAt_add,
      FiniteMeasureOps.restrict_add_compl α (ConePair.measurableSet_targetOver hF), hα.1]
  have hleft : homogeneousMarginalAt 0 (α.restrict A) ≤ (μ.toFiniteMeasure : Measure X) :=
    hsum ▸ Measure.le_add_right le_rfl
  have hright : homogeneousMarginalAt 0 (α.restrict Aᶜ) ≤ (μ.toFiniteMeasure : Measure X) :=
    hsum ▸ Measure.le_add_left le_rfl
  let μF : HKMeasure X := ⟨⟨_, isFiniteMeasure_of_le μ.toFiniteMeasure hleft⟩⟩
  let μC : HKMeasure X := ⟨⟨_, isFiniteMeasure_of_le μ.toFiniteMeasure hright⟩⟩
  refine ⟨μF, μC, FiniteMeasure.toMeasure_injective hsum, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · simpa only [T, ConePair.targetOver, hα.2, FiniteMeasure.restrict_measure_eq] using
      targetMarginal_restrict α hT hF hchart
  · simpa only [T, ConePair.targetOver, preimage_compl, hα.2, FiniteMeasure.restrict_measure_eq] using
      targetMarginal_restrict α hT.compl hF.compl hchartC

variable [Dist X]

/-- When the sum of two admissible plans attains the infimum, each piece
attains its own infimum and the squared HK distances add. -/
theorem conePlanCost_optimal_parts {μ₀ μ₁ ν₀ ν₁ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan ν₀ ν₁ β)
    (hopt : conePlanCost (α + β) =
      hkCostInf ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩) :
    conePlanCost α = hkCostInf μ₀ μ₁ ∧ conePlanCost β = hkCostInf ν₀ ν₁ ∧
      hkDistance ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ^ 2 =
        hkDistance μ₀ μ₁ ^ 2 + hkDistance ν₀ ν₁ ^ 2 := by
  have hfirst := hkCostInf_le_cost hα
  have hsecond := hkCostInf_le_cost hβ
  -- Subadditivity and optimality of the sum force equality in the sum of the two bounds.
  have hsplit := le_antisymm (hkCostInf_add_le μ₀ μ₁ ν₀ ν₁) (by
    rw [← hopt, conePlanCost_add]
    exact add_le_add hfirst hsecond)
  have hsum := hopt.trans hsplit
  rw [conePlanCost_add] at hsum
  have hi := hkCostInf_ne_top μ₀ μ₁
  have hj := hkCostInf_ne_top ν₀ ν₁
  have hfinite : conePlanCost α + conePlanCost β ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.add_ne_top.mpr ⟨hi, hj⟩
  obtain ⟨hαfin, hβfin⟩ := ENNReal.add_ne_top.mp hfinite
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hαfin hβfin, ENNReal.toReal_add hi hj] at hreal
  have hfirstReal := ENNReal.toReal_mono hαfin hfirst
  have hsecondReal := ENNReal.toReal_mono hβfin hsecond
  refine ⟨le_antisymm ?_ hfirst, le_antisymm ?_ hsecond, ?_⟩
  · exact (ENNReal.toReal_le_toReal hαfin hi).mp (by linarith only [hreal, hsecondReal])
  · exact (ENNReal.toReal_le_toReal hβfin hj).mp (by linarith only [hreal, hfirstReal])
  · simp only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsplit, ENNReal.toReal_add hi hj]

/-- The two target restrictions of a given optimal finite cone plan are
optimal for their respective homogeneous marginals. This is the cone-plan
cost identity underlying Lemma 2.22. -/
theorem AdmissiblePlan.splitTarget_optimal {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α)
    (hopt : conePlanCost α = hkCostInf μ ν) {F : Set X} (hF : MeasurableSet F) :
    let A := ConePair.targetOver F
    let νF : HKMeasure X := ⟨ν.toFiniteMeasure.restrict F⟩
    let νC : HKMeasure X := ⟨ν.toFiniteMeasure.restrict Fᶜ⟩
    ∃ μF μC : HKMeasure X, μF.toFiniteMeasure + μC.toFiniteMeasure = μ.toFiniteMeasure ∧
      AdmissiblePlan μF νF (α.restrict A) ∧ AdmissiblePlan μC νC (α.restrict Aᶜ) ∧
      conePlanCost (α.restrict A) = hkCostInf μF νF ∧
      conePlanCost (α.restrict Aᶜ) = hkCostInf μC νC ∧
      hkDistance μ ν ^ 2 = hkDistance μF νF ^ 2 + hkDistance μC νC ^ 2 := by
  obtain ⟨μF, μC, hμ, hpart, hrest⟩ := hα.splitTarget hF
  have hμsum := congrArg HKMeasure.mk hμ
  have hνsum := congrArg HKMeasure.mk (FiniteMeasureOps.restrict_add_compl ν.toFiniteMeasure hF)
  have hpieces := conePlanCost_optimal_parts hpart hrest (by
    rw [FiniteMeasureOps.restrict_add_compl α (ConePair.measurableSet_targetOver hF), hμsum, hνsum]
    exact hopt)
  rw [hμsum, hνsum] at hpieces
  exact ⟨μF, μC, hμ, hpart, hrest, hpieces⟩

end EVIPaper
