/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/- Author: codex. Weak-hypothesis mass checks and the reported empty-complement guard. -/

open EVIPaper MeasureTheory PhysicalCone Set
open scoped ENNReal

-- Zero homogeneous mass forces an apex coordinate without a distance function.
example {X : Type*} [MeasurableSpace X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) (h : homogeneousMarginalAt 1 α = 0) :
    ∀ᵐ p ∂(α : Measure (PhysicalCone X × PhysicalCone X)), ConePair.coord 1 p = apex :=
  ae_coord_apex_of_homogeneous_zero 1 α h

-- Every plan to zero has the same exact cost, without optimality or metric assumptions.
example {X : Type*} [MeasurableSpace X] [Dist X] {μ : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ⟨0⟩ α) :
    conePlanCost α = (μ.toFiniteMeasure : Measure X) univ := h.cost_zero_right

-- Both orientations are proved without assuming that the distance is symmetric.
example {X : Type*} [MeasurableSpace X] [Dist X] (μ : HKMeasure X) :
    hkCostInf μ ⟨0⟩ = (μ.toFiniteMeasure : Measure X) univ ∧
      hkCostInf ⟨0⟩ μ = (μ.toFiniteMeasure : Measure X) univ :=
  ⟨hkCostInf_zero_right μ, hkCostInf_zero_left μ⟩

-- Both squared mass bounds require only a distance function and measurable structure.
example {X : Type*} [MeasurableSpace X] [Dist X] (μ ν : HKMeasure X) :
    (Real.sqrt ((μ.toFiniteMeasure : Measure X) univ).toReal -
      Real.sqrt ((ν.toFiniteMeasure : Measure X) univ).toReal) ^ 2 ≤ hkDistance μ ν ^ 2 ∧
    hkDistance μ ν ^ 2 ≤ ((μ.toFiniteMeasure : Measure X) univ).toReal +
      ((ν.toFiniteMeasure : Measure X) univ).toReal :=
  ⟨sqrt_mass_sub_sq_le_hkDistance_sq μ ν, hkDistance_sq_le_mass_add μ ν⟩

-- The empty base, with both endpoints zero, is included.
example : hkDistance (⟨0⟩ : HKMeasure Empty) ⟨0⟩ = 0 := by simp [hkDistance_zero_right]

-- Different total masses imply positive distance, even without metric axioms.
example {X : Type*} [MeasurableSpace X] [Dist X] (μ ν : HKMeasure X)
    (hm : ((μ.toFiniteMeasure : Measure X) univ).toReal ≠
      ((ν.toFiniteMeasure : Measure X) univ).toReal) : 0 < hkDistance μ ν := by
  have hr : Real.sqrt ((μ.toFiniteMeasure : Measure X) univ).toReal ≠
      Real.sqrt ((ν.toFiniteMeasure : Measure X) univ).toReal := by
    intro h
    apply hm
    exact (Real.sqrt_inj ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp h
  exact (abs_pos.mpr (sub_ne_zero.mpr hr)).trans_le (abs_sqrt_mass_sub_le_hkDistance μ ν)

-- codex: the unqualified open-set exhaustion fails when the complement is empty.
example : (⋃ n : ℕ, {x : ℝ | ((n : ℝ) + 1)⁻¹ ≤
    Metric.infDist x ((univ : Set ℝ)ᶜ)}) = ∅ := by
  ext x
  simp only [compl_univ, Metric.infDist_empty, mem_iUnion, mem_ofPred_eq,
    mem_empty_iff_false, iff_false, not_exists, not_le]
  intro n
  positivity
