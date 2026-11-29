/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Applications of HK separation and the finite-measure metric. -/

open EVIPaper MeasureTheory Set
open scoped NNReal ENNReal

-- A quantitative lower bound for equal-mass atoms on the incomplete base ℚ.
example :
    let μ : HKMeasure ℚ := ⟨FiniteMeasureOps.pointMass 0⟩
    let ν : HKMeasure ℚ := ⟨FiniteMeasureOps.pointMass 1⟩
    1 ≤ (1 + Real.pi / 2) * hkDistance μ ν := by
  dsimp only
  let f : ℚ → ℝ := fun x ↦ min (dist x 0) 1
  have hK : LipschitzWith 1 f := (LipschitzWith.dist_left (0 : ℚ)).min_const 1
  have hf (x : ℚ) : f x ∈ Icc 0 1 := ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩
  have h := abs_sqrt_test_sub_le_hkDistance (X := ℚ)
    ⟨FiniteMeasureOps.pointMass 0⟩ ⟨FiniteMeasureOps.pointMass 1⟩ hK hf
  change |Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Measure.dirac 0).toReal -
    Real.sqrt (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂Measure.dirac 1).toReal| ≤ _ at h
  norm_num [f, Rat.dist_eq] at h
  exact h

-- Adding any common finite background, including a diffuse measure on ℝ, preserves distinctness.
example {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] (m : FiniteMeasure X)
    {x y : X} (hxy : x ≠ y) :
    0 < hkDistance ⟨m + FiniteMeasureOps.pointMass x⟩ ⟨m + FiniteMeasureOps.pointMass y⟩ := by
  apply lt_of_le_of_ne (hkDistance_nonneg _ _)
  intro h
  have he := (hkDistance_eq_zero_iff _ _).mp h.symm
  have hset := congrArg (fun μ : HKMeasure X ↦ μ.toFiniteMeasure ({x} : Set X)) he
  change (m + FiniteMeasureOps.pointMass x : FiniteMeasure X) {x} =
    (m + FiniteMeasureOps.pointMass y : FiniteMeasure X) {x} at hset
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply] at hset
  have hprime := add_left_cancel hset
  simp [FiniteMeasureOps.pointMass, hxy.symm] at hprime

-- Closed-set recovery only needs measurable open sets, also for a proper closed ball.
example {X : Type*} [MeasurableSpace X] [MetricSpace X] [OpensMeasurableSpace X]
    {μ ν : HKMeasure X} (h : hkDistance μ ν = 0) (x : X) (r : ℝ) :
    (μ.toFiniteMeasure : Measure X) (Metric.closedBall x r) =
      (ν.toFiniteMeasure : Measure X) (Metric.closedBall x r) :=
  measure_isClosed_eq_of_hkDistance_zero h Metric.isClosed_closedBall

-- The same cutoff proof applies to both extreme closed sets.
example {X : Type*} [MeasurableSpace X] [MetricSpace X] [OpensMeasurableSpace X]
    {μ ν : HKMeasure X} (h : hkDistance μ ν = 0) :
    (μ.toFiniteMeasure : Measure X) ∅ = (ν.toFiniteMeasure : Measure X) ∅ ∧
    (μ.toFiniteMeasure : Measure X) univ = (ν.toFiniteMeasure : Measure X) univ :=
  ⟨measure_isClosed_eq_of_hkDistance_zero h isClosed_empty,
    measure_isClosed_eq_of_hkDistance_zero h isClosed_univ⟩

-- The full metric is available even when the base has no points.
example (μ ν : HKMeasure Empty) : dist μ ν = 0 := by
  apply dist_eq_zero.mpr
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  exact Subsingleton.elim _ _

-- Measure equality in the real-line HK metric agrees with equality on Borel sets.
example (μ ν : HKMeasure ℝ) : dist μ ν = 0 ↔
    ∀ s : Set ℝ, MeasurableSet s → (μ.toFiniteMeasure : Measure ℝ) s =
      (ν.toFiniteMeasure : Measure ℝ) s := by
  rw [dist_eq_zero]
  constructor
  · rintro rfl
    exact fun _ _ ↦ rfl
  · intro hs
    exact HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Measure.ext hs))

-- The action on all real parameters is multiplication of the measure by the square.
example (μ : HKMeasure ℝ) :
    (HKMeasure.hkSpace.scale (-2) μ).toFiniteMeasure = (4 : ℝ≥0) • μ.toFiniteMeasure := by
  change ((-2 : ℝ) ^ 2).toNNReal • μ.toFiniteMeasure = (4 : ℝ≥0) • μ.toFiniteMeasure
  norm_num

-- The abstract cone formula specializes to actual probabilities with nonnegative radii.
example (μ ν : SHKMeasure ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (HKMeasure.hkSpace.scale r μ.toHKMeasure) (HKMeasure.hkSpace.scale s ν.toHKMeasure) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * (1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2) := by
  apply (HKMeasure.hkSpace (X := ℝ)).dist_sq_scale_of_mass_one _ _ hr hs
  all_goals change (((_ : ProbabilityMeasure ℝ) : Measure ℝ) univ).toReal = 1
  all_goals simp

-- The same concrete probabilities satisfy the angular upper bound from Section 2.
example (μ ν : SHKMeasure ℝ) :
    Sec2.shkAngle μ.toHKMeasure ν.toHKMeasure ≤ Real.pi / 2 := by
  apply (HKMeasure.hkSpace (X := ℝ)).shkAngle_le_pi_div_two
  all_goals change (((_ : ProbabilityMeasure ℝ) : Measure ℝ) univ).toReal = 1
  all_goals simp
