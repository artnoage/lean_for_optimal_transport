/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. Forward narrow convergence, its boundary cases and its use for energies. -/

open EVIPaper Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction NNReal

-- The raw distance theorem applies on the incomplete base ℚ, for arbitrary index filters.
example {ι : Type*} {l : Filter ι} {μs : ι → HKMeasure ℚ} {μ : HKMeasure ℚ}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0)) (f : ℚ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂((μs i).toFiniteMeasure : Measure ℚ)) l
      (𝓝 (∫ x, f x ∂(μ.toFiniteMeasure : Measure ℚ))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero hd) f

-- On the empty base a sequence can converge narrowly to zero without a chosen probability.
example (μs : ℕ → HKMeasure Empty) :
    Tendsto (fun n ↦ (μs n).toFiniteMeasure) atTop (𝓝 0) := by
  have hz (n : ℕ) : μs n = ⟨0⟩ :=
    HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))
  apply tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero (μ := (⟨0⟩ : HKMeasure Empty))
  simpa only [hz, hkDistance_self] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))

-- Vanishing mass gives a narrow zero limit with freely varying supports on ℝ.
example {ι : Type*} {l : Filter ι} {μs : ι → HKMeasure ℝ}
    (hm : Tendsto (fun i ↦ ((μs i).toFiniteMeasure.mass : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 0) := by
  apply tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero (μ := (⟨0⟩ : HKMeasure ℝ))
  simp_rw [hkDistance_zero_right]
  change Tendsto (fun i ↦ Real.sqrt ((μs i).toFiniteMeasure.mass : ℝ)) l (𝓝 0)
  simpa only [Real.sqrt_zero] using hm.sqrt

-- The reverse implication at zero uses only a distance function and measurable open sets.
example {X ι : Type*} [MeasurableSpace X] [Dist X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μs : ι → HKMeasure X} (h : Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 0)) :
    Tendsto (fun i ↦ hkDistance (μs i) ⟨0⟩) l (𝓝 0) :=
  hkDistance_zero_tendsto_zero_iff.mpr h

section
variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

-- Both named narrow topologies have the asserted inclusion; Lean orders finer topologies first.
example :
    (inferInstance : TopologicalSpace (HKMeasure X)) ≤ HKMeasure.narrowTopology ∧
    (inferInstance : TopologicalSpace (SHKMeasure X)) ≤ SHKMeasure.narrowTopology :=
  ⟨HKMeasure.metricTopology_le_narrowTopology, SHKMeasure.metricTopology_le_narrowTopology⟩

-- HK convergence tests every bounded continuous observable, with no Lipschitz assumption.
example {ι : Type*} {l : Filter ι} {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (h : Tendsto μs l (𝓝 μ)) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂((μs i).toFiniteMeasure : Measure X)) l
      (𝓝 (∫ x, f x ∂(μ.toFiniteMeasure : Measure X))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((HKMeasure.continuous_toFiniteMeasure.tendsto μ).comp h) f

-- Angular convergence controls the HK chord and gives ordinary narrow probability convergence.
example {ι : Type*} {l : Filter ι} {νs : ι → SHKMeasure X} {ν : SHKMeasure X}
    (h : Tendsto νs l (𝓝 ν)) :
    Tendsto (fun i ↦ (νs i).toHKMeasure) l (𝓝 ν.toHKMeasure) ∧
    Tendsto (fun i ↦ (νs i).toProbabilityMeasure) l (𝓝 ν.toProbabilityMeasure) :=
  ⟨(SHKMeasure.lipschitzWith_toHKMeasure.continuous.tendsto ν).comp h,
    (SHKMeasure.continuous_toProbabilityMeasure.tendsto ν).comp h⟩

-- An actual narrow lower-semicontinuity proof transfers to both metric spaces.
example {F : FiniteMeasure X → EReal} (hF : LowerSemicontinuous F)
    {G : ProbabilityMeasure X → EReal} (hG : LowerSemicontinuous G) :
    LowerSemicontinuous (fun μ : HKMeasure X ↦ F μ.toFiniteMeasure) ∧
    LowerSemicontinuous (fun ν : SHKMeasure X ↦ G ν.toProbabilityMeasure) :=
  ⟨hF.comp HKMeasure.continuous_toFiniteMeasure, hG.comp SHKMeasure.continuous_toProbabilityMeasure⟩

end
