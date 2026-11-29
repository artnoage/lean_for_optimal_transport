module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.Homogeneous

/-! Author: codex. Feasibility and finiteness before conversion of the cone infimum to reals.
No metric axioms, attainment, or identification with an existing abstract HKSpace are assumed. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A concrete plan: destroy the first measure at the apex and create the second from it. -/
noncomputable def apexSplitPlan (μ ν : HKMeasure X) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  μ.toFiniteMeasure.map (fun x ↦ (unitLift x, apex)) +
    ν.toFiniteMeasure.map (fun x ↦ (apex, unitLift x))

theorem apexSplitPlan_admissible (μ ν : HKMeasure X) :
    AdmissiblePlan μ ν (apexSplitPlan μ ν) := by
  have h₀ : Measurable (fun x : X ↦ (unitLift x, (apex : PhysicalCone X))) :=
    measurable_unitLift.prodMk measurable_const
  have h₁ : Measurable (fun x : X ↦ ((apex : PhysicalCone X), unitLift x)) :=
    measurable_const.prodMk measurable_unitLift
  constructor
  · simp only [homogeneousMarginalAt, apexSplitPlan, ite_true, FiniteMeasure.toMeasure_add,
      FiniteMeasure.toMeasure_map, Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst h₀, Measure.map_map measurable_fst h₁,
      Function.comp_def, homogeneousMarginal_add, homogeneousMarginal_unitLift,
      homogeneousMarginal_apex, add_zero]
  · simp only [homogeneousMarginalAt, apexSplitPlan, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      ite_false, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map,
      Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd h₀,
      Measure.map_map measurable_snd h₁, Function.comp_def, homogeneousMarginal_add,
      homogeneousMarginal_unitLift, homogeneousMarginal_apex, zero_add]

/-- Feasibility includes zero measures and an empty underlying space. -/
theorem admissiblePlan_nonempty (μ ν : HKMeasure X) :
    Nonempty {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α} :=
  ⟨⟨apexSplitPlan μ ν, apexSplitPlan_admissible μ ν⟩⟩

theorem apexSplitPlan_cost_le [Dist X] (μ ν : HKMeasure X) :
    conePlanCost (apexSplitPlan μ ν) ≤
      (μ.toFiniteMeasure : Measure X) Set.univ + (ν.toFiniteMeasure : Measure X) Set.univ := by
  simp only [conePlanCost, apexSplitPlan, FiniteMeasure.toMeasure_add,
    FiniteMeasure.toMeasure_map, lintegral_add_measure]
  calc
    _ ≤ (∫⁻ x, cost (unitLift x) apex ∂(μ.toFiniteMeasure : Measure X)) +
        ∫⁻ x, cost apex (unitLift x) ∂(ν.toFiniteMeasure : Measure X) :=
      add_le_add
        (lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2)
          (measurable_unitLift.prodMk measurable_const).aemeasurable)
        (lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2)
          (measurable_const.prodMk measurable_unitLift).aemeasurable)
    _ = _ := by simp [cost]

theorem hkCostInf_le_mass_add [Dist X] (μ ν : HKMeasure X) :
    hkCostInf μ ν ≤
      (μ.toFiniteMeasure : Measure X) Set.univ + (ν.toFiniteMeasure : Measure X) Set.univ := by
  exact (iInf_le _ ⟨apexSplitPlan μ ν, apexSplitPlan_admissible μ ν⟩).trans
    (apexSplitPlan_cost_le μ ν)

/-- The extended infimum is finite; this guard precedes its real conversion. -/
theorem hkCostInf_ne_top [Dist X] (μ ν : HKMeasure X) : hkCostInf μ ν ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
    (hkCostInf_le_mass_add μ ν)

/-- Real square root of the finite physical-cone infimum. Its metric properties remain to prove. -/
noncomputable def hkDistance [Dist X] (μ ν : HKMeasure X) : ℝ :=
  Real.sqrt (hkCostInf μ ν).toReal

theorem hkDistance_nonneg [Dist X] (μ ν : HKMeasure X) : 0 ≤ hkDistance μ ν :=
  Real.sqrt_nonneg _

/-- Real conversion loses no value, including at zero endpoints. -/
theorem hkDistance_sq [Dist X] (μ ν : HKMeasure X) :
    ENNReal.ofReal (hkDistance μ ν ^ 2) = hkCostInf μ ν := by
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hkCostInf_ne_top μ ν)]

end EVIPaper
