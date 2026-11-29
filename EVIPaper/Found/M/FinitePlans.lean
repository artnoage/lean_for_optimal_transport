module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Transport

/-! Author: codex. Finite-measure operations for the concrete cone-plan route.
Mathlib's actual FiniteMeasure map/restrict/comap operations are reused.
All continuity statements below concern their narrow topology, not HK/SHK. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Topology Set

namespace FiniteMeasureOps

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Unit point mass in the actual finite-measure carrier. -/
noncomputable def pointMass (x : X) : FiniteMeasure X := ⟨Measure.dirac x, inferInstance⟩

theorem map_map (μ : FiniteMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_map hg hf

@[simp] theorem map_id (μ : FiniteMeasure X) : μ.map id = μ := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_id

/-- Exact preservation of finite mass requires measurable push-forward. -/
theorem mass_map (μ : FiniteMeasure X) {f : X → Y} (hf : Measurable f) :
    (μ.map f).mass = μ.mass := by
  change μ.map f univ = μ univ
  rw [FiniteMeasure.map_apply _ hf MeasurableSet.univ]
  rfl

theorem restrict_add_compl (μ : FiniteMeasure X) {s : Set X} (hs : MeasurableSet s) :
    μ.restrict s + μ.restrict sᶜ = μ := by
  simpa only [union_compl_self, FiniteMeasure.restrict_univ] using
    (FiniteMeasure.restrict_union (μ := μ) disjoint_compl_right hs.compl).symm

/-- Restrict to a measurable subtype, then extend by zero: ambient restriction. -/
theorem extend_comap (μ : FiniteMeasure X) {s : Set X} (hs : MeasurableSet s) :
    (μ.comap (Subtype.val : s → X)).map Subtype.val = μ.restrict s := by
  apply FiniteMeasure.toMeasure_injective
  simpa only [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap,
    FiniteMeasure.restrict_measure_eq, Subtype.range_coe] using
      (MeasurableEmbedding.subtype_coe hs).map_comap (μ : Measure X)

/-- Extension by zero is injective, including for an empty measurable subtype. -/
theorem comap_extend {s : Set X} (hs : MeasurableSet s) (μ : FiniteMeasure s) :
    (μ.map (Subtype.val : s → X)).comap Subtype.val = μ := by
  apply FiniteMeasure.toMeasure_injective
  exact (MeasurableEmbedding.subtype_coe hs).comap_map (μ : Measure s)

theorem extend_supported {s : Set X} (hs : MeasurableSet s) (μ : FiniteMeasure s) :
    (μ.map (Subtype.val : s → X)) sᶜ = 0 := by
  rw [FiniteMeasure.map_apply _ measurable_subtype_coe hs.compl]
  have hempty : (Subtype.val : s → X) ⁻¹' sᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, x.2, not_true_eq_false, mem_empty_iff_false]
  simp [hempty]

section Narrow

variable [TopologicalSpace X] [BorelSpace X]

theorem continuous_pointMass [T1Space X] : Continuous (pointMass : X → FiniteMeasure X) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro f
  simpa only [pointMass, FiniteMeasure.toMeasure_mk, integral_dirac] using f.continuous

/-- The subtype inclusion is continuous for any subset; its push-forward is narrow-continuous. -/
theorem continuous_extend (s : Set X) :
    Continuous (fun μ : FiniteMeasure s ↦ μ.map (Subtype.val : s → X)) :=
  FiniteMeasure.continuous_map continuous_subtype_val

/-- For a closed subtype in a normal Borel space, extension is a narrow embedding. -/
theorem isEmbedding_extend [NormalSpace X] {s : Set X} (hs : IsClosed s) :
    IsEmbedding (fun μ : FiniteMeasure s ↦ μ.map (Subtype.val : s → X)) :=
  FiniteMeasure.Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure _
    hs.isClosedEmbedding_subtypeVal

/-- Pullback to a closed subtype is continuous on measures concentrated there.
This is not global continuity of the restriction operation. -/
theorem continuousOn_comap_supported [NormalSpace X] {s : Set X} (hs : IsClosed s) :
    ContinuousOn (fun μ : FiniteMeasure X ↦ μ.comap (Subtype.val : s → X))
      {μ | μ sᶜ = 0} := by
  simpa only [Subtype.range_coe] using hs.isClosedEmbedding_subtypeVal.continuousOn_comap_finiteMeasure

end Narrow

/-- The previously identified singleton-restriction obstruction, checked in Lean. -/
theorem not_continuous_restrict_singleton :
    ¬ Continuous (fun μ : FiniteMeasure ℝ ↦ μ.restrict {0}) := by
  intro h
  have hc : Continuous (fun x : ℝ ↦ ((pointMass x).restrict {0}).mass) :=
    FiniteMeasure.continuous_mass.comp (h.comp continuous_pointMass)
  have hopen : IsOpen ({0} : Set ℝ) := by
    convert (isClosed_singleton : IsClosed ({0} : Set NNReal)).isOpen_compl.preimage hc using 1
    ext x
    change x = 0 ↔ ((pointMass x).restrict {0}).mass ≠ 0
    rw [FiniteMeasure.restrict_mass]
    by_cases hx : x = 0
    · subst x; simp [pointMass]
    · simp [pointMass, hx]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp)
  have hz : ε / 2 = 0 := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      using half_lt_self hε)
  linarith

end FiniteMeasureOps

namespace FinitePlan

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- First marginal, in the same finite-measure carrier as the plan. -/
noncomputable def first (α : FiniteMeasure (X × Y)) : FiniteMeasure X := α.map Prod.fst

/-- Second marginal, in the same finite-measure carrier as the plan. -/
noncomputable def second (α : FiniteMeasure (X × Y)) : FiniteMeasure Y := α.map Prod.snd

@[simp] theorem mass_first (α : FiniteMeasure (X × Y)) : (first α).mass = α.mass :=
  FiniteMeasureOps.mass_map α measurable_fst

@[simp] theorem mass_second (α : FiniteMeasure (X × Y)) : (second α).mass = α.mass :=
  FiniteMeasureOps.mass_map α measurable_snd

theorem first_apply (α : FiniteMeasure (X × Y)) {s : Set X} (hs : MeasurableSet s) :
    first α s = α (s ×ˢ univ) := by
  change (α.map Prod.fst) s = α (s ×ˢ univ)
  rw [FiniteMeasure.map_apply _ measurable_fst hs]
  congr 1
  ext p
  simp

theorem second_apply (α : FiniteMeasure (X × Y)) {s : Set Y} (hs : MeasurableSet s) :
    second α s = α (univ ×ˢ s) := by
  change (α.map Prod.snd) s = α (univ ×ˢ s)
  rw [FiniteMeasure.map_apply _ measurable_snd hs]
  congr 1
  ext p
  simp

@[simp] theorem first_swap (α : FiniteMeasure (X × Y)) : first (α.map Prod.swap) = second α :=
  FiniteMeasureOps.map_map α measurable_swap measurable_fst

@[simp] theorem second_swap (α : FiniteMeasure (X × Y)) : second (α.map Prod.swap) = first α :=
  FiniteMeasureOps.map_map α measurable_swap measurable_snd

theorem first_zero_iff (α : FiniteMeasure (X × Y)) : first α = 0 ↔ α = 0 := by
  rw [← FiniteMeasure.mass_zero_iff, mass_first, FiniteMeasure.mass_zero_iff]

theorem second_zero_iff (α : FiniteMeasure (X × Y)) : second α = 0 ↔ α = 0 := by
  rw [← FiniteMeasure.mass_zero_iff, mass_second, FiniteMeasure.mass_zero_iff]

section Narrow

variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [BorelSpace Y]
variable [SecondCountableTopologyEither X Y]

theorem continuous_first : Continuous (first : FiniteMeasure (X × Y) → FiniteMeasure X) :=
  FiniteMeasure.continuous_map continuous_fst

theorem continuous_second : Continuous (second : FiniteMeasure (X × Y) → FiniteMeasure Y) :=
  FiniteMeasure.continuous_map continuous_snd

end Narrow
end FinitePlan

variable {X : Type*} [MeasurableSpace X]

/-- Bridge the finite marginal API to the previously defined homogeneous endpoint constraints. -/
theorem homogeneousMarginalAt_first (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt 0 α = homogeneousMarginal (FinitePlan.first α) := by
  simp only [homogeneousMarginalAt, FinitePlan.first, ite_true, FiniteMeasure.toMeasure_map]

theorem homogeneousMarginalAt_second (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt 1 α = homogeneousMarginal (FinitePlan.second α) := by
  simp only [homogeneousMarginalAt, FinitePlan.second, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    ite_false, FiniteMeasure.toMeasure_map]

end EVIPaper
