module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.PlanNormalization

/-! Author: codex. Apex padding and the zero-radius restrictions used to
restore both discarded parts of a homogeneous gluing construction. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- A constant apex map contributes no homogeneous marginal, for any source space. -/
theorem homogeneousMarginal_const_apex (β : Measure Ω) :
    homogeneousMarginal (β.map (fun _ ↦ (apex : PhysicalCone X))) = 0 := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) measurable_const]
  simp

theorem homogeneousMarginalAt_const_apex (i : Fin 2) (β : FiniteMeasure Ω) :
    homogeneousMarginalAt i (β.map (fun _ ↦ ((apex : PhysicalCone X), apex))) = 0 := by
  change homogeneousMarginal (((β : Measure Ω).map
    (fun _ ↦ ((apex : PhysicalCone X), apex))).map (ConePair.coord i)) = 0
  rw [Measure.map_map (ConePair.measurable_coord i) measurable_const]
  simpa only [Function.comp_def, ConePair.coord, ite_self] using
    (homogeneousMarginal_const_apex (X := X) (β : Measure Ω))

/-- Ordinary mass placed at the two apexes has zero cost. -/
theorem conePlanCost_const_apex [Dist X] (β : FiniteMeasure Ω) :
    conePlanCost (β.map (fun _ ↦ ((apex : PhysicalCone X), apex))) = 0 := by
  apply le_antisymm ?_ bot_le
  change (∫⁻ p, cost p.1 p.2 ∂(β : Measure Ω).map
    (fun _ ↦ ((apex : PhysicalCone X), apex))) ≤ 0
  calc
    _ ≤ ∫⁻ _ : Ω, cost (apex : PhysicalCone X) apex ∂(β : Measure Ω) :=
      lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2)
        (measurable_const : Measurable (fun _ : Ω ↦ ((apex : PhysicalCone X), apex))).aemeasurable
    _ = 0 := by simp [cost]

theorem AdmissiblePlan.add_const_apex {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (h : AdmissiblePlan μ ν α)
    (β : FiniteMeasure Ω) :
    AdmissiblePlan μ ν (α + β.map (fun _ ↦ ((apex : PhysicalCone X), apex))) := by
  constructor
  · rw [homogeneousMarginalAt_add, homogeneousMarginalAt_const_apex, add_zero]
    exact h.1
  · rw [homogeneousMarginalAt_add, homogeneousMarginalAt_const_apex, add_zero]
    exact h.2

/-- On the complementary selected-radius restriction, that coordinate is the apex a.e. -/
theorem ConePair.ae_apex_on_zero (i : Fin 2) (α : Measure (PhysicalCone X × PhysicalCone X)) :
    ∀ᵐ p ∂α.restrict {p | 0 < radius (coord i p)}ᶜ, coord i p = apex := by
  have hs : MeasurableSet {p : PhysicalCone X × PhysicalCone X | 0 < radius (coord i p)} :=
    measurableSet_lt measurable_const (measurable_radius.comp (measurable_coord i))
  filter_upwards [ae_restrict_mem hs.compl] with p hp
  exact (radius_eq_zero_iff _).mp (le_antisymm (le_of_not_gt hp) (radius_nonneg _))

end EVIPaper
