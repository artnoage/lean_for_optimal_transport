module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PlanNormalization
public import EVIPaper.Found.M.HomogeneousCalculus
public import EVIPaper.Found.M.RadialMoments
public import EVIPaper.Found.M.FiniteGluing
public import EVIPaper.Found.G.PhysicalComplete

/-! Author: codex. Exact normalization identities for actual finite cone
plans. Only the positive selected-radius part retains its homogeneous
marginals and cost; apex pieces must be restored separately in gluing. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

namespace ConePair

variable {X : Type*} [MeasurableSpace X]

theorem measurable_coord (i : Fin 2) :
    Measurable (coord i : PhysicalCone X × PhysicalCone X → PhysicalCone X) := by
  change Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ if i = 0 then p.1 else p.2)
  by_cases hi : i = 0
  · simpa only [hi, ite_true] using
      (measurable_fst : Measurable (Prod.fst : PhysicalCone X × PhysicalCone X → PhysicalCone X))
  · simpa only [hi, ite_false] using
      (measurable_snd : Measurable (Prod.snd : PhysicalCone X × PhysicalCone X → PhysicalCone X))

omit [MeasurableSpace X] in
theorem coord_normalize (i j : Fin 2) (p : PhysicalCone X × PhysicalCone X) :
    coord j (normalize i p) = scale (radius (coord i p))⁻¹ (coord j p) := by
  by_cases hj : j = 0 <;> simp [coord, normalize, hj]

variable [MetricSpace X] [BorelSpace X]

theorem measurable_normalize (i : Fin 2) :
    Measurable (normalize i : PhysicalCone X × PhysicalCone X → PhysicalCone X × PhysicalCone X) :=
  (measurable_scale.comp
    ((measurable_radius.comp (measurable_coord i)).inv.prodMk measurable_fst)).prodMk
    (measurable_scale.comp
      ((measurable_radius.comp (measurable_coord i)).inv.prodMk measurable_snd))

/-- Normalization makes the selected ordinary marginal the unit lift of the
original homogeneous marginal. No optimality or finiteness is needed here. -/
theorem normalizeMeasure_marginal (i : Fin 2)
    (α : Measure (PhysicalCone X × PhysicalCone X)) :
    (normalizeMeasure i α).map (coord i) =
      (homogeneousMarginal (α.map (coord i))).map unitLift := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hw : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
      ENNReal.ofReal (radius (coord i p) ^ 2)) :=
    ((measurable_radius.comp (measurable_coord i)).pow_const 2).ennreal_ofReal
  have hfc : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ f (coord i p)) :=
    hf.comp (measurable_coord i)
  have hfn : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ f (coord i (normalize i p))) :=
    hfc.comp (measurable_normalize i)
  have hfu : Measurable (fun x : X ↦ f (unitLift x)) := hf.comp measurable_unitLift
  rw [normalizeMeasure, lintegral_map hf (measurable_coord i),
    lintegral_map hfc (measurable_normalize i),
    lintegral_withDensity_eq_lintegral_mul _ hw hfn,
    lintegral_map hf measurable_unitLift, lintegral_homogeneousMarginal _ hfu,
    lintegral_map (measurable_liftTest hfu) (measurable_coord i)]
  apply lintegral_congr
  intro p
  simpa only [Pi.mul_apply, coord_normalize] using weight_normalize_test f (coord i p)

/-- Both homogeneous marginals are those of the positive selected-radius
restriction. The selected zero-radius part is not asserted preserved. -/
theorem normalizeMeasure_homogeneous (i j : Fin 2)
    (α : Measure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginal ((normalizeMeasure i α).map (coord j)) =
      homogeneousMarginal ((α.restrict {p | 0 < radius (coord i p)}).map (coord j)) := by
  rw [normalizeMeasure, Measure.map_map (measurable_coord j) (measurable_normalize i)]
  simp_rw [Function.comp_def, coord_normalize]
  exact homogeneousMarginal_weighted_scale_inv α (measurable_coord j)
    (measurable_radius.comp (measurable_coord i)) (fun p ↦ radius_nonneg (coord i p))

/-- Simultaneous normalization preserves exactly the cost on the positive
selected-radius part, including arbitrary (possibly infinite) measures. -/
theorem normalizeMeasure_cost [SecondCountableTopology X] (i : Fin 2)
    (α : Measure (PhysicalCone X × PhysicalCone X)) :
    ∫⁻ p, cost p.1 p.2 ∂normalizeMeasure i α =
      ∫⁻ p in {p | 0 < radius (coord i p)}, cost p.1 p.2 ∂α := by
  have hw : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
      ENNReal.ofReal (radius (coord i p) ^ 2)) :=
    ((measurable_radius.comp (measurable_coord i)).pow_const 2).ennreal_ofReal
  have hfn : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
      cost (normalize i p).1 (normalize i p).2) := measurable_cost.comp (measurable_normalize i)
  have hs : MeasurableSet {p : PhysicalCone X × PhysicalCone X | 0 < radius (coord i p)} :=
    measurableSet_lt measurable_const (measurable_radius.comp (measurable_coord i))
  rw [normalizeMeasure, lintegral_map measurable_cost (measurable_normalize i),
    lintegral_withDensity_eq_lintegral_mul _ hw hfn]
  calc
    _ = ∫⁻ p, {p | 0 < radius (coord i p)}.indicator (fun p ↦ cost p.1 p.2) p ∂α := by
      apply lintegral_congr
      intro p
      by_cases hp : 0 < radius (coord i p)
      · change ENNReal.ofReal (radius (coord i p) ^ 2) *
          cost (scale (radius (coord i p))⁻¹ p.1) (scale (radius (coord i p))⁻¹ p.2) = _
        rw [cost_scale (inv_pos.mpr hp).le, ← mul_assoc,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        have heq : radius (coord i p) ^ 2 * ((radius (coord i p))⁻¹) ^ 2 = 1 := by field_simp
        rw [heq]
        simp [Set.indicator, hp]
      · have hz : radius (coord i p) = 0 :=
          le_antisymm (le_of_not_gt hp) (radius_nonneg _)
        simp [hz]
    _ = _ := lintegral_indicator hs _

end ConePair

variable {X : Type*} [MeasurableSpace X]

theorem homogeneousMarginalAt_add (i : Fin 2)
    (α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt i (α + β) = homogeneousMarginalAt i α + homogeneousMarginalAt i β := by
  change homogeneousMarginal (((α : Measure (PhysicalCone X × PhysicalCone X)) +
    (β : Measure (PhysicalCone X × PhysicalCone X))).map (ConePair.coord i)) = _
  rw [Measure.map_add _ _ (ConePair.measurable_coord i), homogeneousMarginal_add]
  rfl

theorem conePlanCost_add [Dist X] (α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    conePlanCost (α + β) = conePlanCost α + conePlanCost β :=
  lintegral_add_measure _ _ _

namespace AdmissiblePlan

variable [MetricSpace X] [BorelSpace X]
variable {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

omit [MetricSpace X] [BorelSpace X] in
theorem normalizeMeasure_finite (h : AdmissiblePlan μ ν α) (i : Fin 2) :
    IsFiniteMeasure (ConePair.normalizeMeasure i (α : Measure (PhysicalCone X × PhysicalCone X))) := by
  have hw : IsFiniteMeasure ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
      (fun p ↦ ENNReal.ofReal (radius (ConePair.coord i p) ^ 2))) := by
    fin_cases i
    · simpa [ConePair.coord] using h.withDensity_first_finite
    · simpa [ConePair.coord] using h.withDensity_second_finite
  unfold ConePair.normalizeMeasure
  infer_instance

/-- A finite normalization of the positive selected-radius part of an
admissible plan. It need not retain the other endpoint's apex-piece mass. -/
noncomputable def normalizedPlan (h : AdmissiblePlan μ ν α) (i : Fin 2) :
    FiniteMeasure (PhysicalCone X × PhysicalCone X) :=
  ⟨ConePair.normalizeMeasure i (α : Measure (PhysicalCone X × PhysicalCone X)),
    h.normalizeMeasure_finite i⟩

theorem normalizedPlan_first (h : AdmissiblePlan μ ν α) :
    FinitePlan.first (h.normalizedPlan 0) = μ.toFiniteMeasure.map unitLift := by
  apply FiniteMeasure.toMeasure_injective
  change (ConePair.normalizeMeasure 0 (α : Measure (PhysicalCone X × PhysicalCone X))).map
    (ConePair.coord 0) = (μ.toFiniteMeasure : Measure X).map unitLift
  rw [ConePair.normalizeMeasure_marginal]
  change (homogeneousMarginalAt 0 α).map unitLift = _
  rw [h.1]

theorem normalizedPlan_second (h : AdmissiblePlan μ ν α) :
    FinitePlan.second (h.normalizedPlan 1) = ν.toFiniteMeasure.map unitLift := by
  apply FiniteMeasure.toMeasure_injective
  change (ConePair.normalizeMeasure 1 (α : Measure (PhysicalCone X × PhysicalCone X))).map
    (ConePair.coord 1) = (ν.toFiniteMeasure : Measure X).map unitLift
  rw [ConePair.normalizeMeasure_marginal]
  change (homogeneousMarginalAt 1 α).map unitLift = _
  rw [h.2]

theorem normalizedPlan_homogeneous (h : AdmissiblePlan μ ν α) (i j : Fin 2) :
    homogeneousMarginalAt j (h.normalizedPlan i) =
      homogeneousMarginalAt j (α.restrict {p | 0 < radius (ConePair.coord i p)}) := by
  exact ConePair.normalizeMeasure_homogeneous i j (α : Measure (PhysicalCone X × PhysicalCone X))

theorem normalizedPlan_cost [SecondCountableTopology X] (h : AdmissiblePlan μ ν α) (i : Fin 2) :
    conePlanCost (h.normalizedPlan i) =
      conePlanCost (α.restrict {p | 0 < radius (ConePair.coord i p)}) := by
  exact ConePair.normalizeMeasure_cost i (α : Measure (PhysicalCone X × PhysicalCone X))

/-- Restoring the untouched zero-radius restriction recovers both original
homogeneous marginals. Its ordinary apex mass is not normalized to one. -/
theorem normalizedPlan_add_zero_admissible (h : AdmissiblePlan μ ν α) (i : Fin 2) :
    AdmissiblePlan μ ν (h.normalizedPlan i +
      α.restrict {p | 0 < radius (ConePair.coord i p)}ᶜ) := by
  have hs : MeasurableSet {p : PhysicalCone X × PhysicalCone X | 0 < radius (ConePair.coord i p)} :=
    measurableSet_lt measurable_const (measurable_radius.comp (ConePair.measurable_coord i))
  constructor
  · rw [homogeneousMarginalAt_add, h.normalizedPlan_homogeneous, ← homogeneousMarginalAt_add,
      FiniteMeasureOps.restrict_add_compl α hs]
    exact h.1
  · rw [homogeneousMarginalAt_add, h.normalizedPlan_homogeneous, ← homogeneousMarginalAt_add,
      FiniteMeasureOps.restrict_add_compl α hs]
    exact h.2

theorem normalizedPlan_add_zero_cost [SecondCountableTopology X]
    (h : AdmissiblePlan μ ν α) (i : Fin 2) :
    conePlanCost (h.normalizedPlan i + α.restrict {p | 0 < radius (ConePair.coord i p)}ᶜ) =
      conePlanCost α := by
  have hs : MeasurableSet {p : PhysicalCone X × PhysicalCone X | 0 < radius (ConePair.coord i p)} :=
    measurableSet_lt measurable_const (measurable_radius.comp (ConePair.measurable_coord i))
  rw [conePlanCost_add, h.normalizedPlan_cost, ← conePlanCost_add,
    FiniteMeasureOps.restrict_add_compl α hs]

end AdmissiblePlan

/-- The normalized positive parts have exactly the same ordinary middle
marginal and can be glued. Restoring the two apex pieces is a separate step. -/
theorem exists_gluing_normalized [MetricSpace X] [BorelSpace X] [CompleteSpace X]
    [SecondCountableTopology X] {μ₀ μ₁ μ₂ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan μ₁ μ₂ β) :
    ∃ γ : FiniteMeasure ((PhysicalCone X × PhysicalCone X) × PhysicalCone X),
      FinitePlan.first γ = hα.normalizedPlan 1 ∧
      γ.map (fun p ↦ (p.1.2, p.2)) = hβ.normalizedPlan 0 ∧ γ.mass = μ₁.toFiniteMeasure.mass := by
  obtain ⟨γ, hfirst, hsecond, hmass⟩ :=
    FinitePlan.exists_gluing (hα.normalizedPlan 1) (hβ.normalizedPlan 0)
      (by rw [hα.normalizedPlan_second, hβ.normalizedPlan_first])
  refine ⟨γ, hfirst, hsecond, ?_⟩
  rw [hmass, ← FinitePlan.mass_second, hα.normalizedPlan_second]
  exact FiniteMeasureOps.mass_map _ measurable_unitLift

end EVIPaper
