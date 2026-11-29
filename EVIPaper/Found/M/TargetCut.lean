module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ConeTestIntegrals

/-! Author: codex. Projecting the target of a finite cone plan onto a measurable set
preserves the first homogeneous marginal and restricts the second. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone
open scoped ENNReal

variable {X : Type*}

namespace PhysicalCone

/-- Keep the radius over the set and send every other point to the apex. -/
noncomputable def keepOver (s : Set X) (p : PhysicalCone X) : PhysicalCone X := by
  classical
  exact p.raw.elim (fun _ ↦ apex) (fun q ↦ if q.1 ∈ s then positive q else apex)

/-- The radius over a set, zero at the apex and over the complementary set. -/
noncomputable def radiusOver (s : Set X) : PhysicalCone X → ℝ :=
  linearTest (s.indicator (fun _ ↦ 1))

theorem radiusOver_nonneg (s : Set X) (p : PhysicalCone X) : 0 ≤ radiusOver s p := by
  apply (linearTest_mem (f := s.indicator (fun _ ↦ (1 : ℝ))) _ p).1
  intro x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx, Set.mem_Icc]

theorem measurable_keepOver [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    Measurable (keepOver s) := by
  classical
  exact (measurable_const.sumElim (measurable_positive.ite
    (measurable_fst hs) measurable_const)).comp measurableEquiv.measurable

theorem measurable_radiusOver [MeasurableSpace X] {s : Set X} (hs : MeasurableSet s) :
    Measurable (radiusOver s) :=
  measurable_linearTest (measurable_const.indicator hs)

private theorem liftTest_keepOver (s : Set X) (f : X → ℝ≥0∞) (p : PhysicalCone X) :
    liftTest f (keepOver s p) = liftTest (s.indicator f) p := by
  classical
  rcases p with ⟨u | q⟩
  · rfl
  · by_cases hx : q.1 ∈ s <;> simp [keepOver, liftTest, positive, apex, Set.indicator, hx]

end PhysicalCone

variable [MeasurableSpace X]

/-- Sending discarded positive-radius points to the apex restricts the homogeneous marginal. -/
theorem homogeneousMarginal_keepOver {s : Set X} (hs : MeasurableSet s)
    (β : Measure (PhysicalCone X)) :
    homogeneousMarginal (β.map (keepOver s)) = (homogeneousMarginal β).restrict s := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf)
    (measurable_keepOver hs), ← lintegral_indicator hs,
    lintegral_homogeneousMarginal _ (hf.indicator hs)]
  exact lintegral_congr (liftTest_keepOver s f)

/-- Keep the source of a plan and restrict its target without making any choice of base point. -/
theorem AdmissiblePlan.keepTarget {s : Set X} (hs : MeasurableSet s) {μ ν : HKMeasure X}
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hα : AdmissiblePlan μ ν α) :
    AdmissiblePlan μ ⟨ν.toFiniteMeasure.restrict s⟩
      (α.map (fun p ↦ (p.1, keepOver s p.2))) := by
  let β : Measure (PhysicalCone X × PhysicalCone X) := α
  have hm : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ (p.1, keepOver s p.2)) :=
    measurable_fst.prodMk ((measurable_keepOver hs).comp measurable_snd)
  constructor
  · change homogeneousMarginal ((β.map _).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hm]
    exact hα.1
  · change homogeneousMarginal ((β.map _).map Prod.snd) = _
    rw [Measure.map_map measurable_snd hm]
    change homogeneousMarginal (β.map (keepOver s ∘ Prod.snd)) = _
    rw [← Measure.map_map (measurable_keepOver hs) measurable_snd, homogeneousMarginal_keepOver hs]
    exact congrArg (fun m : Measure X ↦ m.restrict s) hα.2

/-- The squared radius over a set integrates to the endpoint's mass on that set. -/
theorem lintegral_coord_radiusOver_sq {s : Set X} (hs : MeasurableSet s) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    (∫⁻ p, ENNReal.ofReal (radiusOver s (ConePair.coord i p) ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X))) = homogeneousMarginalAt i α s := by
  rw [radiusOver, lintegral_coord_linearTest_sq i α (measurable_const.indicator hs)]
  have heq (x : X) : ENNReal.ofReal ((s.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) =
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  simp_rw [heq]
  simp [lintegral_indicator hs]

end EVIPaper
