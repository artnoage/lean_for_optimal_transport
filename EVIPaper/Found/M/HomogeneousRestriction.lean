module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.TargetCut

/-! codex. Restricting a cone plan to an event restricts a homogeneous marginal
when event membership agrees at every positive-radius point almost surely. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The homogeneous integral of a base observable can be tested on the corresponding
coordinate of the original finite plan. -/
theorem lintegral_homogeneousMarginalAt (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂homogeneousMarginalAt i α) =
      ∫⁻ z, liftTest f (ConePair.coord i z) ∂(α : Measure _) := by
  change (∫⁻ x, f x ∂homogeneousMarginal ((α : Measure _).map (ConePair.coord i))) = _
  rw [lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) (ConePair.measurable_coord i)]

/-- An apex has zero homogeneous weight, so the agreement condition only ranges
over positive-radius coordinates. -/
theorem homogeneousMarginalAt_restrict_of_ae (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {C : Set (PhysicalCone X × PhysicalCone X)} (hC : MeasurableSet C)
    {S : Set X} (hS : MeasurableSet S)
    (h : ∀ᵐ z ∂(α : Measure _), ∀ q : X × Ioi (0 : ℝ),
      ConePair.coord i z = positive q → (z ∈ C ↔ q.1 ∈ S)) :
    homogeneousMarginalAt i (α.restrict C) = (homogeneousMarginalAt i α).restrict S := by
  classical
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginalAt i _ hf, FiniteMeasure.restrict_measure_eq,
    ← lintegral_indicator hC, ← lintegral_indicator hS, lintegral_homogeneousMarginalAt i _ (hf.indicator hS)]
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  rcases he : ConePair.coord i z with ⟨u | q⟩
  · by_cases hc : z ∈ C <;> simp [Set.indicator, hc, he, liftTest]
  · have hm := hz q he
    by_cases hc : z ∈ C
    · simp [Set.indicator, hc, hm.mp hc, he, liftTest]
    · simp [Set.indicator, hc, mt hm.mpr hc, liftTest]

end EVIPaper
