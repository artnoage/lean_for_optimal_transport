module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETLiftSplit

/-! codex. The completed inverse-density lift has strict short-pair support away
from its two apex legs. Finite ordinary objective suffices, including on an empty base. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- Any finite-objective ordinary plan lifts to strictly short positive pairs and pure
apex legs. This includes the cutoff angle π/2 in the pure-reaction case. -/
theorem ae_conePlanOfOrdinary_apex_or_short_of_objective_ne_top
    {γ : FiniteMeasure (X × X)} (hfin : objective μ ν γ ≠ ⊤) :
    ∀ᵐ z ∂(conePlanOfOrdinary μ ν γ).toMeasure,
      z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X := by
  have hm : MeasurableSet {z : PhysicalCone X × PhysicalCone X |
      z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X} := by
    simp_rw [← radius_eq_zero_iff]
    exact (measurableSet_eq_fun (measurable_radius.comp measurable_fst) measurable_const).union
      ((measurableSet_eq_fun (measurable_radius.comp measurable_snd) measurable_const).union
        ConePair.measurableSet_shortPairs)
  simp only [conePlanOfOrdinary, apexSplitPlan, FiniteMeasure.toMeasure_add,
    FiniteMeasure.toMeasure_map, ae_add_measure_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply (ae_map_iff (measurable_inversePair μ ν γ).aemeasurable hm).mpr
    filter_upwards [ae_dist_lt_of_objective_ne_top hfin] with z hz
    exact Or.inr (Or.inr ((ConePair.positive_mem_shortPairs_iff _ _).mpr hz))
  · apply (ae_map_iff (measurable_unitLift.prodMk measurable_const).aemeasurable hm).mpr
    exact ae_of_all _ fun _ ↦ Or.inr (Or.inl rfl)
  · apply (ae_map_iff (measurable_const.prodMk measurable_unitLift).aemeasurable hm).mpr
    exact ae_of_all _ fun _ ↦ Or.inl rfl

/-- The specific optimal physical cone plan obtained from any ordinary LET minimizer
may therefore be interpolated using only apex rays and strictly short base segments. -/
theorem ae_conePlanOfOrdinary_apex_or_short (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂(conePlanOfOrdinary μ ν γ.1).toMeasure,
      z.1 = apex ∨ z.2 = apex ∨ z ∈ ConePair.shortPairs X :=
  ae_conePlanOfOrdinary_apex_or_short_of_objective_ne_top
    (objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).mp hmin))

end EVIPaper.LogEntropyTransport
