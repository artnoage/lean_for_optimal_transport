module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTightContact
public import EVIPaper.Found.M.TransportGrowth
import Mathlib.Tactic

/-! codex. A LET measure carried by a measurable graph is determined by its source marginal.
The mass of a transport–growth pushforward gives the exact squared-amplitude integral. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- A measure carried by the graph of a measurable map equals the graph pushforward of its
first marginal. No assumptions on the topology or on the measure's mass are needed. -/
theorem measure_eq_graphMap_of_ae {η : Measure (X × X)} {T : X → X}
    (hT : Measurable T) (hgraph : ∀ᵐ z ∂η, z.2 = T z.1) :
    η = η.fst.map (fun x ↦ (x, T x)) := by
  change η = (η.map Prod.fst).map (fun x ↦ (x, T x))
  have mgraph : Measurable (fun x : X ↦ (x, T x)) := measurable_id.prodMk hT
  rw [Measure.map_map mgraph measurable_fst]
  calc
    η = η.map id := Measure.map_id.symm
    _ = η.map ((fun x ↦ (x, T x)) ∘ Prod.fst) := by
      apply Measure.map_congr
      filter_upwards [hgraph] with z hz
      exact Prod.ext rfl hz

private theorem lintegral_sq_of_transportGrowthMeasure_eq {μ ν : FiniteMeasure X}
    {T : X → X} {q : X → ℝ≥0} (hT : Measurable T)
    (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    (∫⁻ x, (q x : ℝ≥0∞) ^ 2 ∂μ.toMeasure) = ν.toMeasure univ := by
  rw [← hpush, transportGrowthMeasure, Measure.map_apply hT MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- Any feasible measurable pair between finite endpoints has square-integrable growth. -/
theorem integrable_sq_of_transportGrowthMeasure_eq {μ ν : FiniteMeasure X}
    {T : X → X} {q : X → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure := by
  have hi := lintegral_sq_of_transportGrowthMeasure_eq hT hpush
  have h := integrable_toReal_of_lintegral_ne_top (hq.coe_nnreal_ennreal.pow_const 2).aemeasurable
    (hi.trans_ne (measure_ne_top _ _))
  simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal] using h

/-- The integral of the squared growth of a feasible map equals the target mass. -/
theorem integral_sq_of_transportGrowthMeasure_eq {μ ν : FiniteMeasure X}
    {T : X → X} {q : X → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ.toMeasure T q = ν.toMeasure) :
    (∫ x, (q x : ℝ) ^ 2 ∂μ.toMeasure) = ν.toMeasure.real univ := by
  have h := integral_toReal (hq.coe_nnreal_ennreal.pow_const 2).aemeasurable
    (μ := μ.toMeasure) (Eventually.of_forall fun x ↦ (ENNReal.pow_lt_top (by finiteness : (q x : ℝ≥0∞) < ⊤)))
  rw [lintegral_sq_of_transportGrowthMeasure_eq hT hpush] at h
  simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal, measureReal_def] using h

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}

/-- A graph-supported optimizer is exactly the graph image of the optimal weighted source. -/
theorem graphPlan_eq_of_minimizes (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (η : FiniteMeasure (X × X)) (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π)
    {T : X → X} (hT : Measurable T) (hgraph : ∀ᵐ z ∂η.toMeasure, z.2 = T z.1) :
    η.toMeasure = (μ.toMeasure.withDensity (fun x ↦ dualSourceFactor τ (f x))).map (fun x ↦ (x, T x)) := by
  rw [(h.marginals_and_finite_contact hτ η hmin).1]
  exact measure_eq_graphMap_of_ae hT hgraph

/-- The same graph is obtained from the active part of the source, as in LMS23 Corollary 3.5. -/
theorem graphPlan_eq_active_of_minimizes (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (η : FiniteMeasure (X × X)) (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π)
    {T : X → X} (hT : Measurable T) (hgraph : ∀ᵐ z ∂η.toMeasure, z.2 = T z.1) :
    η.toMeasure = ((μ.toMeasure.restrict (activeSupport μ ν)).withDensity
      (fun x ↦ dualSourceFactor τ (f x))).map (fun x ↦ (x, T x)) := by
  have hm := (h.marginals_and_finite_contact hτ η hmin).1
  have ha : ∀ᵐ x ∂η.toMeasure.fst, x ∈ activeSupport μ ν :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_activeSupport μ.toMeasure ν.toMeasure)).mpr
      ((ae_mem_activeSupports_of_objective_ne_top (objective_ne_top_of_minimizes hmin)).mono
        fun _ hz ↦ hz.1)
  rw [← restrict_withDensity (measurableSet_activeSupport μ.toMeasure ν.toMeasure), hm,
    Measure.restrict_eq_self_of_ae_mem ha]
  exact measure_eq_graphMap_of_ae hT hgraph

/-- Two LET minimizers carried by the same graph coincide. -/
theorem eq_of_minimizes_on_graph (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    {η π : FiniteMeasure (X × X)}
    (hη : ∀ θ : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν θ)
    (hπ : ∀ θ : FiniteMeasure (X × X), objective μ ν π ≤ objective μ ν θ)
    {T : X → X} (hT : Measurable T) (hgη : ∀ᵐ z ∂η.toMeasure, z.2 = T z.1)
    (hgπ : ∀ᵐ z ∂π.toMeasure, z.2 = T z.1) : η = π := by
  exact FiniteMeasure.toMeasure_injective ((graphPlan_eq_of_minimizes h hτ η hη hT hgη).trans
    (graphPlan_eq_of_minimizes h hτ π hπ hT hgπ).symm)

end EVIPaper.LogEntropyTransport
