module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeOptimality

/-! codex. The two uniqueness conclusions of LMS23 Theorem 5.2 distinguish a map to the
physical cone from a finite measure on the graph. Both survive changes on a source-null set. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped NNReal

variable {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
  {μ ν : FiniteMeasure E} {T S : E → E} {q p : E → ℝ≥0}

/-- The transport and growth attain the HK cost, determine the unique optimal cone map, and
the unique ordinary LET minimizing measure is the graph image of its first marginal. -/
structure IsUniqueMongeSolution (μ ν : FiniteMeasure E) (T : E → E) (q : E → ℝ≥0) :
    Prop extends IsOptimalMongePair μ ν T q where
  cone_unique : ∀ {S : E → E} {p : E → ℝ≥0}, IsOptimalMongePair μ ν S p →
    (fun x ↦ ConeCoordinates.project (S x, p x)) =ᵐ[μ.toMeasure]
      (fun x ↦ ConeCoordinates.project (T x, q x))
  unique_graph_plan : ∃ η : FiniteMeasure (E × E),
    (∀ π : FiniteMeasure (E × E), objective μ ν η ≤ objective μ ν π) ∧
    η.toMeasure = η.toMeasure.fst.map (fun x ↦ (x, T x)) ∧
    ∀ π : FiniteMeasure (E × E), (∀ θ : FiniteMeasure (E × E),
      objective μ ν π ≤ objective μ ν θ) → π = η

/-- A source-null change also preserves the graph image. A finite-cost minimizing plan
has first marginal absolutely continuous with respect to the source. -/
theorem IsUniqueMongeSolution.of_congr_ae (h : IsUniqueMongeSolution μ ν T q)
    (hT : T =ᵐ[μ.toMeasure] S) (hq : q =ᵐ[μ.toMeasure] p) :
    IsUniqueMongeSolution μ ν S p := by
  refine ⟨h.toIsOptimalMongePair.of_congr_ae hT hq, ?_, ?_⟩
  · intro T' q' k
    apply (h.cone_unique k).trans
    filter_upwards [hT, hq] with x h₁ h₂
    rw [h₁, h₂]
  · obtain ⟨η, hmin, hg, huniq⟩ := h.unique_graph_plan
    have hm := (marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)).1
    refine ⟨η, hmin, hg.trans (Measure.map_congr ?_), huniq⟩
    filter_upwards [hm.ae_le hT] with x hx
    exact Prod.ext rfl hx

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ ν : FiniteMeasure H} {τ : ℝ} {f g : H → EReal} {D : Set H}

/-- An optimal logarithmic pair with regular active source and no far target gives both
forms of uniqueness for its first-order Monge map. -/
theorem IsBorelOptimalDualPair.uniqueMongeSolution_logMonge
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (mD : MeasurableSet D)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D)
    (hfar : ν.toMeasure (farSupport ν μ) = 0) :
    IsUniqueMongeSolution μ ν (logMongeTarget τ f D) (logMongeGrowth τ f D) := by
  refine ⟨h.isOptimalMongePair_logMonge hτ mD hD hreg hfar,
    fun k ↦ h.ae_cone_eq_logMonge_of_optimal hτ hD hreg hfar k, ?_⟩
  obtain ⟨η, hη, _, huniq⟩ := h.existsUnique_minimizing_plan_eq_logMongeGraph hτ mD hD hreg
  exact ⟨η, hη, measure_eq_graphMap_of_ae (measurable_logMongeTarget τ f mD)
    (h.ae_logMongeTarget_of_minimizes hτ hD hreg hη), huniq⟩

end Hilbert

end EVIPaper.LogEntropyTransport
