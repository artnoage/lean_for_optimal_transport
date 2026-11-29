module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeActive
public import EVIPaper.Found.E.LETMongeCoordinates
public import EVIPaper.Found.E.LETMongeExistence
public import EVIPaper.Found.E.LETMongeProblem
public import EVIPaper.Found.E.LETMongeUniqueness

/-! codex. The first-order Monge solution in LMS23, Corollary 3.5.
A differentiability set carrying the active source determines the unique minimizing LET
plan. If the target has no far mass, the explicit transport and growth minimize the
Monge problem. The cone-valued solution is unique among all source-measurable pairs. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ ν : FiniteMeasure E} {τ : ℝ} {f g : E → EReal} {D : Set E}

/-- The source potential is finite in a neighborhood of each selected point and its real
representative is Fréchet differentiable there. -/
def LogMongeRegularOn (f : E → EReal) (D : Set E) : Prop :=
  ∀ x ∈ D, (∀ᶠ z in 𝓝 x, f z ≠ ⊤ ∧ f z ≠ ⊥) ∧
    DifferentiableAt ℝ (fun z ↦ (f z).toReal) x

/-- Every minimizing ordinary LET plan is concentrated on the graph determined by the
source gradient. The far-target assumption is unnecessary for this statement. -/
theorem IsBorelOptimalDualPair.ae_logMongeTarget_of_minimizes
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D)
    {η : FiniteMeasure (E × E)}
    (hmin : ∀ π : FiniteMeasure (E × E), objective μ ν η ≤ objective μ ν π) :
    ∀ᵐ z ∂η.toMeasure, z.2 = logMongeTarget τ f D z.1 := by
  obtain ⟨hm, hn⟩ := marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)
  let γ : OrdinaryPlan μ ν := ⟨η, hm, hn⟩
  have hd := ae_mem_source_set_of_minimizes hD γ (fun π ↦ hmin π.1)
  have hc := (h.marginals_and_finite_contact hτ η hmin).2.2
  filter_upwards [hd, hc] with z hx hz
  exact eq_logMongeTarget_of_mem_logFiniteContact hτ hx (hreg z.1 hx).1 (hreg z.1 hx).2
    h.admissible hz

/-- The minimizing finite LET measure exists, is exactly the graph image of the weighted
active source, and is unique among all minimizing finite measures. -/
theorem IsBorelOptimalDualPair.existsUnique_minimizing_plan_eq_logMongeGraph
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (mD : MeasurableSet D)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D) :
    ∃ η : FiniteMeasure (E × E),
      (∀ π : FiniteMeasure (E × E), objective μ ν η ≤ objective μ ν π) ∧
      η.toMeasure = ((μ.toMeasure.restrict (activeSupport μ ν)).withDensity
        (fun x ↦ dualSourceFactor τ (f x))).map (fun x ↦ (x, logMongeTarget τ f D x)) ∧
      ∀ π : FiniteMeasure (E × E), (∀ θ : FiniteMeasure (E × E),
        objective μ ν π ≤ objective μ ν θ) → π = η := by
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  have hT := measurable_logMongeTarget τ f mD
  have hgraph := h.ae_logMongeTarget_of_minimizes hτ hD hreg hmin
  refine ⟨γ.1, hmin, graphPlan_eq_active_of_minimizes h hτ γ.1 hmin hT hgraph, ?_⟩
  intro π hπ
  exact eq_of_minimizes_on_graph h hτ hπ hmin hT
    (h.ae_logMongeTarget_of_minimizes hτ hD hreg hπ) hgraph

private theorem IsBorelOptimalDualPair.ae_logMongeGrowth_calibrated
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) :
    ∀ᵐ x ∂μ.toMeasure, (logMongeGrowth τ f D x : ℝ) *
      hopfLaxCos (dist x (logMongeTarget τ f D x)) = (dualSourceFactor τ (f x)).toReal := by
  filter_upwards [h.ae_sourceFactor_zero_off hτ γ hmin hD] with x hx
  by_cases hd : x ∈ D
  · exact logMongeGrowth_mul_hopfLaxCos hd
  · simp [logMongeGrowth_of_notMem hd, hx hd]

/-- The ratio of the two density factors recovers squared growth source-almost
everywhere. Extended nonnegative multiplication also covers zero source growth. -/
theorem IsBorelOptimalDualPair.ae_logMongeGrowth_sq_eq_ratio
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (mD : MeasurableSet D)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D) :
    ∀ᵐ x ∂μ.toMeasure, (logMongeGrowth τ f D x : ℝ≥0∞) ^ 2 =
      dualSourceFactor τ (f x) / dualTargetFactor τ (g (logMongeTarget τ f D x)) := by
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  simpa only [div_eq_mul_inv] using ae_growth_sq_eq_source_mul_inv_target_of_minimizes h hτ γ.1
    hmin (measurable_logMongeTarget τ f mD) (h.ae_logMongeTarget_of_minimizes hτ hD hreg hmin)
    (Eventually.of_forall (dist_logMongeTarget_lt τ f D))
    (h.ae_logMongeGrowth_calibrated hτ γ (fun π ↦ hmin π.1) hD)

/-- If the target has no far mass, the Borel gradient map and growth realize the
prescribed weighted image and the squared HK cost, hence solve the Monge problem. -/
theorem IsBorelOptimalDualPair.isOptimalMongePair_logMonge
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (mD : MeasurableSet D)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D)
    (hfar : ν.toMeasure (farSupport ν μ) = 0) :
    IsOptimalMongePair μ ν (logMongeTarget τ f D) (logMongeGrowth τ f D) := by
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  have hT := measurable_logMongeTarget τ f mD
  have hq := measurable_logMongeGrowth τ h.measurable_source mD
  have hB := (h.farTarget_null_iff_factor_ne_zero hτ γ (fun π ↦ hmin π.1)).mp hfar
  have hm := monge_push_and_cost_of_minimizes h hτ γ.1 hmin hT hq
    (h.ae_logMongeTarget_of_minimizes hτ hD hreg hmin) hB
    (Eventually.of_forall (dist_logMongeTarget_lt τ f D))
    (h.ae_logMongeGrowth_calibrated hτ γ (fun π ↦ hmin π.1) hD)
  exact ⟨hT.aemeasurable, hq.aemeasurable, hm.1, hm.2.2⟩

/-- Growth is unique source-almost everywhere. The location of each positive radius is
also unique. This includes competitors measurable for the completed source measure. -/
theorem IsBorelOptimalDualPair.ae_eq_logMonge_of_optimal
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D)
    (hfar : ν.toMeasure (farSupport ν μ) = 0) {T : E → E} {q : E → ℝ≥0}
    (k : IsOptimalMongePair μ ν T q) :
    q =ᵐ[μ.toMeasure] logMongeGrowth τ f D ∧
      (∀ᵐ x ∂μ.toMeasure, 0 < logMongeGrowth τ f D x → T x = logMongeTarget τ f D x) := by
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  obtain ⟨S, p, hS, hp, hTS, hqp, kp⟩ := k.measurableRepresentatives
  have hB := (h.farTarget_null_iff_factor_ne_zero hτ γ (fun π ↦ hmin π.1)).mp hfar
  have hpush : transportGrowth μ S p kp.integrable_sq = ν :=
    FiniteMeasure.toMeasure_injective kp.weightedImage
  obtain ⟨hq, ht⟩ := h.ae_monge_unique_of_calibrated hτ hB hS hp kp.integrable_sq hpush kp.cost_eq
    (h.ae_sourceFactor_zero_off hτ γ (fun π ↦ hmin π.1) hD)
    (fun x hx _ hc ↦ eq_logMongeTarget_of_mem_logFiniteContact hτ hx (hreg x hx).1
      (hreg x hx).2 h.admissible hc)
    (h.ae_logMongeGrowth_calibrated hτ γ (fun π ↦ hmin π.1) hD)
    (Eventually.of_forall fun x _ ↦ dist_logMongeTarget_lt τ f D x)
  refine ⟨hqp.trans hq, ?_⟩
  filter_upwards [hTS, ht] with x he hx using fun hpos ↦ he.trans (hx hpos)

/-- On the physical cone all optimal maps agree source-almost everywhere, including the
apex on the zero-growth set. -/
theorem IsBorelOptimalDualPair.ae_cone_eq_logMonge_of_optimal
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) (hreg : LogMongeRegularOn f D)
    (hfar : ν.toMeasure (farSupport ν μ) = 0) {T : E → E} {q : E → ℝ≥0}
    (k : IsOptimalMongePair μ ν T q) :
    (fun x ↦ ConeCoordinates.project (T x, q x)) =ᵐ[μ.toMeasure]
      (fun x ↦ ConeCoordinates.project (logMongeTarget τ f D x, logMongeGrowth τ f D x)) := by
  obtain ⟨hq, ht⟩ := h.ae_eq_logMonge_of_optimal hτ hD hreg hfar k
  filter_upwards [hq, ht] with x hr hx
  rw [hr]
  rcases eq_zero_or_pos (logMongeGrowth τ f D x) with hz | hp
  · simp [hz, ConeCoordinates.project]
  · rw [hx hp]

end EVIPaper.LogEntropyTransport
