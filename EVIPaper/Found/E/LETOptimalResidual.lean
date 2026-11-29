module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities

/-!
# Singular endpoint remainders of an optimal ordinary LET plan

codex. Each endpoint splits into its restrictions to the active and the far support.
For an optimal plan these are the absolutely continuous and singular parts relative to
the corresponding ordinary marginal.
-/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

private theorem singularPart_eq_restrict_compl_of_equivalent {μ m : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure m] {S : Set X} (hS : MeasurableSet S)
    (hm : m ≪ μ.restrict S) (hμ : μ.restrict S ≪ m) : μ.singularPart m = μ.restrict Sᶜ := by
  apply (Measure.eq_singularPart (Measure.measurable_rnDeriv (μ.restrict S) m) _ _).symm
  · refine ⟨S, hS, ?_, hm ?_⟩
    · simp [Measure.restrict_apply hS]
    · simp [Measure.restrict_apply hS.compl]
  · rw [Measure.withDensity_rnDeriv_eq _ _ hμ, add_comm, Measure.restrict_add_restrict_compl hS]

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [BorelSpace X] in
/-- Restricting the endpoint to the complement of its active support gives exactly the
far-support restriction because the topological support has full endpoint measure. -/
theorem restrict_compl_activeSupport_eq_farSupport (μ ν : Measure X) :
    μ.restrict (activeSupport μ ν)ᶜ = μ.restrict (farSupport μ ν) := by
  apply Measure.restrict_congr_set
  filter_upwards [μ.support_mem_ae] with x hx
  simp only [mem_compl_iff, activeSupport, farSupport, mem_inter_iff, mem_sdiff, hx, true_and]

variable {μ ν : FiniteMeasure X}

/-- For every ordinary LET optimum, the singular part of each endpoint relative to the
corresponding marginal is its restriction to the far support. -/
theorem singularParts_eq_restrict_farSupport_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    μ.toMeasure.singularPart γ.1.toMeasure.fst = μ.toMeasure.restrict (farSupport μ ν) ∧
      ν.toMeasure.singularPart γ.1.toMeasure.snd = ν.toMeasure.restrict (farSupport ν μ) := by
  obtain ⟨⟨hm₀, ha₀⟩, ⟨hm₁, ha₁⟩⟩ := marginals_equivalent_activeSupport_of_minimizes γ hmin
  have at_endpoint (a b m : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure m]
      (hm : m ≪ a.restrict (activeSupport a b)) (ha : a.restrict (activeSupport a b) ≪ m) :
      a.singularPart m = a.restrict (farSupport a b) :=
    (singularPart_eq_restrict_compl_of_equivalent (μ := a) (m := m) (S := activeSupport a b)
      (measurableSet_activeSupport a b) hm ha).trans (restrict_compl_activeSupport_eq_farSupport a b)
  exact ⟨at_endpoint μ.toMeasure ν.toMeasure γ.1.toMeasure.fst hm₀ ha₀,
    at_endpoint ν.toMeasure μ.toMeasure γ.1.toMeasure.snd hm₁ ha₁⟩

omit [BorelSpace X] in
/-- Positive opposite mass in an open ball about each support point rules out far points.
The common radius can equal π/2 because the balls are open. -/
theorem farSupport_eq_empty_of_positive_balls (μ ν : Measure X) {r : ℝ} (hr : r ≤ Real.pi / 2)
    (hball : ∀ x ∈ μ.support, 0 < ν (Metric.ball x r)) : farSupport μ ν = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hfar⟩
  obtain ⟨y, hy, hs⟩ := ν.nonempty_inter_support_of_pos (hball x hx)
  apply hfar (Metric.mem_thickening_iff.mpr ⟨y, hs, ?_⟩)
  exact (dist_comm x y).trans_lt ((Metric.mem_ball.mp hy).trans_le hr)

/-- Both residuals vanish when each endpoint gives positive mass to an open ball of
radius at most π/2 about every point of the opposite support. -/
theorem singularParts_eq_zero_of_positive_balls (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {r₀ r₁ : ℝ} (hr₀ : r₀ ≤ Real.pi / 2) (hr₁ : r₁ ≤ Real.pi / 2)
    (hν : ∀ x ∈ μ.toMeasure.support, 0 < ν.toMeasure (Metric.ball x r₀))
    (hμ : ∀ y ∈ ν.toMeasure.support, 0 < μ.toMeasure (Metric.ball y r₁)) :
    μ.toMeasure.singularPart γ.1.toMeasure.fst = 0 ∧ ν.toMeasure.singularPart γ.1.toMeasure.snd = 0 := by
  simpa only [farSupport_eq_empty_of_positive_balls μ.toMeasure ν.toMeasure hr₀ hν,
    farSupport_eq_empty_of_positive_balls ν.toMeasure μ.toMeasure hr₁ hμ, Measure.restrict_empty] using
    singularParts_eq_restrict_farSupport_of_minimizes γ hmin

end EVIPaper.LogEntropyTransport
