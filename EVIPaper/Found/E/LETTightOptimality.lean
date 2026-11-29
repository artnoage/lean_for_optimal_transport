module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTightDomains
public import EVIPaper.Found.G.LETLogTransforms

/-! codex. Simultaneously tight optimal potentials for finite endpoints at every positive
scale, with the repaired support and domain conclusions of LMS23 Theorem 3.3(1). -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
  {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}

/-- An optimal Borel pair whose two logarithmic potentials are each other's short-cost transforms. -/
structure IsTightOptimalDualPair (μ ν : FiniteMeasure X) (τ : ℝ) (f g : X → EReal) : Prop
    extends IsBorelOptimalDualPair μ ν τ f g where
  source_tight : f = logBackward τ g
  target_tight : g = logForward τ f

theorem IsTightOptimalDualPair.semicontinuous (h : IsTightOptimalDualPair μ ν τ f g) :
    LowerSemicontinuous f ∧ UpperSemicontinuous g :=
  ⟨h.source_tight ▸ lowerSemicontinuous_logBackward τ g, h.target_tight ▸ upperSemicontinuous_logForward τ f⟩

/-- A tight optimal pair has open one-sided domains. Its other two domains have full endpoint
measure, and their closures contain the whole supports. Both strict angular neighborhoods of
the opposite supports lie in the corresponding open domains. -/
theorem IsTightOptimalDualPair.domains (h : IsTightOptimalDualPair μ ν τ f g) (hτ : 0 < τ) :
    IsOpen {x | ⊥ < f x} ∧ IsOpen {y | g y < ⊤} ∧
    μ.toMeasure {x | f x < ⊤}ᶜ = 0 ∧ ν.toMeasure {y | ⊥ < g y}ᶜ = 0 ∧
    μ.toMeasure.support ⊆ closure {x | f x < ⊤} ∧ ν.toMeasure.support ⊆ closure {y | ⊥ < g y} ∧
    Metric.thickening (Real.pi/2) ν.toMeasure.support ⊆ {x | ⊥ < f x} ∧
    Metric.thickening (Real.pi/2) μ.toMeasure.support ⊆ {y | g y < ⊤} := by
  have k := h.toIsBorelOptimalDualPair
  obtain ⟨hm,hn⟩ := k.ae_domains hτ
  obtain ⟨hs,ht⟩ := k.support_subset_closure_domains hτ
  exact ⟨h.semicontinuous.1.isOpen_preimage _, h.semicontinuous.2.isOpen_preimage _,
    ae_iff.mp hm, ae_iff.mp hn, hs, ht, k.thickening_support_subset_domains hτ⟩

variable [BorelSpace X]

/-- Backward and then forward logarithmic transformation tightens any optimal Borel pair.
The endpointwise order improvements preserve attainment by weak duality. -/
theorem IsBorelOptimalDualPair.tighten (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) :
    IsTightOptimalDualPair μ ν τ (logBackward τ g) (logForward τ (logBackward τ g)) := by
  let F := logBackward τ g
  have hs := (logBackward_le_iff τ g f).2 h.admissible
  have ht := le_logForward_logBackward τ g
  exact ⟨h.of_improvement hτ (lowerSemicontinuous_logBackward τ g).measurable
    (upperSemicontinuous_logForward τ F).measurable hs ht (fun _ _ hd ↦ logForward_le_add_cost τ F hd),
    (logBackward_logForward_logBackward τ g).symm,rfl⟩

variable [SecondCountableTopology X]

/-- Tight optimal potentials exist with pointwise far poles as soon as an ordinary LET minimizer
is given. The construction includes zero endpoints and points at the exact angular cutoff. -/
theorem exists_tightOptimalDualPair_far_poles_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) (hτ : 0 < τ) :
    ∃ f g, IsTightOptimalDualPair μ ν τ f g ∧
      (∀ x ∈ farSupport μ ν, f x = ⊥) ∧ (∀ y ∈ farSupport ν μ, g y = ⊤) := by
  obtain ⟨f,g,h,hs,ht⟩ := exists_borelOptimalDualPair_far_poles_of_minimizes γ hmin hτ
  refine ⟨_,_,h.tighten hτ,fun x hx ↦ ?_,fun y hy ↦ ?_⟩
  · exact eq_bot_iff.mpr (((logBackward_le_iff τ g f).2 h.admissible x).trans (hs x hx).le)
  · exact top_unique ((ht y hy).ge.trans (le_logForward_logBackward τ g y))

end EVIPaper.LogEntropyTransport

namespace EVIPaper

open MeasureTheory LogEntropyTransport

/-- On every complete second-countable Borel metric space, arbitrary finite measures admit
mutually tight optimal potentials at every positive scale. The far pole identities hold at
every point of the corresponding far supports. -/
theorem LogEntropyTransport.exists_tightOptimalDualPair {Y : Type*} [MeasurableSpace Y] [MetricSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [CompleteSpace Y]
    (μ ν : FiniteMeasure Y) {τ : ℝ} (hτ : 0 < τ) :
    ∃ f g, IsTightOptimalDualPair μ ν τ f g ∧
      (∀ x ∈ farSupport μ ν, f x = ⊥) ∧ (∀ y ∈ farSupport ν μ, g y = ⊤) := by
  obtain ⟨γ,_,hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  exact exists_tightOptimalDualPair_far_poles_of_minimizes γ (fun π ↦ hmin π.1) hτ

end EVIPaper
