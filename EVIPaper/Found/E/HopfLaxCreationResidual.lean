module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxDensityPropagation
public import EVIPaper.Found.E.LETMongeActive
import Mathlib.Tactic

/-! codex. The terminal part created from zero in LMS23 Corollary 5.5(1) is the
restriction to the far target support. Every optimal logarithmic dual pair at unit scale
identifies this measure with the restriction to its static creation set. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

/-- The physical terminal ceiling is attained exactly at a zero logarithmic target factor. -/
theorem mem_creationSet_dualTargetPotential_iff {X : Type*} (g : X → EReal) (y : X) :
    y ∈ hopfLaxCreationSet (fun z ↦ dualTargetPotential 1 (g z)) ↔ dualTargetFactor 1 (g y) = 0 := by
  change dualTargetPotential 1 (g y) = ((1 / 2 : ℝ) : EReal) ↔ _
  rw [← dualTargetPotential_one_top, strictMono_dualTargetPotential_one.injective.eq_iff]
  induction g y using EReal.rec with
  | bot => rw [dualTargetFactor, EReal.coe_mul_bot_of_neg (by norm_num), EReal.exp_top]; simp
  | top => rw [dualTargetFactor, EReal.coe_mul_top_of_neg (by norm_num), EReal.exp_bot]; simp
  | coe r => simp [dualTargetFactor, ← EReal.coe_mul]

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] {μ ν : FiniteMeasure X} {f g : X → EReal}

/-- For every optimal dual pair the terminal restriction to the physical static creation
set coincides with the geometric residual, including at the exact cutoff. -/
theorem IsBorelOptimalDualPair.restrict_creation_eq_farSupport
    (h : IsBorelOptimalDualPair μ ν 1 f g) :
    ν.toMeasure.restrict (hopfLaxCreationSet (fun y ↦ dualTargetPotential 1 (g y))) =
      ν.toMeasure.restrict (farSupport ν μ) := by
  obtain ⟨η, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  have hactive := (h.ae_factor_ne_zero_iff_active zero_lt_one η (fun π ↦ hmin π.1)).2
  apply Measure.restrict_congr_set
  filter_upwards [hactive, ν.toMeasure.support_mem_ae] with y hy hs
  apply propext
  change y ∈ hopfLaxCreationSet (fun z ↦ dualTargetPotential 1 (g z)) ↔ y ∈ farSupport ν μ
  rw [mem_creationSet_dualTargetPotential_iff]
  have hzero : dualTargetFactor 1 (g y) = 0 ↔ y ∉ activeSupport ν μ := by
    simpa only [ne_eq, not_not] using not_congr hy
  rw [hzero]
  simp [activeSupport, farSupport, hs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    {γ : ℝ → HKMeasure E} {t : ℝ}

/-- LMS23 Corollary 5.5(1)(b), with the hypotheses on the initial measure and on exactly the
created part of the final measure. The dual pair and the ordinary optimizer exist internally. -/
theorem absolutelyContinuous_of_initial_farTarget (hγ : Sec2.IsGeodesic γ) (ht : 0 < t) (ht' : t < 1)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure ≪ m)
    (h₁ : (γ 1).toFiniteMeasure.toMeasure.restrict
      (farSupport (γ 1).toFiniteMeasure.toMeasure (γ 0).toFiniteMeasure.toMeasure) ≪ m) :
    (γ t).toFiniteMeasure.toMeasure ≪ m := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  apply h.absolutelyContinuous_of_initial_creation hγ ht ht' h₀
  rwa [h.toIsBorelOptimalDualPair.restrict_creation_eq_farSupport]

/-- The created part may equivalently be specified as the singular part relative to the second
marginal of any minimizing ordinary plan. -/
theorem absolutelyContinuous_of_initial_singularPart (hγ : Sec2.IsGeodesic γ) (ht : 0 < t) (ht' : t < 1)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure ≪ m) (η : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure)
    (hmin : ∀ π : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
      objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure η.1 ≤
        objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure π.1)
    (h₁ : (γ 1).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.snd ≪ m) :
    (γ t).toFiniteMeasure.toMeasure ≪ m := by
  apply absolutelyContinuous_of_initial_farTarget hγ ht ht' h₀
  rwa [← (singularParts_eq_restrict_farSupport_of_minimizes η hmin).2]

end EVIPaper.LogEntropyTransport
