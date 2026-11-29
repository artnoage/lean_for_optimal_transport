module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETTightContact
public import EVIPaper.Found.E.LETOptimalResidual

/-! codex. The exponential factors identify the active source and target almost everywhere.
This connects the geometric hypotheses of the first-order Monge theorem with finite-plan
contact, including a vanishing endpoint or a positive source residual. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

private theorem IsEndpointDensitySet.ae_rnDeriv_ne_zero_iff_active {μ ν m : Measure X} {A : Set X}
    (hA : IsEndpointDensitySet μ ν m A) :
    ∀ᵐ x ∂μ, m.rnDeriv μ x ≠ 0 ↔ x ∈ activeSupport μ ν := by
  filter_upwards [show ∀ᵐ x ∂μ, x ∈ A from hA.conull] with x hx
  constructor
  · intro hp
    by_contra hn
    exact hp (hA.zero_far x hx ⟨hA.subset_support hx, fun ht ↦ hn ⟨hA.subset_support hx, ht⟩⟩)
  · exact fun ha ↦ (hA.pos_near x hx ha).ne'

variable [BorelSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X}
  {τ : ℝ} {f g : X → EReal}

/-- For each endpoint the exponential factor is nonzero exactly on its active support,
up to an endpoint-null set. -/
theorem IsBorelOptimalDualPair.ae_factor_ne_zero_iff_active
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    (∀ᵐ x ∂μ.toMeasure, dualSourceFactor τ (f x) ≠ 0 ↔ x ∈ activeSupport μ ν) ∧
    (∀ᵐ y ∂ν.toMeasure, dualTargetFactor τ (g y) ≠ 0 ↔ y ∈ activeSupport ν μ) := by
  obtain ⟨_, _, hA, hB, _, _⟩ := exists_optimal_density_sets γ hmin
  obtain ⟨hs, ht⟩ := h.factors_ae_eq_rnDeriv hτ γ hmin
  constructor
  · filter_upwards [hs, hA.ae_rnDeriv_ne_zero_iff_active] with x hx ha
    exact hx ▸ ha
  · filter_upwards [ht, hB.ae_rnDeriv_ne_zero_iff_active] with y hy hb
    exact hy ▸ hb

/-- The hypothesis of no far target mass is exactly almost-everywhere positivity of the
target factor. This also covers an empty target. -/
theorem IsBorelOptimalDualPair.farTarget_null_iff_factor_ne_zero
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ν.toMeasure (farSupport ν μ) = 0 ↔ ∀ᵐ y ∂ν.toMeasure, dualTargetFactor τ (g y) ≠ 0 := by
  have hc := (h.ae_factor_ne_zero_iff_active hτ γ hmin).2
  have he : ∀ᵐ y ∂ν.toMeasure, y ∉ farSupport ν μ ↔ dualTargetFactor τ (g y) ≠ 0 := by
    filter_upwards [hc, ν.toMeasure.support_mem_ae] with y hy hs
    simp only [hy, farSupport, activeSupport, mem_sdiff, mem_inter_iff, hs, true_and,
      not_not]
  exact (show ν.toMeasure (farSupport ν μ) = 0 ↔ ∀ᵐ y ∂ν.toMeasure, y ∉ farSupport ν μ
    from by simp [ae_iff]).trans (Filter.eventually_congr he)

/-- Without the far part, every target potential is below its positive pole almost
everywhere. The converse recovers the geometric far-target hypothesis. -/
theorem IsBorelOptimalDualPair.farTarget_null_iff_lt_top
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ν.toMeasure (farSupport ν μ) = 0 ↔ ∀ᵐ y ∂ν.toMeasure, g y < ⊤ := by
  rw [h.farTarget_null_iff_factor_ne_zero hτ γ hmin]
  apply Filter.eventually_congr
  filter_upwards [] with y
  have hc : -(2 * τ) < 0 := by linarith
  induction (g y) using EReal.rec with
  | bot =>
    rw [dualTargetFactor, EReal.coe_mul_bot_of_neg hc, EReal.exp_top]
    simp
  | top =>
    rw [dualTargetFactor, EReal.coe_mul_top_of_neg hc, EReal.exp_bot]
    simp
  | coe r => simp [dualTargetFactor, ← EReal.coe_mul]

/-- A set carrying the active source carries every minimizing first marginal. -/
theorem ae_mem_source_set_of_minimizes {D : Set X}
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D)
    (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂γ.1.toMeasure, z.1 ∈ D :=
  ae_of_ae_map measurable_fst.aemeasurable
    ((marginals_equivalent_activeSupport_of_minimizes γ hmin).1.1.ae_le hD)

/-- Outside a set carrying the active source the source factor vanishes almost everywhere. -/
theorem IsBorelOptimalDualPair.ae_sourceFactor_zero_off {D : Set X}
    (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ) (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    (hD : ∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ D) :
    ∀ᵐ x ∂μ.toMeasure, x ∉ D → dualSourceFactor τ (f x) = 0 := by
  have hd : ∀ᵐ x ∂μ.toMeasure, x ∈ activeSupport μ ν → x ∈ D :=
    ae_imp_of_ae_restrict (μ := μ.toMeasure) (s := activeSupport μ.toMeasure ν.toMeasure)
      (p := fun x ↦ x ∈ D) hD
  filter_upwards [(h.ae_factor_ne_zero_iff_active hτ γ hmin).1, hd] with x hfactor hx
  intro hnot
  by_contra hne
  exact hnot (hx (hfactor.mp hne))

end EVIPaper.LogEntropyTransport
