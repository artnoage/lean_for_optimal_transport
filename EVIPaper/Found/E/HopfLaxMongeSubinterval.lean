module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxGeodesicDuality
public import EVIPaper.Found.E.HopfLaxMongeDual
public import EVIPaper.Found.E.HopfLaxMongeTime
public import EVIPaper.Found.E.LETMongeActive

/-! codex. The backward evolution supplies an optimal logarithmic pair on any later step
from an interior time. The source factor is positive on the active mass. The strict target
bound excludes a far-target residual even at the final time. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- The contact set contains almost every point for the time-r measure, including at
either endpoint. -/
theorem IsTightOptimalDualPair.ae_mem_hopfLaxContactSet
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(γ r).toFiniteMeasure.toMeasure, x ∈ hopfLaxContactSet r
      (fun y ↦ dualSourcePotential 1 (f y)) (fun y ↦ dualTargetPotential 1 (g y)) := by
  have hm : ∀ᵐ x ∂(γ r).toFiniteMeasure.toMeasure, x ∈ (γ r).toFiniteMeasure.toMeasure.support :=
    (γ r).toFiniteMeasure.toMeasure.support_mem_ae
  exact hm.mono fun _ hx ↦ h.support_subset_hopfLaxContactSet hγ hr hx

/-- Subinterval optimality of the logarithms of the two backward additive profiles. -/
theorem IsTightOptimalDualPair.backward_stepLog_optimal
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) :
    let v := fun y ↦ dualTargetPotential 1 (g y)
    IsBorelOptimalDualPair (γ s).toFiniteMeasure (γ t).toFiniteMeasure (t - s)
      (fun x ↦ stepSourceLog (t - s) (backwardHopfLax (1 - s) v x).toReal)
      (fun y ↦ stepTargetLog (t - s) (backwardHopfLax (1 - t) v y)) := by
  let v := fun y ↦ dualTargetPotential 1 (g y)
  have hv (y : E) : v y ≤ ((1 / 2 : ℝ) : EReal) := dualTargetPotential_one_le_half_cap (g y)
  have hdata (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :=
    (h.profile_data_at hr.1 hr.2 (γ r).toFiniteMeasure
      (fun he ↦ by rw [he]) (fun he ↦ by rw [he])).2
  have hsData := hdata s ⟨hs.le, hst.le.trans ht⟩
  have htData := hdata t ⟨(hs.trans hst).le, ht⟩
  exact isBorelOptimalDualPair_stepLog _ _ (sub_pos.mpr hst) hsData.measurable.ereal_toReal
    htData.measurable hsData.integrable htData.integrable (htData.finite_ae.mono fun _ hy ↦ hy.2)
    (backwardHopfLax_monge_sourceFactor_nonneg hs hst ht hv)
    (backwardHopfLax_monge_target_lt_cap hs hst ht hv)
    (backwardHopfLax_monge_factor_product hs hst ht hv)
    (h.geodesic_dual_attainment hγ hs.le hst ht).2

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X} {τ : ℝ}
  {a : X → ℝ} {b : X → EReal} {C : Set X}

/-- Concentration on the regular source factor and vanishing far-target mass follow from
optimality and the strict target cap. The source factor may vanish off the active source. -/
theorem IsBorelOptimalDualPair.step_active_and_far
    (h : IsBorelOptimalDualPair μ ν τ (fun x ↦ stepSourceLog τ (a x))
      (fun y ↦ stepTargetLog τ (b y))) (hτ : 0 < τ) (hC : ∀ᵐ x ∂μ.toMeasure, x ∈ C)
    (hcap : ∀ y, b y < ((1 / (2 * τ) : ℝ) : EReal)) :
    (∀ᵐ x ∂μ.toMeasure.restrict (activeSupport μ ν), x ∈ C ∧ 0 < 1 + 2 * τ * a x) ∧
      ν.toMeasure (farSupport ν μ) = 0 := by
  obtain ⟨π, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  have hact := (h.ae_factor_ne_zero_iff_active hτ π (fun ρ ↦ hmin ρ.1)).1
  refine ⟨?_, (h.farTarget_null_iff_factor_ne_zero hτ π (fun ρ ↦ hmin ρ.1)).mpr
    (.of_forall fun y ↦ dualTargetFactor_stepTargetLog_ne_zero hτ (hcap y))⟩
  apply (ae_restrict_iff' (measurableSet_activeSupport μ.toMeasure ν.toMeasure)).mpr
  filter_upwards [hC, hact] with x hx hfactor hactive
  have hn := hfactor.mpr hactive
  rw [dualSourceFactor_stepSourceLog hτ] at hn
  exact ⟨hx, ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hn)⟩

end EVIPaper.LogEntropyTransport
