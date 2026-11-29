module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxFlowOptimality
public import EVIPaper.Found.E.LETTightHopfLax
public import EVIPaper.Found.E.LETTightOptimality
public import EVIPaper.Found.G.BackwardHopfLaxBounds
import Mathlib.Tactic

/-! codex. Real integral representatives for the evolved potentials in LMS23 Theorem 5.1.
An optimal Borel pair controls the endpoint poles, and the universal sharp bounds control
both interior potentials against every finite Borel measure. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter

variable {X : Type*} [MeasurableSpace X]

/-- An extended potential is measurable, almost everywhere finite and integrable in its real representative. -/
structure ProfileIntegralData (m : Measure X) (w : X → EReal) : Prop where
  measurable : Measurable w
  finite_ae : ∀ᵐ x ∂m, w x ≠ ⊤ ∧ w x ≠ ⊥
  integrable : Integrable (fun x ↦ (w x).toReal) m

variable [PseudoMetricSpace X] {μ ν : FiniteMeasure X} {f g : X → EReal}

/-- The exponential integral bounds eliminate both endpoint poles almost everywhere. The
endpoint integral data already follow from Borel optimality, before any tightening. -/
theorem IsBorelOptimalDualPair.endpoint_profile_data (h : IsBorelOptimalDualPair μ ν 1 f g) :
    ProfileIntegralData μ.toMeasure (fun x ↦ dualSourcePotential 1 (f x)) ∧
      ProfileIntegralData ν.toMeasure (fun y ↦ dualTargetPotential 1 (g y)) := by
  have h₀ := dualSourcePotential_ae_eq_real μ.toMeasure 1 h.measurable_source h.sourceFactor_lt_top
  have h₁ := dualTargetPotential_ae_eq_real ν.toMeasure 1 h.measurable_target h.targetFactor_lt_top
  refine ⟨⟨(continuous_dualSourcePotential 1).measurable.comp h.measurable_source, ?_,
      h.sourcePotential_integrable⟩,
    ⟨(continuous_dualTargetPotential 1).measurable.comp h.measurable_target, ?_,
      h.targetPotential_integrable⟩⟩
  · exact h₀.mono fun _ he ↦ ⟨he.trans_ne (EReal.coe_ne_top _), he.trans_ne (EReal.coe_ne_bot _)⟩
  · exact h₁.mono fun _ he ↦ ⟨he.trans_ne (EReal.coe_ne_top _), he.trans_ne (EReal.coe_ne_bot _)⟩

/-- The two transformed endpoint integrals attain half the squared HK distance. -/
theorem IsBorelOptimalDualPair.endpoint_integral_eq (h : IsBorelOptimalDualPair μ ν 1 f g) :
    ((∫ y, (dualTargetPotential 1 (g y)).toReal ∂ν.toMeasure) -
      ∫ x, (dualSourcePotential 1 (f x)).toReal ∂μ.toMeasure) =
        hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 / 2 := by
  simpa only [mul_one] using h.value_eq.symm

variable [OpensMeasurableSpace X]

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem profileIntegralData_of_bounds {w : X → EReal} (hw : Measurable w) {lo hi : ℝ}
    (hb : ∀ x, (lo : EReal) ≤ w x ∧ w x ≤ (hi : EReal)) (m : Measure X) [IsFiniteMeasure m] :
    ProfileIntegralData m w := by
  have hfin (x : X) : w x ≠ ⊤ ∧ w x ≠ ⊥ :=
    ⟨((hb x).2.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe _).trans_le (hb x).1).ne'⟩
  refine ⟨hw, Eventually.of_forall hfin, Integrable.of_bound hw.ereal_toReal.aestronglyMeasurable
    (max (-lo) hi) (.of_forall fun x ↦ ?_)⟩
  have he := EReal.coe_toReal (hfin x).1 (hfin x).2
  have hlo : lo ≤ (w x).toReal := EReal.coe_le_coe_iff.mp ((hb x).1.trans_eq he.symm)
  have hhi : (w x).toReal ≤ hi := EReal.coe_le_coe_iff.mp (he.trans_le (hb x).2)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hlo, le_max_left (-lo) hi], hhi.trans (le_max_right _ _)⟩

/-- At every interior time the forward potential has a finite real representative
integrable against any finite measure. The initial datum only needs its lower bound. -/
theorem forwardHopfLax_profile_data {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u : X → EReal}
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (m : Measure X) [IsFiniteMeasure m] :
    ProfileIntegralData m (forwardHopfLax t u) :=
  profileIntegralData_of_bounds (continuous_forwardHopfLax_subcritical ht ht' hu).measurable
    (forwardHopfLax_real_bounds ht ht' hu) m

/-- At physical time t the backward elapsed time is 1−t. No measurable or semicontinuous
terminal datum is needed to conclude finiteness and integrability at interior times. -/
theorem backwardHopfLax_profile_data {t : ℝ} (ht : 0 < t) (ht' : t < 1) {v : X → EReal}
    (hv : ∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) (m : Measure X) [IsFiniteMeasure m] :
    ProfileIntegralData m (backwardHopfLax (1 - t) v) := by
  have hc := (continuous_forwardHopfLax_subcritical (sub_pos.mpr ht') (by linarith : 1 - t < 1)
    (neg_terminal_ge_half hv)).neg
  exact profileIntegralData_of_bounds hc.measurable (backwardHopfLax_real_bounds ht ht' hv) m

/-- Both profiles along a tight optimal pair are integrable at every time in the closed interval.
Only at the two endpoints does the choice of the integrating finite measure matter. -/
theorem IsTightOptimalDualPair.profile_data_at (h : IsTightOptimalDualPair μ ν 1 f g)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : FiniteMeasure X)
    (h₀ : t = 0 → m = μ) (h₁ : t = 1 → m = ν) :
    ProfileIntegralData m.toMeasure (forwardHopfLax t (fun x ↦ dualSourcePotential 1 (f x))) ∧
      ProfileIntegralData m.toMeasure (backwardHopfLax (1 - t) (fun y ↦ dualTargetPotential 1 (g y))) := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let v := fun y ↦ dualTargetPotential 1 (g y)
  change ProfileIntegralData m.toMeasure (forwardHopfLax t u) ∧
    ProfileIntegralData m.toMeasure (backwardHopfLax (1 - t) v)
  obtain ⟨hforward, hbackward⟩ := (log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩
  obtain ⟨hu, hv⟩ := h.toIsBorelOptimalDualPair.endpoint_profile_data
  rcases ht.eq_or_lt with he | hpos
  · subst t
    rw [h₀ rfl, sub_zero, show forwardHopfLax 0 u = u from funext (forwardHopfLax_zero u),
      show backwardHopfLax 1 v = u from hbackward.symm]
    exact ⟨hu, hu⟩
  rcases ht'.lt_or_eq with hlt | he
  · exact ⟨forwardHopfLax_profile_data hpos hlt (fun x ↦ half_floor_le_dualSourcePotential_one (f x)) _,
      backwardHopfLax_profile_data hpos hlt (fun y ↦ dualTargetPotential_one_le_half_cap (g y)) _⟩
  · subst t
    rw [h₁ rfl, sub_self, show backwardHopfLax 0 v = v from funext (backwardHopfLax_zero v),
      show forwardHopfLax 1 u = v from hforward.symm]
    exact ⟨hv, hv⟩

end EVIPaper.LogEntropyTransport
