module

/- Written by codex. -/

public import GradientFlows.Ch1.Reparametrization

/-!
# Uniform continuity and endpoint limits of absolutely continuous curves

Ambrosio–Gigli–Savaré, second edition (2008), p. 24, after (1.1.2). All intervals may be
unbounded. Restricting the endpoint filters to the interval keeps arbitrary exterior values
of the curve out of the limits.
-/

@[expose] public section

namespace GradientFlows

open Set Filter MeasureTheory Function
open scoped ENNReal Topology Interval Uniformity

variable {X : Type*} [PseudoMetricSpace X] {I : Set ℝ} {p : ℝ≥0∞} {v : ℝ → X}

/-- Small intervals have small integral for an `L¹` integrand, uniformly in their location. -/
private theorem uniformContinuous_primitive {g : ℝ → ℝ} (hg : Integrable g) :
    UniformContinuous (fun t ↦ ∫ r in 0..t, g r) := by
  apply tendsto_uniformity_iff_dist_tendsto_zero.2
  have hd : Tendsto (fun z : ℝ × ℝ ↦ dist z.1 z.2) (𝓤 ℝ) (𝓝 0) :=
    tendsto_uniformity_iff_dist_tendsto_zero.1 tendsto_id
  have hm : Tendsto (volume ∘ fun z : ℝ × ℝ ↦ uIoc z.2 z.1) (𝓤 ℝ) (𝓝 0) := by
    simpa [comp_def, Real.volume_uIoc, Real.dist_eq] using ENNReal.tendsto_ofReal hd
  simpa only [Real.dist_eq, intervalIntegral.integral_interval_sub_left hg.intervalIntegrable
    hg.intervalIntegrable, intervalIntegral.abs_intervalIntegral_eq, abs_zero] using
    (hg.tendsto_setIntegral_nhds_zero hm).abs

/-- An `L^p` control with `1 ≤ p ≤ ∞` is bounded above by a constant plus an `L¹` function. -/
private theorem exists_integrable_majorant_add_const {m : ℝ → ℝ} (hp : 1 ≤ p)
    (hm : MemLp m p volume) :
    ∃ (g : ℝ → ℝ) (c : ℝ), Integrable g ∧ ∀ᵐ x, m x ≤ g x + c := by
  by_cases ht : p = ⊤
  · subst p
    have hfin := hm.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable] at hfin
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hfin
    refine ⟨0, C, integrable_zero _ _ _, ?_⟩
    filter_upwards [hC] with x hx
    change ‖m x‖₊ ≤ C at hx
    exact (le_abs_self (m x)).trans (NNReal.coe_le_coe.mpr hx) |>.trans_eq (zero_add _).symm
  · refine ⟨fun x ↦ ‖m x‖ ^ p.toReal, 1, hm.integrable_norm_rpow (by positivity) ht, ?_⟩
    have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono ht hp
    apply Eventually.of_forall
    intro x
    have hpos := Real.rpow_nonneg (norm_nonneg (m x)) p.toReal
    rcases le_total ‖m x‖ 1 with h | h
    · linarith [le_abs_self (m x), Real.norm_eq_abs (m x)]
    · linarith [le_abs_self (m x), Real.norm_eq_abs (m x), Real.self_le_rpow_of_one_le h hp']

/-- **AGS p. 24**. Every `AC^p` curve for `1 ≤ p ≤ ∞` is uniformly continuous, even on an
unbounded interval. -/
theorem IsACp.uniformContinuousOn (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    UniformContinuousOn v I := by
  let m := I.indicator fun t ↦ (metricDeriv v t).toReal
  have hm : MemLp m p volume :=
    (memLp_indicator_iff_restrict hI.measurableSet.nullMeasurableSet).2 (hv.memLp_metricDeriv hI hp)
  obtain ⟨g, c, hg, hgc⟩ := exists_integrable_majorant_add_const hp hm
  let w := fun x ↦ g x + c
  have hw (a b : ℝ) : IntervalIntegrable w volume a b :=
    hg.intervalIntegrable.add (intervalIntegrable_const)
  let F := fun t ↦ ∫ r in 0..t, w r
  have hF : UniformContinuous F := by
    have h := (uniformContinuous_primitive hg).add (uniformContinuous_id.const_smul c)
    simpa [F, w, intervalIntegral.integral_add hg.intervalIntegrable intervalIntegrable_const,
      smul_eq_mul, mul_comm, Pi.add_def, Function.id_def] using h
  have hdom : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, w r := by
    intro s hs t ht hst
    exact (hv.dist_le_integral_indicator_metricDeriv hI hp hs ht hst).trans
      (intervalIntegral.integral_mono_ae hst
        (intervalIntegrable_of_locallyIntegrable (hm.locallyIntegrable hp) s t) (hw s t) hgc)
  apply Metric.uniformContinuousOn_iff.2
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.1 hF ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ lt_of_le_of_lt ?_ (he hxy)⟩
  have h := dist_le_abs_integral hdom hy hx
  simpa only [F, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hw 0 x) (hw 0 y),
    dist_comm (v x) (v y)] using h

/-- Convergence of the accumulated speed makes the curve Cauchy along the same filter. -/
private theorem IsACp.exists_limit_of_primitive [CompleteSpace X] (hI : I.OrdConnected)
    (hp : 1 ≤ p) (hv : IsACp p v I) {l : Filter ℝ} (hlI : I ∈ l) {c : ℝ}
    (hc : Tendsto (fun t ↦ ∫ r in 0..t, I.indicator (fun x ↦ (metricDeriv v x).toReal) r)
      l (𝓝 c)) : ∃ z, Tendsto v l (𝓝 z) := by
  rcases l.eq_or_neBot with hl | hl
  · exact ⟨v 0, hl ▸ tendsto_bot⟩
  have hi := intervalIntegrable_of_locallyIntegrable (hv.locallyIntegrable_indicator_metricDeriv hI hp)
  apply cauchy_map_iff_exists_tendsto.1
  apply cauchy_map_iff'.2
  apply tendsto_uniformity_iff_dist_tendsto_zero.2
  have hdist := (hc.comp tendsto_fst).dist (hc.comp tendsto_snd)
  rw [dist_self] at hdist
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hdist
  filter_upwards [tendsto_fst.eventually hlI, tendsto_snd.eventually hlI] with z h₁ h₂
  have h := dist_le_abs_integral (v := v) (I := I) (hv.dist_le_integral_indicator_metricDeriv hI hp)
    h₂ h₁
  rw [dist_comm] at h
  simpa only [Function.comp_apply, Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hi 0 _) (hi 0 _)] using h

/-- A complete target gives a limit at every finite endpoint, approached through the interval. -/
theorem IsACp.exists_limit_within [CompleteSpace X] (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) (a : ℝ) : ∃ z, Tendsto v (𝓝[I] a) (𝓝 z) := by
  apply hv.exists_limit_of_primitive hI hp self_mem_nhdsWithin
  exact (intervalIntegral.continuous_primitive
    (intervalIntegrable_of_locallyIntegrable (hv.locallyIntegrable_indicator_metricDeriv hI hp))
    0).continuousAt.continuousWithinAt

/-- For an `AC¹` curve in a complete target the limit at `+∞` exists through the interval. -/
theorem IsACp.exists_limit_atTop [CompleteSpace X] (hI : I.OrdConnected) (hv : IsACp 1 v I) :
    ∃ z, Tendsto v (atTop ⊓ 𝓟 I) (𝓝 z) := by
  have hg := IntegrableOn.integrable_indicator
    (s := I) (memLp_one_iff_integrable.mp (hv.memLp_metricDeriv hI le_rfl)) hI.measurableSet
  apply hv.exists_limit_of_primitive hI le_rfl (mem_inf_of_right (mem_principal_self I))
  exact (intervalIntegral_tendsto_integral_Ioi 0 hg.integrableOn tendsto_id).mono_left inf_le_left

/-- For an `AC¹` curve in a complete target the limit at `−∞` exists through the interval. -/
theorem IsACp.exists_limit_atBot [CompleteSpace X] (hI : I.OrdConnected) (hv : IsACp 1 v I) :
    ∃ z, Tendsto v (atBot ⊓ 𝓟 I) (𝓝 z) := by
  have hg := IntegrableOn.integrable_indicator
    (s := I) (memLp_one_iff_integrable.mp (hv.memLp_metricDeriv hI le_rfl)) hI.measurableSet
  apply hv.exists_limit_of_primitive hI le_rfl (mem_inf_of_right (mem_principal_self I))
  have h := (intervalIntegral_tendsto_integral_Iic 0 hg.integrableOn tendsto_id).neg
  exact (h.congr fun x ↦ (intervalIntegral.integral_symm x 0).symm).mono_left inf_le_left

end GradientFlows
