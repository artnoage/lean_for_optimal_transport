module

/- Written by codex. -/

public import GradientFlows.Ch1.VectorDerivative
public import GradientFlows.Ch8.ContinuityEquation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Order.ProjIcc

/-!
# Evaluation marginals of laws on characteristic paths

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Theorem 8.2.1,
pp. 178–179. The converse uses the integrated first moment (8.2.4). The paths need only
be absolutely continuous on compact subintervals of the open time interval.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Interval

namespace GradientFlows

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A cylindrical space-time test composed with an absolutely continuous trajectory is
absolutely continuous on the same closed interval. -/
theorem CylindricalTimeFun.absolutelyContinuousOnInterval_comp {I : Set ℝ}
    (φ : CylindricalTimeFun X I) {c : ℝ → X} {u w : ℝ}
    (hc : AbsolutelyContinuousOnInterval c u w) :
    AbsolutelyContinuousOnInterval (fun t ↦ φ (c t) t) u w := by
  let E := EuclideanSpace ℝ (Fin φ.dim)
  have hx := ((ContinuousLinearMap.inl ℝ E ℝ).comp φ.proj.toCLM).lipschitzWith.comp_absolutelyContinuousOnInterval hc
  have ht : AbsolutelyContinuousOnInterval (ContinuousLinearMap.inr ℝ E ℝ) u w :=
    (ContinuousLinearMap.inr ℝ E ℝ).lipschitzWith.lipschitzOnWith.absolutelyContinuousOnInterval
  obtain ⟨_, hφ⟩ := φ.smooth.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  simpa [CylindricalTimeFun.coe_apply, Function.comp_def, Pi.add_apply] using
    hφ.comp_absolutelyContinuousOnInterval (hx.add ht)

variable [CompleteSpace X]

/-- The weak transport identity along a single characteristic. Absolute continuity is
required only on internal compact intervals, as the time support of the test lies in `(a,b)`. -/
theorem CylindricalTimeFun.integral_along_path_eq_zero {a b : ℝ} (φ : CylindricalTimeFun X (Ioo a b))
    {c w : ℝ → X} (hac : ∀ u ∈ Ioo a b, ∀ z ∈ Ioo a b, AbsolutelyContinuousOnInterval c u z)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt c (w t) t) :
    ∫ t in Ioo a b, φ.timeDeriv (c t) t + ⟪w t, φ.spaceGrad (c t) t⟫ = 0 := by
  let F (t : ℝ) := φ.timeDeriv (c t) t + ⟪w t, φ.spaceGrad (c t) t⟫
  have hzero (t : ℝ) (ht : t ∉ φ.timeSupport) : F t = 0 := by
    simp [F, φ.timeDeriv_eq_zero ht, φ.spaceGrad_eq_zero ht]
  change ∫ t in Ioo a b, F t = 0
  by_cases hne : φ.timeSupport.Nonempty
  · obtain ⟨l, hl⟩ := φ.isCompact_timeSupport.exists_isLeast hne
    obtain ⟨r, hr⟩ := φ.isCompact_timeSupport.exists_isGreatest hne
    obtain ⟨u, hau, hul⟩ := exists_between (φ.timeSupport_subset hl.1).1
    obtain ⟨z, hrz, hzb⟩ := exists_between (φ.timeSupport_subset hr.1).2
    have huz := (hul.trans_le (hr.2 hl.1)).trans hrz
    have hK (t : ℝ) (ht : t ∈ φ.timeSupport) : t ∈ Ioo u z :=
      ⟨hul.trans_le (hl.2 ht), (hr.2 ht).trans_lt hrz⟩
    have htest := φ.absolutelyContinuousOnInterval_comp
      (hac u ⟨hau, huz.trans hzb⟩ z ⟨hau.trans huz, hzb⟩)
    have hu : u ∉ φ.timeSupport := fun h ↦ (lt_irrefl u) (hK u h).1
    have hz : z ∉ φ.timeSupport := fun h ↦ (lt_irrefl z) (hK z h).2
    calc
      _ = ∫ t, F t := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hzero t (fun h ↦ ht (φ.timeSupport_subset h)))
      _ = ∫ t in Ioc u z, F t := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht ↦ hzero t (fun h ↦ ht (Ioo_subset_Ioc_self (hK t h))))).symm
      _ = ∫ t in u..z, F t := (intervalIntegral.integral_of_le huz.le).symm
      _ = ∫ t in u..z, deriv (fun s ↦ φ (c s) s) t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hd] with t ht htI
        rw [uIoc_of_le huz.le] at htI
        exact (φ.hasDerivAt_comp (ht ⟨hau.trans htI.1, htI.2.trans_lt hzb⟩)).deriv.symm
      _ = φ (c z) z - φ (c u) u := htest.integral_deriv_eq_sub
      _ = 0 := by rw [φ.apply_eq_zero hz, φ.apply_eq_zero hu, sub_self]
  · exact (integral_congr_ae (.of_forall fun t ↦ hzero t fun ht ↦ hne ⟨t, ht⟩)).trans
      (integral_zero _ _)

section Marginals

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {Ω : Type*} [MeasurableSpace Ω] (η : ProbabilityMeasure Ω) {c : ℝ → Ω → X}

omit [InnerProductSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] in
/-- Narrow continuity of evaluation marginals of a law on continuous trajectories. -/
theorem continuous_pathMarginals (hm : ∀ t, Measurable (c t))
    (hc : ∀ᵐ ω ∂(η : Measure Ω), Continuous fun t ↦ c t ω) :
    Continuous (fun t ↦ η.map (c t)) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [ProbabilityMeasure.toMeasure_map]
  simp_rw [integral_map (hm _).aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun s ↦ (f.continuous.measurable.comp (hm s)).aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _) (integrable_const _) ?_
  exact hc.mono fun ω hω ↦ (f.continuous.comp hω).tendsto t

/-- Under the first-moment bound (8.2.4), the marginals of any measurably indexed law of
characteristics solve the continuity equation. -/
theorem isContinuityEq_of_pathLaw {a b : ℝ} {v : ℝ → X → X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hm : Measurable (Function.uncurry c)) (hv : Measurable (Function.uncurry v))
    (hpath : ∀ᵐ ω ∂(η : Measure Ω), IsACp p (fun t ↦ c t ω) (Ioo a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (fun s ↦ c s ω) (v t (c t ω)) t)
    (hbudget : (∫⁻ t in Ioo a b, ∫⁻ ω, ‖v t (c t ω)‖ₑ ∂(η : Measure Ω)) < ∞) :
    IsContinuityEq (fun t ↦ η.map (c t)) v (Ioo a b) := by
  have hct (t : ℝ) : Measurable (c t) := hm.comp (measurable_const.prodMk measurable_id)
  have hvt (t : ℝ) : Measurable (v t) := hv.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_, hv, fun K hK _ ↦ ?_, fun φ ↦ ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq (t : ℝ) : (η.map (c t) : Measure X) s = ∫⁻ ω, s.indicator 1 (c t ω) ∂(η : Measure Ω) := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hct t) hs,
        ← lintegral_indicator_one ((hct t) hs)]
      rfl
    simp_rw [heq]
    exact Measurable.lintegral_prod_right' ((measurable_one.indicator hs).comp hm)
  · simpa only [ProbabilityMeasure.toMeasure_map, lintegral_map (hvt _).enorm (hct _)] using
      (lintegral_mono_set (f := fun t ↦ ∫⁻ ω, ‖v t (c t ω)‖ₑ ∂(η : Measure Ω)) hK).trans_lt hbudget
  · let G (t : ℝ) (ω : Ω) := φ.timeDeriv (c t ω) t + ⟪v t (c t ω), φ.spaceGrad (c t ω) t⟫
    have hstep (t : ℝ) : ∫ x, (φ.timeDeriv x t + ⟪v t x, φ.spaceGrad x t⟫)
        ∂(η.map (c t) : Measure X) = ∫ ω, G t ω ∂(η : Measure Ω) := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map (hct t).aemeasurable]
      exact ((φ.continuous_timeDeriv.comp (continuous_id.prodMk continuous_const)).measurable.add
        ((hvt t).inner (φ.continuous_spaceGrad.comp
          (continuous_id.prodMk continuous_const)).measurable)).aestronglyMeasurable
    rw [setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hstep t]
    have hvel : Measurable fun z : ℝ × Ω ↦ v z.1 (c z.1 z.2) := hv.comp (measurable_fst.prodMk hm)
    have hi : Integrable (fun z : ℝ × Ω ↦ v z.1 (c z.1 z.2))
        ((volume.restrict (Ioo a b)).prod (η : Measure Ω)) := by
      refine ⟨hvel.aestronglyMeasurable, ?_⟩
      rwa [HasFiniteIntegral, lintegral_prod _ hvel.enorm.aemeasurable]
    obtain ⟨D, hD⟩ := φ.exists_bound_timeDeriv
    obtain ⟨B, hB⟩ := φ.exists_bound_spaceGrad
    have hpair : Measurable fun z : ℝ × Ω ↦ (c z.1 z.2, z.1) := hm.prodMk measurable_fst
    have hd := φ.continuous_timeDeriv.measurable.comp hpair
    have hg := φ.continuous_spaceGrad.measurable.comp hpair
    have hG : Measurable (Function.uncurry G) := hd.add (hvel.inner hg)
    have hbound : Integrable (fun z : ℝ × Ω ↦ D + B * ‖v z.1 (c z.1 z.2)‖)
        ((volume.restrict (Ioo a b)).prod (η : Measure Ω)) :=
      (integrable_const D).add (hi.norm.const_mul B)
    have hGi : Integrable (Function.uncurry G) ((volume.restrict (Ioo a b)).prod (η : Measure Ω)) := by
      refine hbound.mono' hG.aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      simp only [Function.uncurry, G, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hD _ _) ((abs_real_inner_le_norm _ _).trans
        (by simpa only [mul_comm B] using mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _))))
    rw [integral_integral_swap hGi]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hpath] with ω hω
    exact φ.integral_along_path_eq_zero
      (fun _ hu _ hz ↦ hω.1.absolutelyContinuousOnInterval ordConnected_Ioo hp hu hz) hω.2

end Marginals

/-- Evaluation on `X × Γ_T` in (8.2.2), extended to real times by clamping to `[a,b]`. -/
noncomputable def pathEval {a b : ℝ} (hab : a ≤ b) (t : ℝ) (z : X × C(Icc a b, X)) : X :=
  z.2 (projIcc a b hab t)

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- On the time interval this is ordinary evaluation of the path. -/
theorem pathEval_of_mem {a b : ℝ} (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) (z : X × C(Icc a b, X)) :
    pathEval hab t z = z.2 ⟨t, ht⟩ := by simp [pathEval, projIcc_of_mem hab ht]

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
theorem continuous_pathEval {a b : ℝ} (hab : a ≤ b) : Continuous (Function.uncurry (pathEval (X := X) hab)) :=
  continuous_eval.comp ((continuous_snd.comp continuous_snd).prodMk ((continuous_projIcc (h := hab)).comp continuous_fst))

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Condition (i) of the superposition principle, including the initial coordinate of each path. -/
def IsCharacteristicPathLaw {a b : ℝ} (hab : a ≤ b) (p : ℝ≥0∞) (v : ℝ → X → X)
    (η : ProbabilityMeasure (X × C(Icc a b, X))) : Prop :=
  ∀ᵐ z ∂(η : Measure (X × C(Icc a b, X))), pathEval hab a z = z.1 ∧
    IsACp p (fun t ↦ pathEval hab t z) (Ioo a b) ∧
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt (fun s ↦ pathEval hab s z) (v t (pathEval hab t z)) t

/-- The converse of AGS Theorem 8.2.1, pp. 178–179. A probability law carried by
characteristic paths with the integrated first moment (8.2.4) has narrowly continuous
marginals satisfying the continuity equation, with initial law the first marginal. -/
theorem IsCharacteristicPathLaw.continuityEquation {a b : ℝ} {hab : a ≤ b} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : ℝ → X → X} (hv : Measurable (Function.uncurry v)) {η : ProbabilityMeasure (X × C(Icc a b, X))}
    (hη : IsCharacteristicPathLaw hab p v η)
    (hbudget : (∫⁻ t in Ioo a b, ∫⁻ z, ‖v t (pathEval hab t z)‖ₑ ∂(η : Measure (X × C(Icc a b, X)))) < ∞) :
    Continuous (fun t ↦ η.map (pathEval hab t)) ∧ IsContinuityEq (fun t ↦ η.map (pathEval hab t)) v (Ioo a b) ∧
      η.map (pathEval hab a) = η.map Prod.fst := by
  have hc := continuous_pathEval (X := X) hab
  refine ⟨continuous_pathMarginals η (fun t ↦ (hc.comp (continuous_const.prodMk continuous_id)).measurable)
    (.of_forall fun z ↦ hc.comp (continuous_id.prodMk continuous_const)),
    isContinuityEq_of_pathLaw η hp hc.measurable hv (hη.mono fun _ h ↦ h.2) hbudget, ?_⟩
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr (hη.mono fun _ h ↦ h.1))

end GradientFlows
