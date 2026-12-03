module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch8.ConditionalVelocity
public import GradientFlows.Ch8.CylindricalPullback
public import GradientFlows.Ch8.ContinuityEquation
public import GradientFlows.Ch6.GaussianRegular
public import GradientFlows.Ch7.WassersteinConvergence

/-!
# Orthogonal projection of measures and velocities

AGS, second edition, Lemma 8.3.2, pp. 187–188. The projected field averages the
original velocity conditional on the projected position, then projects this mean.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

namespace OrthonormalProj

variable {m : ℕ} (π : OrthonormalProj m X)

/-- The projected, re-embedded law in Lemma 8.3.2. -/
noncomputable def projectLaw (μ : ProbabilityMeasure X) : ProbabilityMeasure X := μ.map π.hat

/-- The field in (8.3.15). Projecting the conditional mean gives values in the subspace
at every point, including on exceptional fibres of the disintegration. -/
noncomputable def projectField (μ : ProbabilityMeasure X) (v : X → X) (x : X) : X :=
  π.hat (conditionalVelocity μ π.hat v x)

theorem measurable_projectField (μ : ProbabilityMeasure X) (v : X → X) :
    Measurable (π.projectField μ v) :=
  π.hat.continuous.measurable.comp (measurable_conditionalVelocity μ π.hat v)

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem hat_mem_span (x : X) : π.hat x ∈ Submodule.span ℝ (range π.vec) := by
  rw [← π.range_adjoint]
  exact ⟨π.toCLM x, rfl⟩

theorem projectField_mem_span (μ : ProbabilityMeasure X) (v : X → X) (x : X) :
    π.projectField μ v x ∈ Submodule.span ℝ (range π.vec) := π.hat_mem_span _

omit [CompleteSpace X] [SeparableSpace X] in
/-- Part (i), support of the projected law. -/
theorem support_projectLaw_subset (μ : ProbabilityMeasure X) :
    (π.projectLaw μ : Measure X).support ⊆ Submodule.span ℝ (range π.vec) := by
  let S := Submodule.span ℝ (range π.vec)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range π.vec)
  apply Measure.support_subset_of_isClosed S.closed_of_finiteDimensional
  exact (ae_map_iff π.hat.continuous.measurable.aemeasurable S.closed_of_finiteDimensional.measurableSet).2
    (.of_forall π.hat_mem_span)

omit [CompleteSpace X] [SeparableSpace X] in
/-- Part (i), regularity in the Euclidean coordinates of the subspace. -/
theorem regular_projectLaw_coordinates {μ : ProbabilityMeasure X}
    (hμ : IsRegularMeasure (μ : Measure X)) :
    IsRegularMeasure (μ.map π.toCLM : Measure (EuclideanSpace ℝ (Fin m))) :=
  hμ.map_of_surjective (fun y ↦ ⟨π.adjoint y, π.toCLM_adjoint y⟩)

theorem hasFiniteMoment_projectLaw {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) : HasFiniteMoment p (π.projectLaw μ : Measure X) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  refine ⟨0, ?_⟩
  simp only [ofReal_dist_rpow hp0, edist_zero_right]
  change ∫⁻ x, ‖x‖ₑ ^ p ∂(μ : Measure X).map π.hat < ⊤
  rw [lintegral_map (show Measurable (fun x : X ↦ ‖x‖ₑ ^ p) by fun_prop)
    π.hat.continuous.measurable]
  refine (lintegral_mono (g := fun x : X ↦ ‖x‖ₑ ^ p) fun x ↦ ENNReal.rpow_le_rpow ?_ hp0).trans_lt ?_
  · exact enorm_le_iff_norm_le.2 (π.norm_hat_le x)
  · simpa only [edist_zero_right] using lintegral_edist_rpow_lt_top hp hμ (0 : X)

/-- Part (ii), the powered spatial norm inequality (8.3.16). -/
theorem lintegral_projectField_le {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X} {v : X → X}
    (hv : AEMeasurable v (μ : Measure X)) (hfin : (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)) ≠ ∞) :
    ∫⁻ x, ‖π.projectField μ v x‖ₑ ^ p ∂(π.projectLaw μ : Measure X) ≤
      ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := by
  apply le_trans _ (lintegral_conditionalVelocity_le π.hat.continuous.measurable.aemeasurable hv hp hfin)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ (zero_le_one.trans hp)
  exact enorm_le_iff_norm_le.2 (π.norm_hat_le _)

/-- The spatial norm estimate in its unpowered form, for the Mathlib `Lp` exponent. -/
theorem eLpNorm_projectField_le {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X} {v : X → X}
    (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) :
    eLpNorm (π.projectField μ v) (ENNReal.ofReal p) (π.projectLaw μ : Measure X) ≤
      eLpNorm v (ENNReal.ofReal p) (μ : Measure X) := by
  have hp0 := zero_lt_one.trans_le hp
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp' ENNReal.ofReal_ne_top hv.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofReal hp0.le] at hfin
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top
    (π.measurable_projectField μ v).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp' ENNReal.ofReal_ne_top hv.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.rpow_le_rpow (π.lintegral_projectField_le hp hv.aestronglyMeasurable.aemeasurable hfin.ne)
    (one_div_nonneg.2 hp0.le)

theorem memLp_projectField {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X} {v : X → X}
    (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) :
    MemLp (π.projectField μ v) (ENNReal.ofReal p) (π.projectLaw μ : Measure X) :=
  (π.eLpNorm_projectField_le hp hv).trans_lt hv.eLpNorm_lt_top

theorem integrable_projectField {μ : ProbabilityMeasure X} {v : X → X}
    (hv : Integrable v (μ : Measure X)) : Integrable (π.projectField μ v) (π.projectLaw μ : Measure X) := by
  have hm : MemLp v (ENNReal.ofReal 1) (μ : Measure X) := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using hv
  simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using π.memLp_projectField le_rfl hm

/-- The fibre integral (8.3.15) for a Borel representative of the velocity. -/
theorem projectField_ae_eq_integral {μ : ProbabilityMeasure X} {v : X → X}
    (hm : Measurable v) (hv : Integrable v (μ : Measure X)) :
    π.projectField μ v =ᵐ[(π.projectLaw μ : Measure X)] fun x ↦
      ∫ y, π.hat (v y) ∂condDistrib id π.hat (μ : Measure X) x := by
  have hT := π.hat.continuous.measurable.aemeasurable (μ := (μ : Measure X))
  have hi : Integrable (fun z : X × X ↦ v z.2)
      ((μ : Measure X).map (fun x ↦ (π.hat x, id x))) :=
    (integrable_map_measure (hm.comp measurable_snd).aestronglyMeasurable
      (hT.prodMk aemeasurable_id)).2 hv
  filter_upwards [conditionalVelocity_ae_eq_integral hT hm,
    hi.condDistrib_ae_map hT aemeasurable_id] with x hx hix
  change π.hat (conditionalVelocity μ π.hat v x) = _
  rw [hx, π.hat.integral_comp_comm hix]

/-- Part (iii), identity (8.3.17) for every bounded Borel test vector field. -/
theorem integral_inner_projectField {μ : ProbabilityMeasure X} {v : X → X}
    (hv : Integrable v (μ : Measure X)) {ζ : X → X} (hζ : Measurable ζ)
    {C : ℝ} (hb : ∀ x, ‖ζ x‖ ≤ C) :
    ∫ x, ⟪ζ x, π.projectField μ v x⟫ ∂(π.projectLaw μ : Measure X) =
      ∫ x, ⟪π.hat (ζ (π.hat x)), v x⟫ ∂(μ : Measure X) := by
  simp only [projectField, ← π.inner_hat_eq]
  exact integral_inner_conditionalVelocity π.hat.continuous.measurable.aemeasurable hv
    (π.hat.continuous.measurable.comp hζ) (fun x ↦ (π.norm_hat_le _).trans (hb x))

/-- The pairing in (8.3.17) characterizes the conditional field up to null sets. -/
theorem ae_eq_projectField_of_integral_inner {μ : ProbabilityMeasure X} {v w : X → X}
    (hv : Integrable v (μ : Measure X)) (hw : Integrable w (π.projectLaw μ : Measure X))
    (h : ∀ (ζ : X → X), Measurable ζ → (∃ C : ℝ, ∀ x, ‖ζ x‖ ≤ C) →
      ∫ x, ⟪ζ x, w x⟫ ∂(π.projectLaw μ : Measure X) =
        ∫ x, ⟪π.hat (ζ (π.hat x)), v x⟫ ∂(μ : Measure X)) :
    w =ᵐ[(π.projectLaw μ : Measure X)] π.projectField μ v := by
  apply ae_eq_of_integral_inner_eq hw (π.integrable_projectField hv)
  rintro ζ hζ ⟨C, hC⟩
  exact (h ζ hζ ⟨C, hC⟩).trans (π.integral_inner_projectField hv hζ hC).symm

/-- Part (iv), the projection preserves distributional divergence-freeness. -/
theorem isDivFree_projectField {μ : ProbabilityMeasure X} {v : X → X}
    (hv : IsDivFree (μ : Measure X) v) : IsDivFree (π.projectLaw μ : Measure X) (π.projectField μ v) := by
  constructor
  · exact π.integrable_projectField hv.1
  · intro φ
    obtain ⟨C, hC⟩ := φ.exists_bound_gradient
    rw [π.integral_inner_projectField hv.1 φ.continuous_gradient.measurable hC]
    obtain ⟨ψ, hψ⟩ := φ.exists_affine_pullback π.hat 0
    have ha : ContinuousLinearMap.adjoint π.hat = π.hat := by
      ext x
      exact ext_inner_right ℝ fun y ↦ (π.hat.adjoint_inner_left y x).trans (π.inner_hat_eq x y).symm
    rw [← hv.2 ψ]
    apply integral_congr_ae
    exact .of_forall fun x ↦ congrArg (fun z ↦ ⟪z, v x⟫)
      (by simpa only [add_zero, ha] using (hψ x).2.symm)

/-- Part (i), convergence of the projected laws in Wasserstein distance. -/
theorem tendsto_wasserstein_projectLaw_of_tendsto {r : ℕ → ℕ} (π : ∀ n, OrthonormalProj (r n) X)
    (hπ : ∀ x, Tendsto (fun n ↦ (π n).hat x) atTop (𝓝 x)) {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) :
    Tendsto (fun m ↦ wasserstein p ((π m).projectLaw μ) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdist (m : ℕ) (x : X) : edist ((π m).hat x) x ≤ ‖x‖ₑ := by
    rw [edist_comm, edist_eq_enorm_sub]
    have h := (π m).norm_sq_eq_norm_toCLM_sq_add x
    have H : ‖x - (π m).hat x‖ ≤ ‖x‖ := by
      nlinarith [sq_nonneg ‖(π m).toCLM x‖, norm_nonneg x,
        norm_nonneg (x - (π m).hat x)]
    exact enorm_le_iff_norm_le.2 H
  have hlim : Tendsto (fun m ↦ ∫⁻ x, edist ((π m).hat x) x ^ p ∂(μ : Measure X))
      atTop (𝓝 (∫⁻ _ : X, 0 ∂(μ : Measure X))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x : X ↦ ‖x‖ₑ ^ p)
      (fun m ↦ ((π m).hat.continuous.measurable.edist measurable_id).pow_const p)
      (fun m ↦ .of_forall fun x ↦ ENNReal.rpow_le_rpow (hdist m x) hp0.le) ?_ ?_
    · simpa only [edist_zero_right] using (lintegral_edist_rpow_lt_top hp hμ (0 : X)).ne
    · apply Eventually.of_forall
      intro x
      simpa only [Function.comp_def, edist_self, ENNReal.zero_rpow_of_pos hp0] using
        (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp
          ((hπ x).edist (tendsto_const_nhds (x := x)))
  simp only [lintegral_zero] at hlim
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hlim
  rw [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] at hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ bot_le) fun m ↦ ?_
  have H := wasserstein_map_le_of_aemeasurable (X := X) hp0 μ
    (π m).hat.continuous.measurable.aemeasurable (g := id) aemeasurable_id
  rwa [show μ.map id = μ from Subtype.ext Measure.map_id] at H

end OrthonormalProj

namespace WeakNormData

variable (d : WeakNormData ℕ X)

/-- The initial segments of the chosen orthonormal basis give the convergence in part (i). -/
theorem tendsto_wasserstein_projectLaw {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) :
    Tendsto (fun m ↦ wasserstein p ((d.stdProj m).projectLaw μ) μ) atTop (𝓝 0) :=
  OrthonormalProj.tendsto_wasserstein_projectLaw_of_tendsto d.stdProj d.tendsto_stdProj_hat hp hμ

/-- Formula (8.3.20) holds already for integrable fields. -/
theorem tendsto_integral_inner_projectField {μ : ProbabilityMeasure X} {v : X → X}
    (hv : Integrable v (μ : Measure X)) {ζ : X → X} (hζ : Continuous ζ)
    {C : ℝ} (hb : ∀ x, ‖ζ x‖ ≤ C) :
    Tendsto (fun m ↦ ∫ x, ⟪ζ x, (d.stdProj m).projectField μ v x⟫
      ∂((d.stdProj m).projectLaw μ : Measure X)) atTop (𝓝 (∫ x, ⟪ζ x, v x⟫ ∂(μ : Measure X))) := by
  simp only [OrthonormalProj.integral_inner_projectField _ hv hζ.measurable hb,
    OrthonormalProj.inner_hat_eq]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖v x‖)
    (fun m ↦ ?_) (hv.norm.const_mul C) (fun m ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · exact ((hζ.comp (d.stdProj m).hat.continuous).aestronglyMeasurable.inner
      ((d.stdProj m).hat.continuous.comp_aestronglyMeasurable hv.1))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb _) ((d.stdProj m).norm_hat_le _)
      (norm_nonneg _) ((norm_nonneg (ζ 0)).trans (hb 0)))
  · exact (hζ.continuousAt.tendsto.comp (d.tendsto_stdProj_hat x)).inner
      (d.tendsto_stdProj_hat (v x))

/-- The projected fields converge strongly in the varying-measure sense of Definition 5.4.3. -/
theorem stronglyConvergesVecLp_projectField {μ : ProbabilityMeasure X} {v : X → X}
    {p : ℝ} (hp : 1 ≤ p) (hv : Integrable v (μ : Measure X))
    (hfin : (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)) ≠ ∞) :
    StronglyConvergesVecLp d p (fun m ↦ (d.stdProj m).projectLaw μ) μ
      (fun m ↦ (d.stdProj m).projectField μ v) v := by
  rw [stronglyConvergesVecLp_iff_lintegral (zero_lt_one.trans_le hp)]
  constructor
  · intro ζ j
    obtain ⟨C, hC⟩ := ζ.bounded
    have hcont : Continuous fun x : X ↦ ζ x • d.basis j := ζ.contDiff.continuous.smul continuous_const
    have hbound (x : X) : ‖ζ x • d.basis j‖ ≤ C * ‖d.basis j‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    simpa only [real_inner_smul_left] using d.tendsto_integral_inner_projectField hv hcont hbound
  · exact limsup_le_of_le (by isBoundedDefault) (.of_forall fun m ↦
      (d.stdProj m).lintegral_projectField_le hp hv.aemeasurable hfin)

/-- Part (v), graph integrals (8.3.18) for every continuous test of joint p-growth. -/
theorem tendsto_graphIntegral_projectField {p : ℝ} (hp : 1 < p) {μ : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) {v : X → X}
    (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) {f : X × X → ℝ} (hf : Continuous f)
    {A B : ℝ} (hg : ∀ z : X × X, |f z| ≤ A + B * (‖z.1‖ ^ p + ‖z.2‖ ^ p)) :
    Tendsto (fun m ↦ ∫ x, f (x, (d.stdProj m).projectField μ v x)
      ∂((d.stdProj m).projectLaw μ : Measure X)) atTop (𝓝 (∫ x, f (x, v x) ∂(μ : Measure X))) := by
  let : MeasurableSpace (WeakNormSpace d) := borel _
  let : BorelSpace (WeakNormSpace d) := ⟨rfl⟩
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let ws (n : ℕ) : Wasserstein X p :=
    ⟨(d.stdProj n).projectLaw μ, (d.stdProj n).hasFiniteMoment_projectLaw hp.le hμ⟩
  have hw : Tendsto ws atTop (𝓝 (⟨μ, hμ⟩ : Wasserstein X p)) :=
    tendsto_iff_edist_tendsto_0.2 (d.tendsto_wasserstein_projectLaw hp.le hμ)
  have ⟨hn, hu⟩ := (Wasserstein.tendsto_iff_narrow_unifIntegrable (0 : X)).1 hw
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hv.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp0.le] at hfin
  have h1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hi := hv.integrable h1
  exact (d.tendsto_integral_of_stronglyConvergesVecLp hp hn hu
    (fun m ↦ ((d.stdProj m).measurable_projectField μ v).aemeasurable) hfin.ne
    (fun m ↦ (d.stdProj m).lintegral_projectField_le hp.le hv.aestronglyMeasurable.aemeasurable hfin.ne) hi
    (d.stronglyConvergesVecLp_projectField hp.le hi hfin.ne) hf hg).2.2

/-- The convergence of the spatial norms in (8.3.19). -/
theorem tendsto_eLpNorm_projectField {p : ℝ} (hp : 1 < p) {μ : ProbabilityMeasure X}
    (hμ : HasFiniteMoment p (μ : Measure X)) {v : X → X}
    (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) :
    Tendsto (fun m ↦ eLpNorm ((d.stdProj m).projectField μ v) (ENNReal.ofReal p)
      ((d.stdProj m).projectLaw μ : Measure X)) atTop (𝓝 (eLpNorm v (ENNReal.ofReal p) (μ : Measure X))) := by
  have hp0 := zero_lt_one.trans hp
  have h := d.tendsto_graphIntegral_projectField hp hμ hv
    (f := fun z : X × X ↦ ‖z.2‖ ^ p) (continuous_snd.norm.rpow_const (fun _ ↦ Or.inr hp0.le))
    (A := 0) (B := 1) (fun z ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), zero_add, one_mul]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  simp only [MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top hv,
    MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top
      ((d.stdProj _).memLp_projectField hp.le hv), ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (h.rpow_const (Or.inr (inv_nonneg.2 hp0.le)))

end WeakNormData

end GradientFlows
