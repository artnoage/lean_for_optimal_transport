module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch8.ProjectedFields
public import GradientFlows.Ch7.Convolution
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.ConditionalProbability

/-!
# Regular approximation of divergence-free velocities

AGS, second edition, Proposition 8.3.3, pp. 188–189. Add a small independent
displacement in the projected subspace, and condition the projected velocity
on the displaced position. A uniform law on a ball suffices to obtain regular
finite-dimensional marginals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- In every finite dimension, including zero, a regular probability can be supported
in a ball of any strictly positive radius. -/
theorem exists_absolutelyContinuous_ball (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ η : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)), (η : Measure (EuclideanSpace ℝ (Fin m))) ≪ volume ∧
      ∀ᵐ z ∂(η : Measure (EuclideanSpace ℝ (Fin m))), ‖z‖ ≤ r := by
  let E := EuclideanSpace ℝ (Fin m)
  let B := closedBall (0 : E) r
  refine ⟨⟨cond (volume : Measure E) B, cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos volume 0 hr).ne' measure_closedBall_lt_top.ne⟩, cond_absolutelyContinuous, ?_⟩
  exact (ae_cond_mem (μ := (volume : Measure E)) (s := B) isClosed_closedBall.measurableSet).mono
    fun z hz ↦ by simpa only [B, mem_closedBall, dist_zero_right] using hz

namespace OrthonormalProj

variable {m : ℕ} (π : OrthonormalProj m X) (μ : ProbabilityMeasure X)
  (η : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))

/-- Position after projecting and adding an independent subspace displacement. -/
noncomputable def displacedPosition (u : X × EuclideanSpace ℝ (Fin m)) : X := π.hat u.1 + π.adjoint u.2

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_displacedPosition : Continuous π.displacedPosition :=
  (π.hat.continuous.comp continuous_fst).add (π.adjoint.continuous.comp continuous_snd)

/-- Smoothed, re-embedded law in the selected subspace. -/
noncomputable def displacedLaw : ProbabilityMeasure X :=
  (μ.prod η).map π.displacedPosition

/-- Projected mean velocity conditional on the displaced position. -/
noncomputable def displacedField (v : X → X) (x : X) : X :=
  π.hat (conditionalVelocity (μ.prod η) π.displacedPosition (fun u ↦ v u.1) x)

theorem measurable_displacedField (v : X → X) : Measurable (π.displacedField μ η v) :=
  π.hat.continuous.measurable.comp (measurable_conditionalVelocity _ _ _)

theorem displacedField_mem_span (v : X → X) (x : X) :
    π.displacedField μ η v x ∈ Submodule.span ℝ (range π.vec) := π.hat_mem_span _

omit [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem toCLM_displacedPosition (u : X × EuclideanSpace ℝ (Fin m)) :
    π.toCLM (π.displacedPosition u) = π.toCLM u.1 + u.2 := by
  change π.toCLM (π.adjoint (π.toCLM u.1) + π.adjoint u.2) = _
  rw [map_add, π.toCLM_adjoint, π.toCLM_adjoint]

omit [CompleteSpace X] [SeparableSpace X] in
/-- Support assertion (i). -/
theorem support_displacedLaw_subset :
    (π.displacedLaw μ η : Measure X).support ⊆ Submodule.span ℝ (range π.vec) := by
  let S := Submodule.span ℝ (range π.vec)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range π.vec)
  apply Measure.support_subset_of_isClosed S.closed_of_finiteDimensional
  apply (ae_map_iff π.continuous_displacedPosition.measurable.aemeasurable
    S.closed_of_finiteDimensional.measurableSet).2
  exact .of_forall fun u ↦ S.add_mem (π.hat_mem_span _) (π.range_adjoint.le ⟨u.2, rfl⟩)

omit [CompleteSpace X] [SeparableSpace X] in
/-- In Euclidean coordinates the displaced law is exactly the additive convolution. -/
theorem map_displacedLaw_toCLM :
    ((π.displacedLaw μ η : Measure X).map π.toCLM) = ((μ : Measure X).map π.toCLM) ∗ (η : Measure (EuclideanSpace ℝ (Fin m))) := by
  change (((μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m)))).map π.displacedPosition).map π.toCLM = _
  rw [Measure.map_map π.toCLM.continuous.measurable π.continuous_displacedPosition.measurable, Measure.conv]
  have he : π.toCLM ∘ π.displacedPosition =
      (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ z.1 + z.2) ∘
        Prod.map π.toCLM id := funext π.toCLM_displacedPosition
  rw [he, ← Measure.map_map measurable_add (π.toCLM.continuous.measurable.prodMap measurable_id),
    ← Measure.map_prod_map, Measure.map_id] <;> fun_prop

omit [CompleteSpace X] [SeparableSpace X] in
/-- Assertion (ii), Gaussian-null regularity on the supporting subspace. -/
theorem regular_displacedLaw_coordinates (hη : (η : Measure (EuclideanSpace ℝ (Fin m))) ≪ volume) :
    IsRegularMeasure ((π.displacedLaw μ η : Measure X).map π.toCLM) := by
  rw [isRegularMeasure_iff_absolutelyContinuous_volume, π.map_displacedLaw_toCLM]
  exact Measure.conv_absolutelyContinuous hη

/-- The spatial moment bound survives the additional averaging. -/
theorem lintegral_displacedField_le {p : ℝ} (hp : 1 ≤ p) {v : X → X}
    (hv : AEMeasurable v (μ : Measure X)) (hfin : (∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X)) ≠ ∞) :
    ∫⁻ x, ‖π.displacedField μ η v x‖ₑ ^ p ∂(π.displacedLaw μ η : Measure X) ≤
      ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := by
  have hm : (∫⁻ u : X × EuclideanSpace ℝ (Fin m), ‖v u.1‖ₑ ^ p
      ∂(μ.prod η : Measure _)) = ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) := by
    have H := lintegral_map' (f := fun x ↦ ‖v x‖ₑ ^ p)
      (by simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hv.enorm.pow_const p)
      (measurable_fst.aemeasurable (μ := ((μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m))))))
    simpa only [ProbabilityMeasure.toMeasure_prod, Measure.map_fst_prod, measure_univ, one_smul] using H.symm
  rw [← hm]
  apply le_trans _ (lintegral_conditionalVelocity_le π.continuous_displacedPosition.measurable.aemeasurable
    (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) hp (hm.trans_ne hfin))
  exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (enorm_le_iff_norm_le.2 (π.norm_hat_le _)) (zero_le_one.trans hp)

/-- Pairing with any bounded Borel vector field after independently perturbing the positions. -/
theorem integral_inner_displacedField {v : X → X} (hv : Integrable v (μ : Measure X))
    {ζ : X → X} (hζ : Measurable ζ) {C : ℝ} (hb : ∀ x, ‖ζ x‖ ≤ C) :
    ∫ x, ⟪ζ x, π.displacedField μ η v x⟫ ∂(π.displacedLaw μ η : Measure X) =
      ∫ u, ⟪π.hat (ζ (π.displacedPosition u)), v u.1⟫ ∂(μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m))) := by
  simp only [displacedField, ← π.inner_hat_eq]
  exact integral_inner_conditionalVelocity π.continuous_displacedPosition.measurable.aemeasurable
    (ρ := μ.prod η) (hv.comp_fst (η : Measure (EuclideanSpace ℝ (Fin m)))) (π.hat.continuous.measurable.comp hζ)
    (fun x ↦ (π.norm_hat_le _).trans (hb x))

theorem memLp_displacedField {p : ℝ} (hp : 1 ≤ p) {v : X → X}
    (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) :
    MemLp (π.displacedField μ η v) (ENNReal.ofReal p) (π.displacedLaw μ η : Measure X) := by
  have hp0 := zero_lt_one.trans_le hp
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  have hf := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp' ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hp0.le] at hf
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp' ENNReal.ofReal_ne_top
    (π.measurable_displacedField μ η v).aestronglyMeasurable).2
  rw [ENNReal.toReal_ofReal hp0.le]
  exact (π.lintegral_displacedField_le μ η hp hv.aestronglyMeasurable.aemeasurable hf.ne).trans_lt hf

/-- Every independent translation preserves distributional divergence-freeness after conditioning. -/
theorem isDivFree_displacedField {v : X → X} (hv : IsDivFree (μ : Measure X) v) :
    IsDivFree (π.displacedLaw μ η : Measure X) (π.displacedField μ η v) := by
  constructor
  · have hm : MemLp v (ENNReal.ofReal 1) (μ : Measure X) := by
      simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using hv.1
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using π.memLp_displacedField μ η le_rfl hm
  · intro φ
    obtain ⟨C, hC⟩ := φ.exists_bound_gradient
    rw [π.integral_inner_displacedField μ η hv.1 φ.continuous_gradient.measurable hC]
    let F (u : X × EuclideanSpace ℝ (Fin m)) := ⟪π.hat (gradient (φ : X → ℝ) (π.displacedPosition u)), v u.1⟫
    have hi := hv.1.comp_fst (η : Measure (EuclideanSpace ℝ (Fin m)))
    have hF : Integrable F ((μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m)))) := by
      apply (hi.norm.const_mul C).mono'
      · exact (π.hat.continuous.comp (φ.continuous_gradient.comp π.continuous_displacedPosition)).aestronglyMeasurable.inner hi.1
      · exact .of_forall fun u ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((π.norm_hat_le _).trans (hC _)) (norm_nonneg _))
    rw [integral_prod_symm F hF]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    obtain ⟨ψ, hψ⟩ := φ.exists_affine_pullback π.hat (π.adjoint z)
    have ha : ContinuousLinearMap.adjoint π.hat = π.hat := by
      ext x
      exact ext_inner_right ℝ fun y ↦ (π.hat.adjoint_inner_left y x).trans (π.inner_hat_eq x y).symm
    change (∫ x, F (x, z) ∂(μ : Measure X)) = 0
    rw [← hv.2 ψ]
    apply integral_congr_ae
    exact .of_forall fun x ↦ congrArg (fun w ↦ ⟪w, v x⟫)
      (by simpa only [displacedPosition, ha] using (hψ x).2.symm)

omit [CompleteSpace X] in
/-- Bounding the noise radius bounds the transport distance for all positive exponents. -/
theorem wasserstein_displacedLaw_le {p r : ℝ} (hp : 0 < p)
    (hr : ∀ᵐ z ∂(η : Measure (EuclideanSpace ℝ (Fin m))), ‖z‖ ≤ r) :
    wasserstein p (π.displacedLaw μ η) (π.projectLaw μ) ≤ ENNReal.ofReal r := by
  let T (u : X × EuclideanSpace ℝ (Fin m)) := π.hat u.1
  have hTm : Measurable T := π.hat.continuous.measurable.comp measurable_fst
  have hmap : (μ.prod η).map T = π.projectLaw μ := by
    apply Subtype.ext
    change ((μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m)))).map (π.hat ∘ Prod.fst) = _
    rw [← Measure.map_map π.hat.continuous.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
    rfl
  rw [← hmap]
  apply (wasserstein_map_le_of_aemeasurable hp (μ.prod η)
    π.continuous_displacedPosition.measurable.aemeasurable hTm.aemeasurable).trans
  have hb : ∫⁻ u, edist (π.displacedPosition u) (T u) ^ p ∂(μ.prod η : Measure _) ≤
      (ENNReal.ofReal r) ^ p := by
    apply (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal r ^ p) ?_).trans_eq
    · simp
    · change ∀ᵐ u ∂(μ : Measure X).prod (η : Measure (EuclideanSpace ℝ (Fin m))), _
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hr] with u hu
      apply ENNReal.rpow_le_rpow _ hp.le
      rw [edist_dist, dist_eq_norm]
      change ENNReal.ofReal ‖π.hat u.1 + π.adjoint u.2 - π.hat u.1‖ ≤ _
      rw [add_sub_cancel_left, π.adjoint.norm_map]
      exact ENNReal.ofReal_le_ofReal hu
  exact (ENNReal.rpow_le_rpow hb (one_div_nonneg.2 hp.le)).trans_eq (by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one])

theorem hasFiniteMoment_displacedLaw {p r : ℝ} (hp : 1 ≤ p) (hμ : HasFiniteMoment p (μ : Measure X))
    (hr : ∀ᵐ z ∂(η : Measure (EuclideanSpace ℝ (Fin m))), ‖z‖ ≤ r) :
    HasFiniteMoment p (π.displacedLaw μ η : Measure X) := by
  have hp0 := zero_lt_one.trans_le hp
  refine ⟨0, ?_⟩
  simp only [ofReal_dist_rpow hp0.le]
  rw [← wassersteinPow_dirac_right, ← wasserstein_rpow hp0]
  apply ENNReal.rpow_lt_top_of_nonneg hp0.le
  apply ne_top_of_le_ne_top _ (wasserstein_triangle radonSpace_of_polishSpace hp
    (π.displacedLaw μ η) (π.projectLaw μ) (diracProba 0))
  exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (π.wasserstein_displacedLaw_le μ η hp0 hr),
    wasserstein_ne_top hp (π.hasFiniteMoment_projectLaw hp hμ) (Wasserstein.dirac p (0 : X)).hasFiniteMoment⟩

/-- Perturbing the position changes a Lipschitz scalar test of the momentum by at most
the radius times its Lipschitz constant and the first velocity moment. -/
theorem dist_momentum_displaced_le {v : X → X} (hv : Integrable v (μ : Measure X))
    (φ : CylindricalFun X) (e : X) {K : ℝ≥0} (hK : LipschitzWith K (φ : X → ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hη : ∀ᵐ z ∂(η : Measure (EuclideanSpace ℝ (Fin m))), ‖z‖ ≤ r) :
    dist (∫ x, φ x * ⟪e, π.displacedField μ η v x⟫ ∂(π.displacedLaw μ η : Measure X))
      (∫ x, φ (π.hat x) * ⟪π.hat e, v x⟫ ∂(μ : Measure X)) ≤
        (K : ℝ) * r * ‖e‖ * ∫ x, ‖v x‖ ∂(μ : Measure X) := by
  let E := EuclideanSpace ℝ (Fin m)
  let a (x : X) : ℝ := ⟪π.hat e, v x⟫
  have ha (x : X) : ‖a x‖ ≤ ‖e‖ * ‖v x‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (π.norm_hat_le e) (norm_nonneg _))
  have hi : Integrable a (μ : Measure X) :=
    (hv.norm.const_mul ‖e‖).mono' (aestronglyMeasurable_const.inner hv.1) (.of_forall ha)
  obtain ⟨C, hC⟩ := φ.bounded
  have hζ : Measurable fun x : X ↦ φ x • e := φ.contDiff.continuous.measurable.smul measurable_const
  have hζb (x : X) : ‖φ x • e‖ ≤ C * ‖e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have hpair := π.integral_inner_displacedField μ η hv hζ hζb
  simp only [map_smul, real_inner_smul_left] at hpair
  let F (u : X × E) := φ (π.displacedPosition u) * a u.1
  let G (x : X) := φ (π.hat x) * a x
  have hF : Integrable F ((μ : Measure X).prod (η : Measure E)) :=
    (hi.comp_fst _).bdd_mul ((φ.contDiff.continuous.comp π.continuous_displacedPosition).aestronglyMeasurable)
      (.of_forall fun u ↦ hC (π.displacedPosition u))
  have hG : Integrable G (μ : Measure X) :=
    hi.bdd_mul ((φ.contDiff.continuous.comp π.hat.continuous).aestronglyMeasurable)
      (.of_forall fun x ↦ hC (π.hat x))
  have hG' : (∫ u : X × E, G u.1 ∂(μ : Measure X).prod (η : Measure E)) = ∫ x, G x ∂(μ : Measure X) := by
    simpa only [probReal_univ, one_smul] using (integral_fun_fst (μ := (μ : Measure X)) (ν := (η : Measure E)) G)
  rw [hpair]
  change dist (∫ u, F u ∂(μ : Measure X).prod (η : Measure E)) (∫ x, G x ∂(μ : Measure X)) ≤ _
  rw [← hG', dist_eq_norm, ← integral_sub hF (hG.comp_fst _)]
  apply (norm_integral_le_integral_norm _).trans
  have hmono : ∀ᵐ u : X × E ∂(μ : Measure X).prod (η : Measure E), ‖F u - G u.1‖ ≤
      ((K : ℝ) * r * ‖e‖) * ‖v u.1‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hη] with u hu
    have hd := hK.dist_le_mul (π.displacedPosition u) (π.hat u.1)
    rw [Real.dist_eq, dist_eq_norm] at hd
    change |φ (π.displacedPosition u) - φ (π.hat u.1)| ≤
      K * ‖π.hat u.1 + π.adjoint u.2 - π.hat u.1‖ at hd
    rw [add_sub_cancel_left, π.adjoint.norm_map] at hd
    have hφ := hd.trans (mul_le_mul_of_nonneg_left hu K.2)
    change ‖φ (π.displacedPosition u) * a u.1 - φ (π.hat u.1) * a u.1‖ ≤ _
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, mul_assoc ((K : ℝ) * r)]
    exact mul_le_mul hφ (ha _) (norm_nonneg _) (mul_nonneg K.2 hr)
  apply (integral_mono_ae (hF.sub (hG.comp_fst _)).norm
    ((hv.comp_fst (η : Measure E)).norm.const_mul _) hmono).trans_eq
  rw [integral_const_mul, integral_fun_fst (fun x ↦ ‖v x‖), probReal_univ, one_smul]

end OrthonormalProj

/-- The five assertions of AGS Proposition 8.3.3, using isometric coordinates for regularity
on the supporting subspace. The graph limit integrates against the original law. -/
structure IsRegularVelocityApproximation {k : ℕ → ℕ} (π : ∀ n, OrthonormalProj (k n) X)
    (p : ℝ) (μ : ProbabilityMeasure X) (v : X → X) (νs : ℕ → ProbabilityMeasure X)
    (vs : ℕ → X → X) : Prop where
  support_subset : ∀ n, (νs n : Measure X).support ⊆ Submodule.span ℝ (range (π n).vec)
  regular : ∀ n, IsRegularMeasure ((νs n : Measure X).map (π n).toCLM)
  measurable : ∀ n, Measurable (vs n)
  field_mem : ∀ n x, vs n x ∈ Submodule.span ℝ (range (π n).vec)
  divFree : ∀ n, IsDivFree (νs n : Measure X) (vs n)
  finiteMoment : ∀ n, HasFiniteMoment p (νs n : Measure X)
  memLp : ∀ n, MemLp (vs n) (ENNReal.ofReal p) (νs n : Measure X)
  tendsto_wasserstein : Tendsto (fun n ↦ wasserstein p (νs n) μ) atTop (𝓝 0)
  graphIntegral : ∀ (f : X × X → ℝ), Continuous f → ∀ A B : ℝ,
    (∀ z : X × X, |f z| ≤ A + B * (‖z.1‖ ^ p + ‖z.2‖ ^ p)) →
    Tendsto (fun n ↦ ∫ x, f (x, vs n x) ∂(νs n : Measure X)) atTop
      (𝓝 (∫ x, f (x, v x) ∂(μ : Measure X)))

/-- **AGS Proposition 8.3.3.** Every integrable divergence-free `Lp` velocity admits a
regular approximation along any prescribed orthogonal projections converging to the identity.
This permits constant full-rank projections in finite dimension. -/
theorem exists_regularVelocityApproximation {k : ℕ → ℕ} (π : ∀ n, OrthonormalProj (k n) X)
    (hπ : ∀ x, Tendsto (fun n ↦ (π n).hat x) atTop (𝓝 x)) {p : ℝ} (hp : 1 < p)
    {μ : ProbabilityMeasure X} (hμ : HasFiniteMoment p (μ : Measure X))
    {v : X → X} (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) (hd : IsDivFree (μ : Measure X) v) :
    ∃ νs vs, IsRegularVelocityApproximation π p μ v νs vs := by
  let R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hr0 : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose η hηac hηbd using fun n ↦ exists_absolutelyContinuous_ball (k n) (hr n)
  let νs (n : ℕ) := (π n).displacedLaw μ (η n)
  let vs (n : ℕ) := (π n).displacedField μ (η n) v
  have hp0 := zero_lt_one.trans hp
  have hνs n : HasFiniteMoment p (νs n : Measure X) := (π n).hasFiniteMoment_displacedLaw μ _ hp.le hμ (hηbd n)
  have hws : Tendsto (fun n ↦ wasserstein p (νs n) μ) atTop (𝓝 0) := by
    have hproj := OrthonormalProj.tendsto_wasserstein_projectLaw_of_tendsto π hπ hp.le hμ
    have hlim := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr0).add hproj
    simp only [ENNReal.ofReal_zero, zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) fun n ↦ ?_
    exact (wasserstein_triangle radonSpace_of_polishSpace hp.le (νs n) ((π n).projectLaw μ) μ).trans
      (add_le_add ((π n).wasserstein_displacedLaw_le μ _ hp0 (hηbd n)) le_rfl)
  refine ⟨νs, vs, fun n ↦ (π n).support_displacedLaw_subset μ _, fun n ↦ (π n).regular_displacedLaw_coordinates μ _ (hηac n),
    fun n ↦ (π n).measurable_displacedField μ _ v, fun n ↦ (π n).displacedField_mem_span μ _ v,
    fun n ↦ (π n).isDivFree_displacedField μ _ hd, hνs, fun n ↦ (π n).memLp_displacedField μ _ hp.le hv, hws, ?_⟩
  obtain ⟨ι, hi, ⟨d⟩⟩ := exists_weakNormData X
  let : Countable ι := hi
  let : MeasurableSpace (WeakNormSpace d) := borel _
  let : BorelSpace (WeakNormSpace d) := ⟨rfl⟩
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  have hw : WeaklyConvergesVec d νs μ vs v := by
    intro φ j
    obtain ⟨C, hC⟩ := φ.bounded
    obtain ⟨K, hK⟩ := φ.exists_lipschitzWith
    let e := d.basis j
    have hbase : Tendsto (fun n ↦ ∫ x, φ ((π n).hat x) * ⟪(π n).hat e, v x⟫ ∂(μ : Measure X))
        atTop (𝓝 (∫ x, φ x * ⟪e, v x⟫ ∂(μ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (C * ‖e‖) * ‖v x‖)
        (fun n ↦ ?_) (hd.1.norm.const_mul _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · exact (φ.contDiff.continuous.comp (π n).hat.continuous).aestronglyMeasurable.mul
          (aestronglyMeasurable_const.inner hd.1.1)
      · rw [norm_mul, Real.norm_eq_abs, mul_assoc]
        apply mul_le_mul (hC _) _ (norm_nonneg _) ((abs_nonneg (φ 0)).trans (hC 0))
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((π n).norm_hat_le e) (norm_nonneg _))
      · exact (φ.contDiff.continuous.continuousAt.tendsto.comp (hπ x)).mul ((hπ e).inner tendsto_const_nhds)
    apply hbase.congr_dist
    have hlim := ((hr0.const_mul (K : ℝ)).mul_const ‖e‖).mul_const (∫ x, ‖v x‖ ∂(μ : Measure X))
    simp only [mul_zero, zero_mul] at hlim
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlim
    exact (dist_comm _ _).le.trans ((π n).dist_momentum_displaced_le μ _ hd.1 φ e hK (hr n).le (hηbd n))
  have hf := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
    ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hp0.le] at hf
  have hbound n : ∫⁻ x, ‖vs n x‖ₑ ^ p ∂(νs n : Measure X) ≤ ∫⁻ x, ‖v x‖ₑ ^ p ∂(μ : Measure X) :=
    (π n).lintegral_displacedField_le μ _ hp.le hv.aestronglyMeasurable.aemeasurable hf.ne
  have hs : StronglyConvergesVecLp d p νs μ vs v :=
    (stronglyConvergesVecLp_iff_lintegral hp0).2 ⟨hw, limsup_le_of_le (by isBoundedDefault) (.of_forall hbound)⟩
  have hW : Tendsto (fun n ↦ (⟨νs n, hνs n⟩ : Wasserstein X p)) atTop (𝓝 (⟨μ, hμ⟩ : Wasserstein X p)) :=
    tendsto_iff_edist_tendsto_0.2 hws
  have ⟨hn, hu⟩ := (Wasserstein.tendsto_iff_narrow_unifIntegrable (0 : X)).1 hW
  intro f hfc A B hg
  exact (d.tendsto_integral_of_stronglyConvergesVecLp hp hn hu
    (fun n ↦ ((π n).measurable_displacedField μ _ v).aemeasurable) hf.ne hbound hd.1 hs hfc hg).2.2

/-- The sequence prescribed by a countable orthonormal basis in Proposition 8.3.3. -/
theorem exists_regularVelocityApproximation_basis (b : HilbertBasis ℕ ℝ X)
    {p : ℝ} (hp : 1 < p) {μ : ProbabilityMeasure X} (hμ : HasFiniteMoment p (μ : Measure X))
    {v : X → X} (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) (hd : IsDivFree (μ : Measure X) v) :
    ∃ νs vs, IsRegularVelocityApproximation (WeakNormData.standard b).stdProj p μ v νs vs :=
  exists_regularVelocityApproximation _ (WeakNormData.standard b).tendsto_stdProj_hat hp hμ hv hd

/-- In finite dimension use the whole space at every step, for any choice of orthonormal basis. -/
theorem exists_regularVelocityApproximation_finite {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ X)
    {p : ℝ} (hp : 1 < p) {μ : ProbabilityMeasure X} (hμ : HasFiniteMoment p (μ : Measure X))
    {v : X → X} (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) (hd : IsDivFree (μ : Measure X) v) :
    ∃ νs vs, IsRegularVelocityApproximation (fun _ ↦ (⟨b, b.orthonormal⟩ : OrthonormalProj m X))
      p μ v νs vs := by
  apply exists_regularVelocityApproximation _ _ hp hμ hv hd
  intro x
  have he : (⟨b, b.orthonormal⟩ : OrthonormalProj m X).hat x = x := by
    change (∑ i, ⟪x, b i⟫ • b i) = x
    simpa only [real_inner_comm x] using b.sum_repr' x
  simp only [he, tendsto_const_nhds]

namespace IsRegularVelocityApproximation

variable {k : ℕ → ℕ} {π : ∀ n, OrthonormalProj (k n) X} {p : ℝ} {μ : ProbabilityMeasure X}
  {v : X → X} {νs : ℕ → ProbabilityMeasure X} {vs : ℕ → X → X}
  (h : IsRegularVelocityApproximation π p μ v νs vs)

include h

omit [SeparableSpace X] [BorelSpace X] in
/-- The final norm conclusion of Proposition 8.3.3. -/
theorem tendsto_eLpNorm (hp : 1 < p) (hv : MemLp v (ENNReal.ofReal p) (μ : Measure X)) :
    Tendsto (fun n ↦ eLpNorm (vs n) (ENNReal.ofReal p) (νs n : Measure X)) atTop
      (𝓝 (eLpNorm v (ENNReal.ofReal p) (μ : Measure X))) := by
  have hp0 := zero_lt_one.trans hp
  have hm := h.graphIntegral (fun z ↦ ‖z.2‖ ^ p)
    (continuous_snd.norm.rpow_const (fun _ ↦ Or.inr hp0.le)) 0 1 (fun z ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), zero_add, one_mul]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
  have hp' := (ENNReal.ofReal_pos.2 hp0).ne'
  simp only [MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top hv,
    MemLp.eLpNorm_eq_integral_rpow_norm hp' ENNReal.ofReal_ne_top (h.memLp _),
    ENNReal.toReal_ofReal hp0.le]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hm.rpow_const (Or.inr (inv_nonneg.2 hp0.le)))

omit [SeparableSpace X] [BorelSpace X] in
/-- The final momentum conclusion, tested against any bounded continuous vector field. -/
theorem tendsto_integral_inner (hp : 1 ≤ p) {ζ : X → X} (hζ : Continuous ζ)
    {C : ℝ} (hC : ∀ x, ‖ζ x‖ ≤ C) :
    Tendsto (fun n ↦ ∫ x, ⟪ζ x, vs n x⟫ ∂(νs n : Measure X)) atTop
      (𝓝 (∫ x, ⟪ζ x, v x⟫ ∂(μ : Measure X))) := by
  have hC0 := (norm_nonneg (ζ 0)).trans (hC 0)
  apply h.graphIntegral (fun z ↦ ⟪ζ z.1, z.2⟫) ((hζ.comp continuous_fst).inner continuous_snd) C C
  intro z
  have hz : ‖z.2‖ ≤ 1 + ‖z.2‖ ^ p := by
    by_cases hz : 1 ≤ ‖z.2‖
    · have he := Real.rpow_le_rpow_of_exponent_le hz hp
      rw [Real.rpow_one] at he
      linarith
    · linarith [Real.rpow_nonneg (norm_nonneg z.2) p]
  calc |⟪ζ z.1, z.2⟫| ≤ C * ‖z.2‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
    _ ≤ C * (1 + ‖z.2‖ ^ p) := mul_le_mul_of_nonneg_left hz hC0
    _ ≤ C + C * (‖z.1‖ ^ p + ‖z.2‖ ^ p) := by
      nlinarith [mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg z.1) p)]

end IsRegularVelocityApproximation

end GradientFlows
