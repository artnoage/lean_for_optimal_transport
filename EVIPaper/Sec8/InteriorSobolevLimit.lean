module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Sec8.InteriorMollification
public import EVIPaper.Sec8.PressureGradient
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-! Weak gradients of almost-everywhere limits from interior Dirichlet bounds.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.InteriorSobolevLimit

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff
open InteriorMollification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Integration by parts against a compactly supported smooth vector field. -/
private theorem smooth_parts {K : Set V} {ξ : V → V} (hξ : IsCompactInteriorPressureTest K ξ)
    {u : V → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫ x, u x * LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap) =
      -(∫ x, fderiv ℝ u x (ξ x)) := by
  let e := stdOrthonormalBasis ℝ V
  let c i := (innerSL ℝ (e i)) ∘ ξ
  have hc i : ContDiff ℝ 1 (c i) :=
    (innerSL ℝ (e i)).contDiff.comp (hξ.1.of_le (by norm_num))
  have hs i : HasCompactSupport (c i) :=
    hξ.2.1.comp_left (show (innerSL ℝ (e i)) 0 = 0 from map_zero _)
  have hc' i x : fderiv ℝ (c i) x = (innerSL ℝ (e i)).comp (fderiv ℝ ξ x) :=
    ((innerSL ℝ (e i)).hasFDerivAt.comp x
      (hξ.1.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have ht x : LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap =
      ∑ i, fderiv ℝ (c i) x (e i) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    simp [LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply, hc']
  have hu' x : (∑ i, fderiv ℝ u x (e i) * c i x) = fderiv ℝ u x (ξ x) := by
    conv_rhs => rw [← e.sum_repr' (ξ x), map_sum]
    simp [c, map_smul, mul_comm, Function.comp_def]
  have hi i : Integrable (fun x ↦ u x * fderiv ℝ (c i) x (e i)) volume :=
    (hu.continuous.mul (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (((hs i).fderiv_apply ℝ (e i)).mul_left)
  have hj i : Integrable (fun x ↦ fderiv ℝ u x (e i) * c i x) volume :=
    ((((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hc i).continuous)).integrable_of_hasCompactSupport (hs i).mul_left
  have hb i := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
    (v := e i) (hj i) (hi i) ((hu.continuous.mul (hc i).continuous).integrable_of_hasCompactSupport
      (hs i).mul_left) (fun x _ ↦ hu.differentiable one_ne_zero x)
      (fun x _ ↦ (hc i).differentiable one_ne_zero x)
  simp_rw [ht, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  simp_rw [hb]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ ↦ hj i)]
  simp_rw [hu']

/-- The action of an interior test is bounded by the Dirichlet integral on any compact
subset containing its support. -/
private theorem smooth_bound {K S : Set V} (hK : IsCompact K) (hS : IsCompact S)
    {ξ : V → V} (hξ : IsCompactInteriorPressureTest K ξ) (hs : tsupport ξ ⊆ S)
    {u : V → ℝ} (hu : ContDiff ℝ 1 u) :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    |pressurePairing ref (fun x : K ↦ u x) ξ| ≤
      Real.sqrt (∫ x in S, ‖fderiv ℝ u x‖^2) * Real.sqrt (∫ x : K, ‖ξ x‖^2 ∂ref) := by
  intro ref
  let D x := LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap
  have hleft : pressurePairing ref (fun x : K ↦ u x) ξ = ∫ x, u x * D x := by
    change (∫ x : K, u x * D x ∂ref) = _
    dsimp only [ref]
    rw [integral_subtype_comap hK.measurableSet (fun x ↦ u x * D x)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    dsimp [D]
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hx (interior_subset (hξ.2.2 h)))]
    simp
  have hright : (∫ x : K, ‖ξ x‖^2 ∂ref) = ∫ x in S, ‖ξ x‖^2 := by
    dsimp only [ref]
    rw [integral_subtype_comap hK.measurableSet (fun x ↦ ‖ξ x‖^2)]
    have eqall (T : Set V) (hT : tsupport ξ ⊆ T) :
        (∫ x in T, ‖ξ x‖^2) = ∫ x, ‖ξ x‖^2 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hT h))]
    rw [eqall K (hξ.2.2.trans interior_subset), eqall S hs]
  have hang : (∫ x in S, fderiv ℝ u x (ξ x)) = ∫ x, fderiv ℝ u x (ξ x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))]
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict S)
    Real.HolderConjugate.two_two (f := fun x ↦ ‖fderiv ℝ u x‖) (g := fun x ↦ ‖ξ x‖)
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)
    (by
      norm_num only [ENNReal.ofReal_ofNat]
      apply (memLp_two_iff_integrable_sq (hu.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).mpr
      exact ((hu.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hS)
    (by
      norm_num only [ENNReal.ofReal_ofNat]
      apply (memLp_two_iff_integrable_sq hξ.1.continuous.norm.aestronglyMeasurable).mpr
      exact (hξ.1.continuous.norm.pow 2).continuousOn.integrableOn_compact hS)
  rw [hleft, smooth_parts hξ hu, abs_neg, ← hang, hright]
  apply (abs_integral_le_integral_abs).trans
  apply (setIntegral_mono_on
    (((hu.continuous_fderiv one_ne_zero).clm_apply hξ.1.continuous).abs.continuousOn.integrableOn_compact hS)
    (((hu.continuous_fderiv one_ne_zero).norm.mul hξ.1.continuous.norm).continuousOn.integrableOn_compact hS)
    hS.measurableSet (fun x _ ↦ (fderiv ℝ u x).le_opNorm (ξ x))).trans
  simpa only [Pi.mul_apply, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hcs

private theorem pairing_tendsto {K : Set V} (ref : Measure K) {ξ : V → V}
    (hξ : IsCompactInteriorPressureTest K ξ) {F : ℕ → K → ℝ} {f g : K → ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) ref) (hg : Integrable g ref)
    (hbound : ∀ n, ∀ᵐ x ∂ref, ‖F n x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂ref, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ pressurePairing ref (F n) ξ) atTop (𝓝 (pressurePairing ref f ξ)) := by
  let d (x : K) := LinearMap.trace ℝ V (fderiv ℝ ξ x).toLinearMap
  have hd : Continuous d := hξ.continuous_divergence.comp continuous_subtype_val
  obtain ⟨C,hC⟩ := hξ.hasCompactSupport_divergence.exists_bound_of_continuous hξ.continuous_divergence
  apply tendsto_integral_of_dominated_convergence (fun x ↦ g x * ‖d x‖)
  · exact fun n ↦ (hF n).mul hd.aestronglyMeasurable
  · exact hg.mul_bdd hd.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC (x : V))
  · intro n
    filter_upwards [hbound n] with x hx
    exact (norm_mul (F n x) (d x)).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · filter_upwards [hlim] with x hx
    exact hx.mul_const (d x)

private noncomputable def cut (a x : ℝ) : ℝ := Real.sin (a*x)/a

private theorem cut_deriv {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (cut a) (Real.cos (a*x)) x := by
  unfold cut
  simpa [ha.ne'] using (((hasDerivAt_id x).const_mul a).sin.div_const a)

private theorem cut_cont (a : ℝ) : ContDiff ℝ 1 (cut a) := by unfold cut; fun_prop

private theorem cut_norm {a : ℝ} (ha : 0 < a) (x : ℝ) : ‖cut a x‖ ≤ ‖x‖ := by
  rw [cut, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ha, mul_comm])

private theorem cut_tendsto {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha0 : Tendsto a atTop (𝓝 0))
    (x : ℝ) : Tendsto (fun n ↦ cut (a n) x) atTop (𝓝 x) := by
  by_cases hx : x = 0
  · simp [hx, cut]
  have eq (n : ℕ) : cut (a n) x = Real.sinc (a n*x)*x := by
    rw [cut, Real.sinc_of_ne_zero (mul_ne_zero (ha n).ne' hx)]; field_simp
  simp_rw [eq]
  have h : Tendsto (fun n ↦ a n*x) atTop (𝓝 0) := by simpa using ha0.mul_const x
  simpa using (Real.continuous_sinc.continuousAt.tendsto.comp h).mul_const x

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem eventually_support {K : Set V} {ξ : V → V}
    (hξ : IsCompactInteriorPressureTest K ξ) :
    ∀ᶠ n in atTop, tsupport ξ ⊆ inset K (kernel V n).rOut := by
  obtain ⟨r, hr, hbuffer⟩ := hξ.2.1.exists_cthickening_subset_open isOpen_interior hξ.2.2
  filter_upwards [(radius_tendsto (V := V)).eventually_lt_const (show 0 < r/2 by linarith)] with n hn
  intro x hx z hz
  apply interior_subset (hbuffer (Metric.mem_cthickening_of_dist_le (x+z) x r (tsupport ξ) hx ?_))
  rw [dist_eq_norm, add_sub_cancel_left]
  have hle : ‖z‖ ≤ 2*(kernel V n).rOut := by simpa [mem_closedBall] using hz
  linarith

/-- An almost-everywhere limit in `L²` has an `L²` distributional gradient if its smooth
approximants have uniformly bounded Dirichlet integrals on the expanding interior
insets. Bounded smooth contractions justify taking the limit in each test integral. -/
theorem of_interior_dirichlet_bounds {K : Set V} (hK : IsCompact K)
    (u : ℕ → V → ℝ) (hu : ∀ n, ContDiff ℝ 1 (u n)) {B : ℝ}
    (hgrad : ∀ n, (∫ x in inset K (kernel V n).rOut, ‖fderiv ℝ (u n) x‖^2) ≤ B)
    {f : K → ℝ} :
    let ref := (volume : Measure V).comap (Subtype.val : K → V)
    MemLp f 2 ref → (∀ᵐ x : K ∂ref, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) →
    ∃ v : Lp V 2 ref, ‖v‖ ≤ Real.sqrt B ∧ ∀ ξ : V → V, IsCompactInteriorPressureTest K ξ →
      -pressurePairing ref f ξ = ∫ x : K, ⟪v x, ξ x⟫ ∂ref := by
  intro ref hf hlim
  let _ : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
  apply weakGradient_of_test_bound ref ref (hf.integrable (by norm_num)) (Real.sqrt_nonneg B)
  intro ξ hξ
  have bound (a : ℝ) (ha : 0 < a) :
      |pressurePairing ref (fun x ↦ cut a (f x)) ξ| ≤
        Real.sqrt B * Real.sqrt (∫ x : K, ‖ξ x‖^2 ∂ref) := by
    have ht := pairing_tendsto ref hξ (F := fun n x ↦ cut a (u n x))
      (f := fun x ↦ cut a (f x))
      (fun n ↦ ((cut_cont a).continuous.comp ((hu n).continuous.comp continuous_subtype_val)).aestronglyMeasurable)
      (integrable_const (1/a))
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [cut, Real.norm_eq_abs, abs_div, abs_of_pos ha]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ha.le)
      (hlim.mono fun x hx ↦ (cut_cont a).continuous.continuousAt.tendsto.comp hx)
    apply le_of_tendsto ht.abs
    filter_upwards [eventually_support hξ] with n hn
    let S := inset K (kernel V n).rOut
    have hS : IsCompact S := isCompact_inset hK (kernel V n).rOut_pos.le
    have hcut := (cut_cont a).comp (hu n)
    have hder x : ‖fderiv ℝ (cut a ∘ u n) x‖ ≤ ‖fderiv ℝ (u n) x‖ := by
      rw [((cut_deriv ha (u n x)).comp_hasFDerivAt x
        ((hu n).differentiable one_ne_zero x).hasFDerivAt).fderiv, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    have hE : (∫ x in S, ‖fderiv ℝ (cut a ∘ u n) x‖^2) ≤ B :=
      (setIntegral_mono_on (((hcut.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hS)
        ((((hu n).continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_compact hS)
        hS.measurableSet (fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hder x) 2)).trans (hgrad n)
    exact (smooth_bound hK hS hξ hn hcut).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _))
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have ht := pairing_tendsto ref hξ (F := fun n x ↦ cut (a n) (f x)) (f := f)
    (fun n ↦ (cut_cont (a n)).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (hf.integrable (by norm_num)).norm
    (fun n ↦ ae_of_all _ fun x ↦ cut_norm (ha n) (f x))
    (ae_of_all _ fun x ↦ cut_tendsto ha tendsto_one_div_add_atTop_nhds_zero_nat (f x))
  exact le_of_tendsto ht.abs (Eventually.of_forall fun n ↦ bound (a n) (ha n))

end EVIPaper.Sec8.InteriorSobolevLimit
