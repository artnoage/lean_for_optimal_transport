module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxBounds
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! Spatial estimates for the squared Hopf–Lax cutoff cosine. Author: codex. -/

@[expose] public section

namespace EVIPaper

open Set Filter
open scoped Topology NNReal

private theorem hasDerivAt_cos_sq (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.cos r ^ 2) (-Real.sin (2 * x)) x := by
  convert (Real.hasDerivAt_cos x).pow 2 using 1
  rw [Real.sin_two_mul]
  ring

/-- Squaring the cutoff cosine makes the derivative zero at the cutoff from both sides. -/
theorem hasDerivAt_hopfLaxCos_sq (x : ℝ) :
    HasDerivAt (fun r ↦ hopfLaxCos r ^ 2) (-Real.sin (2 * min x (Real.pi / 2))) x := by
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rcases lt_trichotomy x (Real.pi / 2) with hx | rfl | hx
  · rw [min_eq_left hx.le]
    apply (hasDerivAt_cos_sq x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with z hz using by
      simp [hopfLaxCos, min_eq_left hz.le]
  · simp only [min_self, hpi, Real.sin_pi, neg_zero]
    have hl : HasDerivWithinAt (fun r ↦ hopfLaxCos r ^ 2) 0 (Iic (Real.pi / 2)) (Real.pi / 2) := by
      have hd : HasDerivAt (fun r : ℝ ↦ Real.cos r ^ 2) 0 (Real.pi / 2) := by
        simpa only [hpi, Real.sin_pi, neg_zero] using hasDerivAt_cos_sq (Real.pi / 2)
      apply hd.hasDerivWithinAt.congr
      · intro z hz
        rw [hopfLaxCos, min_eq_left hz]
      · simp [hopfLaxCos]
    have hr : HasDerivWithinAt (fun r ↦ hopfLaxCos r ^ 2) 0 (Ici (Real.pi / 2)) (Real.pi / 2) := by
      apply (hasDerivAt_const (Real.pi / 2) (0 : ℝ)).hasDerivWithinAt.congr
      · intro z hz
        simp [hopfLaxCos_of_far hz]
      · simp [hopfLaxCos_of_far le_rfl]
    exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hl.union hr)
  · simp only [min_eq_right hx.le, hpi, Real.sin_pi, neg_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with z hz using by simp [hopfLaxCos_of_far hz.le]

theorem lipschitzWith_hopfLaxCos_sq : LipschitzWith 1 (fun x : ℝ ↦ hopfLaxCos x ^ 2) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_hopfLaxCos_sq x).differentiableAt)
  intro x
  rw [(hasDerivAt_hopfLaxCos_sq x).deriv]
  change ‖-Real.sin (2 * min x (Real.pi / 2))‖ ≤ (1 : ℝ)
  simpa only [norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one (2 * min x (Real.pi / 2))

/-- In every pseudometric space the squared angular profile is globally one-Lipschitz. -/
theorem lipschitzWith_hopfLaxCos_sq_dist {X : Type*} [PseudoMetricSpace X] (y : X) :
    LipschitzWith 1 (fun x ↦ hopfLaxCos (dist x y) ^ 2) := by
  simpa only [one_mul, Function.comp_def] using lipschitzWith_hopfLaxCos_sq.comp (LipschitzWith.dist_left y)

private noncomputable def correctedCos (x : ℝ) : ℝ := hopfLaxCos x ^ 2 + x ^ 2

private theorem hasDerivAt_correctedCos (x : ℝ) :
    HasDerivAt correctedCos (2 * x - Real.sin (2 * min x (Real.pi / 2))) x := by
  change HasDerivAt (fun r ↦ hopfLaxCos r ^ 2 + r ^ 2) _ _
  convert (hasDerivAt_hopfLaxCos_sq x).add (hasDerivAt_pow 2 x) using 1
  ring

private theorem convexOn_correctedCos : ConvexOn ℝ univ correctedCos := by
  apply Monotone.convexOn_univ_of_deriv (fun x ↦ (hasDerivAt_correctedCos x).differentiableAt)
  intro x y hxy
  rw [(hasDerivAt_correctedCos x).deriv, (hasDerivAt_correctedCos y).deriv]
  have hmin := (LipschitzWith.id.min_const (Real.pi / 2)).dist_le_mul y x
  simp only [id_eq, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmin
  have hsin := Real.abs_sin_sub_sin_le (2 * min y (Real.pi / 2)) (2 * min x (Real.pi / 2))
  rw [← mul_sub, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hsin
  have h := (le_abs_self _).trans (hsin.trans (mul_le_mul_of_nonneg_left hmin zero_le_two))
  linarith

private theorem monotoneOn_correctedCos : MonotoneOn correctedCos (Ici 0) := by
  have hd : Differentiable ℝ correctedCos := fun x ↦ (hasDerivAt_correctedCos x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
  intro x hx
  have hx' : 0 ≤ x := interior_subset hx
  rw [(hasDerivAt_correctedCos x).deriv]
  exact sub_nonneg.mpr ((Real.sin_le (mul_nonneg zero_le_two (le_min hx' Real.pi_div_two_pos.le))).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two))

private theorem convexOn_correctedCos_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    ConvexOn ℝ univ (fun x ↦ correctedCos (dist x y)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz a b ha hb hab
  have hd := (convexOn_univ_dist y).2 hx hz ha hb hab
  apply (monotoneOn_correctedCos (dist_nonneg : 0 ≤ dist (a • x + b • z) y)
    (show 0 ≤ a * dist x y + b * dist z y by positivity) hd).trans
  exact convexOn_correctedCos.2 (mem_univ _) (mem_univ _) ha hb hab

/-- The squared cutoff cosine is semiconvex with Hessian lower bound `−2 I`. -/
theorem convexOn_hopfLaxCos_sq_add_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) : ConvexOn ℝ univ (fun x ↦ hopfLaxCos (dist x y) ^ 2 + ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz a b ha hb hab
  have h := (convexOn_correctedCos_dist y).2 hx hz ha hb hab
  simp only [correctedCos, smul_eq_mul] at h ⊢
  have hshift :
      ‖a • x + b • z‖ ^ 2 - dist (a • x + b • z) y ^ 2 =
        a * (‖x‖ ^ 2 - dist x y ^ 2) + b * (‖z‖ ^ 2 - dist z y ^ 2) := by
    simp only [dist_eq_norm, norm_sub_sq_real, inner_add_left, real_inner_smul_left]
    linear_combination ‖y‖ ^ 2 * hab
  linarith only [h, hshift]

/-- The spatial regularity constant of LMS23, Proposition 4.1(2). -/
noncomputable def hopfLaxLambda (t a : ℝ) : ℝ := 1 / (t * (1 + 2 * t * a))

private noncomputable def regularWeight (t : ℝ) (v : EReal) : ℝ :=
  if v = ⊤ then 0 else 1 / (2 * t) / (1 + 2 * t * v.toReal)

private theorem regularWeight_spec {t a : ℝ} (ht : 0 < t) (hD : 0 < 1 + 2 * t * a)
    {v : EReal} (hv : (a : EReal) ≤ v) :
    0 ≤ regularWeight t v ∧ regularWeight t v ≤ hopfLaxLambda t a / 2 ∧
      ∀ k, hopfLaxKernel t k v = ((1 / (2 * t) - regularWeight t v * k ^ 2 : ℝ) : EReal) := by
  have hB : hopfLaxLambda t a / 2 = 1 / (2 * t) / (1 + 2 * t * a) := by
    rw [hopfLaxLambda]
    field_simp [ht.ne', hD.ne']
  rw [hB]
  induction v using EReal.rec with
  | bot => exact False.elim ((EReal.bot_lt_coe a).not_ge hv)
  | top =>
    simp [regularWeight]
    positivity
  | coe v =>
    have hav := EReal.coe_le_coe_iff.mp hv
    have hden := add_le_add_right (mul_le_mul_of_nonneg_left hav (show 0 ≤ 2 * t by positivity)) 1
    have hden' : 1 + 2 * t * a ≤ 1 + 2 * t * v := by linarith only [hden]
    have hpos := hD.trans_le hden'
    simp only [regularWeight, EReal.coe_ne_top, ite_false, EReal.toReal_coe]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by positivity) hD hden', fun k ↦ ?_⟩
    rw [hopfLaxKernel_regular hpos]
    congr 1
    ring

private theorem forward_isGLB {X : Type*} [PseudoMetricSpace X] {t a : ℝ} (ht : 0 < t)
    (hD : 0 < 1 + 2 * t * a) {u : X → EReal} (hu : ∀ y, (a : EReal) ≤ u y) (x : X) :
    IsGLB (range fun y ↦ 1 / (2 * t) - regularWeight t (u y) * hopfLaxCos (dist x y) ^ 2)
      (forwardHopfLax t u x).toReal := by
  have hlo : ((a / (1 + 2 * t * a) : ℝ) : EReal) ≤ forwardHopfLax t u x := by
    rw [← hopfLaxKernel_one_regular ht hD, ← forwardHopfLax_const ht _ x]
    exact forwardHopfLax_mono ht hu x
  have he := EReal.coe_toReal ((forwardHopfLax_le_cap ht u x).trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hlo).ne'
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    apply EReal.coe_le_coe_iff.mp
    rw [he, ← (regularWeight_spec ht hD (hu y)).2.2]
    exact forwardHopfLax_le_kernel ht u x y
  · intro w hw
    apply EReal.coe_le_coe_iff.mp
    rw [he, forwardHopfLax_of_pos ht]
    apply le_iInf
    intro y
    rw [(regularWeight_spec ht hD (hu y)).2.2]
    exact EReal.coe_le_coe (hw ⟨y, rfl⟩)

/-- The angular Lipschitz estimate gives half the semiconcavity constant for the forward operator. -/
theorem lipschitzWith_forwardHopfLax {X : Type*} [PseudoMetricSpace X] {t a : ℝ}
    (ht : 0 < t) (hD : 0 < 1 + 2 * t * a) {u : X → EReal} (hu : ∀ y, (a : EReal) ≤ u y) :
    LipschitzWith (Real.toNNReal (hopfLaxLambda t a / 2)) (fun x ↦ (forwardHopfLax t u x).toReal) := by
  apply LipschitzWith.of_le_add_mul'
  intro x z
  apply sub_le_iff_le_add.mp
  apply (forward_isGLB ht hD hu z).2
  rintro _ ⟨y, rfl⟩
  have hx := (forward_isGLB ht hD hu x).1 ⟨y, rfl⟩
  have hz := (lipschitzWith_hopfLaxCos_sq_dist y).le_add_mul z x
  simp only [NNReal.coe_one, one_mul, dist_comm z x] at hz
  have hβ := regularWeight_spec ht hD (hu y)
  have h₁ := mul_le_mul_of_nonneg_left hz hβ.1
  have h₂ := mul_le_mul_of_nonneg_right hβ.2.1 (dist_nonneg : 0 ≤ dist x z)
  nlinarith only [hx, h₁, h₂]

/-- Subtracting the Hilbert norm square with coefficient `Λ / 2` makes the forward operator concave. -/
theorem concaveOn_forwardHopfLax_sub_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a : ℝ} (ht : 0 < t) (hD : 0 < 1 + 2 * t * a) {u : E → EReal} (hu : ∀ y, (a : EReal) ≤ u y) :
    ConcaveOn ℝ univ (fun x ↦ (forwardHopfLax t u x).toReal - hopfLaxLambda t a / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx z hz l m hl hm hlm
  simp only [smul_eq_mul]
  apply le_sub_iff_add_le.mpr
  apply (forward_isGLB ht hD hu (l • x + m • z)).2
  rintro _ ⟨y, rfl⟩
  have hβ := regularWeight_spec ht hD (hu y)
  have h₁ := (convexOn_hopfLaxCos_sq_add_norm_sq y).2 hx hz hl hm hlm
  have hnorm : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2
  have h₂ := hnorm.2 hx hz hl hm hlm
  simp only [smul_eq_mul] at h₁ h₂
  have h₃ := (forward_isGLB ht hD hu x).1 ⟨y, rfl⟩
  have h₄ := (forward_isGLB ht hD hu z).1 ⟨y, rfl⟩
  have heq : (1 / (2 * t)) * (l + m) = 1 / (2 * t) := by rw [hlm, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hβ.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hβ.2.1),
    mul_le_mul_of_nonneg_left h₃ hl, mul_le_mul_of_nonneg_left h₄ hm, heq]

/-- The Lipschitz and semiconcavity assertions of LMS23, Proposition 4.1(2), at source times. -/
theorem forwardHopfLax_spatial_regularity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : -1 / 2 ≤ a) {u : E → EReal}
    (hu : ∀ y, (a : EReal) ≤ u y) :
    LipschitzWith (Real.toNNReal (hopfLaxLambda t a)) (fun x ↦ (forwardHopfLax t u x).toReal) ∧
      ConcaveOn ℝ univ (fun x ↦ (forwardHopfLax t u x).toReal - hopfLaxLambda t a / 2 * ‖x‖ ^ 2) := by
  have hD : 0 < 1 + 2 * t * a := by nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr ha)]
  have hL : 0 ≤ hopfLaxLambda t a := div_nonneg zero_le_one (mul_nonneg ht.le hD.le)
  exact ⟨(lipschitzWith_forwardHopfLax ht hD hu).weaken (Real.toNNReal_mono (by linarith only [hL])),
    concaveOn_forwardHopfLax_sub_norm_sq ht hD hu⟩

theorem hopfLaxLambda_le_time_bound {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : -1 / 2 ≤ a) :
    hopfLaxLambda t a ≤ 1 / (t * (1 - t)) := by
  apply one_div_le_one_div_of_le (mul_pos ht (sub_pos.mpr ht'))
  exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr ha)]) ht.le

/-- If the lower bound itself is infinite, every positive-time profile is constant
at the cap. Its Lipschitz and semiconcavity constants can both be chosen to be zero. -/
theorem forwardHopfLax_spatial_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 < t) {u : E → EReal} (hu : ∀ y, u y = ⊤) :
    LipschitzWith 0 (fun x ↦ (forwardHopfLax t u x).toReal) ∧
      ConcaveOn ℝ univ (fun x ↦ (forwardHopfLax t u x).toReal) := by
  have const : (fun x ↦ (forwardHopfLax t u x).toReal) = fun _ : E ↦ 1 / (2 * t) := by
    funext x
    rw [show u = fun _ ↦ ⊤ from funext hu, forwardHopfLax_const ht, hopfLaxKernel_top, EReal.toReal_coe]
  rw [const]
  exact ⟨LipschitzWith.const _, concaveOn_const _ convex_univ⟩

end EVIPaper
