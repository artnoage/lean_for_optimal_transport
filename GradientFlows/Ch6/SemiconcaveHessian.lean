module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). -/

public import GradientFlows.Ch5.Aleksandrov
public import GradientFlows.Ch6.OptimalMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Convex.Deriv

/-!
# Local Aleksandrov for semiconcave functions and `C²` inverse gradient regularity

Supporting analytic lemmas for AGS Theorem 6.2.7 (pp. 142–144):

* `GradientFlows.convexMcShane`: extends a convex Lipschitz function on a nonempty convex set `s`
  to a globally convex function on `E` agreeing with it on `s`.
* `GradientFlows.aleksandrov_of_semiconcaveOn_closedBall`: applies `GradientFlows.aleksandrov`
  to a locally semiconcave function on a closed ball, yielding a.e. differentiability, a symmetric
  classical second-order Taylor expansion, and a classically differentiable selection agreeing with
  `gradient φ` a.e. on the open ball.
* `GradientFlows.isSymmetric_fderiv_gradient_of_contDiffAt` and
  `GradientFlows.isLittleO_taylor_of_contDiffAt`: symmetry of the Hessian and classical
  second-order Taylor expansion for `C²` functions on a real inner product space.
* `GradientFlows.convexOn_quad_sub_of_norm_hessian_le`: if `‖∇²h‖ ≤ C` on a convex subset of an
  open set where `h` is `C²`, then `x ↦ (C / 2) ‖x‖² - h x` is convex there.
* `GradientFlows.hasFDerivAt_subdiffInv_of_ne_zero`: Inverse Function Theorem for `(∂h)⁻¹` at
  `∇h(z₀)` when `h` is strictly convex, `C¹(E) ∩ C²(E \ {0})`, and `∇²h(z₀) > 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric Asymptotics
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

/-! ### Convex McShane extension -/

section ConvexMcShane

variable {E : Type*} [NormedAddCommGroup E]

/-- Convex McShane extension `x ↦ inf_{z ∈ s} (f z + L * ‖x - z‖)` of a convex `L`-Lipschitz
function on a convex set `s`. -/
noncomputable def convexMcShane (f : E → ℝ) (L : ℝ≥0) (s : Set E) (x : E) : ℝ :=
  sInf ((fun z ↦ f z + (L : ℝ) * ‖x - z‖) '' s)

private lemma convexMcShane_bddBelow {f : E → ℝ} {L : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith L f s) {z₀ : E} (hz₀ : z₀ ∈ s) (x : E) :
    BddBelow ((fun z ↦ f z + (L : ℝ) * ‖x - z‖) '' s) := by
  refine ⟨f z₀ - (L : ℝ) * ‖x - z₀‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hlip : |f z₀ - f z| ≤ (L : ℝ) * ‖z₀ - z‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul z₀ hz₀ z hz
  have htri : ‖z₀ - z‖ ≤ ‖x - z₀‖ + ‖x - z‖ := by
    calc ‖z₀ - z‖ = ‖(z₀ - x) + (x - z)‖ := by abel_nf
      _ ≤ ‖z₀ - x‖ + ‖x - z‖ := norm_add_le _ _
      _ = ‖x - z₀‖ + ‖x - z‖ := by rw [norm_sub_rev]
  have h1 : f z₀ - f z ≤ (L : ℝ) * ‖z₀ - z‖ := (abs_le.mp hlip).2
  have h2 : (L : ℝ) * ‖z₀ - z‖ ≤ (L : ℝ) * (‖x - z₀‖ + ‖x - z‖) :=
    mul_le_mul_of_nonneg_left htri L.coe_nonneg
  linarith

theorem convexMcShane_eq_on {f : E → ℝ} {L : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith L f s) {x : E} (hx : x ∈ s) :
    convexMcShane f L s x = f x := by
  apply le_antisymm
  · have hbd := convexMcShane_bddBelow hf hx x
    have h1 : sInf ((fun z ↦ f z + (L : ℝ) * ‖x - z‖) '' s) ≤ f x + (L : ℝ) * ‖x - x‖ :=
      csInf_le hbd (mem_image_of_mem _ hx)
    simpa [convexMcShane] using h1
  · refine le_csInf ⟨f x + (L : ℝ) * ‖x - x‖, mem_image_of_mem _ hx⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hlip : |f x - f z| ≤ (L : ℝ) * ‖x - z‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul x hx z hz
    linarith [(abs_le.mp hlip).2]

theorem convexOn_convexMcShane [NormedSpace ℝ E] {f : E → ℝ} {L : ℝ≥0} {s : Set E}
    (hne : s.Nonempty) (hconv : ConvexOn ℝ s f) (hf : LipschitzOnWith L f s) :
    ConvexOn ℝ univ (convexMcShane f L s) := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hbd_comb := convexMcShane_bddBelow hf hz₀ (a • x₁ + b • x₂)
  have hne₁ : ((fun z ↦ f z + (L : ℝ) * ‖x₁ - z‖) '' s).Nonempty := ⟨_, mem_image_of_mem _ hz₀⟩
  have hne₂ : ((fun z ↦ f z + (L : ℝ) * ‖x₂ - z‖) '' s).Nonempty := ⟨_, mem_image_of_mem _ hz₀⟩
  have hpair : ∀ z₁ ∈ s, ∀ z₂ ∈ s,
      convexMcShane f L s (a • x₁ + b • x₂) ≤
        a * (f z₁ + (L : ℝ) * ‖x₁ - z₁‖) + b * (f z₂ + (L : ℝ) * ‖x₂ - z₂‖) := by
    intro z₁ hz₁ z₂ hz₂
    have hz_mem : a • z₁ + b • z₂ ∈ s := hconv.1 hz₁ hz₂ ha hb hab
    have h1 : convexMcShane f L s (a • x₁ + b • x₂) ≤
        f (a • z₁ + b • z₂) + (L : ℝ) * ‖(a • x₁ + b • x₂) - (a • z₁ + b • z₂)‖ :=
      csInf_le hbd_comb (mem_image_of_mem _ hz_mem)
    have h2 : f (a • z₁ + b • z₂) ≤ a * f z₁ + b * f z₂ := by
      simpa [smul_eq_mul] using hconv.2 hz₁ hz₂ ha hb hab
    have h3 : ‖(a • x₁ + b • x₂) - (a • z₁ + b • z₂)‖ ≤ a * ‖x₁ - z₁‖ + b * ‖x₂ - z₂‖ := by
      have hsub : (a • x₁ + b • x₂) - (a • z₁ + b • z₂) =
          a • (x₁ - z₁) + b • (x₂ - z₂) := by
        rw [smul_sub, smul_sub]; abel
      rw [hsub]
      calc ‖a • (x₁ - z₁) + b • (x₂ - z₂)‖
          ≤ ‖a • (x₁ - z₁)‖ + ‖b • (x₂ - z₂)‖ := norm_add_le _ _
        _ = a * ‖x₁ - z₁‖ + b * ‖x₂ - z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h4 : (L : ℝ) * ‖(a • x₁ + b • x₂) - (a • z₁ + b • z₂)‖ ≤
        (L : ℝ) * (a * ‖x₁ - z₁‖ + b * ‖x₂ - z₂‖) :=
      mul_le_mul_of_nonneg_left h3 L.coe_nonneg
    linarith
  have hstep1 : ∀ z₁ ∈ s,
      convexMcShane f L s (a • x₁ + b • x₂) ≤
        a * (f z₁ + (L : ℝ) * ‖x₁ - z₁‖) + b * convexMcShane f L s x₂ := by
    intro z₁ hz₁
    by_cases hb0 : b = 0
    · subst hb0
      simpa using hpair z₁ hz₁ z₀ hz₀
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hle : (convexMcShane f L s (a • x₁ + b • x₂) - a * (f z₁ + (L : ℝ) * ‖x₁ - z₁‖)) / b ≤
        convexMcShane f L s x₂ := by
      refine le_csInf hne₂ ?_
      rintro _ ⟨z₂, hz₂, rfl⟩
      rw [div_le_iff₀ hbpos]
      linarith [hpair z₁ hz₁ z₂ hz₂]
    rw [div_le_iff₀ hbpos] at hle
    linarith
  by_cases ha0 : a = 0
  · subst ha0
    simpa using hstep1 z₀ hz₀
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hle : (convexMcShane f L s (a • x₁ + b • x₂) - b * convexMcShane f L s x₂) / a ≤
      convexMcShane f L s x₁ := by
    refine le_csInf hne₁ ?_
    rintro _ ⟨z₁, hz₁, rfl⟩
    rw [div_le_iff₀ hapos]
    linarith [hstep1 z₁ hz₁]
  rw [div_le_iff₀ hapos] at hle
  linarith

end ConvexMcShane

/-! ### Quadratic helper and local Aleksandrov -/

section QuadHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_half_mul_norm_sq [CompleteSpace E] (C : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (C / 2) * ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E) (C • x)) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • x)) x := by
    have hsq : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ⟪y, y⟫ := by
      funext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [hsq]
    have h2 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h2.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  refine (h1.const_mul (C / 2)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma quad_taylor_exact (C : ℝ) (x y : E) :
    (C / 2) * ‖y‖ ^ 2 - (C / 2) * ‖x‖ ^ 2 - ⟪C • x, y - x⟫ - ⟪C • (y - x), y - x⟫ / 2 = 0 := by
  have h1 : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 := by
    have hy : y = x + (y - x) := by abel
    conv_lhs => rw [hy]
    rw [norm_add_sq_real]
  rw [h1, ← real_inner_self_eq_norm_sq (y - x), inner_smul_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring

end QuadHelper

section LocalAleksandrov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Local Aleksandrov theorem for semiconcave functions on a ball**: if `φ : E → ℝ` is
Lipschitz on `closedBall c r` (`0 < r`) and `x ↦ (C / 2) * ‖x‖² - φ x` is convex on
`closedBall c r`, then there exists a function `g_sel : E → E` such that for `volume`-a.e.
`x ∈ ball c r`:
1. `φ` is Fréchet differentiable at `x`,
2. `g_sel y = gradient φ y` for every `y ∈ ball c r` where `φ` is differentiable,
3. there exists a symmetric `H : E →L[ℝ] E` such that `HasFDerivAt g_sel H x` and
   `φ y = φ x + ⟪gradient φ x, y - x⟫ + ⟪H (y - x), y - x⟫ / 2 + o(‖y - x‖²)`. -/
theorem aleksandrov_of_semiconcaveOn_closedBall {φ : E → ℝ} {c : E} {r C : ℝ} {L : ℝ≥0}
    (hr : 0 < r) (hC : 0 ≤ C)
    (hlip : LipschitzOnWith L φ (closedBall c r))
    (hsemi : ConvexOn ℝ (closedBall c r) (fun x ↦ (C / 2) * ‖x‖ ^ 2 - φ x)) :
    ∃ g_sel : E → E,
      (∀ y ∈ ball c r, DifferentiableAt ℝ φ y → g_sel y = gradient φ y) ∧
      ∀ᵐ x ∂(volume : Measure E), x ∈ ball c r →
        DifferentiableAt ℝ φ x ∧
        ∃ H : E →L[ℝ] E, H.toLinearMap.IsSymmetric ∧
          HasFDerivAt g_sel H x ∧
          (fun y ↦ φ y - φ x - ⟪gradient φ x, y - x⟫ - ⟪H (y - x), y - x⟫ / 2)
            =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
  let q : E → ℝ := fun x ↦ (C / 2) * ‖x‖ ^ 2
  let g : E → ℝ := fun x ↦ q x - φ x
  -- `g` is Lipschitz on `closedBall c r`.
  have hlip_q : ∃ Kq : ℝ≥0, LipschitzOnWith Kq q (closedBall c r) := by
    let Kq : ℝ≥0 := ⟨C * (‖c‖ + r), mul_nonneg hC (by positivity)⟩
    refine ⟨Kq, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hx' : ‖x‖ ≤ ‖c‖ + r := by
      have h1 : ‖x - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
      calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
        _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + r := by linarith
    have hy' : ‖y‖ ≤ ‖c‖ + r := by
      have h1 : ‖y - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
      calc ‖y‖ = ‖(y - c) + c‖ := by abel_nf
        _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + r := by linarith
    rw [Real.dist_eq, dist_eq_norm]
    have hdiff : q x - q y = (C / 2) * (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by
      simp only [q]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ C / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    calc (C / 2) * (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖|
        ≤ (C / 2) * (2 * (‖c‖ + r)) * ‖x - y‖ := by
          gcongr
          · linarith
          · exact abs_norm_sub_norm_le x y
      _ = (Kq : ℝ) * ‖x - y‖ := by
          change (C / 2) * (2 * (‖c‖ + r)) * ‖x - y‖ = (C * (‖c‖ + r)) * ‖x - y‖
          ring
  obtain ⟨Kq, hKq⟩ := hlip_q
  have hlip_g : LipschitzOnWith (Kq + L) g (closedBall c r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h1 := hKq.dist_le_mul x hx y hy
    have h2 := hlip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h1 h2 ⊢
    have hsub : g x - g y = (q x - q y) - (φ x - φ y) := by simp [g]; ring
    rw [hsub]
    calc |(q x - q y) - (φ x - φ y)|
        ≤ |q x - q y| + |φ x - φ y| := abs_sub _ _
      _ ≤ (Kq : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add h1 h2
      _ = ((Kq + L : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  -- Extend `g` to a globally convex function `gExt` agreeing with `g` on `closedBall c r`.
  let gExt : E → ℝ := convexMcShane g (Kq + L) (closedBall c r)
  have hgExt_conv : ConvexOn ℝ univ gExt :=
    convexOn_convexMcShane ⟨c, mem_closedBall_self hr.le⟩ hsemi hlip_g
  have hgExt_eq : ∀ y ∈ closedBall c r, gExt y = g y :=
    fun y hy ↦ convexMcShane_eq_on hlip_g hy
  have hgExt_eq_nhds : ∀ y ∈ ball c r, gExt =ᶠ[𝓝 y] g := fun y hy ↦
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun w hw ↦ hgExt_eq w (ball_subset_closedBall hw)
  -- Define `g_sel y := C • y - convexSubgrad gExt y`.
  let g_sel : E → E := fun y ↦ C • y - convexSubgrad gExt y
  refine ⟨g_sel, ?_, ?_⟩
  · intro y hy hφy
    have hqy : DifferentiableAt ℝ q y := (hasFDerivAt_half_mul_norm_sq C y).differentiableAt
    have hgy : DifferentiableAt ℝ g y := hqy.sub hφy
    have hgExty : DifferentiableAt ℝ gExt y := hgy.congr_of_eventuallyEq (hgExt_eq_nhds y hy)
    have hgrad_eq : gradient gExt y = gradient g y := by
      simp only [gradient, (hgExt_eq_nhds y hy).fderiv_eq]
    have hgrad_g : gradient g y = C • y - gradient φ y := by
      have hfd : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) (C • y) - fderiv ℝ φ y) y :=
        (hasFDerivAt_half_mul_norm_sq C y).sub hφy.hasFDerivAt
      rw [gradient, hfd.fderiv, map_sub, LinearIsometryEquiv.symm_apply_apply]
      rfl
    simp only [g_sel, convexSubgrad_eq_gradient_of_differentiableAt hgExty, hgrad_eq, hgrad_g,
      sub_sub_cancel]
  · filter_upwards [aleksandrov (volume : Measure E) hgExt_conv] with x ⟨hgExtx, Hg, hHgsym, _, hsel, htay⟩ hx
    have hqx : DifferentiableAt ℝ q x := (hasFDerivAt_half_mul_norm_sq C x).differentiableAt
    have hgx : DifferentiableAt ℝ g x := hgExtx.congr_of_eventuallyEq (hgExt_eq_nhds x hx).symm
    have hφx : DifferentiableAt ℝ φ x := by
      have : φ = fun y ↦ q y - g y := by funext y; simp [g]
      rw [this]
      exact hqx.sub hgx
    refine ⟨hφx, C • ContinuousLinearMap.id ℝ E - Hg, ?_, ?_, ?_⟩
    · intro u v
      change ⟪C • u - Hg u, v⟫ = ⟪u, C • v - Hg v⟫
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have h1 : ⟪Hg u, v⟫ = ⟪u, Hg v⟫ := hHgsym u v
      linarith
    · have h1 : HasFDerivAt (fun y : E ↦ C • y) (C • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul C
      have h2 : HasFDerivAt (convexSubgrad gExt) Hg x := hsel _ (hasSubgradientAt_convexSubgrad hgExt_conv)
      exact h1.sub h2
    · -- Second-order Taylor expansion of `φ = q - gExt` near `x ∈ ball c r`.
      have hgrad_eq : gradient gExt x = C • x - gradient φ x := by
        have h1 : gradient gExt x = gradient g x := by
          simp only [gradient, (hgExt_eq_nhds x hx).fderiv_eq]
        have hfd : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) (C • x) - fderiv ℝ φ x) x :=
          (hasFDerivAt_half_mul_norm_sq C x).sub hφx.hasFDerivAt
        rw [h1, gradient, hfd.fderiv, map_sub, LinearIsometryEquiv.symm_apply_apply]
        rfl
      have hneg := htay.neg_left
      refine hneg.congr' ?_ EventuallyEq.rfl
      filter_upwards [hgExt_eq_nhds x hx] with y hy
      have hx_eq : gExt x = g x := hgExt_eq x (ball_subset_closedBall hx)
      have hq_tay := quad_taylor_exact C x y
      simp only [hy, hx_eq, g, q, hgrad_eq, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_left] at hq_tay ⊢
      linarith

end LocalAleksandrov

/-! ### `C²` Hessian symmetry, Taylor expansion, semiconcavity, and inverse gradient -/

section C2Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Symmetry of the Hessian `fderiv ℝ (gradient h) z` for a `C²` function `h`. -/
theorem isSymmetric_fderiv_gradient_of_contDiffAt {h : E → ℝ} {z : E} (hh : ContDiffAt ℝ 2 h z) :
    (fderiv ℝ (gradient h) z).toLinearMap.IsSymmetric := by
  intro u v
  have hsym := hh.isSymmSndFDerivAt (by simp)
  have hgrad_def : gradient h =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap ∘ fderiv ℝ h := rfl
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd_grad : fderiv ℝ (gradient h) z =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ h) z) := by
    rw [hgrad_def]
    exact (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt).comp z
      hdiff_fd.hasFDerivAt).fderiv
  change ⟪fderiv ℝ (gradient h) z u, v⟫ = ⟪u, fderiv ℝ (gradient h) z v⟫
  rw [hfd_grad]
  have h1 : ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ h) z u), v⟫ =
      (fderiv ℝ (fderiv ℝ h) z u) v := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have h2 : ⟪u, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ h) z v)⟫ =
      (fderiv ℝ (fderiv ℝ h) z v) u := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ h) z u), v⟫ =
      ⟪u, (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ h) z v)⟫
  rw [h1, h2]
  exact hsym.eq u v

/-- Classical second-order Taylor expansion for a `C²` function `h : E → ℝ` at `z`. -/
theorem isLittleO_taylor_of_contDiffAt {h : E → ℝ} {z : E} (hh : ContDiffAt ℝ 2 h z) :
    (fun w ↦ h w - h z - ⟪gradient h z, w - z⟫ -
      ⟪fderiv ℝ (gradient h) z (w - z), w - z⟫ / 2) =o[𝓝 z] fun w ↦ ‖w - z‖ ^ 2 := by
  set H := fderiv ℝ (gradient h) z
  have hHsym : H.toLinearMap.IsSymmetric := isSymmetric_fderiv_gradient_of_contDiffAt hh
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient h) z :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z
      (hh.fderiv_right (m := 1) (by norm_num))
  have hH_fd : HasFDerivAt (gradient h) H z :=
    (hgrad_c1.differentiableAt (by norm_num)).hasFDerivAt
  let R : E → ℝ := fun w ↦ h w - h z - ⟪gradient h z, w - z⟫ - ⟪H (w - z), w - z⟫ / 2
  have hR_zero : R z = 0 := by simp [R]
  have hR_deriv : ∀ᶠ y in 𝓝 z,
      HasFDerivAt R ((InnerProductSpace.toDual ℝ E) (gradient h y - gradient h z - H (y - z))) y := by
    filter_upwards [hh.eventually (by simp : (2 : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞))] with y hy
    have hhy : HasFDerivAt h ((InnerProductSpace.toDual ℝ E) (gradient h y)) y := by
      have h1 := (hy.differentiableAt (by norm_num)).hasFDerivAt
      simpa [gradient] using h1
    have hlin : HasFDerivAt (fun w : E ↦ ⟪gradient h z, w - z⟫)
        ((InnerProductSpace.toDual ℝ E) (gradient h z)) y := by
      have h1 := (hasFDerivAt_const (gradient h z) y).inner ℝ ((hasFDerivAt_id y).sub_const z)
      refine h1.congr_fderiv ?_
      ext v
      simp
    have hquad : HasFDerivAt (fun w : E ↦ ⟪H (w - z), w - z⟫ / 2)
        ((InnerProductSpace.toDual ℝ E) (H (y - z))) y := by
      have hsub : HasFDerivAt (fun w : E ↦ w - z) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).sub_const z
      have hHsub : HasFDerivAt (fun w : E ↦ H (w - z)) H y := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using H.hasFDerivAt.comp y hsub
      have hinner := hHsub.inner ℝ hsub
      have hdiv : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ⟪H (w - z), w - z⟫) _ y :=
        hinner.const_mul (1 / 2 : ℝ)
      have heq_fn : (fun w : E ↦ (1 / 2 : ℝ) * ⟪H (w - z), w - z⟫) =
          fun w : E ↦ ⟪H (w - z), w - z⟫ / 2 := by funext w; ring
      rw [heq_fn] at hdiv
      refine hdiv.congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]
      have hsym_v : ⟪H (y - z), v⟫ = ⟪y - z, H v⟫ := hHsym (y - z) v
      rw [real_inner_comm (y - z) (H v), ← hsym_v]
      ring
    have hsub1 := ((hhy.sub_const (h z)).sub hlin).sub hquad
    refine hsub1.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hgrad_o := hH_fd.isLittleO
  have hev_o : ∀ᶠ y in 𝓝 z, ‖gradient h y - gradient h z - H (y - z)‖ ≤ ε * ‖y - z‖ :=
    hgrad_o.bound hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hR_deriv.and hev_o)
  filter_upwards [Metric.ball_mem_nhds z hδ_pos] with w hw
  have hw_dist : dist w z < δ := mem_ball.mp hw
  have hseg : ∀ t ∈ segment ℝ z w,
      HasFDerivAt R ((InnerProductSpace.toDual ℝ E) (gradient h t - gradient h z - H (t - z))) t ∧
      ‖(InnerProductSpace.toDual ℝ E) (gradient h t - gradient h z - H (t - z))‖ ≤
        ε * ‖w - z‖ := by
    intro t ht
    have htd : dist t z ≤ dist w z := by
      rcases ht with ⟨a, b, ha, hb, hab, rfl⟩
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : a • z + b • w - z = b • (w - z) := by
        have : a = 1 - b := by linarith
        rw [this, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    obtain ⟨hd, hbd⟩ := hδ (htd.trans_lt hw_dist)
    refine ⟨hd, ?_⟩
    rw [LinearIsometryEquiv.norm_map]
    exact hbd.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using htd) hε.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := R) (s := segment ℝ z w) (C := ε * ‖w - z‖)
    (fun t ht ↦ (hseg t ht).1.hasFDerivWithinAt)
    (fun t ht ↦ (hseg t ht).2)
    (convex_segment z w) (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
  rw [hR_zero, sub_zero] at hmvt
  calc ‖R w‖ ≤ ε * ‖w - z‖ * ‖w - z‖ := hmvt
    _ = ε * ‖‖w - z‖ ^ 2‖ := by rw [Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc]

/-- If `h : E → ℝ` is `C²` on an open set `U`, `s ⊆ U` is convex, and `‖fderiv ℝ (gradient h) w‖ ≤ C`
for all `w ∈ s`, then `x ↦ (C / 2) * ‖x‖² - h x` is convex on `s`. -/
theorem convexOn_quad_sub_of_norm_hessian_le {h : E → ℝ} {U s : Set E} {C : ℝ}
    (hU : IsOpen U) (hsU : s ⊆ U) (hs : Convex ℝ s) (hh : ContDiffOn ℝ 2 h U)
    (hbound : ∀ w ∈ s, ‖fderiv ℝ (gradient h) w‖ ≤ C) :
    ConvexOn ℝ s (fun x ↦ (C / 2) * ‖x‖ ^ 2 - h x) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let F : ℝ → ℝ := fun t ↦ (C / 2) * ‖γ t‖ ^ 2 - h (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    have : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [this]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  let F' : ℝ → ℝ := fun t ↦ ⟪C • γ t - gradient h (γ t), y - x⟫
  have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hht : ContDiffAt ℝ 2 h (γ t) := hh.contDiffAt (hU.mem_nhds (hsU (hγ_mem t ht)))
    have h1 : HasFDerivAt (fun w : E ↦ (C / 2) * ‖w‖ ^ 2 - h w)
        ((InnerProductSpace.toDual ℝ E) (C • γ t - gradient h (γ t))) (γ t) := by
      have hfd_h : HasFDerivAt h ((InnerProductSpace.toDual ℝ E) (gradient h (γ t))) (γ t) := by
        simpa [gradient] using (hht.differentiableAt (by norm_num)).hasFDerivAt
      refine ((hasFDerivAt_half_mul_norm_sq C (γ t)).sub hfd_h).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    exact h1.comp_hasDerivAt t (hγ_deriv t)
  have hF'_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt F' (⟪C • (y - x) - fderiv ℝ (gradient h) (γ t) (y - x), y - x⟫) t := by
    intro t ht
    have hht : ContDiffAt ℝ 2 h (γ t) := hh.contDiffAt (hU.mem_nhds (hsU (hγ_mem t ht)))
    have hgrad_c1 : ContDiffAt ℝ 1 (gradient h) (γ t) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (γ t)
        (hht.fderiv_right (m := 1) (by norm_num))
    have hgrad_d : HasDerivAt (fun s ↦ gradient h (γ s))
        (fderiv ℝ (gradient h) (γ t) (y - x)) t :=
      (hgrad_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hlin_d : HasDerivAt (fun s ↦ C • γ s) (C • (y - x)) t :=
      (hγ_deriv t).const_smul C
    exact (hlin_d.sub hgrad_d).inner ℝ (hasDerivAt_const t (y - x)) |> fun h0 ↦ by
      simpa [F', inner_zero_right] using h0
  have hF_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) F := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · have hht : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have heq : deriv F =ᶠ[𝓝 t] F' := by
        filter_upwards [isOpen_interior.mem_nhds ht] with s hs_int
        exact (hF_deriv s (interior_subset hs_int)).deriv
      exact ((hF'_deriv t hht).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · have hht : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have heq : deriv F =ᶠ[𝓝 t] F' := by
        filter_upwards [isOpen_interior.mem_nhds ht] with s hs_int
        exact (hF_deriv s (interior_subset hs_int)).deriv
      have hd2 : deriv (deriv F) t =
          ⟪C • (y - x) - fderiv ℝ (gradient h) (γ t) (y - x), y - x⟫ :=
        ((hF'_deriv t hht).congr_of_eventuallyEq heq).deriv
      change 0 ≤ deriv (deriv F) t
      rw [hd2, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hcs : ⟪fderiv ℝ (gradient h) (γ t) (y - x), y - x⟫ ≤
          ‖fderiv ℝ (gradient h) (γ t) (y - x)‖ * ‖y - x‖ :=
        real_inner_le_norm _ _
      have hop : ‖fderiv ℝ (gradient h) (γ t) (y - x)‖ ≤
          ‖fderiv ℝ (gradient h) (γ t)‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have hbd := hbound (γ t) (hγ_mem t hht)
      nlinarith [norm_nonneg (y - x), sq_nonneg ‖y - x‖]
  have h1 := hF_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  have hγb : γ (a • (0 : ℝ) + b • (1 : ℝ)) = a • x + b • y := by
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, γ, smul_sub]
    have ha' : a = 1 - b := by linarith
    rw [ha', sub_smul, one_smul]; abel
  simpa only [F, hγ0, hγ1, hγb] using h1

/-- **Inverse Function Theorem for `(∂h)⁻¹ = subdiffInv h` off `0`**: if `h : E → ℝ` is strictly
convex, `C¹(E)`, `C²(E \ {0})`, and `∇²h(z₀)` is positive definite at `z₀ ≠ 0`, then
`subdiffInv h` is Fréchet differentiable at `gradient h z₀` with symmetric positive definite
derivative `A = (∇²h(z₀))⁻¹`. -/
theorem hasFDerivAt_subdiffInv_of_ne_zero {h : E → ℝ} (hh_strict : StrictConvexOn ℝ univ h)
    (hh_c1 : ContDiff ℝ 1 h) (hh_c2 : ContDiffOn ℝ 2 h ({(0 : E)}ᶜ))
    (hh_posDef : ∀ z : E, z ≠ 0 → ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient h) z v, v⟫)
    {z₀ : E} (hz₀ : z₀ ≠ 0) :
    ∃ A : E →L[ℝ] E,
      A.toLinearMap.IsSymmetric ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫) ∧
      A.comp (fderiv ℝ (gradient h) z₀) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (gradient h) z₀).comp A = ContinuousLinearMap.id ℝ E ∧
      HasFDerivAt (subdiffInv h) A (gradient h z₀) := by
  have hopen : IsOpen ({(0 : E)}ᶜ : Set E) := isClosed_singleton.isOpen_compl
  have hz₀_c2 : ContDiffAt ℝ 2 h z₀ := hh_c2.contDiffAt (hopen.mem_nhds hz₀)
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient h) z₀ :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z₀
      (hz₀_c2.fderiv_right (m := 1) (by norm_num))
  set H : E →L[ℝ] E := fderiv ℝ (gradient h) z₀
  have hHsym : H.toLinearMap.IsSymmetric := isSymmetric_fderiv_gradient_of_contDiffAt hz₀_c2
  have hHinj : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := hh_posDef z₀ hz₀ v hne
    rw [hv, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo H.toLinearMap hHinj).toContinuousLinearEquiv
  have he_eq : (e : E →L[ℝ] E) = H := by ext v; rfl
  let A : E →L[ℝ] E := e.symm.toContinuousLinearMap
  have hAH : A.comp H = ContinuousLinearMap.id ℝ E := by
    ext v; exact e.symm_apply_apply v
  have hHA : H.comp A = ContinuousLinearMap.id ℝ E := by
    ext v; exact e.apply_symm_apply v
  have hAsym : A.toLinearMap.IsSymmetric := fun u v ↦ by
    change ⟪A u, v⟫ = ⟪u, A v⟫
    have h1 : H (A v) = v := e.apply_symm_apply v
    have h2 : H (A u) = u := e.apply_symm_apply u
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h2]
    exact (hHsym (A u) (A v)).symm
  have hApos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫ := fun v hv ↦ by
    have hAv_ne : A v ≠ 0 := by
      intro h0
      have h1 : v = H (A v) := (e.apply_symm_apply v).symm
      rw [h0, map_zero] at h1
      exact hv h1
    have h1 : H (A v) = v := e.apply_symm_apply v
    have hpos := hh_posDef z₀ hz₀ (A v) hAv_ne
    rwa [h1, real_inner_comm] at hpos
  have hstrict : HasStrictFDerivAt (gradient h) (e : E →L[ℝ] E) z₀ := by
    rw [he_eq]
    exact hgrad_c1.hasStrictFDerivAt one_ne_zero
  have hleft : ∀ᶠ z in 𝓝 z₀, subdiffInv h (gradient h z) = z :=
    Eventually.of_forall fun z ↦ by
      have hdz : DifferentiableAt ℝ h z := (hh_c1.differentiable one_ne_zero) z
      have hsubg : HasSubgradientAt h (gradient h z) z := by
        rw [← convexSubgrad_eq_gradient_of_differentiableAt hdz]
        exact hasSubgradientAt_convexSubgrad hh_strict.convexOn z
      exact hsubg.subdiffInv_eq hh_strict
  have hinv_strict : HasStrictFDerivAt (subdiffInv h) A (gradient h z₀) :=
    hstrict.to_local_left_inverse hleft
  exact ⟨A, hAsym, hApos, hAH, hHA, hinv_strict.hasFDerivAt⟩

end C2Convex

end GradientFlows
