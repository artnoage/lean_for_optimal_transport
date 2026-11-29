module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.RadialArctanSmooth
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! codex. The smooth maps, growth factors and center Jacobians of Proposition B.5. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Set Metric Filter Real
open scoped Topology RealInnerProductSpace ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The exponential of minus twice the prescribed quadratic potential. -/
noncomputable def scale (M : V →L[ℝ] V) (α : ℝ) (v : V) : ℝ :=
  exp (-2 * (α + inner ℝ (M v) v / 2))

/-- Horizontal component of the interpolating planar lift. -/
noncomputable def horizontal (M : V →L[ℝ] V) (α s : ℝ) (v : V) : ℝ :=
  (1 - s) * scale M α v + s

/-- Coefficient of the quadratic gradient in the radial arctangent. -/
noncomputable def fraction (M : V →L[ℝ] V) (α s : ℝ) (v : V) : ℝ :=
  (1 - s) * scale M α v / horizontal M α s v

/-- Squared radius of the interpolating lift at time `s`. -/
noncomputable def growthSq (M : V →L[ℝ] V) (α s : ℝ) (v : V) : ℝ :=
  horizontal M α s v ^ 2 + ((1 - s) * scale M α v) ^ 2 * ‖M v‖ ^ 2

/-- The translated transport map for arbitrary quadratic data. -/
noncomputable def transport (M : V →L[ℝ] V) (α s : ℝ) (x y : V) : V :=
  y - radialArctan (fraction M α s (y - x) • M (y - x))

theorem scale_pos (M : V →L[ℝ] V) (α : ℝ) (v : V) : 0 < scale M α v := exp_pos _

theorem horizontal_pos (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (v : V) :
    0 < horizontal M α s v := by
  rcases hs.1.eq_or_lt with he | hp
  · subst s
    simpa [horizontal] using scale_pos M α v
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (scale_pos M α v).le) hp

theorem fraction_mem (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (v : V) :
    fraction M α s v ∈ Icc 0 1 := by
  have h := horizontal_pos M α hs v
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (scale_pos M α v).le) h.le,
    (div_le_one h).2 (le_add_of_nonneg_right hs.1)⟩

theorem growthSq_pos (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (v : V) :
    0 < growthSq M α s v :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (horizontal_pos M α hs v)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp] theorem scale_center (M : V →L[ℝ] V) (α : ℝ) : scale M α 0 = exp (-2 * α) := by
  simp [scale]

@[simp] theorem transport_center (M : V →L[ℝ] V) (α s : ℝ) (x : V) :
    transport M α s x x = x := by simp [transport]

@[simp] theorem fraction_start (M : V →L[ℝ] V) (α : ℝ) (v : V) : fraction M α 0 v = 1 := by
  simp [fraction, horizontal, (scale_pos M α v).ne']

@[simp] theorem transport_start (M : V →L[ℝ] V) (α : ℝ) (x y : V) :
    transport M α 0 x y = y - radialArctan (M (y - x)) := by simp [transport]

@[simp] theorem transport_end (M : V →L[ℝ] V) (α : ℝ) (x y : V) :
    transport M α 1 x y = y := by simp [transport, fraction]

@[simp] theorem growthSq_start (M : V →L[ℝ] V) (α : ℝ) (v : V) :
    growthSq M α 0 v = (scale M α v) ^ 2 * (1 + ‖M v‖ ^ 2) := by
  simp [growthSq, horizontal, mul_add]

@[simp] theorem growthSq_end (M : V →L[ℝ] V) (α : ℝ) (v : V) :
    growthSq M α 1 v = 1 := by simp [growthSq, horizontal]

theorem contDiff_scale (M : V →L[ℝ] V) (α : ℝ) : ContDiff ℝ ∞ (scale M α) := by
  have hi : ContDiff ℝ ∞ (fun v : V ↦ inner ℝ (M v) v) := M.contDiff.inner ℝ contDiff_id
  unfold scale
  fun_prop

theorem contDiff_fraction (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ContDiff ℝ ∞ (fraction M α s) := by
  have h := contDiff_scale M α
  exact (contDiff_const.mul h).div ((contDiff_const.mul h).add contDiff_const)
    (fun v ↦ (horizontal_pos M α hs v).ne')

theorem continuous_growthSq (M : V →L[ℝ] V) (α s : ℝ) : Continuous (growthSq M α s) := by
  have h := (contDiff_scale M α).continuous
  unfold growthSq horizontal
  fun_prop

theorem contDiff_transport (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (x : V) :
    ContDiff ℝ ∞ (transport M α s x) := by
  have hg : ContDiff ℝ ∞ (fun y : V ↦ y - x) := contDiff_id.sub contDiff_const
  exact contDiff_id.sub (contDiff_radialArctan.comp
    (((contDiff_fraction M α hs).comp hg).smul (M.contDiff.comp hg)))

/-- Differential at the center, including the case in which the radial gradient vanishes. -/
theorem hasFDerivAt_transport_center (M : V →L[ℝ] V) (α : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : V) :
    HasFDerivAt (transport M α s x) (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M) x := by
  let g := fun y : V ↦ fraction M α s (y - x) • M (y - x)
  have hx := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
  have hp := ((contDiff_fraction M α hs).differentiable (by simp) (x - x)).hasFDerivAt
  have hg : HasFDerivAt g (fraction M α s 0 • M) x := by
    simpa [g, Function.comp_def, Pi.smul_def'] using
      (hp.comp (f := fun y : V ↦ y - x) x hx).smul (M.hasFDerivAt.comp x hx)
  have hrad := (contDiff_radialArctan (E := V)).differentiable (by simp)
  have hz : g x = 0 := by simp [g]
  have h := (hrad (g x)).hasFDerivAt.comp x hg
  rw [hz, fderiv_radialArctan_zero, ContinuousLinearMap.id_comp] at h
  exact (hasFDerivAt_id x).sub h

/-- The displacement bound is global and uniform over interpolation time. -/
theorem dist_transport_le (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (x y : V) :
    dist (transport M α s x y) y ≤ ‖M‖ * dist y x := by
  have hp := fraction_mem M α hs (y - x)
  rw [transport, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_radialArctan]
  refine (arctan_le_self (norm_nonneg _)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hp.1, dist_eq_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (M.le_opNorm _)

theorem dist_transport_center_le (M : V →L[ℝ] V) (hM : ‖M‖ ≤ 1 / 4) (α : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 1) (x y : V) :
    dist (transport M α s x y) x ≤ (3 / 2 : ℝ) * dist y x := by
  calc
    _ ≤ dist (transport M α s x y) y + dist y x := dist_triangle _ _ _
    _ ≤ (1 / 4 : ℝ) * dist y x + dist y x :=
      add_le_add_left ((dist_transport_le M α hs x y).trans
        (mul_le_mul_of_nonneg_right hM dist_nonneg)) _
    _ ≤ _ := by linarith [dist_nonneg (x := y) (y := x)]

end EVIPaper.QuadraticTest
