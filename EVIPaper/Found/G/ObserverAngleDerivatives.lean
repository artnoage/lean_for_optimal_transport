module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-! codex. Derivative bounds for recovering half the squared angle from `1 - cos`.
The inverse-angle derivatives are restricted to positive angles. Continuity at zero
will extend the resulting finite-interval inequalities to the closed endpoint. -/

@[expose] public section
namespace EVIPaper.ObserverAngle

open Set

noncomputable def psi (u : ℝ) : ℝ := Real.arccos (1 - u) ^ 2 / 2
noncomputable def slope (v : ℝ) : ℝ := v / Real.sin v
noncomputable def curvature (v : ℝ) : ℝ :=
  (Real.sin v - v * Real.cos v) / Real.sin v ^ 3

private theorem hasDerivAt_numerator (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin x - x * Real.cos x) (v * Real.sin v) v := by
  convert (Real.hasDerivAt_sin v).sub
    ((hasDerivAt_id v).mul (Real.hasDerivAt_cos v)) using 1
  · rfl
  · dsimp
    ring

private theorem numerator_nonneg {v : ℝ} (hv : v ∈ Icc 0 Real.pi) :
    0 ≤ Real.sin v - v * Real.cos v := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) Real.pi)
    (f := fun x ↦ Real.sin x - x * Real.cos x) (by fun_prop)
    (fun x _ ↦ (hasDerivAt_numerator x).hasDerivWithinAt) (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact mul_nonneg hx.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
  simpa only [Real.sin_zero, zero_mul, sub_zero] using hm ⟨le_rfl, Real.pi_pos.le⟩ hv hv.1

private theorem hasDerivAt_curvatureNumerator (v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (1 + 2 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x)
      (4 * Real.sin v * (Real.sin v - v * Real.cos v)) v := by
  convert ((hasDerivAt_id v).mul
    ((((Real.hasDerivAt_cos v).pow 2).const_mul 2).const_add 1)).sub
    (((Real.hasDerivAt_sin v).const_mul 3).mul (Real.hasDerivAt_cos v)) using 1
  · rfl
  · dsimp
    nlinarith only [Real.sin_sq_add_cos_sq v]

private theorem curvatureNumerator_nonneg {v : ℝ} (hv : v ∈ Icc 0 Real.pi) :
    0 ≤ v * (1 + 2 * Real.cos v ^ 2) - 3 * Real.sin v * Real.cos v := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) Real.pi)
    (f := fun x ↦ x * (1 + 2 * Real.cos x ^ 2) - 3 * Real.sin x * Real.cos x)
    (by fun_prop) (fun x _ ↦ (hasDerivAt_curvatureNumerator x).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact mul_nonneg (mul_nonneg (by norm_num)
        (Real.sin_nonneg_of_nonneg_of_le_pi hx.1.le hx.2.le))
        (numerator_nonneg ⟨hx.1.le, hx.2.le⟩))
  simpa using hm ⟨le_rfl, Real.pi_pos.le⟩ hv hv.1

theorem hasDerivAt_slope {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) :
    HasDerivAt slope ((Real.sin v - v * Real.cos v) / Real.sin v ^ 2) v := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne'
  convert (hasDerivAt_id v).div (Real.hasDerivAt_sin v) hs using 1
  · rfl
  · dsimp
    ring

theorem hasDerivAt_curvature {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) :
    HasDerivAt curvature
      ((v * (1 + 2 * Real.cos v ^ 2) - 3 * Real.sin v * Real.cos v) / Real.sin v ^ 4) v := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).ne'
  convert (hasDerivAt_numerator v).div ((Real.hasDerivAt_sin v).pow 3)
    (pow_ne_zero 3 hs) using 1
  · rfl
  · dsimp
    field_simp
    linear_combination -v * (Real.sin_sq_add_cos_sq v)

theorem slope_nonneg {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) : 0 ≤ slope v :=
  div_nonneg hv.1.le (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).le

theorem curvature_nonneg {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) : 0 ≤ curvature v :=
  div_nonneg (numerator_nonneg ⟨hv.1.le, hv.2.le⟩)
    (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2).le 3)

theorem slope_monotoneOn : MonotoneOn slope (Ioo 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 Real.pi)
    (fun x hx ↦ (hasDerivAt_slope hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_slope (by simpa only [interior_Ioo] using hx)).hasDerivWithinAt)
  intro x hx
  rw [interior_Ioo] at hx
  exact div_nonneg (numerator_nonneg ⟨hx.1.le, hx.2.le⟩) (sq_nonneg _)

theorem curvature_monotoneOn : MonotoneOn curvature (Ioo 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 Real.pi)
    (fun x hx ↦ (hasDerivAt_curvature hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_curvature (by simpa only [interior_Ioo] using hx)).hasDerivWithinAt)
  intro x hx
  rw [interior_Ioo] at hx
  exact div_nonneg (curvatureNumerator_nonneg ⟨hx.1.le, hx.2.le⟩) (by positivity)

/-- The change-of-variable interval stays strictly below the singular angle π. -/
theorem one_sub_cos_mem_Ioo {D : ℝ} (hD : D ∈ Ioo 0 Real.pi) :
    1 - Real.cos D ∈ Ioo (0 : ℝ) 2 := by
  have h₀ := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0 : ℝ) ≤ 0 from le_rfl) hD.2.le hD.1
  have h₁ := Real.cos_lt_cos_of_nonneg_of_le_pi hD.1.le (le_refl Real.pi) hD.2
  simp only [Real.cos_zero, Real.cos_pi] at h₀ h₁
  constructor <;> linarith

theorem one_sub_cos_mem {D v : ℝ} (hD : D < Real.pi) (hv : v ∈ Icc 0 D) :
    1 - Real.cos v ∈ Icc (0 : ℝ) (1 - Real.cos D) :=
  ⟨sub_nonneg.mpr (Real.cos_le_one v),
    sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi hv.1 hD.le hv.2) 1⟩

theorem continuous_psi : Continuous psi := by unfold psi; fun_prop

/-- This identity includes the zero-angle endpoint. -/
theorem psi_one_sub_cos {v : ℝ} (hv : v ∈ Icc 0 Real.pi) :
    psi (1 - Real.cos v) = v ^ 2 / 2 := by
  simp only [psi, sub_sub_cancel, Real.arccos_cos hv.1 hv.2]

theorem angle_mem {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 2) :
    Real.arccos (1 - u) ∈ Ioo 0 Real.pi :=
  ⟨Real.arccos_pos.mpr (by linarith [hu.1]), Real.arccos_lt_pi.mpr (by linarith [hu.2])⟩

theorem hasDerivAt_angle {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun z ↦ Real.arccos (1 - z)) (1 / Real.sin (Real.arccos (1 - u))) u := by
  convert (Real.hasDerivAt_arccos (x := 1 - u) (by linarith [hu.2]) (by linarith [hu.1])).comp u
    ((hasDerivAt_id u).const_sub 1) using 1
  · rfl
  · rw [Real.sin_arccos]
    ring

theorem hasDerivAt_psi {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt psi (slope (Real.arccos (1 - u))) u := by
  convert ((hasDerivAt_angle hu).pow 2).div_const 2 using 1
  · rfl
  · unfold slope
    ring

theorem hasDerivAt_psiSlope {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun z ↦ slope (Real.arccos (1 - z)))
      (curvature (Real.arccos (1 - u))) u := by
  convert (hasDerivAt_slope (angle_mem hu)).comp u (hasDerivAt_angle hu) using 1
  · rfl
  · unfold curvature
    ring

/-- Both derivatives have the stated endpoint bounds throughout the positive interval. -/
theorem derivative_bounds {D u : ℝ} (hD : D ∈ Ioo 0 Real.pi)
    (hu : u ∈ Ioc (0 : ℝ) (1 - Real.cos D)) :
    0 ≤ slope (Real.arccos (1 - u)) ∧ slope (Real.arccos (1 - u)) ≤ slope D ∧
      0 ≤ curvature (Real.arccos (1 - u)) ∧ curvature (Real.arccos (1 - u)) ≤ curvature D := by
  have hva := angle_mem ⟨hu.1, hu.2.trans_lt (one_sub_cos_mem_Ioo hD).2⟩
  have hle : Real.arccos (1 - u) ≤ D := by
    have hh := Real.arccos_le_arccos (show Real.cos D ≤ 1 - u by linarith [hu.2])
    simpa only [Real.arccos_cos hD.1.le hD.2.le] using hh
  exact ⟨slope_nonneg hva, slope_monotoneOn hva hD hle,
    curvature_nonneg hva, curvature_monotoneOn hva hD hle⟩

end EVIPaper.ObserverAngle
