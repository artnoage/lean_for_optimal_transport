module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.ObserverAngleDerivatives
import Mathlib.Tactic

/-! codex. Semiconcavity of the squared angle from semiconcavity of `1 - cos`.
Mean-value and second-derivative criteria require derivatives only in the open
change-of-variable interval, and use continuity at zero. No positive observer
distance or differentiability of the original angle curve is assumed. -/

@[expose] public section
namespace EVIPaper.ObserverAngle

open Set

private theorem interior_mem {D u : ℝ} (hD : D ∈ Ioo 0 Real.pi)
    (hu : u ∈ interior (Icc (0 : ℝ) (1 - Real.cos D))) : u ∈ Ioo (0 : ℝ) 2 := by
  rw [interior_Icc] at hu
  exact ⟨hu.1, hu.2.trans (one_sub_cos_mem_Ioo hD).2⟩

/-- Monotonicity extends to angle zero without asserting a derivative there. -/
theorem psi_monotoneOn {D : ℝ} (hD : D ∈ Ioo 0 Real.pi) :
    MonotoneOn psi (Icc (0 : ℝ) (1 - Real.cos D)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_psi.continuousOn
    (fun x hx ↦ (hasDerivAt_psi (interior_mem hD hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hasDerivAt_psi (interior_mem hD hx)).deriv]
  exact slope_nonneg (angle_mem (interior_mem hD hx))

/-- The exact upper slope bound is valid on the closed interval, including zero. -/
theorem psi_sub_le {D a b : ℝ} (hD : D ∈ Ioo 0 Real.pi)
    (ha : a ∈ Icc (0 : ℝ) (1 - Real.cos D))
    (hb : b ∈ Icc (0 : ℝ) (1 - Real.cos D)) (hab : a ≤ b) :
    psi b - psi a ≤ slope D * (b - a) := by
  apply (convex_Icc (0 : ℝ) (1 - Real.cos D)).image_sub_le_mul_sub_of_deriv_le
    continuous_psi.continuousOn
    (fun x hx ↦ (hasDerivAt_psi (interior_mem hD hx)).differentiableAt.differentiableWithinAt)
    _ a ha b hb hab
  intro x hx
  rw [(hasDerivAt_psi (interior_mem hD hx)).deriv]
  rw [interior_Icc] at hx
  exact (derivative_bounds hD ⟨hx.1, hx.2.le⟩).2.1

/-- The curvature correction is concave up to and including the zero-angle endpoint. -/
theorem concaveOn_psi_corrected {D : ℝ} (hD : D ∈ Ioo 0 Real.pi) :
    ConcaveOn ℝ (Icc (0 : ℝ) (1 - Real.cos D))
      (fun u ↦ psi u - curvature D / 2 * u ^ 2) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun u ↦
    slope (Real.arccos (1 - u)) - curvature D * u)
    (f'' := fun u ↦ curvature (Real.arccos (1 - u)) - curvature D)
    (convex_Icc _ _) (by unfold psi; fun_prop)
  · intro x hx
    convert ((hasDerivAt_psi (interior_mem hD hx)).sub
      (((hasDerivAt_id x).pow 2).const_mul (curvature D / 2))).hasDerivWithinAt using 1
    · rfl
    · dsimp
      ring
  · intro x hx
    convert ((hasDerivAt_psiSlope (interior_mem hD hx)).sub
      ((hasDerivAt_id x).const_mul (curvature D))).hasDerivWithinAt using 1
    · rfl
    · ring
  · intro x hx
    rw [interior_Icc] at hx
    exact sub_nonpos.mpr (derivative_bounds hD ⟨hx.1, hx.2.le⟩).2.2.2

end EVIPaper.ObserverAngle

namespace EVIPaper

open Set ObserverAngle

/-- Exact squared-angle semiconcavity for angles in `[0,D]`, with `0 < D < π`.
Zero observer distance, zero speed, and both interpolation endpoints are included. -/
theorem concaveOn_half_sq_of_one_sub_cos {v : ℝ → ℝ} {D M L : ℝ}
    (hD : 0 < D) (hDπ : D < Real.pi) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ Icc 0 D)
    (hLip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |(1 - Real.cos (v a)) - (1 - Real.cos (v b))| ≤ L * |a - b|)
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ 1 - Real.cos (v t) - M / 2 * L ^ 2 * t ^ 2)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * v t ^ 2 -
      (D / Real.sin D * M + (Real.sin D - D * Real.cos D) / Real.sin D ^ 3) /
        2 * L ^ 2 * t ^ 2) := by
  let u := fun t ↦ 1 - Real.cos (v t)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := one_sub_cos_mem hDπ (hv t ht)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : psi (u t) = v t ^ 2 / 2 :=
    psi_one_sub_cos ⟨(hv t ht).1, (hv t ht).2.trans hDπ.le⟩
  have hA : 0 ≤ slope D := slope_nonneg ⟨hD, hDπ⟩
  have hB : 0 ≤ curvature D := curvature_nonneg ⟨hD, hDπ⟩
  refine ⟨convex_Icc _ _, ?_⟩
  intro a ha b hb α β hα hβ hsum
  have hαeq : α = 1 - β := by linarith
  subst α
  simp only [smul_eq_mul]
  let t := (1 - β) * a + β * b
  let z := (1 - β) * u a + β * u b
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) ha hb hα hβ hsum
  have hz : z ∈ Icc (0 : ℝ) (1 - Real.cos D) := by
    simpa only [smul_eq_mul] using
      (convex_Icc (0 : ℝ) (1 - Real.cos D)) (hu a ha) (hu b hb) hα hβ hsum
  let err := M / 2 * L ^ 2 * β * (1 - β) * (b - a) ^ 2
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hlow : z - u t ≤ err := by
    have h := hconc.2 ha hb hα hβ hsum
    simp only [smul_eq_mul] at h
    dsimp only [z, t, err, u]
    linear_combination h
  have hmove : psi z - psi (u t) ≤ slope D * err := by
    rcases le_total z (u t) with hle | hle
    · exact (sub_nonpos.mpr (psi_monotoneOn ⟨hD, hDπ⟩ hz (hu t ht) hle)).trans
        (mul_nonneg hA herr)
    · exact (psi_sub_le ⟨hD, hDπ⟩ (hu t ht) hz hle).trans
        (mul_le_mul_of_nonneg_left hlow hA)
  have hjensen : (1 - β) * psi (u a) + β * psi (u b) - psi z ≤
      curvature D / 2 * β * (1 - β) * (u b - u a) ^ 2 := by
    have h := (concaveOn_psi_corrected ⟨hD, hDπ⟩).2 (hu a ha) (hu b hb) hα hβ hsum
    simp only [smul_eq_mul] at h
    dsimp only [z]
    linear_combination h
  have hsq : (u b - u a) ^ 2 ≤ L ^ 2 * (b - a) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg (u b - u a))
      (mul_nonneg hL (abs_nonneg (b - a)))).mpr (hLip b hb a ha)
    simpa only [mul_pow, sq_abs] using h
  have hquad := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ curvature D / 2 * β * (1 - β) by positivity)
  rw [hp a ha, hp b hb] at hjensen
  rw [hp t ht] at hmove
  dsimp only [err, t] at hmove
  unfold ObserverAngle.slope at hmove
  unfold curvature at hjensen hquad
  linear_combination hjensen + hmove + hquad

end EVIPaper
