module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ContactDensity
public import Mathlib.LinearAlgebra.Determinant

/-!
# Derivatives of maps satisfying a lower distance bound at full density

codex, 2026-11-21. A lower distance bound from one point of a set passes to every
direction of the relative derivative there. For endomorphisms this gives
invertibility of the characteristic Jacobian in LMS23 Lemma 4.7.
-/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {x : E} {L : ℝ}

/-- A lower bound on distances from the base point holds for the derivative in every direction. -/
theorem FullDensityAt.norm_le_mul_fderivWithin (hx : FullDensityAt μ S x)
    {T : E → F} {J : E →L[ℝ] F} (hd : HasFDerivWithinAt T J S x)
    (hdist : ∀ z ∈ S, dist z x ≤ L * dist (T z) (T x)) (v : E) :
    ‖v‖ ≤ L * ‖J v‖ := by
  obtain ⟨h, z, hpos, -, hmem, hz, hv⟩ := hx.exists_common_scale (fun _ : Unit ↦ v)
  have hdlim : Tendsto (fun n ↦ z n () - x) atTop (𝓝 0) := by
    simpa using (hz ()).sub (tendsto_const_nhds (x := x))
  have hds : ∀ᶠ n in atTop, x + (z n () - x) ∈ S :=
    Eventually.of_forall fun n ↦ by simpa using hmem n ()
  have hj : Tendsto (fun n ↦ (h n)⁻¹ • (T (z n ()) - T x)) atTop (𝓝 (J v)) := by
    simpa using hd.lim hdlim hds (hv ())
  apply le_of_tendsto_of_tendsto (hv ()).norm (tendsto_const_nhds.mul hj.norm)
  refine Eventually.of_forall fun n ↦ ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos n)), ← dist_eq_norm]
  calc
    (h n)⁻¹ * dist (z n ()) x ≤ (h n)⁻¹ * (L * dist (T (z n ())) (T x)) :=
      mul_le_mul_of_nonneg_left (hdist _ (hmem n ())) (inv_pos.mpr (hpos n)).le
    _ = L * ((h n)⁻¹ * dist (T (z n ())) (T x)) := mul_left_comm _ _ _

/-- The relative derivative at a full-density point is injective under a lower distance bound. -/
theorem FullDensityAt.injective_fderivWithin_of_dist_le (hx : FullDensityAt μ S x)
    {T : E → F} {J : E →L[ℝ] F} (hd : HasFDerivWithinAt T J S x)
    (hdist : ∀ z ∈ S, dist z x ≤ L * dist (T z) (T x)) : Function.Injective J := by
  intro a b hab
  have h := hx.norm_le_mul_fderivWithin hd hdist (a - b)
  rw [map_sub, hab, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- For an endomorphism the relative derivative is an invertible continuous linear map. -/
theorem FullDensityAt.exists_continuousLinearEquiv_of_dist_le (hx : FullDensityAt μ S x)
    {T : E → E} {J : E →L[ℝ] E} (hd : HasFDerivWithinAt T J S x)
    (hdist : ∀ z ∈ S, dist z x ≤ L * dist (T z) (T x)) :
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = J := by
  let e := LinearEquiv.ofInjectiveEndo J.toLinearMap (hx.injective_fderivWithin_of_dist_le hd hdist)
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

/-- The finite-dimensional Jacobian determinant at the full-density point is nonzero. -/
theorem FullDensityAt.det_ne_zero_of_dist_le (hx : FullDensityAt μ S x)
    {T : E → E} {J : E →L[ℝ] E} (hd : HasFDerivWithinAt T J S x)
    (hdist : ∀ z ∈ S, dist z x ≤ L * dist (T z) (T x)) : J.toLinearMap.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := hx.exists_continuousLinearEquiv_of_dist_le hd hdist
  exact e.toLinearEquiv.isUnit_det'.ne_zero

end EVIPaper
