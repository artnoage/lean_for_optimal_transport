/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.M.NonsingularArea
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! codex. A finite, positive two-to-one test of the nonsingular area formula. -/

open MeasureTheory Set
open scoped ENNReal

namespace NonsingularAreaChecks

private def S : Set ℝ := (fun x : ℝ ↦ x ^ 2) ⁻¹' Icc 1 4
private noncomputable def D (x : ℝ) : ℝ →L[ℝ] ℝ := (2 * x) • ContinuousLinearMap.id ℝ ℝ

private theorem hD (x : ℝ) : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (D x) x := by
  convert (hasDerivAt_pow 2 x).hasFDerivAt using 1
  ext
  simp [D]

private theorem det_D (x : ℝ) : (D x).det = 2 * x := by
  change LinearMap.det ((2 * x) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) = _
  simp

private noncomputable def multiplicity (y : ℝ) : ℝ≥0∞ :=
  ∑' _ : ↥(S ∩ (fun x : ℝ ↦ x ^ 2) ⁻¹' {y}), 1

/-- The two inverse branches meet neither each other nor the critical point at either boundary. -/
private theorem fibre {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 4) :
    S ∩ (fun x : ℝ ↦ x ^ 2) ⁻¹' {y} = {Real.sqrt y, -Real.sqrt y} := by
  have hs := Real.sq_sqrt (show 0 ≤ y by linarith [hy.1])
  ext x
  simp only [mem_inter_iff, S, mem_preimage, mem_singleton_iff, mem_insert_iff, ← sq_eq_sq_iff_eq_or_eq_neg, hs]
  exact ⟨And.right, fun h ↦ ⟨h ▸ hy, h⟩⟩

private theorem multiplicity_eq_indicator :
    multiplicity = (Icc (1 : ℝ) 4).indicator (fun _ ↦ (2 : ℝ≥0∞)) := by
  classical
  funext y
  by_cases hy : y ∈ Icc (1 : ℝ) 4
  · rw [indicator_of_mem hy, multiplicity, fibre hy, tsum_fintype]
    have hne : Real.sqrt y ≠ -Real.sqrt y := by
      have hpos := Real.sqrt_pos.2 (show 0 < y by linarith [hy.1])
      linarith
    simp [hne]
  · have hempty : S ∩ (fun x : ℝ ↦ x ^ 2) ⁻¹' {y} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxy⟩
      change x ^ 2 ∈ Icc (1 : ℝ) 4 at hx
      exact hy ((mem_singleton_iff.mp hxy) ▸ hx)
    rw [indicator_of_notMem hy, multiplicity, hempty, tsum_empty]

/-- Both integrals in the square-map area formula are exactly six. -/
theorem square_area_six :
    (∫⁻ y, multiplicity y) = 6 ∧ (∫⁻ x in S, ENNReal.ofReal |2 * x|) = 6 := by
  have harea := EVIPaper.weighted_nonsingular_area (E := ℝ) volume
    (s := S) (measurableSet_Icc.preimage (measurable_id.pow_const 2))
    (D := D) (fun x _ ↦ (hD x).hasFDerivWithinAt) (fun x hx ↦ by
      rw [det_D]
      exact mul_ne_zero two_ne_zero fun h ↦ by subst x; norm_num [S] at hx)
    (h := fun _ ↦ 1) measurable_const
  have ht : (∫⁻ y, multiplicity y) = 6 := by
    rw [multiplicity_eq_indicator, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num
  exact ⟨ht, (by simpa only [multiplicity, det_D, mul_one] using harea.2.symm.trans ht)⟩

end NonsingularAreaChecks

#print axioms NonsingularAreaChecks.square_area_six
