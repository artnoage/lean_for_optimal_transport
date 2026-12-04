module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.InteriorMollification
public import EVIPaper.Sec8.PowerPressureInverse
import Mathlib.Tactic

/-! Quadratic pressure estimates preserved by normalized convolution.
Author: codex. -/

@[expose] public section

namespace EVIPaper.Sec8.PowerPressureMollification

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal Convolution
open InteriorMollification PowerPressureInverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private theorem integrable_kernel_mul (φ : ContDiffBump (0 : V)) {f : V → ℝ}
    (hf : Integrable f volume) (x : V) :
    Integrable (fun y ↦ φ.normed volume y * f (x-y)) volume :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed hf.locallyIntegrable x

theorem mollify_nonneg (φ : ContDiffBump (0 : V)) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ mollify φ f x := integral_nonneg fun y ↦ mul_nonneg (φ.nonneg_normed y) (hf (x-y))

/-- The superlinear pressure satisfies Jensen's inequality for every translated bump. -/
theorem jensen {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (φ : ContDiffBump (0 : V)) {r : V → ℝ} (hr : ∀ x, 0 ≤ r x) (hi : Integrable r volume)
    (hw : Integrable (fun z ↦ powerPressure α p (r z)) volume) (x : V) :
    powerPressure α p (mollify φ r x) ≤ mollify φ (fun z ↦ powerPressure α p (r z)) x := by
  let k := φ.normed (volume : Measure V)
  let R := mollify φ r x
  let L := powerPressure α p
  let D := pressureDerivative α p R
  have hR : 0 ≤ R := mollify_nonneg φ hr x
  have hL (z : V) : D * r z + (L R-D*R) ≤ L (r z) := by
    have H := powerE_increment (α := fun i ↦ α i*(p i-1))
      (fun i ↦ mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) hp (hr z) hR
    change L R - L (r z) ≤ D*(R-r z) at H
    linarith
  have hrk := integrable_kernel_mul φ hi x
  have hwk := integrable_kernel_mul φ hw x
  have hk : Integrable k volume := φ.integrable_normed
  have hh (y : V) : D*(k y*r (x-y)) + (L R-D*R)*k y ≤ k y*L (r (x-y)) := by
    nlinarith only [mul_le_mul_of_nonneg_left (hL (x-y)) (φ.nonneg_normed (μ := (volume : Measure V)) y)]
  have H := integral_mono ((hrk.const_mul D).add (hk.const_mul (L R-D*R))) hwk hh
  change (∫ y, D*(k y*r (x-y))+(L R-D*R)*k y) ≤ mollify φ (fun z ↦ L (r z)) x at H
  rw [integral_add (hrk.const_mul D) (hk.const_mul _), integral_const_mul, integral_const_mul,
    show ∫ y, k y ∂volume = 1 from φ.integral_normed, mul_one] at H
  change D*R+(L R-D*R) ≤ _ at H
  linarith

/-- Weighted Cauchy–Schwarz for the mollified momentum. It also covers points
where the smoothed density vanishes. -/
theorem kinetic (φ : ContDiffBump (0 : V)) {r : V → ℝ} {v : V → V}
    (hr : ∀ x, 0 ≤ r x) (hi : Integrable r volume)
    (hm : Integrable (fun z ↦ r z • v z) volume)
    (hq : Integrable (fun z ↦ r z*‖v z‖^2) volume) (x : V) {c : ℝ} (hc : 0 < c)
    (hRc : mollify φ r x ≤ c) :
    ‖mollify φ (fun z ↦ r z • v z) x‖^2 ≤ c*mollify φ (fun z ↦ r z*‖v z‖^2) x := by
  let k := φ.normed (volume : Measure V)
  let g (z : V) := r z • v z
  let q (z : V) := r z*‖v z‖^2
  let N := ‖mollify φ g x‖
  let a := N/c
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hc.le
  have he : N ≤ ∫ y, k y*‖g (x-y)‖ := by
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with y
    change ‖k y • g (x-y)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
  have hg (z : V) : ‖g z‖ = r z*‖v z‖ := by simp [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr z)]
  have hpoint (y : V) :
      2*a*(k y*‖g (x-y)‖) ≤ a^2*(k y*r (x-y))+k y*q (x-y) := by
    rw [hg]
    dsimp only [q]
    nlinarith only [mul_nonneg (mul_nonneg (φ.nonneg_normed (μ := (volume : Measure V)) y) (hr (x-y)))
      (sq_nonneg (a-‖v (x-y)‖))]
  have h₁ := integrable_kernel_mul φ hi x
  have h₂ := integrable_kernel_mul φ hq x
  have h₃ := integrable_kernel_mul φ hm.norm x
  have H := integral_mono (h₃.const_mul (2*a)) ((h₁.const_mul (a^2)).add h₂) hpoint
  change (∫ y, 2*a*(k y*‖g (x-y)‖)) ≤ ∫ y, a^2*(k y*r (x-y))+k y*q (x-y) at H
  rw [integral_const_mul, integral_add (h₁.const_mul _) h₂, integral_const_mul] at H
  change _ ≤ a^2*mollify φ r x + mollify φ q x at H
  have H' := ((mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) ha)).trans H).trans
    (add_le_add (mul_le_mul_of_nonneg_left hRc (sq_nonneg a)) le_rfl)
  have heq : a*c=N := div_mul_cancel₀ _ hc.ne'
  change N^2 ≤ c*mollify φ q x
  rw [← heq] at H' ⊢
  nlinarith only [mul_le_mul_of_nonneg_left H' hc.le]

end EVIPaper.Sec8.PowerPressureMollification
