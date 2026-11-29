module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Planar
public import EVIPaper.Found.G.PhysicalChordCurvature
import EVIPaper.Found.G.PhysicalChordPolarCalculus
import EVIPaper.Found.G.RadialCosineLine
import Mathlib.Tactic

/-! Author: codex. Semiconcavity of the explicit cost along a complex chord. -/

@[expose] public section

namespace EVIPaper.PhysicalChord

open Set

private theorem radialCosine_derivatives {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b e : E) (he : e = 0 ∨ ‖e‖ = 1) :
    ∃ k₁ k₂ : ℝ → ℝ, (∀ s, HasDerivAt (fun r : ℝ ↦ Real.cos ‖b + r • e‖) (k₁ s) s) ∧
      (∀ s, HasDerivAt k₁ (k₂ s) s) ∧ ∀ s, -2 ≤ k₂ s + Real.cos ‖b + s • e‖ := by
  rcases he with rfl | hunit
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun s ↦ ?_, fun s ↦ hasDerivAt_const s 0, fun s ↦ ?_⟩
    · simpa using hasDerivAt_const s (Real.cos ‖b‖)
    · simpa using (show (-2 : ℝ) ≤ -1 by norm_num).trans (Real.neg_one_le_cos ‖b‖)
  · exact radialCosineLine_derivatives b e hunit

private theorem affineComplex_cost_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z₁ : ℂ) (b e : E) (he : e = 0 ∨ ‖e‖ = 1) {a M R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (Sec3.seg z₀ z₁ t).re) :
    let f (t : ℝ) :=
      (‖Sec3.seg z₀ z₁ t‖ ^ 2 + R ^ 2 -
        2 * R * (‖Sec3.seg z₀ z₁ t‖ * Real.cos ‖b + (Sec3.seg z₀ z₁ t).arg • e‖)) / 2 -
        ((1 + 2 * M / a) / 2 * dist z₀ z₁ ^ 2) * t ^ 2
    ConcaveOn ℝ (Icc (0 : ℝ) 1) f ∧ ∃ f₁ f₂ : ℝ → ℝ,
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f₁ t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f₂ t ≤ 0 := by
  intro f
  let c := z₁.re - z₀.re
  let d := z₁.im - z₀.im
  have hre (t : ℝ) : (Sec3.seg z₀ z₁ t).re = z₀.re + t * c := by
    simp only [Sec3.seg, Complex.add_re, Complex.smul_re, smul_eq_mul, c]
    ring
  have him (t : ℝ) : (Sec3.seg z₀ z₁ t).im = z₀.im + t * d := by
    simp only [Sec3.seg, Complex.add_im, Complex.smul_im, smul_eq_mul, d]
    ring
  have hnorm (t : ℝ) : radius z₀.re z₀.im c d t = ‖Sec3.seg z₀ z₁ t‖ := by
    rw [radius, Complex.norm_def, Complex.normSq_apply, hre, him]
    simp only [sq]
  have hspeed : c ^ 2 + d ^ 2 = dist z₀ z₁ ^ 2 := by
    simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, c, d]
    ring
  have hreal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < z₀.re + t * c :=
    ha.trans_le ((hfloor t ht).trans_eq (hre t))
  obtain ⟨k₁, k₂, hk₁, hk₂, hk⟩ := radialCosine_derivatives b e he
  let g (t : ℝ) :=
    (radius z₀.re z₀.im c d t ^ 2 + R ^ 2 - 2 * R *
      (radius z₀.re z₀.im c d t * Real.cos ‖b + angle z₀.re z₀.im c d t • e‖)) / 2 -
      ((1 + 2 * M / a) / 2 * dist z₀ z₁ ^ 2) * t ^ 2
  obtain ⟨f₁, f₂, hd₁, hd₂, hnonpos⟩ := polar_cost_profile
    (radius z₀.re z₀.im c d) (angle z₀.re z₀.im c d)
    (radialVelocity z₀.re z₀.im c d) (angularVelocity z₀.re z₀.im c d)
    (fun s : ℝ ↦ Real.cos ‖b + s • e‖) k₁ k₂ ha hR hRM
    (fun t ht ↦ ((hfloor t ht).trans_eq (hre t)).trans (re_le_radius _ _ _ _ t))
    (fun t ht ↦ ⟨hasDerivAt_radius _ _ _ _ t (hreal t ht),
      hasDerivAt_angle _ _ _ _ t (hreal t ht),
      hasDerivAt_radialVelocity _ _ _ _ t (hreal t ht),
      hasDerivAt_angularVelocity _ _ _ _ t (hreal t ht),
      (velocity_sq _ _ _ _ t (hreal t ht)).trans hspeed⟩)
    hk₁ hk₂ hk
  have heq : EqOn g f (Icc (0 : ℝ) 1) := by
    intro t ht
    have hp := ha.trans_le (hfloor t ht)
    have harg : angle z₀.re z₀.im c d t = (Sec3.seg z₀ z₁ t).arg := by
      rw [angle, ← hre, ← him, ← Complex.tan_arg]
      exact Real.arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hp))
        (Complex.arg_lt_pi_div_two_iff.mpr (.inl hp))
    dsimp only [f, g]
    rw [hnorm, harg]
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := f₁) (f'' := f₂) (convex_Icc 0 1)
      (fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd₁ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hd₂ t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnonpos t (interior_subset ht))
  refine ⟨hconc.congr heq, f₁, f₂, fun t ht ↦ ?_, fun t ht ↦ hd₂ t (Ioo_subset_Icc_self ht),
    fun t ht ↦ hnonpos t (Ioo_subset_Icc_self ht)⟩
  exact (hd₁ t (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq
    (heq.symm.eventuallyEq_of_mem (Icc_mem_nhds ht.1 ht.2))

/-- The explicit squared-distance cost is semiconcave along an affine complex chord
whose real part stays above a positive floor. The base direction may vanish. -/
theorem concaveOn_affineComplex_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z₁ : ℂ) (b e : E) (he : e = 0 ∨ ‖e‖ = 1) {a M R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (Sec3.seg z₀ z₁ t).re) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦
      (‖Sec3.seg z₀ z₁ t‖ ^ 2 + R ^ 2 -
        2 * R * (‖Sec3.seg z₀ z₁ t‖ * Real.cos ‖b + (Sec3.seg z₀ z₁ t).arg • e‖)) / 2 -
      ((1 + 2 * M / a) / 2 * dist z₀ z₁ ^ 2) * t ^ 2) :=
  (affineComplex_cost_data z₀ z₁ b e he ha hR hRM hfloor).1

/-- On the interior of the chord, the quadratically corrected cost has two derivatives
and its second derivative is nonpositive. -/
theorem affineComplex_cost_profile {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z₀ z₁ : ℂ) (b e : E) (he : e = 0 ∨ ‖e‖ = 1) {a M R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hfloor : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (Sec3.seg z₀ z₁ t).re) :
    ∃ f₁ f₂ : ℝ → ℝ, (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦
      (‖Sec3.seg z₀ z₁ s‖ ^ 2 + R ^ 2 -
        2 * R * (‖Sec3.seg z₀ z₁ s‖ * Real.cos ‖b + (Sec3.seg z₀ z₁ s).arg • e‖)) / 2 -
      ((1 + 2 * M / a) / 2 * dist z₀ z₁ ^ 2) * s ^ 2) (f₁ t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f₁ (f₂ t) t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f₂ t ≤ 0 :=
  (affineComplex_cost_data z₀ z₁ b e he ha hR hRM hfloor).2

end EVIPaper.PhysicalChord
