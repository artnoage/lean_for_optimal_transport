module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.NonsingularArea
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! codex. The area formula with multiplicity identifies the density of a
weighted image. Different preimages of the same target contribute additively. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The sum of the source weights over the whole regular fibre is the density of
the image of the Jacobian-weighted source measure. -/
theorem withDensity_fibreSum_eq_map (m : Measure E) [m.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {T : E → E} (hT : Measurable T)
    {A : E → E →L[ℝ] E} (hA : ∀ x ∈ S, HasFDerivWithinAt T (A x) S x)
    (hdet : ∀ x ∈ S, (A x).det ≠ 0) {w : E → ℝ≥0∞}
    (hw : Measurable (fun x : S ↦ w x)) :
    m.withDensity (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) =
      ((m.restrict S).withDensity (fun x ↦ ENNReal.ofReal |(A x).det| * w x)).map T := by
  classical
  ext1 P hP
  let U := T ⁻¹' P
  have hU : MeasurableSet U := hT hP
  have hsub : Measurable (fun x : S ↦ U.indicator w x) := by
    have h := hw.indicator (measurable_subtype_coe hU)
    convert! h using 1
  have hsum : (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), U.indicator w x) =
      P.indicator (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) := by
    funext y
    by_cases hy : y ∈ P
    · rw [indicator_of_mem hy]
      apply tsum_congr
      intro x
      apply indicator_of_mem
      change T x ∈ P
      rwa [show T x = y from x.property.2]
    · rw [indicator_of_notMem hy]
      apply ENNReal.tsum_eq_zero.mpr
      intro x
      apply indicator_of_notMem
      change T x ∉ P
      rwa [show T x = y from x.property.2]
  have hmul : (fun x ↦ ENNReal.ofReal |(A x).det| * U.indicator w x) =
      U.indicator (fun x ↦ ENNReal.ofReal |(A x).det| * w x) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have ha := (weighted_nonsingular_area m hS hA hdet hsub).2
  rw [hsum, lintegral_indicator hP, hmul, lintegral_indicator hU] at ha
  rw [withDensity_apply _ hP, Measure.map_apply hT hP, withDensity_apply _ hU]
  exact ha

/-- If the full weighted source is carried by the regular set, the projection
has the fibre-sum density whenever determinant times fibre weight is the
source weight there. -/
theorem withDensity_fibreSum_of_concentrated (m : Measure E) [m.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S) {T : E → E} (hT : Measurable T)
    {A : E → E →L[ℝ] E} (hA : ∀ x ∈ S, HasFDerivWithinAt T (A x) S x)
    (hdet : ∀ x ∈ S, (A x).det ≠ 0) {w W : E → ℝ≥0∞}
    (hw : Measurable (fun x : S ↦ w x))
    (hmul : ∀ x ∈ S, ENNReal.ofReal |(A x).det| * w x = W x)
    (hfull : ∀ᵐ x ∂m.withDensity W, x ∈ S) :
    m.withDensity (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) = (m.withDensity W).map T := by
  rw [withDensity_fibreSum_eq_map m hS hT hA hdet hw]
  have he := withDensity_congr_ae ((ae_restrict_mem hS (μ := m)).mono hmul)
  rw [he, ← restrict_withDensity hS, Measure.restrict_eq_self_of_ae_mem hfull]

end EVIPaper
