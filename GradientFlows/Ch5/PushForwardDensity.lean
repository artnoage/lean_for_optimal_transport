module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch5.AreaFormula

/-!
# AGS Lemma 5.5.3 and (5.5.3): density of the push-forward

Formalises `AGS-5.5.3` (p. 130) of Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition
(2008). Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, let
`ρ : E → [0, ∞]` be Borel (or a.e.-measurable), and let `f : E → E` be a.e.-measurable.

Suppose `S` is a Borel set with `ρ = 0` `μ`-a.e. outside `S` on which the area formula holds with
Jacobian `|det L|` (either because `f` is differentiable within `S` with derivative `f'`, or because
`S` is a countable Borel union of pieces on which `f̃ = approxLimit μ f` is Lipschitz and
approximately differentiable with `L = approxFDeriv μ f`). Then:

1. **Absolute continuity criterion (Lemma 5.5.3, corrected to `ρ μ`-a.e.):**
   `f#(ρ μ) ≪ μ` if and only if `|det L| > 0` for `ρ μ`-a.e. point (equivalently, for `μ`-a.e.
   `x ∈ S` with `ρ x ≠ 0`). This equivalence and the multiplicity density formula hold without
   injectivity on `S`.
2. **Density formula (Lemma 5.5.3):** when `|det L| > 0` for `ρ μ`-a.e. point,
   `f#(ρ μ) = μ.withDensity (fiberSum S φ (fun x => ρ x / ENNReal.ofReal |(L x).det|))`,
   so its Radon–Nikodym derivative equals `ρ(φ⁻¹(y)) / |det L(φ⁻¹(y))|` on `φ(S)` and `0` off
   `φ(S)` whenever `φ` is injective on `S`.
3. **Integral rule `(5.5.3)`:** when `φ` is injective on `S` and `|det L| > 0` for `ρ μ`-a.e.
   point, for every Borel `F : [0, ∞] → [0, ∞]` (and similarly `F : ℝ → [0, ∞]`) with `F 0 = 0`,
   `∫⁻ y, F ((f#(ρ μ)).rnDeriv μ y) ∂μ = ∫⁻ x, F (ρ x / |det L x|) * |det L x| ∂μ`.

## Main theorems
* `GradientFlows.map_withDensity_absolutelyContinuous_iff_fderivWithin` — Lemma 5.5.3 (a.c. iff,
  differentiable within `S`, unconditional).
* `GradientFlows.map_withDensity_eq_withDensity_fiberSum_fderivWithin` — Lemma 5.5.3 (density
  formula, differentiable within `S`).
* `GradientFlows.lintegral_comp_rnDeriv_map_withDensity_fderivWithin`,
  `GradientFlows.lintegral_comp_toReal_rnDeriv_map_withDensity_fderivWithin` — `(5.5.3)`
  (differentiable within `S`).
* `GradientFlows.map_withDensity_absolutelyContinuous_iff_approxLimit` — Lemma 5.5.3 (a.c. iff,
  approximately differentiable on a countably Lipschitz cover).
* `GradientFlows.map_withDensity_eq_withDensity_fiberSum_approxLimit` — Lemma 5.5.3 (density
  formula, approximately differentiable).
* `GradientFlows.lintegral_comp_rnDeriv_map_withDensity_approxLimit`,
  `GradientFlows.lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit` — `(5.5.3)`
  (approximately differentiable).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GradientFlows

section FiberSumHelpers

variable {E : Type*}

/-- `fiberSum` commutes with indicator of a preimage `φ ⁻¹' B` (no injectivity needed). -/
theorem fiberSum_indicator_preimage (S B : Set E) (φ : E → E) (h : E → ℝ≥0∞) (y : E) :
    fiberSum S φ ((φ ⁻¹' B).indicator h) y = B.indicator (fiberSum S φ h) y := by
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, fiberSum, fiberSum]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S ∩ φ ⁻¹' {y}
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        indicator_of_mem (show x ∈ φ ⁻¹' B by change φ x ∈ B; rw [hx.2]; exact hy)]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · rw [indicator_of_notMem hy, fiberSum]
    refine ENNReal.tsum_eq_zero.mpr fun x => ?_
    by_cases hx : x ∈ S ∩ φ ⁻¹' {y}
    · rw [indicator_of_mem hx,
        indicator_of_notMem (show x ∉ φ ⁻¹' B by change φ x ∉ B; rw [hx.2]; exact hy)]
    · rw [indicator_of_notMem hx]

/-- On an injectivity set `S`, composing `fiberSum S φ h` with any `F` satisfying `F 0 = 0`
commutes pointwise with `fiberSum`. -/
theorem comp_fiberSum_of_injOn {S : Set E} {φ : E → E} (hinj : InjOn φ S) (h : E → ℝ≥0∞)
    {F : ℝ≥0∞ → ℝ≥0∞} (hF0 : F 0 = 0) (y : E) :
    F (fiberSum S φ h y) = fiberSum S φ (fun x => F (h x)) y := by
  by_cases hy : y ∈ φ '' S
  · obtain ⟨x, hxS, rfl⟩ := hy
    rw [fiberSum_apply_of_injOn hinj h hxS, fiberSum_apply_of_injOn hinj (fun x => F (h x)) hxS]
  · rw [fiberSum_eq_zero_of_notMem_image h hy, hF0,
      fiberSum_eq_zero_of_notMem_image (fun x => F (h x)) hy]

end FiberSumHelpers

section PushForwardDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-! ### Section 1: `AEMeasurable` extensions of the area formulas -/

/-- `aemeasurable` version of `(5.5.1)`: if `f` is differentiable within a measurable set `s`,
then for any `AEMeasurable h (μ.restrict s)`, `fiberSum s f h` is `AEMeasurable μ` and satisfies
the area formula. -/
theorem aemeasurable_and_lintegral_fiberSum_of_aemeasurable {s : Set E} {f : E → E}
    {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    {h : E → ℝ≥0∞} (hh : AEMeasurable h (μ.restrict s)) :
    AEMeasurable (fiberSum s f h) μ ∧
      ∫⁻ y, fiberSum s f h y ∂μ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  let h₀ : E → ℝ≥0∞ := hh.mk h
  have hh₀m : Measurable h₀ := hh.measurable_mk
  have hae : h =ᵐ[μ.restrict s] h₀ := hh.ae_eq_mk
  let N : Set E := s ∩ {x | h x ≠ h₀ x}
  have hN0 : μ N = 0 := by
    have h1 : ∀ᵐ x ∂μ.restrict s, h x = h₀ x := hae
    rw [ae_restrict_iff' hs] at h1
    exact measure_mono_null (fun x ⟨hxs, hne⟩ => fun hp => hne (hp hxs)) (ae_iff.mp h1)
  have hNimg : μ (f '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x hx => (hf' x hx.1).differentiableWithinAt.mono inter_subset_left) hN0
  have hfib_ae : fiberSum s f h =ᵐ[μ] fiberSum s f h₀ := by
    filter_upwards [ae_fiberSum_eq_zero μ hNimg h, ae_fiberSum_eq_zero μ hNimg h₀] with y hy1 hy2
    have hsplit : s = (s \ N) ∪ N := (sdiff_union_of_subset inter_subset_left).symm
    have heq_on : fiberSum (s \ N) f h y = fiberSum (s \ N) f h₀ y := by
      rw [fiberSum, fiberSum]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (s \ N) ∩ f ⁻¹' {y}
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        by_contra hne
        exact hx.1.2 ⟨hx.1.1, hne⟩
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [fiberSum_union disjoint_sdiff_left, fiberSum_union disjoint_sdiff_left, hy1, hy2,
      add_zero, add_zero, heq_on]
  refine ⟨(aemeasurable_fiberSum μ hs hf' hh₀m).congr hfib_ae.symm, ?_⟩
  rw [lintegral_congr_ae hfib_ae, lintegral_fiberSum μ hs hf' hh₀m]
  exact lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])

/-- Under the countably-Lipschitz hypotheses of `(5.5.2)`, `L` is `AEMeasurable` on `μ.restrict S`,
and for every `AEMeasurable h (μ.restrict S)`, `fiberSum S φ h` is `AEMeasurable μ` and satisfies
the area formula. -/
theorem aemeasurable_and_lintegral_fiberSum_of_lipschitzOnWith {S : Set E} {φ : E → E}
    {L : E → E →L[ℝ] E} {T : ℕ → Set E} (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K φ (T n))
    (hL : ∀ᵐ x ∂μ.restrict S, HasApproxFDerivAt μ φ (φ x) (L x) x) :
    AEMeasurable L (μ.restrict S) ∧
      ∀ {h : E → ℝ≥0∞}, AEMeasurable h (μ.restrict S) →
        AEMeasurable (fiberSum S φ h) μ ∧
        ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, ENNReal.ofReal |(L x).det| * h x ∂μ := by
  classical
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  set D := disjointed T
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hT
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed T
  have hDU : (⋃ n, D n) = S := by rw [iUnion_disjointed, hST]
  have hDS : ∀ n, D n ⊆ S := fun n => hDU ▸ subset_iUnion D n
  have key : ∀ n, ∃ A, A ⊆ D n ∧ MeasurableSet A ∧ μ (D n \ A) = 0 ∧
      (∃ K, LipschitzOnWith K φ (D n)) ∧ ∀ x ∈ A, HasFDerivWithinAt φ (L x) A x := by
    intro n
    obtain ⟨K, hK⟩ := hlip n
    have hKD := hK.mono (disjointed_subset T n)
    obtain ⟨g, hg, hφg⟩ := hKD.extend_finite_dimension
    have hgood : ∀ᵐ x ∂μ.restrict (D n), DifferentiableAt ℝ g x ∧ HasDensity μ (D n)ᶜ x 0 ∧
        HasApproxFDerivAt μ φ (φ x) (L x) x := by
      filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := μ)),
        ae_hasDensity_zero_compl (μ := μ) (hDm n).nullMeasurableSet,
        ae_restrict_of_ae_restrict_of_subset (hDS n) hL] with x h1 h2 h3
      exact ⟨h1, h2, h3⟩
    rw [ae_restrict_iff' (hDm n)] at hgood
    set B := {x | ¬(x ∈ D n → DifferentiableAt ℝ g x ∧ HasDensity μ (D n)ᶜ x 0 ∧
      HasApproxFDerivAt μ φ (φ x) (L x) x)}
    have hB : μ B = 0 := ae_iff.1 hgood
    refine ⟨D n \ toMeasurable μ B, sdiff_subset, (hDm n).diff (measurableSet_toMeasurable μ B),
      ?_, ⟨K, hKD⟩, ?_⟩
    · refine measure_mono_null (fun x hx => ?_) ((measure_toMeasurable B).trans hB)
      by_contra hz
      exact hx.2 ⟨hx.1, hz⟩
    · intro x hx
      have hxD : x ∈ D n := hx.1
      have hxg : DifferentiableAt ℝ g x ∧ HasDensity μ (D n)ᶜ x 0 ∧
          HasApproxFDerivAt μ φ (φ x) (L x) x := by
        by_contra hc
        exact hx.2 (subset_toMeasurable μ B fun h' => hc (h' hxD))
      obtain ⟨hgd, hdn, hap⟩ := hxg
      have hap2 : HasApproxFDerivAt μ φ (φ x) (fderiv ℝ g x) x :=
        ⟨g, hgd.hasFDerivAt, (hφg hxD).symm,
          hasDensity_zero_mono (fun y hy hyD => hy (hφg hyD)) hdn⟩
      rw [hap.unique hap2]
      exact hgd.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy => hφg hy.1) (hφg hxD)
  choose A hAD hAm hA0 hK hAder using key
  -- 1. `AEMeasurable L (μ.restrict S)` from `aemeasurable_fderivWithin` on each `A n`.
  have hL_aem : AEMeasurable L (μ.restrict S) := by
    have hD_aem : ∀ n, AEMeasurable L (μ.restrict (D n)) := fun n => by
      have hA_n : AEMeasurable L (μ.restrict (A n)) :=
        aemeasurable_fderivWithin μ (hAm n) (hAder n)
      have hAD' : A n =ᵐ[μ] D n :=
        ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (hAD n), measure_empty], hA0 n⟩
      rwa [Measure.restrict_congr_set hAD'] at hA_n
    rw [← hDU, aemeasurable_iUnion_iff]
    exact hD_aem
  refine ⟨hL_aem, fun {h} hh => ?_⟩
  -- 2. Replace `h` by its measurable version `h₀`; the exceptional set `N` has null image under `φ`.
  let h₀ : E → ℝ≥0∞ := hh.mk h
  have hh₀m : Measurable h₀ := hh.measurable_mk
  have hae : h =ᵐ[μ.restrict S] h₀ := hh.ae_eq_mk
  let N : Set E := S ∩ {x | h x ≠ h₀ x}
  have hN0 : μ N = 0 := by
    have h1 : ∀ᵐ x ∂μ.restrict S, h x = h₀ x := hae
    rw [ae_restrict_iff' hSm] at h1
    exact measure_mono_null (fun x ⟨hxS, hne⟩ => fun hp => hne (hp hxS)) (ae_iff.mp h1)
  have hNimg : μ (φ '' N) = 0 := by
    have hcov : φ '' N ⊆ ⋃ n, φ '' (T n ∩ N) := by
      rintro y ⟨x, ⟨hxS, hxne⟩, rfl⟩
      rw [hST] at hxS
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxS
      exact mem_iUnion.mpr ⟨n, x, ⟨hxn, ⟨hST ▸ mem_iUnion.mpr ⟨n, hxn⟩, hxne⟩⟩, rfl⟩
    refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
    obtain ⟨K, hKn⟩ := hlip n
    exact addHaar_image_eq_zero_of_lipschitzOnWith μ (hKn.mono inter_subset_left)
      (measure_mono_null inter_subset_right hN0)
  have hfib_ae : fiberSum S φ h =ᵐ[μ] fiberSum S φ h₀ := by
    filter_upwards [ae_fiberSum_eq_zero μ hNimg h, ae_fiberSum_eq_zero μ hNimg h₀] with y hy1 hy2
    have hsplit : S = (S \ N) ∪ N := (sdiff_union_of_subset inter_subset_left).symm
    have heq_on : fiberSum (S \ N) φ h y = fiberSum (S \ N) φ h₀ y := by
      rw [fiberSum, fiberSum]
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ (S \ N) ∩ φ ⁻¹' {y}
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        by_contra hne
        exact hx.1.2 ⟨hx.1.1, hne⟩
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [fiberSum_union disjoint_sdiff_left, fiberSum_union disjoint_sdiff_left, hy1, hy2,
      add_zero, add_zero, heq_on]
  -- 3. `AEMeasurable (fiberSum S φ h₀) μ` from the pieces `A n`.
  have hfib_piece : ∀ n, fiberSum (D n) φ h₀ =ᵐ[μ] fiberSum (A n) φ h₀ := fun n => by
    obtain ⟨K, hKn⟩ := hK n
    filter_upwards [ae_fiberSum_eq_zero μ
      (addHaar_image_eq_zero_of_lipschitzOnWith μ (hKn.mono sdiff_subset) (hA0 n)) h₀] with y hy
    have hsplit : D n = A n ∪ (D n \ A n) := (union_sdiff_cancel (hAD n)).symm
    rw [hsplit, fiberSum_union disjoint_sdiff_right, hy, add_zero]
  have hae_fib0 : AEMeasurable (fiberSum S φ h₀) μ := by
    have hsum_eq : fiberSum S φ h₀ = fun y => ∑' n, fiberSum (D n) φ h₀ y := by
      funext y; rw [← hDU, fiberSum_iUnion hDd]
    rw [hsum_eq]
    exact AEMeasurable.tsum fun n =>
      (aemeasurable_fiberSum μ (hAm n) (hAder n) hh₀m).congr (hfib_piece n).symm
  refine ⟨hae_fib0.congr hfib_ae.symm, ?_⟩
  rw [lintegral_congr_ae hfib_ae, lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip hL hh₀m]
  exact lintegral_congr_ae (hae.mono fun x hx => by dsimp only; rw [hx])

/-! ### Section 2: Abstract Lemma 5.5.3 and `(5.5.3)` from an area formula -/

section AbstractArea

variable {f φ : E → E} {S : Set E} {J ρ : E → ℝ≥0∞}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Helper: `μ`-a.e. equivalence of `ρ x ≠ 0 → J x ≠ 0` on `S` with `ρ μ`-a.e. `J x ≠ 0` when
`ρ = 0` `μ`-a.e. outside `S`. -/
theorem ae_withDensity_iff_ae_restrict_of_support {hSm : MeasurableSet S}
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (P : E → Prop) :
    (∀ᵐ x ∂(μ.withDensity ρ), P x) ↔ ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → P x := by
  have h1 : (∀ᵐ x ∂(μ.withDensity ρ), P x) ↔ ∀ᵐ x ∂μ, ρ x ≠ 0 → P x := by
    rw [withDensity_congr_ae hρ.ae_eq_mk, ae_withDensity_iff hρ.measurable_mk]
    refine eventually_congr ?_
    filter_upwards [hρ.ae_eq_mk] with x hx
    rw [hx]
  rw [h1, ae_restrict_iff' hSm]
  constructor
  · intro h
    filter_upwards [h] with x hx _ hρx
    exact hx hρx
  · intro h
    have hout : ∀ᵐ x ∂μ, x ∉ {x | ρ x ≠ 0} \ S := by
      rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) hsupp
    filter_upwards [h, hout] with x hx hxo hρx
    have hxS : x ∈ S := by
      by_contra hxS
      exact hxo ⟨hρx, hxS⟩
    exact hx hxS hρx

omit [BorelSpace E] in
/-- **Abstract Lemma 5.5.3 (density formula, no injectivity needed)**: given an area formula on
`S` with Jacobian `J < ∞`, if `J x ≠ 0` for `μ`-a.e. `x ∈ S` with `ρ x ≠ 0`, then
`f#(ρ μ) = μ.withDensity (fiberSum S φ (fun x => ρ x / J x))` and `f#(ρ μ) ≪ μ`. -/
theorem map_withDensity_eq_withDensity_fiberSum_of_area
    (hf : AEMeasurable f μ) (hφ_ae : f =ᵐ[μ] φ)
    (hSm : MeasurableSet S) (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hJ_aem : AEMeasurable J (μ.restrict S)) (hJ_fin : ∀ᵐ x ∂μ.restrict S, J x ≠ ∞)
    (harea : ∀ {h : E → ℝ≥0∞}, AEMeasurable h (μ.restrict S) →
      AEMeasurable (fiberSum S φ h) μ ∧
      ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, J x * h x ∂μ)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0) :
    (μ.withDensity ρ).map f = μ.withDensity (fiberSum S φ (fun x => ρ x / J x)) ∧
      ((μ.withDensity ρ).map f).rnDeriv μ =ᵐ[μ] fiberSum S φ (fun x => ρ x / J x) ∧
      (μ.withDensity ρ).map f ≪ μ := by
  have hφ_aem : AEMeasurable φ μ := hf.congr hφ_ae
  have hdiv_aem : AEMeasurable (fun x => ρ x / J x) (μ.restrict S) :=
    (hρ.restrict).div hJ_aem
  have hσ_aem : AEMeasurable (fiberSum S φ (fun x => ρ x / J x)) μ := (harea hdiv_aem).1
  have hmap_eq : (μ.withDensity ρ).map f = μ.withDensity (fiberSum S φ (fun x => ρ x / J x)) := by
    ext B hBm
    rw [withDensity_apply _ hBm]
    have hf_ac : AEMeasurable f (μ.withDensity ρ) :=
      hf.mono_ac (withDensity_absolutelyContinuous μ ρ)
    have hφ_ac : f =ᵐ[μ.withDensity ρ] φ :=
      (withDensity_absolutelyContinuous μ ρ).ae_eq hφ_ae
    rw [Measure.map_apply_of_aemeasurable hf_ac hBm]
    -- Replace `f ⁻¹' B` by `φ ⁻¹' B` up to `μ.withDensity ρ`-null sets.
    have hpre_ae : (f ⁻¹' B : Set E) =ᵐ[μ.withDensity ρ] (φ ⁻¹' B : Set E) := by
      filter_upwards [hφ_ac] with x hx
      change (f x ∈ B) = (φ x ∈ B)
      rw [hx]
    have hmeas_pre_φ : (μ.withDensity ρ) (φ ⁻¹' B) = ∫⁻ x in φ ⁻¹' B, ρ x ∂μ :=
      withDensity_apply' ρ (φ ⁻¹' B)
    rw [measure_congr hpre_ae, hmeas_pre_φ]
    -- Apply area formula to `h := (φ ⁻¹' B).indicator (fun x => ρ x / J x)`.
    have hpre_null : NullMeasurableSet (φ ⁻¹' B) (μ.restrict S) :=
      (hφ_aem.restrict).nullMeasurable hBm
    have hh_aem : AEMeasurable ((φ ⁻¹' B).indicator (fun x => ρ x / J x)) (μ.restrict S) :=
      hdiv_aem.indicator₀ hpre_null
    have hstep := (harea hh_aem).2
    have hind_eq : (∫⁻ y in B, fiberSum S φ (fun x => ρ x / J x) y ∂μ) =
        ∫⁻ y, fiberSum S φ ((φ ⁻¹' B).indicator (fun x => ρ x / J x)) y ∂μ := by
      rw [← lintegral_indicator hBm]
      exact lintegral_congr fun y => (fiberSum_indicator_preimage S B φ (fun x => ρ x / J x) y).symm
    rw [hind_eq, hstep]
    -- Simplify `J x * (φ ⁻¹' B).indicator (ρ / J) x = (φ ⁻¹' B).indicator ρ x` a.e. on `S`.
    have hmul_ae : (fun x => J x * (φ ⁻¹' B).indicator (fun x => ρ x / J x) x) =ᵐ[μ.restrict S]
        (φ ⁻¹' B).indicator ρ := by
      filter_upwards [hpos, hJ_fin] with x hpx hJxfin
      by_cases hxB : x ∈ φ ⁻¹' B
      · rw [indicator_of_mem hxB, indicator_of_mem hxB]
        by_cases hρ0 : ρ x = 0
        · simp [hρ0]
        · exact ENNReal.mul_div_cancel (hpx hρ0) hJxfin
      · rw [indicator_of_notMem hxB, indicator_of_notMem hxB, mul_zero]
    rw [lintegral_congr_ae hmul_ae]
    -- Now compare `∫⁻ x in S, (φ ⁻¹' B).indicator ρ x ∂μ` with `∫⁻ x in φ ⁻¹' B, ρ x ∂μ`.
    rw [← lintegral_indicator hSm, ← lintegral_indicator₀ (hφ_aem.nullMeasurable hBm)]
    refine lintegral_congr_ae ?_
    have hout : ∀ᵐ x ∂μ, x ∉ {x | ρ x ≠ 0} \ S := by
      rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) hsupp
    filter_upwards [hout] with x hxo
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS]
      have hρ0 : ρ x = 0 := by
        by_contra hne
        exact hxo ⟨hne, hxS⟩
      by_cases hxB : x ∈ φ ⁻¹' B
      · rw [indicator_of_mem hxB, hρ0]
      · rw [indicator_of_notMem hxB]
  refine ⟨hmap_eq, ?_, ?_⟩
  · rw [hmap_eq]
    exact Measure.rnDeriv_withDensity₀ μ hσ_aem
  · rw [hmap_eq]
    exact withDensity_absolutelyContinuous μ _

omit [BorelSpace E] in
/-- **Abstract Lemma 5.5.3 (absolute continuity equivalence, no injectivity needed)**:
`f#(ρ μ) ≪ μ ↔ (∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0)`. -/
theorem map_withDensity_absolutelyContinuous_iff_of_area
    (hf : AEMeasurable f μ) (hφ_ae : f =ᵐ[μ] φ)
    (hSm : MeasurableSet S) (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hJ_aem : AEMeasurable J (μ.restrict S)) (hJ_fin : ∀ᵐ x ∂μ.restrict S, J x ≠ ∞)
    (harea : ∀ {h : E → ℝ≥0∞}, AEMeasurable h (μ.restrict S) →
      AEMeasurable (fiberSum S φ h) μ ∧
      ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, J x * h x ∂μ) :
    (μ.withDensity ρ).map f ≪ μ ↔ ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0 := by
  constructor
  · intro hac
    -- Consider `B := S ∩ {x | ρ x ≠ 0 ∧ J x = 0}`.
    let B : Set E := S ∩ {x | ρ x ≠ 0 ∧ J x = 0}
    have hB_null : NullMeasurableSet B (μ.restrict S) := by
      have h1 : NullMeasurableSet {x | ρ x ≠ 0} (μ.restrict S) :=
        (hρ.restrict.nullMeasurable (measurableSet_singleton 0)).compl
      have h2 : NullMeasurableSet {x | J x = 0} (μ.restrict S) :=
        hJ_aem.nullMeasurable (measurableSet_singleton 0)
      exact hSm.nullMeasurableSet.inter (h1.inter h2)
    have hB_ind : AEMeasurable (B.indicator (1 : E → ℝ≥0∞)) (μ.restrict S) :=
      aemeasurable_const.indicator₀ hB_null
    -- Area formula gives `∫⁻ y, fiberSum S φ (B.indicator 1) y ∂μ = 0`.
    have hzero_int : ∫⁻ y, fiberSum S φ (B.indicator (1 : E → ℝ≥0∞)) y ∂μ = 0 := by
      rw [(harea hB_ind).2]
      have hzero_on : ∀ x ∈ S, J x * B.indicator (1 : E → ℝ≥0∞) x = 0 := fun x _ => by
        by_cases hx : x ∈ B
        · rw [indicator_of_mem hx, Pi.one_apply, mul_one]; exact hx.2.2
        · rw [indicator_of_notMem hx, mul_zero]
      rw [setLIntegral_congr_fun hSm hzero_on, lintegral_zero]
    -- Hence `μ (φ '' B) = 0`.
    have himg_null : μ (φ '' B) = 0 := by
      have hge : ∀ y ∈ φ '' B, (1 : ℝ≥0∞) ≤ fiberSum S φ (B.indicator (1 : E → ℝ≥0∞)) y := by
        rintro y ⟨x, hxB, rfl⟩
        rw [fiberSum]
        calc (1 : ℝ≥0∞) = (S ∩ φ ⁻¹' {φ x}).indicator (B.indicator (1 : E → ℝ≥0∞)) x := by
              rw [indicator_of_mem (show x ∈ S ∩ φ ⁻¹' {φ x} from ⟨hxB.1, rfl⟩),
                indicator_of_mem hxB, Pi.one_apply]
          _ ≤ ∑' x', (S ∩ φ ⁻¹' {φ x}).indicator (B.indicator (1 : E → ℝ≥0∞)) x' :=
              ENNReal.le_tsum x
      have hle : μ (φ '' B) ≤ ∫⁻ y, fiberSum S φ (B.indicator (1 : E → ℝ≥0∞)) y ∂μ := by
        have hsub : φ '' B ⊆ {y | (1 : ℝ≥0∞) ≤ fiberSum S φ (B.indicator (1 : E → ℝ≥0∞)) y} := hge
        have hmark := mul_meas_ge_le_lintegral₀ (harea hB_ind).1 (1 : ℝ≥0∞)
        rw [one_mul] at hmark
        exact (measure_mono hsub).trans hmark
      exact le_antisymm (hle.trans_eq hzero_int) bot_le
    -- Let `M := toMeasurable μ (φ '' B)`: `MeasurableSet M` and `μ M = 0`, so `f#(ρ μ) M = 0`.
    let M : Set E := toMeasurable μ (φ '' B)
    have hMm : MeasurableSet M := measurableSet_toMeasurable μ (φ '' B)
    have hM0 : μ M = 0 := by rw [measure_toMeasurable]; exact himg_null
    have hmap0 : (μ.withDensity ρ).map f M = 0 := hac hM0
    have hf_ac : AEMeasurable f (μ.withDensity ρ) :=
      hf.mono_ac (withDensity_absolutelyContinuous μ ρ)
    rw [Measure.map_apply_of_aemeasurable hf_ac hMm] at hmap0
    have hφ_ac : f =ᵐ[μ.withDensity ρ] φ := (withDensity_absolutelyContinuous μ ρ).ae_eq hφ_ae
    have hpre_ae : (f ⁻¹' M : Set E) =ᵐ[μ.withDensity ρ] (φ ⁻¹' M : Set E) := by
      filter_upwards [hφ_ac] with x hx
      change (f x ∈ M) = (φ x ∈ M); rw [hx]
    rw [measure_congr hpre_ae, withDensity_apply' ρ (φ ⁻¹' M)] at hmap0
    -- Since `B ⊆ φ ⁻¹' M`, `∫⁻ x in B, ρ x ∂μ = 0`, forcing `μ B = 0`.
    have hBsub : B ⊆ φ ⁻¹' M := fun x hx => subset_toMeasurable μ (φ '' B) ⟨x, hx, rfl⟩
    have hBint0 : ∫⁻ x in B, ρ x ∂μ = 0 :=
      le_antisymm ((lintegral_mono_set hBsub).trans_eq hmap0) bot_le
    have hρ_zero_on_B : ∀ᵐ x ∂μ.restrict B, ρ x = 0 :=
      (lintegral_eq_zero_iff' hρ.restrict).mp hBint0
    have hB_meas0 : μ B = 0 := by
      have hB_null_μ : NullMeasurableSet B μ := by
        have h1 : NullMeasurableSet {x | ρ x ≠ 0} μ :=
          (hρ.nullMeasurable (measurableSet_singleton 0)).compl
        have hJ_ext : AEMeasurable (S.indicator J) μ :=
          (aemeasurable_indicator_iff hSm).mpr hJ_aem
        have h2 : NullMeasurableSet (S ∩ {x | S.indicator J x = 0}) μ :=
          hSm.nullMeasurableSet.inter (hJ_ext.nullMeasurable (measurableSet_singleton 0))
        have hBeq : B = (S ∩ {x | S.indicator J x = 0}) ∩ {x | ρ x ≠ 0} := by
          ext x
          by_cases hxS : x ∈ S
          · simp [B, hxS, and_comm]
          · simp [B, hxS]
        rw [hBeq]
        exact h2.inter h1
      rw [ae_restrict_iff'₀ hB_null_μ] at hρ_zero_on_B
      have hcompl : ∀ᵐ x ∂μ, x ∉ B := by
        filter_upwards [hρ_zero_on_B] with x hx hxB
        exact hxB.2.1 (hx hxB)
      exact measure_mono_null (fun x hx => by simpa using hx) (ae_iff.mp hcompl)
    -- Conclude `∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0`.
    rw [ae_restrict_iff' hSm, ae_iff]
    exact measure_mono_null (fun x hx => by
      push Not at hx
      exact ⟨hx.1, hx.2.1, hx.2.2⟩) hB_meas0
  · intro hpos
    exact (map_withDensity_eq_withDensity_fiberSum_of_area μ hf hφ_ae hSm hρ hsupp hJ_aem hJ_fin
      harea hpos).2.2

omit [BorelSpace E] in
/-- **Abstract `(5.5.3)`**: for `F : ℝ≥0∞ → ℝ≥0∞` Borel with `F 0 = 0`, under `InjOn φ S` and
`∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0`,
`∫⁻ y, F ((f#(ρ μ)).rnDeriv μ y) ∂μ = ∫⁻ x, F (ρ x / J x) * J x ∂μ`. -/
theorem lintegral_comp_rnDeriv_map_withDensity_of_area
    (hf : AEMeasurable f μ) (hφ_ae : f =ᵐ[μ] φ)
    (hSm : MeasurableSet S) (hinj : InjOn φ S)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hJ_aem : AEMeasurable J (μ.restrict S)) (hJ_fin : ∀ᵐ x ∂μ.restrict S, J x ≠ ∞)
    (harea : ∀ {h : E → ℝ≥0∞}, AEMeasurable h (μ.restrict S) →
      AEMeasurable (fiberSum S φ h) μ ∧
      ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, J x * h x ∂μ)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0)
    {F : ℝ≥0∞ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F (((μ.withDensity ρ).map f).rnDeriv μ y) ∂μ =
      ∫⁻ x, F (ρ x / J x) * J x ∂μ := by
  have hrn := (map_withDensity_eq_withDensity_fiberSum_of_area μ hf hφ_ae hSm hρ hsupp hJ_aem hJ_fin
    harea hpos).2.1
  have hcomp_aem : AEMeasurable (fun x => F (ρ x / J x)) (μ.restrict S) :=
    hFm.comp_aemeasurable (hρ.restrict.div hJ_aem)
  calc ∫⁻ y, F (((μ.withDensity ρ).map f).rnDeriv μ y) ∂μ
      = ∫⁻ y, F (fiberSum S φ (fun x => ρ x / J x) y) ∂μ :=
        lintegral_congr_ae (hrn.mono fun y hy => by dsimp only; rw [hy])
    _ = ∫⁻ y, fiberSum S φ (fun x => F (ρ x / J x)) y ∂μ :=
        lintegral_congr fun y => comp_fiberSum_of_injOn hinj (fun x => ρ x / J x) hF0 y
    _ = ∫⁻ x in S, J x * F (ρ x / J x) ∂μ := (harea hcomp_aem).2
    _ = ∫⁻ x in S, F (ρ x / J x) * J x ∂μ := lintegral_congr fun x => mul_comm _ _
    _ = ∫⁻ x, F (ρ x / J x) * J x ∂μ := by
        rw [← lintegral_indicator hSm]
        refine lintegral_congr_ae ?_
        have hout : ∀ᵐ x ∂μ, x ∉ {x | ρ x ≠ 0} \ S := by
          rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) hsupp
        filter_upwards [hout] with x hxo
        by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxS]
        · rw [indicator_of_notMem hxS]
          have hρ0 : ρ x = 0 := by
            by_contra hne
            exact hxo ⟨hne, hxS⟩
          rw [hρ0, ENNReal.zero_div, hF0, zero_mul]

omit [BorelSpace E] in
/-- **Abstract `(5.5.3)` for real-domain `F : ℝ → ℝ≥0∞` with `F 0 = 0`**: when `ρ x < ∞` a.e.,
`∫⁻ y, F (((f#(ρ μ)).rnDeriv μ y).toReal) ∂μ = ∫⁻ x, F ((ρ x).toReal / (J x).toReal) * J x ∂μ`. -/
theorem lintegral_comp_toReal_rnDeriv_map_withDensity_of_area
    (hf : AEMeasurable f μ) (hφ_ae : f =ᵐ[μ] φ)
    (hSm : MeasurableSet S) (hinj : InjOn φ S)
    (hρ : AEMeasurable ρ μ) (hρ_fin : ∀ᵐ x ∂μ, ρ x ≠ ∞) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hJ_aem : AEMeasurable J (μ.restrict S)) (hJ_fin : ∀ᵐ x ∂μ.restrict S, J x ≠ ∞)
    (harea : ∀ {h : E → ℝ≥0∞}, AEMeasurable h (μ.restrict S) →
      AEMeasurable (fiberSum S φ h) μ ∧
      ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, J x * h x ∂μ)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → J x ≠ 0)
    {F : ℝ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F ((((μ.withDensity ρ).map f).rnDeriv μ y).toReal) ∂μ =
      ∫⁻ x, F ((ρ x).toReal / (J x).toReal) * J x ∂μ := by
  let F' : ℝ≥0∞ → ℝ≥0∞ := fun t => F t.toReal
  have hF'm : Measurable F' := hFm.comp ENNReal.measurable_toReal
  have hF'0 : F' 0 = 0 := by simp [F', hF0]
  have h1 := lintegral_comp_rnDeriv_map_withDensity_of_area μ hf hφ_ae hSm hinj hρ hsupp hJ_aem
    hJ_fin harea hpos hF'm hF'0
  refine h1.trans (lintegral_congr_ae ?_)
  have hout : ∀ᵐ x ∂μ, x ∉ {x | ρ x ≠ 0} \ S := by
    rw [ae_iff]; exact measure_mono_null (fun x hx => by simpa using hx) hsupp
  filter_upwards [hρ_fin, hout] with x hρx hxo
  change F (ρ x / J x).toReal * J x = F ((ρ x).toReal / (J x).toReal) * J x
  rw [ENNReal.toReal_div]

end AbstractArea

/-! ### Section 3: Lemma 5.5.3 and `(5.5.3)` for differentiable maps (unconditional) -/

section DifferentiableMaps

variable {f : E → E} {f' : E → E →L[ℝ] E} {S : Set E} {ρ : E → ℝ≥0∞}

/-- **Lemma 5.5.3 (absolute continuity iff, differentiable within `S`, unconditional)**:
for `f` differentiable within a Borel set `S` with `ρ = 0` `μ`-a.e. off `S`,
`f#(ρ μ) ≪ μ` iff `|(f' x).det| > 0` for `ρ μ`-a.e. `x` (equivalently `μ`-a.e. `x ∈ S` with
`ρ x ≠ 0`). No injectivity on `S` is required. -/
theorem map_withDensity_absolutelyContinuous_iff_fderivWithin
    (hf : AEMeasurable f μ) (hSm : MeasurableSet S)
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0) :
    (μ.withDensity ρ).map f ≪ μ ↔
      ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (f' x).det ≠ 0 := by
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable
        (aemeasurable_fderivWithin μ hSm hf')
  have hiff := map_withDensity_absolutelyContinuous_iff_of_area μ hf EventuallyEq.rfl hSm hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    (fun hh => aemeasurable_and_lintegral_fiberSum_of_aemeasurable μ hSm hf' hh)
  rw [hiff]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff]

/-- **Lemma 5.5.3 (density formula, differentiable within `S`, unconditional)**:
under `∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (f' x).det ≠ 0`,
`f#(ρ μ) = μ.withDensity (fiberSum S f (fun x => ρ x / ENNReal.ofReal |(f' x).det|))`. -/
theorem map_withDensity_eq_withDensity_fiberSum_fderivWithin
    (hf : AEMeasurable f μ) (hSm : MeasurableSet S)
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (f' x).det ≠ 0) :
    (μ.withDensity ρ).map f =
        μ.withDensity (fiberSum S f (fun x => ρ x / ENNReal.ofReal |(f' x).det|)) ∧
      ((μ.withDensity ρ).map f).rnDeriv μ =ᵐ[μ]
        fiberSum S f (fun x => ρ x / ENNReal.ofReal |(f' x).det|) := by
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable
        (aemeasurable_fderivWithin μ hSm hf')
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(f' x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  have hres := map_withDensity_eq_withDensity_fiberSum_of_area μ hf EventuallyEq.rfl hSm hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    (fun hh => aemeasurable_and_lintegral_fiberSum_of_aemeasurable μ hSm hf' hh) hpos'
  exact ⟨hres.1, hres.2.1⟩

/-- **AGS `(5.5.3)` (differentiable within `S`, unconditional, `[0, ∞]`-domain)**:
for every Borel `F : ℝ≥0∞ → ℝ≥0∞` with `F 0 = 0`, under `InjOn f S` and `|det f'| > 0` for
`ρ μ`-a.e. point,
`∫⁻ y, F ((f#(ρ μ)).rnDeriv μ y) ∂μ = ∫⁻ x, F (ρ x / |det f' x|) * |det f' x| ∂μ`. -/
theorem lintegral_comp_rnDeriv_map_withDensity_fderivWithin
    (hf : AEMeasurable f μ) (hSm : MeasurableSet S) (hinj : InjOn f S)
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (f' x).det ≠ 0)
    {F : ℝ≥0∞ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F (((μ.withDensity ρ).map f).rnDeriv μ y) ∂μ =
      ∫⁻ x, F (ρ x / ENNReal.ofReal |(f' x).det|) * ENNReal.ofReal |(f' x).det| ∂μ := by
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable
        (aemeasurable_fderivWithin μ hSm hf')
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(f' x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  exact lintegral_comp_rnDeriv_map_withDensity_of_area μ hf EventuallyEq.rfl hSm hinj hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    (fun hh => aemeasurable_and_lintegral_fiberSum_of_aemeasurable μ hSm hf' hh) hpos' hFm hF0

/-- **AGS `(5.5.3)` (differentiable within `S`, real-domain `F : ℝ → ℝ≥0∞`)**. -/
theorem lintegral_comp_toReal_rnDeriv_map_withDensity_fderivWithin
    (hf : AEMeasurable f μ) (hSm : MeasurableSet S) (hinj : InjOn f S)
    (hf' : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hρ : AEMeasurable ρ μ) (hρ_fin : ∀ᵐ x ∂μ, ρ x ≠ ∞) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (f' x).det ≠ 0)
    {F : ℝ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F ((((μ.withDensity ρ).map f).rnDeriv μ y).toReal) ∂μ =
      ∫⁻ x, F ((ρ x).toReal / |(f' x).det|) * ENNReal.ofReal |(f' x).det| ∂μ := by
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(f' x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable
        (aemeasurable_fderivWithin μ hSm hf')
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(f' x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  have hres := lintegral_comp_toReal_rnDeriv_map_withDensity_of_area μ hf EventuallyEq.rfl hSm hinj
    hρ hρ_fin hsupp hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
    (fun hh => aemeasurable_and_lintegral_fiberSum_of_aemeasurable μ hSm hf' hh) hpos' hFm hF0
  refine hres.trans (lintegral_congr fun x => ?_)
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]

end DifferentiableMaps

/-! ### Section 4: Lemma 5.5.3 and `(5.5.3)` for approximately differentiable maps -/

section ApproxDifferentiableMaps

variable {f : E → E} {S : Set E} {T : ℕ → Set E} {ρ : E → ℝ≥0∞}

/-- Helper: under the hypotheses of `(5.5.2)`, `approxFDeriv μ f` is the approximate differential
of `approxLimit μ f` at every point of `S`. -/
private theorem hasApproxFDerivAt_approxLimit_on_S {f : E → E} (hf : AEMeasurable f μ)
    {S : Set E} (hSm : MeasurableSet S) (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x) :
    ∀ᵐ x ∂μ.restrict S,
      HasApproxFDerivAt μ (approxLimit μ f) (approxLimit μ f x) (approxFDeriv μ f x) x := by
  have hnull : μ {y | approxLimit μ f y ≠ f y} = 0 := approxLimit_ae_eq_of_aemeasurable hf
  refine ae_restrict_of_forall_mem hSm fun x hx => ?_
  obtain ⟨z, L, hz⟩ := hS x hx
  rw [hz.approxFDeriv_eq, hz.hasApproxLimitAt.approxLimit_eq]
  obtain ⟨g, hg, hgx, hd⟩ := hz
  refine ⟨g, hg, hgx, hasDensity_zero_mono (fun y hy => ?_)
    (hasDensity_zero_union hd (hasDensity_zero_of_measure_zero hnull))⟩
  by_cases hfy : f y = g y
  · exact Or.inr fun h' => hy (h'.symm ▸ hfy ▸ rfl)
  · exact Or.inl hfy

/-- **Lemma 5.5.3 (absolute continuity iff, approximately differentiable maps)**:
let `S = ⋃ Tₙ` be a Borel set of points of approximate differentiability of `f` with `f̃` Lipschitz
on each Borel `Tₙ`, and `ρ = 0` `μ`-a.e. outside `S`. Then `f#(ρ μ) ≪ μ` if and only if
`|det ∇̃f| > 0` for `ρ μ`-a.e. point (equivalently `μ`-a.e. `x ∈ S` with `ρ x ≠ 0`).
No injectivity of `f̃` on `S` is needed. -/
theorem map_withDensity_absolutelyContinuous_iff_approxLimit
    (hf : AEMeasurable f μ) (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0) :
    (μ.withDensity ρ).map f ≪ μ ↔
      ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  have hL := hasApproxFDerivAt_approxLimit_on_S μ hf hSm hS
  have ⟨hL_aem, harea⟩ := aemeasurable_and_lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip hL
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(approxFDeriv μ f x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable hL_aem
  have hφ_ae : f =ᵐ[μ] approxLimit μ f := (approxLimit_ae_eq_of_aemeasurable hf).symm
  have hiff := map_withDensity_absolutelyContinuous_iff_of_area μ hf hφ_ae hSm hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) harea
  rw [hiff]
  refine eventually_congr (Eventually.of_forall fun x => ?_)
  simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff]

/-- Equivalent `ρ μ`-a.e. phrasing of Lemma 5.5.3: `f#(ρ μ) ≪ μ ↔ |det ∇̃f| ≠ 0` for `ρ μ`-a.e.
point. -/
theorem map_withDensity_absolutelyContinuous_iff_ae_withDensity_approxLimit
    (hf : AEMeasurable f μ) (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0) :
    (μ.withDensity ρ).map f ≪ μ ↔
      ∀ᵐ x ∂(μ.withDensity ρ), (approxFDeriv μ f x).det ≠ 0 := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  rw [map_withDensity_absolutelyContinuous_iff_approxLimit μ hf hT hST hlip hS hρ hsupp,
    ← ae_withDensity_iff_ae_restrict_of_support μ (hSm := hSm) hρ hsupp]

/-- **Lemma 5.5.3 (density formula, approximately differentiable maps)**:
under `∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0`,
`f#(ρ μ) = μ.withDensity (fiberSum S (approxLimit μ f) (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|))`.
When `f̃` is injective on `S`, this density equals `ρ(x) / |det ∇̃f(x)|` at `y = f̃(x)` (`x ∈ S`)
and `0` outside `f̃(S)` (by `fiberSum_apply_of_injOn` and `fiberSum_eq_zero_of_notMem_image`). -/
theorem map_withDensity_eq_withDensity_fiberSum_approxLimit
    (hf : AEMeasurable f μ) (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0) :
    (μ.withDensity ρ).map f =
        μ.withDensity (fiberSum S (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|)) ∧
      ((μ.withDensity ρ).map f).rnDeriv μ =ᵐ[μ]
        fiberSum S (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  have hL := hasApproxFDerivAt_approxLimit_on_S μ hf hSm hS
  have ⟨hL_aem, harea⟩ := aemeasurable_and_lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip hL
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(approxFDeriv μ f x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable hL_aem
  have hφ_ae : f =ᵐ[μ] approxLimit μ f := (approxLimit_ae_eq_of_aemeasurable hf).symm
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(approxFDeriv μ f x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  have hres := map_withDensity_eq_withDensity_fiberSum_of_area μ hf hφ_ae hSm hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) harea hpos'
  exact ⟨hres.1, hres.2.1⟩

/-- **AGS `(5.5.3)` (approximately differentiable maps, `[0, ∞]`-domain)**:
under `InjOn (approxLimit μ f) S` and `|det ∇̃f| > 0` for `ρ μ`-a.e. point, for every Borel
`F : ℝ≥0∞ → ℝ≥0∞` with `F 0 = 0`,
`∫⁻ y, F ((f#(ρ μ)).rnDeriv μ y) ∂μ = ∫⁻ x, F (ρ x / |det ∇̃f x|) * |det ∇̃f x| ∂μ`. -/
theorem lintegral_comp_rnDeriv_map_withDensity_approxLimit
    (hf : AEMeasurable f μ) (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    (hinj : InjOn (approxLimit μ f) S)
    (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0)
    {F : ℝ≥0∞ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F (((μ.withDensity ρ).map f).rnDeriv μ y) ∂μ =
      ∫⁻ x, F (ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) *
        ENNReal.ofReal |(approxFDeriv μ f x).det| ∂μ := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  have hL := hasApproxFDerivAt_approxLimit_on_S μ hf hSm hS
  have ⟨hL_aem, harea⟩ := aemeasurable_and_lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip hL
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(approxFDeriv μ f x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable hL_aem
  have hφ_ae : f =ᵐ[μ] approxLimit μ f := (approxLimit_ae_eq_of_aemeasurable hf).symm
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(approxFDeriv μ f x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  exact lintegral_comp_rnDeriv_map_withDensity_of_area μ hf hφ_ae hSm hinj hρ hsupp
    hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) harea hpos' hFm hF0

/-- **AGS `(5.5.3)` (approximately differentiable maps, real-domain `F : ℝ → ℝ≥0∞`)**. -/
theorem lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit
    (hf : AEMeasurable f μ) (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    (hinj : InjOn (approxLimit μ f) S)
    (hρ : AEMeasurable ρ μ) (hρ_fin : ∀ᵐ x ∂μ, ρ x ≠ ∞) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0)
    {F : ℝ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F ((((μ.withDensity ρ).map f).rnDeriv μ y).toReal) ∂μ =
      ∫⁻ x, F ((ρ x).toReal / |(approxFDeriv μ f x).det|) *
        ENNReal.ofReal |(approxFDeriv μ f x).det| ∂μ := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  have hL := hasApproxFDerivAt_approxLimit_on_S μ hf hSm hS
  have ⟨hL_aem, harea⟩ := aemeasurable_and_lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip hL
  have hJ_aem : AEMeasurable (fun x => ENNReal.ofReal |(approxFDeriv μ f x).det|) (μ.restrict S) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ContinuousLinearMap.continuous_det.measurable)).comp_aemeasurable hL_aem
  have hφ_ae : f =ᵐ[μ] approxLimit μ f := (approxLimit_ae_eq_of_aemeasurable hf).symm
  have hpos' : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → ENNReal.ofReal |(approxFDeriv μ f x).det| ≠ 0 :=
    hpos.mono fun x hx hρx => by simp [ENNReal.ofReal_eq_zero, abs_nonpos_iff, hx hρx]
  have hres := lintegral_comp_toReal_rnDeriv_map_withDensity_of_area μ hf hφ_ae hSm hinj
    hρ hρ_fin hsupp hJ_aem (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top) harea hpos' hFm hF0
  refine hres.trans (lintegral_congr fun x => ?_)
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]

end ApproxDifferentiableMaps

end PushForwardDensity

end GradientFlows
