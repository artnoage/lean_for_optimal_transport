module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib
public import GradientFlows.Ch5.ApproxDiff

/-!
# AGS (5.5.1)–(5.5.2): the area formula with multiplicity

Formalises `AGS-5.5.2` (pp. 128–129). For `E` a finite-dimensional real normed space with an
additive Haar measure `μ`, and `h : E → [0, ∞]` Borel:

* (5.5.1) `lintegral_fiberSum`: if `f` is differentiable within a Borel set `s`, then
  `∫_s h |det f'| dx = ∫ Σ_{x ∈ s ∩ f⁻¹(y)} h(x) dy`.
* (5.5.2) `lintegral_fiberSum_approxLimit`: if `S` is a Borel set of points of approximate
  differentiability of a Borel `f`, and `S = ⋃ Tₙ` with `Tₙ` Borel and the approximate limit `f̃`
  Lipschitz on each `Tₙ`, then `∫_S h |det ∇̃f| dx = ∫ Σ_{x ∈ S ∩ f̃⁻¹(y)} h(x) dy`.

The book takes `S = Σ_f`, the set of all points of approximate differentiability, which is Borel,
and obtains the Lipschitz pieces from Federer, *Geometric Measure Theory*, 3.1.8. Here the pieces
are a hypothesis (`hlip`), and `S` is any Borel union of such pieces; with Federer's theorem
`S = Σ_f` is allowed. The general form `lintegral_fiberSum_of_lipschitzOnWith` only asks that
`L x` be the approximate differential of `φ` at a.e. `x ∈ S`.

The proof of (5.5.1) splits `s`, up to a null set, into the set where `det f' = 0` (null image) and
countably many Borel pieces where `f` approximates an invertible linear map, so is injective
(Mathlib's `exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`); on each piece Mathlib's
injective change of variables applies. For (5.5.2), on each Lipschitz piece a Lipschitz extension
is differentiable a.e. (Rademacher), and by locality its derivative is the approximate
differential at density points.

## Main definitions
* `GradientFlows.fiberSum A f h y` — the multiplicity sum `Σ_{x ∈ A ∩ f⁻¹(y)} h(x)`.

## Main theorems
* `GradientFlows.lintegral_fiberSum_of_injOn` — the injective case.
* `GradientFlows.lintegral_fiberSum` — (5.5.1).
* `GradientFlows.aemeasurable_fiberSum` — the multiplicity function is a.e.-measurable.
* `GradientFlows.addHaar_image_eq_zero_of_lipschitzOnWith` — Lipschitz images of null sets.
* `GradientFlows.lintegral_fiberSum_of_lipschitzOnWith`,
  `GradientFlows.lintegral_fiberSum_approxLimit` — (5.5.2).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace GradientFlows

section AreaFormula

variable {E : Type*}

/-- The multiplicity sum `Σ_{x ∈ A ∩ f⁻¹(y)} h(x)` of (5.5.1). -/
noncomputable def fiberSum (A : Set E) (f : E → E) (h : E → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  ∑' x, (A ∩ f ⁻¹' {y}).indicator h x

/-- `fiberSum` is the sum over the fiber, as a subtype. -/
theorem fiberSum_eq_tsum_subtype (A : Set E) (f : E → E) (h : E → ℝ≥0∞) (y : E) :
    fiberSum A f h y = ∑' x : ↥(A ∩ f ⁻¹' {y}), h x :=
  (tsum_subtype _ h).symm

/-- The multiplicity sum vanishes off the image. -/
theorem fiberSum_eq_zero_of_notMem_image {A : Set E} {f : E → E} (h : E → ℝ≥0∞) {y : E}
    (hy : y ∉ f '' A) : fiberSum A f h y = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun x ↦ indicator_of_notMem (fun hx ↦ hy ⟨x, hx.1, hx.2⟩) _

/-- Additivity of the multiplicity sum over disjoint sets. -/
theorem fiberSum_union {A B : Set E} (hAB : Disjoint A B) (f : E → E) (h : E → ℝ≥0∞) (y : E) :
    fiberSum (A ∪ B) f h y = fiberSum A f h y + fiberSum B f h y := by
  rw [fiberSum, fiberSum, fiberSum, ← ENNReal.tsum_add, union_inter_distrib_right]
  congr 1
  funext x
  exact congrFun (indicator_union_of_disjoint (hAB.mono inter_subset_left inter_subset_left) h) x

/-- Countable additivity of the multiplicity sum over disjoint sets. -/
theorem fiberSum_iUnion {A : ℕ → Set E} (hA : Pairwise (Function.onFun Disjoint A)) (f : E → E)
    (h : E → ℝ≥0∞) (y : E) : fiberSum (⋃ n, A n) f h y = ∑' n, fiberSum (A n) f h y := by
  rw [fiberSum, iUnion_inter]
  simp only [fiberSum]
  rw [ENNReal.tsum_comm]
  congr 1
  funext x
  by_cases hx : ∃ m, x ∈ A m ∩ f ⁻¹' {y}
  · obtain ⟨m, hm⟩ := hx
    rw [indicator_of_mem (mem_iUnion.2 ⟨m, hm⟩), tsum_eq_single m, indicator_of_mem hm]
    intro n hn
    exact indicator_of_notMem (fun hxn ↦ (hA hn).le_bot ⟨hxn.1, hm.1⟩) _
  · push Not at hx
    rw [indicator_of_notMem (fun h' ↦ by obtain ⟨m, hm⟩ := mem_iUnion.1 h'; exact hx m hm)]
    exact (ENNReal.tsum_eq_zero.2 fun n ↦ indicator_of_notMem (hx n) _).symm

/-- On an injectivity set the fiber over `f x` is `{x}`. -/
theorem fiberSum_apply_of_injOn {A : Set E} {f : E → E} (hinj : InjOn f A) (h : E → ℝ≥0∞)
    {x : E} (hx : x ∈ A) : fiberSum A f h (f x) = h x := by
  rw [fiberSum, tsum_eq_single x, indicator_of_mem (show x ∈ A ∩ f ⁻¹' {f x} from ⟨hx, rfl⟩)]
  intro x' hx'
  exact indicator_of_notMem (fun h' ↦ hx' (hinj h'.1 hx h'.2)) _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- If `f(N)` is null, the multiplicity sum over `N` vanishes a.e. -/
theorem ae_fiberSum_eq_zero {N : Set E} {f : E → E} (hN : μ (f '' N) = 0) (h : E → ℝ≥0∞) :
    ∀ᵐ y ∂μ, fiberSum N f h y = 0 := by
  refine measure_mono_null (fun y hy ↦ ?_) hN
  by_contra hy'
  exact hy (fiberSum_eq_zero_of_notMem_image h hy')

/-- On an injective differentiable piece the multiplicity sum is measurable. -/
theorem measurable_fiberSum {A : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hA : MeasurableSet A)
    (hf' : ∀ x ∈ A, HasFDerivWithinAt f (f' x) A x) (hinj : InjOn f A) {h : E → ℝ≥0∞}
    (hh : Measurable h) : Measurable (fiberSum A f h) := by
  have he := measurableEmbedding_of_fderivWithin hA hf' hinj
  have : fiberSum A f h = Function.extend (A.domRestrict f) (fun x : A ↦ h x) 0 := by
    funext y
    by_cases hy : ∃ x : A, A.domRestrict f x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [he.injective.extend_apply]
      exact fiberSum_apply_of_injOn hinj h x.2
    · rw [Function.extend_apply' _ _ _ hy]
      refine fiberSum_eq_zero_of_notMem_image h fun ⟨x, hx, hxy⟩ ↦ hy ⟨⟨x, hx⟩, hxy⟩
  rw [this]
  exact he.measurable_extend (hh.comp measurable_subtype_coe) measurable_const

/-- The area formula on a piece where `f` is injective (no measurability of `h` needed). -/
theorem lintegral_fiberSum_of_injOn {A : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hA : MeasurableSet A) (hf' : ∀ x ∈ A, HasFDerivWithinAt f (f' x) A x) (hinj : InjOn f A)
    (h : E → ℝ≥0∞) :
    ∫⁻ y, fiberSum A f h y ∂μ = ∫⁻ x in A, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  have himg := measurable_image_of_fderivWithin hA hf' hinj
  rw [← lintegral_add_compl _ himg]
  have hzero : ∫⁻ y in (f '' A)ᶜ, fiberSum A f h y ∂μ = 0 := by
    rw [setLIntegral_congr_fun himg.compl (g := fun _ ↦ 0)
      fun y hy ↦ fiberSum_eq_zero_of_notMem_image h hy, lintegral_zero]
  rw [hzero, add_zero, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hf' hinj]
  exact setLIntegral_congr_fun hA fun x hx ↦ by rw [fiberSum_apply_of_injOn hinj h hx]

/-- A differentiable map on a measurable set splits, up to sets with null image and integrand
zero, into countably many measurable pieces on which it is injective. -/
theorem exists_injOn_pieces {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (h : E → ℝ≥0∞) :
    ∃ P : ℕ → Set E, (∀ n, MeasurableSet (P n)) ∧ (∀ n, P n ⊆ s) ∧ (∀ n, InjOn f (P n)) ∧
      (fiberSum s f h =ᵐ[μ] fun y ↦ ∑' n, fiberSum (P n) f h y) ∧
      ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ =
        ∑' n, ∫⁻ x in P n, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  classical
  -- a measurable version `g'` of the derivative, equal to `f'` off a measurable null set `Z`
  have hae := aemeasurable_fderivWithin μ hs hf'
  set g' := hae.mk f'
  have hg' : Measurable g' := hae.measurable_mk
  have hev : ∀ᵐ x ∂μ, x ∈ s → f' x = g' x := (ae_restrict_iff' hs).1 hae.ae_eq_mk
  set T := {x | ¬(x ∈ s → f' x = g' x)}
  have hT : μ T = 0 := ae_iff.1 hev
  set Z := toMeasurable μ T
  have hZm : MeasurableSet Z := measurableSet_toMeasurable μ T
  have hZ0 : μ Z = 0 := by rw [measure_toMeasurable]; exact hT
  have hfg : ∀ x ∈ s \ Z, f' x = g' x := fun x hx ↦ by
    by_contra hne
    exact hx.2 (subset_toMeasurable μ T fun h' ↦ hne (h' hx.1))
  have hdet : Measurable fun x ↦ (g' x).det :=
    ContinuousLinearMap.continuous_det.measurable.comp hg'
  set N := s ∩ Z
  set s₀ := (s \ Z) ∩ {x | (g' x).det = 0}
  set s₁ := (s \ Z) ∩ {x | (g' x).det ≠ 0}
  have hs₀m : MeasurableSet s₀ := (hs.diff hZm).inter (hdet (measurableSet_singleton 0))
  have hs₁m : MeasurableSet s₁ := (hs.diff hZm).inter (hdet (measurableSet_singleton 0)).compl
  have hsplit : s = N ∪ (s₀ ∪ s₁) := by
    ext x
    by_cases hx : x ∈ Z <;> by_cases hd : (g' x).det = 0 <;> simp [N, s₀, s₁, hx, hd]
  have hd1 : Disjoint N (s₀ ∪ s₁) := by
    rw [Set.disjoint_left]; rintro x ⟨-, hxZ⟩ (⟨⟨-, h'⟩, -⟩ | ⟨⟨-, h'⟩, -⟩) <;> exact h' hxZ
  have hd2 : Disjoint s₀ s₁ := by
    rw [Set.disjoint_left]; rintro x ⟨-, h0⟩ ⟨-, h1⟩; exact h1 h0
  have hder : ∀ t ⊆ s, ∀ x ∈ t, HasFDerivWithinAt f (f' x) t x := fun t ht x hx ↦
    (hf' x (ht hx)).mono ht
  have hN_sub : N ⊆ s := inter_subset_left
  have hs₀_sub : s₀ ⊆ s := fun x hx ↦ hx.1.1
  have hs₁_sub : s₁ ⊆ s := fun x hx ↦ hx.1.1
  -- null images of `N` and `s₀`
  have hNimg : μ (f '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x hx ↦ (hder N hN_sub x hx).differentiableWithinAt)
      (measure_mono_null inter_subset_right hZ0)
  have hs₀img : μ (f '' s₀) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (hder s₀ hs₀_sub)
      fun x hx ↦ by rw [hfg x hx.1]; exact hx.2
  -- the partition of `s₁` into injective pieces
  let r : (E →L[ℝ] E) → ℝ≥0 := fun A ↦
    if hA : A.det = 0 then 1
    else (‖((A.toContinuousLinearEquivOfDetNeZero hA).symm : E →L[ℝ] E)‖₊ + 1)⁻¹
  have rpos : ∀ A, r A ≠ 0 := fun A ↦ by
    simp only [r]; split_ifs <;> simp
  obtain ⟨t, A, htd, htm, hcov, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s₁ f' (hder s₁ hs₁_sub) r rpos
  set P : ℕ → Set E := fun n ↦ s₁ ∩ t n
  have hPm : ∀ n, MeasurableSet (P n) := fun n ↦ hs₁m.inter (htm n)
  have hPd : Pairwise (Function.onFun Disjoint P) := fun m n hmn ↦
    (htd hmn).mono inter_subset_right inter_subset_right
  have hPU : (⋃ n, P n) = s₁ := by
    rw [← inter_iUnion]; exact inter_eq_left.2 hcov
  have hPsub : ∀ n, P n ⊆ s := fun n ↦ inter_subset_left.trans hs₁_sub
  have hPinj : ∀ n, InjOn f (P n) := by
    intro n
    rcases s₁.eq_empty_or_nonempty with he | hne
    · intro x hx; simp [P, he] at hx
    obtain ⟨y, hy, hAy⟩ := hA hne n
    have hdA : (A n).det ≠ 0 := by rw [hAy, hfg y hy.1]; exact hy.2
    set B := (A n).toContinuousLinearEquivOfDetNeZero hdA
    have hB : ApproximatesLinearOn f (B : E →L[ℝ] E) (P n) (r (A n)) := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact happ n
    refine hB.injOn ?_
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    right
    have hr : r (A n) = (‖(B.symm : E →L[ℝ] E)‖₊ + 1)⁻¹ := by simp [r, hdA, B]
    rw [hr]
    have hpos : 0 < ‖(B.symm : E →L[ℝ] E)‖₊ := by
      rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact hv (by simpa using congrArg (fun L : E →L[ℝ] E ↦ L (B v)) h0)
    exact inv_strictAnti₀ hpos (lt_add_one _)
  refine ⟨P, hPm, hPsub, hPinj, ?_, ?_⟩
  · filter_upwards [ae_fiberSum_eq_zero μ hNimg h, ae_fiberSum_eq_zero μ hs₀img h] with y h1 h2
    conv_lhs => rw [hsplit]
    rw [fiberSum_union hd1, fiberSum_union hd2, h1, h2, zero_add, zero_add, ← hPU,
      fiberSum_iUnion hPd]
  rw [← lintegral_iUnion hPm hPd, hPU]
  conv_lhs => rw [hsplit]
  rw [lintegral_union (hs₀m.union hs₁m) hd1, lintegral_union hs₁m hd2,
    setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hZ0),
    setLIntegral_congr_fun hs₀m (g := fun _ ↦ 0) fun x hx ↦ by
      simp only [hfg x hx.1, show (g' x).det = 0 from hx.2, abs_zero, ENNReal.ofReal_zero,
        zero_mul],
    lintegral_zero, zero_add, zero_add]

/-- **Area formula (5.5.1) with multiplicity**: if `f` is differentiable within a measurable set
`s` (with derivative `f'`), then for every `h ≥ 0`
`∫_s h |det f'| dx = ∫ Σ_{x ∈ s ∩ f⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hs : MeasurableSet s)
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum s f h y ∂μ = ∫⁻ x in s, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  obtain ⟨P, hPm, hPsub, hPinj, hae, hint⟩ := exists_injOn_pieces μ hs hf' h
  have hder : ∀ n, ∀ x ∈ P n, HasFDerivWithinAt f (f' x) (P n) x := fun n x hx ↦
    (hf' x (hPsub n hx)).mono (hPsub n)
  rw [lintegral_congr_ae hae, hint, lintegral_tsum fun n ↦
    (measurable_fiberSum (hPm n) (hder n) (hPinj n) hh).aemeasurable]
  exact tsum_congr fun n ↦ lintegral_fiberSum_of_injOn μ (hPm n) (hder n) (hPinj n) h

/-- The multiplicity function `y ↦ Σ_{x ∈ s ∩ f⁻¹(y)} h(x)` is a.e.-measurable. -/
theorem aemeasurable_fiberSum {s : Set E} {f : E → E} {f' : E → E →L[ℝ] E}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {h : E → ℝ≥0∞}
    (hh : Measurable h) : AEMeasurable (fiberSum s f h) μ := by
  obtain ⟨P, hPm, hPsub, hPinj, hae, -⟩ := exists_injOn_pieces μ hs hf' h
  exact (Measurable.tsum fun n ↦ measurable_fiberSum (hPm n)
    (fun x hx ↦ (hf' x (hPsub n hx)).mono (hPsub n)) (hPinj n) hh).aemeasurable.congr hae.symm

/-- A Lipschitz map sends Haar-null sets to Haar-null sets. -/
theorem addHaar_image_eq_zero_of_lipschitzOnWith {N : Set E} {φ : E → E} {K : ℝ≥0}
    (hφ : LipschitzOnWith K φ N) (hN : μ N = 0) : μ (φ '' N) = 0 := by
  have h1 : μH[Module.finrank ℝ E] N = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (μH[Module.finrank ℝ E]) μ hN
  have h2 : μH[Module.finrank ℝ E] (φ '' N) = 0 := by
    refine le_antisymm ((hφ.hausdorffMeasure_image_le (Nat.cast_nonneg _)).trans ?_) bot_le
    rw [h1, mul_zero]
  exact Measure.absolutelyContinuous_isAddHaarMeasure μ (μH[Module.finrank ℝ E]) h2

/-- **Area formula for countably Lipschitz maps**: if `S = ⋃ Tₙ` with `Tₙ` Borel, `φ` Lipschitz
on each `Tₙ`, and `L x` is the approximate differential of `φ` at a.e. `x ∈ S`, then
`∫_S h |det L| dx = ∫ Σ_{x ∈ S ∩ φ⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum_of_lipschitzOnWith {S : Set E} {φ : E → E} {L : E → E →L[ℝ] E}
    {T : ℕ → Set E} (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K φ (T n))
    (hL : ∀ᵐ x ∂μ.restrict S, HasApproxFDerivAt μ φ (φ x) (L x) x)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ x in S, ENNReal.ofReal |(L x).det| * h x ∂μ := by
  classical
  set D := disjointed T
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hT
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed T
  have hDU : (⋃ n, D n) = S := by rw [iUnion_disjointed, hST]
  have hDS : ∀ n, D n ⊆ S := fun n ↦ hDU ▸ subset_iUnion D n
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
    · refine measure_mono_null (fun x hx ↦ ?_) ((measure_toMeasurable B).trans hB)
      by_contra hz
      exact hx.2 ⟨hx.1, hz⟩
    · intro x hx
      have hxD : x ∈ D n := hx.1
      have hxg : DifferentiableAt ℝ g x ∧ HasDensity μ (D n)ᶜ x 0 ∧
          HasApproxFDerivAt μ φ (φ x) (L x) x := by
        by_contra hc
        exact hx.2 (subset_toMeasurable μ B fun h' ↦ hc (h' hxD))
      obtain ⟨hgd, hdn, hap⟩ := hxg
      have hap2 : HasApproxFDerivAt μ φ (φ x) (fderiv ℝ g x) x :=
        ⟨g, hgd.hasFDerivAt, (hφg hxD).symm,
          hasDensity_zero_mono (fun y hy hyD ↦ hy (hφg hyD)) hdn⟩
      rw [hap.unique hap2]
      exact hgd.hasFDerivAt.hasFDerivWithinAt.congr (fun y hy ↦ hφg hy.1) (hφg hxD)
  choose A hAD hAm hA0 hK hAder using key
  have hfib : ∀ n, fiberSum (D n) φ h =ᵐ[μ] fiberSum (A n) φ h := by
    intro n
    obtain ⟨K, hKn⟩ := hK n
    filter_upwards [ae_fiberSum_eq_zero μ
      (addHaar_image_eq_zero_of_lipschitzOnWith μ (hKn.mono sdiff_subset) (hA0 n)) h] with y hy
    have hsplit : D n = A n ∪ (D n \ A n) := (union_sdiff_cancel (hAD n)).symm
    rw [hsplit, fiberSum_union disjoint_sdiff_right, hy, add_zero]
  have hAD' : ∀ n, A n =ᵐ[μ] D n := fun n ↦
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (hAD n), measure_empty], hA0 n⟩
  calc ∫⁻ y, fiberSum S φ h y ∂μ = ∫⁻ y, ∑' n, fiberSum (D n) φ h y ∂μ := by
        congr 1; funext y; rw [← hDU, fiberSum_iUnion hDd]
    _ = ∑' n, ∫⁻ y, fiberSum (D n) φ h y ∂μ := lintegral_tsum fun n ↦
        (aemeasurable_fiberSum μ (hAm n) (hAder n) hh).congr (hfib n).symm
    _ = ∑' n, ∫⁻ y, fiberSum (A n) φ h y ∂μ := tsum_congr fun n ↦ lintegral_congr_ae (hfib n)
    _ = ∑' n, ∫⁻ x in A n, ENNReal.ofReal |(L x).det| * h x ∂μ :=
        tsum_congr fun n ↦ lintegral_fiberSum μ (hAm n) (hAder n) hh
    _ = ∑' n, ∫⁻ x in D n, ENNReal.ofReal |(L x).det| * h x ∂μ :=
        tsum_congr fun n ↦ setLIntegral_congr (hAD' n)
    _ = ∫⁻ x in S, ENNReal.ofReal |(L x).det| * h x ∂μ := by
        rw [← lintegral_iUnion hDm hDd, hDU]

/-- **Area formula (5.5.2)**: let `f` be Borel, `S` a Borel set of points of approximate
differentiability of `f`, and `S = ⋃ Tₙ` with `Tₙ` Borel and the approximate limit `f̃`
Lipschitz on each `Tₙ` (as provided by Federer 3.1.8 for `S = Σ_f`). Then
`∫_S h |det ∇̃f| dx = ∫ Σ_{x ∈ S ∩ f̃⁻¹(y)} h(x) dy` for every Borel `h ≥ 0`. -/
theorem lintegral_fiberSum_approxLimit {f : E → E} (hf : AEMeasurable f μ) {S : Set E}
    {T : ℕ → Set E} (hT : ∀ n, MeasurableSet (T n)) (hST : S = ⋃ n, T n)
    (hlip : ∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n))
    (hS : ∀ x ∈ S, ApproxDifferentiableAt μ f x) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, fiberSum S (approxLimit μ f) h y ∂μ =
      ∫⁻ x in S, ENNReal.ofReal |(approxFDeriv μ f x).det| * h x ∂μ := by
  have hSm : MeasurableSet S := hST ▸ MeasurableSet.iUnion hT
  have hnull : μ {y | approxLimit μ f y ≠ f y} = 0 := approxLimit_ae_eq_of_aemeasurable hf
  refine lintegral_fiberSum_of_lipschitzOnWith μ hT hST hlip
    (ae_restrict_of_forall_mem hSm fun x hx ↦ ?_) hh
  obtain ⟨z, L, hz⟩ := hS x hx
  rw [hz.approxFDeriv_eq, hz.hasApproxLimitAt.approxLimit_eq]
  obtain ⟨g, hg, hgx, hd⟩ := hz
  refine ⟨g, hg, hgx, hasDensity_zero_mono (fun y hy ↦ ?_)
    (hasDensity_zero_union hd (hasDensity_zero_of_measure_zero hnull))⟩
  by_cases hfy : f y = g y
  · exact Or.inr fun h' ↦ hy (h'.symm ▸ hfy ▸ rfl)
  · exact Or.inl hfy

end AreaFormula

end GradientFlows
