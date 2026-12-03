module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import GradientFlows.Ch5.FedererCover
public import GradientFlows.Ch5.PushForwardDensity

/-!
# Unconditional push-forward density and change-of-variables rule `(5.5.3)`

Combines Federer's covering lemma (`FedererCover.lean`) with `PushForwardDensity.lean` to remove
the countable Borel Lipschitz cover hypothesis from `AGS-5.5.3` (Lemma 5.5.3 and `(5.5.3)`, p. 130
of Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition, 2008).

For any a.e.-measurable `f : E → E` on a finite-dimensional real normed space `E` with additive
Haar measure `μ` and any nonnegative a.e.-measurable density `ρ : E → [0, ∞]`, if `f` is
approximately differentiable `ρ μ`-a.e., then:
- `f#(ρ μ) ≪ μ ↔ ∀ᵐ x ∂(μ.withDensity ρ), (approxFDeriv μ f x).det ≠ 0` (no injectivity, no cover,
  no Borel hypothesis on `Σ_f`, no `ρ ∈ L¹` needed);
- when `|det ∇̃f| > 0` `ρ μ`-a.e., `f#(ρ μ)` has density `fiberSum S f̃ (ρ / |det ∇̃f|)` for any
  null-measurable `S ⊆ Σ_f` carrying `ρ` (in particular `S = Σ_f`);
- when `f̃` is injective on such a null-measurable `S ⊆ Σ_f`, the integral formula `(5.5.3)` holds
  for every Borel `F : [0, ∞] → [0, ∞]` (and `F : ℝ → [0, ∞]` when `ρ < ∞` a.e.) with `F 0 = 0`.

## Main theorems
* `GradientFlows.exists_borel_lipschitz_subset_approxLimit` — inside any null-measurable
  `S ⊆ Σ_f`, produces a Borel `S' = ⋃ Tₙ ⊆ S` with `f̃` Lipschitz on each Borel `Tₙ`,
  `μ (S \ S') = 0`, and `μ (f̃ '' (S \ S')) = 0`.
* `GradientFlows.map_withDensity_absolutelyContinuous_iff_approxLimit_of_subset`,
  `GradientFlows.map_withDensity_absolutelyContinuous_iff_ae_approxDifferentiableAt` —
  unconditional Lemma 5.5.3 (absolute continuity equivalence).
* `GradientFlows.map_withDensity_eq_withDensity_fiberSum_approxLimit_of_subset`,
  `GradientFlows.map_withDensity_eq_withDensity_fiberSum_approxDifferentiableAt` —
  unconditional Lemma 5.5.3 (explicit push-forward density formula).
* `GradientFlows.lintegral_comp_rnDeriv_map_withDensity_approxLimit_of_subset`,
  `GradientFlows.lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit_of_subset` —
  unconditional `(5.5.3)` for `[0, ∞]`-domain and real-domain Borel `F` with `F 0 = 0`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace GradientFlows

section PushForwardApprox

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Inside any null-measurable set `S` of points of approximate differentiability of an
a.e.-measurable `f : E → E`, there exists a countable family of Borel sets `Tₙ` whose union
`S' = ⋃ Tₙ ⊆ S` satisfies: `f̃` is Lipschitz on each `Tₙ`, `μ (S \ S') = 0`, and
`μ (f̃ '' (S \ S')) = 0`. -/
theorem exists_borel_lipschitz_subset_approxLimit {f : E → E} (hf : AEMeasurable f μ)
    {S : Set E} (hS : NullMeasurableSet S μ) (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x) :
    ∃ T : ℕ → Set E, (∀ n, MeasurableSet (T n)) ∧ (⋃ n, T n) ⊆ S ∧
      (∀ n, ∃ K, LipschitzOnWith K (approxLimit μ f) (T n)) ∧
      μ (S \ ⋃ n, T n) = 0 ∧
      μ (approxLimit μ f '' (S \ ⋃ n, T n)) = 0 := by
  obtain ⟨P, -, hPU, hlip⟩ := exists_monotone_lipschitzOnWith_approxLimit μ f
  choose K hK using hlip
  choose g hg hEq using fun n ↦ (hK n).extend_finite_dimension
  set G : ℕ → Set E := fun n ↦ S ∩ {x | approxLimit μ f x = g n x}
  have hG : ∀ n, NullMeasurableSet (G n) μ := fun n ↦
    hS.inter (nullMeasurableSet_eq_fun (aemeasurable_approxLimit hf) (hg n).continuous.aemeasurable)
  choose T hTG hTm hTae using fun n ↦ (hG n).exists_measurable_subset_ae_eq
  have hSsubP : S ⊆ ⋃ n, P n := fun x hx ↦ hPU.symm ▸ hSsub x hx
  have hTlip : ∀ n, ∃ K', LipschitzOnWith K' (approxLimit μ f) (T n) := by
    refine fun n ↦ ⟨lipschitzExtensionConstant E * K n, fun x hx y hy ↦ ?_⟩
    have e1 : approxLimit μ f x = g n x := (hTG n hx).2
    have e2 : approxLimit μ f y = g n y := (hTG n hy).2
    rw [e1, e2]
    exact hg n x y
  have hsub : (⋃ n, T n) ⊆ S := iUnion_subset fun n ↦ (hTG n).trans inter_subset_left
  have hdiff : μ (S \ ⋃ n, T n) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦ (ae_eq_set.1 (hTae n)).2)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hSsubP hx.1)
    exact mem_iUnion.2 ⟨n, ⟨hx.1, hEq n hn⟩, fun hT ↦ hx.2 (mem_iUnion.2 ⟨n, hT⟩)⟩
  have himg : μ (approxLimit μ f '' (S \ ⋃ n, T n)) = 0 := by
    have hcov : approxLimit μ f '' (S \ ⋃ n, T n) ⊆
        ⋃ n, approxLimit μ f '' (P n ∩ (S \ ⋃ n, T n)) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hSsubP hx.1)
      exact mem_iUnion.2 ⟨n, x, ⟨hn, hx⟩, rfl⟩
    exact measure_mono_null hcov (measure_iUnion_null fun n ↦
      addHaar_image_eq_zero_of_lipschitzOnWith μ ((hK n).mono inter_subset_left)
        (measure_mono_null inter_subset_right hdiff))
  exact ⟨T, hTm, hsub, hTlip, hdiff, himg⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- Helper: `ρ μ`-a.e. membership in `S` is equivalent to `μ ({ρ ≠ 0} \ S) = 0`. -/
private theorem measure_support_sdiff_eq_zero_of_ae_withDensity {ρ : E → ℝ≥0∞}
    (hρ : AEMeasurable ρ μ) {S : Set E} (h : ∀ᵐ x ∂(μ.withDensity ρ), x ∈ S) :
    μ ({x | ρ x ≠ 0} \ S) = 0 := by
  have h1 : ∀ᵐ x ∂μ, ρ x ≠ 0 → x ∈ S := by
    rw [withDensity_congr_ae hρ.ae_eq_mk, ae_withDensity_iff hρ.measurable_mk] at h
    filter_upwards [h, hρ.ae_eq_mk] with x hx hmk hρ0
    exact hx (hmk ▸ hρ0)
  rw [ae_iff] at h1
  exact measure_mono_null
    (show ({x | ρ x ≠ 0} \ S) ⊆ {x | ¬(ρ x ≠ 0 → x ∈ S)} from fun _ ⟨hρ0, hxS⟩ hp ↦ hxS (hp hρ0))
    h1

/-- **Lemma 5.5.3 (absolute continuity iff, unconditional on any null-measurable `S ⊆ Σ_f`)**:
for a.e.-measurable `f : E → E`, null-measurable `S ⊆ Σ_f`, and a.e.-measurable `ρ : E → [0, ∞]`
vanishing `μ`-a.e. outside `S`, `f#(ρ μ) ≪ μ ↔ ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (∇̃f x).det ≠ 0`. -/
theorem map_withDensity_absolutelyContinuous_iff_approxLimit_of_subset {f : E → E}
    (hf : AEMeasurable f μ) {S : Set E} (hS : NullMeasurableSet S μ)
    (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0) :
    (μ.withDensity ρ).map f ≪ μ ↔
      ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
  obtain ⟨T, hTm, hsub, hTlip, hdiff, -⟩ := exists_borel_lipschitz_subset_approxLimit μ hf hS hSsub
  set S' : Set E := ⋃ n, T n
  have hS'ae : S' =ᵐ[μ] S :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hdiff⟩
  have hsupp' : μ ({x | ρ x ≠ 0} \ S') = 0 :=
    measure_mono_null (fun x ⟨hρ0, hxS'⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxS'⟩
      · exact Or.inl ⟨hρ0, hxS⟩) (measure_union_null hsupp hdiff)
  rw [map_withDensity_absolutelyContinuous_iff_approxLimit μ hf hTm rfl hTlip
    (fun x hx ↦ hSsub x (hsub hx)) hρ hsupp', Measure.restrict_congr_set hS'ae]

/-- **Lemma 5.5.3 (absolute continuity iff, fully unconditional `ρ μ`-a.e. form)**:
for any a.e.-measurable `f : E → E` and `ρ : E → [0, ∞]` such that `f` is approximately
differentiable `ρ μ`-a.e., `f#(ρ μ) ≪ μ` if and only if `|det ∇̃f| > 0` `ρ μ`-a.e. -/
theorem map_withDensity_absolutelyContinuous_iff_ae_approxDifferentiableAt {f : E → E}
    (hf : AEMeasurable f μ) {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ)
    (hdiff : ∀ᵐ x ∂(μ.withDensity ρ), ApproxDifferentiableAt μ f x) :
    (μ.withDensity ρ).map f ≪ μ ↔
      ∀ᵐ x ∂(μ.withDensity ρ), (approxFDeriv μ f x).det ≠ 0 := by
  set Sf : Set E := {x | ApproxDifferentiableAt μ f x}
  have hSf : NullMeasurableSet Sf μ := nullMeasurableSet_approxDifferentiableAt hf
  have hsupp : μ ({x | ρ x ≠ 0} \ Sf) = 0 :=
    measure_support_sdiff_eq_zero_of_ae_withDensity μ hρ hdiff
  obtain ⟨T, hTm, hsub, hTlip, hrem, -⟩ :=
    exists_borel_lipschitz_subset_approxLimit μ hf hSf (fun _ hx ↦ hx)
  set S' : Set E := ⋃ n, T n
  have hsupp' : μ ({x | ρ x ≠ 0} \ S') = 0 :=
    measure_mono_null (fun x ⟨hρ0, hxS'⟩ ↦ by
      by_cases hxSf : x ∈ Sf
      · exact Or.inr ⟨hxSf, hxS'⟩
      · exact Or.inl ⟨hρ0, hxSf⟩) (measure_union_null hsupp hrem)
  exact map_withDensity_absolutelyContinuous_iff_ae_withDensity_approxLimit μ hf hTm rfl hTlip
    (fun x hx ↦ hsub hx) hρ hsupp'

/-- **Lemma 5.5.3 (explicit push-forward density formula, unconditional on null-measurable
`S ⊆ Σ_f`)**: under `∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (∇̃f x).det ≠ 0`,
`f#(ρ μ) = μ.withDensity (fiberSum S f̃ (fun x ↦ ρ x / |det ∇̃f x|))`. -/
theorem map_withDensity_eq_withDensity_fiberSum_approxLimit_of_subset {f : E → E}
    (hf : AEMeasurable f μ) {S : Set E} (hS : NullMeasurableSet S μ)
    (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x)
    {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0) :
    (μ.withDensity ρ).map f =
        μ.withDensity (fiberSum S (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|)) ∧
      ((μ.withDensity ρ).map f).rnDeriv μ =ᵐ[μ]
        fiberSum S (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) := by
  obtain ⟨T, hTm, hsub, hTlip, hdiff, himg⟩ :=
    exists_borel_lipschitz_subset_approxLimit μ hf hS hSsub
  set S' : Set E := ⋃ n, T n
  have hS'ae : S' =ᵐ[μ] S :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hdiff⟩
  have hsupp' : μ ({x | ρ x ≠ 0} \ S') = 0 :=
    measure_mono_null (fun x ⟨hρ0, hxS'⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxS'⟩
      · exact Or.inl ⟨hρ0, hxS⟩) (measure_union_null hsupp hdiff)
  have hpos' : ∀ᵐ x ∂μ.restrict S', ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
    rwa [Measure.restrict_congr_set hS'ae]
  have hres := map_withDensity_eq_withDensity_fiberSum_approxLimit μ hf hTm rfl hTlip
    (fun x hx ↦ hSsub x (hsub hx)) hρ hsupp' hpos'
  have hfib_ae : fiberSum S' (approxLimit μ f)
        (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) =ᵐ[μ]
      fiberSum S (approxLimit μ f)
        (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) := by
    filter_upwards [ae_fiberSum_eq_zero μ himg
      (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|)] with y hy
    have hsplit : S = S' ∪ (S \ S') := (union_sdiff_cancel hsub).symm
    conv_rhs => rw [hsplit]
    rw [fiberSum_union disjoint_sdiff_right, hy, add_zero]
  exact ⟨hres.1.trans (withDensity_congr_ae hfib_ae), hres.2.trans hfib_ae⟩

/-- **Lemma 5.5.3 (explicit push-forward density formula on `Σ_f`, unconditional)**:
for a.e.-measurable `f` and `ρ` with `f` approximately differentiable `ρ μ`-a.e. and
`|det ∇̃f| > 0` `ρ μ`-a.e., `f#(ρ μ) = μ.withDensity (fiberSum Σ_f f̃ (ρ / |det ∇̃f|))`. -/
theorem map_withDensity_eq_withDensity_fiberSum_approxDifferentiableAt {f : E → E}
    (hf : AEMeasurable f μ) {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ)
    (hdiff : ∀ᵐ x ∂(μ.withDensity ρ), ApproxDifferentiableAt μ f x)
    (hpos : ∀ᵐ x ∂(μ.withDensity ρ), (approxFDeriv μ f x).det ≠ 0) :
    (μ.withDensity ρ).map f =
        μ.withDensity (fiberSum {x | ApproxDifferentiableAt μ f x} (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|)) ∧
      ((μ.withDensity ρ).map f).rnDeriv μ =ᵐ[μ]
        fiberSum {x | ApproxDifferentiableAt μ f x} (approxLimit μ f)
          (fun x => ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) := by
  set Sf : Set E := {x | ApproxDifferentiableAt μ f x}
  have hSf : NullMeasurableSet Sf μ := nullMeasurableSet_approxDifferentiableAt hf
  have hsupp : μ ({x | ρ x ≠ 0} \ Sf) = 0 :=
    measure_support_sdiff_eq_zero_of_ae_withDensity μ hρ hdiff
  have hpos' : ∀ᵐ x ∂μ.restrict Sf, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
    rw [ae_restrict_iff'₀ hSf]
    have h1 : ∀ᵐ x ∂μ, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
      rw [withDensity_congr_ae hρ.ae_eq_mk, ae_withDensity_iff hρ.measurable_mk] at hpos
      filter_upwards [hpos, hρ.ae_eq_mk] with x hx hmk hρ0
      exact hx (hmk ▸ hρ0)
    filter_upwards [h1] with x hx _ hρ0
    exact hx hρ0
  exact map_withDensity_eq_withDensity_fiberSum_approxLimit_of_subset μ hf hSf
    (fun _ hx ↦ hx) hρ hsupp hpos'

/-- **AGS `(5.5.3)` (unconditional, `[0, ∞]`-domain)**:
for a.e.-measurable `f : E → E` and `ρ : E → [0, ∞]`, if `S ⊆ Σ_f` is null-measurable with
`InjOn (approxLimit μ f) S`, `ρ = 0` `μ`-a.e. outside `S`, and `|det ∇̃f| > 0` for `ρ μ`-a.e. point,
then for every Borel `F : ℝ≥0∞ → ℝ≥0∞` with `F 0 = 0`,
`∫⁻ y, F ((f#(ρ μ)).rnDeriv μ y) ∂μ = ∫⁻ x, F (ρ x / |det ∇̃f x|) * |det ∇̃f x| ∂μ`. -/
theorem lintegral_comp_rnDeriv_map_withDensity_approxLimit_of_subset {f : E → E}
    (hf : AEMeasurable f μ) {S : Set E} (hS : NullMeasurableSet S μ)
    (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x) (hinj : InjOn (approxLimit μ f) S)
    {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ) (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0)
    {F : ℝ≥0∞ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F (((μ.withDensity ρ).map f).rnDeriv μ y) ∂μ =
      ∫⁻ x, F (ρ x / ENNReal.ofReal |(approxFDeriv μ f x).det|) *
        ENNReal.ofReal |(approxFDeriv μ f x).det| ∂μ := by
  obtain ⟨T, hTm, hsub, hTlip, hdiff, -⟩ := exists_borel_lipschitz_subset_approxLimit μ hf hS hSsub
  set S' : Set E := ⋃ n, T n
  have hS'ae : S' =ᵐ[μ] S :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hdiff⟩
  have hsupp' : μ ({x | ρ x ≠ 0} \ S') = 0 :=
    measure_mono_null (fun x ⟨hρ0, hxS'⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxS'⟩
      · exact Or.inl ⟨hρ0, hxS⟩) (measure_union_null hsupp hdiff)
  have hpos' : ∀ᵐ x ∂μ.restrict S', ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
    rwa [Measure.restrict_congr_set hS'ae]
  exact lintegral_comp_rnDeriv_map_withDensity_approxLimit μ hf hTm rfl hTlip
    (fun x hx ↦ hSsub x (hsub hx)) (hinj.mono hsub) hρ hsupp' hpos' hFm hF0

/-- **AGS `(5.5.3)` (unconditional, real-domain `F : ℝ → ℝ≥0∞` with `F 0 = 0`)**:
same as `lintegral_comp_rnDeriv_map_withDensity_approxLimit_of_subset` for real-domain `F` when
`ρ x < ∞` `μ`-a.e. -/
theorem lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit_of_subset {f : E → E}
    (hf : AEMeasurable f μ) {S : Set E} (hS : NullMeasurableSet S μ)
    (hSsub : ∀ x ∈ S, ApproxDifferentiableAt μ f x) (hinj : InjOn (approxLimit μ f) S)
    {ρ : E → ℝ≥0∞} (hρ : AEMeasurable ρ μ) (hρ_fin : ∀ᵐ x ∂μ, ρ x ≠ ∞)
    (hsupp : μ ({x | ρ x ≠ 0} \ S) = 0)
    (hpos : ∀ᵐ x ∂μ.restrict S, ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0)
    {F : ℝ → ℝ≥0∞} (hFm : Measurable F) (hF0 : F 0 = 0) :
    ∫⁻ y, F ((((μ.withDensity ρ).map f).rnDeriv μ y).toReal) ∂μ =
      ∫⁻ x, F ((ρ x).toReal / |(approxFDeriv μ f x).det|) *
        ENNReal.ofReal |(approxFDeriv μ f x).det| ∂μ := by
  obtain ⟨T, hTm, hsub, hTlip, hdiff, -⟩ := exists_borel_lipschitz_subset_approxLimit μ hf hS hSsub
  set S' : Set E := ⋃ n, T n
  have hS'ae : S' =ᵐ[μ] S :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub, measure_empty], hdiff⟩
  have hsupp' : μ ({x | ρ x ≠ 0} \ S') = 0 :=
    measure_mono_null (fun x ⟨hρ0, hxS'⟩ ↦ by
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hxS, hxS'⟩
      · exact Or.inl ⟨hρ0, hxS⟩) (measure_union_null hsupp hdiff)
  have hpos' : ∀ᵐ x ∂μ.restrict S', ρ x ≠ 0 → (approxFDeriv μ f x).det ≠ 0 := by
    rwa [Measure.restrict_congr_set hS'ae]
  exact lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit μ hf hTm rfl hTlip
    (fun x hx ↦ hSsub x (hsub hx)) (hinj.mono hsub) hρ hρ_fin hsupp' hpos' hFm hF0

end PushForwardApprox

end GradientFlows
