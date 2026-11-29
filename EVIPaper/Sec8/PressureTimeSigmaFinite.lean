module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.PressureTimeMeasurability
import EVIPaper.Found.R.SubdomainEnergy
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic

/-! Joint densities with a sigma-finite reference and strong measurability of spatial pressure
slices. Proofs by antigravity. Canonical integration and the separability proof by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal

section SigmaFiniteJointDensity

variable {T X : Type*}

/-- For any finite measure `μ` and sigma-finite `ref`, the Radon–Nikodym derivative against
`ref.restrict s` agrees with `μ.rnDeriv ref` `(ref.restrict s)`-almost everywhere. -/
private theorem rnDeriv_restrict_right_ae [MeasurableSpace X] {μ ref : Measure X}
    [IsFiniteMeasure μ] [SigmaFinite ref] {s : Set X} (hs : MeasurableSet s) :
    μ.rnDeriv (ref.restrict s) =ᵐ[ref.restrict s] μ.rnDeriv ref := by
  have h1 : μ = μ.restrict sᶜ + μ.restrict s := by
    rw [add_comm]
    exact (Measure.restrict_add_restrict_compl hs).symm
  have h2 : μ.restrict s = (μ.singularPart ref).restrict s +
      (ref.restrict s).withDensity (μ.rnDeriv ref) :=
    calc μ.restrict s
        = (μ.singularPart ref + ref.withDensity (μ.rnDeriv ref)).restrict s :=
            congrArg (fun ν : Measure X ↦ ν.restrict s) (Measure.haveLebesgueDecomposition_add μ ref)
      _ = (μ.singularPart ref).restrict s + (ref.restrict s).withDensity (μ.rnDeriv ref) := by
            rw [Measure.restrict_add, restrict_withDensity hs]
  have hdecomp : μ = (μ.restrict sᶜ + (μ.singularPart ref).restrict s) +
      (ref.restrict s).withDensity (μ.rnDeriv ref) :=
    calc μ = μ.restrict sᶜ + μ.restrict s := h1
      _ = μ.restrict sᶜ + ((μ.singularPart ref).restrict s +
            (ref.restrict s).withDensity (μ.rnDeriv ref)) := by rw [h2]
      _ = (μ.restrict sᶜ + (μ.singularPart ref).restrict s) +
            (ref.restrict s).withDensity (μ.rnDeriv ref) := (add_assoc _ _ _).symm
  have hsing1 : μ.restrict sᶜ ⟂ₘ ref.restrict s :=
    ⟨s, hs, by simp [Measure.restrict_apply hs], by simp [Measure.restrict_apply hs.compl]⟩
  have hsing2 : (μ.singularPart ref).restrict s ⟂ₘ ref.restrict s :=
    (Measure.mutuallySingular_singularPart μ ref).mono Measure.restrict_le_self
      Measure.restrict_le_self
  have hsing : μ.restrict sᶜ + (μ.singularPart ref).restrict s ⟂ₘ ref.restrict s :=
    hsing1.add_left hsing2
  exact (Measure.eq_rnDeriv (Measure.measurable_rnDeriv μ ref) hsing hdecomp).symm

/-- Index of the unique disjoint spanning set containing `x` for the reference measure. -/
noncomputable def sigmaFiniteSpanningIdx [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] (x : X) : ℕ := by
  classical
  have hcov : ⋃ n, disjointed (spanningSets ref) n = univ :=
    iUnion_disjointed.trans (iUnion_spanningSets ref)
  exact Nat.find (mem_iUnion.mp (hcov.symm ▸ mem_univ x))

private theorem sigmaFiniteSpanningIdx_eq_iff [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] (x : X) (n : ℕ) :
    sigmaFiniteSpanningIdx ref x = n ↔ x ∈ disjointed (spanningSets ref) n := by
  classical
  have hcov : ⋃ k, disjointed (spanningSets ref) k = univ :=
    iUnion_disjointed.trans (iUnion_spanningSets ref)
  have hspec : x ∈ disjointed (spanningSets ref) (sigmaFiniteSpanningIdx ref x) :=
    Nat.find_spec (mem_iUnion.mp (hcov.symm ▸ mem_univ x))
  have hdisj := disjoint_disjointed (spanningSets ref)
  constructor
  · rintro rfl; exact hspec
  · intro hxn
    by_contra hne
    exact (hdisj hne).le_bot ⟨hspec, hxn⟩

/-- Jointly measurable nonnegative Radon–Nikodym density of a continuous `SHKMeasure` curve `u`
against an arbitrary `[SigmaFinite ref]`, obtained by patching `shkCurveJointDensity` across the
disjoint finite-measure spanning partition `disjointed (spanningSets ref)`. -/
noncomputable def shkCurveJointDensitySigmaFinite
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [SigmaFinite ref]
    (u : T → SHKMeasure X) (hu : Continuous u) (t : T) (x : X) : ℝ :=
  shkCurveJointDensity (ref.restrict (disjointed (spanningSets ref) (sigmaFiniteSpanningIdx ref x)))
    u hu t x

theorem shkCurveJointDensitySigmaFinite_measurable
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [SigmaFinite ref]
    (u : T → SHKMeasure X) (hu : Continuous u) :
    Measurable (Function.uncurry (shkCurveJointDensitySigmaFinite ref u hu)) := by
  have hs_meas : ∀ n, MeasurableSet (disjointed (spanningSets ref) n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets ref)
  have hidx_meas : Measurable (sigmaFiniteSpanningIdx ref) := by
    intro U _
    have heq : sigmaFiniteSpanningIdx ref ⁻¹' U = ⋃ n ∈ U, disjointed (spanningSets ref) n := by
      ext y
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro h
        exact ⟨sigmaFiniteSpanningIdx ref y, h,
          (sigmaFiniteSpanningIdx_eq_iff ref y (sigmaFiniteSpanningIdx ref y)).mp rfl⟩
      · rintro ⟨n, hnU, hyn⟩
        rwa [(sigmaFiniteSpanningIdx_eq_iff ref y n).mpr hyn]
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable U) fun n _ ↦ hs_meas n
  let G : ℕ × (T × X) → ℝ := fun p ↦
    shkCurveJointDensity (ref.restrict (disjointed (spanningSets ref) p.1)) u hu p.2.1 p.2.2
  have hG_meas : Measurable G :=
    measurable_from_prod_countable_right fun n ↦
      shkCurveJointDensity_measurable (ref.restrict (disjointed (spanningSets ref) n)) u hu
  have hcomp : Function.uncurry (shkCurveJointDensitySigmaFinite ref u hu) =
      G ∘ fun p : T × X ↦ (sigmaFiniteSpanningIdx ref p.2, p) := by
    funext ⟨t, x⟩
    rfl
  rw [hcomp]
  exact hG_meas.comp ((hidx_meas.comp measurable_snd).prodMk measurable_id)

theorem shkCurveJointDensitySigmaFinite_nonneg
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [SigmaFinite ref]
    (u : T → SHKMeasure X) (hu : Continuous u) (t : T) (x : X) :
    0 ≤ shkCurveJointDensitySigmaFinite ref u hu t x :=
  ENNReal.toReal_nonneg

theorem shkCurveJointDensitySigmaFinite_ae_eq
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [SigmaFinite ref]
    (u : T → SHKMeasure X) (hu : Continuous u) (t : T) :
    ∀ᵐ x ∂ref, shkCurveJointDensitySigmaFinite ref u hu t x =
      measureDensity (u t).toHKMeasure ref x := by
  let s : ℕ → Set X := disjointed (spanningSets ref)
  have hs_meas : ∀ n, MeasurableSet (s n) := MeasurableSet.disjointed (measurableSet_spanningSets ref)
  have hcov : ⋃ n, s n = univ := iUnion_disjointed.trans (iUnion_spanningSets ref)
  let E : Set X := {x | shkCurveJointDensitySigmaFinite ref u hu t x ≠
    measureDensity (u t).toHKMeasure ref x}
  rw [ae_iff]
  change ref E = 0
  have hE_eq : E = ⋃ n, E ∩ s n := by
    rw [← inter_iUnion, hcov, inter_univ]
  rw [hE_eq]
  refine measure_iUnion_null fun n ↦ ?_
  have hfin_n : ref (s n) < ⊤ :=
    (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ref n)
  let _ : IsFiniteMeasure (ref.restrict (s n)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_n⟩
  have hslice_ae : ∀ᵐ x ∂(ref.restrict (s n)),
      shkCurveJointDensitySigmaFinite ref u hu t x = measureDensity (u t).toHKMeasure ref x := by
    have h1 := shkCurveJointDensity_ae_eq (ref.restrict (s n)) u hu t
    have h2 := rnDeriv_restrict_right_ae (μ := (u t).toHKMeasure.toFiniteMeasure.toMeasure)
      (ref := ref) (hs_meas n)
    filter_upwards [ae_restrict_mem (hs_meas n), h1, h2] with x hxn hx1 hx2
    have hidx_eq : sigmaFiniteSpanningIdx ref x = n := (sigmaFiniteSpanningIdx_eq_iff ref x n).mpr hxn
    change shkCurveJointDensity (ref.restrict (s (sigmaFiniteSpanningIdx ref x))) u hu t x =
      measureDensity (u t).toHKMeasure ref x
    rw [hidx_eq, hx1]
    change (((u t).toHKMeasure.toFiniteMeasure.toMeasure).rnDeriv (ref.restrict (s n)) x).toReal =
      (((u t).toHKMeasure.toFiniteMeasure.toMeasure).rnDeriv ref x).toReal
    rw [hx2]
  have hzero : (ref.restrict (s n)) E = 0 := ae_iff.mp hslice_ae
  rw [Measure.restrict_apply' (hs_meas n)] at hzero
  exact hzero

/-- For any curve `u : ℝ → SHKMeasure X` continuous on `[0, ∞)` and any `[SigmaFinite ref]`,
there exists a jointly measurable nonnegative density `ρ : ℝ → X → ℝ` agreeing with
`measureDensity (u t).toHKMeasure ref` `ref`-a.e. at **every** `t ≥ 0`. -/
theorem shkCurveOnIci_exists_jointDensity_sigmaFinite
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [SigmaFinite ref]
    {u : ℝ → SHKMeasure X} (hu : ContinuousOn u (Ici (0 : ℝ))) :
    ∃ ρ : ℝ → X → ℝ,
      Measurable (Function.uncurry ρ) ∧
      (∀ t x, 0 ≤ ρ t x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂ref, ρ t x = measureDensity (u t).toHKMeasure ref x) ∧
      (∀ t : ℝ, ∀ᵐ x ∂ref, ρ t x = measureDensity (u (max t 0)).toHKMeasure ref x) := by
  let uPos : ℝ → SHKMeasure X := fun t ↦ u (max t 0)
  have huPos : Continuous uPos :=
    hu.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  refine ⟨shkCurveJointDensitySigmaFinite ref uPos huPos,
    shkCurveJointDensitySigmaFinite_measurable ref uPos huPos,
    shkCurveJointDensitySigmaFinite_nonneg ref uPos huPos, ?_, ?_⟩
  · intro t ht
    have h := shkCurveJointDensitySigmaFinite_ae_eq ref uPos huPos t
    simpa only [uPos, max_eq_left ht] using h
  · intro t
    exact shkCurveJointDensitySigmaFinite_ae_eq ref uPos huPos t

end SigmaFiniteJointDensity

/-! ### Separability of `Lp` on closed Euclidean subsets and sigma-finite Tonelli -/

section SigmaFiniteLpMeasurability

/-- For any closed subset `Ω` of a finite-dimensional real inner product space with restricted
additive Haar measure `ref`, any second-countable real normed space `E`, and any `1 ≤ p < ∞`,
`Lp E p ref` is separable (even when `Ω` is unbounded and `ref Ω = ∞`). -/
theorem separableSpace_Lp_closed_subset_vec {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V} [hΩ : IsClosed Ω]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) :
    SeparableSpace (Lp E p (m.comap (Subtype.val : Ω → V))) := by
  let _ : Fact (p ≠ ∞) := ⟨hp⟩
  let _ : SigmaFinite (m.comap (Subtype.val : Ω → V)) :=
    sigmaFinite_subdomainReference hΩ.measurableSet m
  infer_instance

/-- If `W : T → X → ℝ` is jointly measurable on `T × X` with `[SigmaFinite ref]` and
`[SeparableSpace (Lp ℝ 2 ref)]`, and each slice `W t` lies in `L²(ref)`, then
`t ↦ (hW_mem t).toLp (W t)` is strongly measurable as a map `T → Lp ℝ 2 ref`. -/
theorem stronglyMeasurable_toLp_of_joint_measurable_of_separable {T X : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] [SeparableSpace (Lp ℝ 2 ref)]
    {W : T → X → ℝ} (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ t : T, MemLp (W t) 2 ref) :
    StronglyMeasurable (fun t : T ↦ (hW_mem t).toLp (W t)) := by
  let _ : SecondCountableTopology (Lp ℝ 2 ref) := UniformSpace.secondCountable_of_separable _
  let _ : MeasurableSpace (Lp ℝ 2 ref) := borel (Lp ℝ 2 ref)
  let _ : BorelSpace (Lp ℝ 2 ref) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (measurable_of_measurable_edist fun y ↦ ?_)
  let y' : X → ℝ := (Lp.aestronglyMeasurable y).mk y
  have hy'_meas : Measurable y' := (Lp.aestronglyMeasurable y).stronglyMeasurable_mk.measurable
  have hy'_ae : (y : X → ℝ) =ᵐ[ref] y' := (Lp.aestronglyMeasurable y).ae_eq_mk
  have hedist_eq : ∀ t : T,
      edist ((hW_mem t).toLp (W t)) y =
        (∫⁻ x, ‖W t x - y' x‖ₑ ^ (2 : ℝ) ∂ref) ^ ((1 : ℝ) / 2) := by
    intro t
    have hdiff_ae : ((⇑((hW_mem t).toLp (W t)) - ⇑y : X → ℝ)) =ᵐ[ref] fun x ↦ W t x - y' x :=
      (hW_mem t).coeFn_toLp.sub hy'_ae
    have hdiff_meas : AEStronglyMeasurable (fun x ↦ W t x - y' x) ref :=
      ((hW_meas.comp measurable_prodMk_left).sub hy'_meas).aestronglyMeasurable
    rw [Lp.edist_def, eLpNorm_congr_ae hdiff_ae,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdiff_meas]
    simp
  simp_rw [hedist_eq]
  have hint_meas : Measurable (fun p : T × X ↦ ‖W p.1 p.2 - y' p.2‖ₑ ^ (2 : ℝ)) :=
    ((hW_meas.sub (hy'_meas.comp measurable_snd)).enorm).pow_const (2 : ℝ)
  exact (hint_meas.lintegral_prod_right').pow_const ((1 : ℝ) / 2)

/-- Any `Lp ℝ 2 ref`-valued map `P : T → Lp ℝ 2 ref` agreeing a.e. in space with a jointly
measurable `L²` family `W` for `μ`-a.e. `t` is `AEStronglyMeasurable` with respect to `μ`. -/
theorem aestronglyMeasurable_Lp_of_joint_measurable_of_separable {T X : Type*}
    [MeasurableSpace T] {μ : Measure T} [MeasurableSpace X]
    (ref : Measure X) [SigmaFinite ref] [SeparableSpace (Lp ℝ 2 ref)]
    {W : T → X → ℝ} (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ t : T, MemLp (W t) 2 ref)
    {P : T → Lp ℝ 2 ref} (hP : ∀ᵐ t ∂μ, (P t : X → ℝ) =ᵐ[ref] W t) :
    AEStronglyMeasurable P μ := by
  refine (stronglyMeasurable_toLp_of_joint_measurable_of_separable ref hW_meas hW_mem).aestronglyMeasurable.congr ?_
  filter_upwards [hP] with t ht
  rw [Lp.ext_iff]
  exact (hW_mem t).coeFn_toLp.trans ht.symm

end SigmaFiniteLpMeasurability

end EVIPaper.Sec8
