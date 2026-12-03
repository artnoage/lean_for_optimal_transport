module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import GradientFlows.Ch6.MatrixDiagonalizable

/-!
# AGS Definitions 6.2.1 and 6.2.2: Gaussian measures, Gaussian null sets, and regular measures

This module formalises Definitions 6.2.1 and 6.2.2 and (6.2.1) of Ambrosio–Gigli–Savaré
(*Gradient Flows*, 2nd ed., 2008, p. 140), building on Mathlib's `ProbabilityTheory.IsGaussian`
and `ProbabilityTheory.stdGaussian`.

## Main definitions
* `GradientFlows.IsNondegenerateGaussian`: a Gaussian probability measure `μ` on a real normed
  space `X` whose pushforward by every nonzero `L : StrongDual ℝ X` has positive variance.
* `GradientFlows.IsGaussianNull`: Borel sets `B ⊆ X` with `μ B = 0` for every nondegenerate
  Gaussian measure `μ` on `X`.
* `GradientFlows.IsRegularMeasure` and `GradientFlows.regularProbabilityMeasures` (`P^r(X)`):
  measures vanishing on every Gaussian null set.
* `GradientFlows.covarianceOperator`: the symmetric linear operator on a finite-dimensional real
  inner product space representing `ProbabilityTheory.covarianceBilin μ`.

## Main theorems
* `GradientFlows.IsNondegenerateGaussian.map_of_surjective` — stability `(6.2.1)` under surjective
  continuous linear maps.
* `GradientFlows.isGaussianNull_empty`, `IsGaussianNull.subset`, `isGaussianNull_iUnion` — the
  `σ`-ideal of Gaussian null sets.
* `GradientFlows.IsNondegenerateGaussian.isRegularMeasure` — every nondegenerate Gaussian measure
  is regular.
* `GradientFlows.stdGaussian_eq_withDensity` — explicit Lebesgue density of `stdGaussian E`.
* `GradientFlows.IsNondegenerateGaussian.eq_withDensity_gaussian` — explicit density
  `(√((2π)^d det A))⁻¹ exp(-½ ⟨A⁻¹(x - m), x - m⟩)` of any nondegenerate Gaussian measure on a
  finite-dimensional real inner product space `E`.
* `GradientFlows.isGaussianNull_iff_volume_eq_zero` — in finite dimension, Gaussian null sets
  coincide with `volume`-null Borel sets.
* `GradientFlows.isRegularMeasure_iff_absolutelyContinuous_volume` — in finite dimension,
  `P^r(E)` consists of the measures absolutely continuous with respect to `volume`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace GradientFlows

/-! ### Nondegenerate Gaussian measures, Gaussian null sets, and regular measures -/

section GeneralSpace

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]

/-- A probability measure `μ` on a real normed space `X` is a *nondegenerate Gaussian measure*
if it is Gaussian (`ProbabilityTheory.IsGaussian μ`) and every nonzero continuous linear
functional `L : StrongDual ℝ X` has positive variance under `μ`. -/
structure IsNondegenerateGaussian (μ : Measure X) : Prop extends IsGaussian μ where
  variance_ne_zero : ∀ L : StrongDual ℝ X, L ≠ 0 → Var[L; μ] ≠ 0

namespace IsNondegenerateGaussian

lemma isGaussian {μ : Measure X} (hμ : IsNondegenerateGaussian μ) : IsGaussian μ :=
  hμ.toIsGaussian

lemma isProbabilityMeasure {μ : Measure X} (hμ : IsNondegenerateGaussian μ) :
    IsProbabilityMeasure μ := by
  have := hμ.toIsGaussian
  infer_instance

lemma variance_pos {μ : Measure X} (hμ : IsNondegenerateGaussian μ)
    {L : StrongDual ℝ X} (hL : L ≠ 0) : 0 < Var[L; μ] :=
  lt_of_le_of_ne (variance_nonneg L μ) (hμ.variance_ne_zero L hL).symm

lemma toNNReal_variance_ne_zero {μ : Measure X} (hμ : IsNondegenerateGaussian μ)
    {L : StrongDual ℝ X} (hL : L ≠ 0) : (Var[L; μ]).toNNReal ≠ 0 := by
  intro h
  have hle : Var[L; μ] ≤ 0 := Real.toNNReal_eq_zero.mp h
  exact not_lt_of_ge hle (hμ.variance_pos hL)

/-- For every nonzero `L : StrongDual ℝ X`, the pushforward `L_# μ` is a nondegenerate 1-D
Gaussian measure with explicit Lebesgue density `gaussianPDF`. -/
lemma map_eq_withDensity_gaussianPDF {μ : Measure X} (hμ : IsNondegenerateGaussian μ)
    {L : StrongDual ℝ X} (hL : L ≠ 0) :
    μ.map L = volume.withDensity (gaussianPDF (μ[L]) (Var[L; μ]).toNNReal) := by
  have := hμ.toIsGaussian
  rw [IsGaussian.map_eq_gaussianReal L,
    gaussianReal_of_var_ne_zero _ (hμ.toNNReal_variance_ne_zero hL)]

/-- Explicit interval probability formula for a nondegenerate Gaussian measure (AGS Definition
6.2.1). -/
lemma measure_preimage_Ioo [BorelSpace X] {μ : Measure X} (hμ : IsNondegenerateGaussian μ)
    {L : StrongDual ℝ X} (hL : L ≠ 0) (a b : ℝ) :
    μ (L ⁻¹' Ioo a b) = ∫⁻ t in Ioo a b, gaussianPDF (μ[L]) (Var[L; μ]).toNNReal t ∂volume := by
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν (Ioo a b)) (hμ.map_eq_withDensity_gaussianPDF hL)
  rw [Measure.map_apply L.continuous.measurable measurableSet_Ioo,
    withDensity_apply _ measurableSet_Ioo] at h1
  exact h1

/-- **AGS `(6.2.1)`**: the pushforward of a nondegenerate Gaussian measure under a surjective
continuous linear map is a nondegenerate Gaussian measure. -/
theorem map_of_surjective [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} (hμ : IsNondegenerateGaussian μ)
    {T : X →L[ℝ] Y} (hT : Function.Surjective T) :
    IsNondegenerateGaussian (μ.map T) := by
  have := hμ.toIsGaussian
  refine ⟨ProbabilityTheory.isGaussian_map T, fun M hM ↦ ?_⟩
  have hcomp_ne : M.comp T ≠ 0 := by
    intro h0
    apply hM
    ext y
    obtain ⟨x, rfl⟩ := hT y
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f : StrongDual ℝ X ↦ f x) h0
  rw [variance_map M.continuous.aemeasurable T.continuous.aemeasurable]
  exact hμ.variance_ne_zero (M.comp T) hcomp_ne

end IsNondegenerateGaussian

/-- Characterization of nondegenerate Gaussian probability measures via nondegenerate 1-D
Gaussian pushforwards along all nonzero continuous linear functionals. -/
theorem isNondegenerateGaussian_iff [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] :
    IsNondegenerateGaussian μ ↔
      ∀ L : StrongDual ℝ X, L ≠ 0 → ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ μ.map L = gaussianReal m v := by
  constructor
  · intro hμ L hL
    have := hμ.toIsGaussian
    exact ⟨μ[L], (Var[L; μ]).toNNReal, hμ.toNNReal_variance_ne_zero hL,
      IsGaussian.map_eq_gaussianReal L⟩
  · intro h
    have hG : IsGaussian μ := by
      refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
      by_cases hL : L = 0
      · subst hL
        refine ⟨0, 0, ?_⟩
        rw [gaussianReal_zero_var]
        change μ.map (fun _ : X ↦ (0 : ℝ)) = Measure.dirac 0
        rw [Measure.map_const, measure_univ, one_smul]
      · obtain ⟨m, v, _, hmap⟩ := h L hL
        exact ⟨m, v, hmap⟩
    refine ⟨hG, fun L hL ↦ ?_⟩
    obtain ⟨m, v, hv, hmap⟩ := h L hL
    have hvar : Var[L; μ] = v := by
      rw [← variance_id_map L.continuous.aemeasurable, hmap, variance_id_gaussianReal]
    rw [hvar]
    exact NNReal.coe_ne_zero.mpr hv

/-- **AGS Definition 6.2.1**: a Borel set `B ⊆ X` is a *Gaussian null set* if `μ B = 0` for
every nondegenerate Gaussian measure `μ` on `X`. -/
def IsGaussianNull (B : Set X) : Prop :=
  MeasurableSet B ∧ ∀ μ : Measure X, IsNondegenerateGaussian μ → μ B = 0

lemma isGaussianNull_empty : IsGaussianNull (∅ : Set X) :=
  ⟨MeasurableSet.empty, fun _ _ ↦ measure_empty⟩

lemma IsGaussianNull.measurableSet {B : Set X} (hB : IsGaussianNull B) : MeasurableSet B :=
  hB.1

lemma IsGaussianNull.measure_eq_zero {B : Set X} (hB : IsGaussianNull B)
    {μ : Measure X} (hμ : IsNondegenerateGaussian μ) : μ B = 0 :=
  hB.2 μ hμ

lemma IsGaussianNull.subset {A B : Set X} (hB : IsGaussianNull B)
    (hAm : MeasurableSet A) (hAB : A ⊆ B) : IsGaussianNull A :=
  ⟨hAm, fun μ hμ ↦ measure_mono_null hAB (hB.2 μ hμ)⟩

lemma isGaussianNull_union {A B : Set X} (hA : IsGaussianNull A) (hB : IsGaussianNull B) :
    IsGaussianNull (A ∪ B) :=
  ⟨hA.1.union hB.1, fun μ hμ ↦ measure_union_null (hA.2 μ hμ) (hB.2 μ hμ)⟩

lemma isGaussianNull_iUnion {ι : Type*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, IsGaussianNull (f i)) : IsGaussianNull (⋃ i, f i) :=
  ⟨MeasurableSet.iUnion (fun i ↦ (hf i).1),
    fun μ hμ ↦ measure_iUnion_null (fun i ↦ (hf i).2 μ hμ)⟩

/-- Preimages of Gaussian null sets under surjective continuous linear maps are Gaussian null. -/
lemma IsGaussianNull.preimage_of_surjective [BorelSpace X] [BorelSpace Y]
    {T : X →L[ℝ] Y} (hT : Function.Surjective T)
    {B : Set Y} (hB : IsGaussianNull B) : IsGaussianNull (T ⁻¹' B) := by
  refine ⟨hB.1.preimage T.continuous.measurable, fun μ hμ ↦ ?_⟩
  rw [← Measure.map_apply T.continuous.measurable hB.1]
  exact hB.2 (μ.map T) (hμ.map_of_surjective hT)

/-- **AGS Definition 6.2.2**: a measure `μ` on `X` is *regular* if it vanishes on every Gaussian
null set. -/
def IsRegularMeasure (μ : Measure X) : Prop :=
  ∀ B : Set X, IsGaussianNull B → μ B = 0

/-- **AGS Definition 6.2.2**: the set `P^r(X)` of regular probability measures on `X`. -/
def regularProbabilityMeasures (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] :
    Set (ProbabilityMeasure X) :=
  {μ | IsRegularMeasure (μ : Measure X)}

/-- Every nondegenerate Gaussian measure is regular (AGS p. 140). -/
lemma IsNondegenerateGaussian.isRegularMeasure {μ : Measure X}
    (hμ : IsNondegenerateGaussian μ) : IsRegularMeasure μ :=
  fun _ hB ↦ hB.2 μ hμ

lemma IsRegularMeasure.of_absolutelyContinuous {μ ν : Measure X}
    (h : μ ≪ ν) (hν : IsRegularMeasure ν) : IsRegularMeasure μ :=
  fun B hB ↦ h (hν B hB)

/-- Pushforwards of regular measures under surjective continuous linear maps are regular. -/
lemma IsRegularMeasure.map_of_surjective [BorelSpace X] [BorelSpace Y]
    {μ : Measure X} (hμ : IsRegularMeasure μ)
    {T : X →L[ℝ] Y} (hT : Function.Surjective T) : IsRegularMeasure (μ.map T) := by
  intro B hB
  rw [Measure.map_apply T.continuous.measurable hB.1]
  exact hμ (T ⁻¹' B) (hB.preimage_of_surjective hT)

end GeneralSpace

/-! ### Finite-dimensional inner product spaces -/

section FiniteDimensional

set_option backward.isDefEq.respectTransparency false in
private lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, Measure.pi_empty_univ,
        mul_one]
  | succ n ih =>
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      calc
        ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂(Measure.pi μ)
            = ∫⁻ p : α 0 × (∀ j : Fin n, α j.succ),
                f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
                  ∂((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)) := by
              rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
              simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
                Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
                Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂(μ 0)) *
              ∫⁻ y : ∀ j : Fin n, α j.succ, ∏ j : Fin n, f j.succ (y j)
                ∂(Measure.pi fun j : Fin n ↦ μ j.succ) := by
              exact lintegral_prod_mul (hf 0).aemeasurable
                (Finset.measurable_prod _ fun (j : Fin n) _ ↦
                  (hf j.succ).comp (measurable_pi_apply j)).aemeasurable
        _ = (∫⁻ x, f 0 x ∂(μ 0)) * ∏ j : Fin n, ∫⁻ x, f j.succ x ∂(μ j.succ) := by
              rw [ih (fun j : Fin n ↦ μ j.succ) (fun j : Fin n ↦ f j.succ) (fun j : Fin n ↦ hf j.succ)]
        _ = ∏ i : Fin (n + 1), ∫⁻ x, f i x ∂(μ i) := by
              rw [Fin.prod_univ_succ]

private lemma pi_withDensity_fin {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ (μ i).withDensity (f i)) fun s hs ↦ ?_
  have hres : Measure.pi (fun i : Fin n ↦ (μ i).restrict (s i)) =
      (Measure.pi μ).restrict (Set.univ.pi s) := by
    rw [Measure.restrict_pi_pi]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← hres]
  have h1 := lintegral_fin_nat_prod_eq_prod (fun i : Fin n ↦ (μ i).restrict (s i)) f hf
  simpa only [withDensity_apply _ (hs _)] using h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian measure on a finite-dimensional real inner product space is
nondegenerate. -/
theorem isNondegenerateGaussian_stdGaussian : IsNondegenerateGaussian (stdGaussian E) where
  toIsGaussian := inferInstance
  variance_ne_zero L hL := by
    rw [variance_dual_stdGaussian]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hL)

/-- Explicit Lebesgue density of the standard Gaussian measure on a finite-dimensional real
inner product space `E`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity (fun z : E ↦
      ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) := by
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let e : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toMeasurableEquiv
  have he_apply : ∀ x : Fin d → ℝ, e x = ∑ i : Fin d, x i • b i := fun x ↦ by
    change b.repr.symm (WithLp.toLp 2 x) = ∑ i : Fin d, x i • b i
    apply b.repr.injective
    ext j
    simp [Pi.single_apply]
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin d)).trans b.measurePreserving_repr_symm
  have hstd : stdGaussian E = (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)).map e := by
    rw [stdGaussian]
    congr 1
    funext x
    exact (he_apply x).symm
  have hpi : Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x ↦ ∏ i : Fin d, gaussianPDF 0 1 (x i)) := by
    have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
      rw [← gaussianReal_of_var_ne_zero 0 one_ne_zero]
      infer_instance
    have h1 : (fun _ : Fin d ↦ gaussianReal 0 1) =
        fun _ : Fin d ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
      funext _
      exact gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [h1]
    exact pi_withDensity_fin (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ ↦ gaussianPDF 0 1) (fun _ ↦ measurable_gaussianPDF 0 1)
  have hprod : ∀ x : Fin d → ℝ,
      (∏ i : Fin d, gaussianPDF 0 1 (x i)) =
        ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ‖e x‖ ^ 2)) := by
    intro x
    have hnorm : ‖e x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
      change ‖b.repr.symm (WithLp.toLp 2 x)‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
    have hreal : ∀ i : Fin d, 0 ≤ gaussianPDFReal 0 1 (x i) :=
      fun i ↦ gaussianPDFReal_nonneg 0 1 (x i)
    simp only [gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hreal i)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hsqrt_pow : (Real.sqrt (2 * Real.pi)) ^ d = Real.sqrt ((2 * Real.pi) ^ d) := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) d), ← pow_mul, mul_comm d 2, pow_mul,
        Real.sq_sqrt (by positivity)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, hnorm, inv_pow, hsqrt_pow]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  ext s hs
  rw [hstd, Measure.map_apply e.measurable hs, hpi, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs]
  have hmeas : Measurable (fun z : E ↦
      ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2))) := by
    fun_prop
  calc
    ∫⁻ x in e ⁻¹' s, ∏ i : Fin d, gaussianPDF 0 1 (x i) ∂volume
        = ∫⁻ x in e ⁻¹' s, ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
            Real.exp (-(1 / 2 : ℝ) * ‖e x‖ ^ 2)) ∂volume := by
          refine setLIntegral_congr_fun (hs.preimage e.measurable) fun x _ ↦ hprod x
    _ = ∫⁻ z in s, ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) ∂(volume.map e) := by
          rw [setLIntegral_map hs hmeas e.measurable]
    _ = ∫⁻ z in s, ENNReal.ofReal ((Real.sqrt ((2 * Real.pi) ^ d))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)) ∂volume := by
          rw [he_mp.map_eq]

/-- The symmetric linear covariance operator `A : E →ₗ[ℝ] E` representing `covarianceBilin μ`
via `⟪A x, y⟫ = covarianceBilin μ x y`. -/
noncomputable def covarianceOperator (μ : Measure E) : E →ₗ[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearMap.comp (covarianceBilin μ).toLinearMap

lemma inner_covarianceOperator_left (μ : Measure E) (x y : E) :
    ⟪covarianceOperator μ x, y⟫ = covarianceBilin μ x y := by
  simp [covarianceOperator]

lemma isSymmetric_covarianceOperator (μ : Measure E) :
    (covarianceOperator μ).IsSymmetric := by
  intro x y
  rw [inner_covarianceOperator_left, real_inner_comm, inner_covarianceOperator_left]
  exact isPosSemidef_covarianceBilin.isSymm.eq x y

lemma posDef_covarianceOperator {μ : Measure E} (hμ : IsNondegenerateGaussian μ)
    {x : E} (hx : x ≠ 0) : 0 < ⟪covarianceOperator μ x, x⟫ := by
  have := hμ.toIsGaussian
  rw [inner_covarianceOperator_left, covarianceBilin_self IsGaussian.memLp_two_id]
  have hL : InnerProductSpace.toDual ℝ E x ≠ 0 := by
    intro h0
    exact hx ((InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp h0)
  have hfun : (fun y : E ↦ ⟪x, y⟫) = ⇑(InnerProductSpace.toDual ℝ E x) := rfl
  rw [hfun]
  exact hμ.variance_pos hL

/-- Pushforward of `volume.withDensity f` by an invertible affine map `z ↦ m + C z`. -/
private lemma map_affine_withDensity_volume {C Cinv : E →ₗ[ℝ] E}
    (hCCinv : C.comp Cinv = LinearMap.id) (hCinvC : Cinv.comp C = LinearMap.id)
    (m : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map (fun z ↦ m + C z) =
      volume.withDensity (fun x ↦
        ENNReal.ofReal |LinearMap.det C|⁻¹ * f (Cinv (x - m))) := by
  have hCcont : Continuous C := C.continuous_of_finiteDimensional
  have hCinvcont : Continuous Cinv := Cinv.continuous_of_finiteDimensional
  have hdet_ne : LinearMap.det C ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (C.comp Cinv) = LinearMap.det C * LinearMap.det Cinv :=
      LinearMap.det_comp C Cinv
    rw [hCCinv, LinearMap.det_id, h0, zero_mul] at h1
    exact one_ne_zero h1
  let T : E → E := fun z ↦ m + C z
  let Tinv : E → E := fun x ↦ Cinv (x - m)
  have hTmeas : Measurable T := (continuous_const.add hCcont).measurable
  have hTinvmeas : Measurable Tinv := (hCinvcont.comp (continuous_id.sub continuous_const)).measurable
  have hTinvT : ∀ z, Tinv (T z) = z := fun z ↦ by
    simp only [T, Tinv, add_sub_cancel_left]
    exact LinearMap.congr_fun hCinvC z
  have hmap_vol : (volume : Measure E).map T =
      ENNReal.ofReal |LinearMap.det C|⁻¹ • (volume : Measure E) := by
    have hcomp : T = (fun z ↦ m + z) ∘ C := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add m) hCcont.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
      Measure.map_smul, map_add_left_eq_self, abs_inv]
    exact (measurable_const_add m).aemeasurable
  ext s hs
  rw [Measure.map_apply hTmeas hs, withDensity_apply _ (hs.preimage hTmeas),
    withDensity_apply _ hs]
  have hind : ∀ z, (s.indicator (f ∘ Tinv)) (T z) =
      (T ⁻¹' s).indicator f z := fun z ↦ by
    by_cases hz : T z ∈ s
    · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ T ⁻¹' s from hz), hTinvT z]
    · simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ T ⁻¹' s from hz)]
  rw [← lintegral_indicator (hs.preimage hTmeas)]
  simp_rw [← hind]
  rw [← lintegral_map ((hf.comp hTinvmeas).indicator hs) hTmeas,
    hmap_vol, lintegral_smul_measure, lintegral_indicator hs, smul_eq_mul,
    ← lintegral_const_mul _ (hf.comp hTinvmeas)]
  rfl

/-- **AGS p. 140 (Gaussian density formula in finite dimension)**: every nondegenerate Gaussian
measure `μ` on a finite-dimensional real inner product space `E` is absolutely continuous with
respect to `volume`, with explicit density
`(√((2π)^d det A))⁻¹ exp(-½ ⟨A⁻¹(x - m), x - m⟩)`
where `m = ∫ x, x ∂μ` and `A` is its positive definite symmetric covariance operator. -/
theorem IsNondegenerateGaussian.eq_withDensity_gaussian {μ : Measure E}
    (hμ : IsNondegenerateGaussian μ) :
    ∃ (Ainv : E →ₗ[ℝ] E),
      Ainv.IsSymmetric ∧
      (covarianceOperator μ).comp Ainv = LinearMap.id ∧
      Ainv.comp (covarianceOperator μ) = LinearMap.id ∧
      0 < LinearMap.det (covarianceOperator μ) ∧
      μ = volume.withDensity (fun x : E ↦
        ENNReal.ofReal
          ((Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E *
              LinearMap.det (covarianceOperator μ)))⁻¹ *
            Real.exp (-(1 / 2 : ℝ) * ⟪Ainv (x - ∫ y, y ∂μ), x - ∫ y, y ∂μ⟫))) := by
  have := hμ.toIsGaussian
  set A := covarianceOperator μ
  set m := ∫ y, y ∂μ
  have hAsym : A.IsSymmetric := isSymmetric_covarianceOperator μ
  have hApos : ∀ x : E, x ≠ 0 → 0 < ⟪A x, x⟫ := fun x hx ↦ posDef_covarianceOperator hμ hx
  obtain ⟨C, Cinv, hCsym, hCinvsym, _, hCC, hCCinv, hCinvC⟩ :=
    exists_posDef_sqrt_of_isSymmetric hAsym hApos
  let Ainv : E →ₗ[ℝ] E := Cinv.comp Cinv
  have hAinvsym : Ainv.IsSymmetric := fun x y ↦ by
    simp only [Ainv, LinearMap.comp_apply]
    rw [hCinvsym, hCinvsym]
  have hAAinv : A.comp Ainv = LinearMap.id := by
    ext v
    have h1 : C (Cinv (Cinv v)) = Cinv v := LinearMap.congr_fun hCCinv (Cinv v)
    have h2 : C (Cinv v) = v := LinearMap.congr_fun hCCinv v
    simp [Ainv, ← hCC, LinearMap.comp_apply, h1, h2]
  have hAinvA : Ainv.comp A = LinearMap.id := by
    ext v
    have h1 : Cinv (C (C v)) = C v := LinearMap.congr_fun hCinvC (C v)
    have h2 : Cinv (C v) = v := LinearMap.congr_fun hCinvC v
    simp [Ainv, ← hCC, LinearMap.comp_apply, h1, h2]
  have hdetC_ne : LinearMap.det C ≠ 0 := by
    intro h0
    have h1 := LinearMap.det_comp C Cinv
    rw [hCCinv, LinearMap.det_id, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hdetA : LinearMap.det A = (LinearMap.det C) ^ 2 := by
    rw [← hCC, LinearMap.det_comp, sq]
  have hdetA_pos : 0 < LinearMap.det A := by
    rw [hdetA]; exact sq_pos_of_ne_zero hdetC_ne
  -- Identify `μ` with the pushforward of `stdGaussian E` by `z ↦ m + C z`.
  let CCLM : E →L[ℝ] E := C.toContinuousLinearMap
  let ν : Measure E := (stdGaussian E).map (fun z ↦ m + C z)
  have hν_eq : ν = ((stdGaussian E).map CCLM).map (fun z ↦ m + z) := by
    rw [Measure.map_map (measurable_const_add m) CCLM.continuous.measurable]
    rfl
  have hνG : IsGaussian ν := by
    rw [hν_eq]
    infer_instance
  have hν_mean : ν[id] = μ[id] := by
    change ∫ x, id x ∂ν = m
    rw [hν_eq, integral_map (measurable_const_add m).aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_map (f := fun x : E ↦ m + x) CCLM.continuous.aemeasurable
      ((continuous_const.add continuous_id).aestronglyMeasurable)]
    have hadd : ∫ x, m + CCLM x ∂stdGaussian E =
        (∫ _, m ∂stdGaussian E) + ∫ x, CCLM x ∂stdGaussian E :=
      integral_add (integrable_const m) (CCLM.integrable_comp IsGaussian.integrable_id)
    rw [hadd, integral_const, probReal_univ, one_smul,
      CCLM.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero,
      add_zero]
  have hν_cov : covarianceBilin ν = covarianceBilin μ := by
    ext x y
    rw [hν_eq, covarianceBilin_map_const_add,
      covarianceBilin_map IsGaussian.memLp_two_id CCLM, covarianceBilin_stdGaussian,
      innerSL_apply_apply]
    have hadj : CCLM.adjoint = CCLM := by
      ext u
      apply ext_inner_right ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hCsym u v).symm
    rw [hadj]
    change ⟪C x, C y⟫ = covarianceBilin μ x y
    rw [← hCsym (C x) y]
    have hCCx : C (C x) = A x := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hCC x
    rw [hCCx, inner_covarianceOperator_left]
  have hμν : μ = ν := IsGaussian.ext hν_mean.symm hν_cov.symm
  -- Compute the density of `ν` from `stdGaussian_eq_withDensity`.
  refine ⟨Ainv, hAinvsym, hAAinv, hAinvA, hdetA_pos, ?_⟩
  rw [hμν]
  change (stdGaussian E).map (fun z ↦ m + C z) = _
  rw [stdGaussian_eq_withDensity, map_affine_withDensity_volume hCCinv hCinvC m (by fun_prop)]
  congr 1
  funext x
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hnorm : ‖Cinv (x - m)‖ ^ 2 = ⟪Ainv (x - m), x - m⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← hCinvsym (Cinv (x - m)) (x - m)]
    rfl
  have hsqrt : |LinearMap.det C| * Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E) =
      Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E * LinearMap.det A) := by
    rw [Real.sqrt_mul (by positivity), hdetA, Real.sqrt_sq_eq_abs, mul_comm]
  rw [hnorm, ← mul_assoc, ← mul_inv, hsqrt]

/-- Every nondegenerate Gaussian measure on a finite-dimensional real inner product space is
absolutely continuous with respect to `volume`. -/
theorem IsNondegenerateGaussian.absolutelyContinuous_volume {μ : Measure E}
    (hμ : IsNondegenerateGaussian μ) : μ ≪ volume := by
  obtain ⟨_, _, _, _, _, hdens⟩ := hμ.eq_withDensity_gaussian
  rw [hdens]
  exact withDensity_absolutelyContinuous _ _

/-- On a finite-dimensional real inner product space, `volume` is absolutely continuous with
respect to every nondegenerate Gaussian measure. -/
theorem IsNondegenerateGaussian.volume_absolutelyContinuous {μ : Measure E}
    (hμ : IsNondegenerateGaussian μ) : volume ≪ μ := by
  obtain ⟨Ainv, _, _, _, hdet_pos, hdens⟩ := hμ.eq_withDensity_gaussian
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [hdens, withDensity_apply _ hs] at hμs
  set g : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal
      ((Real.sqrt ((2 * Real.pi) ^ Module.finrank ℝ E *
          LinearMap.det (covarianceOperator μ)))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪Ainv (x - ∫ y, y ∂μ), x - ∫ y, y ∂μ⟫))
  have hg_meas : Measurable g := by
    have hAinv_cont : Continuous Ainv := Ainv.continuous_of_finiteDimensional
    fun_prop
  have hg_pos : ∀ x : E, g x ≠ 0 := fun x ↦ by
    simp only [g, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have hpi : 0 < (2 * Real.pi) ^ Module.finrank ℝ E * LinearMap.det (covarianceOperator μ) :=
      mul_pos (pow_pos (by positivity) _) hdet_pos
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpi)) (Real.exp_pos _)
  have hae : g =ᵐ[volume.restrict s] 0 := (lintegral_eq_zero_iff hg_meas).mp hμs
  have hzero : volume.restrict s Set.univ = 0 := by
    have hsub : Set.univ ⊆ {x : E | g x ≠ 0} := fun x _ ↦ hg_pos x
    exact measure_mono_null hsub (ae_iff.mp hae)
  simpa [Measure.restrict_apply_univ] using hzero

private lemma addHaar_ac (μ ν : Measure E) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] : μ ≪ ν := by
  rw [Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ ν]
  exact Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hs]

/-- Every nondegenerate Gaussian measure on a finite-dimensional real inner product space is
mutually absolutely continuous with any additive Haar measure. -/
theorem IsNondegenerateGaussian.absolutelyContinuous_addHaar {μ : Measure E}
    (hμ : IsNondegenerateGaussian μ) (haar : Measure E) [haar.IsAddHaarMeasure] : μ ≪ haar :=
  hμ.absolutelyContinuous_volume.trans (addHaar_ac volume haar)

theorem IsNondegenerateGaussian.addHaar_absolutelyContinuous {μ : Measure E}
    (hμ : IsNondegenerateGaussian μ) (haar : Measure E) [haar.IsAddHaarMeasure] : haar ≪ μ :=
  (addHaar_ac haar volume).trans hμ.volume_absolutelyContinuous

/-- **AGS Definition 6.2.1 (finite dimension)**: on a finite-dimensional real inner product space,
Gaussian null sets coincide with `volume`-null Borel sets. -/
theorem isGaussianNull_iff_volume_eq_zero {B : Set E} :
    IsGaussianNull B ↔ MeasurableSet B ∧ volume B = 0 := by
  constructor
  · intro hB
    exact ⟨hB.1, isNondegenerateGaussian_stdGaussian.volume_absolutelyContinuous
      (hB.2 (stdGaussian E) isNondegenerateGaussian_stdGaussian)⟩
  · rintro ⟨hBm, hvol⟩
    exact ⟨hBm, fun μ hμ ↦ hμ.absolutelyContinuous_volume hvol⟩

/-- On a finite-dimensional real inner product space, Gaussian null sets coincide with null Borel
sets of any additive Haar measure. -/
theorem isGaussianNull_iff_addHaar_eq_zero (haar : Measure E) [haar.IsAddHaarMeasure]
    {B : Set E} : IsGaussianNull B ↔ MeasurableSet B ∧ haar B = 0 := by
  rw [isGaussianNull_iff_volume_eq_zero]
  constructor
  · rintro ⟨hBm, hvol⟩
    exact ⟨hBm, addHaar_ac haar volume hvol⟩
  · rintro ⟨hBm, hhaar⟩
    exact ⟨hBm, addHaar_ac volume haar hhaar⟩

/-- **AGS Definition 6.2.2 (finite dimension)**: on a finite-dimensional real inner product space,
a measure is regular if and only if it is absolutely continuous with respect to `volume`. -/
theorem isRegularMeasure_iff_absolutelyContinuous_volume {μ : Measure E} :
    IsRegularMeasure μ ↔ μ ≪ volume := by
  constructor
  · intro hμ
    refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
    exact hμ s (isGaussianNull_iff_volume_eq_zero.mpr ⟨hs, hvol⟩)
  · intro hac B hB
    exact hac (isGaussianNull_iff_volume_eq_zero.mp hB).2

/-- On a finite-dimensional real inner product space, a measure is regular if and only if it is
absolutely continuous with respect to any additive Haar measure. -/
theorem isRegularMeasure_iff_absolutelyContinuous_addHaar (haar : Measure E)
    [haar.IsAddHaarMeasure] {μ : Measure E} : IsRegularMeasure μ ↔ μ ≪ haar := by
  rw [isRegularMeasure_iff_absolutelyContinuous_volume]
  exact ⟨fun h ↦ h.trans (addHaar_ac volume haar),
    fun h ↦ h.trans (addHaar_ac haar volume)⟩

/-- On a finite-dimensional real inner product space, `P^r(E)` is the set of probability measures
absolutely continuous with respect to `volume`. -/
theorem mem_regularProbabilityMeasures_iff_absolutelyContinuous_volume
    {μ : ProbabilityMeasure E} :
    μ ∈ regularProbabilityMeasures E ↔ (μ : Measure E) ≪ volume :=
  isRegularMeasure_iff_absolutelyContinuous_volume

end FiniteDimensional

end GradientFlows
