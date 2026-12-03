module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.GaussianRegular
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Slicing a Gaussian measure along covariance directions

Preparation for AGS Theorem 6.2.3 (p. 140). Let `μ` be a nondegenerate Gaussian measure on a
real Hilbert space `X`, with centred covariance operator `C` (`⟪C u, v⟫ = cov(⟪u, ·⟫, ⟪v, ·⟫)`).
For linearly independent `u₁, …, u_k` put `h_j = C u_j` and `H s = ∑ s_j h_j`.

`IsNondegenerateGaussian.measure_eq_zero_of_slices`: a Borel set `B` whose slices
`{s ∈ ℝᵏ | y + H s ∈ B}` are Lebesgue-null for every `y` is `μ`-null.

Proof. With `T x = (⟪u_j, x⟫)_j`, the Gram map `G = T ∘ H` is injective, since
`⟪s, G s⟫ = Var ⟪∑ s_j u_j, ·⟫ > 0` for `s ≠ 0`. Put `K = H ∘ G⁻¹` and `P = id − K ∘ T`, so that
`x = P x + K (T x)`. Then `T` and `P` are uncorrelated (`P H = 0`), hence independent because
they are jointly Gaussian. So the law of `(T, P)` is `law(T) ⊗ law(P)`, where `law(T)` is a
nondegenerate Gaussian measure on `ℝᵏ`, absolutely continuous with respect to Lebesgue measure.
Finally `μ B = ∫ law(T){s | y + K s ∈ B} d law(P)(y)`, and each `K`-slice is the image of an
`H`-slice under the linear isomorphism `G`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GradientFlows

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The centred covariance operator: `⟪covOp μ u, v⟫ = covarianceBilin μ u v`. -/
noncomputable def covOp [MeasurableSpace X] [BorelSpace X] (μ : Measure X) : X →L[ℝ] X :=
  InnerProductSpace.continuousLinearMapOfBilin (covarianceBilin μ)

theorem inner_covOp [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (u v : X) :
    ⟪covOp μ u, v⟫ = covarianceBilin μ u v :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ u v

variable {J : Type*} [Fintype J]

/-- `coordMap u x = (⟪u j, x⟫)_j`. -/
noncomputable def coordMap (u : J → X) : X →L[ℝ] EuclideanSpace ℝ J :=
  (EuclideanSpace.equiv J ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun j ↦ innerSL ℝ (u j)

omit [CompleteSpace X] [Fintype J] in
@[simp] theorem coordMap_apply (u : J → X) (x : X) (j : J) : coordMap u x j = ⟪u j, x⟫ := rfl

/-- `spanMap u s = ∑ s j • u j`. -/
noncomputable def spanMap (u : J → X) : EuclideanSpace ℝ J →L[ℝ] X :=
  ∑ j, (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ J)).smulRight (u j)

omit [CompleteSpace X] in
theorem spanMap_apply (u : J → X) (s : EuclideanSpace ℝ J) : spanMap u s = ∑ j, s j • u j := by
  simp [spanMap]

omit [CompleteSpace X] in
/-- `coordMap u` is the adjoint of `spanMap u`. -/
theorem inner_coordMap (u : J → X) (s : EuclideanSpace ℝ J) (x : X) :
    ⟪s, coordMap u x⟫ = ⟪spanMap u s, x⟫ := by
  rw [spanMap_apply, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordMap_apply, real_inner_smul_left, real_inner_eq_re_inner, RCLike.re_to_real,
    real_inner_comm]
  simp [mul_comm]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Slicing lemma.** A Borel set whose slices along the covariance directions `C u_j` are
Lebesgue-null is null for every nondegenerate Gaussian measure. -/
theorem IsNondegenerateGaussian.measure_eq_zero_of_slices {μ : Measure X}
    (hμ : IsNondegenerateGaussian μ) {u : J → X} (hu : LinearIndependent ℝ u) {B : Set X}
    (hB : MeasurableSet B)
    (hslice : ∀ y : X, volume {s : EuclideanSpace ℝ J | y + (covOp μ ∘L spanMap u) s ∈ B} = 0) :
    μ B = 0 := by
  have := hμ.toIsGaussian
  have hL2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  set C := covOp μ with hC
  set U := spanMap u with hU
  set T := coordMap u with hT
  set H := C ∘L U with hH
  set G := T ∘L H with hG
  -- the Gram map is injective
  have hGinj : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).2 fun s hs ↦ ?_
    have h1 : covarianceBilin μ (U s) (U s) = 0 := by
      have : ⟪s, G s⟫ = covarianceBilin μ (U s) (U s) := by
        rw [hG, ContinuousLinearMap.comp_apply, inner_coordMap, real_inner_comm, hH,
          ContinuousLinearMap.comp_apply, inner_covOp]
      rw [← this, hs, inner_zero_right]
    have hUs : U s = 0 := by
      by_contra hne
      have hL : innerSL ℝ (U s) ≠ 0 := by
        intro h0
        have := congrArg (fun L : StrongDual ℝ X ↦ L (U s)) h0
        simp only [innerSL_apply_apply, zero_apply,
          real_inner_self_eq_norm_sq] at this
        exact hne (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
      apply hμ.variance_ne_zero _ hL
      rw [covarianceBilin_self hL2] at h1
      exact h1
    have hzero : ∀ j, s j = 0 := by
      have h := hUs
      rw [hU, spanMap_apply] at h
      exact Fintype.linearIndependent_iff.1 hu (fun j ↦ s j) h
    ext j
    simp [hzero j]
  set Ge : EuclideanSpace ℝ J ≃L[ℝ] EuclideanSpace ℝ J :=
    (LinearEquiv.ofInjectiveEndo G.toLinearMap hGinj).toContinuousLinearEquiv with hGe
  have hGe_apply : ∀ s, Ge s = G s := fun s ↦ rfl
  set K : EuclideanSpace ℝ J →L[ℝ] X := H ∘L (Ge.symm : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J)
    with hK
  have hTK : ∀ s, T (K s) = s := fun s ↦ by
    have h := Ge.apply_symm_apply s
    rw [hGe_apply] at h
    exact h
  have hKG : ∀ a, K (G a) = H a := fun a ↦ by
    rw [hK, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← hGe_apply,
      Ge.symm_apply_apply]
  set P : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - K ∘L T with hP
  have hdecomp : ∀ x, P x + K (T x) = x := fun x ↦ by simp [hP]
  -- `T` and `P` are jointly Gaussian and uncorrelated, hence independent
  have hgauss : HasGaussianLaw (fun x ↦ (T x, P x)) μ :=
    { aemeasurable := (T.prod P).continuous.measurable.aemeasurable
      isGaussian_map := by
        have : (fun x ↦ (T x, P x)) = ⇑(T.prod P) := rfl
        rw [this]
        infer_instance }
  have hcov : ∀ (L₁ : StrongDual ℝ (EuclideanSpace ℝ J)) (L₂ : StrongDual ℝ X),
      cov[L₁ ∘ T, L₂ ∘ P; μ] = 0 := by
    intro L₁ L₂
    set a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J)).symm L₁
    set b := (InnerProductSpace.toDual ℝ X).symm L₂
    set c := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ J)).symm (L₂ ∘L K)
    have e1 : (L₁ ∘ T) = fun x ↦ ⟪U a, x⟫ := by
      funext x
      rw [Function.comp_apply, ← inner_coordMap, InnerProductSpace.toDual_symm_apply]
    have e2 : (L₂ ∘ P) = fun x ↦ ⟪b - U c, x⟫ := by
      funext x
      rw [Function.comp_apply, inner_sub_left, ← inner_coordMap, InnerProductSpace.toDual_symm_apply,
        InnerProductSpace.toDual_symm_apply, hP]
      simp
      rfl
    rw [e1, e2, ← covarianceBilin_apply_eq_cov hL2, map_sub, ← inner_covOp, ← inner_covOp]
    have hCU : C (U a) = H a := rfl
    rw [hCU, real_inner_comm, InnerProductSpace.toDual_symm_apply, real_inner_comm (U c),
      ← inner_coordMap, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      show (coordMap u) (C (U a)) = G a from rfl, ContinuousLinearMap.comp_apply, hKG]
    exact sub_eq_zero.2 rfl
  have hind : IndepFun T P μ := hgauss.indepFun_of_covariance_strongDual hcov
  have hmap : μ.map (fun x ↦ (T x, P x)) = (μ.map T).prod (μ.map P) :=
    (indepFun_iff_map_prod_eq_prod_map_map T.continuous.aemeasurable
      P.continuous.aemeasurable).1 hind
  -- disintegrate `μ B` along `(T, P)`
  set Φ : EuclideanSpace ℝ J × X → X := fun p ↦ p.2 + K p.1 with hΦ
  have hΦc : Continuous Φ := continuous_snd.add (K.continuous.comp continuous_fst)
  have hΦB : MeasurableSet (Φ ⁻¹' B) := hΦc.measurable hB
  have hμB : μ B = (μ.map (fun x ↦ (T x, P x))) (Φ ⁻¹' B) := by
    rw [Measure.map_apply (T.continuous.prodMk P.continuous).measurable hΦB]
    congr 1
    ext x
    simp only [mem_preimage, hΦ, hdecomp]
  have hρ : μ.map T ≪ volume :=
    (hμ.map_of_surjective (fun s ↦ ⟨K s, hTK s⟩)).absolutelyContinuous_volume
  have h0 : ∀ y, (μ.map T) ((fun s ↦ (s, y)) ⁻¹' (Φ ⁻¹' B)) = 0 := by
    intro y
    apply hρ
    have hpre : (fun s ↦ (s, y)) ⁻¹' (Φ ⁻¹' B) =
        Ge.symm ⁻¹' {s : EuclideanSpace ℝ J | y + H s ∈ B} := by
      ext s
      simp [hΦ, hK]
    rw [hpre, Measure.addHaar_preimage_continuousLinearEquiv, hslice y, mul_zero]
  rw [hμB, hmap, Measure.prod_apply_symm hΦB]
  simp [h0]

end GradientFlows
