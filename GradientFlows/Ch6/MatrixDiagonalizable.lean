module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by antigravity. -/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Diagonalizability and nonnegative eigenvalues of `I + AB` (AGS Lemma 6.2.8)

Formalisation of `AGS-6.2.8` (Lemma 6.2.8, p. 144 of Ambrosio, Gigli and Savaré, *Gradient Flows*,
second edition, 2008): if `A, B` are symmetric linear operators on a finite-dimensional real inner
product space `E` with `A` positive definite and `-B ≤ A⁻¹` in the Loewner order, then `I + AB`
is diagonalizable with nonnegative eigenvalues.

The proof constructs the symmetric positive definite square root `C` of `A` from the spectral
theorem (`C² = A`), observes the similarity `I + AB = C (I + CBC) C⁻¹`, verifies that `I + CBC`
is symmetric positive semidefinite, and transports an orthonormal eigenbasis of `I + CBC` by `C`.

## Main theorems
* `GradientFlows.exists_posDef_sqrt_of_isSymmetric` — existence of a symmetric positive definite
  square root `C` (`C ∘ₗ C = A`) and its symmetric inverse `C⁻¹` for any symmetric positive
  definite `A : E →ₗ[ℝ] E`.
* `GradientFlows.diagonalizable_id_add_comp_of_posDef` — **Lemma 6.2.8** for linear maps
  `A, B : E →ₗ[ℝ] E`: existence of a basis of eigenvectors of `I + AB` with nonnegative
  eigenvalues, diagonal matrix representation, and nonnegativity of all eigenvalues.
* `GradientFlows.diagonalizable_id_add_comp_clm` — **Lemma 6.2.8** for continuous linear maps
  `A, B : E →L[ℝ] E`.
-/

@[expose] public section

open scoped RealInnerProductSpace BigOperators

namespace GradientFlows

section MatrixDiagonalizable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive definiteness of a symmetric linear operator implies all eigenvalues are strictly
positive. -/
private theorem eigenvalues_pos_of_posDef {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hApos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫) (i : Fin (Module.finrank ℝ E)) :
    0 < hA.eigenvalues rfl i := by
  let b := hA.eigenvectorBasis rfl
  have hne : b i ≠ 0 := by
    intro h0
    have h1 := b.orthonormal.1 i
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hpos := hApos (b i) hne
  have happ : A (b i) = hA.eigenvalues rfl i • b i := hA.apply_eigenvectorBasis rfl i
  rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
    mul_one] at hpos
  exact hpos

/-- Helper: a linear map defined by scaling an orthonormal basis `b` by real weights `w`. -/
private noncomputable def diagOp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → ℝ) :
    E →ₗ[ℝ] E where
  toFun v := ∑ i, (w i * ⟪b i, v⟫) • b i
  map_add' u v := by
    simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf

omit [FiniteDimensional ℝ E] in
private theorem diagOp_apply_basis {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → ℝ)
    (j : Fin n) : diagOp b w (b j) = w j • b j := by
  simp only [diagOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
  · intro i _ hij
    rw [b.orthonormal.2 hij, mul_zero, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

omit [FiniteDimensional ℝ E] in
private theorem diagOp_isSymmetric {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (w : Fin n → ℝ) :
    (diagOp b w).IsSymmetric := by
  intro u v
  simp only [diagOp, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    real_inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) u, real_inner_comm v (b i)]
  ring

omit [FiniteDimensional ℝ E] in
private theorem diagOp_comp {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (w₁ w₂ : Fin n → ℝ) :
    (diagOp b w₁).comp (diagOp b w₂) = diagOp b (fun i => w₁ i * w₂ i) := by
  apply b.toBasis.ext
  intro j
  simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, diagOp_apply_basis, map_smul,
    smul_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem diagOp_one {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    diagOp b (fun _ => 1) = LinearMap.id := by
  apply b.toBasis.ext
  intro j
  simp [OrthonormalBasis.coe_toBasis, diagOp_apply_basis]

/-- Every symmetric positive definite operator `A : E →ₗ[ℝ] E` on a finite-dimensional real inner
product space has a symmetric positive definite square root `C` (`C ∘ₗ C = A`) together with its
symmetric inverse `Cinv`. -/
theorem exists_posDef_sqrt_of_isSymmetric {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric)
    (hApos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫) :
    ∃ (C Cinv : E →ₗ[ℝ] E),
      C.IsSymmetric ∧ Cinv.IsSymmetric ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪C v, v⟫) ∧
      C.comp C = A ∧
      C.comp Cinv = LinearMap.id ∧
      Cinv.comp C = LinearMap.id := by
  let b := hA.eigenvectorBasis rfl
  let ev := hA.eigenvalues rfl
  have hev_pos : ∀ i, 0 < ev i := eigenvalues_pos_of_posDef hA hApos
  let w : Fin (Module.finrank ℝ E) → ℝ := fun i => Real.sqrt (ev i)
  let winv : Fin (Module.finrank ℝ E) → ℝ := fun i => (Real.sqrt (ev i))⁻¹
  let C : E →ₗ[ℝ] E := diagOp b w
  let Cinv : E →ₗ[ℝ] E := diagOp b winv
  have hC_sym : C.IsSymmetric := diagOp_isSymmetric b w
  have hCinv_sym : Cinv.IsSymmetric := diagOp_isSymmetric b winv
  have hCC : C.comp C = A := by
    apply b.toBasis.ext
    intro j
    simp only [LinearMap.comp_apply, OrthonormalBasis.coe_toBasis, C, diagOp_apply_basis,
      map_smul, smul_smul, w, Real.mul_self_sqrt (hev_pos j).le]
    exact (hA.apply_eigenvectorBasis rfl j).symm
  have hCCinv : C.comp Cinv = LinearMap.id := by
    rw [diagOp_comp]
    have h1 : (fun i => w i * winv i) = fun _ => (1 : ℝ) := by
      funext i; dsimp [w, winv]
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne'
    rw [h1, diagOp_one]
  have hCinvC : Cinv.comp C = LinearMap.id := by
    rw [diagOp_comp]
    have h1 : (fun i => winv i * w i) = fun _ => (1 : ℝ) := by
      funext i; dsimp [w, winv]
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hev_pos i)).ne'
    rw [h1, diagOp_one]
  have hC_pos : ∀ v : E, v ≠ 0 → 0 < ⟪C v, v⟫ := by
    intro v hv
    have hsum : ⟪C v, v⟫ = ∑ i, w i * ⟪b i, v⟫ ^ 2 := by
      simp only [C, diagOp, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ w i * ⟪b i, v⟫ ^ 2 := fun i _ =>
      mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hex : ∃ i ∈ Finset.univ, 0 < w i * ⟪b i, v⟫ ^ 2 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ i, ⟪b i, v⟫ = 0 := fun i => by
        have hle := hall i (Finset.mem_univ i)
        have hge := hnonneg i (Finset.mem_univ i)
        have heq0 : w i * ⟪b i, v⟫ ^ 2 = 0 := le_antisymm hle hge
        have hwpos : 0 < w i := Real.sqrt_pos.mpr (hev_pos i)
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp heq0).resolve_left hwpos.ne')
      have hv0 : v = 0 := by
        rw [← b.sum_repr v]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [b.repr_apply_apply, hzero i, zero_smul]
      exact hv hv0
    obtain ⟨i₀, hi₀, hpos₀⟩ := hex
    exact Finset.sum_pos' hnonneg ⟨i₀, hi₀, hpos₀⟩
  exact ⟨C, Cinv, hC_sym, hCinv_sym, hC_pos, hCC, hCCinv, hCinvC⟩

/-- **AGS Lemma 6.2.8 (p. 144)**: let `A, B : E →ₗ[ℝ] E` be symmetric linear operators on a
finite-dimensional real inner product space `E`, with `A` positive definite and `Ainv` its right
inverse (`A ∘ₗ Ainv = id`, automatically two-sided on finite-dimensional `E`). If `-B ≤ Ainv`
(`∀ v, -⟪B v, v⟫ ≤ ⟪Ainv v, v⟫`), then `I + A ∘ₗ B` is diagonalizable with nonnegative eigenvalues:
there exists a basis `w` of `E` and nonnegative scalars `μ : Fin (dim E) → ℝ` such that
`(I + AB)(w i) = μ i • w i`, `toMatrix w w (I + AB) = diagonal μ`, and every eigenvalue of `I + AB`
is nonnegative. -/
theorem diagonalizable_id_add_comp_of_posDef {A Ainv B : E →ₗ[ℝ] E}
    (hA : A.IsSymmetric) (hApos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫)
    (hAAinv : A.comp Ainv = LinearMap.id)
    (hB : B.IsSymmetric) (hBA : ∀ v : E, -⟪B v, v⟫ ≤ ⟪Ainv v, v⟫) :
    ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (μ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, ((LinearMap.id : E →ₗ[ℝ] E) + A.comp B) (w i) = μ i • w i) ∧
      LinearMap.toMatrix w w ((LinearMap.id : E →ₗ[ℝ] E) + A.comp B) = Matrix.diagonal μ ∧
      (∀ r : ℝ, Module.End.HasEigenvalue ((LinearMap.id : E →ₗ[ℝ] E) + A.comp B) r → 0 ≤ r) := by
  obtain ⟨C, Cinv, hC_sym, hCinv_sym, -, hCC, hCCinv, hCinvC⟩ :=
    exists_posDef_sqrt_of_isSymmetric hA hApos
  -- Note `Ainv = Cinv ∘ₗ Cinv` by uniqueness of the inverse of `A = C ∘ₗ C`.
  have hCinvC_apply : ∀ y, Cinv (C y) = y := fun y => by
    simpa [LinearMap.comp_apply] using LinearMap.congr_fun hCinvC y
  have hAinv_eq : Ainv = Cinv.comp Cinv := by
    ext v
    have h1 : A (Ainv v) = v := LinearMap.congr_fun hAAinv v
    have h2 : C (C (Ainv v)) = v := by
      simpa [LinearMap.comp_apply] using (LinearMap.congr_fun hCC (Ainv v)).trans h1
    calc Ainv v = Cinv (C (Ainv v)) := (hCinvC_apply (Ainv v)).symm
      _ = Cinv (Cinv (C (C (Ainv v)))) := by rw [hCinvC_apply (C (Ainv v))]
      _ = Cinv (Cinv v) := by rw [h2]
  -- Let `T = I + A B` and `S = I + C B C`. Then `S` is symmetric and positive semidefinite.
  let T : E →ₗ[ℝ] E := LinearMap.id + A.comp B
  let S : E →ₗ[ℝ] E := LinearMap.id + C.comp (B.comp C)
  have hS_sym : S.IsSymmetric := by
    intro u v
    simp only [S, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      inner_add_left, inner_add_right]
    congr 1
    rw [hC_sym, hB, ← hC_sym]
  have hS_psd : ∀ ξ : E, 0 ≤ ⟪S ξ, ξ⟫ := by
    intro ξ
    simp only [S, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, inner_add_left]
    have h1 : ⟪C (B (C ξ)), ξ⟫ = ⟪B (C ξ), C ξ⟫ := hC_sym (B (C ξ)) ξ
    have h2 : -⟪B (C ξ), C ξ⟫ ≤ ⟪Ainv (C ξ), C ξ⟫ := hBA (C ξ)
    have h3 : ⟪Ainv (C ξ), C ξ⟫ = ⟪ξ, ξ⟫ := by
      rw [hAinv_eq, LinearMap.comp_apply]
      have hCinvC_ξ : Cinv (C ξ) = ξ := by
        simpa using LinearMap.congr_fun hCinvC ξ
      rw [hCinvC_ξ, hCinv_sym, hCinvC_ξ]
    linarith
  -- Similarity: `T ∘ₗ C = C ∘ₗ S`.
  have hsim : T.comp C = C.comp S := by
    ext v
    simp only [T, S, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add]
    congr 1
    have hCCv : C (C (B (C v))) = A (B (C v)) := by
      simpa using LinearMap.congr_fun hCC (B (C v))
    exact hCCv.symm
  -- Orthonormal eigenbasis of `S`.
  let u := hS_sym.eigenvectorBasis rfl
  let μ := hS_sym.eigenvalues rfl
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i => by
    have hpsd := hS_psd (u i)
    have happ : S (u i) = μ i • u i := hS_sym.apply_eigenvectorBasis rfl i
    rw [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, u.orthonormal.1 i, one_pow,
      mul_one] at hpsd
    exact hpsd
  -- Transport `u` along the linear equivalence `C`.
  let eC : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap C Cinv hCCinv hCinvC
  let w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := u.toBasis.map eC
  have hw_apply : ∀ i, w i = C (u i) := fun i => by
    simp [w, eC, OrthonormalBasis.coe_toBasis]
  have hw_eig : ∀ i, T (w i) = μ i • w i := fun i => by
    rw [hw_apply i]
    have h1 : T (C (u i)) = C (S (u i)) := LinearMap.congr_fun hsim (u i)
    rw [h1, hS_sym.apply_eigenvectorBasis rfl i, map_smul]
    rfl
  have hmat : LinearMap.toMatrix w w T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, hw_eig j, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hall_eig : ∀ r : ℝ, Module.End.HasEigenvalue T r → 0 ≤ r := by
    intro r hr
    obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hCv_ne : Cinv v ≠ 0 := by
      intro h0
      have : v = 0 := by
        calc v = C (Cinv v) := (LinearMap.congr_fun hCCinv v).symm
          _ = C 0 := by rw [h0]
          _ = 0 := map_zero C
      exact hv_ne this
    have hSv : S (Cinv v) = r • Cinv v := by
      have h1 : C (S (Cinv v)) = T (C (Cinv v)) :=
        (LinearMap.congr_fun hsim (Cinv v)).symm
      have hCCinv_v : C (Cinv v) = v := LinearMap.congr_fun hCCinv v
      rw [hCCinv_v, hv.apply_eq_smul] at h1
      calc S (Cinv v) = Cinv (C (S (Cinv v))) := (LinearMap.congr_fun hCinvC _).symm
        _ = Cinv (r • v) := by rw [h1]
        _ = r • Cinv v := map_smul Cinv r v
    have hpsd := hS_psd (Cinv v)
    rw [hSv, real_inner_smul_left, real_inner_self_eq_norm_sq] at hpsd
    have hnorm_pos : 0 < ‖Cinv v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hCv_ne)
    exact nonneg_of_mul_nonneg_left hpsd hnorm_pos
  exact ⟨w, μ, hμ_nonneg, hw_eig, hmat, hall_eig⟩

/-- **AGS Lemma 6.2.8 (continuous linear map form)**: for symmetric `A, B : E →L[ℝ] E` with `A`
positive definite and inverse `Ainv : E →L[ℝ] E` satisfying `-B ≤ Ainv`, `I + A ∘L B` is
diagonalizable with nonnegative eigenvalues. -/
theorem diagonalizable_id_add_comp_clm {A Ainv B : E →L[ℝ] E}
    (hA : A.toLinearMap.IsSymmetric) (hApos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫)
    (hAAinv : A.comp Ainv = ContinuousLinearMap.id ℝ E)
    (hB : B.toLinearMap.IsSymmetric) (hBA : ∀ v : E, -⟪B v, v⟫ ≤ ⟪Ainv v, v⟫) :
    ∃ (w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (μ : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, (ContinuousLinearMap.id ℝ E + A.comp B) (w i) = μ i • w i) ∧
      LinearMap.toMatrix w w (ContinuousLinearMap.id ℝ E + A.comp B).toLinearMap =
        Matrix.diagonal μ ∧
      (∀ r : ℝ,
        Module.End.HasEigenvalue (ContinuousLinearMap.id ℝ E + A.comp B).toLinearMap r → 0 ≤ r) := by
  have h1 : A.toLinearMap.comp Ainv.toLinearMap = LinearMap.id := by
    ext v; exact congrArg (fun f : E →L[ℝ] E => f v) hAAinv
  exact diagonalizable_id_add_comp_of_posDef hA hApos h1 hB hBA

end MatrixDiagonalizable

end GradientFlows
