module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch5.WeakHilbert
public import GradientFlows.Ch7.Wasserstein
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# AGS Chapter 8: the duality map, time-dependent test functions and the continuity equation

The shared definitions of Chapter 8.

* `hilbertDualityMap p v = ‖v‖^(p−2) • v`, the book's `j_p` (8.3.1) on a real inner product space, with
  `‖j_p v‖ = ‖v‖^(p−1)`, `⟨j_p v, v⟩ = ‖v‖^p`, `‖j_p v‖^q = ‖v‖^p`, `j_q ∘ j_p = id` for conjugate exponents
  ((8.3.3)–(8.3.4)) and the subgradient inequality (8.3.5).
* `CylindricalTimeFun X I`: the test functions `φ(x, t) = ψ(π x, t)` with `π ∈ Π_d(X)` and
  `ψ ∈ C_c^∞(ℝᵈ × ℝ)` whose support projects into `I` (the book's `Cyl(X × I)`, p. 183), with the time
  derivative `timeDeriv` and the spatial gradient `spaceGrad`; every time slice is a `CylindricalFun`.
* `IsContinuityEq μ v I`: `∂_t μ_t + ∇ · (v_t μ_t) = 0` in the sense of distributions, (8.1.3) and (8.3.8).
  The velocity is Borel, `t ↦ μ_t` is Borel, and `∫∫ ‖v_t‖ dμ_t dt` is finite on compact subsets of `I`.
  Global integrability, such as (8.1.2) or `‖v_t‖_{Lᵖ(μ_t)} ∈ L¹(I)`, is a separate hypothesis of each
  theorem.
* `IsDivFree μ w`: `∇ · (w μ) = 0` against cylindrical functions.
* `CylindricalTimeFun.hasDerivAt_comp` (chain rule along a curve), `continuous_spaceGrad`,
  `exists_bound_spaceGrad`, `exists_lipschitz`; `AbsolutelyContinuousOnInterval.of_dist_le`.
* `isContinuityEq_dirac`: a Dirac mass moving with constant velocity solves the equation. This checks that
  the definition is not vacuous.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace GradientFlows

/-! ### The duality map `j_p` -/

section Duality

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The duality map `j_p(v) = ‖v‖^(p−2) v` of (8.3.1), the gradient of `‖·‖^p / p`. It is `0` at `0`. -/
noncomputable def hilbertDualityMap (p : ℝ) (v : X) : X := ‖v‖ ^ (p - 2) • v

@[simp]
theorem hilbertDualityMap_zero (p : ℝ) : hilbertDualityMap p (0 : X) = 0 := by
  simp [hilbertDualityMap]

theorem norm_hilbertDualityMap {p : ℝ} (hp : 1 < p) (v : X) :
    ‖hilbertDualityMap p v‖ = ‖v‖ ^ (p - 1) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [hilbertDualityMap, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _),
      ← Real.rpow_add_one h0.ne']
    congr 1
    ring

theorem inner_hilbertDualityMap_self {p : ℝ} (hp : 0 < p) (v : X) :
    ⟪hilbertDualityMap p v, v⟫ = ‖v‖ ^ p := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Real.zero_rpow hp.ne']
  · have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [hilbertDualityMap, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ← Real.rpow_natCast, ← Real.rpow_add h0]
    congr 1
    push_cast
    ring

/-- (8.3.3): `‖j_p v‖^q = ‖v‖^p`. -/
theorem norm_hilbertDualityMap_rpow {p q : ℝ} (hpq : p.HolderConjugate q) (v : X) :
    ‖hilbertDualityMap p v‖ ^ q = ‖v‖ ^ p := by
  rw [norm_hilbertDualityMap hpq.lt, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]

/-- (8.3.4): `j_q ∘ j_p = id` for conjugate exponents. -/
theorem hilbertDualityMap_hilbertDualityMap {p q : ℝ} (hpq : p.HolderConjugate q) (v : X) :
    hilbertDualityMap q (hilbertDualityMap p v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have he : (p - 1) * (q - 2) + (p - 2) = 0 := by
      have := hpq.sub_one_mul_conj
      linear_combination this
    rw [hilbertDualityMap, norm_hilbertDualityMap hpq.lt, hilbertDualityMap, smul_smul,
      ← Real.rpow_mul h0.le, ← Real.rpow_add h0, he, Real.rpow_zero, one_smul]

/-- (8.3.5), pointwise: `⟨j_p w, v − w⟩ ≤ ‖v‖^p / p − ‖w‖^p / p`, i.e. `j_p w` is a subgradient of
`‖·‖^p / p` at `w`. -/
theorem inner_hilbertDualityMap_sub_le {p q : ℝ} (hpq : p.HolderConjugate q) (v w : X) :
    ⟪hilbertDualityMap p w, v - w⟫ ≤ ‖v‖ ^ p / p - ‖w‖ ^ p / p := by
  have h1 : ⟪hilbertDualityMap p w, v⟫ ≤ ‖v‖ * ‖hilbertDualityMap p w‖ := by
    rw [mul_comm]
    exact real_inner_le_norm _ _
  have h2 := Real.young_inequality_of_nonneg (norm_nonneg v)
    (norm_nonneg (hilbertDualityMap p w)) hpq
  rw [norm_hilbertDualityMap_rpow hpq] at h2
  rw [inner_sub_right, inner_hilbertDualityMap_self hpq.pos]
  have hq : ‖w‖ ^ p / q = ‖w‖ ^ p - ‖w‖ ^ p / p := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hpq.one_sub_inv]
    ring
  linarith

theorem measurable_hilbertDualityMap [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (p : ℝ) : Measurable (hilbertDualityMap (X := X) p) :=
  (measurable_norm.pow_const (p - 2)).smul measurable_id

theorem continuous_hilbertDualityMap {p : ℝ} (hp : 1 < p) :
    Continuous (hilbertDualityMap (X := X) p) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · rw [ContinuousAt, hilbertDualityMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_hilbertDualityMap hp]
    have h : Tendsto (fun x : X ↦ ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : X))
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
      h.rpow_const (Or.inr (by linarith : 0 ≤ p - 1))
  · exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hv))).smul
      continuousAt_id

end Duality

/-! ### Time-dependent cylindrical test functions -/

section Cylindrical

variable (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The test functions `Cyl(X × I)` of p. 183: `φ(x, t) = ψ(π x, t)` with `π ∈ Π_d(X)` and
`ψ ∈ C_c^∞(ℝᵈ × ℝ)` whose support projects into `I`. -/
structure CylindricalTimeFun (I : Set ℝ) where
  /-- Dimension `d` of the target Euclidean space `ℝᵈ`. -/
  dim : ℕ
  /-- The orthonormal projection `π ∈ Π_d(X)`. -/
  proj : OrthonormalProj dim X
  /-- The profile `ψ ∈ C_c^∞(ℝᵈ × ℝ)`. -/
  profile : EuclideanSpace ℝ (Fin dim) × ℝ → ℝ
  smooth : ContDiff ℝ ∞ profile
  hasCompactSupport : HasCompactSupport profile
  /-- The time support of `ψ` lies in `I`. -/
  tsupport_subset : Prod.snd '' tsupport profile ⊆ I

namespace CylindricalTimeFun

variable {X} {I : Set ℝ} (φ : CylindricalTimeFun X I)

/-- `φ(x, t) = ψ(π x, t)`. -/
noncomputable def toFun (x : X) (t : ℝ) : ℝ := φ.profile (φ.proj.toCLM x, t)

noncomputable instance : CoeFun (CylindricalTimeFun X I) (fun _ ↦ X → ℝ → ℝ) := ⟨toFun⟩

theorem coe_apply (x : X) (t : ℝ) : φ x t = φ.profile (φ.proj.toCLM x, t) := rfl

/-- The time derivative `∂_t φ(x, t)`. -/
noncomputable def timeDeriv (x : X) (t : ℝ) : ℝ :=
  fderiv ℝ φ.profile (φ.proj.toCLM x, t) (0, 1)

/-- The spatial gradient `∇_x φ(x, t) = π*(∇_y ψ(π x, t))`. -/
noncomputable def spaceGrad (x : X) (t : ℝ) : X :=
  φ.proj.adjoint (gradient (fun y ↦ φ.profile (y, t)) (φ.proj.toCLM x))

/-- The time support `K = π₂(supp ψ)`: compact and contained in `I`. -/
def timeSupport : Set ℝ := Prod.snd '' tsupport φ.profile

theorem isCompact_timeSupport : IsCompact φ.timeSupport :=
  φ.hasCompactSupport.image continuous_snd

theorem timeSupport_subset : φ.timeSupport ⊆ I := φ.tsupport_subset

theorem notMem_tsupport {y : EuclideanSpace ℝ (Fin φ.dim)} {t : ℝ} (ht : t ∉ φ.timeSupport) :
    (y, t) ∉ tsupport φ.profile := fun h ↦ ht ⟨(y, t), h, rfl⟩

theorem contDiff_slice (t : ℝ) : ContDiff ℝ ∞ (fun y ↦ φ.profile (y, t)) :=
  φ.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem hasCompactSupport_slice (t : ℝ) : HasCompactSupport (fun y ↦ φ.profile (y, t)) := by
  refine HasCompactSupport.intro' (φ.hasCompactSupport.image continuous_fst)
    (φ.hasCompactSupport.image continuous_fst).isClosed fun y hy ↦ ?_
  exact image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨(y, t), h, rfl⟩

/-- The slice `x ↦ φ(x, t)` is a cylindrical function. -/
noncomputable def slice (t : ℝ) : CylindricalFun X where
  dim := φ.dim
  proj := φ.proj
  profile := fun y ↦ φ.profile (y, t)
  smooth := φ.contDiff_slice t
  hasCompactSupport := φ.hasCompactSupport_slice t

theorem slice_apply (t : ℝ) (x : X) : φ.slice t x = φ x t := rfl

theorem hasGradientAt_spaceGrad [CompleteSpace X] (x : X) (t : ℝ) :
    HasGradientAt (fun y ↦ φ y t) (φ.spaceGrad x t) x :=
  (φ.slice t).hasGradientAt x

theorem gradient_slice [CompleteSpace X] (t : ℝ) (x : X) :
    gradient (φ.slice t : X → ℝ) x = φ.spaceGrad x t :=
  (φ.slice t).gradient_eq x

theorem hasDerivAt_timeDeriv (x : X) (t : ℝ) :
    HasDerivAt (fun s ↦ φ x s) (φ.timeDeriv x t) t := by
  have hψ : HasFDerivAt φ.profile (fderiv ℝ φ.profile (φ.proj.toCLM x, t)) (φ.proj.toCLM x, t) :=
    (φ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ ↦ (φ.proj.toCLM x, s)) (0, 1) t :=
    (hasDerivAt_const t _).prodMk (hasDerivAt_id t)
  exact hψ.comp_hasDerivAt t hc

theorem timeDeriv_eq_zero {x : X} {t : ℝ} (ht : t ∉ φ.timeSupport) : φ.timeDeriv x t = 0 := by
  have : fderiv ℝ φ.profile (φ.proj.toCLM x, t) = 0 :=
    Function.notMem_support.1 fun h ↦ φ.notMem_tsupport ht (support_fderiv_subset ℝ h)
  simp [timeDeriv, this]

theorem apply_eq_zero {x : X} {t : ℝ} (ht : t ∉ φ.timeSupport) : φ x t = 0 := by
  show φ.profile (φ.proj.toCLM x, t) = 0
  exact image_eq_zero_of_notMem_tsupport (φ.notMem_tsupport ht)

theorem spaceGrad_eq_zero {x : X} {t : ℝ} (ht : t ∉ φ.timeSupport) : φ.spaceGrad x t = 0 := by
  have hsupp : tsupport (fun y ↦ φ.profile (y, t)) ⊆ (fun y ↦ (y, t)) ⁻¹' tsupport φ.profile :=
    tsupport_comp_subset_preimage φ.profile (continuous_id.prodMk continuous_const)
  have hf : fderiv ℝ (fun y ↦ φ.profile (y, t)) (φ.proj.toCLM x) = 0 :=
    Function.notMem_support.1 fun h ↦ φ.notMem_tsupport ht (hsupp (support_fderiv_subset ℝ h))
  have hd : HasFDerivAt (fun y ↦ φ.profile (y, t))
      (0 : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] ℝ) (φ.proj.toCLM x) := by
    rw [← hf]
    exact ((φ.contDiff_slice t).differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [spaceGrad, hd.hasGradientAt.gradient, map_zero, map_zero]

theorem continuous_timeDeriv : Continuous fun z : X × ℝ ↦ φ.timeDeriv z.1 z.2 := by
  have h := φ.smooth.continuous_fderiv (by simp)
  exact (h.comp ((φ.proj.toCLM.continuous.comp continuous_fst).prodMk continuous_snd)).clm_apply
    continuous_const

theorem exists_bound_timeDeriv : ∃ C, ∀ x t, |φ.timeDeriv x t| ≤ C := by
  obtain ⟨C, hC⟩ := (φ.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨C, fun x t ↦ ?_⟩
  calc |φ.timeDeriv x t| ≤ ‖fderiv ℝ φ.profile (φ.proj.toCLM x, t)‖ * ‖((0, 1) :
        EuclideanSpace ℝ (Fin φ.dim) × ℝ)‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * 1 := mul_le_mul (hC _) (by simp only [Prod.norm_def, norm_zero, norm_one]; norm_num)
        (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
    _ = C := mul_one C

end CylindricalTimeFun

end Cylindrical

/-! ### Gradient formula, bounds, chain rule and Lipschitz bound for test functions -/

section CylindricalMore

namespace CylindricalTimeFun

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {I : Set ℝ}
  (φ : CylindricalTimeFun X I)

/-- `∇_x φ(x, t) = π*(toDual⁻¹(Dψ(π x, t) ∘ ι₁))`. -/
theorem spaceGrad_eq (x : X) (t : ℝ) : φ.spaceGrad x t =
    φ.proj.adjoint ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin φ.dim))).symm
      ((fderiv ℝ φ.profile (φ.proj.toCLM x, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin φ.dim)) ℝ))) := by
  have hψ : HasFDerivAt φ.profile (fderiv ℝ φ.profile (φ.proj.toCLM x, t)) (φ.proj.toCLM x, t) :=
    (φ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ φ.profile (y, t))
      ((fderiv ℝ φ.profile (φ.proj.toCLM x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ))
      (φ.proj.toCLM x) :=
    HasFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin φ.dim) ↦ (y, t)) _ hψ
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  rw [spaceGrad, hs.hasGradientAt.gradient]

theorem continuous_spaceGrad : Continuous fun z : X × ℝ ↦ φ.spaceGrad z.1 z.2 := by
  simp_rw [spaceGrad_eq]
  have h := φ.smooth.continuous_fderiv (by simp)
  exact φ.proj.adjoint.continuous.comp ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
    ((h.comp ((φ.proj.toCLM.continuous.comp continuous_fst).prodMk continuous_snd)).clm_comp
      continuous_const))

theorem exists_bound_spaceGrad : ∃ C, ∀ x t, ‖φ.spaceGrad x t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (φ.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨C, fun x t ↦ ?_⟩
  rw [spaceGrad_eq, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map]
  calc ‖(fderiv ℝ φ.profile (φ.proj.toCLM x, t)).comp (ContinuousLinearMap.inl ℝ _ ℝ)‖
      ≤ ‖fderiv ℝ φ.profile (φ.proj.toCLM x, t)‖ * ‖ContinuousLinearMap.inl ℝ
          (EuclideanSpace ℝ (Fin φ.dim)) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C * 1 := mul_le_mul (hC _) (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hC 0))
    _ = C := mul_one C

/-- **Chain rule along a curve**: `d/ds φ(c(s), s) = ∂_t φ + ⟨c′, ∇_x φ⟩`. -/
theorem hasDerivAt_comp [CompleteSpace X] {c : ℝ → X} {c' : X} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ φ (c s) s) (φ.timeDeriv (c t) t + ⟪c', φ.spaceGrad (c t) t⟫) t := by
  set π := φ.proj.toCLM
  set z : EuclideanSpace ℝ (Fin φ.dim) × ℝ := (π (c t), t)
  set L := fderiv ℝ φ.profile z
  have hψ : HasFDerivAt φ.profile L z :=
    (φ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcc : HasDerivAt (fun s : ℝ ↦ (π (c s), s)) (π c', 1) t :=
    (π.hasFDerivAt.comp_hasDerivAt t hc).prodMk (hasDerivAt_id t)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (π (c s), s)) t hψ hcc
  refine h.congr_deriv ?_
  have hsplit : ((π c', 1) : EuclideanSpace ℝ (Fin φ.dim) × ℝ) = (0, 1) + (π c', 0) := by simp
  rw [hsplit, map_add]
  congr 1
  have hslice : HasFDerivAt (fun y ↦ φ.profile (y, t)) (L.comp (ContinuousLinearMap.inl ℝ _ ℝ))
      (π (c t)) :=
    HasFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin φ.dim) ↦ (y, t)) (π (c t)) hψ
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  rw [CylindricalTimeFun.spaceGrad, ← φ.proj.inner_toCLM_eq, real_inner_comm,
    hslice.hasGradientAt.gradient]
  simp [π]

/-- Test functions are Lipschitz in `(x, t)`. -/
theorem exists_lipschitz : ∃ L, 0 ≤ L ∧ ∀ x x' t t', |φ x t - φ x' t'| ≤ L * (‖x - x'‖ + |t - t'|) := by
  obtain ⟨C, hC⟩ := φ.smooth.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  refine ⟨C, C.2, fun x x' t t' ↦ ?_⟩
  rw [← Real.dist_eq]
  refine (hC.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ C.2)
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, ← map_sub]
  exact max_le ((φ.proj.norm_toCLM_le _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    (le_add_of_nonneg_left (norm_nonneg _))

end CylindricalTimeFun

end CylindricalMore

/-- A function dominated by an absolutely continuous one is absolutely continuous. -/
theorem AbsolutelyContinuousOnInterval.of_dist_le {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : ℝ → Y} {g : ℝ → Z} {a b K : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b, dist (f s) (f t) ≤ K * dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f a b := by
  apply squeeze_zero' ?_ ?_ (by simpa using Tendsto.const_mul K hg)
  · exact .of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with (n, I) hnI
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ h _ (hnI.left i hi).left _ (hnI.left i hi).right


/-! ### The continuity equation -/

section ContinuityEquation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]

/-- **The continuity equation** `∂_t μ_t + ∇ · (v_t μ_t) = 0` in `X × I`, in the sense of
distributions ((8.1.3) in `ℝᵈ`, (8.3.8) in `X`): the velocity `(t, x) ↦ v_t(x)` is Borel, `t ↦ μ_t` is
Borel, `∫∫ ‖v_t‖ dμ_t dt` is finite on every compact `K ⊆ I`, and
`∫_I ∫ (∂_t φ + ⟨v_t, ∇_x φ⟩) dμ_t dt = 0` for every `φ ∈ Cyl(X × I)`. -/
structure IsContinuityEq (μ : ℝ → ProbabilityMeasure X) (v : ℝ → X → X) (I : Set ℝ) : Prop where
  measurable_law : Measurable fun t ↦ (μ t : Measure X)
  measurable_vel : Measurable fun z : ℝ × X ↦ v z.1 z.2
  lintegral_lt_top : ∀ K ⊆ I, IsCompact K →
    ∫⁻ t in K, ∫⁻ x, ‖v t x‖ₑ ∂(μ t : Measure X) < (⊤ : ℝ≥0∞)
  weak : ∀ φ : CylindricalTimeFun X I,
    ∫ t in I, ∫ x, (φ.timeDeriv x t + ⟪v t x, φ.spaceGrad x t⟫) ∂(μ t : Measure X) = 0

/-- `∇ · (w μ) = 0` in the duality with cylindrical functions (Lemma 8.4.2, Proposition 8.4.3):
`w` is `μ`-integrable and `∫ ⟨∇φ, w⟩ dμ = 0` for every `φ ∈ Cyl(X)`. -/
def IsDivFree [CompleteSpace X] (μ : Measure X) (w : X → X) : Prop :=
  Integrable w μ ∧ ∀ φ : CylindricalFun X, ∫ x, ⟪gradient (φ : X → ℝ) x, w x⟫ ∂μ = 0

/-! ### A check of the definition: a moving Dirac mass -/

variable [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Along `t ↦ x₀ + t v₀`, the derivative of `φ(x₀ + t v₀, t)` is `∂_t φ + ⟨v₀, ∇_x φ⟩`. -/
theorem CylindricalTimeFun.hasDerivAt_along {I : Set ℝ} (φ : CylindricalTimeFun X I)
    (x₀ v₀ : X) (t : ℝ) :
    HasDerivAt (fun s ↦ φ (x₀ + s • v₀) s)
      (φ.timeDeriv (x₀ + t • v₀) t + ⟪v₀, φ.spaceGrad (x₀ + t • v₀) t⟫) t := by
  set π := φ.proj.toCLM
  set z : EuclideanSpace ℝ (Fin φ.dim) × ℝ := (π (x₀ + t • v₀), t)
  set L := fderiv ℝ φ.profile z
  have hψ : HasFDerivAt φ.profile L z :=
    (φ.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ ↦ (π (x₀ + s • v₀), s)) (π v₀, 1) t := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
    have : HasDerivAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ t := by
      have h0 := ((hasDerivAt_id t).smul_const v₀).const_add x₀
      rw [one_smul] at h0
      exact h0
    exact π.hasFDerivAt.comp_hasDerivAt t this
  have h := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (π (x₀ + s • v₀), s)) t hψ hc
  refine h.congr_deriv ?_
  -- `L (π v₀, 1) = L (0, 1) + L (π v₀, 0)` and `L (π v₀, 0) = ⟨v₀, ∇_x φ⟩`
  have hsplit : ((π v₀, 1) : EuclideanSpace ℝ (Fin φ.dim) × ℝ) = (0, 1) + (π v₀, 0) := by simp
  rw [hsplit, map_add]
  congr 1
  have hslice : HasFDerivAt (fun y ↦ φ.profile (y, t)) (L.comp (ContinuousLinearMap.inl ℝ _ ℝ))
      (π (x₀ + t • v₀)) :=
    HasFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin φ.dim) ↦ (y, t)) (π (x₀ + t • v₀)) hψ
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
  rw [CylindricalTimeFun.spaceGrad, ← φ.proj.inner_toCLM_eq, real_inner_comm,
    hslice.hasGradientAt.gradient]
  simp [π]

/-- **A Dirac mass moving with constant velocity solves the continuity equation**:
`μ_t = δ_{x₀ + t v₀}` and `v_t ≡ v₀`, on any `I ⊆ ℝ`. -/
theorem isContinuityEq_dirac (I : Set ℝ) (x₀ v₀ : X) :
    IsContinuityEq (fun t ↦ ⟨Measure.dirac (x₀ + t • v₀), inferInstance⟩) (fun _ _ ↦ v₀) I where
  measurable_law := Measure.measurable_dirac.comp (by fun_prop)
  measurable_vel := measurable_const
  lintegral_lt_top K _ hK := by
    simpa [lintegral_const] using
      ENNReal.mul_lt_top (enorm_lt_top (x := v₀)) (hK.measure_lt_top (μ := volume))
  weak φ := by
    set g : ℝ → ℝ := fun s ↦ φ (x₀ + s • v₀) s
    set g' : ℝ → ℝ := fun t ↦ φ.timeDeriv (x₀ + t • v₀) t + ⟪v₀, φ.spaceGrad (x₀ + t • v₀) t⟫
    have hK := φ.isCompact_timeSupport
    have hg' : ∀ t ∉ φ.timeSupport, g' t = 0 := fun t ht ↦ by
      simp [g', φ.timeDeriv_eq_zero ht, φ.spaceGrad_eq_zero ht]
    have hg : ∀ t ∉ φ.timeSupport, g t = 0 := fun t ht ↦ φ.apply_eq_zero ht
    have hderiv : ∀ t, HasDerivAt g (g' t) t := φ.hasDerivAt_along x₀ v₀
    have hgs : ContDiff ℝ (⊤ : ℕ∞) g :=
      φ.smooth.comp ((φ.proj.toCLM.contDiff.comp (contDiff_const.add
        (contDiff_id.smul contDiff_const))).prodMk contDiff_id)
    have hcont' : Continuous g' := by
      have h := hgs.continuous_deriv (by simp)
      rwa [show deriv g = g' from funext fun t ↦ (hderiv t).deriv] at h
    have hint' : Integrable g' := hcont'.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hg')
    have hint : Integrable g := hgs.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK hg)
    simp only [ProbabilityMeasure.coe_mk, integral_dirac]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦
      hg' t fun h ↦ ht (φ.timeSupport_subset h)]
    exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint' hint

end ContinuityEquation

end GradientFlows
