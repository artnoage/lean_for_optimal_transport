module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# Weak topology, weighted weak norm, and cylindrical functions on a Hilbert space

Formalisation of Section 5.1.2 (pp. 113–114, equation `(5.1.27)`, Definition 5.1.11,
equations `(5.1.28)`–`(5.1.30)`) of Ambrosio, Gigli and Savaré, *Gradient Flows in Metric Spaces
and in the Space of Probability Measures*, second edition (2008). Written by antigravity.

## Main definitions

* `WeakNormData ι X`: an orthonormal basis of a real Hilbert space `X` together with strictly
  positive `ℓ²`-summable weights. For `ι = ℕ`, `WeakNormData.standard` uses weights `1 / (n + 1)`
  as in `(5.1.27)`.
* `WeakNormSpace d`: the underlying vector space of `X` equipped with the pre-Hilbertian norm
  `‖x‖_ϖ² = ∑' i, (d.weight i)^2 * ⟪x, d.basis i⟫^2`. The map `d.toL2 : X →L[ℝ] ℓ²(ι, ℝ)` is a
  continuous linear embedding from the strong Hilbert space `X`, whereas
  `WeakNormSpace.toL2Isometry d : WeakNormSpace d →ₗᵢ[ℝ] ℓ²(ι, ℝ)` is a linear isometry.
* `OrthonormalProj d X`: finite-rank orthonormal projections `π ∈ Π_d(X)` (`(5.1.28)`), their
  isometric adjoints `π*` (`(5.1.29)`), and the orthogonal projections `π̂ = π* ∘ π` (`(5.1.30)`).
* `CylindricalFun X`: cylindrical functions `φ = ψ ∘ π ∈ Cyl(X)` whose finite-dimensional
  profile `ψ ∈ C_c^∞(ℝ^d)` is smooth with compact support (note that `φ : X → ℝ` itself need not
  have compact support when `ker π ≠ 0`, even in finite dimension; full-rank cylinders in finite
  dimension give precisely `C_c^∞(X)`).

## Main results

* `WeakNormData.homeomorphOn_of_isBounded`: the weak topology `WeakSpace ℝ X` and the weighted
  weak norm topology `WeakNormSpace d` coincide on every norm-bounded subset of `X`.
* `WeakNormData.tendsto_of_tendsto_weakSpace` and `WeakNormData.isCompact_of_isCompact_weakSpace`:
  sequential continuity from the weak topology to `WeakNormSpace d` and compactness transfer
  (every weakly compact set is norm-bounded by Banach–Steinhaus and hence `ϖ`-compact).
* `WeakNormData.borel_eq_strong` and `weakSpace_borel_eq_strong`: on a separable real Hilbert
  space, the strong, weak, and `ϖ` Borel σ-algebras all coincide.
* `CylindricalFun.exists_lipschitzWith`, `CylindricalFun.hasGradientAt`,
  `CylindricalFun.gradient_eq`, `CylindricalFun.continuous_weakSpace`, and
  `CylindricalFun.continuous_weakNorm`: regularity, Lipschitzness, gradient formula
  `∇(ψ ∘ π) = π* ∘ ∇ψ ∘ π`, and weak/`ϖ` continuity of cylindrical functions.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

/-! ### Section 1: Weighted weak norm on a real Hilbert space -/

section WeakNorm

variable {ι : Type*} {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Data defining a weighted pre-Hilbertian weak norm on a real Hilbert space `X`:
an orthonormal Hilbert basis together with strictly positive `ℓ²`-summable weights. -/
structure WeakNormData (ι : Type*) (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] where
  /-- Orthonormal Hilbert basis of `X`. -/
  basis : HilbertBasis ι ℝ X
  /-- Positive weights for the coordinates. -/
  weight : ι → ℝ
  /-- Every weight is strictly positive, ensuring definiteness of the weighted norm. -/
  weight_pos : ∀ i, 0 < weight i
  /-- Square-summability of the weights. -/
  summable_weight_sq : Summable (fun i => weight i ^ 2)

/-- The canonical weighted weak norm data `(5.1.27)` associated to a countable Hilbert basis
`b : HilbertBasis ℕ ℝ X`, with weights `weight n = 1 / (n + 1)`. -/
noncomputable def WeakNormData.standard (b : HilbertBasis ℕ ℝ X) : WeakNormData ℕ X where
  basis := b
  weight n := 1 / ((n : ℝ) + 1)
  weight_pos n := by positivity
  summable_weight_sq := by
    have h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℕ))) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) :=
      (summable_nat_add_iff 1).2 h
    refine hshift.congr (fun n => ?_)
    push_cast
    rw [one_div_pow]

/-- Any orthonormal family in a separable inner product space is countable. -/
theorem orthonormal_countable_of_separableSpace {α : Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SeparableSpace E]
    {v : α → E} (hv : Orthonormal ℝ v) : Countable α := by
  have hpair : Pairwise (fun i j : α =>
      Disjoint (Metric.ball (v i) (1 / 2)) (Metric.ball (v j) (1 / 2))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [Metric.mem_ball] at hxi hxj
    have hdist_sq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
      ring
    have hdist : dist (v i) (v j) = √2 := by
      rw [← Real.sqrt_sq (dist_nonneg (x := v i) (y := v j)), hdist_sq]
    have htri : dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
    rw [dist_comm (v i) x] at htri
    have hlt : dist (v i) (v j) < 1 := by linarith
    rw [hdist] at hlt
    have h1 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact hpair.countable_of_isOpen_disjoint
    (fun _ => Metric.isOpen_ball) (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

/-- Every separable real Hilbert space admits a countable `WeakNormData` (uniformly covering
both finite- and infinite-dimensional separable Hilbert spaces). -/
theorem exists_weakNormData.{u} (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [SeparableSpace X] :
    ∃ (ι : Type u) (_ : Countable ι), Nonempty (WeakNormData ι X) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := X)
  have hw_count : Countable ↥w := orthonormal_countable_of_separableSpace b.orthonormal
  let enc : Encodable ↥w := Encodable.ofCountable ↥w
  let e : ↥w → ℕ := enc.encode
  have he_inj : Function.Injective e := enc.encode_injective
  have hsum_nat : Summable (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (2 : ℕ))) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    refine ((summable_nat_add_iff 1).2 h).congr (fun n => ?_)
    push_cast
    rw [one_div_pow]
  refine ⟨↥w, hw_count, ⟨⟨b, fun i => 1 / ((e i : ℝ) + 1), fun i => by positivity, ?_⟩⟩⟩
  exact hsum_nat.comp_injective he_inj

namespace WeakNormData

variable (d : WeakNormData ι X)

/-- Summability of the weighted squared coordinates `w_i^2 * ⟪x, e_i⟫^2`. -/
theorem summable_weight_mul_inner_sq (x : X) :
    Summable (fun i => d.weight i ^ 2 * ⟪x, d.basis i⟫ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (d.summable_weight_sq.mul_right (‖x‖ ^ 2))
  have h1 : |⟪x, d.basis i⟫| ≤ ‖x‖ := by
    calc |⟪x, d.basis i⟫| = ‖⟪x, d.basis i⟫‖ := rfl
      _ ≤ ‖x‖ * ‖d.basis i‖ := abs_real_inner_le_norm x (d.basis i)
      _ = ‖x‖ := by rw [d.basis.orthonormal.1 i, mul_one]
  have h2 : ⟪x, d.basis i⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [abs_le.mp h1, norm_nonneg x]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- The weighted coordinate vector lies in `ℓ²(ι, ℝ)`. -/
theorem memℓp_weight_mul_inner (x : X) :
    Memℓp (fun i => d.weight i * ⟪x, d.basis i⟫) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa [Real.rpow_two, mul_pow] using d.summable_weight_mul_inner_sq x

/-- The injective continuous linear embedding `X →L[ℝ] ℓ²(ι, ℝ)` whose norm is the
weighted weak norm `(5.1.27)`. -/
noncomputable def toL2 : X →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => d.weight i * ⟪x, d.basis i⟫, d.memℓp_weight_mul_inner x⟩
      map_add' := fun x y => by
        ext i
        change d.weight i * ⟪x + y, d.basis i⟫ =
          d.weight i * ⟪x, d.basis i⟫ + d.weight i * ⟪y, d.basis i⟫
        rw [inner_add_left, mul_add]
      map_smul' := fun c x => by
        ext i
        change d.weight i * ⟪c • x, d.basis i⟫ = c * (d.weight i * ⟪x, d.basis i⟫)
        rw [inner_smul_left]
        simp [mul_left_comm] }
    (√(∑' i, d.weight i ^ 2))
    (fun x => by
      have hsq : ‖(⟨fun i => d.weight i * ⟪x, d.basis i⟫, d.memℓp_weight_mul_inner x⟩ :
          lp (fun _ : ι => ℝ) 2)‖ ^ 2 ≤ (∑' i, d.weight i ^ 2) * ‖x‖ ^ 2 := by
        have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun i => d.weight i * ⟪x, d.basis i⟫, d.memℓp_weight_mul_inner x⟩ :
            lp (fun _ : ι => ℝ) 2)
        have hnorm2 : ‖(⟨fun i => d.weight i * ⟪x, d.basis i⟫, d.memℓp_weight_mul_inner x⟩ :
            lp (fun _ : ι => ℝ) 2)‖ ^ 2 = ∑' i, d.weight i ^ 2 * ⟪x, d.basis i⟫ ^ 2 := by
          simpa [Real.rpow_two, mul_pow] using hnorm
        rw [hnorm2, ← tsum_mul_right]
        refine (d.summable_weight_mul_inner_sq x).tsum_le_tsum (fun i => ?_)
          (d.summable_weight_sq.mul_right (‖x‖ ^ 2))
        have h1 : |⟪x, d.basis i⟫| ≤ ‖x‖ := by
          calc |⟪x, d.basis i⟫| = ‖⟪x, d.basis i⟫‖ := rfl
            _ ≤ ‖x‖ * ‖d.basis i‖ := abs_real_inner_le_norm x (d.basis i)
            _ = ‖x‖ := by rw [d.basis.orthonormal.1 i, mul_one]
        have h2 : ⟪x, d.basis i⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
          nlinarith [abs_le.mp h1, norm_nonneg x]
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have hsum_nonneg : 0 ≤ ∑' i, d.weight i ^ 2 := tsum_nonneg (fun i => sq_nonneg _)
      have hbound : (√(∑' i, d.weight i ^ 2) * ‖x‖) ^ 2 = (∑' i, d.weight i ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hsum_nonneg]
      rw [← hbound] at hsq
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
        (by simpa [sq] using hsq))

@[simp]
theorem toL2_apply (x : X) (i : ι) : (d.toL2 x) i = d.weight i * ⟪x, d.basis i⟫ := rfl

theorem toL2_norm_sq (x : X) :
    ‖d.toL2 x‖ ^ 2 = ∑' i, d.weight i ^ 2 * ⟪x, d.basis i⟫ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (d.toL2 x)
  simpa [Real.rpow_two, mul_pow] using h

theorem toL2_inner (x y : X) :
    ⟪d.toL2 x, d.toL2 y⟫ = ∑' i, d.weight i ^ 2 * ⟪x, d.basis i⟫ * ⟪y, d.basis i⟫ := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr (fun i => ?_)
  simp [toL2_apply]
  ring

theorem toL2_injective : Function.Injective d.toL2 := by
  intro x y hxy
  apply d.basis.repr.injective
  ext i
  have hi : d.weight i * ⟪x, d.basis i⟫ = d.weight i * ⟪y, d.basis i⟫ := by
    simpa [toL2_apply] using congrFun (congrArg Subtype.val hxy) i
  have hinner : ⟪x, d.basis i⟫ = ⟪y, d.basis i⟫ :=
    mul_left_cancel₀ (ne_of_gt (d.weight_pos i)) hi
  rw [d.basis.repr_apply_apply, d.basis.repr_apply_apply,
    real_inner_comm x (d.basis i), real_inner_comm y (d.basis i)]
  exact hinner

end WeakNormData

/-- Type copy of `X` equipped with the pre-Hilbertian weighted weak norm `‖·‖_ϖ` of `(5.1.27)`. -/
@[ext]
structure WeakNormSpace {ι : Type*} {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (d : WeakNormData ι X) where
  /-- The underlying vector in `X`. -/
  val : X

namespace WeakNormSpace

variable {d : WeakNormData ι X}

instance : Zero (WeakNormSpace d) := ⟨⟨0⟩⟩
instance : Add (WeakNormSpace d) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (WeakNormSpace d) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (WeakNormSpace d) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℝ (WeakNormSpace d) := ⟨fun c x => ⟨c • x.val⟩⟩

@[simp] theorem val_zero : (0 : WeakNormSpace d).val = 0 := rfl
@[simp] theorem val_add (x y : WeakNormSpace d) : (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg (x : WeakNormSpace d) : (-x).val = -x.val := rfl
@[simp] theorem val_sub (x y : WeakNormSpace d) : (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul (c : ℝ) (x : WeakNormSpace d) : (c • x).val = c • x.val := rfl

instance : AddCommGroup (WeakNormSpace d) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Module ℝ (WeakNormSpace d) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

/-- The `InnerProductSpace.Core` pulled back from `ℓ²(ι, ℝ)` along `d.toL2`. -/
@[instance_reducible]
noncomputable def innerCore (d : WeakNormData ι X) :
    InnerProductSpace.Core ℝ (WeakNormSpace d) where
  inner x y := ⟪d.toL2 x.val, d.toL2 y.val⟫
  conj_inner_symm x y := by simp [real_inner_comm]
  re_inner_nonneg x := by
    change 0 ≤ ⟪d.toL2 x.val, d.toL2 x.val⟫
    exact real_inner_self_nonneg
  definite x hx := by
    ext
    have h0 : d.toL2 x.val = 0 := inner_self_eq_zero.mp hx
    exact d.toL2_injective (by simpa using h0)
  add_left x y z := by
    change ⟪d.toL2 (x.val + y.val), d.toL2 z.val⟫ =
      ⟪d.toL2 x.val, d.toL2 z.val⟫ + ⟪d.toL2 y.val, d.toL2 z.val⟫
    rw [map_add, inner_add_left]
  smul_left x y r := by
    change ⟪d.toL2 (r • x.val), d.toL2 y.val⟫ = r * ⟪d.toL2 x.val, d.toL2 y.val⟫
    rw [map_smul, real_inner_smul_left]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeakNormSpace d) :=
  (innerCore d).toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (WeakNormSpace d) :=
  InnerProductSpace.ofCore (innerCore d).toCore

theorem inner_eq_toL2 (x y : WeakNormSpace d) :
    ⟪x, y⟫ = ⟪d.toL2 x.val, d.toL2 y.val⟫ := rfl

theorem inner_eq (x y : WeakNormSpace d) :
    ⟪x, y⟫ = ∑' i, d.weight i ^ 2 * ⟪x.val, d.basis i⟫ * ⟪y.val, d.basis i⟫ := by
  rw [inner_eq_toL2]
  exact d.toL2_inner x.val y.val

theorem norm_eq_toL2 (x : WeakNormSpace d) : ‖x‖ = ‖d.toL2 x.val‖ := by
  have h1 : ‖x‖ ^ 2 = ⟪d.toL2 x.val, d.toL2 x.val⟫ := by
    rw [← real_inner_self_eq_norm_sq x]
    rfl
  have h2 : ‖d.toL2 x.val‖ ^ 2 = ⟪d.toL2 x.val, d.toL2 x.val⟫ :=
    (real_inner_self_eq_norm_sq (d.toL2 x.val)).symm
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg _)).mp (h1.trans h2.symm)

theorem norm_sq_eq (x : WeakNormSpace d) :
    ‖x‖ ^ 2 = ∑' i, d.weight i ^ 2 * ⟪x.val, d.basis i⟫ ^ 2 := by
  rw [norm_eq_toL2, d.toL2_norm_sq]

theorem dist_eq_toL2 (x y : WeakNormSpace d) :
    dist x y = dist (d.toL2 x.val) (d.toL2 y.val) := by
  rw [dist_eq_norm, dist_eq_norm, norm_eq_toL2, val_sub, map_sub]

/-- `WeakNormSpace d` embeds isometrically into `ℓ²(ι, ℝ)` via `d.toL2`. -/
noncomputable def toL2Isometry (d : WeakNormData ι X) :
    WeakNormSpace d →ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2 where
  toLinearMap :=
    { toFun := fun x => d.toL2 x.val
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  norm_map' x := (norm_eq_toL2 x).symm

end WeakNormSpace

namespace WeakNormData

variable (d : WeakNormData ι X)

/-- The canonical continuous linear bijection `X →L[ℝ] WeakNormSpace d`. -/
noncomputable def toWeakNormCLM : X →L[ℝ] WeakNormSpace d :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖d.toL2‖
    (fun x => by
      change ‖(⟨x⟩ : WeakNormSpace d)‖ ≤ ‖d.toL2‖ * ‖x‖
      rw [WeakNormSpace.norm_eq_toL2]
      exact d.toL2.le_opNorm x)

@[simp]
theorem toWeakNormCLM_val (x : X) : (d.toWeakNormCLM x).val = x := rfl

theorem toWeakNormCLM_injective : Function.Injective d.toWeakNormCLM :=
  fun _ _ h => congrArg WeakNormSpace.val h

theorem toWeakNormCLM_surjective : Function.Surjective d.toWeakNormCLM :=
  fun x => ⟨x.val, by cases x; rfl⟩

theorem toWeakNormCLM_bijective : Function.Bijective d.toWeakNormCLM :=
  ⟨d.toWeakNormCLM_injective, d.toWeakNormCLM_surjective⟩

instance instSeparableSpace [SeparableSpace X] : SeparableSpace (WeakNormSpace d) :=
  d.toWeakNormCLM_surjective.denseRange.separableSpace d.toWeakNormCLM.continuous

/-- Every basis coordinate functional `x ↦ ⟪x, e_i⟫` is continuous on `WeakNormSpace d`. -/
theorem continuous_inner_basis (i : ι) :
    Continuous (fun x : WeakNormSpace d => ⟪x.val, d.basis i⟫) := by
  have hclm : Continuous (fun x : WeakNormSpace d => (d.toL2 x.val) i) :=
    (lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i).continuous.comp (WeakNormSpace.toL2Isometry d).continuous
  have heq : (fun x : WeakNormSpace d => ⟪x.val, d.basis i⟫) =
      fun x => (d.weight i)⁻¹ * (d.toL2 x.val) i := by
    ext x
    simp [toL2_apply, inv_mul_cancel_left₀ (ne_of_gt (d.weight_pos i))]
  rw [heq]
  exact continuous_const.mul hclm

/-- Every linear functional `x ↦ ⟪x, v⟫` with `v ∈ span (range d.basis)` is continuous on
`WeakNormSpace d`. -/
theorem continuous_inner_of_mem_span {v : X} (hv : v ∈ Submodule.span ℝ (Set.range d.basis)) :
    Continuous (fun x : WeakNormSpace d => ⟪x.val, v⟫) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    exact d.continuous_inner_basis i
  · simpa [inner_zero_right] using continuous_const
  · intro a b _ _ ha hb
    have hfun : (fun x : WeakNormSpace d => ⟪x.val, a + b⟫) =
        fun x => ⟪x.val, a⟫ + ⟪x.val, b⟫ := by
      ext x; exact inner_add_right _ _ _
    rw [hfun]
    exact ha.add hb
  · intro c a _ ha
    have hfun : (fun x : WeakNormSpace d => ⟪x.val, c • a⟫) =
        fun x => c * ⟪x.val, a⟫ := by
      ext x; exact real_inner_smul_right _ _ _
    rw [hfun]
    exact continuous_const.mul ha

end WeakNormData

end WeakNorm

/-! ### Section 2: Weak topology vs. weighted weak norm, compactness, and Borel σ-algebras -/

section WeakComparison

variable {ι : Type*} {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a real Hilbert space, the Riesz isomorphism `InnerProductSpace.toDual ℝ X` induces a
homeomorphism `WeakSpace ℝ X ≃ₜ WeakDual ℝ X`. -/
noncomputable def hilbertWeakSpaceHomeomorphWeakDual (X : Type*)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    WeakSpace ℝ X ≃ₜ WeakDual ℝ X where
  toFun x := WeakDual.toStrongDual.symm
    (InnerProductSpace.toDual ℝ X ((toWeakSpace ℝ X).symm x))
  invFun f := toWeakSpace ℝ X
    ((InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual f))
  left_inv x := by simp
  right_inv f := by simp
  continuous_toFun := by
    apply WeakBilin.continuous_of_continuous_eval
    intro y
    have hbase : Continuous (fun x : WeakSpace ℝ X =>
        (topDualPairing ℝ X).flip x (InnerProductSpace.toDual ℝ X y)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip (InnerProductSpace.toDual ℝ X y)
    refine hbase.congr (fun x => ?_)
    change ⟪y, (toWeakSpace ℝ X).symm x⟫ = ⟪(toWeakSpace ℝ X).symm x, y⟫
    exact real_inner_comm _ _
  continuous_invFun := by
    apply WeakBilin.continuous_of_continuous_eval
    intro l
    let y : X := (InnerProductSpace.toDual ℝ X).symm l
    have hbase : Continuous (fun f : WeakDual ℝ X => (topDualPairing ℝ X) f y) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X) y
    refine hbase.congr (fun f => ?_)
    have hl : l = InnerProductSpace.toDual ℝ X y := by simp [y]
    change (WeakDual.toStrongDual f) y =
      l ((InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual f))
    rw [hl]
    change (WeakDual.toStrongDual f) y =
      ⟪y, (InnerProductSpace.toDual ℝ X).symm (WeakDual.toStrongDual f)⟫
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply.symm

/-- **Banach–Alaoglu on a real Hilbert space**: every closed ball `closedBall x₀ R` is compact
in the weak topology `WeakSpace ℝ X`. -/
theorem isCompact_closedBall_weakSpace (x₀ : X) (R : ℝ) :
    IsCompact (toWeakSpace ℝ X '' Metric.closedBall x₀ R) := by
  let h := hilbertWeakSpaceHomeomorphWeakDual X
  have hpre : h ⁻¹' (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (InnerProductSpace.toDual ℝ X x₀) R) =
      toWeakSpace ℝ X '' Metric.closedBall x₀ R := by
    ext z
    constructor
    · intro hz
      refine ⟨(toWeakSpace ℝ X).symm z, ?_, by simp⟩
      have hz' : dist (InnerProductSpace.toDual ℝ X ((toWeakSpace ℝ X).symm z))
          (InnerProductSpace.toDual ℝ X x₀) ≤ R := hz
      simpa [Metric.mem_closedBall, (InnerProductSpace.toDual ℝ X).dist_map] using hz'
    · rintro ⟨x, hx, rfl⟩
      show dist (InnerProductSpace.toDual ℝ X x) (InnerProductSpace.toDual ℝ X x₀) ≤ R
      simpa [Metric.mem_closedBall, (InnerProductSpace.toDual ℝ X).dist_map] using hx
  rw [← hpre]
  exact h.isClosedEmbedding.isCompact_preimage
    (WeakDual.isCompact_closedBall (InnerProductSpace.toDual ℝ X x₀) R)

/-- Every strong closed ball is closed in `WeakSpace ℝ X`. -/
theorem isClosed_closedBall_weakSpace (x₀ : X) (R : ℝ) :
    IsClosed (toWeakSpace ℝ X '' Metric.closedBall x₀ R) :=
  haveI : T2Space (WeakSpace ℝ X) :=
    (hilbertWeakSpaceHomeomorphWeakDual X).isEmbedding.t2Space
  (isCompact_closedBall_weakSpace x₀ R).isClosed

/-- Every weakly compact subset of a real Hilbert space is norm-bounded (by Banach–Steinhaus). -/
theorem isBounded_of_isCompact_weakSpace {K : Set X}
    (hK : IsCompact (toWeakSpace ℝ X '' K)) : Bornology.IsBounded K := by
  let g : K → X →L[ℝ] ℝ := fun x => InnerProductSpace.toDual ℝ X x.1
  have hpt : ∀ y : X, ∃ C : ℝ, ∀ x : K, ‖g x y‖ ≤ C := by
    intro y
    have hcont : Continuous (fun z : WeakSpace ℝ X =>
        (InnerProductSpace.toDual ℝ X y) ((toWeakSpace ℝ X).symm z)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip (InnerProductSpace.toDual ℝ X y)
    have hbd : Bornology.IsBounded
        ((fun z : WeakSpace ℝ X =>
          (InnerProductSpace.toDual ℝ X y) ((toWeakSpace ℝ X).symm z)) ''
          (toWeakSpace ℝ X '' K)) :=
      (hK.image_of_continuousOn hcont.continuousOn).isBounded
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbd
    refine ⟨C, fun x => ?_⟩
    have hmem : (InnerProductSpace.toDual ℝ X y) x.1 ∈ Metric.closedBall (0 : ℝ) C :=
      hC ⟨toWeakSpace ℝ X x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
    have hsym : g x y = (InnerProductSpace.toDual ℝ X y) x.1 := by
      change ⟪x.1, y⟫ = ⟪y, x.1⟫
      exact real_inner_comm _ _
    simpa [hsym, Metric.mem_closedBall, dist_zero_right] using hmem
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨C, fun x hx => ?_⟩
  have hnorm : ‖x‖ = ‖g ⟨x, hx⟩‖ := ((InnerProductSpace.toDual ℝ X).norm_map x).symm
  simpa [Metric.mem_closedBall, dist_zero_right, hnorm] using hC ⟨x, hx⟩

/-- Every weakly convergent sequence in a real Hilbert space is norm-bounded. -/
theorem isBounded_of_tendsto_weakSpace {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Bornology.IsBounded (Set.range u) := by
  have hK : IsCompact (toWeakSpace ℝ X '' (Set.range u ∪ {x})) := by
    have heq : toWeakSpace ℝ X '' (Set.range u ∪ {x}) =
        insert (toWeakSpace ℝ X x) (Set.range (fun n => toWeakSpace ℝ X (u n))) := by
      ext z
      simp [Set.mem_image, Set.mem_range]
    rw [heq]
    exact hu.isCompact_insert_range
  exact (isBounded_of_isCompact_weakSpace hK).subset Set.subset_union_left

namespace WeakNormData

variable (d : WeakNormData ι X)

/-- On any norm-bounded subset `B ⊆ X`, the identity map from `WeakSpace ℝ X` to
`WeakNormSpace d` is continuous. -/
theorem continuousOn_weakSpace_to_weakNorm_of_isBounded {B : Set X} (hB : Bornology.IsBounded B) :
    ContinuousOn
      (fun x : WeakSpace ℝ X => (⟨(toWeakSpace ℝ X).symm x⟩ : WeakNormSpace d))
      (toWeakSpace ℝ X '' B) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hB
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hBR : ∀ x ∈ B, ‖x‖ ≤ R := fun x hx =>
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx : ‖x‖ ≤ R₀).trans
      (le_max_left _ _)
  rintro _ ⟨x, hxB, rfl⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hpos_M : 0 < (2 * R + 1) ^ 2 := by positivity
  have hδ_pos : 0 < ε ^ 2 / (2 * (2 * R + 1) ^ 2) := by positivity
  -- Choose a finite subset `F : Finset ι` whose tail weight sum is `< ε^2 / (2 * (2R + 1)^2)`.
  have hhasSum : Tendsto (fun s : Finset ι => ∑ i ∈ s, d.weight i ^ 2) atTop
      (𝓝 (∑' i, d.weight i ^ 2)) :=
    d.summable_weight_sq.hasSum
  have hev := hhasSum.eventually (Metric.ball_mem_nhds _ hδ_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨F, hF⟩ := hev
  have htail_lt : ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 < ε ^ 2 / (2 * (2 * R + 1) ^ 2) := by
    have hsplit := d.summable_weight_sq.sum_add_tsum_subtype_compl F
    have hdiff : ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 =
        (∑' i, d.weight i ^ 2) - ∑ i ∈ F, d.weight i ^ 2 := by linarith
    have hlt : dist (∑ i ∈ F, d.weight i ^ 2) (∑' i, d.weight i ^ 2) <
        ε ^ 2 / (2 * (2 * R + 1) ^ 2) := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by
      have : 0 ≤ ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 :=
        tsum_nonneg (fun _ => sq_nonneg _)
      linarith)] at hlt
    linarith
  -- The finite-part map is continuous on `WeakSpace ℝ X` and vanishes at `x`.
  let finPart : WeakSpace ℝ X → ℝ := fun z =>
    ∑ i ∈ F, d.weight i ^ 2 * ⟪(toWeakSpace ℝ X).symm z - x, d.basis i⟫ ^ 2
  have hfin_cont : Continuous finPart := by
    refine continuous_finsetSum F (fun i _ => ?_)
    refine continuous_const.mul (Continuous.pow ?_ 2)
    have heval : Continuous (fun z : WeakSpace ℝ X => ⟪(toWeakSpace ℝ X).symm z, d.basis i⟫) := by
      have h1 := WeakBilin.eval_continuous (topDualPairing ℝ X).flip
        (InnerProductSpace.toDual ℝ X (d.basis i))
      refine h1.congr (fun z => ?_)
      change ⟪d.basis i, (toWeakSpace ℝ X).symm z⟫ = ⟪(toWeakSpace ℝ X).symm z, d.basis i⟫
      exact real_inner_comm _ _
    have hsub : (fun z : WeakSpace ℝ X => ⟪(toWeakSpace ℝ X).symm z - x, d.basis i⟫) =
        fun z => ⟪(toWeakSpace ℝ X).symm z, d.basis i⟫ - ⟪x, d.basis i⟫ := by
      ext z; exact inner_sub_left _ _ _
    rw [hsub]
    exact heval.sub continuous_const
  have hfin_zero : finPart (toWeakSpace ℝ X x) = 0 := by
    simp [finPart]
  have hnhds : ∀ᶠ z in 𝓝 (toWeakSpace ℝ X x), finPart z < ε ^ 2 / 2 := by
    have h : Tendsto finPart (𝓝 (toWeakSpace ℝ X x)) (𝓝 (finPart (toWeakSpace ℝ X x))) :=
      hfin_cont.continuousAt.tendsto
    rw [hfin_zero] at h
    exact h.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2 / 2))
  refine Filter.eventually_iff_exists_mem.mpr ?_
  refine ⟨(toWeakSpace ℝ X '' B) ∩ {z | finPart z < ε ^ 2 / 2},
    inter_mem_nhdsWithin (toWeakSpace ℝ X '' B) hnhds, ?_⟩
  rintro z ⟨⟨y, hyB, rfl⟩, hz_fin⟩
  rw [dist_eq_norm]
  have hnorm_sq : ‖(⟨y⟩ : WeakNormSpace d) - ⟨x⟩‖ ^ 2 < ε ^ 2 := by
    have hval : ((⟨y⟩ : WeakNormSpace d) - ⟨x⟩).val = y - x := rfl
    rw [WeakNormSpace.norm_sq_eq, hval]
    have hsplit := (d.summable_weight_mul_inner_sq (y - x)).sum_add_tsum_subtype_compl F
    rw [← hsplit]
    have htail_le : ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 * ⟪y - x, d.basis i.1⟫ ^ 2 ≤
        (∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2) * (2 * R + 1) ^ 2 := by
      rw [← tsum_mul_right]
      have hsum_compl : Summable (fun i : {i : ι // i ∉ F} => d.weight i.1 ^ 2) :=
        d.summable_weight_sq.subtype _
      have hsum_lhs : Summable (fun i : {i : ι // i ∉ F} =>
          d.weight i.1 ^ 2 * ⟪y - x, d.basis i.1⟫ ^ 2) :=
        (d.summable_weight_mul_inner_sq (y - x)).subtype _
      refine hsum_lhs.tsum_le_tsum (fun i => ?_) (hsum_compl.mul_right _)
      have hyx : ‖y - x‖ ≤ 2 * R + 1 := by
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ ≤ R + R := add_le_add (hBR y hyB) (hBR x hxB)
          _ ≤ 2 * R + 1 := by linarith
      have hinner : |⟪y - x, d.basis i.1⟫| ≤ 2 * R + 1 := by
        calc |⟪y - x, d.basis i.1⟫| = ‖⟪y - x, d.basis i.1⟫‖ := rfl
          _ ≤ ‖y - x‖ * ‖d.basis i.1‖ := abs_real_inner_le_norm _ _
          _ = ‖y - x‖ := by rw [d.basis.orthonormal.1 i.1, mul_one]
          _ ≤ 2 * R + 1 := hyx
      have hsq : ⟪y - x, d.basis i.1⟫ ^ 2 ≤ (2 * R + 1) ^ 2 := by
        nlinarith [abs_le.mp hinner, hR_nonneg]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have htail_half : ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 * ⟪y - x, d.basis i.1⟫ ^ 2 <
        ε ^ 2 / 2 := by
      calc ∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2 * ⟪y - x, d.basis i.1⟫ ^ 2
          ≤ (∑' i : {i : ι // i ∉ F}, d.weight i.1 ^ 2) * (2 * R + 1) ^ 2 := htail_le
        _ < (ε ^ 2 / (2 * (2 * R + 1) ^ 2)) * (2 * R + 1) ^ 2 :=
            mul_lt_mul_of_pos_right htail_lt hpos_M
        _ = ε ^ 2 / 2 := by field_simp
    have hfin_eq : ∑ i ∈ F, d.weight i ^ 2 * ⟪y - x, d.basis i⟫ ^ 2 =
        finPart (toWeakSpace ℝ X y) := by simp [finPart]
    have hfin_lt : finPart (toWeakSpace ℝ X y) < ε ^ 2 / 2 := hz_fin
    linarith
  have hlt : ‖(⟨y⟩ : WeakNormSpace d) - ⟨x⟩‖ < ε := by
    nlinarith [norm_nonneg ((⟨y⟩ : WeakNormSpace d) - ⟨x⟩), hε]
  exact hlt

/-- Sequential continuity from the weak topology `WeakSpace ℝ X` to `WeakNormSpace d`. -/
theorem tendsto_of_tendsto_weakSpace {u : ℕ → X} {x : X}
    (hu : Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x))) :
    Tendsto (fun n => d.toWeakNormCLM (u n)) atTop (𝓝 (d.toWeakNormCLM x)) := by
  let B : Set X := Set.range u ∪ {x}
  have hB : Bornology.IsBounded B :=
    (isBounded_of_tendsto_weakSpace hu).union Bornology.isBounded_singleton
  have hcont := d.continuousOn_weakSpace_to_weakNorm_of_isBounded hB
  have hxmem : toWeakSpace ℝ X x ∈ toWeakSpace ℝ X '' B := ⟨x, Or.inr rfl, rfl⟩
  have hwithin : Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop
      (𝓝[toWeakSpace ℝ X '' B] (toWeakSpace ℝ X x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
      (Eventually.of_forall fun n => ⟨u n, Or.inl ⟨n, rfl⟩, rfl⟩)
  have hres := (hcont _ hxmem).tendsto.comp hwithin
  exact hres.congr (fun n => by ext; simp)

/-- Every weakly compact subset of `X` is compact in `WeakNormSpace d` (Lemma 5.1.12(a)). -/
theorem isCompact_of_isCompact_weakSpace {K : Set X}
    (hK : IsCompact (toWeakSpace ℝ X '' K)) :
    IsCompact (d.toWeakNormCLM '' K) := by
  have hB : Bornology.IsBounded K := isBounded_of_isCompact_weakSpace hK
  have hcont := d.continuousOn_weakSpace_to_weakNorm_of_isBounded hB
  have himg : (fun x : WeakSpace ℝ X => (⟨(toWeakSpace ℝ X).symm x⟩ : WeakNormSpace d)) ''
      (toWeakSpace ℝ X '' K) = d.toWeakNormCLM '' K := by
    ext z
    simp [Set.mem_image, toWeakNormCLM]
  rw [← himg]
  exact hK.image_of_continuousOn hcont

/-- Every strong closed ball is compact in `WeakNormSpace d`. -/
theorem isCompact_closedBall_weakNorm (x₀ : X) (R : ℝ) :
    IsCompact (d.toWeakNormCLM '' Metric.closedBall x₀ R) :=
  d.isCompact_of_isCompact_weakSpace (isCompact_closedBall_weakSpace x₀ R)

/-- Every strong closed ball is closed in `WeakNormSpace d`. -/
theorem isClosed_closedBall_weakNorm (x₀ : X) (R : ℝ) :
    IsClosed (d.toWeakNormCLM '' Metric.closedBall x₀ R) :=
  (d.isCompact_closedBall_weakNorm x₀ R).isClosed

/-- Every norm-bounded subset of `X` is relatively compact in `WeakNormSpace d`. -/
theorem isCompact_closure_of_isBounded {s : Set X} (hs : Bornology.IsBounded s) :
    IsCompact (closure (d.toWeakNormCLM '' s)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hs
  exact (d.isCompact_closedBall_weakNorm 0 R).of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono hR) (d.isClosed_closedBall_weakNorm 0 R))

/-- In finite dimension, `X` and `WeakNormSpace d` are globally homeomorphic. -/
noncomputable def finiteHomeomorphism [FiniteDimensional ℝ X] :
    X ≃ₜ WeakNormSpace d :=
  (LinearEquiv.ofBijective d.toWeakNormCLM.toLinearMap
    d.toWeakNormCLM_bijective).toContinuousLinearEquiv.toHomeomorph

/-- On every strong closed ball, the weak topology `WeakSpace ℝ X` and the weighted weak norm
topology `WeakNormSpace d` are homeomorphic. -/
noncomputable def homeomorphOn_closedBall (x₀ : X) (R : ℝ) :
    (toWeakSpace ℝ X '' Metric.closedBall x₀ R) ≃ₜ
      (d.toWeakNormCLM '' Metric.closedBall x₀ R) := by
  haveI : T2Space (WeakSpace ℝ X) :=
    (hilbertWeakSpaceHomeomorphWeakDual X).isEmbedding.t2Space
  haveI : CompactSpace (toWeakSpace ℝ X '' Metric.closedBall x₀ R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall_weakSpace x₀ R)
  let f : (toWeakSpace ℝ X '' Metric.closedBall x₀ R) →
      (d.toWeakNormCLM '' Metric.closedBall x₀ R) :=
    fun z => ⟨⟨(toWeakSpace ℝ X).symm z.1⟩, by
      rcases z.2 with ⟨x, hx, hzx⟩
      exact ⟨x, hx, by ext; simp [← hzx]⟩⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp
      (d.continuousOn_weakSpace_to_weakNorm_of_isBounded Metric.isBounded_closedBall)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      ext
      have hval : (toWeakSpace ℝ X).symm a.1 = (toWeakSpace ℝ X).symm b.1 :=
        congrArg (fun w => w.1.val) hab
      exact (toWeakSpace ℝ X).symm.injective hval
    · rintro ⟨w, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨toWeakSpace ℝ X x, ⟨x, hx, rfl⟩⟩, by ext; simp [f]⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- On every norm-bounded subset `B ⊆ X`, the weak topology `WeakSpace ℝ X` and the weighted
weak norm topology `WeakNormSpace d` coincide (they are canonically homeomorphic). -/
noncomputable def homeomorphOn_of_isBounded {B : Set X} (hB : Bornology.IsBounded B) :
    (toWeakSpace ℝ X '' B) ≃ₜ (d.toWeakNormCLM '' B) := by
  have hex : ∃ R : ℝ, B ⊆ Metric.closedBall (0 : X) R :=
    (Metric.isBounded_iff_subset_closedBall (0 : X)).mp hB
  let R : ℝ := Classical.choose hex
  have hR : B ⊆ Metric.closedBall (0 : X) R := Classical.choose_spec hex
  let hBall := d.homeomorphOn_closedBall 0 R
  have hsubN : d.toWeakNormCLM '' B ⊆ d.toWeakNormCLM '' Metric.closedBall 0 R :=
    Set.image_mono hR
  refine
    { toFun := fun z => ⟨⟨(toWeakSpace ℝ X).symm z.1⟩, by
        rcases z.2 with ⟨x, hx, hzx⟩
        exact ⟨x, hx, by ext; simp [← hzx]⟩⟩
      invFun := fun w => ⟨toWeakSpace ℝ X w.1.val, by
        rcases w.2 with ⟨x, hx, hwx⟩
        exact ⟨x, hx, by simp [← hwx]⟩⟩
      left_inv := fun z => by ext; simp
      right_inv := fun w => by ext; rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuousOn_iff_continuous_domRestrict.mp
          (d.continuousOn_weakSpace_to_weakNorm_of_isBounded hB)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcomp : Continuous (fun w : (d.toWeakNormCLM '' B) =>
            (hBall.symm ⟨w.1, hsubN w.2⟩).1) :=
          continuous_subtype_val.comp
            (hBall.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
        refine hcomp.congr (fun w => ?_)
        rcases w with ⟨_, ⟨x, hx, rfl⟩⟩
        have h1 : hBall ⟨toWeakSpace ℝ X x, ⟨x, hR hx, rfl⟩⟩ =
            ⟨d.toWeakNormCLM x, ⟨x, hR hx, rfl⟩⟩ := by
          ext
          rfl
        have h2 := congrArg (fun t => (hBall.symm t).1) h1
        simpa using h2.symm }

/-- On any norm-bounded subset `B ⊆ X`, the identity map from `WeakNormSpace d` back to
`WeakSpace ℝ X` is continuous. -/
theorem continuousOn_weakNorm_to_weakSpace_of_isBounded {B : Set X} (hB : Bornology.IsBounded B) :
    ContinuousOn
      (fun x : WeakNormSpace d => toWeakSpace ℝ X x.val)
      (d.toWeakNormCLM '' B) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp (d.homeomorphOn_of_isBounded hB).symm.continuous).congr
    (fun _ => rfl)

/-- For a norm-bounded sequence, convergence in `WeakSpace ℝ X` is equivalent to convergence
in `WeakNormSpace d`. -/
theorem tendsto_weakSpace_iff_of_isBounded {u : ℕ → X} {x : X}
    (hu : Bornology.IsBounded (Set.range u)) :
    Tendsto (fun n => toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) ↔
      Tendsto (fun n => d.toWeakNormCLM (u n)) atTop (𝓝 (d.toWeakNormCLM x)) := by
  constructor
  · exact d.tendsto_of_tendsto_weakSpace
  · intro h
    let B : Set X := Set.range u ∪ {x}
    have hB : Bornology.IsBounded B := hu.union Bornology.isBounded_singleton
    have hcont := d.continuousOn_weakNorm_to_weakSpace_of_isBounded hB
    have hxmem : d.toWeakNormCLM x ∈ d.toWeakNormCLM '' B := ⟨x, Or.inr rfl, rfl⟩
    have hwithin : Tendsto (fun n => d.toWeakNormCLM (u n)) atTop
        (𝓝[d.toWeakNormCLM '' B] (d.toWeakNormCLM x)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
        (Eventually.of_forall fun n => ⟨u n, Or.inl ⟨n, rfl⟩, rfl⟩)
    have hres := (hcont _ hxmem).tendsto.comp hwithin
    exact hres.congr (fun n => by simp)

end WeakNormData

/-! #### Coincidence of the strong, weak, and weighted-weak Borel σ-algebras -/

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
private theorem borel_eq_comap_of_continuous_closedBalls
    {Y : Type*} [TopologicalSpace Y] [SeparableSpace X]
    (f : X → Y) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hball : ∀ (x₀ : X) (r : ℝ), IsClosed (f '' Metric.closedBall x₀ r)) :
    (borel Y).comap f = borel X := by
  apply le_antisymm
  · exact hf_cont.borel_measurable.comap_le
  · change borel X ≤ (borel Y).comap f
    rw [borel]
    refine MeasurableSpace.generateFrom_le ?_
    intro U hU
    -- Express the open set `U` as a countable union of closed balls centered in a dense set.
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
    let pairs : Set (X × ℚ) := {p | p.1 ∈ D ∧ (0 : ℚ) < p.2 ∧ Metric.closedBall p.1 (p.2 : ℝ) ⊆ U}
    have hpairs_count : pairs.Countable :=
      (hD_count.prod (Set.countable_univ (α := ℚ))).mono
        (fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩)
    have hU_eq : U = ⋃ p ∈ pairs, Metric.closedBall p.1 (p.2 : ℝ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU x hx
        obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 3 by positivity)
        have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
        obtain ⟨c, hcD, hcx⟩ := Metric.mem_closure_iff.mp (hD_dense x) (q : ℝ) hq_pos
        refine Set.mem_biUnion (x := (c, q)) ?_ ?_
        · refine ⟨hcD, hq_pos', fun y hy => hballU ?_⟩
          rw [Metric.mem_ball]
          rw [Metric.mem_closedBall] at hy
          calc dist y x ≤ dist y c + dist c x := dist_triangle _ _ _
            _ = dist y c + dist x c := by rw [dist_comm c x]
            _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hy (le_of_lt hcx)
            _ < ε := by linarith
        · change dist x c ≤ (q : ℝ)
          exact le_of_lt hcx
      · rintro ⟨_, ⟨p, rfl⟩, _, ⟨hp, rfl⟩, hx⟩
        exact hp.2.2 hx
    rw [hU_eq]
    refine MeasurableSet.biUnion hpairs_count (fun p _ => ?_)
    refine ⟨f '' Metric.closedBall p.1 (p.2 : ℝ), ?_, Set.preimage_image_eq _ hf_inj⟩
    let _ : MeasurableSpace Y := borel Y
    have _ : BorelSpace Y := ⟨rfl⟩
    exact (hball p.1 (p.2 : ℝ)).measurableSet

/-- On a separable real Hilbert space, the Borel σ-algebra of `WeakNormSpace d` pulls back
to the strong Borel σ-algebra of `X`. -/
theorem WeakNormData.borel_eq_strong [SeparableSpace X] (d : WeakNormData ι X) :
    (borel (WeakNormSpace d)).comap d.toWeakNormCLM = borel X :=
  borel_eq_comap_of_continuous_closedBalls d.toWeakNormCLM
    d.toWeakNormCLM.continuous d.toWeakNormCLM_injective
    (fun x₀ r => d.isClosed_closedBall_weakNorm x₀ r)

/-- On a separable real Hilbert space, the Borel σ-algebra of `WeakSpace ℝ X` pulls back
to the strong Borel σ-algebra of `X`. -/
theorem weakSpace_borel_eq_strong [SeparableSpace X] :
    (borel (WeakSpace ℝ X)).comap (toWeakSpace ℝ X) = borel X :=
  borel_eq_comap_of_continuous_closedBalls (toWeakSpace ℝ X)
    (toWeakSpaceCLM ℝ X).continuous (toWeakSpace ℝ X).injective
    (fun x₀ r => isClosed_closedBall_weakSpace x₀ r)

/-- On a separable real Hilbert space, `X` and `WeakNormSpace d` are Borel-isomorphic. -/
noncomputable def WeakNormData.measurableEquiv [SeparableSpace X]
    (d : WeakNormData ι X)
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)] :
    X ≃ᵐ WeakNormSpace d where
  toEquiv := Equiv.ofBijective d.toWeakNormCLM d.toWeakNormCLM_bijective
  measurable_toFun := d.toWeakNormCLM.continuous.measurable
  measurable_invFun := by
    intro s hs
    have hs' : MeasurableSet[borel X] s := by rwa [BorelSpace.measurable_eq (α := X)] at hs
    rw [← d.borel_eq_strong] at hs'
    rcases hs' with ⟨t, ht, hpre⟩
    have ht' : MeasurableSet t := by rwa [BorelSpace.measurable_eq (α := WeakNormSpace d)]
    have heq : (Equiv.ofBijective d.toWeakNormCLM d.toWeakNormCLM_bijective).symm ⁻¹' s = t := by
      ext y
      obtain ⟨x, rfl⟩ := d.toWeakNormCLM_surjective y
      have h1 : (Equiv.ofBijective d.toWeakNormCLM d.toWeakNormCLM_bijective).symm
          (d.toWeakNormCLM x) = x :=
        (Equiv.ofBijective d.toWeakNormCLM d.toWeakNormCLM_bijective).symm_apply_apply x
      rw [Set.mem_preimage, h1, ← hpre]
      rfl
    rwa [heq]

end WeakComparison

/-! ### Section 3: Orthogonal projections `Π_d(X)` and cylindrical functions `Cyl(X)` -/

section Cylindrical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A finite-rank orthonormal projection `π ∈ Π_d(X)` (Definition 5.1.11, `(5.1.28)`),
determined by `d` orthonormal vectors in `X`. -/
structure OrthonormalProj (d : ℕ) (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  /-- The `d` orthonormal vectors spanning the projection subspace. -/
  vec : Fin d → X
  /-- Orthonormality of the defining vectors. -/
  orthonormal : Orthonormal ℝ vec

namespace OrthonormalProj

variable {d : ℕ} (π : OrthonormalProj d X)

/-- The projection map `π : X →L[ℝ] ℝ^d` given by `π(x)_k = ⟪x, e_k⟫` (`(5.1.28)`). -/
noncomputable def toCLM : X →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun k => ⟪x, π.vec k⟫)
      map_add' := fun x y => by
        ext k
        simp [inner_add_left]
      map_smul' := fun c x => by
        ext k
        simp [inner_smul_left] }
    (√(d : ℝ))
    (fun x => by
      have hsq : ‖WithLp.toLp 2 (fun k : Fin d => ⟪x, π.vec k⟫)‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin d, ‖⟪x, π.vec k⟫‖ ^ 2
            ≤ ∑ _k : Fin d, ‖x‖ ^ 2 := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              have h1 : ‖⟪x, π.vec k⟫‖ ≤ ‖x‖ := by
                calc ‖⟪x, π.vec k⟫‖ ≤ ‖x‖ * ‖π.vec k‖ := abs_real_inner_le_norm x (π.vec k)
                  _ = ‖x‖ := by rw [π.orthonormal.1 k, mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = (d : ℝ) * ‖x‖ ^ 2 := by simp
      have hbound : (√(d : ℝ) * ‖x‖) ^ 2 = (d : ℝ) * ‖x‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      rw [← hbound] at hsq
      exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
        (by simpa [sq] using hsq))

@[simp]
theorem toCLM_apply (x : X) (k : Fin d) : (π.toCLM x).ofLp k = ⟪x, π.vec k⟫ := rfl

/-- The linear isometric embedding `π* : ℝ^d →ₗᵢ[ℝ] X` given by
`π*(y) = ∑ k, y_k • e_k` (`(5.1.29)`). -/
noncomputable def adjoint : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] X where
  toLinearMap :=
    { toFun := fun y => ∑ k : Fin d, y.ofLp k • π.vec k
      map_add' := fun y z => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp [Finset.smul_sum, mul_smul] }
  norm_map' y := by
    have hsq : ‖∑ k : Fin d, y.ofLp k • π.vec k‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
          π.orthonormal.1 k]
        simp [sq]
      · intro j _ hjk
        rw [real_inner_smul_left, real_inner_smul_right, π.orthonormal.2 hjk.symm]
        simp
      · intro hk; exact absurd (Finset.mem_univ k) hk
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `π*` viewed as a continuous linear map. -/
noncomputable def adjointCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] X :=
  π.adjoint.toContinuousLinearMap

@[simp]
theorem adjoint_apply (y : EuclideanSpace ℝ (Fin d)) :
    π.adjoint y = ∑ k : Fin d, y.ofLp k • π.vec k := rfl

@[simp]
theorem adjointCLM_apply (y : EuclideanSpace ℝ (Fin d)) :
    π.adjointCLM y = π.adjoint y := rfl

/-- Adjointness relation `⟪π(x), y⟫ = ⟪x, π*(y)⟫`. -/
theorem inner_toCLM_eq (x : X) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪π.toCLM x, y⟫ = ⟪x, π.adjoint y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, adjoint_apply, inner_sum]
  simp [dotProduct, toCLM_apply, inner_smul_right, mul_comm]

/-- Left-inverse identity `π ∘ π* = id` (`(5.1.29)`). -/
@[simp]
theorem toCLM_adjoint (y : EuclideanSpace ℝ (Fin d)) : π.toCLM (π.adjoint y) = y := by
  ext k
  rw [toCLM_apply, adjoint_apply, sum_inner, Finset.sum_eq_single k]
  · simp [inner_smul_left, π.orthonormal.1 k]
  · intro j _ hjk
    rw [inner_smul_left, π.orthonormal.2 hjk]
    simp
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The finite-rank orthogonal projection `π̂ := π* ∘ π : X →L[ℝ] X` (`(5.1.30)`). -/
noncomputable def hat : X →L[ℝ] X :=
  π.adjointCLM.comp π.toCLM

@[simp]
theorem hat_apply (x : X) : π.hat x = ∑ k : Fin d, ⟪x, π.vec k⟫ • π.vec k := rfl

/-- `π̂` is idempotent (`π̂ ∘ π̂ = π̂`). -/
@[simp]
theorem hat_idempotent (x : X) : π.hat (π.hat x) = π.hat x := by
  change π.adjoint (π.toCLM (π.adjoint (π.toCLM x))) = π.adjoint (π.toCLM x)
  rw [π.toCLM_adjoint]

/-- `π̂` is symmetric: `⟪π̂(x), y⟫ = ⟪x, π̂(y)⟫`. -/
theorem inner_hat_eq (x y : X) : ⟪π.hat x, y⟫ = ⟪x, π.hat y⟫ := by
  calc ⟪π.hat x, y⟫ = ⟪y, π.adjoint (π.toCLM x)⟫ := real_inner_comm _ _
    _ = ⟪π.toCLM y, π.toCLM x⟫ := (π.inner_toCLM_eq y (π.toCLM x)).symm
    _ = ⟪π.toCLM x, π.toCLM y⟫ := real_inner_comm _ _
    _ = ⟪x, π.hat y⟫ := π.inner_toCLM_eq x (π.toCLM y)

/-- `x - π̂(x)` is orthogonal to `π̂(x)`, giving Pythagoras `‖x‖² = ‖π(x)‖² + ‖x - π̂(x)‖²`. -/
theorem norm_sq_eq_norm_toCLM_sq_add (x : X) :
    ‖x‖ ^ 2 = ‖π.toCLM x‖ ^ 2 + ‖x - π.hat x‖ ^ 2 := by
  have horth : ⟪π.hat x, x - π.hat x⟫ = 0 := by
    rw [inner_sub_right, π.inner_hat_eq x (π.hat x), hat_idempotent, real_inner_comm, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hsum : π.hat x + (x - π.hat x) = x := by abel
  rw [hsum] at hpyth
  have hnorm_hat : ‖π.hat x‖ = ‖π.toCLM x‖ := π.adjoint.norm_map (π.toCLM x)
  rw [hnorm_hat] at hpyth
  linarith

/-- Bessel's inequality: `‖π(x)‖ ≤ ‖x‖`. -/
theorem norm_toCLM_le (x : X) : ‖π.toCLM x‖ ≤ ‖x‖ := by
  have hsq : ‖π.toCLM x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [π.norm_sq_eq_norm_toCLM_sq_add x, sq_nonneg ‖x - π.hat x‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq)

/-- `π̂` is a contraction: `‖π̂(x)‖ ≤ ‖x‖`. -/
theorem norm_hat_le (x : X) : ‖π.hat x‖ ≤ ‖x‖ := by
  rw [show ‖π.hat x‖ = ‖π.toCLM x‖ from π.adjoint.norm_map _]
  exact π.norm_toCLM_le x

/-- The range of `π*` is `span (range π.vec)`. -/
theorem range_adjoint :
    LinearMap.range π.adjoint.toLinearMap = Submodule.span ℝ (Set.range π.vec) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    change (∑ k, y.ofLp k • π.vec k) ∈ _
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨PiLp.single 2 i 1, ?_⟩
    change π.adjoint _ = _
    simp [adjoint_apply, PiLp.single_apply]

/-- `π̂ = π* ∘ π` coincides with Mathlib's orthogonal projection onto `span (range π.vec)`
(`(5.1.30)`). -/
theorem hat_eq_starProjection :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range π.vec)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range π.vec)
    π.hat = (Submodule.span ℝ (Set.range π.vec)).starProjection := by
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range π.vec)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range π.vec)
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← π.range_adjoint]
    exact ⟨π.toCLM x, rfl⟩
  · intro w hw
    rw [← π.range_adjoint] at hw
    obtain ⟨y, rfl⟩ := hw
    change ⟪x - π.hat x, π.adjoint y⟫ = 0
    rw [inner_sub_left, ← π.inner_toCLM_eq x y, ← π.inner_toCLM_eq (π.hat x) y]
    change ⟪π.toCLM x, y⟫ - ⟪π.toCLM (π.adjoint (π.toCLM x)), y⟫ = 0
    rw [π.toCLM_adjoint, sub_self]

/-- `π` is continuous with respect to the weak topology `WeakSpace ℝ X`. -/
theorem continuous_weakSpace :
    Continuous (fun x : WeakSpace ℝ X => π.toCLM ((toWeakSpace ℝ X).symm x)) := by
  have hcoord : Continuous (fun z : WeakSpace ℝ X => fun k : Fin d =>
      ⟪(toWeakSpace ℝ X).symm z, π.vec k⟫) := by
    refine continuous_pi (fun k => ?_)
    have h1 := WeakBilin.eval_continuous (topDualPairing ℝ X).flip (innerSL ℝ (π.vec k))
    refine h1.congr (fun z => ?_)
    change ⟪π.vec k, (toWeakSpace ℝ X).symm z⟫ = ⟪(toWeakSpace ℝ X).symm z, π.vec k⟫
    exact real_inner_comm _ _
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hcoord

/-- When the projection vectors belong to `span (range w.basis)`, `π` is globally continuous on
`WeakNormSpace w`. -/
theorem continuous_weakNorm {ι : Type*} [CompleteSpace X] (w : WeakNormData ι X)
    (h : ∀ k, π.vec k ∈ Submodule.span ℝ (Set.range w.basis)) :
    Continuous (fun x : WeakNormSpace w => π.toCLM x.val) := by
  have hcoord : Continuous (fun x : WeakNormSpace w => fun k : Fin d => ⟪x.val, π.vec k⟫) :=
    continuous_pi (fun k => w.continuous_inner_of_mem_span (h k))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hcoord

end OrthonormalProj

/-- The `m`-th coordinate orthonormal projection associated to `d : WeakNormData ℕ X`. -/
noncomputable def WeakNormData.stdProj [CompleteSpace X]
    (d : WeakNormData ℕ X) (m : ℕ) : OrthonormalProj m X where
  vec k := d.basis k.1
  orthonormal := d.basis.orthonormal.comp Fin.val Fin.val_injective

/-- The finite-rank projections `(d.stdProj m).hat x` converge strongly to `x` as `m → ∞`. -/
theorem WeakNormData.tendsto_stdProj_hat [CompleteSpace X]
    (d : WeakNormData ℕ X) (x : X) :
    Tendsto (fun m => (d.stdProj m).hat x) atTop (𝓝 x) := by
  have hsum : HasSum (fun n : ℕ => ⟪x, d.basis n⟫ • d.basis n) x := by
    have h := d.basis.hasSum_repr x
    refine h.congr_fun (fun n => ?_)
    rw [d.basis.repr_apply_apply, real_inner_comm]
  have ht := hsum.tendsto_sum_nat
  refine ht.congr (fun m => ?_)
  change ∑ n ∈ Finset.range m, ⟪x, d.basis n⟫ • d.basis n =
    ∑ k : Fin m, ⟪x, d.basis k.1⟫ • d.basis k.1
  rw [← Fin.sum_univ_eq_sum_range]

/-- A cylindrical function `φ = ψ ∘ π ∈ Cyl(X)` with smooth compactly supported profile
`ψ ∈ C_c^∞(ℝ^d)` (Definition 5.1.11, pp. 113–114). Note that `φ : X → ℝ` itself need not have
compact support unless `π` is injective. -/
structure CylindricalFun (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  /-- Dimension `d` of the target Euclidean space `ℝ^d`. -/
  dim : ℕ
  /-- The underlying orthonormal projection `π ∈ Π_d(X)`. -/
  proj : OrthonormalProj dim X
  /-- The smooth compactly supported profile `ψ ∈ C_c^∞(ℝ^d)`. -/
  profile : EuclideanSpace ℝ (Fin dim) → ℝ
  /-- Smoothness `ψ ∈ C^∞(ℝ^d)`. -/
  smooth : ContDiff ℝ ∞ profile
  /-- Compact support of `ψ`. -/
  hasCompactSupport : HasCompactSupport profile

namespace CylindricalFun

noncomputable instance : CoeFun (CylindricalFun X) (fun _ => X → ℝ) :=
  ⟨fun φ x => φ.profile (φ.proj.toCLM x)⟩

@[simp]
theorem coe_apply (φ : CylindricalFun X) (x : X) : φ x = φ.profile (φ.proj.toCLM x) := rfl

/-- Every cylindrical function is `C^∞` on `X`. -/
theorem contDiff (φ : CylindricalFun X) : ContDiff ℝ ∞ (φ : X → ℝ) :=
  ContDiff.comp φ.smooth φ.proj.toCLM.contDiff

/-- Every cylindrical function is bounded on `X`. -/
theorem bounded (φ : CylindricalFun X) : ∃ C : ℝ, ∀ x : X, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.smooth.continuous
  exact ⟨C, fun x => hC (φ.proj.toCLM x)⟩

/-- Every cylindrical function is globally Lipschitz on `X` (p. 114). -/
theorem exists_lipschitzWith (φ : CylindricalFun X) : ∃ K : ℝ≥0, LipschitzWith K (φ : X → ℝ) := by
  obtain ⟨K, hK⟩ := φ.smooth.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  refine ⟨K, ?_⟩
  intro x y
  calc edist (φ x) (φ y)
      ≤ K * edist (φ.proj.toCLM x) (φ.proj.toCLM y) := hK _ _
    _ ≤ K * edist x y := by
        gcongr
        rw [edist_dist, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact φ.proj.norm_toCLM_le (x - y)

/-- Fréchet differentiability of a cylindrical function (p. 114). -/
theorem differentiable (φ : CylindricalFun X) : Differentiable ℝ (φ : X → ℝ) :=
  φ.contDiff.differentiable (by simp)

/-- Fréchet derivative of `φ = ψ ∘ π` at `x`. -/
theorem hasFDerivAt (φ : CylindricalFun X) (x : X) :
    HasFDerivAt (φ : X → ℝ)
      ((fderiv ℝ φ.profile (φ.proj.toCLM x)).comp φ.proj.toCLM) x :=
  (φ.smooth.differentiable (by simp) (φ.proj.toCLM x)).hasFDerivAt.comp x
    φ.proj.toCLM.hasFDerivAt

/-- Gradient formula `∇(ψ ∘ π)(x) = π*(∇ψ(π(x)))` (p. 114). -/
theorem hasGradientAt [CompleteSpace X] (φ : CylindricalFun X) (x : X) :
    HasGradientAt (φ : X → ℝ) (φ.proj.adjoint (gradient φ.profile (φ.proj.toCLM x))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := φ.hasFDerivAt x
  have hg : HasGradientAt φ.profile (gradient φ.profile (φ.proj.toCLM x)) (φ.proj.toCLM x) :=
    (φ.smooth.differentiable (by simp) (φ.proj.toCLM x)).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  have hfd : fderiv ℝ φ.profile (φ.proj.toCLM x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin φ.dim))
        (gradient φ.profile (φ.proj.toCLM x)) := hg.fderiv
  have hcomp : InnerProductSpace.toDual ℝ X
      (φ.proj.adjoint (gradient φ.profile (φ.proj.toCLM x))) =
      (fderiv ℝ φ.profile (φ.proj.toCLM x)).comp φ.proj.toCLM := by
    ext v
    rw [hfd]
    change ⟪φ.proj.adjoint (gradient φ.profile (φ.proj.toCLM x)), v⟫ =
      ⟪gradient φ.profile (φ.proj.toCLM x), φ.proj.toCLM v⟫
    rw [real_inner_comm v (φ.proj.adjoint _),
      real_inner_comm (φ.proj.toCLM v) (gradient φ.profile (φ.proj.toCLM x))]
    exact (φ.proj.inner_toCLM_eq v _).symm
  rwa [hcomp]

/-- Explicit equality `gradient φ x = π*(gradient ψ (π x))` (p. 114). -/
theorem gradient_eq [CompleteSpace X] (φ : CylindricalFun X) (x : X) :
    gradient (φ : X → ℝ) x = φ.proj.adjoint (gradient φ.profile (φ.proj.toCLM x)) :=
  (φ.hasGradientAt x).gradient

/-- Every cylindrical function is continuous for the weak topology `WeakSpace ℝ X` (p. 114). -/
theorem continuous_weakSpace (φ : CylindricalFun X) :
    Continuous (fun x : WeakSpace ℝ X => φ ((toWeakSpace ℝ X).symm x)) :=
  φ.smooth.continuous.comp φ.proj.continuous_weakSpace

/-- If the projection vectors lie in `span (range w.basis)`, the cylindrical function is
globally continuous on `WeakNormSpace w` (p. 114). -/
theorem continuous_weakNorm {ι : Type*} [CompleteSpace X]
    (φ : CylindricalFun X) (w : WeakNormData ι X)
    (h : ∀ k, φ.proj.vec k ∈ Submodule.span ℝ (Set.range w.basis)) :
    Continuous (fun x : WeakNormSpace w => φ x.val) :=
  φ.smooth.continuous.comp (φ.proj.continuous_weakNorm w h)

/-- If `π` has a nonzero kernel vector and `ψ(0) ≠ 0`, then `φ = ψ ∘ π` does not have compact
support in `X`. -/
theorem not_hasCompactSupport_of_kernel (φ : CylindricalFun X) {v : X}
    (hv : v ≠ 0) (hker : φ.proj.toCLM v = 0) (hφ : φ.profile 0 ≠ 0) :
    ¬ HasCompactSupport (φ : X → ℝ) := by
  intro h
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X)).mp h.isCompact.isBounded
  let c : ℝ := (|C| + 1) / ‖v‖
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmem : c • v ∈ tsupport (φ : X → ℝ) := by
    apply subset_closure
    change φ.profile (φ.proj.toCLM (c • v)) ≠ 0
    simpa [map_smul, hker] using hφ
  have hb : ‖c • v‖ ≤ C := by simpa [Metric.mem_closedBall] using hC hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    show c * ‖v‖ = |C| + 1 from div_mul_cancel₀ _ (ne_of_gt hv')] at hb
  linarith [le_abs_self C]

/-- In finite dimension, a full-rank cylindrical function has compact support in `X`. -/
theorem hasCompactSupport_of_fullRank [FiniteDimensional ℝ X]
    (φ : CylindricalFun X) (h : φ.dim = Module.finrank ℝ X) :
    HasCompactSupport (φ : X → ℝ) := by
  have he : Module.finrank ℝ X = Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) := by simp [h]
  have hs : Function.Surjective φ.proj.toCLM := fun y => ⟨φ.proj.adjoint y, φ.proj.toCLM_adjoint y⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.proj.toCLM.toLinearMap)
    he).mpr hs
  let e := (LinearEquiv.ofBijective φ.proj.toCLM.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  exact φ.hasCompactSupport.comp_homeomorph e.toHomeomorph

/-- In finite dimension, every smooth compactly supported function `f ∈ C_c^∞(X)` is realized by
a full-rank cylindrical function. -/
theorem exists_fullRank_cylinder [FiniteDimensional ℝ X]
    (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport f) :
    ∃ φ : CylindricalFun X, φ.dim = Module.finrank ℝ X ∧ (φ : X → ℝ) = f := by
  let b := stdOrthonormalBasis ℝ X
  let π : OrthonormalProj (Module.finrank ℝ X) X := ⟨b, b.orthonormal⟩
  have he (x : X) : π.toCLM x = b.repr x := by
    ext k
    change ⟪x, b k⟫ = (b.repr x).ofLp k
    rw [b.repr_apply_apply, real_inner_comm]
  refine ⟨⟨_, π, f ∘ b.repr.symm, hf.comp b.repr.symm.toContinuousLinearEquiv.contDiff,
    hcomp.comp_homeomorph b.repr.symm.toHomeomorph⟩, rfl, ?_⟩
  ext x
  change f (b.repr.symm (π.toCLM x)) = f x
  simp [he]

/-- On `ℝ²`, there exists a rank-one cylindrical function whose support contains a line and
therefore fails to be compact. -/
theorem exists_plane_cylinder_not_hasCompactSupport :
    ∃ φ : CylindricalFun (EuclideanSpace ℝ (Fin 2)), φ.dim = 1 ∧
      ¬ HasCompactSupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  let e (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)
  let π : OrthonormalProj 1 (EuclideanSpace ℝ (Fin 2)) :=
    { vec := fun _ => e 0
      orthonormal := ⟨fun _ => by simp [e, EuclideanSpace.single],
        fun i j h => False.elim (h (Subsingleton.elim _ _))⟩ }
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : CylindricalFun (EuclideanSpace ℝ (Fin 2)) :=
    ⟨1, π, ψ, ψ.contDiff, ψ.hasCompactSupport⟩
  refine ⟨φ, rfl, not_hasCompactSupport_of_kernel φ (v := e 1) ?_ ?_ ?_⟩
  · simp [e, EuclideanSpace.single, PiLp.single_eq_zero_iff]
  · ext i
    change ⟪e 1, e 0⟫ = 0
    simp [e, EuclideanSpace.inner_single_left]
  · change ψ 0 ≠ 0
    rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)]
    exact one_ne_zero

end CylindricalFun

end Cylindrical

end GradientFlows
