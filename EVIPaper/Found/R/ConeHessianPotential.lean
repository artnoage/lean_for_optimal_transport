module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Cone Hessians of additive potentials

E6, equations (3.3)–(3.4). The quadratic form is evaluated on a base velocity and a radial velocity. The estimates cover smooth radial powers and pure powers.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open Set Filter Real
open scoped RealInnerProductSpace Topology

/-- `[pointwise]` **The `(d + 1) × (d + 1)` cone-Hessian quadratic form `(3.3)`.**
For `V : E → ℝ`, `x, v : E`, and `a : ℝ`:
`H_V(x)[(v, a)] = D²V(x)[v, v] + 2 V(x) ‖v‖² + 2 a DV(x)[v] + 2 V(x) a²`. -/
def coneHessianForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → ℝ) (x v : E) (a : ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ V) x v v + 2 * V x * ‖v‖ ^ 2 + 2 * a * fderiv ℝ V x v + 2 * V x * a ^ 2

/-- `[pointwise]` **Cone-Hessian lower bound `H_V(x) ⪰ lam I` on a set `S ⊆ E` (equation `(3.3)`).** -/
def ConeHessianLowerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (V : E → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ S, ∀ v : E, ∀ a : ℝ, lam * (‖v‖ ^ 2 + a ^ 2) ≤ coneHessianForm V x v a

/-- `[pointwise]` **The `(d + 1, d + 1)` entry of `H_V(x) ⪰ lam I` gives `lam ≤ 2 V(x)` on `S`.**
In particular, `ConeHessianLowerBound S V lam` automatically forces `V` to be bounded below by
`lam / 2` on `S`. -/
theorem ConeHessianLowerBound.two_mul_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {V : E → ℝ} {lam : ℝ} (h : ConeHessianLowerBound S V lam)
    {x : E} (hx : x ∈ S) : lam ≤ 2 * V x := by
  have h0 := h x hx 0 1
  simp only [coneHessianForm, map_zero, norm_zero, sq, mul_zero, zero_add, mul_one, add_zero] at h0
  linarith

/-- `[pointwise]` **Shifting `V` by a constant `c` shifts its cone-Hessian constant by `2 c`.** -/
theorem ConeHessianLowerBound.add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {V : E → ℝ} {lam : ℝ} (h : ConeHessianLowerBound S V lam) (c : ℝ) :
    ConeHessianLowerBound S (fun y ↦ V y + c) (lam + 2 * c) := by
  have hfd1 : fderiv ℝ (fun y ↦ V y + c) = fderiv ℝ V := by
    funext x
    exact fderiv_add_const c
  intro x hx v a
  have hx' := h x hx v a
  unfold coneHessianForm at hx' ⊢
  rw [hfd1]
  linarith

/-- `[scalar]` **Lemma 3.1(2a) (Exact cone-geodesic second variation identity for `r² V(x)`).**
Along `ẋ = v`, `ṙ = a r`, `ẍ = -2 a v`, `r̈ = r |v|²`, the excess
`(r² V)'' - lam (ṙ² + r² |v|²)` equals
`r² ((D²V + (2V - lam) I)[v, v] + 2 a ⟨∇V, v⟩ + (2V - lam) a²)`. -/
theorem cone_potential_second_deriv (r V lam gV d2V v2 a : ℝ) :
    let dr := a * r
    let ddr := r * v2
    let d2_r2V := 2 * (dr ^ 2 + r * ddr) * V + 4 * r * dr * gV + r ^ 2 * d2V + r ^ 2 * (-2 * a * gV)
    d2_r2V - lam * (dr ^ 2 + r ^ 2 * v2) =
      r ^ 2 * ((d2V + (2 * V - lam) * v2) + 2 * a * gV + (2 * V - lam) * a ^ 2) := by
  dsimp only
  ring

/-- `[scalar]` **Lemma 3.1(2b) (Exact radial/tangential cone `2α`-convexity of `α + β(1 + r²)^{m/2}` for all `m ≥ 0`).**
Verifies nonnegativity of the tangential eigenvalue and of the full radial `2 × 2` quadratic form
of `H_V(x) - 2 α I` for every `r ≥ 0`, every real `m ≥ 0`, `β ≥ 0`, and `α ∈ ℝ`. -/
theorem smooth_power_potential_cone_convex_scalar {r m α β : ℝ}
    (_hr : 0 ≤ r) (hm : 0 ≤ m) (hβ : 0 ≤ β) :
    let S := 1 + r ^ 2
    let V := α + β * S ^ (m / 2)
    let Vp := β * m * r * S ^ (m / 2 - 1)
    let Vpp := β * m * S ^ (m / 2 - 2) * ((m - 1) * r ^ 2 + 1)
    let tang := β * m * S ^ (m / 2 - 1) + (2 * V - 2 * α)
    0 ≤ tang ∧
      ∀ v_rad a : ℝ,
        0 ≤ (Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2 := by
  intro S V Vp Vpp tang
  have hS : 0 < S := by dsimp only [S]; positivity
  have hSm : 0 < S ^ (m / 2) := Real.rpow_pos_of_pos hS _
  have hSm1 : 0 < S ^ (m / 2 - 1) := Real.rpow_pos_of_pos hS _
  have hSm2 : 0 < S ^ (m / 2 - 2) := Real.rpow_pos_of_pos hS _
  refine ⟨?_, ?_⟩
  · dsimp only [tang, V]
    have : 2 * (α + β * S ^ (m / 2)) - 2 * α = 2 * β * S ^ (m / 2) := by ring
    rw [this]
    positivity
  · intro v_rad a
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · dsimp only [V, Vp, Vpp]; ring_nf; exact le_rfl
    have h22 : 0 < 2 * V - 2 * α := by
      dsimp only [V]
      have : 2 * (α + β * S ^ (m / 2)) - 2 * α = 2 * β * S ^ (m / 2) := by ring
      rw [this]
      positivity
    have hS2 : S ^ (m / 2 - 2) * S ^ 2 = S ^ (m / 2) := by
      rw [← Real.rpow_two S, ← Real.rpow_add hS]
      congr 1
      ring
    have hS12 : (S ^ (m / 2 - 1)) ^ 2 = S ^ (m / 2 - 2) * S ^ (m / 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hS.le, ← Real.rpow_add hS]
      congr 1
      ring
    have hdet :
        (Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2 =
          β ^ 2 * S ^ (m / 2 - 2) * S ^ (m / 2) *
            (4 * r ^ 4 + ((m - 1) ^ 2 + 7) * r ^ 2 + 2 * m + 4) := by
      have hV2 : 2 * V - 2 * α = 2 * β * S ^ (m / 2) := by dsimp only [V]; ring
      rw [add_sub_assoc, hV2]
      dsimp only [Vpp, Vp]
      have hS2' : S ^ (m / 2) = S ^ (m / 2 - 2) * S ^ 2 := hS2.symm
      calc
        (β * m * S ^ (m / 2 - 2) * ((m - 1) * r ^ 2 + 1) + 2 * β * S ^ (m / 2)) *
              (2 * β * S ^ (m / 2)) -
            (β * m * r * S ^ (m / 2 - 1)) ^ 2
            = β ^ 2 * S ^ (m / 2 - 2) * S ^ (m / 2) *
                (2 * m * ((m - 1) * r ^ 2 + 1) + 4 * S ^ 2) -
              β ^ 2 * m ^ 2 * r ^ 2 * (S ^ (m / 2 - 1)) ^ 2 := by
                conv_lhs => rw [hS2']
                conv_rhs => rw [hS2']
                ring
        _ = β ^ 2 * S ^ (m / 2 - 2) * S ^ (m / 2) *
              (2 * m * ((m - 1) * r ^ 2 + 1) + 4 * S ^ 2 - m ^ 2 * r ^ 2) := by
                rw [hS12]; ring
        _ = β ^ 2 * S ^ (m / 2 - 2) * S ^ (m / 2) *
              (4 * r ^ 4 + ((m - 1) ^ 2 + 7) * r ^ 2 + 2 * m + 4) := by
                dsimp only [S]; ring
    have hdet_nn : 0 ≤ (Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2 := by
      rw [hdet]
      have hpoly : 0 ≤ 4 * r ^ 4 + ((m - 1) ^ 2 + 7) * r ^ 2 + 2 * m + 4 := by positivity
      positivity
    have hquad :
        (2 * V - 2 * α) *
            ((Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2) =
          ((2 * V - 2 * α) * a + Vp * v_rad) ^ 2 +
            ((Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2) * v_rad ^ 2 := by ring
    nlinarith [sq_nonneg ((2 * V - 2 * α) * a + Vp * v_rad), sq_nonneg v_rad]

/-- `[scalar]` **Lemma 3.1(2c) (Exact radial/tangential cone `2α`-convexity of `α + β r^m` for all `m ≥ 2`).** -/
theorem power_potential_cone_convex_scalar {r m α β : ℝ}
    (hr : 0 < r) (hm : 2 ≤ m) (hβ : 0 ≤ β) :
    let V := α + β * r ^ m
    let Vp := β * m * r ^ (m - 1)
    let Vpp := β * m * (m - 1) * r ^ (m - 2)
    0 ≤ β * m * r ^ (m - 2) + (2 * V - 2 * α) ∧
      ∀ v_rad a : ℝ,
        0 ≤ (Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2 := by
  intro V Vp Vpp
  have hrm : 0 < r ^ m := Real.rpow_pos_of_pos hr _
  have hrm2 : 0 < r ^ (m - 2) := Real.rpow_pos_of_pos hr _
  refine ⟨?_, ?_⟩
  · dsimp only [V]
    have : 2 * (α + β * r ^ m) - 2 * α = 2 * β * r ^ m := by ring
    rw [this]
    positivity
  · intro v_rad a
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · dsimp only [V, Vp, Vpp]; ring_nf; exact le_rfl
    have h22 : 0 < 2 * V - 2 * α := by
      dsimp only [V]
      have : 2 * (α + β * r ^ m) - 2 * α = 2 * β * r ^ m := by ring
      rw [this]
      positivity
    have hr1 : (r ^ (m - 1)) ^ 2 = r ^ (m - 2) * r ^ m := by
      rw [← Real.rpow_two, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      ring
    have hr2 : r ^ m = r ^ (m - 2) * r ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hr]
      congr 1
      ring
    have hdet :
        (Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2 =
          β ^ 2 * r ^ (m - 2) * r ^ m * (m * (m - 2) + 4 * r ^ 2) := by
      have hV2 : 2 * V - 2 * α = 2 * β * r ^ m := by dsimp only [V]; ring
      rw [add_sub_assoc, hV2]
      dsimp only [Vpp, Vp]
      calc
        (β * m * (m - 1) * r ^ (m - 2) + 2 * β * r ^ m) * (2 * β * r ^ m) -
            (β * m * r ^ (m - 1)) ^ 2
            = β ^ 2 * r ^ (m - 2) * r ^ m * (2 * m * (m - 1) + 4 * r ^ 2) -
              β ^ 2 * m ^ 2 * (r ^ (m - 1)) ^ 2 := by
                conv_lhs => rw [hr2]
                conv_rhs => rw [hr2]
                ring
        _ = β ^ 2 * r ^ (m - 2) * r ^ m * (m * (m - 2) + 4 * r ^ 2) := by rw [hr1]; ring
    have hdet_nn : 0 ≤ (Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2 := by
      rw [hdet]
      have hm2 : 0 ≤ m - 2 := by linarith
      positivity
    have hquad :
        (2 * V - 2 * α) *
            ((Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2) =
          ((2 * V - 2 * α) * a + Vp * v_rad) ^ 2 +
            ((Vpp + 2 * V - 2 * α) * (2 * V - 2 * α) - Vp ^ 2) * v_rad ^ 2 := by ring
    nlinarith [sq_nonneg ((2 * V - 2 * α) * a + Vp * v_rad), sq_nonneg v_rad]

private theorem hasFDerivAt_one_add_norm_sq_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p)
      ((2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1)) • innerSL ℝ x) x := by
  have hS : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * (1 + ‖x‖ ^ 2) ^ (p - 1)) (1 + ‖x‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hS)
  have hcomp := h2.comp_hasFDerivAt x h1
  change HasFDerivAt (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ p) _ x at hcomp
  convert hcomp using 1
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private theorem fderiv_fderiv_apply_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : E → ℝ} {x w : E} {L : E →L[ℝ] ℝ}
    (hdiff2 : DifferentiableAt ℝ (fderiv ℝ V) x)
    (hL : HasFDerivAt (fun y : E ↦ fderiv ℝ V y w) L x) (v : E) :
    fderiv ℝ (fderiv ℝ V) x v w = L v := by
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hdiff2.hasFDerivAt
  change HasFDerivAt (fun y : E ↦ fderiv ℝ V y w) _ x at hcomp
  have heq := hcomp.unique hL
  exact congrArg (fun f : E →L[ℝ] ℝ ↦ f v) heq

/-- `[pointwise]` **Lemma 3.1(2) for `V(x) = α + β (1 + ‖x‖²)^{m/2}` on any real inner product space.**
For every `α ∈ ℝ`, `β ≥ 0`, and every real `m ≥ 0`, `V(x) = α + β (1 + ‖x‖²)^{m/2}` is `C²` on `E`
and satisfies the exact Fréchet cone-Hessian lower bound `ConeHessianLowerBound Set.univ V (2 * α)`. -/
theorem smoothPowerPotential_coneHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β m : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (m / 2)
    ContDiff ℝ 2 V ∧ ConeHessianLowerBound Set.univ V (2 * α) := by
  intro V
  have hcont2 : ContDiff ℝ 2 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hS : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    have hbase : ContDiffAt ℝ 2 (fun y : E ↦ 1 + ‖y‖ ^ 2) x :=
      contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt
    have hrpow : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (m / 2)) (1 + ‖x‖ ^ 2) :=
      Real.contDiffAt_rpow_const (Or.inl hS)
    have hcomp := hrpow.comp x hbase
    change ContDiffAt ℝ 2 (fun y : E ↦ (1 + ‖y‖ ^ 2) ^ (m / 2)) x at hcomp
    exact contDiffAt_const.add (contDiffAt_const.mul hcomp)
  have hfd1_at : ∀ x : E,
      HasFDerivAt V ((β * m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1)) • innerSL ℝ x) x := by
    intro x
    have h := ((hasFDerivAt_one_add_norm_sq_rpow (m / 2) x).const_mul β).const_add α
    convert h using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hfd1 : fderiv ℝ V = fun x : E ↦ (β * m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1)) • innerSL ℝ x := by
    funext x
    exact (hfd1_at x).fderiv
  refine ⟨hcont2, ?_⟩
  intro x _ v a
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hcont2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1eval : fderiv ℝ V x v = β * m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ⟪x, v⟫ := by
    rw [hfd1]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have h2eval :
      fderiv ℝ (fderiv ℝ V) x v v =
        β * m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ‖v‖ ^ 2 +
          β * m * (m - 2) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 2) * ⟪x, v⟫ ^ 2 := by
    have hφ :
        HasFDerivAt (fun y : E ↦ β * m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1))
          ((β * m * (m - 2) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 2)) • innerSL ℝ x) x := by
      have h := (hasFDerivAt_one_add_norm_sq_rpow (m / 2 - 1) x).const_mul (β * m)
      convert h using 1
      ext u
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [show m / 2 - 1 - 1 = m / 2 - 2 by ring]
      ring
    have hlin : HasFDerivAt (fun y : E ↦ ⟪y, v⟫) (innerSL ℝ v) x := by
      have h := (innerSL ℝ v).hasFDerivAt (x := x)
      convert h using 1
      funext y
      exact real_inner_comm v y
    have hmul := hφ.fun_mul hlin
    have hfun : (fun y : E ↦ fderiv ℝ V y v) =
        fun y : E ↦ β * m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1) * ⟪y, v⟫ := by
      funext y
      rw [hfd1]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [← hfun] at hmul
    rw [fderiv_fderiv_apply_eq_of_hasFDerivAt hdiff2 hmul v]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
    ring
  unfold coneHessianForm
  rw [h1eval, h2eval]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [V, norm_zero, sq, mul_zero, add_zero, Real.one_rpow, mul_one, inner_zero_left]
    have h1 : 0 ≤ β * m * ‖v‖ ^ 2 := by positivity
    have h2 : 0 ≤ 2 * β * ‖v‖ ^ 2 := by positivity
    have h3 : 0 ≤ 2 * β * a ^ 2 := by positivity
    linarith [show ‖v‖ * ‖v‖ = ‖v‖ ^ 2 by ring, show a * a = a ^ 2 by ring]
  · let r : ℝ := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    let v_rad : ℝ := ⟪x, v⟫ / r
    let v_tan_sq : ℝ := ‖v‖ ^ 2 - v_rad ^ 2
    have hcs : ⟪x, v⟫ ^ 2 ≤ r ^ 2 * ‖v‖ ^ 2 := by
      have h := abs_real_inner_le_norm x v
      have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v)) |>.mpr h
      simpa [r, sq_abs, mul_pow] using hsq
    have hv_tan_nn : 0 ≤ v_tan_sq := by
      dsimp only [v_tan_sq, v_rad]
      rw [sub_nonneg, div_pow, div_le_iff₀ (sq_pos_of_pos hr)]
      linarith
    have hinner : ⟪x, v⟫ = r * v_rad := by
      dsimp only [v_rad]
      exact (mul_div_cancel₀ _ hr.ne').symm
    have hv_norm : ‖v‖ ^ 2 = v_rad ^ 2 + v_tan_sq := by
      dsimp only [v_tan_sq]
      ring
    have hS : 0 < 1 + r ^ 2 := by positivity
    have hS1 : (1 + r ^ 2) ^ (m / 2 - 1) = (1 + r ^ 2) ^ (m / 2 - 2) * (1 + r ^ 2) := by
      rw [← Real.rpow_add_one hS.ne']
      congr 1
      ring
    obtain ⟨htang, hrad⟩ := smooth_power_potential_cone_convex_scalar hr.le hm hβ
    have hrad' := hrad v_rad a
    have hsplit :
        (β * m * (1 + r ^ 2) ^ (m / 2 - 1) * ‖v‖ ^ 2 +
            β * m * (m - 2) * (1 + r ^ 2) ^ (m / 2 - 2) * ⟪x, v⟫ ^ 2 +
            2 * (α + β * (1 + r ^ 2) ^ (m / 2)) * ‖v‖ ^ 2 +
            2 * a * (β * m * (1 + r ^ 2) ^ (m / 2 - 1) * ⟪x, v⟫) +
            2 * (α + β * (1 + r ^ 2) ^ (m / 2)) * a ^ 2) -
          2 * α * (‖v‖ ^ 2 + a ^ 2) =
        (β * m * (1 + r ^ 2) ^ (m / 2 - 1) + (2 * (α + β * (1 + r ^ 2) ^ (m / 2)) - 2 * α)) *
            v_tan_sq +
          ((β * m * (1 + r ^ 2) ^ (m / 2 - 2) * ((m - 1) * r ^ 2 + 1) +
              2 * (α + β * (1 + r ^ 2) ^ (m / 2)) - 2 * α) * v_rad ^ 2 +
            2 * (β * m * r * (1 + r ^ 2) ^ (m / 2 - 1)) * v_rad * a +
            (2 * (α + β * (1 + r ^ 2) ^ (m / 2)) - 2 * α) * a ^ 2) := by
      rw [hinner, hv_norm]
      have hcomb :
          β * m * (1 + r ^ 2) ^ (m / 2 - 1) * v_rad ^ 2 +
              β * m * (m - 2) * (1 + r ^ 2) ^ (m / 2 - 2) * (r * v_rad) ^ 2 =
            β * m * (1 + r ^ 2) ^ (m / 2 - 2) * ((m - 1) * r ^ 2 + 1) * v_rad ^ 2 := by
        rw [hS1]
        ring
      linear_combination hcomb
    have hnn : 0 ≤
        (β * m * (1 + r ^ 2) ^ (m / 2 - 1) + (2 * (α + β * (1 + r ^ 2) ^ (m / 2)) - 2 * α)) *
          v_tan_sq := mul_nonneg htang hv_tan_nn
    dsimp only [V]
    change 2 * α * (‖v‖ ^ 2 + a ^ 2) ≤
      β * m * (1 + r ^ 2) ^ (m / 2 - 1) * ‖v‖ ^ 2 +
        β * m * (m - 2) * (1 + r ^ 2) ^ (m / 2 - 2) * ⟪x, v⟫ ^ 2 +
        2 * (α + β * (1 + r ^ 2) ^ (m / 2)) * ‖v‖ ^ 2 +
        2 * a * (β * m * (1 + r ^ 2) ^ (m / 2 - 1) * ⟪x, v⟫) +
        2 * (α + β * (1 + r ^ 2) ^ (m / 2)) * a ^ 2
    linarith

/-- `[pointwise]` **Sharper `m = 2` cone-Hessian constant `2 (α + β)` for `V(x) = α + β (1 + ‖x‖²)`.**
Records `codex`'s observation that at `m = 2` the exact identity
`H_V(x)[(v, a)] - 2(α + β)(‖v‖² + a²) = 2 β ‖v + a • x‖² + 2 β ‖x‖² ‖v‖² ≥ 0` holds globally. -/
theorem smoothPowerPotential_quadratic_coneHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ} (hβ : 0 ≤ β) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2)
    ContDiff ℝ 2 V ∧ ConeHessianLowerBound Set.univ V (2 * (α + β)) := by
  intro V
  have hcont2 : ContDiff ℝ 2 V :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ)))
  have hfd1_at : ∀ x : E, HasFDerivAt V ((2 * β) • innerSL ℝ x) x := by
    intro x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).const_mul β).const_add α
    convert h using 1
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  have hfd1 : fderiv ℝ V = fun x : E ↦ (2 * β) • innerSL ℝ x := by
    funext x
    exact (hfd1_at x).fderiv
  refine ⟨hcont2, ?_⟩
  intro x _ v a
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ V) x :=
    (hcont2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1eval : fderiv ℝ V x v = 2 * β * ⟪x, v⟫ := by
    rw [hfd1]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
  have h2eval : fderiv ℝ (fderiv ℝ V) x v v = 2 * β * ‖v‖ ^ 2 := by
    have hlin : HasFDerivAt (fun y : E ↦ 2 * β * ⟪y, v⟫) ((2 * β) • innerSL ℝ v) x := by
      have h := ((innerSL ℝ v).hasFDerivAt (x := x)).const_mul (2 * β)
      convert h using 1
      funext y
      rw [innerSL_apply_apply, real_inner_comm v y]
    have hfun : (fun y : E ↦ fderiv ℝ V y v) = fun y : E ↦ 2 * β * ⟪y, v⟫ := by
      funext y
      rw [hfd1]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [← hfun] at hlin
    rw [fderiv_fderiv_apply_eq_of_hasFDerivAt hdiff2 hlin v]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
  unfold coneHessianForm
  rw [h1eval, h2eval]
  have hsq : ‖v + a • x‖ ^ 2 = ‖v‖ ^ 2 + 2 * a * ⟪x, v⟫ + a ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm]
    ring
  have hcomb :
      2 * β * ‖v‖ ^ 2 + 2 * (α + β * (1 + ‖x‖ ^ 2)) * ‖v‖ ^ 2 + 2 * a * (2 * β * ⟪x, v⟫) +
          2 * (α + β * (1 + ‖x‖ ^ 2)) * a ^ 2 - 2 * (α + β) * (‖v‖ ^ 2 + a ^ 2) =
        2 * β * ‖v + a • x‖ ^ 2 + 2 * β * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hsq]
    ring
  have h1 : 0 ≤ 2 * β * ‖v + a • x‖ ^ 2 := by positivity
  have h2 : 0 ≤ 2 * β * ‖x‖ ^ 2 * ‖v‖ ^ 2 := by positivity
  dsimp only [V]
  linarith

private theorem hasFDerivAt_norm_rpow_of_gt_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℝ} (hm : 2 < m) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ m) ((m * ‖x‖ ^ (m - 2)) • innerSL ℝ x) x := by
  by_cases hx : x = 0
  · subst hx
    have hzero : (m * ‖(0 : E)‖ ^ (m - 2)) • innerSL ℝ (0 : E) = 0 := by simp
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    have hm1 : 0 < m - 1 := by linarith
    have htend : Tendsto (fun h : E ↦ ‖h‖ ^ (m - 1)) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun h : E ↦ ‖h‖ ^ (m - 1)) :=
        (Real.continuous_rpow_const hm1.le).comp continuous_norm
      simpa [Real.zero_rpow hm1.ne'] using h.tendsto (0 : E)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
    simp only [zero_add, norm_zero, Real.zero_rpow (by linarith : m ≠ 0), sub_zero, zero_apply,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) m)]
    by_cases hh0 : h = 0
    · subst hh0
      simp [Real.zero_rpow (by linarith : m ≠ 0)]
    · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
      have hpow : ‖h‖ ^ m = ‖h‖ ^ (m - 1) * ‖h‖ := by
        rw [← Real.rpow_add_one hpos.ne']
        congr 1
        ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hh.le hpos.le
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (m / 2)) (m / 2 * (‖x‖ ^ 2) ^ (m / 2 - 1)) (‖x‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hsq_pos.ne')
    have h2 := h1.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    change HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2) ^ (m / 2)) _ x at h2
    have heq : (fun y : E ↦ (‖y‖ ^ 2) ^ (m / 2)) = (fun y : E ↦ ‖y‖ ^ m) := by
      funext y
      rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
    rw [heq] at h2
    convert h2 using 1
    ext v
    have hpow : (‖x‖ ^ 2) ^ (m / 2 - 1) = ‖x‖ ^ (m - 2) := by
      rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hpos.le]
      congr 1
      ring
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, hpow]
    ring

/-- `[pointwise]` **Lemma 3.1(2) for `V(x) = α + β ‖x‖^m` (`m ≥ 2`) on any real inner product space.**
For every `α ∈ ℝ`, `β ≥ 0`, and every real `m ≥ 2`, `V(x) = α + β ‖x‖^m` is `C²` on `E` and
satisfies `ConeHessianLowerBound Set.univ V (2 * α)`. -/
theorem purePowerPotential_coneHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β m : ℝ} (hm : 2 ≤ m) (hβ : 0 ≤ β) :
    let V : E → ℝ := fun x ↦ α + β * ‖x‖ ^ m
    ContDiff ℝ 2 V ∧ ConeHessianLowerBound Set.univ V (2 * α) := by
  intro V
  rcases eq_or_lt_of_le hm with rfl | hmgt
  · have hVeq : V = fun x : E ↦ (α - β) + β * (1 + ‖x‖ ^ 2) := by
      funext x
      simp only [V, Real.rpow_two]
      ring
    obtain ⟨hC, hH⟩ := smoothPowerPotential_quadratic_coneHessian (E := E) (α := α - β) hβ
    rw [← hVeq] at hC hH
    rw [show 2 * (α - β + β) = 2 * α by ring] at hH
    exact ⟨hC, hH⟩
  · have hm0 : 0 < m := by linarith
    have hm2 : 0 < m - 2 := by linarith
    have hfd1_at : ∀ x : E,
        HasFDerivAt V ((β * m * ‖x‖ ^ (m - 2)) • innerSL ℝ x) x := by
      intro x
      have h := ((hasFDerivAt_norm_rpow_of_gt_two hmgt x).const_mul β).const_add α
      convert h using 1
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    have hfd1 : fderiv ℝ V = fun x : E ↦ (β * m * ‖x‖ ^ (m - 2)) • innerSL ℝ x := by
      funext x
      exact (hfd1_at x).fderiv
    have hc2_ne : ∀ x : E, x ≠ 0 → ContDiffAt ℝ 2 V x := by
      intro x hx
      have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have hbase : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
      have hrpow : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (m / 2)) (‖x‖ ^ 2) :=
        Real.contDiffAt_rpow_const (Or.inl hsq_ne)
      have hcomp := hrpow.comp x hbase
      change ContDiffAt ℝ 2 (fun y : E ↦ (‖y‖ ^ 2) ^ (m / 2)) x at hcomp
      have heq : (fun y : E ↦ (‖y‖ ^ 2) ^ (m / 2)) = (fun y : E ↦ ‖y‖ ^ m) := by
        funext y
        rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg y)]
        congr 1
        ring
      rw [heq] at hcomp
      exact contDiffAt_const.add (contDiffAt_const.mul hcomp)
    have hfd2_zero : HasFDerivAt (fderiv ℝ V) (0 : E →L[ℝ] (E →L[ℝ] ℝ)) 0 := by
      rw [hfd1, hasFDerivAt_iff_isLittleO_nhds_zero]
      have htend : Tendsto (fun h : E ↦ |β| * m * ‖h‖ ^ (m - 2)) (𝓝 0) (𝓝 0) := by
        have h : Continuous (fun h : E ↦ |β| * m * ‖h‖ ^ (m - 2)) :=
          continuous_const.mul ((Real.continuous_rpow_const hm2.le).comp continuous_norm)
        simpa [Real.zero_rpow hm2.ne'] using h.tendsto (0 : E)
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [htend.eventually (gt_mem_nhds hc)] with h hh
      simp only [zero_add, norm_zero, Real.zero_rpow hm2.ne', mul_zero, zero_smul, sub_zero,
        zero_apply]
      calc
        ‖(β * m * ‖h‖ ^ (m - 2)) • innerSL ℝ h‖
            = |β * m * ‖h‖ ^ (m - 2)| * ‖innerSL ℝ h‖ := norm_smul _ _
        _ ≤ (|β| * m * ‖h‖ ^ (m - 2)) * ‖h‖ := by
              rw [abs_mul, abs_mul, abs_of_pos hm0,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
              exact mul_le_mul_of_nonneg_left (innerSL_apply_norm ℝ h).le (by positivity)
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
    have hfd2_diff : Differentiable ℝ (fderiv ℝ V) := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact hfd2_zero.differentiableAt
      · exact ((hc2_ne x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h2eval_ne : ∀ x : E, x ≠ 0 → ∀ v w : E,
        fderiv ℝ (fderiv ℝ V) x v w =
          β * m * ‖x‖ ^ (m - 2) * ⟪v, w⟫ +
            β * m * (m - 2) * ‖x‖ ^ (m - 4) * ⟪x, v⟫ * ⟪x, w⟫ := by
      intro x hx v w
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
      have hφ_rpow :=
        (Real.hasDerivAt_rpow_const (p := (m - 2) / 2) (Or.inl hsq_pos.ne')).comp_hasFDerivAt x
          (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      change HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2) ^ ((m - 2) / 2)) _ x at hφ_rpow
      have hφ_eq : (fun y : E ↦ (‖y‖ ^ 2) ^ ((m - 2) / 2)) = (fun y : E ↦ ‖y‖ ^ (m - 2)) := by
        funext y
        rw [← Real.rpow_two ‖y‖, ← Real.rpow_mul (norm_nonneg y)]
        congr 1
        ring
      rw [hφ_eq] at hφ_rpow
      have hφ :
          HasFDerivAt (fun y : E ↦ β * m * ‖y‖ ^ (m - 2))
            ((β * m * (m - 2) * ‖x‖ ^ (m - 4)) • innerSL ℝ x) x := by
        convert hφ_rpow.const_mul (β * m) using 1
        ext u
        have hpow : (‖x‖ ^ 2) ^ ((m - 2) / 2 - 1) = ‖x‖ ^ (m - 4) := by
          rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul hpos.le]
          congr 1
          ring
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, hpow]
        ring
      have hlin : HasFDerivAt (fun y : E ↦ ⟪y, w⟫) (innerSL ℝ w) x := by
        have h := (innerSL ℝ w).hasFDerivAt (x := x)
        convert h using 1
        funext y
        exact real_inner_comm w y
      have hmul := hφ.fun_mul hlin
      have hfun : (fun y : E ↦ fderiv ℝ V y w) = fun y : E ↦ β * m * ‖y‖ ^ (m - 2) * ⟪y, w⟫ := by
        funext y
        rw [hfd1]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [← hfun] at hmul
      rw [fderiv_fderiv_apply_eq_of_hasFDerivAt (hfd2_diff x) hmul v]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
      rw [real_inner_comm w v]
      ring
    have hcont2 : ContDiff ℝ 2 V := by
      rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hfd1_at x).differentiableAt, fun h ↦ by simp at h, ?_⟩
      rw [contDiff_one_iff_fderiv]
      refine ⟨hfd2_diff, ?_⟩
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousAt, hfd2_zero.fderiv, tendsto_iff_norm_sub_tendsto_zero]
        have hM_nn : 0 ≤ |β| * m * (m - 1) := by
          have : 0 ≤ m - 1 := by linarith
          positivity
        have htend : Tendsto (fun y : E ↦ (|β| * m * (m - 1)) * ‖y‖ ^ (m - 2)) (𝓝 0) (𝓝 0) := by
          have h : Continuous (fun y : E ↦ (|β| * m * (m - 1)) * ‖y‖ ^ (m - 2)) :=
            continuous_const.mul ((Real.continuous_rpow_const hm2.le).comp continuous_norm)
          simpa [Real.zero_rpow hm2.ne'] using h.tendsto (0 : E)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) htend
        rw [sub_zero]
        by_cases hy : y = 0
        · subst hy
          rw [hfd2_zero.fderiv, norm_zero, norm_zero, Real.zero_rpow hm2.ne', mul_zero]
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
          apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
          intro v
          apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
          intro w
          rw [h2eval_ne y hy v w, Real.norm_eq_abs]
          have hpow : ‖y‖ ^ (m - 4) * ‖y‖ * ‖y‖ = ‖y‖ ^ (m - 2) := by
            rw [mul_assoc, ← sq, ← Real.rpow_two ‖y‖, ← Real.rpow_add hypos]
            congr 1
            ring
          have h1 : |β * m * ‖y‖ ^ (m - 2) * ⟪v, w⟫| ≤
              |β| * m * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hm0,
              abs_of_nonneg (Real.rpow_nonneg hypos.le _)]
            have := abs_real_inner_le_norm v w
            calc
              |β| * m * ‖y‖ ^ (m - 2) * |⟪v, w⟫|
                  ≤ |β| * m * ‖y‖ ^ (m - 2) * (‖v‖ * ‖w‖) := by gcongr
              _ = |β| * m * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := by ring
          have h2 : |β * m * (m - 2) * ‖y‖ ^ (m - 4) * ⟪y, v⟫ * ⟪y, w⟫| ≤
              |β| * m * (m - 2) * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hm0, abs_of_pos hm2,
              abs_of_nonneg (Real.rpow_nonneg hypos.le _)]
            have hv := abs_real_inner_le_norm y v
            have hw := abs_real_inner_le_norm y w
            calc
              |β| * m * (m - 2) * ‖y‖ ^ (m - 4) * |⟪y, v⟫| * |⟪y, w⟫|
                  ≤ |β| * m * (m - 2) * ‖y‖ ^ (m - 4) * (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) := by gcongr
              _ = |β| * m * (m - 2) * (‖y‖ ^ (m - 4) * ‖y‖ * ‖y‖) * ‖v‖ * ‖w‖ := by ring
              _ = |β| * m * (m - 2) * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := by rw [hpow]
          calc
            |β * m * ‖y‖ ^ (m - 2) * ⟪v, w⟫ +
                β * m * (m - 2) * ‖y‖ ^ (m - 4) * ⟪y, v⟫ * ⟪y, w⟫|
                ≤ |β * m * ‖y‖ ^ (m - 2) * ⟪v, w⟫| +
                    |β * m * (m - 2) * ‖y‖ ^ (m - 4) * ⟪y, v⟫ * ⟪y, w⟫| := abs_add_le _ _
            _ ≤ |β| * m * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ +
                  |β| * m * (m - 2) * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := add_le_add h1 h2
            _ = |β| * m * (m - 1) * ‖y‖ ^ (m - 2) * ‖v‖ * ‖w‖ := by ring
      · have h1 : ContDiffAt ℝ 1 (fderiv ℝ V) x := (hc2_ne x hx).fderiv_right (m := 1) (by norm_num)
        exact (h1.fderiv_right (m := 0) le_rfl).continuousAt
    refine ⟨hcont2, ?_⟩
    intro x _ v a
    unfold coneHessianForm
    by_cases hx0 : x = 0
    · subst hx0
      rw [hfd2_zero.fderiv, hfd1]
      simp only [V, norm_zero, Real.zero_rpow hm0.ne', Real.zero_rpow hm2.ne', mul_zero,
        add_zero, zero_smul, zero_apply]
      linarith
    · rw [h2eval_ne x hx0 v v, hfd1]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      let r : ℝ := ‖x‖
      have hr : 0 < r := norm_pos_iff.mpr hx0
      let v_rad : ℝ := ⟪x, v⟫ / r
      let v_tan_sq : ℝ := ‖v‖ ^ 2 - v_rad ^ 2
      have hcs : ⟪x, v⟫ ^ 2 ≤ r ^ 2 * ‖v‖ ^ 2 := by
        have h := abs_real_inner_le_norm x v
        have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v)) |>.mpr h
        simpa [r, sq_abs, mul_pow] using hsq
      have hv_tan_nn : 0 ≤ v_tan_sq := by
        dsimp only [v_tan_sq, v_rad]
        rw [sub_nonneg, div_pow, div_le_iff₀ (sq_pos_of_pos hr)]
        linarith
      have hinner : ⟪x, v⟫ = r * v_rad := (mul_div_cancel₀ _ hr.ne').symm
      have hv_norm : ‖v‖ ^ 2 = v_rad ^ 2 + v_tan_sq := by dsimp only [v_tan_sq]; ring
      have hr2 : r ^ (m - 4) * r ^ 2 = r ^ (m - 2) := by
        rw [← Real.rpow_two r, ← Real.rpow_add hr]
        congr 1
        ring
      have hr1 : r ^ (m - 2) * r = r ^ (m - 1) := by
        rw [← Real.rpow_add_one hr.ne']
        congr 1
        ring
      obtain ⟨htang, hrad⟩ := power_potential_cone_convex_scalar hr hm hβ
      have hrad' := hrad v_rad a
      dsimp only [V]
      change 2 * α * (‖v‖ ^ 2 + a ^ 2) ≤
        β * m * r ^ (m - 2) * ‖v‖ ^ 2 +
          β * m * (m - 2) * r ^ (m - 4) * ⟪x, v⟫ * ⟪x, v⟫ +
          2 * (α + β * r ^ m) * ‖v‖ ^ 2 +
          2 * a * (β * m * r ^ (m - 2) * ⟪x, v⟫) +
          2 * (α + β * r ^ m) * a ^ 2
      have hsplit :
          (β * m * r ^ (m - 2) * ‖v‖ ^ 2 +
              β * m * (m - 2) * r ^ (m - 4) * ⟪x, v⟫ * ⟪x, v⟫ +
              2 * (α + β * r ^ m) * ‖v‖ ^ 2 +
              2 * a * (β * m * r ^ (m - 2) * ⟪x, v⟫) +
              2 * (α + β * r ^ m) * a ^ 2) -
            2 * α * (‖v‖ ^ 2 + a ^ 2) =
          (β * m * r ^ (m - 2) + (2 * (α + β * r ^ m) - 2 * α)) * v_tan_sq +
            ((β * m * (m - 1) * r ^ (m - 2) + 2 * (α + β * r ^ m) - 2 * α) * v_rad ^ 2 +
              2 * (β * m * r ^ (m - 1)) * v_rad * a +
              (2 * (α + β * r ^ m) - 2 * α) * a ^ 2) := by
        rw [hinner, hv_norm]
        have hcomb1 :
            β * m * r ^ (m - 2) * v_rad ^ 2 +
                β * m * (m - 2) * r ^ (m - 4) * (r * v_rad) * (r * v_rad) =
              β * m * (m - 1) * r ^ (m - 2) * v_rad ^ 2 := by
          calc
            β * m * r ^ (m - 2) * v_rad ^ 2 +
                β * m * (m - 2) * r ^ (m - 4) * (r * v_rad) * (r * v_rad)
                = β * m * r ^ (m - 2) * v_rad ^ 2 +
                    β * m * (m - 2) * (r ^ (m - 4) * r ^ 2) * v_rad ^ 2 := by ring
            _ = β * m * (m - 1) * r ^ (m - 2) * v_rad ^ 2 := by rw [hr2]; ring
        have hcomb2 :
            2 * a * (β * m * r ^ (m - 2) * (r * v_rad)) =
              2 * (β * m * r ^ (m - 1)) * v_rad * a := by
          calc
            2 * a * (β * m * r ^ (m - 2) * (r * v_rad))
                = 2 * (β * m * (r ^ (m - 2) * r)) * v_rad * a := by ring
            _ = 2 * (β * m * r ^ (m - 1)) * v_rad * a := by rw [hr1]
        linear_combination hcomb1 + hcomb2
      have hnn := mul_nonneg htang hv_tan_nn
      linarith

/-- `[pointwise]` **Compact-set cone-Hessian lower bound for `-W`.**
If `W : V → ℝ` is `C²` on an open set `U` and `K ⊆ U` is compact, then `-W` satisfies a uniform
cone-Hessian lower bound `H_{-W}(x) ⪰ -Λ₀ I` on `K` for some `Λ₀ ≥ 0` (explicitly
`Λ₀ = M₂ + M₁ + 2 M₀` from the sup-norms of `W`, `DW`, `D²W` on `K`). -/
theorem exists_coneHessian_neg_lower_bound_on_compact {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U) :
    ∃ Λ₀ : ℝ, 0 ≤ Λ₀ ∧
      ∀ x ∈ K, ∀ v : V, ∀ a : ℝ,
        (-Λ₀) * (‖v‖ ^ 2 + a ^ 2) ≤
          fderiv ℝ (fderiv ℝ (fun y ↦ -W y)) x v v +
            2 * (-W x) * ‖v‖ ^ 2 + 2 * a * fderiv ℝ (fun y ↦ -W y) x v +
            2 * (-W x) * a ^ 2 := by
  have hW1 : ContDiffOn ℝ 1 (fderiv ℝ W) U := hW.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hW2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ W)) U :=
    hW1.fderiv_of_isOpen hU (m := 0) (by norm_num)
  have hW2_norm_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ W) x‖) K := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp (hW2.continuousOn.mono hKU) x hx ε hε
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_norm_sub_norm_le _ _).trans_lt (by simpa [dist_eq_norm] using hball y hy hdist)
  obtain ⟨b0, hb0⟩ := hK.bddAbove_image ((hW.continuousOn.mono hKU).norm)
  obtain ⟨b1, hb1⟩ := hK.bddAbove_image ((hW1.continuousOn.mono hKU).norm)
  obtain ⟨b2, hb2⟩ := hK.bddAbove_image hW2_norm_cont
  let M0 : ℝ := max b0 0
  let M1 : ℝ := max b1 0
  let M2 : ℝ := max b2 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  have hM2_nn : 0 ≤ M2 := le_max_right _ _
  have hM0 : ∀ x ∈ K, |W x| ≤ M0 := fun x hx ↦ by
    have h : ‖W x‖ ≤ b0 := hb0 ⟨x, hx, rfl⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hM1 : ∀ x ∈ K, ‖fderiv ℝ W x‖ ≤ M1 := fun x hx ↦
    (hb1 ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hM2 : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ M2 := fun x hx ↦
    (hb2 ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hfd1 : fderiv ℝ (fun y ↦ -W y) = fun y ↦ -(fderiv ℝ W y) := by
    funext y
    exact fderiv_neg
  have hfd2 : ∀ x : V, fderiv ℝ (fderiv ℝ (fun y ↦ -W y)) x = -(fderiv ℝ (fderiv ℝ W) x) := by
    intro x
    rw [hfd1]
    exact fderiv_neg
  refine ⟨M2 + M1 + 2 * M0, by linarith, ?_⟩
  intro x hx v a
  rw [hfd2 x, hfd1]
  simp only [neg_apply]
  have h2_bound : |fderiv ℝ (fderiv ℝ W) x v v| ≤ M2 * ‖v‖ ^ 2 := by
    calc
      |fderiv ℝ (fderiv ℝ W) x v v| = ‖(fderiv ℝ (fderiv ℝ W) x v) v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ W) x v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ W) x‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ (M2 * ‖v‖) * ‖v‖ := by gcongr; exact hM2 x hx
      _ = M2 * ‖v‖ ^ 2 := by ring
  have h1_bound : |fderiv ℝ W x v| ≤ M1 * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM1 x hx) (norm_nonneg v))
  have hcross : |2 * a * fderiv ℝ W x v| ≤ M1 * (‖v‖ ^ 2 + a ^ 2) := by
    have hmul : |2 * a * fderiv ℝ W x v| = 2 * |a| * |fderiv ℝ W x v| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have h2ab : 2 * |a| * ‖v‖ ≤ ‖v‖ ^ 2 + a ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - |a|), sq_abs a]
    rw [hmul]
    calc
      2 * |a| * |fderiv ℝ W x v| ≤ 2 * |a| * (M1 * ‖v‖) := by gcongr
      _ = M1 * (2 * |a| * ‖v‖) := by ring
      _ ≤ M1 * (‖v‖ ^ 2 + a ^ 2) := mul_le_mul_of_nonneg_left h2ab hM1_nn
  have hW_le := abs_le.mp (hM0 x hx)
  have h2_le := abs_le.mp h2_bound
  have h1_le := abs_le.mp hcross
  nlinarith [sq_nonneg ‖v‖, sq_nonneg a]

end EVIPaper.E6
