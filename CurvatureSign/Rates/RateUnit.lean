module

/- Part of the formalisation of the CurvatureSign project:
   Equivalence of universal first-order error, unit-step boundedness, and fixed-problem O(τ)
   error on complete geodesic CBB(0) spaces (Section `s:rates`, Proposition `p:rate-unit`).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Flows.Endpoint
public import EVIPaper.Sec2.MS.Regular

/-!
# Fixed problems and unit steps (Proposition `p:rate-unit`)

Paper: Section `s:rates`, Proposition `p:rate-unit`.

## Contents

* `compAngle`, `CBB0` — the Alexandrov `(1+3)`-point comparison-angle condition
  `∠̃₀(m; a, b) + ∠̃₀(m; b, c) + ∠̃₀(m; c, a) ≤ 2π` (Alexander–Kapovitch–Petrunin,
  Definitions 8.1 and 8.2(a)).
* `CBB0Quad`, `cbb0_iff_quadForm` — pointwise equivalence between `CBB0` and **copositivity**
  (nonnegativity on `t_a, t_b, t_c ≥ 0`, not positive semidefiniteness) of the linear-in-`d²`
  `(1+3)`-point quadratic form (Alexander–Kapovitch–Petrunin, Exercise 10.9).
* `cbb0_semiconcave_sqDist` — `CBB0` implies `1`-semiconcavity of `½ d²(·, w)` along every
  geodesic (point-on-side comparison, Alexander–Kapovitch–Petrunin, Theorem 8.14(b)).
* `CBB0ProblemWithFlow` — a complete geodesic `CBB0` space with proper l.s.c. `MSConvex φ 0`,
  finite-slope initial point `o`, and an `EVI₀` flow `S` on `dom φ`.
* `CBB0Problem`, `CBB0FlowExistence` — the unbundled problem and the named literature interface
  for `EVI₀`-flow existence on `closure (dom φ)` (Muratori–Savaré I, Theorem 3.15).
* `Rescaled` — metric and energy rescaling `d' = A d`, `φ' = B (φ - φ(o))`, preserving all
  hypotheses of `CBB0ProblemWithFlow`.
* `rateUnit_node_sqrt_bound` — `d(U N, S_{Nτ} o) ≤ |∂φ|(o) · τ · √N` for any finite exact
  scheme `IsMMSchemeUpTo φ τ N U` with `U 0 = o`.
* `RateUnitCondI`, `RateUnitCondII`, `RateUnitCondIII`, `rateUnit_I_iff_II`,
  `rateUnit_I_imp_III`, `rateUnit_III_imp_II`, `p_rate_unit_withFlow` — unconditional
  equivalence of (i), (ii), and (iii) for `CBB0ProblemWithFlow`, using a nonprincipal metric
  ultrapower extension (Alexander–Kapovitch–Petrunin, Observations 4.8–4.9, Proposition 8.4)
  with all-step proximal attainment and a countable weighted `ℓ²` product.
* `RateUnitUnbundledI`, `RateUnitUnbundledII`, `RateUnitUnbundledIII`, `p_rate_unit` — the
  unbundled paper statement, **conditional** on the named interface `CBB0FlowExistence`.
* `rateUnit_interp_of_grid` — upgrade of a grid-node `C τ` bound on `[0, 1]` to a uniform
  `(C + 2 L) τ` bound on all of `[0, 1]` for `piecewiseConstant τ U` and every minimizing
  geodesic interpolant `IsGeodesicInterpolant τ U u`.
-/

@[expose] public section

namespace CurvatureSign

universe u

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

/-! ### Section 1: Alexandrov `CBB(0)` and copositivity of the `(1+3)`-point quadratic form -/

section CBB0Def

variable {X : Type*} [PseudoMetricSpace X]

/-- Euclidean model comparison angle `∠̃₀(m; x, y) ∈ [0, π]` at vertex `m`. Meaningful when
`dist m x ≠ 0` and `dist m y ≠ 0`. -/
noncomputable def compAngle (m x y : X) : ℝ :=
  Real.arccos ((dist m x ^ 2 + dist m y ^ 2 - dist x y ^ 2) / (2 * dist m x * dist m y))

/-- Alexandrov lower curvature bound `CBB(0)` (Alexander–Kapovitch–Petrunin, Definitions 8.1
and 8.2(a)): every quadruple `m, a, b, c` with `dist m a ≠ 0`, `dist m b ≠ 0`, `dist m c ≠ 0`
satisfies `∠̃₀(m; a, b) + ∠̃₀(m; b, c) + ∠̃₀(m; c, a) ≤ 2π`. -/
def CBB0 (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ m a b c : X, dist m a ≠ 0 → dist m b ≠ 0 → dist m c ≠ 0 →
    compAngle m a b + compAngle m b c + compAngle m c a ≤ 2 * Real.pi

/-- Copositivity of the `(1+3)`-point quadratic form (linear in `dist²`): for all `m, a, b, c`
and all nonnegative weights `ta, tb, tc ≥ 0`, the `(1+3)`-point cosine form is nonnegative.
Pointwise equivalent to `CBB0` (`cbb0_iff_quadForm`). Note that copositivity (`t ≥ 0`) is
strictly weaker than positive semidefiniteness when the three comparison angles violate the
triangle inequality. -/
def CBB0Quad (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ (m a b c : X) (ta tb tc : ℝ), 0 ≤ ta → 0 ≤ tb → 0 ≤ tc →
    0 ≤ ta ^ 2 * dist m a ^ 2 + tb ^ 2 * dist m b ^ 2 + tc ^ 2 * dist m c ^ 2 +
      ta * tb * (dist m a ^ 2 + dist m b ^ 2 - dist a b ^ 2) +
      tb * tc * (dist m b ^ 2 + dist m c ^ 2 - dist b c ^ 2) +
      tc * ta * (dist m c ^ 2 + dist m a ^ 2 - dist c a ^ 2)

private lemma compAngle_arg_mem_Icc (m x y : X) (hx : dist m x ≠ 0) (hy : dist m y ≠ 0) :
    (dist m x ^ 2 + dist m y ^ 2 - dist x y ^ 2) / (2 * dist m x * dist m y) ∈ Icc (-1 : ℝ) 1 := by
  have hxpos : 0 < dist m x := lt_of_le_of_ne dist_nonneg (Ne.symm hx)
  have hypos : 0 < dist m y := lt_of_le_of_ne dist_nonneg (Ne.symm hy)
  have hden : 0 < 2 * dist m x * dist m y := by positivity
  have htri1 : dist x y ≤ dist m x + dist m y := by
    rw [dist_comm m x]; exact dist_triangle x m y
  have htri2 : dist m x ≤ dist m y + dist x y := by
    rw [dist_comm x y]; exact dist_triangle m y x
  have htri3 : dist m y ≤ dist m x + dist x y := dist_triangle m x y
  refine ⟨(le_div_iff₀ hden).2 ?_, (div_le_iff₀ hden).2 ?_⟩
  · nlinarith [htri1, dist_nonneg (x := x) (y := y)]
  · nlinarith [htri2, htri3, sq_nonneg (dist m x - dist m y)]

private lemma compAngle_mem_Icc (m x y : X) :
    compAngle m x y ∈ Icc (0 : ℝ) Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

private lemma cos_compAngle (m x y : X) (hx : dist m x ≠ 0) (hy : dist m y ≠ 0) :
    Real.cos (compAngle m x y) =
      (dist m x ^ 2 + dist m y ^ 2 - dist x y ^ 2) / (2 * dist m x * dist m y) := by
  have hmem := compAngle_arg_mem_Icc m x y hx hy
  exact Real.cos_arccos hmem.1 hmem.2

/-- Elementary trigonometric identity for the Gram determinant of three angles:
`1 + 2 cos α cos β cos γ - cos² α - cos² β - cos² γ`
`= 4 sin((α+β+γ)/2) sin((β+γ-α)/2) sin((γ+α-β)/2) sin((α+β-γ)/2)`. -/
private lemma gram_det_trig (α β γ : ℝ) :
    1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
      Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 =
    4 * Real.sin ((α + β + γ) / 2) * Real.sin ((β + γ - α) / 2) *
      Real.sin ((γ + α - β) / 2) * Real.sin ((α + β - γ) / 2) := by
  have h1 : 2 * Real.sin ((α + β + γ) / 2) * Real.sin ((β + γ - α) / 2) =
      Real.cos α - Real.cos (β + γ) := by
    have ha := Real.cos_sub ((α + β + γ) / 2) ((β + γ - α) / 2)
    have hb := Real.cos_add ((α + β + γ) / 2) ((β + γ - α) / 2)
    rw [show (α + β + γ) / 2 - (β + γ - α) / 2 = α by ring] at ha
    rw [show (α + β + γ) / 2 + (β + γ - α) / 2 = β + γ by ring] at hb
    linarith
  have h2 : 2 * Real.sin ((γ + α - β) / 2) * Real.sin ((α + β - γ) / 2) =
      Real.cos (β - γ) - Real.cos α := by
    have ha := Real.cos_sub ((α + β - γ) / 2) ((γ + α - β) / 2)
    have hb := Real.cos_add ((α + β - γ) / 2) ((γ + α - β) / 2)
    rw [show (α + β - γ) / 2 - (γ + α - β) / 2 = β - γ by ring] at ha
    rw [show (α + β - γ) / 2 + (γ + α - β) / 2 = α by ring] at hb
    linarith
  have hrhs : 4 * Real.sin ((α + β + γ) / 2) * Real.sin ((β + γ - α) / 2) *
      Real.sin ((γ + α - β) / 2) * Real.sin ((α + β - γ) / 2) =
      (2 * Real.sin ((α + β + γ) / 2) * Real.sin ((β + γ - α) / 2)) *
      (2 * Real.sin ((γ + α - β) / 2) * Real.sin ((α + β - γ) / 2)) := by ring
  rw [hrhs, h1, h2, Real.cos_add, Real.cos_sub]
  have hsβ := Real.sin_sq_add_cos_sq β
  have hsγ := Real.sin_sq_add_cos_sq γ
  nlinarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin β * Real.sin γ)]

/-- Pure trigonometric copositivity criterion: for `α, β, γ ∈ [0, π]`,
`α + β + γ ≤ 2π` iff the cosine quadratic form is nonnegative for all `sa, sb, sc ≥ 0`. -/
private lemma angleSum_le_two_pi_iff_copos {α β γ : ℝ}
    (hα : α ∈ Icc (0 : ℝ) Real.pi) (hβ : β ∈ Icc (0 : ℝ) Real.pi)
    (hγ : γ ∈ Icc (0 : ℝ) Real.pi) :
    α + β + γ ≤ 2 * Real.pi ↔
      ∀ sa sb sc : ℝ, 0 ≤ sa → 0 ≤ sb → 0 ≤ sc →
        0 ≤ sa ^ 2 + sb ^ 2 + sc ^ 2 +
          2 * sa * sb * Real.cos γ + 2 * sb * sc * Real.cos α + 2 * sc * sa * Real.cos β := by
  constructor
  · intro hsum sa sb sc hsa hsb hsc
    -- First handle the case where one angle exceeds the sum of the other two.
    by_cases htri : α ≤ β + γ ∧ β ≤ γ + α ∧ γ ≤ α + β
    · -- All three triangle inequalities hold: the Gram matrix is positive semidefinite.
      have hdet : 0 ≤ 1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
          Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 := by
        rw [gram_det_trig]
        have s1 : 0 ≤ Real.sin ((α + β + γ) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1, hβ.1, hγ.1]) (by linarith)
        have s2 : 0 ≤ Real.sin ((β + γ - α) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htri.1])
            (by linarith [hα.1, hβ.2, hγ.2])
        have s3 : 0 ≤ Real.sin ((γ + α - β) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htri.2.1])
            (by linarith [hβ.1, hα.2, hγ.2])
        have s4 : 0 ≤ Real.sin ((α + β - γ) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [htri.2.2])
            (by linarith [hγ.1, hα.2, hβ.2])
        positivity
      have hsγ : 0 ≤ Real.sin γ := Real.sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2
      rcases hsγ.eq_or_lt with hsin0 | hsinpos
      · -- `sin γ = 0`, so `γ = 0` or `γ = π`.
        have hcos2 : Real.cos γ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq γ, hsin0]
        rcases sq_eq_one_iff.1 hcos2 with hcos1 | hcosn1
        · -- `cos γ = 1` (`γ = 0`), hence `α = β`.
          have hγ0 : γ = 0 := by
            have := Real.arccos_cos hγ.1 hγ.2
            rw [hcos1, Real.arccos_one] at this; exact this.symm
          have hαβ : α = β := by linarith [htri.1, htri.2.1, hγ0]
          rw [hcos1, hαβ]
          have hsq := Real.sin_sq_add_cos_sq β
          nlinarith [sq_nonneg (sa + sb + sc * Real.cos β), sq_nonneg (sc * Real.sin β)]
        · -- `cos γ = -1` (`γ = π`), hence `α + β = π` and `cos α = -cos β`.
          have hγπ : γ = Real.pi := by
            have := Real.arccos_cos hγ.1 hγ.2
            rw [hcosn1, Real.arccos_neg_one] at this; exact this.symm
          have hαβ : α = Real.pi - β := by linarith [hsum, htri.2.2, hγπ]
          rw [hcosn1, hαβ, Real.cos_pi_sub]
          have hsq := Real.sin_sq_add_cos_sq β
          nlinarith [sq_nonneg (sa - sb + sc * Real.cos β), sq_nonneg (sc * Real.sin β)]
      · -- `sin γ > 0`: explicit sum of three squares.
        set w1 : ℝ := Real.cos β
        set w2 : ℝ := (Real.cos α - Real.cos β * Real.cos γ) / Real.sin γ
        have hrem : 0 ≤ 1 - w1 ^ 2 - w2 ^ 2 := by
          have hs2 : Real.sin γ ^ 2 = 1 - Real.cos γ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq γ]
          have hne : Real.sin γ ≠ 0 := hsinpos.ne'
          have heq : (1 - w1 ^ 2 - w2 ^ 2) * Real.sin γ ^ 2 =
              1 + 2 * Real.cos α * Real.cos β * Real.cos γ -
                Real.cos α ^ 2 - Real.cos β ^ 2 - Real.cos γ ^ 2 := by
            dsimp only [w1, w2]
            field_simp
            nlinarith [hs2]
          exact nonneg_of_mul_nonneg_left (heq.symm ▸ hdet) (pow_pos hsinpos 2)
        have hdecomp : sa ^ 2 + sb ^ 2 + sc ^ 2 +
            2 * sa * sb * Real.cos γ + 2 * sb * sc * Real.cos α + 2 * sc * sa * Real.cos β =
            (sa + sb * Real.cos γ + sc * w1) ^ 2 + (sb * Real.sin γ + sc * w2) ^ 2 +
              sc ^ 2 * (1 - w1 ^ 2 - w2 ^ 2) := by
          have hs2 : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
          have hne : Real.sin γ ≠ 0 := hsinpos.ne'
          have hw2 : Real.sin γ * w2 = Real.cos α - Real.cos β * Real.cos γ := by
            dsimp only [w2]; exact mul_div_cancel₀ _ hne
          dsimp only [w1]
          linear_combination -sb ^ 2 * hs2 - 2 * sb * sc * hw2
        rw [hdecomp]
        nlinarith [sq_nonneg (sa + sb * Real.cos γ + sc * w1),
          sq_nonneg (sb * Real.sin γ + sc * w2), mul_nonneg (sq_nonneg sc) hrem]
    · -- Some triangle inequality fails: increase the opposite angle to make the triple planar.
      have hfail : β + γ < α ∨ γ + α < β ∨ α + β < γ := by
        by_contra h; push Not at h; exact htri ⟨h.1, h.2.1, h.2.2⟩
      rcases hfail with hαbig | hβbig | hγbig
      · -- `β + γ < α`: replace `γ` by `γ' = α - β ∈ (γ, π]`, lowering `cos γ`.
        have hcos_le : Real.cos (α - β) ≤ Real.cos γ :=
          Real.strictAntiOn_cos.antitoneOn hγ ⟨by linarith [hγ.1], by linarith [hα.2, hβ.1]⟩
            (by linarith)
        have hplane : 0 ≤ sa ^ 2 + sb ^ 2 + sc ^ 2 +
            2 * sa * sb * Real.cos (α - β) + 2 * sb * sc * Real.cos α +
              2 * sc * sa * Real.cos β := by
          rw [Real.cos_sub]
          have h1 := Real.sin_sq_add_cos_sq α
          have h2 := Real.sin_sq_add_cos_sq β
          nlinarith [sq_nonneg (sc + sb * Real.cos α + sa * Real.cos β),
            sq_nonneg (sb * Real.sin α + sa * Real.sin β)]
        nlinarith [mul_nonneg hsa hsb]
      · -- `γ + α < β`: replace `α` by `α' = β - γ ∈ (α, π]`, lowering `cos α`.
        have hcos_le : Real.cos (β - γ) ≤ Real.cos α :=
          Real.strictAntiOn_cos.antitoneOn hα ⟨by linarith [hα.1], by linarith [hβ.2, hγ.1]⟩
            (by linarith)
        have hplane : 0 ≤ sa ^ 2 + sb ^ 2 + sc ^ 2 +
            2 * sa * sb * Real.cos γ + 2 * sb * sc * Real.cos (β - γ) +
              2 * sc * sa * Real.cos β := by
          rw [Real.cos_sub]
          have h1 := Real.sin_sq_add_cos_sq β
          have h2 := Real.sin_sq_add_cos_sq γ
          nlinarith [sq_nonneg (sa + sc * Real.cos β + sb * Real.cos γ),
            sq_nonneg (sc * Real.sin β + sb * Real.sin γ)]
        nlinarith [mul_nonneg hsb hsc]
      · -- `α + β < γ`: replace `α` by `α' = γ - β ∈ (α, π]`, lowering `cos α`.
        have hcos_le : Real.cos (γ - β) ≤ Real.cos α :=
          Real.strictAntiOn_cos.antitoneOn hα ⟨by linarith [hα.1], by linarith [hγ.2, hβ.1]⟩
            (by linarith)
        have hplane : 0 ≤ sa ^ 2 + sb ^ 2 + sc ^ 2 +
            2 * sa * sb * Real.cos γ + 2 * sb * sc * Real.cos (γ - β) +
              2 * sc * sa * Real.cos β := by
          rw [Real.cos_sub]
          have h1 := Real.sin_sq_add_cos_sq γ
          have h2 := Real.sin_sq_add_cos_sq β
          nlinarith [sq_nonneg (sa + sb * Real.cos γ + sc * Real.cos β),
            sq_nonneg (sb * Real.sin γ + sc * Real.sin β)]
        nlinarith [mul_nonneg hsb hsc]
  · -- Converse: if `α + β + γ > 2π`, exhibit explicit `sa, sb, sc ≥ 0` making the form negative.
    intro hcopos
    by_contra hgt
    push Not at hgt
    by_cases hαπ : α = Real.pi
    · -- `α = π`, so `cos α = -1` and `β + γ > π`, hence `cos γ + cos β < 0`.
      have hcos_neg : Real.cos γ + Real.cos β < 0 := by
        have hlt : Real.pi - β < γ := by linarith
        have h1 : Real.cos γ < Real.cos (Real.pi - β) :=
          Real.strictAntiOn_cos ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ hγ hlt
        rw [Real.cos_pi_sub] at h1; linarith
      set t : ℝ := -(Real.cos γ + Real.cos β)
      have hval := hcopos t 1 1 (by linarith) zero_le_one zero_le_one
      rw [hαπ, Real.cos_pi] at hval
      nlinarith [sq_pos_of_pos (show 0 < t by linarith)]
    · by_cases hβπ : β = Real.pi
      · have hcos_neg : Real.cos γ + Real.cos α < 0 := by
          have hlt : Real.pi - α < γ := by linarith
          have h1 : Real.cos γ < Real.cos (Real.pi - α) :=
            Real.strictAntiOn_cos ⟨by linarith [hα.2], by linarith [hα.1]⟩ hγ hlt
          rw [Real.cos_pi_sub] at h1; linarith
        set t : ℝ := -(Real.cos γ + Real.cos α)
        have hval := hcopos 1 t 1 zero_le_one (by linarith) zero_le_one
        rw [hβπ, Real.cos_pi] at hval
        nlinarith [sq_pos_of_pos (show 0 < t by linarith)]
      · -- `α < π` and `β < π`, with `α > 0`, `β > 0`, and `γ₀ := 2π - α - β ∈ [0, γ)`.
        have hαpos : 0 < α := by linarith [hβ.2, hγ.2]
        have hβpos : 0 < β := by linarith [hα.2, hγ.2]
        have hαlt : α < Real.pi := lt_of_le_of_ne hα.2 hαπ
        have hβlt : β < Real.pi := lt_of_le_of_ne hβ.2 hβπ
        set γ₀ : ℝ := 2 * Real.pi - α - β
        have hγ₀_nn : 0 ≤ γ₀ := by dsimp only [γ₀]; linarith [hα.2, hβ.2]
        have hγ₀_lt : γ₀ < γ := by dsimp only [γ₀]; linarith
        have hγ₀_le : γ₀ ≤ Real.pi := hγ₀_lt.le.trans hγ.2
        have hcos_lt : Real.cos γ < Real.cos γ₀ :=
          Real.strictAntiOn_cos ⟨hγ₀_nn, hγ₀_le⟩ hγ hγ₀_lt
        have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos hαlt
        have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβpos hβlt
        have hsc : 0 ≤ Real.sin γ₀ := Real.sin_nonneg_of_nonneg_of_le_pi hγ₀_nn hγ₀_le
        have hval := hcopos (Real.sin α) (Real.sin β) (Real.sin γ₀) hsa.le hsb.le hsc
        -- For `(α, β, γ₀)` with `α + β + γ₀ = 2π`, the form vanishes identically.
        have hsin_sum : Real.sin α + Real.sin β * Real.cos γ₀ + Real.sin γ₀ * Real.cos β = 0 := by
          have e : Real.sin β * Real.cos γ₀ + Real.sin γ₀ * Real.cos β = Real.sin (β + γ₀) := by
            rw [Real.sin_add]; ring
          rw [add_assoc, e, show β + γ₀ = 2 * Real.pi - α by dsimp only [γ₀]; ring,
            Real.sin_two_pi_sub]; ring
        have hcos_sum : Real.cos (γ₀ + β) = Real.cos α := by
          rw [show γ₀ + β = 2 * Real.pi - α by dsimp only [γ₀]; ring, Real.cos_two_pi_sub]
        have hzero : Real.sin α ^ 2 + Real.sin β ^ 2 + Real.sin γ₀ ^ 2 +
            2 * Real.sin α * Real.sin β * Real.cos γ₀ +
            2 * Real.sin β * Real.sin γ₀ * Real.cos α +
            2 * Real.sin γ₀ * Real.sin α * Real.cos β = 0 := by
          have h1 := Real.sin_sq_add_cos_sq β
          have h2 := Real.sin_sq_add_cos_sq γ₀
          have h3 : Real.cos α = Real.cos γ₀ * Real.cos β - Real.sin γ₀ * Real.sin β := by
            rw [← hcos_sum, Real.cos_add]
          have hsq : (Real.sin α + Real.sin β * Real.cos γ₀ + Real.sin γ₀ * Real.cos β) ^ 2 +
              (Real.sin β * Real.sin γ₀ - Real.sin γ₀ * Real.sin β) ^ 2 = 0 := by
            rw [hsin_sum]; ring
          linear_combination hsq - Real.sin β ^ 2 * h2 - Real.sin γ₀ ^ 2 * h1 +
            2 * Real.sin β * Real.sin γ₀ * h3
        nlinarith [mul_pos hsa hsb]

/-- **Pointwise equivalence of `CBB0` and `CBB0Quad`**: a metric space satisfies the Alexandrov
`(1+3)`-point comparison-angle condition `CBB0` (AKP Definitions 8.1 and 8.2(a)) if and only if
the linear-in-`d²` `(1+3)`-point quadratic form is copositive (`t_a, t_b, t_c ≥ 0`). -/
theorem cbb0_iff_quadForm : CBB0 X ↔ CBB0Quad X := by
  constructor
  · intro hcbb m a b c ta tb tc hta htb htc
    by_cases ha : dist m a = 0
    · have hab : dist a b = dist m b := by
        have h1 := dist_triangle a m b; have h2 := dist_triangle m a b
        rw [dist_comm a m] at h1; linarith
      have hca : dist c a = dist m c := by
        have h1 := dist_triangle c m a; have h2 := dist_triangle m a c
        rw [dist_comm c m] at h1; rw [dist_comm a c] at h2; linarith
      have htri : dist b c ≤ dist m b + dist m c := by
        rw [dist_comm m b]; exact dist_triangle b m c
      have hsq : dist b c ^ 2 ≤ (dist m b + dist m c) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      rw [ha, hab, hca]
      nlinarith [sq_nonneg (tb * dist m b - tc * dist m c), mul_nonneg htb htc, hsq]
    · by_cases hb : dist m b = 0
      · have hab : dist a b = dist m a := by
          have h1 := dist_triangle a m b; have h2 := dist_triangle m b a
          rw [dist_comm a m] at h1; rw [dist_comm b a] at h2; linarith
        have hbc : dist b c = dist m c := by
          have h1 := dist_triangle b m c; have h2 := dist_triangle m b c
          rw [dist_comm b m] at h1; linarith
        have htri : dist c a ≤ dist m c + dist m a := by
          rw [dist_comm m c]; exact dist_triangle c m a
        have hsq : dist c a ^ 2 ≤ (dist m c + dist m a) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
        rw [hb, hab, hbc]
        nlinarith [sq_nonneg (tc * dist m c - ta * dist m a), mul_nonneg htc hta, hsq]
      · by_cases hc : dist m c = 0
        · have hbc : dist b c = dist m b := by
            have h1 := dist_triangle b m c; have h2 := dist_triangle m c b
            rw [dist_comm b m] at h1; rw [dist_comm c b] at h2; linarith
          have hca : dist c a = dist m a := by
            have h1 := dist_triangle c m a; have h2 := dist_triangle m c a
            rw [dist_comm c m] at h1; linarith
          have htri : dist a b ≤ dist m a + dist m b := by
            rw [dist_comm m a]; exact dist_triangle a m b
          have hsq : dist a b ^ 2 ≤ (dist m a + dist m b) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg htri 2
          rw [hc, hbc, hca]
          nlinarith [sq_nonneg (ta * dist m a - tb * dist m b), mul_nonneg hta htb, hsq]
        · have hsum := hcbb m a b c ha hb hc
          have hcopos := (angleSum_le_two_pi_iff_copos (compAngle_mem_Icc m b c)
            (compAngle_mem_Icc m c a) (compAngle_mem_Icc m a b)).1 (by linarith)
          have hval := hcopos (ta * dist m a) (tb * dist m b) (tc * dist m c)
            (mul_nonneg hta dist_nonneg) (mul_nonneg htb dist_nonneg) (mul_nonneg htc dist_nonneg)
          have cγ := cos_compAngle m a b ha hb
          have cα := cos_compAngle m b c hb hc
          have cβ := cos_compAngle m c a hc ha
          have e1 : 2 * (ta * dist m a) * (tb * dist m b) * Real.cos (compAngle m a b) =
              ta * tb * (dist m a ^ 2 + dist m b ^ 2 - dist a b ^ 2) := by
            rw [cγ]; field_simp
          have e2 : 2 * (tb * dist m b) * (tc * dist m c) * Real.cos (compAngle m b c) =
              tb * tc * (dist m b ^ 2 + dist m c ^ 2 - dist b c ^ 2) := by
            rw [cα]; field_simp
          have e3 : 2 * (tc * dist m c) * (ta * dist m a) * Real.cos (compAngle m c a) =
              tc * ta * (dist m c ^ 2 + dist m a ^ 2 - dist c a ^ 2) := by
            rw [cβ]; field_simp
          nlinarith [hval, e1, e2, e3]
  · intro hquad m a b c ha hb hc
    have hapos : 0 < dist m a := lt_of_le_of_ne dist_nonneg (Ne.symm ha)
    have hbpos : 0 < dist m b := lt_of_le_of_ne dist_nonneg (Ne.symm hb)
    have hcpos : 0 < dist m c := lt_of_le_of_ne dist_nonneg (Ne.symm hc)
    have hsum : compAngle m b c + compAngle m c a + compAngle m a b ≤ 2 * Real.pi := by
      refine (angleSum_le_two_pi_iff_copos (compAngle_mem_Icc m b c)
        (compAngle_mem_Icc m c a) (compAngle_mem_Icc m a b)).2 ?_
      intro sa sb sc hsa hsb hsc
      have hval := hquad m a b c (sa / dist m a) (sb / dist m b) (sc / dist m c)
        (div_nonneg hsa hapos.le) (div_nonneg hsb hbpos.le) (div_nonneg hsc hcpos.le)
      have cγ := cos_compAngle m a b ha hb
      have cα := cos_compAngle m b c hb hc
      have cβ := cos_compAngle m c a hc ha
      have e : (sa / dist m a) ^ 2 * dist m a ^ 2 + (sb / dist m b) ^ 2 * dist m b ^ 2 +
          (sc / dist m c) ^ 2 * dist m c ^ 2 +
          (sa / dist m a) * (sb / dist m b) * (dist m a ^ 2 + dist m b ^ 2 - dist a b ^ 2) +
          (sb / dist m b) * (sc / dist m c) * (dist m b ^ 2 + dist m c ^ 2 - dist b c ^ 2) +
          (sc / dist m c) * (sa / dist m a) * (dist m c ^ 2 + dist m a ^ 2 - dist c a ^ 2) =
          sa ^ 2 + sb ^ 2 + sc ^ 2 +
            2 * sa * sb * Real.cos (compAngle m a b) +
            2 * sb * sc * Real.cos (compAngle m b c) +
            2 * sc * sa * Real.cos (compAngle m c a) := by
        rw [cγ, cα, cβ]; field_simp
      linarith
    linarith

/-- **Point-on-side comparison (`1`-semiconcavity of `½ d²(·, w)`)** from `CBB0`
(Alexander–Kapovitch–Petrunin, Theorem 8.14(b)): along any constant-speed geodesic `γ`,
`d(γ t, w)² ≥ (1 - t) d(γ 0, w)² + t d(γ 1, w)² - t (1 - t) d(γ 0, γ 1)²`. -/
theorem cbb0_semiconcave_sqDist (hcbb : CBB0 X) {γ : ℝ → X} (hγ : IsGeodesic γ)
    (w : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 -
      t * (1 - t) * dist (γ 0) (γ 1) ^ 2 ≤ dist (γ t) w ^ 2 := by
  have hquad := cbb0_iff_quadForm.1 hcbb
  set D : ℝ := dist (γ 0) (γ 1)
  have hda : dist (γ t) (γ 0) = t * D := by
    have h := hγ.dist_eq t ht 0 zero_mem_unit
    rw [zero_sub, abs_neg, abs_of_nonneg ht.1] at h; exact h
  have hdb : dist (γ t) (γ 1) = (1 - t) * D := by
    have h := hγ.dist_eq t ht 1 one_mem_unit
    rw [abs_of_nonneg (sub_nonneg.2 ht.2)] at h; exact h
  have hlin : ∀ ε : ℝ, 0 < ε →
      (1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 - t * (1 - t) * D ^ 2 ≤
        dist (γ t) w ^ 2 + ε * dist (γ t) w ^ 2 := by
    intro ε hε
    have hq := hquad (γ t) (γ 0) (γ 1) w (1 - t) t ε (sub_nonneg.2 ht.2) ht.1 hε.le
    rw [hda, hdb, dist_comm w (γ 0)] at hq
    have hcancel : (1 - t) ^ 2 * (t * D) ^ 2 + t ^ 2 * ((1 - t) * D) ^ 2 +
        (1 - t) * t * ((t * D) ^ 2 + ((1 - t) * D) ^ 2 - D ^ 2) = 0 := by ring
    have hfactor : ε ^ 2 * dist (γ t) w ^ 2 +
        t * ε * (((1 - t) * D) ^ 2 + dist (γ t) w ^ 2 - dist (γ 1) w ^ 2) +
        ε * (1 - t) * (dist (γ t) w ^ 2 + (t * D) ^ 2 - dist (γ 0) w ^ 2) =
        ε * (ε * dist (γ t) w ^ 2 + dist (γ t) w ^ 2 -
          ((1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 - t * (1 - t) * D ^ 2)) := by
      ring
    have hpos : 0 ≤ ε * (ε * dist (γ t) w ^ 2 + dist (γ t) w ^ 2 -
        ((1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 - t * (1 - t) * D ^ 2)) := by
      linarith
    have hdiv := nonneg_of_mul_nonneg_right hpos hε
    linarith
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (1 - t) * dist (γ 0) w ^ 2 + t * dist (γ 1) w ^ 2 - t * (1 - t) * D ^ 2 -
    dist (γ t) w ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hε := hlin (δ / (2 * (dist (γ t) w ^ 2 + 1))) (by positivity)
  have hmul : δ / (2 * (dist (γ t) w ^ 2 + 1)) * dist (γ t) w ^ 2 ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [sq_nonneg (dist (γ t) w)]
  linarith

end CBB0Def

/-! ### Section 2: Problem structures, rescaling, and `(i) ⇔ (ii)`, `(i) ⇒ (iii)` -/

section ProblemAndRescaling

/-- A complete geodesic `CBB(0)` gradient-flow problem carrying its `EVI₀` flow `S` on `dom φ`. -/
structure CBB0ProblemWithFlow where
  X : Type u
  metric : MetricSpace X
  complete : CompleteSpace X
  geodesic : GeodesicSpace X
  cbb0 : CBB0 X
  φ : X → EReal
  properLSC : IsProperLSC φ
  convex : MSConvex φ 0
  o : X
  o_mem : o ∈ dom φ
  slope_fin : metricSlope φ o < ⊤
  S : ℝ → X → X
  flow : IsEVIFlow φ 0 (dom φ) S

attribute [instance] CBB0ProblemWithFlow.metric CBB0ProblemWithFlow.complete
  CBB0ProblemWithFlow.geodesic

/-- Initial real slope `L = |∂φ|(o) ≥ 0` of a `CBB0ProblemWithFlow`. -/
noncomputable def CBB0ProblemWithFlow.L (P : CBB0ProblemWithFlow.{u}) : ℝ :=
  slopeR P.φ P.o

theorem CBB0ProblemWithFlow.L_nonneg (P : CBB0ProblemWithFlow.{u}) : 0 ≤ P.L :=
  slopeR_nonneg P.φ P.o

/-- The unbundled paper data for Proposition `p:rate-unit` (no `EVI₀` flow assumed as data). -/
structure CBB0Problem where
  X : Type u
  metric : MetricSpace X
  complete : CompleteSpace X
  geodesic : GeodesicSpace X
  cbb0 : CBB0 X
  φ : X → EReal
  properLSC : IsProperLSC φ
  convex : MSConvex φ 0
  o : X
  o_mem : o ∈ dom φ
  slope_fin : metricSlope φ o < ⊤

attribute [instance] CBB0Problem.metric CBB0Problem.complete CBB0Problem.geodesic

/-- Named literature interface for `EVI₀`-flow existence on complete geodesic `CBB(0)` spaces
(Muratori–Savaré I, Theorem 3.15): every `CBB0Problem` generates an `EVI₀` flow on
`closure (dom φ)`. On complete geodesic spaces, `CBB0` is equivalent to Alexandrov triangle
comparison and `1`-semiconcavity of `½ d²(·, w)` (Alexander–Kapovitch–Petrunin, Theorem 8.14(b);
Muratori–Savaré I, §3.4.2), while `IsProperLSC φ` and `MSConvex φ 0` match Muratori–Savaré I,
equation (3.1) and Definition 2.11 at `λ = 0`. -/
def CBB0FlowExistence : Prop :=
  ∀ P : CBB0Problem.{u}, ∃ S : ℝ → P.X → P.X, IsEVIFlow P.φ 0 (closure (dom P.φ)) S

/-- Restricting an `EVI₀` flow from a superset `D ⊇ dom φ` to `dom φ`. -/
theorem isEVIFlow_restrict_dom {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ}
    {D : Set X} {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) :
    IsEVIFlow φ lam (dom φ) S where
  mapsTo t ht x hx := by
    rcases ht.eq_or_lt with rfl | htpos
    · rw [hS.map_zero x (hD hx)]; exact hx
    · exact (hS.solution x (hD hx)).mem_dom t htpos
  map_zero x hx := hS.map_zero x (hD hx)
  semigroup s t hs ht x hx := hS.semigroup s t hs ht x (hD hx)
  continuousOn t ht := (hS.continuousOn t ht).mono hD
  solution x hx := hS.solution x (hD hx)
  startsAt x hx := hS.startsAt x (hD hx)

/-- Global affine lower bound for a `0`-convex functional from a finite-slope start `o`. -/
theorem msConvex_zero_lower_bound {X : Type*} [MetricSpace X] {φ : X → EReal}
    (hbot : NeverBot φ) (hw : MSConvex φ 0) {o : X} (ho : o ∈ dom φ)
    (hfin : metricSlope φ o < ⊤) (y : X) :
    (((φ o).toReal - slopeR φ o * dist o y : ℝ) : EReal) ≤ φ y := by
  by_cases hy : y ∈ dom φ
  · obtain ⟨γ, hγ, hc⟩ := hw o ho y hy
    have h := ms_slope_inequality_endpoint hbot le_rfl ho hfin hy hγ hc
    rw [zero_div, zero_mul, sub_zero] at h
    rw [← coe_toReal_of_mem_dom hbot hy, EReal.coe_le_coe_iff]
    dsimp only [slopeR]; linarith
  · have htop : φ y = ⊤ := eq_top_iff.2 (not_lt.1 hy)
    rw [htop]; exact le_top

/-- When `|∂φ|(o) = 0` and `φ` is `MSConvex φ 0`, `o` is a global minimizer, so every exact
scheme and the `EVI₀` flow stay at `o`. -/
theorem slope_zero_const {P : CBB0ProblemWithFlow.{u}} (hL : P.L = 0) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} {U : ℕ → P.X} (hU : IsMMSchemeUpTo P.φ τ N U) (h0 : U 0 = P.o) :
    U N = P.o ∧ P.S ((N : ℝ) * τ) P.o = P.o := by
  have hmin : ∀ y : P.X, P.φ P.o ≤ P.φ y := by
    intro y
    have h := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin y
    have hL' : slopeR P.φ P.o = 0 := hL
    rw [hL', zero_mul, sub_zero, coe_toReal_of_mem_dom P.properLSC.neverBot P.o_mem] at h
    exact h
  have hUconst : ∀ n ≤ N, U n = P.o := by
    intro n hn
    induction n with
    | zero => exact h0
    | succ k ih =>
      have hk : U k = P.o := ih (by omega)
      have hst := hU.step k (by omega)
      rw [hk] at hst
      have h1 := hst P.o
      unfold mmFunctional at h1
      rw [dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero] at h1
      have h2 := hmin (U (k + 1))
      have hd_mem : U (k + 1) ∈ dom P.φ := hst.mem_dom hτ P.o_mem
      rw [← coe_toReal_of_mem_dom P.properLSC.neverBot P.o_mem,
        ← coe_toReal_of_mem_dom P.properLSC.neverBot hd_mem,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← coe_toReal_of_mem_dom P.properLSC.neverBot P.o_mem,
        ← coe_toReal_of_mem_dom P.properLSC.neverBot hd_mem,
        EReal.coe_le_coe_iff] at h2
      have hsq : dist P.o (U (k + 1)) ^ 2 ≤ 0 := by
        have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).1
          (by linarith : dist P.o (U (k + 1)) ^ 2 / (2 * τ) ≤ 0)
        linarith
      have hzero : dist P.o (U (k + 1)) = 0 := by nlinarith [sq_nonneg (dist P.o (U (k + 1)))]
      exact (dist_eq_zero.1 hzero).symm
  refine ⟨hUconst N le_rfl, ?_⟩
  have hS := (P.flow.solution P.o P.o_mem).dist_le_of_slope P.properLSC.neverBot le_rfl
    (by rw [P.flow.map_zero P.o P.o_mem]; exact P.flow.startsAt P.o P.o_mem)
    (by rw [P.flow.map_zero P.o P.o_mem]; exact P.o_mem)
    (by
      rw [P.flow.map_zero P.o P.o_mem]
      have hcoe : ((P.L : ℝ) : EReal) = metricSlope P.φ P.o :=
        EReal.coe_toReal P.slope_fin.ne
          (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg P.φ P.o)).ne'
      rw [hcoe])
    le_rfl (mul_nonneg (Nat.cast_nonneg N) hτ.le)
  rw [P.flow.map_zero P.o P.o_mem, hL, mul_zero] at hS
  exact dist_eq_zero.1 (le_antisymm hS dist_nonneg)

/-- **Muratori–Savaré `O(√N)` node bound** for any finite exact scheme `IsMMSchemeUpTo φ τ N U`
on a `CBB0ProblemWithFlow`: `d(U N, S_{Nτ} o) ≤ L · τ · √N`. Proved from `ms_local_estimate`
and `ms_step_energy_endpoint` (no `WeaklyGeodesicallyConvex` needed beyond `MSConvex φ 0`). -/
theorem rateUnit_node_sqrt_bound (P : CBB0ProblemWithFlow.{u}) {τ : ℝ} (hτ : 0 < τ)
    {N : ℕ} {U : ℕ → P.X} (hU : IsMMSchemeUpTo P.φ τ N U) (h0 : U 0 = P.o) :
    dist (U N) (P.S ((N : ℝ) * τ) P.o) ≤ P.L * τ * Real.sqrt N := by
  have hdom : ∀ n ≤ N, U n ∈ dom P.φ := fun n hn => hU.mem_dom hτ n hn
  have hς_fin : ∀ n ≤ N, metricSlope P.φ (U n) < ⊤ := by
    intro n hn
    cases n with
    | zero => rw [h0]; exact P.slope_fin
    | succ k =>
      have hsl := ms_step_slope_le P.properLSC.neverBot hτ (hU.step k (by omega))
        (hdom k (by omega))
      exact lt_of_le_of_lt hsl (EReal.coe_lt_top _)
  set ς : ℕ → ℝ := fun n => (metricSlope P.φ (U n)).toReal
  have hς_nn : ∀ n, 0 ≤ ς n := fun n => EReal.toReal_nonneg (metricSlope_nonneg P.φ (U n))
  have hς_coe : ∀ n ≤ N, ((ς n : ℝ) : EReal) = metricSlope P.φ (U n) := fun n hn =>
    EReal.coe_toReal (hς_fin n hn).ne
      (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg P.φ (U n))).ne'
  -- One-step local error bound via `ms_local_estimate`.
  have hloc : ∀ k < N, dist (U (k + 1)) (P.S τ (U k)) ^ 2 ≤ τ ^ 2 * (ς k ^ 2 - ς (k + 1) ^ 2) := by
    intro k hk
    have hdk := hdom k (by omega)
    have hdk1 := hdom (k + 1) (by omega)
    have hstep := hU.step k hk
    obtain ⟨γ, hγ, hc⟩ := P.convex (U (k + 1)) hdk1 (U k) hdk
    have hen := ms_step_energy_endpoint P.properLSC.neverBot hτ hstep hdk hγ hc
    have hsl := ms_step_slope_le P.properLSC.neverBot hτ hstep hdk
    have h1 : τ * ς (k + 1) ^ 2 ≤ dist (U k) (U (k + 1)) ^ 2 / τ := by
      have hςk1 : ς (k + 1) ≤ dist (U k) (U (k + 1)) / τ := by
        rw [← EReal.coe_le_coe_iff, hς_coe (k + 1) (by omega)]; exact hsl
      have hsq := pow_le_pow_left₀ (hς_nn (k + 1)) hςk1 2
      rw [div_pow] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hτ.le
      have e : τ * (dist (U k) (U (k + 1)) ^ 2 / τ ^ 2) = dist (U k) (U (k + 1)) ^ 2 / τ := by
        field_simp
      linarith
    have hml := ms_local_estimate P.properLSC.neverBot P.properLSC.lsc le_rfl
      (P.flow.solution (U k) hdk)
      (by rw [P.flow.map_zero (U k) hdk]; exact P.flow.startsAt (U k) hdk)
      (by rw [P.flow.map_zero (U k) hdk]; exact hdk)
      (by rw [P.flow.map_zero (U k) hdk, hς_coe k (by omega)])
      hτ (by norm_num) hdk1
      (by rw [P.flow.map_zero (U k) hdk]; exact h1)
      (by rw [P.flow.map_zero (U k) hdk]; exact hen)
    simpa using hml
  -- Induction: `dist (U n) (P.S (n τ) o) ≤ ∑_{k < n} dist (U (k + 1)) (P.S τ (U k))`.
  have hsum_le : ∀ n ≤ N,
      dist (U n) (P.S ((n : ℝ) * τ) P.o) ≤
        ∑ k ∈ Finset.range n, dist (U (k + 1)) (P.S τ (U k)) := by
    intro n hn
    induction n with
    | zero =>
      simp [h0, P.flow.map_zero P.o P.o_mem]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsemi : P.S (((k + 1 : ℕ) : ℝ) * τ) P.o = P.S τ (P.S ((k : ℝ) * τ) P.o) := by
        rw [show ((k + 1 : ℕ) : ℝ) * τ = τ + (k : ℝ) * τ by push_cast; ring,
          P.flow.semigroup τ ((k : ℝ) * τ) hτ.le (mul_nonneg (Nat.cast_nonneg k) hτ.le)
            P.o P.o_mem]
      have hcontr := evi_flow_contraction P.flow (hdom k (by omega))
        (P.flow.mapsTo ((k : ℝ) * τ) (mul_nonneg (Nat.cast_nonneg k) hτ.le) P.o_mem) hτ.le
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hcontr
      have htri := dist_triangle (U (k + 1)) (P.S τ (U k)) (P.S τ (P.S ((k : ℝ) * τ) P.o))
      rw [hsemi]
      linarith [ih (by omega)]
  -- Cauchy–Schwarz and telescoping of `ς k ^ 2 - ς (k + 1) ^ 2`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1 : ℝ))
    (fun k => dist (U (k + 1)) (P.S τ (U k)))
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at hcs
  have htel : ∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k)) ^ 2 ≤ τ ^ 2 * ς 0 ^ 2 := by
    have h1 : ∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k)) ^ 2 ≤
        ∑ k ∈ Finset.range N, τ ^ 2 * (ς k ^ 2 - ς (k + 1) ^ 2) :=
      Finset.sum_le_sum fun k hk => hloc k (Finset.mem_range.1 hk)
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ k ∈ Finset.range N, (ς k ^ 2 - ς (k + 1) ^ 2) = ς 0 ^ 2 - ς N ^ 2 :=
      Finset.sum_range_sub' (fun k => ς k ^ 2) N
    rw [h2] at h1
    nlinarith [sq_nonneg (ς N), sq_nonneg τ]
  have hsq : (∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k))) ^ 2 ≤
      (P.L * τ * Real.sqrt N) ^ 2 := by
    have hς0 : ς 0 = P.L := by dsimp only [ς, CBB0ProblemWithFlow.L, slopeR]; rw [h0]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← hς0]
    calc (∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k))) ^ 2
        ≤ (N : ℝ) * ∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k)) ^ 2 := hcs
      _ ≤ (N : ℝ) * (τ ^ 2 * ς 0 ^ 2) := mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg N)
      _ = ς 0 ^ 2 * τ ^ 2 * (N : ℝ) := by ring
  have hsum_bd : ∑ k ∈ Finset.range N, dist (U (k + 1)) (P.S τ (U k)) ≤
      P.L * τ * Real.sqrt N :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => dist_nonneg)
      (mul_nonneg (mul_nonneg P.L_nonneg hτ.le) (Real.sqrt_nonneg _)) two_ne_zero).1 hsq
  exact (hsum_le N le_rfl).trans hsum_bd

/-! #### Metric and energy rescaling `d' = A d`, `φ' = B (φ - φ(o))` -/

/-- Type synonym for a metric space `(X, d)` with rescaled distance `d'(x, y) = A · d(x, y)`. -/
structure Rescaled (X : Type u) (A : ℝ) (hA : 0 < A) where
  val : X

namespace Rescaled

variable {X : Type u} {A : ℝ} {hA : 0 < A}

/-- Metric space structure on `Rescaled X A hA` for `0 < A`. -/
noncomputable instance [MetricSpace X] : MetricSpace (Rescaled X A hA) where
  dist x y := A * dist x.val y.val
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    have h := dist_triangle x.val y.val z.val
    nlinarith
  eq_of_dist_eq_zero {x y} h := by
    have h0 : dist x.val y.val = 0 := (mul_eq_zero.1 h).resolve_left hA.ne'
    cases x; cases y; congr 1; exact dist_eq_zero.1 h0

lemma dist_eq [MetricSpace X] (x y : Rescaled X A hA) :
    dist x y = A * dist x.val y.val := rfl

instance completeSpace [MetricSpace X] [CompleteSpace X] : CompleteSpace (Rescaled X A hA) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (A * ε) (mul_pos hA hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq] at h
    exact lt_of_mul_lt_mul_left h hA.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
  refine ⟨⟨x⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx (ε / A) (div_pos hε hA)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq]
  exact (lt_div_iff₀' hA).1 (hN n hn)

instance geodesicSpace [MetricSpace X] [GeodesicSpace X] : GeodesicSpace (Rescaled X A hA) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨γ, hγ, h0, h1⟩ := GeodesicSpace.exists_geodesic x.val y.val
  refine ⟨fun t => ⟨γ t⟩, ⟨fun s hs t ht => ?_⟩, ?_, ?_⟩
  · simp only [dist_eq, hγ.dist_eq s hs t ht]; ring
  · cases x; simp [h0]
  · cases y; simp [h1]

theorem cbb0 [MetricSpace X] (hcbb : CBB0 X) : CBB0 (Rescaled X A hA) := by
  rw [cbb0_iff_quadForm]
  have hq := cbb0_iff_quadForm.1 hcbb
  intro m a b c ta tb tc hta htb htc
  have h := hq m.val a.val b.val c.val ta tb tc hta htb htc
  simp only [dist_eq]
  have hfactor : ta ^ 2 * (A * dist m.val a.val) ^ 2 + tb ^ 2 * (A * dist m.val b.val) ^ 2 +
      tc ^ 2 * (A * dist m.val c.val) ^ 2 +
      ta * tb * ((A * dist m.val a.val) ^ 2 + (A * dist m.val b.val) ^ 2 -
        (A * dist a.val b.val) ^ 2) +
      tb * tc * ((A * dist m.val b.val) ^ 2 + (A * dist m.val c.val) ^ 2 -
        (A * dist b.val c.val) ^ 2) +
      tc * ta * ((A * dist m.val c.val) ^ 2 + (A * dist m.val a.val) ^ 2 -
        (A * dist c.val a.val) ^ 2) =
      A ^ 2 * (ta ^ 2 * dist m.val a.val ^ 2 + tb ^ 2 * dist m.val b.val ^ 2 +
        tc ^ 2 * dist m.val c.val ^ 2 +
        ta * tb * (dist m.val a.val ^ 2 + dist m.val b.val ^ 2 - dist a.val b.val ^ 2) +
        tb * tc * (dist m.val b.val ^ 2 + dist m.val c.val ^ 2 - dist b.val c.val ^ 2) +
        tc * ta * (dist m.val c.val ^ 2 + dist m.val a.val ^ 2 - dist c.val a.val ^ 2)) := by
    ring
  rw [hfactor]
  exact mul_nonneg (sq_nonneg A) h

/-- Rescaled energy `φ'(⟨x⟩) = B · (φ(x) - c)` (equals `⊤` iff `φ(x) = ⊤`). -/
noncomputable def energy (φ : X → EReal) (B c : ℝ) (x : Rescaled X A hA) : EReal :=
  if φ x.val = ⊤ then ⊤ else ((B * ((φ x.val).toReal - c) : ℝ) : EReal)

lemma energy_mem_dom_iff {φ : X → EReal} {B c : ℝ} {x : Rescaled X A hA} :
    x ∈ dom (energy φ B c) ↔ x.val ∈ dom φ := by
  change energy φ B c x < ⊤ ↔ φ x.val < ⊤
  unfold energy
  split_ifs with h
  · simp [h]
  · exact ⟨fun _ => lt_top_iff_ne_top.2 h, fun _ => EReal.coe_lt_top _⟩

lemma energy_toReal {φ : X → EReal} {B c : ℝ} {x : Rescaled X A hA} (hx : x.val ∈ dom φ) :
    (energy φ B c x).toReal = B * ((φ x.val).toReal - c) := by
  unfold energy
  rw [ite_eq_right hx.ne, EReal.toReal_coe]

lemma energy_neverBot (φ : X → EReal) (B c : ℝ) : NeverBot (energy (hA := hA) φ B c) := by
  intro x; unfold energy; split_ifs
  · exact top_ne_bot
  · exact EReal.coe_ne_bot _

lemma energy_lsc [MetricSpace X] {φ : X → EReal} (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {B : ℝ} (hB : 0 < B) (c : ℝ) :
    LowerSemicontinuous (energy (hA := hA) φ B c) := by
  have hval_cont : Continuous (fun x : Rescaled X A hA => x.val) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨A * ε, mul_pos hA hε, fun y hy => ?_⟩
    rw [dist_eq] at hy
    exact lt_of_mul_lt_mul_left hy hA.le
  intro x y hy
  induction y with
  | bot =>
    exact Filter.Eventually.of_forall fun z =>
      bot_lt_iff_ne_bot.2 (energy_neverBot φ B c z)
  | top => exact absurd hy not_top_lt
  | coe r =>
    have hlt : (((r / B + c : ℝ) : EReal)) < φ x.val := by
      unfold energy at hy
      split_ifs at hy with htop
      · rw [htop]; exact EReal.coe_lt_top _
      · have h1 := EReal.coe_lt_coe_iff.1 hy
        have hdom : x.val ∈ dom φ := lt_top_iff_ne_top.2 htop
        rw [← coe_toReal_of_mem_dom hbot hdom, EReal.coe_lt_coe_iff]
        have h2 := (div_lt_iff₀' hB).2 h1
        linarith
    have hev := (hlsc.comp hval_cont) x _ hlt
    filter_upwards [hev] with z hz
    unfold energy
    split_ifs with htop
    · exact EReal.coe_lt_top _
    · have hdom : z.val ∈ dom φ := lt_top_iff_ne_top.2 htop
      change (((r / B + c : ℝ) : EReal)) < φ z.val at hz
      rw [← coe_toReal_of_mem_dom hbot hdom, EReal.coe_lt_coe_iff] at hz
      show (r : EReal) < ((B * ((φ z.val).toReal - c) : ℝ) : EReal)
      rw [EReal.coe_lt_coe_iff]
      have h1 : r / B < (φ z.val).toReal - c := by linarith
      have h2 := (div_lt_iff₀' hB).1 h1
      linarith

lemma energy_msConvex [MetricSpace X] {φ : X → EReal} (hbot : NeverBot φ)
    (hw : MSConvex φ 0) {B : ℝ} (hB : 0 < B) (c : ℝ) :
    MSConvex (energy (hA := hA) φ B c) 0 := by
  intro x hx y hy
  obtain ⟨γ, hγ, hc⟩ := hw x.val (energy_mem_dom_iff.1 hx) y.val (energy_mem_dom_iff.1 hy)
  refine ⟨fun t => ⟨γ t⟩, ⟨⟨fun s hs t ht => ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [dist_eq, hγ.1.dist_eq s hs t ht]; ring
  · cases x; simp [hγ.2.1]
  · cases y; simp [hγ.2.2]
  · intro h0 h1 t ht
    have h0' : γ 0 ∈ dom φ := energy_mem_dom_iff.1 h0
    have h1' : γ 1 ∈ dom φ := energy_mem_dom_iff.1 h1
    have hmem : γ t ∈ dom φ := endpointInequality_mem_dom hc h0' h1' ht
    have hle := endpointInequality_toReal_le hc hbot h0' h1' ht
    simp only [zero_div, zero_mul, sub_zero] at hle ⊢
    rw [← coe_toReal_of_mem_dom (energy_neverBot φ B c) (energy_mem_dom_iff.2 hmem),
      energy_toReal hmem, energy_toReal h0', energy_toReal h1', EReal.coe_le_coe_iff]
    have hmul := mul_le_mul_of_nonneg_left hle hB.le
    linarith

lemma energy_metricSlope [MetricSpace X] {φ : X → EReal} (hbot : NeverBot φ)
    {B : ℝ} (hB : 0 < B) (c : ℝ) {x : Rescaled X A hA} (hx : x.val ∈ dom φ)
    (hfin : metricSlope φ x.val < ⊤) :
    metricSlope (energy φ B c) x =
      (((B / A * (metricSlope φ x.val).toReal : ℝ) : EReal)) := by
  have hx' : x ∈ dom (energy φ B c) := energy_mem_dom_iff.2 hx
  have hval_homeo : ∀ s : Set (Rescaled X A hA),
      s ∈ 𝓝[≠] x ↔ (Rescaled.val '' s) ∈ 𝓝[≠] x.val := by
    intro s
    rw [Metric.mem_nhdsWithin_iff, Metric.mem_nhdsWithin_iff]
    constructor
    · rintro ⟨ε, hε, hsub⟩
      refine ⟨ε / A, div_pos hε hA, fun y ⟨hy1, hy2⟩ => ?_⟩
      refine ⟨⟨y⟩, hsub ⟨?_, ?_⟩, rfl⟩
      · show A * dist y x.val < ε; exact (lt_div_iff₀' hA).1 hy1
      · intro heq; apply hy2; exact congrArg Rescaled.val heq
    · rintro ⟨ε, hε, hsub⟩
      refine ⟨A * ε, mul_pos hA hε, fun y ⟨hy1, hy2⟩ => ?_⟩
      change A * dist y.val x.val < A * ε at hy1
      have h1 : y.val ∈ Metric.ball x.val ε ∩ {x.val}ᶜ :=
        ⟨lt_of_mul_lt_mul_left hy1 hA.le, fun heq => hy2 (by cases x; cases y; congr)⟩
      rcases hsub h1 with ⟨z, hz, hzv⟩
      have : z = y := by cases z; cases y; congr
      rwa [← this]
  -- Compare `slopeQuotient` pointwise on `{x}ᶜ`: it multiplies by `B / A`.
  have hquot : ∀ y : Rescaled X A hA, y ≠ x →
      slopeQuotient (energy φ B c) x y =
        ((B / A : ℝ) : EReal) * slopeQuotient φ x.val y.val := by
    intro y hy
    have hy' : y.val ≠ x.val := fun h => hy (by cases x; cases y; congr)
    have hdpos : 0 < dist x.val y.val := dist_pos.2 hy'.symm
    have hdpos' : 0 < dist x y := mul_pos hA hdpos
    unfold slopeQuotient
    rw [ite_eq_right hdpos'.ne', ite_eq_right hdpos.ne', dist_eq]
    by_cases hyd : y.val ∈ dom φ
    · rw [← coe_toReal_of_mem_dom (energy_neverBot φ B c) hx',
        ← coe_toReal_of_mem_dom (energy_neverBot φ B c) (energy_mem_dom_iff.2 hyd),
        energy_toReal hx, energy_toReal hyd,
        ← coe_toReal_of_mem_dom hbot hx, ← coe_toReal_of_mem_dom hbot hyd]
      rw [← EReal.coe_sub, ← EReal.coe_sub,
        show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
        (EReal.coe_strictMono.monotone.map_max).symm,
        (EReal.coe_strictMono.monotone.map_max).symm,
        ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul]
      congr 1
      simp only [EReal.toReal_coe]
      have e1 : B * ((φ x.val).toReal - c) - B * ((φ y.val).toReal - c) =
          B * ((φ x.val).toReal - (φ y.val).toReal) := by ring
      rw [e1, show max (B * ((φ x.val).toReal - (φ y.val).toReal)) 0 =
          B * max ((φ x.val).toReal - (φ y.val).toReal) 0 by
        rw [mul_max_of_nonneg _ _ hB.le, mul_zero]]
      ring
    · have htop : φ y.val = ⊤ := eq_top_iff.2 (not_lt.1 hyd)
      have htop' : energy (hA := hA) φ B c y = ⊤ := by unfold energy; simp [htop]
      rw [htop, htop', ← coe_toReal_of_mem_dom (energy_neverBot φ B c) hx',
        ← coe_toReal_of_mem_dom hbot hx]
      simp [EReal.sub_top]
  -- Bound `metricSlope` from above and below using `EReal` limsup characterization.
  have hmul_le : ∀ {k : ℝ}, 0 < k → ∀ {a b : EReal}, a ≤ b →
      (k : EReal) * a ≤ (k : EReal) * b := by
    intro k hk a b hab
    have hk0 : (0 : EReal) < (k : EReal) := EReal.coe_pos.2 hk
    induction a with
    | bot => rw [EReal.mul_bot_of_pos hk0]; exact bot_le
    | top =>
      have hb : b = ⊤ := top_unique hab
      rw [hb, EReal.mul_top_of_pos hk0]
    | coe r =>
      induction b with
      | bot => exact absurd hab (not_le.2 (EReal.bot_lt_coe r))
      | top => rw [EReal.mul_top_of_pos hk0]; exact le_top
      | coe s =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hab) hk.le
  set S0 : ℝ := (metricSlope φ x.val).toReal
  have hSnn : 0 ≤ S0 := EReal.toReal_nonneg (metricSlope_nonneg φ x.val)
  have hScoe : (S0 : EReal) = metricSlope φ x.val :=
    EReal.coe_toReal hfin.ne
      (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ x.val)).ne'
  apply le_antisymm
  · have hupper : ∀ ε : ℝ, 0 < ε →
        metricSlope (energy φ B c) x ≤ (((B / A * (S0 + ε) : ℝ) : EReal)) := by
      intro ε hε
      have hlt : metricSlope φ x.val < (((S0 + ε : ℝ) : EReal)) := by
        rw [← hScoe, EReal.coe_lt_coe_iff]; linarith
      rw [metricSlope, ite_eq_left hx] at hlt
      have hlim_lt : Filter.limsup (slopeQuotient φ x.val) (𝓝[≠] x.val) <
          (((S0 + ε : ℝ) : EReal)) := lt_of_le_of_lt (le_max_right _ _) hlt
      have hev := Filter.eventually_lt_of_limsup_lt hlim_lt
      have hev' : ∀ᶠ y in 𝓝[≠] x,
          slopeQuotient φ x.val y.val < (((S0 + ε : ℝ) : EReal)) := by
        rw [Filter.Eventually, hval_homeo]
        filter_upwards [hev] with y hy
        exact ⟨⟨y⟩, hy, rfl⟩
      rw [metricSlope, ite_eq_left hx']
      refine max_le (EReal.coe_le_coe_iff.2 (by positivity)) ?_
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hev', self_mem_nhdsWithin] with y hy hne
      rw [hquot y (Set.mem_compl_singleton_iff.1 hne), EReal.coe_mul]
      exact hmul_le (div_pos hB hA) hy.le
    have hbot' : metricSlope (energy φ B c) x ≠ ⊥ :=
      (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg _ _)).ne'
    have htop' : metricSlope (energy φ B c) x ≠ ⊤ :=
      (lt_of_le_of_lt (hupper 1 zero_lt_one) (EReal.coe_lt_top _)).ne
    rw [← EReal.coe_toReal htop' hbot', EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h := hupper (δ / (B / A)) (div_pos hδ (div_pos hB hA))
    rw [← EReal.coe_toReal htop' hbot', EReal.coe_le_coe_iff] at h
    have e : B / A * (S0 + δ / (B / A)) = B / A * S0 + δ := by
      have hne : B / A ≠ 0 := (div_pos hB hA).ne'
      field_simp
    linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    have hr_nn : 0 ≤ r := by
      have := le_trans (metricSlope_nonneg _ x) hr1.le
      exact EReal.coe_le_coe_iff.1 this
    have hr_lt : r / (B / A) < S0 := by
      have h1 := EReal.coe_lt_coe_iff.1 hr2
      rwa [div_lt_iff₀' (div_pos hB hA)]
    rw [metricSlope, ite_eq_left hx'] at hr1
    have hlim_lt : Filter.limsup (slopeQuotient (energy φ B c) x) (𝓝[≠] x) < (r : EReal) :=
      lt_of_le_of_lt (le_max_right _ _) hr1
    have hev := Filter.eventually_lt_of_limsup_lt hlim_lt
    have hev' : ∀ᶠ y in 𝓝[≠] x.val,
        slopeQuotient φ x.val y ≤ (((r / (B / A) : ℝ) : EReal)) := by
      have hmem : {z : Rescaled X A hA |
          slopeQuotient (energy φ B c) x z < (r : EReal)} ∈ 𝓝[≠] x := hev
      have hmem2 := (hval_homeo _).1 hmem
      filter_upwards [hmem2, self_mem_nhdsWithin] with y hy hne
      rcases hy with ⟨z, hz, rfl⟩
      have hne' : z ≠ x := fun h => Set.mem_compl_singleton_iff.1 hne (congrArg Rescaled.val h)
      change slopeQuotient (energy φ B c) x z < (r : EReal) at hz
      rw [hquot z hne'] at hz
      have hinv_pos : 0 < A / B := div_pos hA hB
      have hmul := hmul_le hinv_pos hz.le
      rw [← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul] at hmul
      have e1 : A / B * (B / A) = 1 := by field_simp
      have e2 : A / B * r = r / (B / A) := by field_simp
      rw [e1, EReal.coe_one, one_mul, e2] at hmul
      exact hmul
    have hbd : metricSlope φ x.val ≤ (((r / (B / A) : ℝ) : EReal)) := by
      rw [metricSlope, ite_eq_left hx]
      refine max_le (EReal.coe_le_coe_iff.2 (div_nonneg hr_nn (div_pos hB hA).le)) ?_
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev'
    rw [← hScoe, EReal.coe_le_coe_iff] at hbd
    linarith

lemma energy_isMMStep [MetricSpace X] {φ : X → EReal} (hbot : NeverBot φ)
    {B : ℝ} (hB : 0 < B) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) {x x' : X}
    (hx : x ∈ dom φ) (hstep : IsMMStep φ τ x x') :
    IsMMStep (energy (hA := hA) φ B c) (A ^ 2 * τ / B) ⟨x⟩ ⟨x'⟩ := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  intro y
  by_cases hy : y.val ∈ dom φ
  · have h1 := hstep.toReal_le hbot hx' hy
    unfold mmFunctional
    rw [← coe_toReal_of_mem_dom (energy_neverBot φ B c) (energy_mem_dom_iff.2 hx'),
      ← coe_toReal_of_mem_dom (energy_neverBot φ B c) (energy_mem_dom_iff.2 hy),
      energy_toReal hx', energy_toReal hy, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, dist_eq, dist_eq]
    have e1 : (A * dist x x') ^ 2 / (2 * (A ^ 2 * τ / B)) = B * (dist x x' ^ 2 / (2 * τ)) := by
      field_simp
    have e2 : (A * dist x y.val) ^ 2 / (2 * (A ^ 2 * τ / B)) =
        B * (dist x y.val ^ 2 / (2 * τ)) := by
      field_simp
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hB.le]
  · have hy' : ¬ φ y.val < ⊤ := hy
    have htop : energy (hA := hA) φ B c y = ⊤ := by
      unfold energy; simp [eq_top_iff.2 (not_lt.1 hy')]
    unfold mmFunctional; rw [htop, EReal.top_add_coe]; exact le_top

lemma energy_isEVIFlow [MetricSpace X] {φ : X → EReal}
    {B : ℝ} (hB : 0 < B) (c : ℝ) {S : ℝ → X → X} (hS : IsEVIFlow φ 0 (dom φ) S) :
    IsEVIFlow (energy (hA := hA) φ B c) 0 (dom (energy (hA := hA) φ B c))
      (fun t x => ⟨S (B * t / A ^ 2) x.val⟩) := by
  have hmk_cont : Continuous (fun x : X => (⟨x⟩ : Rescaled X A hA)) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / A, div_pos hε hA, fun y hy => ?_⟩
    rw [dist_eq]; exact (lt_div_iff₀' hA).1 hy
  have hval_cont : Continuous (fun x : Rescaled X A hA => x.val) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨A * ε, mul_pos hA hε, fun y hy => ?_⟩
    rw [dist_eq] at hy
    exact lt_of_mul_lt_mul_left hy hA.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact energy_mem_dom_iff.2
      (hS.mapsTo (B * t / A ^ 2) (div_nonneg (mul_nonneg hB.le ht) (sq_nonneg A))
        (energy_mem_dom_iff.1 hx))
  · intro x hx
    simp only [mul_zero, zero_div]
    cases x with | mk v => congr 1; exact hS.map_zero v (energy_mem_dom_iff.1 hx)
  · intro s t hs ht x hx
    congr 1
    rw [show B * (s + t) / A ^ 2 = B * s / A ^ 2 + B * t / A ^ 2 by ring]
    exact hS.semigroup _ _ (div_nonneg (mul_nonneg hB.le hs) (sq_nonneg A))
      (div_nonneg (mul_nonneg hB.le ht) (sq_nonneg A)) x.val (energy_mem_dom_iff.1 hx)
  · intro t ht
    have hc := hS.continuousOn (B * t / A ^ 2) (div_nonneg (mul_nonneg hB.le ht) (sq_nonneg A))
    exact hmk_cont.comp_continuousOn
      (hc.comp hval_cont.continuousOn (fun x hx => energy_mem_dom_iff.1 hx))
  · intro x hx
    have hsol := hS.solution x.val (energy_mem_dom_iff.1 hx)
    refine ⟨?_, ?_, ?_, ?_, fun _ hw => hw⟩
    · intro t ht
      exact energy_mem_dom_iff.2 (hsol.mem_dom (B * t / A ^ 2) (by positivity))
    · have hlin : ContinuousOn (fun t : ℝ => B * t / A ^ 2) (Ioi (0 : ℝ)) := by fun_prop
      exact hmk_cont.comp_continuousOn
        (hsol.continuousOn.comp hlin (fun t ht => by
          have ht' : 0 < t := ht; show 0 < B * t / A ^ 2; positivity))
    · intro s t hs hst
      have hi := hsol.intervalIntegrable (B * s / A ^ 2) (B * t / A ^ 2) (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst hB.le) (sq_nonneg A))
      have hscale : IntervalIntegrable
          (fun r : ℝ => (φ (S (B * r / A ^ 2) x.val)).toReal) volume s t := by
        have hcomp := hi.comp_mul_left (c := B / A ^ 2)
        have hs' : (B * s / A ^ 2) / (B / A ^ 2) = s := by field_simp
        have ht' : (B * t / A ^ 2) / (B / A ^ 2) = t := by field_simp
        rw [hs', ht'] at hcomp
        have e : (fun r => (φ (S (B * r / A ^ 2) x.val)).toReal) =
            fun r => (φ (S ((B / A ^ 2) * r) x.val)).toReal := by ext r; ring_nf
        rw [e]; exact hcomp
      have hsub := hscale.sub (intervalIntegrable_const (c := c))
      have hmul := hsub.const_mul B
      refine hmul.congr fun r hr => ?_
      have hrpos : 0 < r := by
        rw [uIoc_of_le hst] at hr; exact lt_of_lt_of_le hs hr.1.le
      exact (energy_toReal (hsol.mem_dom (B * r / A ^ 2) (by positivity))).symm
    · intro w hw s t hs hst
      have hw' : w.val ∈ dom φ := energy_mem_dom_iff.1 hw
      have hevi := hsol.evi w.val hw' (B * s / A ^ 2) (B * t / A ^ 2) (by positivity)
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hst hB) (pow_pos hA 2))
      unfold EVIInequality at hevi ⊢
      simp only [zero_div, zero_mul, add_zero] at hevi ⊢
      have hint_eq : ∫ r in s..t, (energy (hA := hA) φ B c ⟨S (B * r / A ^ 2) x.val⟩).toReal =
          A ^ 2 * (∫ u in (B * s / A ^ 2)..(B * t / A ^ 2), (φ (S u x.val)).toReal) -
            B * c * (t - s) := by
        have hcongr : ∫ r in s..t, (energy (hA := hA) φ B c ⟨S (B * r / A ^ 2) x.val⟩).toReal =
            ∫ r in s..t, (B * ((φ (S ((B / A ^ 2) * r) x.val)).toReal - c)) := by
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le hst.le] at hr
          have hrpos : 0 < r := lt_of_lt_of_le hs hr.1
          rw [energy_toReal (hsol.mem_dom (B * r / A ^ 2) (by positivity))]
          ring_nf
        rw [hcongr, intervalIntegral.integral_const_mul]
        have hi := hsol.intervalIntegrable (B * s / A ^ 2) (B * t / A ^ 2) (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst.le hB.le) (sq_nonneg A))
        have hcomp : IntervalIntegrable
            (fun r => (φ (S ((B / A ^ 2) * r) x.val)).toReal) volume s t := by
          have h1 := hi.comp_mul_left (c := B / A ^ 2)
          have hs' : (B * s / A ^ 2) / (B / A ^ 2) = s := by field_simp
          have ht' : (B * t / A ^ 2) / (B / A ^ 2) = t := by field_simp
          rwa [hs', ht'] at h1
        rw [intervalIntegral.integral_sub hcomp intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        have hchg := intervalIntegral.integral_comp_mul_left
          (f := fun u => (φ (S u x.val)).toReal) (a := s) (b := t) (c := B / A ^ 2)
          (by positivity)
        rw [hchg]
        have e1 : B / A ^ 2 * s = B * s / A ^ 2 := by ring
        have e2 : B / A ^ 2 * t = B * t / A ^ 2 := by ring
        rw [e1, e2, smul_eq_mul]
        have hne : B ≠ 0 := hB.ne'
        field_simp
      rw [hint_eq, energy_toReal hw', dist_eq, dist_eq]
      have hmul := mul_le_mul_of_nonneg_left hevi (sq_nonneg A)
      have e_rhs : A ^ 2 * ((B * t / A ^ 2 - B * s / A ^ 2) * (φ w.val).toReal) =
          (t - s) * B * (φ w.val).toReal := by field_simp
      linarith
  · intro x hx
    have hst := hS.startsAt x.val (energy_mem_dom_iff.1 hx)
    have hlin : Tendsto (fun t : ℝ => B * t / A ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ => B * t / A ^ 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht; show 0 < B * t / A ^ 2; positivity
    exact (hmk_cont.tendsto x.val).comp (hst.comp hlin)

end Rescaled

/-- Rescale a `CBB0ProblemWithFlow` by `d' = A d`, `φ' = B (φ - φ(o))` (`A, B > 0`). -/
noncomputable def CBB0ProblemWithFlow.rescale (P : CBB0ProblemWithFlow.{u})
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : CBB0ProblemWithFlow.{u} where
  X := Rescaled P.X A hA
  metric := inferInstance
  complete := inferInstance
  geodesic := inferInstance
  cbb0 := Rescaled.cbb0 P.cbb0
  φ := Rescaled.energy P.φ B (P.φ P.o).toReal
  properLSC :=
    ⟨Rescaled.energy_neverBot P.φ B (P.φ P.o).toReal,
      ⟨⟨P.o⟩, Rescaled.energy_mem_dom_iff.2 P.o_mem⟩,
      Rescaled.energy_lsc P.properLSC.neverBot P.properLSC.lsc hB _⟩
  convex := Rescaled.energy_msConvex P.properLSC.neverBot P.convex hB _
  o := ⟨P.o⟩
  o_mem := Rescaled.energy_mem_dom_iff.2 P.o_mem
  slope_fin := by
    rw [Rescaled.energy_metricSlope P.properLSC.neverBot hB _ P.o_mem P.slope_fin]
    exact EReal.coe_lt_top _
  S := fun t x => ⟨P.S (B * t / A ^ 2) x.val⟩
  flow := Rescaled.energy_isEVIFlow hB _ P.flow

theorem CBB0ProblemWithFlow.rescale_L (P : CBB0ProblemWithFlow.{u})
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (P.rescale hA hB).L = B / A * P.L := by
  unfold CBB0ProblemWithFlow.L slopeR CBB0ProblemWithFlow.rescale
  dsimp only
  rw [Rescaled.energy_metricSlope P.properLSC.neverBot hB _ P.o_mem P.slope_fin,
    EReal.toReal_coe]

/-! #### The three conditions of Proposition `p:rate-unit` -/

/-- Condition (i) of Proposition `p:rate-unit` (for problems carrying an `EVI₀` flow): universal
first-order error bound `d(U N, S_{Nτ} o) ≤ C L τ`. -/
def RateUnitCondI : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : CBB0ProblemWithFlow.{u}) (τ : ℝ), 0 < τ →
      ∀ (N : ℕ) (U : ℕ → P.X), IsMMSchemeUpTo P.φ τ N U → U 0 = P.o →
        dist (U N) (P.S ((N : ℝ) * τ) P.o) ≤ C * P.L * τ

/-- Condition (ii) of Proposition `p:rate-unit` (for problems carrying an `EVI₀` flow): uniform
bound `d(U N, S_N o) ≤ C` over all problems with `τ = L = 1` and all `N`. -/
def RateUnitCondII : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : CBB0ProblemWithFlow.{u}), P.L = 1 →
      ∀ (N : ℕ) (U : ℕ → P.X), IsMMSchemeUpTo P.φ 1 N U → U 0 = P.o →
        dist (U N) (P.S (N : ℝ) P.o) ≤ C

/-- Condition (iii) of Proposition `p:rate-unit` (for problems carrying an `EVI₀` flow): every
fixed problem admitting exact schemes on small meshes has error `O(τ)` on `[0, 1]`.

Stated here on grid nodes `n τ ≤ 1`, which is equivalent to the full-interval `[0, 1]` error
bound for both `piecewiseConstant τ U` and every minimizing geodesic interpolant
`IsGeodesicInterpolant τ U u`: `rateUnit_interp_of_grid` upgrades a grid bound `C τ` to
`(C + 2 L) τ` on all of `[0, 1]` (including the last partial cell), and conversely evaluating
`piecewiseConstant τ U` at `t = n τ ∈ [0, 1]` (`piecewiseConstant_node`) recovers `U n`. -/
def RateUnitCondIII : Prop :=
  ∀ P : CBB0ProblemWithFlow.{u},
    (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ U : ℕ → P.X, IsMMScheme P.φ τ U ∧ U 0 = P.o) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ (U : ℕ → P.X), IsMMScheme P.φ τ U → U 0 = P.o →
          ∀ n : ℕ, (n : ℝ) * τ ≤ 1 → dist (U n) (P.S ((n : ℝ) * τ) P.o) ≤ C * τ

/-- **Proposition `p:rate-unit`, `(i) ⇔ (ii)`**: rescaling `A = 1 / (L τ)`, `B = 1 / (L² τ)`
identifies universal first-order error with unit-step unit-slope boundedness. -/
theorem rateUnit_I_iff_II : RateUnitCondI.{u} ↔ RateUnitCondII.{u} := by
  constructor
  · rintro ⟨C, hC, hI⟩
    refine ⟨C, hC, fun P hL N U hU h0 => ?_⟩
    have h := hI P 1 zero_lt_one N U hU h0
    simpa [hL] using h
  · rintro ⟨C, hC, hII⟩
    refine ⟨C, hC, fun P τ hτ N U hU h0 => ?_⟩
    rcases P.L_nonneg.eq_or_lt with hL0 | hLpos
    · have hc := slope_zero_const hL0.symm hτ hU h0
      rw [hc.1, hc.2, dist_self, ← hL0, mul_zero, zero_mul]
    · set A : ℝ := 1 / (P.L * τ)
      set B : ℝ := 1 / (P.L ^ 2 * τ)
      have hA : 0 < A := by positivity
      have hB : 0 < B := by positivity
      let Q := P.rescale hA hB
      have hQL : Q.L = 1 := by
        rw [P.rescale_L hA hB]; dsimp only [A, B]; field_simp
      have hstep_eq : A ^ 2 * τ / B = 1 := by dsimp only [A, B]; field_simp
      have hQU : IsMMSchemeUpTo Q.φ 1 N (fun n => ⟨U n⟩) := by
        refine ⟨Rescaled.energy_mem_dom_iff.2 (h0 ▸ P.o_mem), fun k hk => ?_⟩
        rw [← hstep_eq]
        exact Rescaled.energy_isMMStep P.properLSC.neverBot hB _ hτ
          (hU.mem_dom hτ k (by omega)) (hU.step k hk)
      have hQ0 : (⟨U 0⟩ : Rescaled P.X A hA) = Q.o := by dsimp only [Q]; congr 1
      have hbd := hII Q hQL N (fun n => ⟨U n⟩) hQU hQ0
      have htime : B * (N : ℝ) / A ^ 2 = (N : ℝ) * τ := by dsimp only [A, B]; field_simp
      change A * dist (U N) (P.S (B * (N : ℝ) / A ^ 2) P.o) ≤ C at hbd
      rw [htime] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg hLpos.le hτ.le)
      have e : P.L * τ * (A * dist (U N) (P.S ((N : ℝ) * τ) P.o)) =
          dist (U N) (P.S ((N : ℝ) * τ) P.o) := by
        dsimp only [A]; field_simp
      linarith

/-- **Proposition `p:rate-unit`, `(i) ⇒ (iii)`**. -/
theorem rateUnit_I_imp_III : RateUnitCondI.{u} → RateUnitCondIII.{u} := by
  rintro ⟨C, hC, hI⟩ P _
  refine ⟨C * P.L, mul_nonneg hC P.L_nonneg, 1, zero_lt_one, fun τ hτ _ U hU h0 n _ => ?_⟩
  exact hI P τ hτ n U ⟨h0 ▸ P.o_mem, fun k _ => hU.step k⟩ h0

end ProblemAndRescaling

/-! ### Section 3: Metric ultrapower extension with all-step proximal attainment -/

section UltrapowerExt

/-- Fixed nonprincipal ultrafilter on `ℕ`, extending `Filter.cofinite`. -/
private noncomputable def nonprincU : Ultrafilter ℕ :=
  Ultrafilter.of Filter.cofinite

private lemma nonprincU_le_cofinite : (nonprincU : Filter ℕ) ≤ Filter.cofinite :=
  Ultrafilter.of_le Filter.cofinite

private lemma nonprincU_eventually_ge (m : ℕ) : ∀ᶠ k in (nonprincU : Filter ℕ), m ≤ k := by
  refine nonprincU_le_cofinite ?_
  rw [Filter.mem_cofinite]
  exact (Set.finite_lt_nat m).subset fun k hk => by simpa using hk

/-- Real ultralimit along an ultrafilter `𝓤` on `ℕ`. -/
private noncomputable def ulim (𝓤 : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  limUnder (𝓤 : Filter ℕ) f

private lemma ulim_tendsto_Icc (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {a b : ℝ}
    (h : ∀ k, f k ∈ Icc a b) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) := by
  have hle : (𝓤.map f : Filter ℝ) ≤ 𝓟 (Icc a b) := by
    rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall h
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝓤.map f) hle
  have ht : Tendsto f (𝓤 : Filter ℕ) (𝓝 x) := hx
  have heq : ulim 𝓤 f = x := ht.limUnder_eq
  rwa [heq]

private lemma ulim_tendsto_abs (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ k, |f k| ≤ C) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) :=
  ulim_tendsto_Icc 𝓤 (a := -C) (b := C) fun k => abs_le.1 (h k)

private lemma ulim_tendsto_nonneg (𝓤 : Ultrafilter ℕ) {f : ℕ → ℝ} {C : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hC : ∀ k, f k ≤ C) : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)) :=
  ulim_tendsto_Icc 𝓤 (a := 0) (b := C) fun k => ⟨h0 k, hC k⟩

private lemma ulim_const (𝓤 : Ultrafilter ℕ) (c : ℝ) : ulim 𝓤 (fun _ => c) = c :=
  tendsto_const_nhds.limUnder_eq

private lemma ulim_le_of_eventually_le (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g)))
    (hle : ∀ᶠ k in (𝓤 : Filter ℕ), f k ≤ g k) : ulim 𝓤 f ≤ ulim 𝓤 g :=
  le_of_tendsto_of_tendsto hf hg hle

private lemma ulim_eq_of_eventually_eq (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (heq : ∀ᶠ k in (𝓤 : Filter ℕ), f k = g k) : ulim 𝓤 f = ulim 𝓤 g :=
  ((hf.congr' heq).limUnder_eq).symm

private lemma ulim_add (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k + g k) = ulim 𝓤 f + ulim 𝓤 g :=
  (hf.add hg).limUnder_eq

private lemma ulim_sub (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k - g k) = ulim 𝓤 f - ulim 𝓤 g :=
  (hf.sub hg).limUnder_eq

private lemma ulim_mul (𝓤 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : Tendsto f (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 f)))
    (hg : Tendsto g (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 g))) :
    ulim 𝓤 (fun k => f k * g k) = ulim 𝓤 f * ulim 𝓤 g :=
  (hf.mul hg).limUnder_eq

private lemma ulim_finset_sum {ι : Type*} (𝓤 : Ultrafilter ℕ) (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓤 : Filter ℕ) (𝓝 (ulim 𝓤 (f i)))) :
    ulim 𝓤 (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, ulim 𝓤 (f i) :=
  (tendsto_finsetSum s fun i hi => hf i hi).limUnder_eq

/-- Bounded sequences in `(X, o)` used to build the pointed metric ultrapower. -/
private structure BddSeq (X : Type u) [MetricSpace X] (o : X) where
  seq : ℕ → X
  bdd : ∃ C : ℝ, ∀ k, dist (seq k) o ≤ C

namespace BddSeq

variable {X : Type u} [MetricSpace X] {o : X}

private lemma dist_tendsto (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) :
    Tendsto (fun k => dist (x.seq k) (y.seq k)) (𝓤 : Filter ℕ)
      (𝓝 (ulim 𝓤 (fun k => dist (x.seq k) (y.seq k)))) := by
  obtain ⟨Cx, hCx⟩ := x.bdd
  obtain ⟨Cy, hCy⟩ := y.bdd
  exact ulim_tendsto_nonneg 𝓤 (C := Cx + Cy) (fun _ => dist_nonneg) fun k => by
    have := dist_triangle (x.seq k) o (y.seq k)
    rw [dist_comm o (y.seq k)] at this
    linarith [hCx k, hCy k]

private noncomputable def udist (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) : ℝ :=
  ulim 𝓤 (fun k => dist (x.seq k) (y.seq k))

private lemma udist_nonneg (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) : 0 ≤ udist 𝓤 x y :=
  ge_of_tendsto (dist_tendsto 𝓤 x y) (Filter.Eventually.of_forall fun _ => dist_nonneg)

private lemma udist_self (𝓤 : Ultrafilter ℕ) (x : BddSeq X o) : udist 𝓤 x x = 0 := by
  unfold udist; simp only [dist_self]; exact ulim_const 𝓤 0

private lemma udist_comm (𝓤 : Ultrafilter ℕ) (x y : BddSeq X o) :
    udist 𝓤 x y = udist 𝓤 y x := by
  unfold udist; simp only [dist_comm]

private lemma udist_triangle (𝓤 : Ultrafilter ℕ) (x y z : BddSeq X o) :
    udist 𝓤 x z ≤ udist 𝓤 x y + udist 𝓤 y z := by
  have h1 := dist_tendsto 𝓤 x z
  have h2 := (dist_tendsto 𝓤 x y).add (dist_tendsto 𝓤 y z)
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => dist_triangle _ _ _)

private def setoid (𝓤 : Ultrafilter ℕ) : Setoid (BddSeq X o) where
  r x y := udist 𝓤 x y = 0
  iseqv :=
    ⟨fun x => udist_self 𝓤 x,
     fun h => by rw [udist_comm, h],
     fun hxy hyz => le_antisymm
       ((udist_triangle 𝓤 _ _ _).trans (by rw [hxy, hyz, add_zero]))
       (udist_nonneg 𝓤 _ _)⟩

end BddSeq

/-- Pointed metric ultrapower of `(X, o)` along `nonprincU`. -/
private def Ultrapower (X : Type u) [MetricSpace X] (o : X) : Type u :=
  Quotient (BddSeq.setoid (X := X) (o := o) nonprincU)

namespace Ultrapower

variable {X : Type u} [MetricSpace X] {o : X}

private noncomputable abbrev mk (x : BddSeq X o) : Ultrapower X o :=
  Quotient.mk (BddSeq.setoid nonprincU) x

private lemma udist_eq_of_rel {x₁ x₂ y₁ y₂ : BddSeq X o}
    (hx : BddSeq.udist nonprincU x₁ x₂ = 0) (hy : BddSeq.udist nonprincU y₁ y₂ = 0) :
    BddSeq.udist nonprincU x₁ y₁ = BddSeq.udist nonprincU x₂ y₂ := by
  have h1 : BddSeq.udist nonprincU x₁ y₁ ≤ BddSeq.udist nonprincU x₂ y₂ := by
    have a := BddSeq.udist_triangle nonprincU x₁ x₂ y₁
    have b := BddSeq.udist_triangle nonprincU x₂ y₂ y₁
    rw [BddSeq.udist_comm nonprincU y₂ y₁] at b
    linarith
  have h2 : BddSeq.udist nonprincU x₂ y₂ ≤ BddSeq.udist nonprincU x₁ y₁ := by
    have a := BddSeq.udist_triangle nonprincU x₂ x₁ y₂
    have b := BddSeq.udist_triangle nonprincU x₁ y₁ y₂
    rw [BddSeq.udist_comm nonprincU x₂ x₁] at a
    linarith
  exact le_antisymm h1 h2

private noncomputable instance : MetricSpace (Ultrapower X o) where
  dist := Quotient.lift₂ (BddSeq.udist nonprincU) fun _ _ _ _ hx hy => udist_eq_of_rel hx hy
  dist_self := Quotient.ind fun x => BddSeq.udist_self nonprincU x
  dist_comm := Quotient.ind₂ fun x y => BddSeq.udist_comm nonprincU x y
  dist_triangle x y z := Quotient.inductionOn₃ x y z fun a b c =>
    BddSeq.udist_triangle nonprincU a b c
  eq_of_dist_eq_zero {x y} := Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound h

private lemma dist_mk (x y : BddSeq X o) :
    dist (mk x) (mk y) = BddSeq.udist nonprincU x y := rfl

/-- Diagonal isometric embedding `ι : X → Ultrapower X o`. -/
private noncomputable def diag (x : X) : Ultrapower X o :=
  mk ⟨fun _ => x, ⟨dist x o, fun _ => le_rfl⟩⟩

private lemma dist_diag (x y : X) : dist (diag (o := o) x) (diag y) = dist x y := by
  change ulim nonprincU (fun _ => dist x y) = dist x y
  exact ulim_const nonprincU _

/-- Completeness of the metric ultrapower along a nonprincipal ultrafilter
(Alexander–Kapovitch–Petrunin, Observation 4.8). -/
private instance completeSpace : CompleteSpace (Ultrapower X o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- Extract a fast Cauchy subsequence `u (φ n)` with `dist (u (φ n)) (u (φ (n + 1))) < (1/2)^n`.
  have hex : ∀ n : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, dist (u p) (u q) < (1 / 2 : ℝ) ^ n :=
    fun n => Metric.cauchySeq_iff.1 hu ((1 / 2 : ℝ) ^ n) (by positivity)
  let N₀ : ℕ → ℕ := fun n => Classical.choose (hex n)
  have hN₀ : ∀ n p q, N₀ n ≤ p → N₀ n ≤ q → dist (u p) (u q) < (1 / 2 : ℝ) ^ n :=
    fun n p q hp hq => Classical.choose_spec (hex n) p hp q hq
  let φ : ℕ → ℕ := Nat.rec (N₀ 0) (fun n prev => max (prev + 1) (N₀ (n + 1)))
  have hφ_ge : ∀ n, N₀ n ≤ φ n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hstep : ∀ n : ℕ, dist (u (φ n)) (u (φ (n + 1))) < (1 / 2 : ℝ) ^ n := fun n =>
    hN₀ n (φ n) (φ (n + 1)) (hφ_ge n) ((hφ_ge n).trans (hφ_mono.monotone (Nat.le_succ n)))
  -- Choose bounded representatives `f n` for `u (φ n)`.
  let f : ℕ → BddSeq X o := fun n => Quotient.out (u (φ n))
  have hf_mk : ∀ n, mk (f n) = u (φ n) := fun n => Quotient.out_eq (u (φ n))
  -- For each `m`, let `S m` be the set of `k` where all steps `i < m` satisfy `< (1/2)^i`.
  let S : ℕ → Set ℕ := fun m =>
    {k | ∀ i < m, dist ((f i).seq k) ((f (i + 1)).seq k) < (1 / 2 : ℝ) ^ i}
  have hS_mem : ∀ m, S m ∈ (nonprincU : Filter ℕ) := by
    intro m
    induction m with
    | zero =>
      exact Filter.Eventually.of_forall fun k i hi => absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      have hlt : BddSeq.udist nonprincU (f m) (f (m + 1)) < (1 / 2 : ℝ) ^ m := by
        rw [← dist_mk, hf_mk m, hf_mk (m + 1)]; exact hstep m
      have hev : ∀ᶠ k in (nonprincU : Filter ℕ),
          dist ((f m).seq k) ((f (m + 1)).seq k) < (1 / 2 : ℝ) ^ m :=
        (BddSeq.dist_tendsto nonprincU (f m) (f (m + 1))).eventually (Iio_mem_nhds hlt)
      filter_upwards [ih, hev] with k hkm hm i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact hkm i h
      · exact hm
  -- Diagonal index `idx k = max {m ≤ k | k ∈ S m}`.
  classical
  let idx : ℕ → ℕ := fun k =>
    ((Finset.range (k + 1)).filter (fun m => k ∈ S m)).max'
      ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos k),
        fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
  have hidx_mem : ∀ k, k ∈ S (idx k) := fun k =>
    (Finset.mem_filter.1
      (Finset.max'_mem ((Finset.range (k + 1)).filter (fun m => k ∈ S m)) _)).2
  have hidx_ge : ∀ n k, k ∈ S n → n ≤ k → n ≤ idx k := fun n k hkn hnk =>
    Finset.le_max' _ n (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hnk), hkn⟩)
  -- Telescoping distance bound for `p ≤ q` when `k ∈ S q`.
  have htel : ∀ k p q, p ≤ q → k ∈ S q →
      dist ((f p).seq k) ((f q).seq k) ≤ 2 * (1 / 2 : ℝ) ^ p := by
    intro k p q hpq hkq
    have hsum_tri : dist ((f p).seq k) ((f q).seq k) ≤
        ∑ i ∈ Finset.Ico p q, dist ((f i).seq k) ((f (i + 1)).seq k) := by
      induction q, hpq using Nat.le_induction with
      | base => simp
      | succ m hpm ih =>
        rw [Finset.sum_Ico_succ_top hpm]
        have htri := dist_triangle ((f p).seq k) ((f m).seq k) ((f (m + 1)).seq k)
        have hkm : k ∈ S m := fun i hi => hkq i (Nat.lt_succ_of_lt hi)
        linarith [ih hkm]
    have hgeom : ∑ i ∈ Finset.Ico p q, dist ((f i).seq k) ((f (i + 1)).seq k) ≤
        ∑ i ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i hi => (hkq i (Finset.mem_Ico.1 hi).2).le
    have hgeom_le : ∑ i ∈ Finset.Ico p q, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ p := by
      have h1 : ∀ a b : ℕ, a ≤ b →
          ∑ i ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ i = 2 * ((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b) := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m ham ih =>
          rw [Finset.sum_Ico_succ_top ham, ih, pow_succ]; ring
      rw [h1 p q hpq]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q]
    exact hsum_tri.trans (hgeom.trans hgeom_le)
  -- Define diagonal limit sequence `z k = (f (idx k)).seq k`.
  obtain ⟨C0, hC0⟩ := (f 0).bdd
  let z : BddSeq X o :=
    ⟨fun k => (f (idx k)).seq k,
     ⟨2 + C0, fun k => by
       have h1 := dist_triangle ((f (idx k)).seq k) ((f 0).seq k) o
       have h2 := htel k 0 (idx k) (Nat.zero_le _) (hidx_mem k)
       rw [dist_comm] at h2
       simp only [pow_zero, mul_one] at h2
       linarith [hC0 k]⟩⟩
  refine ⟨mk z, ?_⟩
  -- First show `u (φ n) → mk z`, then upgrade to full Cauchy sequence `u`.
  have hsub : Tendsto (fun n => u (φ n)) atTop (𝓝 (mk z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (1 / 2 : ℝ) ^ M < ε := by
      have ht : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
            (by norm_num) (by norm_num)).const_mul 2
      exact (ht.eventually (Iio_mem_nhds hε)).exists
    refine ⟨M, fun n hn => ?_⟩
    rw [← hf_mk n, dist_mk]
    have hbd : BddSeq.udist nonprincU (f n) z ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [← ulim_const nonprincU (2 * (1 / 2 : ℝ) ^ n)]
      refine ulim_le_of_eventually_le nonprincU (BddSeq.dist_tendsto nonprincU (f n) z)
        (by rw [ulim_const]; exact tendsto_const_nhds (x := 2 * (1 / 2 : ℝ) ^ n)) ?_
      filter_upwards [hS_mem n, nonprincU_eventually_ge n] with k hkn hnk
      exact htel k n (idx k) (hidx_ge n k hkn hnk) (hidx_mem k)
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    linarith
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop hsub

/-- Geodesic space structure on `Ultrapower X o` (AKP, Observation 4.9). -/
private instance geodesicSpace [GeodesicSpace X] : GeodesicSpace (Ultrapower X o) := by
  refine ⟨Quotient.ind₂ fun x y => ?_⟩
  let γk : ℕ → ℝ → X := fun k =>
    Classical.choose (GeodesicSpace.exists_geodesic (x.seq k) (y.seq k))
  have hγk : ∀ k, IsGeodesicBetween (γk k) (x.seq k) (y.seq k) :=
    fun k => Classical.choose_spec (GeodesicSpace.exists_geodesic (x.seq k) (y.seq k))
  obtain ⟨Cx, hCx⟩ := x.bdd
  obtain ⟨Cy, hCy⟩ := y.bdd
  let γ : ℝ → Ultrapower X o := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      mk ⟨fun k => γk k t, ⟨2 * Cx + Cy, fun k => by
        have h1 := dist_triangle (γk k t) (x.seq k) o
        have h2 := (hγk k).1.dist_eq t ht 0 zero_mem_unit
        rw [(hγk k).2.1, (hγk k).2.2, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
        have h3 := dist_triangle (x.seq k) o (y.seq k)
        rw [dist_comm o (y.seq k)] at h3
        have h4 : t * dist (x.seq k) (y.seq k) ≤ dist (x.seq k) (y.seq k) :=
          mul_le_of_le_one_left dist_nonneg ht.2
        linarith [hCx k, hCy k]⟩⟩
    else mk x
  have hγ0 : γ 0 = mk x := by
    simp only [γ, dite_eq_left zero_mem_unit]
    exact Quotient.sound (by
      change ulim nonprincU (fun k => dist (γk k 0) (x.seq k)) = 0
      simp only [(hγk _).2.1, dist_self]; exact ulim_const nonprincU 0)
  have hγ1 : γ 1 = mk y := by
    simp only [γ, dite_eq_left one_mem_unit]
    exact Quotient.sound (by
      change ulim nonprincU (fun k => dist (γk k 1) (y.seq k)) = 0
      simp only [(hγk _).2.2, dist_self]; exact ulim_const nonprincU 0)
  refine ⟨γ, ⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  simp only [γ, dite_eq_left hs, dite_eq_left ht, dist_mk]
  change ulim nonprincU (fun k => dist (γk k s) (γk k t)) =
    |t - s| * ulim nonprincU (fun k => dist (x.seq k) (y.seq k))
  have hfun : (fun k => dist (γk k s) (γk k t)) =
      fun k => |t - s| * dist (x.seq k) (y.seq k) := by
    ext k; have h := (hγk k).1.dist_eq s hs t ht
    rw [(hγk k).2.1, (hγk k).2.2] at h; exact h
  rw [hfun]
  exact ((BddSeq.dist_tendsto nonprincU x y).const_mul |t - s|).limUnder_eq

/-- `CBB(0)` passes to the metric ultrapower (AKP, Proposition 8.4), via `cbb0_iff_quadForm`. -/
private theorem cbb0 (hcbb : CBB0 X) : CBB0 (Ultrapower X o) := by
  rw [cbb0_iff_quadForm]
  have hq := cbb0_iff_quadForm.1 hcbb
  refine Quotient.ind fun m => Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c => ?_
  intro ta tb tc hta htb htc
  have hma := BddSeq.dist_tendsto nonprincU m a
  have hmb := BddSeq.dist_tendsto nonprincU m b
  have hmc := BddSeq.dist_tendsto nonprincU m c
  have hab := BddSeq.dist_tendsto nonprincU a b
  have hbc := BddSeq.dist_tendsto nonprincU b c
  have hca := BddSeq.dist_tendsto nonprincU c a
  have hlim : Tendsto (fun k =>
      ta ^ 2 * dist (m.seq k) (a.seq k) ^ 2 + tb ^ 2 * dist (m.seq k) (b.seq k) ^ 2 +
      tc ^ 2 * dist (m.seq k) (c.seq k) ^ 2 +
      ta * tb * (dist (m.seq k) (a.seq k) ^ 2 + dist (m.seq k) (b.seq k) ^ 2 -
        dist (a.seq k) (b.seq k) ^ 2) +
      tb * tc * (dist (m.seq k) (b.seq k) ^ 2 + dist (m.seq k) (c.seq k) ^ 2 -
        dist (b.seq k) (c.seq k) ^ 2) +
      tc * ta * (dist (m.seq k) (c.seq k) ^ 2 + dist (m.seq k) (a.seq k) ^ 2 -
        dist (c.seq k) (a.seq k) ^ 2))
      (nonprincU : Filter ℕ)
      (𝓝 (ta ^ 2 * BddSeq.udist nonprincU m a ^ 2 + tb ^ 2 * BddSeq.udist nonprincU m b ^ 2 +
        tc ^ 2 * BddSeq.udist nonprincU m c ^ 2 +
        ta * tb * (BddSeq.udist nonprincU m a ^ 2 + BddSeq.udist nonprincU m b ^ 2 -
          BddSeq.udist nonprincU a b ^ 2) +
        tb * tc * (BddSeq.udist nonprincU m b ^ 2 + BddSeq.udist nonprincU m c ^ 2 -
          BddSeq.udist nonprincU b c ^ 2) +
        tc * ta * (BddSeq.udist nonprincU m c ^ 2 + BddSeq.udist nonprincU m a ^ 2 -
          BddSeq.udist nonprincU c a ^ 2))) := by
    have p1 := (hma.pow 2).const_mul (ta ^ 2)
    have p2 := (hmb.pow 2).const_mul (tb ^ 2)
    have p3 := (hmc.pow 2).const_mul (tc ^ 2)
    have p4 := (((hma.pow 2).add (hmb.pow 2)).sub (hab.pow 2)).const_mul (ta * tb)
    have p5 := (((hmb.pow 2).add (hmc.pow 2)).sub (hbc.pow 2)).const_mul (tb * tc)
    have p6 := (((hmc.pow 2).add (hma.pow 2)).sub (hca.pow 2)).const_mul (tc * ta)
    exact ((((p1.add p2).add p3).add p4).add p5).add p6
  exact ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun k => hq (m.seq k) (a.seq k) (b.seq k) (c.seq k)
      ta tb tc hta htb htc)

end Ultrapower

/-! #### Closed-epigraph energy extension `Φ`, all-step attainment, and `EVI₀` flow -/

section UltrapowerEnergy

variable (P : CBB0ProblemWithFlow.{u})

/-- Weighted epigraph distance `δ(x, t) = inf_{w ∈ dom φ} ((L+1) d(x, w) + (φ(w) - φ(o) - t)⁺)`.
Using factor `L + 1` makes `δ(x, t) ≥ -L d(x, o) - t` immediate from the global slope bound. -/
private noncomputable def epiDist (x : P.X) (t : ℝ) : ℝ :=
  ⨅ w : dom P.φ, ((P.L + 1) * dist x w.1 + max ((P.φ w.1).toReal - (P.φ P.o).toReal - t) 0)

private lemma epiDist_bddBelow (x : P.X) (t : ℝ) :
    BddBelow (Set.range fun w : dom P.φ =>
      (P.L + 1) * dist x w.1 + max ((P.φ w.1).toReal - (P.φ P.o).toReal - t) 0) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; positivity [P.L_nonneg]⟩

private lemma epiDist_nonneg (x : P.X) (t : ℝ) : 0 ≤ epiDist P x t := by
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  exact le_ciInf fun _ => by positivity [P.L_nonneg]

private lemma epiDist_le (x : P.X) (t : ℝ) (w : P.X) (hw : w ∈ dom P.φ) :
    epiDist P x t ≤ (P.L + 1) * dist x w + max ((P.φ w).toReal - (P.φ P.o).toReal - t) 0 :=
  ciInf_le (epiDist_bddBelow P x t) ⟨w, hw⟩

private lemma epiDist_le_origin (x : P.X) (t : ℝ) :
    epiDist P x t ≤ (P.L + 1) * dist x P.o + max (-t) 0 := by
  have h := epiDist_le P x t P.o P.o_mem
  simpa using h

private lemma epiDist_lower (x : P.X) (t : ℝ) :
    -P.L * dist x P.o - t ≤ epiDist P x t := by
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  refine le_ciInf fun w => ?_
  have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin w.1
  rw [← coe_toReal_of_mem_dom P.properLSC.neverBot w.2, EReal.coe_le_coe_iff] at hlb
  have htri : dist P.o w.1 ≤ dist x P.o + dist x w.1 := by
    rw [dist_comm x P.o]; exact dist_triangle P.o x w.1
  have hL : 0 ≤ P.L := P.L_nonneg
  have hmax : (P.φ w.1).toReal - (P.φ P.o).toReal - t ≤
      max ((P.φ w.1).toReal - (P.φ P.o).toReal - t) 0 := le_max_left _ _
  have hL_eq : slopeR P.φ P.o = P.L := rfl
  rw [hL_eq] at hlb
  nlinarith [dist_nonneg (x := x) (y := w.1)]

private lemma epiDist_lip (x y : P.X) (s t : ℝ) :
    |epiDist P x s - epiDist P y t| ≤ (P.L + 1) * dist x y + |s - t| := by
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  have hone : ∀ a b : P.X, ∀ u v : ℝ,
      epiDist P a u ≤ epiDist P b v + (P.L + 1) * dist a b + |u - v| := by
    intro a b u v
    have hstep : ∀ w : dom P.φ,
        epiDist P a u ≤
          ((P.L + 1) * dist b w.1 + max ((P.φ w.1).toReal - (P.φ P.o).toReal - v) 0) +
            ((P.L + 1) * dist a b + |u - v|) := by
      intro w
      have h1 := epiDist_le P a u w.1 w.2
      have htri := dist_triangle a b w.1
      have hmax : max ((P.φ w.1).toReal - (P.φ P.o).toReal - u) 0 ≤
          max ((P.φ w.1).toReal - (P.φ P.o).toReal - v) 0 + |u - v| := by
        refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
        have hle := le_max_left ((P.φ w.1).toReal - (P.φ P.o).toReal - v) 0
        have habs : v - u ≤ |u - v| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith
      have hL1 : 0 ≤ P.L + 1 := by linarith [P.L_nonneg]
      nlinarith
    have hci : epiDist P a u - ((P.L + 1) * dist a b + |u - v|) ≤ epiDist P b v :=
      le_ciInf fun w => by linarith [hstep w]
    linarith
  rw [abs_le]
  constructor
  · have := hone y x t s; rw [dist_comm y x, abs_sub_comm t s] at this; linarith
  · linarith [hone x y s t]

private lemma epiDist_antitone (x : P.X) {s t : ℝ} (hst : s ≤ t) :
    epiDist P x t ≤ epiDist P x s := by
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  refine le_ciInf fun w => (epiDist_le P x t w.1 w.2).trans ?_
  have : max ((P.φ w.1).toReal - (P.φ P.o).toReal - t) 0 ≤
      max ((P.φ w.1).toReal - (P.φ P.o).toReal - s) 0 :=
    max_le_max_right 0 (by linarith)
  linarith

private lemma epiDist_seq_tendsto (y : BddSeq P.X P.o) (t : ℝ) :
    Tendsto (fun k => epiDist P (y.seq k) t) (nonprincU : Filter ℕ)
      (𝓝 (ulim nonprincU (fun k => epiDist P (y.seq k) t))) := by
  obtain ⟨C, hC⟩ := y.bdd
  exact ulim_tendsto_nonneg nonprincU (C := (P.L + 1) * C + max (-t) 0)
    (fun k => epiDist_nonneg P (y.seq k) t) fun k =>
    (epiDist_le_origin P (y.seq k) t).trans (by
      have hL1 : 0 ≤ P.L + 1 := by linarith [P.L_nonneg]
      nlinarith [hC k])

/-- Ultralimit epigraph distance `Δ(y, t)` on `Ultrapower P.X P.o × ℝ`. -/
private noncomputable def uEpiDist (y : Ultrapower P.X P.o) (t : ℝ) : ℝ :=
  Quotient.liftOn y (fun f => ulim nonprincU (fun k => epiDist P (f.seq k) t)) fun f g hfg => by
    have hdiff : |ulim nonprincU (fun k => epiDist P (f.seq k) t) -
        ulim nonprincU (fun k => epiDist P (g.seq k) t)| ≤
        (P.L + 1) * BddSeq.udist nonprincU f g := by
      have h1 := ((epiDist_seq_tendsto P f t).sub (epiDist_seq_tendsto P g t)).abs
      have h2 := (BddSeq.dist_tendsto nonprincU f g).const_mul (P.L + 1)
      refine le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => ?_)
      simpa using epiDist_lip P (f.seq k) (g.seq k) t t
    have hfg' : BddSeq.udist nonprincU f g = 0 := hfg
    rw [hfg', mul_zero] at hdiff
    exact sub_eq_zero.1 (abs_nonpos_iff.1 hdiff)

private lemma uEpiDist_mk (f : BddSeq P.X P.o) (t : ℝ) :
    uEpiDist P (Ultrapower.mk f) t = ulim nonprincU (fun k => epiDist P (f.seq k) t) := rfl

private lemma uEpiDist_nonneg (y : Ultrapower P.X P.o) (t : ℝ) : 0 ≤ uEpiDist P y t :=
  Quotient.inductionOn y fun f =>
    ge_of_tendsto (epiDist_seq_tendsto P f t)
      (Filter.Eventually.of_forall fun k => epiDist_nonneg P (f.seq k) t)

private lemma uEpiDist_lip (x y : Ultrapower P.X P.o) (s t : ℝ) :
    |uEpiDist P x s - uEpiDist P y t| ≤ (P.L + 1) * dist x y + |s - t| :=
  Quotient.inductionOn₂ x y fun f g => by
    have h1 := ((epiDist_seq_tendsto P f s).sub (epiDist_seq_tendsto P g t)).abs
    have h2 := ((BddSeq.dist_tendsto nonprincU f g).const_mul (P.L + 1)).add
      (tendsto_const_nhds (x := |s - t|))
    exact le_of_tendsto_of_tendsto h1 h2
      (Filter.Eventually.of_forall fun k => epiDist_lip P (f.seq k) (g.seq k) s t)

private lemma uEpiDist_antitone (y : Ultrapower P.X P.o) {s t : ℝ} (hst : s ≤ t) :
    uEpiDist P y t ≤ uEpiDist P y s :=
  Quotient.inductionOn y fun f =>
    le_of_tendsto_of_tendsto (epiDist_seq_tendsto P f t) (epiDist_seq_tendsto P f s)
      (Filter.Eventually.of_forall fun k => epiDist_antitone P (f.seq k) hst)

private lemma uEpiDist_lower (y : Ultrapower P.X P.o) (t : ℝ) :
    -P.L * dist y (Ultrapower.diag P.o) - t ≤ uEpiDist P y t :=
  Quotient.inductionOn y fun f => by
    have h1 := (((BddSeq.dist_tendsto nonprincU f ⟨fun _ => P.o, ⟨0, fun _ => by simp⟩⟩).const_mul
      (-P.L)).sub (tendsto_const_nhds (x := t)))
    exact le_of_tendsto_of_tendsto h1 (epiDist_seq_tendsto P f t)
      (Filter.Eventually.of_forall fun k => epiDist_lower P (f.seq k) t)

/-- Closed-epigraph extended energy `Φ : Ultrapower P.X P.o → EReal` (with `Φ(ι o) = 0`). -/
private noncomputable def uEnergy (y : Ultrapower P.X P.o) : EReal := by
  classical
  exact if ∃ t : ℝ, uEpiDist P y t = 0 then ((sInf {t : ℝ | uEpiDist P y t = 0} : ℝ) : EReal) else ⊤

private lemma uEnergy_neverBot : NeverBot (uEnergy P) := by
  intro y; unfold uEnergy; split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

private lemma uEnergy_mem_dom_iff (y : Ultrapower P.X P.o) :
    y ∈ dom (uEnergy P) ↔ ∃ t : ℝ, uEpiDist P y t = 0 := by
  change uEnergy P y < ⊤ ↔ _
  unfold uEnergy
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => EReal.coe_lt_top _⟩
  · simp [h]

private lemma uEnergy_fiber_bddBelow (y : Ultrapower P.X P.o) :
    BddBelow {t : ℝ | uEpiDist P y t = 0} :=
  ⟨-P.L * dist y (Ultrapower.diag P.o), fun t ht => by
    have h := uEpiDist_lower P y t; rw [ht] at h; linarith⟩

private lemma uEnergy_le_coe_iff (y : Ultrapower P.X P.o) (c : ℝ) :
    uEnergy P y ≤ (c : EReal) ↔ uEpiDist P y c = 0 := by
  constructor
  · intro hle
    have hdom : y ∈ dom (uEnergy P) := lt_of_le_of_lt hle (EReal.coe_lt_top c)
    have hex := (uEnergy_mem_dom_iff P y).1 hdom
    have hs_le : sInf {t : ℝ | uEpiDist P y t = 0} ≤ c := by
      unfold uEnergy at hle; rw [ite_eq_left hex, EReal.coe_le_coe_iff] at hle; exact hle
    -- Since `t ↦ uEpiDist P y t` is 1-Lipschitz, `uEpiDist P y (sInf) = 0`.
    have hzero : uEpiDist P y (sInf {t : ℝ | uEpiDist P y t = 0}) = 0 := by
      apply le_antisymm _ (uEpiDist_nonneg P y _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      obtain ⟨t, ht, htlt⟩ := Real.lt_sInf_add_pos hex hε
      have hlip := uEpiDist_lip P y y (sInf {t : ℝ | uEpiDist P y t = 0}) t
      rw [dist_self, mul_zero, zero_add, ht, sub_zero,
        abs_of_nonneg (uEpiDist_nonneg P y _)] at hlip
      have hle' : sInf {t : ℝ | uEpiDist P y t = 0} ≤ t :=
        csInf_le (uEnergy_fiber_bddBelow P y) ht
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle')] at hlip
      change t < sInf {t : ℝ | uEpiDist P y t = 0} + ε at htlt
      linarith
    exact le_antisymm ((uEpiDist_antitone P y hs_le).trans hzero.le) (uEpiDist_nonneg P y c)
  · intro hc
    have hex : ∃ t : ℝ, uEpiDist P y t = 0 := ⟨c, hc⟩
    unfold uEnergy; rw [ite_eq_left hex, EReal.coe_le_coe_iff]
    exact csInf_le (uEnergy_fiber_bddBelow P y) hc

private lemma uEpiDist_toReal_eq_zero {y : Ultrapower P.X P.o} (hy : y ∈ dom (uEnergy P)) :
    uEpiDist P y (uEnergy P y).toReal = 0 := by
  rw [← uEnergy_le_coe_iff, coe_toReal_of_mem_dom (uEnergy_neverBot P) hy]

private lemma uEnergy_lower (y : Ultrapower P.X P.o) :
    ((-P.L * dist y (Ultrapower.diag P.o) : ℝ) : EReal) ≤ uEnergy P y := by
  by_cases hy : y ∈ dom (uEnergy P)
  · rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hy, EReal.coe_le_coe_iff]
    have h1 := uEpiDist_lower P y (uEnergy P y).toReal
    rw [uEpiDist_toReal_eq_zero P hy] at h1
    linarith
  · have htop : uEnergy P y = ⊤ := eq_top_iff.2 (not_lt.1 hy)
    rw [htop]; exact le_top

private lemma uEnergy_lsc : LowerSemicontinuous (uEnergy P) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | bot =>
    have heq : uEnergy P ⁻¹' Iic (⊥ : EReal) = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le.2 (bot_lt_iff_ne_bot.2 (uEnergy_neverBot P y))
    rw [heq]; exact isClosed_empty
  | top =>
    have heq : uEnergy P ⁻¹' Iic (⊤ : EReal) = Set.univ := by ext y; simp
    rw [heq]; exact isClosed_univ
  | coe r =>
    have heq : uEnergy P ⁻¹' Iic (r : EReal) = {y | uEpiDist P y r = 0} := by
      ext y; exact uEnergy_le_coe_iff P y r
    rw [heq]
    have hcont : Continuous (fun y : Ultrapower P.X P.o => uEpiDist P y r) := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / (P.L + 1), div_pos hε (by linarith [P.L_nonneg]), fun y hy => ?_⟩
      rw [Real.dist_eq]
      have hlip := uEpiDist_lip P y x r r
      rw [sub_self, abs_zero, add_zero] at hlip
      have h1 := (lt_div_iff₀' (by linarith [P.L_nonneg] : 0 < P.L + 1)).1 hy
      linarith
    exact isClosed_eq hcont continuous_const

/-- Diagonal agreement `Φ(ι x) = φ(x) - φ(o)` for every `x : P.X` (including `⊤`). -/
private lemma uEnergy_diag (x : P.X) :
    uEnergy P (Ultrapower.diag x) =
      if P.φ x = ⊤ then ⊤ else (((P.φ x).toReal - (P.φ P.o).toReal : ℝ) : EReal) := by
  have hΔ : ∀ t : ℝ, uEpiDist P (Ultrapower.diag x) t = epiDist P x t := fun t => by
    change ulim nonprincU (fun _ => epiDist P x t) = epiDist P x t
    exact ulim_const nonprincU _
  by_cases hx : x ∈ dom P.φ
  · rw [ite_eq_right hx.ne]
    apply le_antisymm
    · rw [uEnergy_le_coe_iff, hΔ]
      exact le_antisymm
        ((epiDist_le P x ((P.φ x).toReal - (P.φ P.o).toReal) x hx).trans (by simp))
        (epiDist_nonneg P x _)
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      have hr0 : epiDist P x r = 0 := by rw [← hΔ, ← uEnergy_le_coe_iff]; exact hr1.le
      have hrlt : r < (P.φ x).toReal - (P.φ P.o).toReal := EReal.coe_lt_coe_iff.1 hr2
      set δ : ℝ := ((P.φ x).toReal - (P.φ P.o).toReal - r) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hlsc := P.properLSC.lsc x (((P.φ P.o).toReal + r + δ : ℝ) : EReal) (by
        show (((P.φ P.o).toReal + r + δ : ℝ) : EReal) < P.φ x
        rw [← coe_toReal_of_mem_dom P.properLSC.neverBot hx, EReal.coe_lt_coe_iff]
        dsimp only [δ]; linarith)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hlsc
      have hpos : 0 < min ((P.L + 1) * ε) δ := lt_min (mul_pos (by linarith [P.L_nonneg]) hε) hδ
      have hlt_inf : epiDist P x r < min ((P.L + 1) * ε) δ := by rw [hr0]; exact hpos
      have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
      obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt hlt_inf
      have hd : dist w.1 x < ε := by
        have h1 : (P.L + 1) * dist x w.1 < (P.L + 1) * ε := by
          have := le_max_right ((P.φ w.1).toReal - (P.φ P.o).toReal - r) 0
          linarith [min_le_left ((P.L + 1) * ε) δ]
        rw [dist_comm]; exact lt_of_mul_lt_mul_left h1 (by linarith [P.L_nonneg])
      have hφw : (((P.φ P.o).toReal + r + δ : ℝ) : EReal) < P.φ w.1 := hball hd
      rw [← coe_toReal_of_mem_dom P.properLSC.neverBot w.2, EReal.coe_lt_coe_iff] at hφw
      have h2 : (P.φ w.1).toReal - (P.φ P.o).toReal - r < δ := by
        have hnn : 0 ≤ (P.L + 1) * dist x w.1 := by positivity [P.L_nonneg]
        have := le_max_left ((P.φ w.1).toReal - (P.φ P.o).toReal - r) 0
        linarith [min_le_right ((P.L + 1) * ε) δ]
      linarith
  · have htop : P.φ x = ⊤ := eq_top_iff.2 (not_lt.1 hx)
    rw [ite_eq_left htop]
    by_contra hne
    have hdom : Ultrapower.diag x ∈ dom (uEnergy P) := lt_top_iff_ne_top.2 hne
    obtain ⟨r, hr⟩ := (uEnergy_mem_dom_iff P _).1 hdom
    rw [hΔ] at hr
    have hlsc := P.properLSC.lsc x (((P.φ P.o).toReal + r + 1 : ℝ) : EReal) (by
      show (((P.φ P.o).toReal + r + 1 : ℝ) : EReal) < P.φ x
      rw [htop]; exact EReal.coe_lt_top _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hlsc
    have hpos : 0 < min ((P.L + 1) * ε) 1 := lt_min (mul_pos (by linarith [P.L_nonneg]) hε) one_pos
    have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
    obtain ⟨w, hw⟩ := exists_lt_of_ciInf_lt (hr ▸ hpos : epiDist P x r < min ((P.L + 1) * ε) 1)
    have hd : dist w.1 x < ε := by
      have h1 : (P.L + 1) * dist x w.1 < (P.L + 1) * ε := by
        have := le_max_right ((P.φ w.1).toReal - (P.φ P.o).toReal - r) 0
        linarith [min_le_left ((P.L + 1) * ε) 1]
      rw [dist_comm]; exact lt_of_mul_lt_mul_left h1 (by linarith [P.L_nonneg])
    have hφw : (((P.φ P.o).toReal + r + 1 : ℝ) : EReal) < P.φ w.1 := hball hd
    rw [← coe_toReal_of_mem_dom P.properLSC.neverBot w.2, EReal.coe_lt_coe_iff] at hφw
    have h2 : (P.φ w.1).toReal - (P.φ P.o).toReal - r < 1 := by
      have hnn : 0 ≤ (P.L + 1) * dist x w.1 := by positivity [P.L_nonneg]
      have := le_max_left ((P.φ w.1).toReal - (P.φ P.o).toReal - r) 0
      linarith [min_le_right ((P.L + 1) * ε) 1]
    linarith

private lemma uEnergy_diag_origin : uEnergy P (Ultrapower.diag P.o) = (0 : ℝ) := by
  rw [uEnergy_diag, ite_eq_right P.o_mem.ne, sub_self]

private lemma uEnergy_slope_origin_le :
    metricSlope (uEnergy P) (Ultrapower.diag P.o) ≤ (P.L : EReal) := by
  have hdom : Ultrapower.diag P.o ∈ dom (uEnergy P) := by
    show uEnergy P (Ultrapower.diag P.o) < ⊤
    rw [uEnergy_diag_origin]; exact EReal.coe_lt_top 0
  rw [metricSlope, ite_eq_left hdom]
  refine max_le (EReal.coe_le_coe_iff.2 P.L_nonneg) ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hdpos : 0 < dist (Ultrapower.diag P.o) y :=
    dist_pos.2 (Ne.symm (Set.mem_compl_singleton_iff.1 hy))
  rw [slopeQuotient, ite_eq_right hdpos.ne', uEnergy_diag_origin]
  by_cases hyd : y ∈ dom (uEnergy P)
  · have hlb := uEnergy_lower P y
    rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hyd, EReal.coe_le_coe_iff] at hlb
    rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hyd, ← EReal.coe_sub,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      (EReal.coe_strictMono.monotone.map_max).symm, ← EReal.coe_div, EReal.coe_le_coe_iff,
      div_le_iff₀ hdpos]
    rw [dist_comm] at hlb
    exact max_le (by linarith) (mul_nonneg P.L_nonneg hdpos.le)
  · have htop : uEnergy P y = ⊤ := eq_top_iff.2 (not_lt.1 hyd)
    rw [htop]
    simp [P.L_nonneg]

/-- **Recovery representatives** for any `y ∈ dom (uEnergy P)`: a globally bounded sequence
`w` in `dom P.φ` with `⟦w⟧ = y` and `(φ(w_k) - φ(o)) →_𝓤 (uEnergy P y).toReal`. -/
private theorem exists_recovery {y : Ultrapower P.X P.o} (hy : y ∈ dom (uEnergy P)) :
    ∃ w : BddSeq P.X P.o, Ultrapower.mk w = y ∧
      (∀ k, w.seq k ∈ dom P.φ) ∧
      (∃ M : ℝ, ∀ k, |(P.φ (w.seq k)).toReal - (P.φ P.o).toReal| ≤ M) ∧
      Tendsto (fun k => (P.φ (w.seq k)).toReal - (P.φ P.o).toReal)
        (nonprincU : Filter ℕ) (𝓝 (uEnergy P y).toReal) := by
  refine Quotient.inductionOn y (fun f => ?_) hy
  intro hf
  set t : ℝ := (uEnergy P (Ultrapower.mk f)).toReal
  have hΔ0 : ulim nonprincU (fun k => epiDist P (f.seq k) t) = 0 := uEpiDist_toReal_eq_zero P hf
  have hΔ_tend : Tendsto (fun k => epiDist P (f.seq k) t) (nonprincU : Filter ℕ) (𝓝 0) := by
    rw [← hΔ0]; exact epiDist_seq_tendsto P f t
  -- For each `k`, choose `w_k ∈ dom P.φ` within `1 / (k + 1)` of `epiDist P (f.seq k) t`.
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  have hex : ∀ k : ℕ, ∃ w : dom P.φ,
      (P.L + 1) * dist (f.seq k) w.1 + max ((P.φ w.1).toReal - (P.φ P.o).toReal - t) 0 <
        epiDist P (f.seq k) t + 1 / ((k : ℝ) + 1) :=
    fun k => exists_lt_of_ciInf_lt
      (show epiDist P (f.seq k) t < epiDist P (f.seq k) t + 1 / ((k : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  let wk : ℕ → dom P.φ := fun k => Classical.choose (hex k)
  have hwk : ∀ k, (P.L + 1) * dist (f.seq k) (wk k).1 +
      max ((P.φ (wk k).1).toReal - (P.φ P.o).toReal - t) 0 <
        epiDist P (f.seq k) t + 1 / ((k : ℝ) + 1) :=
    fun k => Classical.choose_spec (hex k)
  obtain ⟨Cf, hCf⟩ := f.bdd
  have hCf0 : 0 ≤ Cf := dist_nonneg.trans (hCf 0)
  have hL1 : 0 < P.L + 1 := by linarith [P.L_nonneg]
  have hdist_le : ∀ k, dist (f.seq k) (wk k).1 ≤
      (epiDist P (f.seq k) t + 1 / ((k : ℝ) + 1)) / (P.L + 1) := fun k => by
    rw [le_div_iff₀' hL1]
    linarith [hwk k, le_max_right ((P.φ (wk k).1).toReal - (P.φ P.o).toReal - t) 0]
  have hinv_le1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hepi_le : ∀ k, epiDist P (f.seq k) t ≤ (P.L + 1) * Cf + |t| := fun k => by
    have h1 := epiDist_le_origin P (f.seq k) t
    have h2 : max (-t) 0 ≤ |t| := max_le (neg_le_abs t) (abs_nonneg t)
    nlinarith [hCf k, hL1]
  have hwk_bdd : ∃ Cw : ℝ, ∀ k, dist (wk k).1 P.o ≤ Cw := by
    refine ⟨Cf + ((P.L + 1) * Cf + |t| + 1) / (P.L + 1), fun k => ?_⟩
    have htri := dist_triangle (wk k).1 (f.seq k) P.o
    rw [dist_comm (wk k).1 (f.seq k)] at htri
    have h1 := (hdist_le k).trans (div_le_div_of_nonneg_right
      (add_le_add (hepi_le k) (hinv_le1 k)) hL1.le)
    linarith [hCf k]
  let w : BddSeq P.X P.o := ⟨fun k => (wk k).1, hwk_bdd⟩
  have hinv_zero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) (nonprincU : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.mono_left (nonprincU_le_cofinite.trans ?_)
    rw [Filter.le_def]
    intro s hs
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hs
    rw [Filter.mem_cofinite]
    exact (Set.finite_lt_nat N).subset fun k hk => not_le.1 fun h => hk (hN k h)
  have hfw_zero : Tendsto (fun k => dist (f.seq k) (w.seq k)) (nonprincU : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) hdist_le ?_
    simpa using (hΔ_tend.add hinv_zero).div_const (P.L + 1)
  have hw_eq : Ultrapower.mk w = Ultrapower.mk f :=
    Quotient.sound (by
      change ulim nonprincU (fun k => dist (w.seq k) (f.seq k)) = 0
      simp only [dist_comm]
      exact hfw_zero.limUnder_eq)
  -- Global bound on `g k := (P.φ (w.seq k)).toReal - (P.φ P.o).toReal`.
  obtain ⟨Cw, hCw⟩ := hwk_bdd
  have hCw0 : 0 ≤ Cw := dist_nonneg.trans (hCw 0)
  let g : ℕ → ℝ := fun k => (P.φ (w.seq k)).toReal - (P.φ P.o).toReal
  have hg_bdd : ∃ M : ℝ, ∀ k, |g k| ≤ M := by
    refine ⟨max (P.L * Cw) (|t| + (P.L + 1) * Cf + |t| + 1), fun k => ?_⟩
    rw [abs_le]
    constructor
    · have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin
        (wk k).1
      rw [← coe_toReal_of_mem_dom P.properLSC.neverBot (wk k).2, EReal.coe_le_coe_iff] at hlb
      have hL_eq : slopeR P.φ P.o = P.L := rfl
      rw [hL_eq] at hlb
      have h1 : -P.L * Cw ≤ g k := by
        dsimp only [g, w]; rw [dist_comm] at hlb; nlinarith [hCw k, P.L_nonneg]
      linarith [le_max_left (P.L * Cw) (|t| + (P.L + 1) * Cf + |t| + 1)]
    · have h1 : g k - t < epiDist P (f.seq k) t + 1 / ((k : ℝ) + 1) := by
        have hnn : 0 ≤ (P.L + 1) * dist (f.seq k) (wk k).1 := by positivity [P.L_nonneg]
        have := le_max_left (g k - t) 0
        dsimp only [g, w] at *; linarith [hwk k]
      have h2 := le_max_right (P.L * Cw) (|t| + (P.L + 1) * Cf + |t| + 1)
      have h3 := le_abs_self t
      linarith [hepi_le k, hinv_le1 k]
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_tend : Tendsto g (nonprincU : Filter ℕ) (𝓝 (ulim nonprincU g)) :=
    ulim_tendsto_abs nonprincU hM
  set s : ℝ := ulim nonprincU g
  -- Show `s ≤ t` from `max (g k - t) 0 → 0`, and `t ≤ s` from `Δ(y, s) = 0`.
  have hs_le_t : s ≤ t := by
    have hmax_zero : Tendsto (fun k => max (g k - t) 0) (nonprincU : Filter ℕ) (𝓝 0) := by
      refine squeeze_zero (fun _ => le_max_right _ _) (fun k => ?_)
        (by simpa [one_div] using hΔ_tend.add hinv_zero)
      have hnn : 0 ≤ (P.L + 1) * dist (f.seq k) (wk k).1 := by positivity [P.L_nonneg]
      have h1 := hwk k
      rw [one_div] at h1
      dsimp only [g, w]; linarith
    have hlim : Tendsto (fun k => max (g k - t) 0) (nonprincU : Filter ℕ) (𝓝 (max (s - t) 0)) :=
      (hg_tend.sub (tendsto_const_nhds (x := t))).max (tendsto_const_nhds (x := (0 : ℝ)))
    have h0 : max (s - t) 0 = 0 := tendsto_nhds_unique hlim hmax_zero
    linarith [le_max_left (s - t) 0]
  have ht_le_s : t ≤ s := by
    have hΔs : uEpiDist P (Ultrapower.mk f) s = 0 := by
      rw [← hw_eq, uEpiDist_mk]
      have hle : ∀ k, epiDist P (w.seq k) s ≤ max (g k - s) 0 := fun k => by
        have h := epiDist_le P (w.seq k) s (w.seq k) (wk k).2
        simpa [g, w] using h
      have hzero : Tendsto (fun k => max (g k - s) 0) (nonprincU : Filter ℕ) (𝓝 0) := by
        simpa using (hg_tend.sub (tendsto_const_nhds (x := s))).max
          (tendsto_const_nhds (x := (0 : ℝ)))
      exact (squeeze_zero (fun k => epiDist_nonneg P (w.seq k) s) hle hzero).limUnder_eq
    have h1 := (uEnergy_le_coe_iff P (Ultrapower.mk f) s).2 hΔs
    rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hf, EReal.coe_le_coe_iff] at h1
    exact h1
  have hst : s = t := le_antisymm hs_le_t ht_le_s
  refine ⟨w, hw_eq, fun k => (wk k).2, ⟨M, hM⟩, ?_⟩
  simpa only [g, hst] using hg_tend

/-- `MSConvex (uEnergy P) 0` on `Ultrapower P.X P.o` via pointwise convexity geodesics. -/
private theorem uEnergy_msConvex : MSConvex (uEnergy P) 0 := by
  intro x hx y hy
  obtain ⟨wx, hwx_eq, hwx_dom, ⟨Mx, hMx⟩, hwx_tend⟩ := exists_recovery P hx
  obtain ⟨wy, hwy_eq, hwy_dom, ⟨My, hMy⟩, hwy_tend⟩ := exists_recovery P hy
  let γk : ℕ → ℝ → P.X := fun k =>
    Classical.choose (P.convex (wx.seq k) (hwx_dom k) (wy.seq k) (hwy_dom k))
  have hγk : ∀ k, IsGeodesicBetween (γk k) (wx.seq k) (wy.seq k) ∧
      EndpointInequality P.φ 0 (γk k) :=
    fun k => Classical.choose_spec (P.convex (wx.seq k) (hwx_dom k) (wy.seq k) (hwy_dom k))
  obtain ⟨Cx, hCx⟩ := wx.bdd
  obtain ⟨Cy, hCy⟩ := wy.bdd
  let γ : ℝ → Ultrapower P.X P.o := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then
      Ultrapower.mk ⟨fun k => γk k s, ⟨2 * Cx + Cy, fun k => by
        have h1 := dist_triangle (γk k s) (wx.seq k) P.o
        have h2 := (hγk k).1.1.dist_eq s hs 0 zero_mem_unit
        rw [(hγk k).1.2.1, (hγk k).1.2.2, zero_sub, abs_neg, abs_of_nonneg hs.1] at h2
        have h3 := dist_triangle (wx.seq k) P.o (wy.seq k)
        rw [dist_comm P.o (wy.seq k)] at h3
        have h4 : s * dist (wx.seq k) (wy.seq k) ≤ dist (wx.seq k) (wy.seq k) :=
          mul_le_of_le_one_left dist_nonneg hs.2
        linarith [hCx k, hCy k]⟩⟩
    else x
  have hγ0 : γ 0 = x := by
    simp only [γ, dite_eq_left zero_mem_unit, ← hwx_eq]
    exact Quotient.sound (by
      change ulim nonprincU (fun k => dist (γk k 0) (wx.seq k)) = 0
      simp only [(hγk _).1.2.1, dist_self]; exact ulim_const nonprincU 0)
  have hγ1 : γ 1 = y := by
    simp only [γ, dite_eq_left one_mem_unit, ← hwy_eq]
    exact Quotient.sound (by
      change ulim nonprincU (fun k => dist (γk k 1) (wy.seq k)) = 0
      simp only [(hγk _).1.2.2, dist_self]; exact ulim_const nonprincU 0)
  refine ⟨γ, ⟨⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩, fun _ _ s hs => ?_⟩
  · rw [hγ0, hγ1, ← hwx_eq, ← hwy_eq]
    simp only [γ, dite_eq_left hs, dite_eq_left ht, Ultrapower.dist_mk]
    change ulim nonprincU (fun k => dist (γk k s) (γk k t)) =
      |t - s| * ulim nonprincU (fun k => dist (wx.seq k) (wy.seq k))
    have hfun : (fun k => dist (γk k s) (γk k t)) =
        fun k => |t - s| * dist (wx.seq k) (wy.seq k) := by
      ext k; have h := (hγk k).1.1.dist_eq s hs t ht
      rw [(hγk k).1.2.1, (hγk k).1.2.2] at h; exact h
    rw [hfun]
    exact ((BddSeq.dist_tendsto nonprincU wx wy).const_mul |t - s|).limUnder_eq
  · rw [hγ0, hγ1]
    simp only [zero_div, zero_mul, sub_zero]
    rw [uEnergy_le_coe_iff]
    simp only [γ, dite_eq_left hs, uEpiDist_mk]
    set rhs : ℝ := (1 - s) * (uEnergy P x).toReal + s * (uEnergy P y).toReal
    have hle : ∀ k, epiDist P (γk k s) rhs ≤
        max ((1 - s) * ((P.φ (wx.seq k)).toReal - (P.φ P.o).toReal) +
          s * ((P.φ (wy.seq k)).toReal - (P.φ P.o).toReal) - rhs) 0 := by
      intro k
      have h0d : γk k 0 ∈ dom P.φ := by rw [(hγk k).1.2.1]; exact hwx_dom k
      have h1d : γk k 1 ∈ dom P.φ := by rw [(hγk k).1.2.2]; exact hwy_dom k
      have hmem : γk k s ∈ dom P.φ := endpointInequality_mem_dom (hγk k).2 h0d h1d hs
      have hcv := endpointInequality_toReal_le (hγk k).2 P.properLSC.neverBot h0d h1d hs
      rw [(hγk k).1.2.1, (hγk k).1.2.2] at hcv
      simp only [zero_div, zero_mul, sub_zero] at hcv
      have h1 := epiDist_le P (γk k s) rhs (γk k s) hmem
      simp only [dist_self, mul_zero, zero_add] at h1
      exact h1.trans (max_le_max_right 0 (by linarith))
    have hzero : Tendsto (fun k =>
        max ((1 - s) * ((P.φ (wx.seq k)).toReal - (P.φ P.o).toReal) +
          s * ((P.φ (wy.seq k)).toReal - (P.φ P.o).toReal) - rhs) 0)
        (nonprincU : Filter ℕ) (𝓝 0) := by
      have ht := ((hwx_tend.const_mul (1 - s)).add (hwy_tend.const_mul s)).sub
        (tendsto_const_nhds (x := rhs))
      simpa [rhs] using ht.max (tendsto_const_nhds (x := (0 : ℝ)))
    exact (squeeze_zero (fun k => epiDist_nonneg P (γk k s) rhs) hle hzero).limUnder_eq

/-- **All-step proximal attainment** on `Ultrapower P.X P.o`: for every `s > 0` and every `z`,
there is an exact minimizing movement step `w` from `z` at step size `s`. -/
private theorem uEnergy_exists_mmStep {s : ℝ} (hs : 0 < s) (z : Ultrapower P.X P.o) :
    ∃ w : Ultrapower P.X P.o, IsMMStep (uEnergy P) s z w := by
  refine Quotient.inductionOn z fun f => ?_
  obtain ⟨Cf, hCf⟩ := f.bdd
  have hCf0 : 0 ≤ Cf := dist_nonneg.trans (hCf 0)
  have : Nonempty (dom P.φ) := ⟨⟨P.o, P.o_mem⟩⟩
  let obj : ℕ → dom P.φ → ℝ := fun k w =>
    ((P.φ w.1).toReal - (P.φ P.o).toReal) + dist (f.seq k) w.1 ^ 2 / (2 * s)
  -- Uniform quadratic lower bound on `obj k w`.
  have hobj_lb : ∀ k (w : dom P.φ),
      -P.L * Cf - P.L ^ 2 * s + dist (f.seq k) w.1 ^ 2 / (4 * s) ≤ obj k w := by
    intro k w
    have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin w.1
    rw [← coe_toReal_of_mem_dom P.properLSC.neverBot w.2, EReal.coe_le_coe_iff] at hlb
    have hL_eq : slopeR P.φ P.o = P.L := rfl
    rw [hL_eq] at hlb
    have htri : dist P.o w.1 ≤ dist (f.seq k) P.o + dist (f.seq k) w.1 := by
      rw [dist_comm (f.seq k) P.o]; exact dist_triangle P.o (f.seq k) w.1
    have hyoung : P.L * dist (f.seq k) w.1 ≤
        dist (f.seq k) w.1 ^ 2 / (4 * s) + P.L ^ 2 * s := by
      have hsq : 0 ≤ (dist (f.seq k) w.1 - 2 * P.L * s) ^ 2 / (4 * s) := by positivity
      have e : (dist (f.seq k) w.1 - 2 * P.L * s) ^ 2 / (4 * s) =
          dist (f.seq k) w.1 ^ 2 / (4 * s) + P.L ^ 2 * s - P.L * dist (f.seq k) w.1 := by
        field_simp; ring
      linarith
    have hsplit : dist (f.seq k) w.1 ^ 2 / (2 * s) =
        dist (f.seq k) w.1 ^ 2 / (4 * s) + dist (f.seq k) w.1 ^ 2 / (4 * s) := by
      field_simp; ring
    dsimp only [obj]
    nlinarith [hCf k, P.L_nonneg, htri, hyoung, hsplit]
  have hbdd : ∀ k, BddBelow (Set.range (obj k)) := fun k =>
    ⟨-P.L * Cf - P.L ^ 2 * s, by
      rintro _ ⟨w, rfl⟩
      have h1 := hobj_lb k w
      have h2 : 0 ≤ dist (f.seq k) w.1 ^ 2 / (4 * s) := by positivity
      linarith⟩
  let m : ℕ → ℝ := fun k => ⨅ w : dom P.φ, obj k w
  have hm_lb : ∀ k, -P.L * Cf - P.L ^ 2 * s ≤ m k := fun k =>
    le_ciInf fun w => by
      have h1 := hobj_lb k w
      have h2 : 0 ≤ dist (f.seq k) w.1 ^ 2 / (4 * s) := by positivity
      linarith
  have hm_ub : ∀ k, m k ≤ Cf ^ 2 / (2 * s) := fun k => by
    have h1 := ciInf_le (hbdd k) ⟨P.o, P.o_mem⟩
    have h2 : obj k ⟨P.o, P.o_mem⟩ = dist (f.seq k) P.o ^ 2 / (2 * s) := by simp [obj]
    have h3 : dist (f.seq k) P.o ^ 2 ≤ Cf ^ 2 := pow_le_pow_left₀ dist_nonneg (hCf k) 2
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right h3 (by positivity)))
  have hm_tend : Tendsto m (nonprincU : Filter ℕ) (𝓝 (ulim nonprincU m)) :=
    ulim_tendsto_Icc nonprincU fun k => ⟨hm_lb k, hm_ub k⟩
  -- Pick `wk k ∈ dom P.φ` within `1 / (k + 1)` of `m k`.
  have hex : ∀ k : ℕ, ∃ w : dom P.φ, obj k w < m k + 1 / ((k : ℝ) + 1) :=
    fun k => exists_lt_of_ciInf_lt (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  let wk : ℕ → dom P.φ := fun k => Classical.choose (hex k)
  have hwk : ∀ k, obj k (wk k) < m k + 1 / ((k : ℝ) + 1) :=
    fun k => Classical.choose_spec (hex k)
  -- Uniform bound on `dist (f.seq k) (wk k).1` and hence on `dist (wk k).1 P.o`.
  have hinv_le1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  set Rsq : ℝ := 4 * s * (Cf ^ 2 / (2 * s) + 1 + P.L * Cf + P.L ^ 2 * s)
  have hRsq : 0 ≤ Rsq := by dsimp only [Rsq]; positivity [P.L_nonneg]
  have hd_sq_le : ∀ k, dist (f.seq k) (wk k).1 ^ 2 ≤ Rsq := fun k => by
    have h1 := hobj_lb k (wk k)
    have h2 := hwk k
    have h3 := hm_ub k
    have h4 := hinv_le1 k
    have hdiv : dist (f.seq k) (wk k).1 ^ 2 / (4 * s) ≤
        Cf ^ 2 / (2 * s) + 1 + P.L * Cf + P.L ^ 2 * s := by linarith
    exact (div_le_iff₀ (by positivity : 0 < 4 * s)).1 hdiv |>.trans_eq (by dsimp only [Rsq]; ring)
  have hd_le : ∀ k, dist (f.seq k) (wk k).1 ≤ Real.sqrt Rsq := fun k =>
    (pow_le_pow_iff_left₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1
      ((hd_sq_le k).trans_eq (Real.sq_sqrt hRsq).symm)
  let w : BddSeq P.X P.o :=
    ⟨fun k => (wk k).1, ⟨Cf + Real.sqrt Rsq, fun k => by
      have htri := dist_triangle (wk k).1 (f.seq k) P.o
      rw [dist_comm (wk k).1 (f.seq k)] at htri
      linarith [hCf k, hd_le k]⟩⟩
  -- Uniform bound on `g k := (P.φ (wk k).1).toReal - (P.φ P.o).toReal`.
  let g : ℕ → ℝ := fun k => (P.φ (wk k).1).toReal - (P.φ P.o).toReal
  have hg_bdd : ∃ M : ℝ, ∀ k, |g k| ≤ M := by
    refine ⟨max (P.L * (Cf + Real.sqrt Rsq)) (Cf ^ 2 / (2 * s) + 1), fun k => ?_⟩
    rw [abs_le]
    constructor
    · have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin
        (wk k).1
      rw [← coe_toReal_of_mem_dom P.properLSC.neverBot (wk k).2, EReal.coe_le_coe_iff] at hlb
      have hL_eq : slopeR P.φ P.o = P.L := rfl
      rw [hL_eq] at hlb
      have htri := dist_triangle (wk k).1 (f.seq k) P.o
      rw [dist_comm (wk k).1 (f.seq k)] at htri
      rw [dist_comm P.o (wk k).1] at hlb
      have h1 : -P.L * (Cf + Real.sqrt Rsq) ≤ g k := by
        dsimp only [g]; nlinarith [hCf k, hd_le k, P.L_nonneg]
      linarith [le_max_left (P.L * (Cf + Real.sqrt Rsq)) (Cf ^ 2 / (2 * s) + 1)]
    · have h1 : g k < Cf ^ 2 / (2 * s) + 1 := by
        have hnn : 0 ≤ dist (f.seq k) (wk k).1 ^ 2 / (2 * s) := by positivity
        dsimp only [g, obj] at *; linarith [hwk k, hm_ub k, hinv_le1 k]
      linarith [le_max_right (P.L * (Cf + Real.sqrt Rsq)) (Cf ^ 2 / (2 * s) + 1)]
  obtain ⟨M, hM⟩ := hg_bdd
  have hg_tend : Tendsto g (nonprincU : Filter ℕ) (𝓝 (ulim nonprincU g)) :=
    ulim_tendsto_abs nonprincU hM
  -- Show `uEnergy P (mk w) ≤ ulim nonprincU g`.
  have hΦw : uEnergy P (Ultrapower.mk w) ≤ (ulim nonprincU g : EReal) := by
    rw [uEnergy_le_coe_iff, uEpiDist_mk]
    have hle : ∀ k, epiDist P (w.seq k) (ulim nonprincU g) ≤ max (g k - ulim nonprincU g) 0 :=
      fun k => by
        have h := epiDist_le P (w.seq k) (ulim nonprincU g) (w.seq k) (wk k).2
        simpa [g, w] using h
    have hzero : Tendsto (fun k => max (g k - ulim nonprincU g) 0)
        (nonprincU : Filter ℕ) (𝓝 0) := by
      simpa using (hg_tend.sub (tendsto_const_nhds (x := ulim nonprincU g))).max
        (tendsto_const_nhds (x := (0 : ℝ)))
    exact (squeeze_zero (fun k => epiDist_nonneg P (w.seq k) _) hle hzero).limUnder_eq
  -- Show `ulim g + d(mk f, mk w)² / (2s) ≤ ulim m`.
  have hinv_zero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) (nonprincU : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.mono_left (nonprincU_le_cofinite.trans ?_)
    rw [Filter.le_def]; intro A hA
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hA
    rw [Filter.mem_cofinite]
    exact (Set.finite_lt_nat N).subset fun k hk => not_le.1 fun h => hk (hN k h)
  have hval_le : ulim nonprincU g + dist (Ultrapower.mk f) (Ultrapower.mk w) ^ 2 / (2 * s) ≤
      ulim nonprincU m := by
    have hlhs : Tendsto (fun k => g k + dist (f.seq k) (w.seq k) ^ 2 / (2 * s))
        (nonprincU : Filter ℕ)
        (𝓝 (ulim nonprincU g + BddSeq.udist nonprincU f w ^ 2 / (2 * s))) :=
      hg_tend.add (((BddSeq.dist_tendsto nonprincU f w).pow 2).div_const (2 * s))
    have hrhs : Tendsto (fun k => m k + 1 / ((k : ℝ) + 1)) (nonprincU : Filter ℕ)
        (𝓝 (ulim nonprincU m)) := by
      simpa using hm_tend.add hinv_zero
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun k => (hwk k).le)
  -- Compare against every competitor `v` using recovery representatives.
  refine ⟨Ultrapower.mk w, fun v => ?_⟩
  by_cases hv : v ∈ dom (uEnergy P)
  · obtain ⟨wv, hwv_eq, hwv_dom, _, hwv_tend⟩ := exists_recovery P hv
    have hm_le_v : ulim nonprincU m ≤
        (uEnergy P v).toReal + dist (Ultrapower.mk f) v ^ 2 / (2 * s) := by
      rw [← hwv_eq, Ultrapower.dist_mk]
      have hrhs : Tendsto (fun k => ((P.φ (wv.seq k)).toReal - (P.φ P.o).toReal) +
          dist (f.seq k) (wv.seq k) ^ 2 / (2 * s)) (nonprincU : Filter ℕ)
          (𝓝 ((uEnergy P (Ultrapower.mk wv)).toReal + BddSeq.udist nonprincU f wv ^ 2 / (2 * s))) :=
        (hwv_eq ▸ hwv_tend).add (((BddSeq.dist_tendsto nonprincU f wv).pow 2).div_const (2 * s))
      exact le_of_tendsto_of_tendsto hm_tend hrhs
        (Filter.Eventually.of_forall fun k => ciInf_le (hbdd k) ⟨wv.seq k, hwv_dom k⟩)
    unfold mmFunctional
    refine le_trans (add_le_add hΦw le_rfl) ?_
    rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hv, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith
  · have htop : uEnergy P v = ⊤ := eq_top_iff.2 (not_lt.1 hv)
    unfold mmFunctional; rw [htop, EReal.top_add_coe]; exact le_top

/-- Original exact minimizing steps are preserved by the diagonal embedding `ι`. -/
private theorem uEnergy_isMMStep_diag {s : ℝ} (hs : 0 < s) {x x' : P.X}
    (hx : x ∈ dom P.φ) (hstep : IsMMStep P.φ s x x') :
    IsMMStep (uEnergy P) s (Ultrapower.diag x) (Ultrapower.diag x') := by
  have hx' : x' ∈ dom P.φ := hstep.mem_dom hs hx
  intro v
  by_cases hv : v ∈ dom (uEnergy P)
  · obtain ⟨wv, hwv_eq, hwv_dom, _, hwv_tend⟩ := exists_recovery P hv
    have hconst : ∀ k, ((P.φ x').toReal - (P.φ P.o).toReal) + dist x x' ^ 2 / (2 * s) ≤
        ((P.φ (wv.seq k)).toReal - (P.φ P.o).toReal) +
          dist x (wv.seq k) ^ 2 / (2 * s) := fun k => by
      linarith [hstep.toReal_le P.properLSC.neverBot hx' (hwv_dom k)]
    have hrhs : Tendsto (fun k => ((P.φ (wv.seq k)).toReal - (P.φ P.o).toReal) +
        dist x (wv.seq k) ^ 2 / (2 * s)) (nonprincU : Filter ℕ)
        (𝓝 ((uEnergy P v).toReal + dist (Ultrapower.diag x) v ^ 2 / (2 * s))) := by
      have hd : Tendsto (fun k => dist x (wv.seq k)) (nonprincU : Filter ℕ)
          (𝓝 (dist (Ultrapower.diag x) v)) := by
        rw [← hwv_eq]
        exact BddSeq.dist_tendsto nonprincU ⟨fun _ => x, ⟨dist x P.o, fun _ => le_rfl⟩⟩ wv
      exact hwv_tend.add ((hd.pow 2).div_const (2 * s))
    have hlim : ((P.φ x').toReal - (P.φ P.o).toReal) + dist x x' ^ 2 / (2 * s) ≤
        (uEnergy P v).toReal + dist (Ultrapower.diag x) v ^ 2 / (2 * s) :=
      ge_of_tendsto hrhs (Filter.Eventually.of_forall hconst)
    unfold mmFunctional
    rw [uEnergy_diag P x', ite_eq_right hx'.ne, Ultrapower.dist_diag,
      ← coe_toReal_of_mem_dom (uEnergy_neverBot P) hv, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hlim
  · have htop : uEnergy P v = ⊤ := eq_top_iff.2 (not_lt.1 hv)
    unfold mmFunctional; rw [htop, EReal.top_add_coe]; exact le_top

/-- Antitone Riemann-sum inequality: if `f k` and `g` are antitone on `[s, t]`, `f k` are
uniformly bounded, and `g r ≤ ulim 𝓤 (fun k => f k r)` for all `r ∈ [s, t]`, then
`∫ r in s..t, g r ≤ ulim 𝓤 (fun k => ∫ r in s..t, f k r)`. -/
private lemma antitone_integral_le_ulim (𝓤 : Ultrafilter ℕ) {s t : ℝ} (hst : s < t)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A B : ℝ}
    (hf_anti : ∀ k, AntitoneOn (f k) (Icc s t))
    (hf_bdd : ∀ k, ∀ r ∈ Icc s t, f k r ∈ Icc A B)
    (hg_anti : AntitoneOn g (Icc s t))
    (hpt : ∀ r ∈ Icc s t, g r ≤ ulim 𝓤 (fun k => f k r)) :
    (∫ r in s..t, g r) ≤ ulim 𝓤 (fun k => ∫ r in s..t, f k r) := by
  have hst_le : s ≤ t := hst.le
  have hIcc_eq : uIcc s t = Icc s t := uIcc_of_le hst_le
  have hg_int : IntervalIntegrable g volume s t :=
    (hIcc_eq.symm ▸ hg_anti).intervalIntegrable
  have hf_int : ∀ k, IntervalIntegrable (f k) volume s t := fun k =>
    (hIcc_eq.symm ▸ hf_anti k).intervalIntegrable
  have hint_bdd : ∀ k, (∫ r in s..t, f k r) ∈ Icc (A * (t - s)) (B * (t - s)) := fun k => by
    constructor
    · have h1 := intervalIntegral.integral_mono_on hst_le intervalIntegrable_const (hf_int k)
        fun r hr => (hf_bdd k r hr).1
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1; exact h1
    · have h1 := intervalIntegral.integral_mono_on hst_le (hf_int k) intervalIntegrable_const
        fun r hr => (hf_bdd k r hr).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1; exact h1
  have hint_tend : Tendsto (fun k => ∫ r in s..t, f k r) (𝓤 : Filter ℕ)
      (𝓝 (ulim 𝓤 (fun k => ∫ r in s..t, f k r))) := ulim_tendsto_Icc 𝓤 hint_bdd
  -- For any `m ≥ 1`, compare via an `m`-cell uniform partition of `[s, t]`.
  have hpart : ∀ m : ℕ, 1 ≤ m →
      (∫ r in s..t, g r) ≤
        ulim 𝓤 (fun k => ∫ r in s..t, f k r) + (t - s) / (m : ℝ) * (g s - g t) := by
    intro m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    set h : ℝ := (t - s) / (m : ℝ)
    have hhpos : 0 < h := div_pos (sub_pos.2 hst) hmpos
    let node : ℕ → ℝ := fun j => s + (j : ℝ) * h
    have hnode_mem : ∀ j ≤ m, node j ∈ Icc s t := fun j hj => by
      refine ⟨by dsimp only [node]; nlinarith [Nat.cast_nonneg (α := ℝ) j, hhpos], ?_⟩
      have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      have h1 : (j : ℝ) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right hjm hhpos.le
      have h2 : (m : ℝ) * h = t - s := mul_div_cancel₀ _ hmpos.ne'
      dsimp only [node]; linarith
    have hnode0 : node 0 = s := by simp [node]
    have hnodem : node m = t := by
      dsimp only [node, h]; rw [mul_div_cancel₀ _ hmpos.ne']; ring
    -- Split integral of any integrable function over `[s, t]` into the `m` cells.
    have hsplit : ∀ ψ : ℝ → ℝ, IntervalIntegrable ψ volume s t →
        (∫ r in s..t, ψ r) = ∑ j ∈ Finset.range m, ∫ r in node j..node (j + 1), ψ r := by
      intro ψ hψ
      have hrec : ∀ k ≤ m,
          (∫ r in s..node k, ψ r) = ∑ j ∈ Finset.range k, ∫ r in node j..node (j + 1), ψ r := by
        intro k hk
        induction k with
        | zero => simp [hnode0]
        | succ q ih =>
          rw [Finset.sum_range_succ, ← ih (by omega)]
          have hi1 : IntervalIntegrable ψ volume s (node q) :=
            hψ.mono_set (uIcc_subset_uIcc left_mem_uIcc
              (hIcc_eq.symm ▸ hnode_mem q (by omega)))
          have hi2 : IntervalIntegrable ψ volume (node q) (node (q + 1)) :=
            hψ.mono_set (uIcc_subset_uIcc
              (hIcc_eq.symm ▸ hnode_mem q (by omega))
              (hIcc_eq.symm ▸ hnode_mem (q + 1) hk))
          exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      rw [← hnodem]; exact hrec m le_rfl
    -- Upper Riemann sum for `g`.
    have hg_upper : (∫ r in s..t, g r) ≤ ∑ j ∈ Finset.range m, h * g (node j) := by
      rw [hsplit g hg_int]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have hle : node j ≤ node (j + 1) := by dsimp only [node]; push_cast; linarith
      have hi : IntervalIntegrable g volume (node j) (node (j + 1)) :=
        hg_int.mono_set (uIcc_subset_uIcc
          (hIcc_eq.symm ▸ hnode_mem j hjm.le) (hIcc_eq.symm ▸ hnode_mem (j + 1) hjm))
      have h1 := intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
        fun r hr => hg_anti (hnode_mem j hjm.le)
          ⟨(hnode_mem j hjm.le).1.trans hr.1, hr.2.trans (hnode_mem (j + 1) hjm).2⟩ hr.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hdiff : node (j + 1) - node j = h := by dsimp only [node]; push_cast; ring
      rwa [hdiff] at h1
    -- Lower Riemann sum for each `f k`.
    have hf_lower : ∀ k, ∑ j ∈ Finset.range m, h * f k (node (j + 1)) ≤ ∫ r in s..t, f k r := by
      intro k
      rw [hsplit (f k) (hf_int k)]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjm : j < m := Finset.mem_range.1 hj
      have hle : node j ≤ node (j + 1) := by dsimp only [node]; push_cast; linarith
      have hi : IntervalIntegrable (f k) volume (node j) (node (j + 1)) :=
        (hf_int k).mono_set (uIcc_subset_uIcc
          (hIcc_eq.symm ▸ hnode_mem j hjm.le) (hIcc_eq.symm ▸ hnode_mem (j + 1) hjm))
      have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
        fun r hr => hf_anti k
          ⟨(hnode_mem j hjm.le).1.trans hr.1, hr.2.trans (hnode_mem (j + 1) hjm).2⟩
          (hnode_mem (j + 1) hjm) hr.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hdiff : node (j + 1) - node j = h := by dsimp only [node]; push_cast; ring
      rwa [hdiff] at h1
    -- Take ultralimit of the finite sum.
    have hsum_tend : Tendsto (fun k => ∑ j ∈ Finset.range m, h * f k (node (j + 1)))
        (𝓤 : Filter ℕ)
        (𝓝 (∑ j ∈ Finset.range m, h * ulim 𝓤 (fun k => f k (node (j + 1))))) :=
      tendsto_finsetSum _ fun j hj =>
        (ulim_tendsto_Icc 𝓤 fun k => hf_bdd k (node (j + 1))
          (hnode_mem (j + 1) (Finset.mem_range.1 hj))).const_mul h
    have hlim_le : ∑ j ∈ Finset.range m, h * ulim 𝓤 (fun k => f k (node (j + 1))) ≤
        ulim 𝓤 (fun k => ∫ r in s..t, f k r) :=
      le_of_tendsto_of_tendsto hsum_tend hint_tend (Filter.Eventually.of_forall hf_lower)
    have hg_sum_le : ∑ j ∈ Finset.range m, h * g (node (j + 1)) ≤
        ∑ j ∈ Finset.range m, h * ulim 𝓤 (fun k => f k (node (j + 1))) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left
          (hpt (node (j + 1)) (hnode_mem (j + 1) (Finset.mem_range.1 hj))) hhpos.le
    have hshift : (∑ j ∈ Finset.range m, h * g (node j)) -
        (∑ j ∈ Finset.range m, h * g (node (j + 1))) = h * (g s - g t) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ j, h * g (node j) - h * g (node (j + 1)) =
          h * (g (node j) - g (node (j + 1))) := fun _ => by ring
      simp only [h1, ← Finset.mul_sum]
      rw [Finset.sum_range_sub' (fun j => g (node j)) m, hnode0, hnodem]
    linarith
  have hgst : 0 ≤ g s - g t := sub_nonneg.2 (hg_anti ⟨le_rfl, hst_le⟩ ⟨hst_le, le_rfl⟩ hst_le)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℕ, 1 ≤ m ∧ (t - s) / (m : ℝ) * (g s - g t) ≤ ε := by
    refine ⟨⌈(t - s) * (g s - g t) / ε⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
    set K : ℕ := ⌈(t - s) * (g s - g t) / ε⌉₊ + 1
    have hKpos : (0 : ℝ) < K := by positivity
    have hKge : (t - s) * (g s - g t) / ε ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    have h1 := (div_le_iff₀ hε).1 hKge
    linarith
  linarith [hpart m hm1]

/-- **Global `EVI₀` flow on `dom (uEnergy P)`** in `Ultrapower P.X P.o`: for each `y ∈ dom Φ`,
push forward any recovery representative `rec y k` under `P.S t` and take the ultralimit. -/
private theorem uEnergy_exists_eviFlow :
    ∃ S' : ℝ → Ultrapower P.X P.o → Ultrapower P.X P.o,
      IsEVIFlow (uEnergy P) 0 (dom (uEnergy P)) S' ∧
      ∀ t : ℝ, 0 ≤ t → S' t (Ultrapower.diag P.o) = Ultrapower.diag (P.S t P.o) := by
  classical
  -- Choose one recovery representative sequence for every `y ∈ dom (uEnergy P)`.
  let recSeq : ∀ y : Ultrapower P.X P.o, y ∈ dom (uEnergy P) → BddSeq P.X P.o :=
    fun y hy => Classical.choose (exists_recovery P hy)
  have hrec : ∀ (y : Ultrapower P.X P.o) (hy : y ∈ dom (uEnergy P)),
      Ultrapower.mk (recSeq y hy) = y ∧
      (∀ k, (recSeq y hy).seq k ∈ dom P.φ) ∧
      (∃ M : ℝ, ∀ k, |(P.φ ((recSeq y hy).seq k)).toReal - (P.φ P.o).toReal| ≤ M) ∧
      Tendsto (fun k => (P.φ ((recSeq y hy).seq k)).toReal - (P.φ P.o).toReal)
        (nonprincU : Filter ℕ) (𝓝 (uEnergy P y).toReal) :=
    fun y hy => Classical.choose_spec (exists_recovery P hy)
  -- Helper: speed bound of `P.S · P.o` from `P.o`.
  have hS0_dist : ∀ t : ℝ, 0 ≤ t → dist (P.S t P.o) P.o ≤ t * P.L := by
    intro t ht
    have hcoe : (P.L : EReal) = metricSlope P.φ P.o :=
      EReal.coe_toReal P.slope_fin.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg P.φ P.o)).ne'
    have h := (P.flow.solution P.o P.o_mem).dist_le_of_slope P.properLSC.neverBot le_rfl
      (by rw [P.flow.map_zero P.o P.o_mem]; exact P.flow.startsAt P.o P.o_mem)
      (by rw [P.flow.map_zero P.o P.o_mem]; exact P.o_mem)
      (by rw [P.flow.map_zero P.o P.o_mem, hcoe]) le_rfl ht
    simpa [P.flow.map_zero P.o P.o_mem] using h
  -- Helper: pushing a bounded sequence in `dom P.φ` forward by `P.S t` stays bounded.
  have hpush_bdd : ∀ (f : BddSeq P.X P.o) (_ : ∀ k, f.seq k ∈ dom P.φ) (t : ℝ), 0 ≤ t →
      ∃ C : ℝ, ∀ k, dist (P.S t (f.seq k)) P.o ≤ C := by
    intro f hf t ht
    obtain ⟨Cf, hCf⟩ := f.bdd
    refine ⟨Cf + t * P.L, fun k => ?_⟩
    have htri := dist_triangle (P.S t (f.seq k)) (P.S t P.o) P.o
    have hcontr := evi_flow_contraction P.flow (hf k) P.o_mem ht
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hcontr
    linarith [hCf k, hS0_dist t ht]
  let S' : ℝ → Ultrapower P.X P.o → Ultrapower P.X P.o := fun t y =>
    if h : 0 ≤ t ∧ y ∈ dom (uEnergy P) then
      Ultrapower.mk ⟨fun k => P.S t ((recSeq y h.2).seq k),
        hpush_bdd (recSeq y h.2) (hrec y h.2).2.1 t h.1⟩
    else y
  -- Pushing ANY bounded sequence in `dom P.φ` representing `y` gives the same `S' t y`.
  have hS'_eq_of_rep : ∀ {t : ℝ} (ht : 0 ≤ t) {y : Ultrapower P.X P.o} (hy : y ∈ dom (uEnergy P))
      (f : BddSeq P.X P.o) (hf : ∀ k, f.seq k ∈ dom P.φ) (hfy : Ultrapower.mk f = y),
      S' t y = Ultrapower.mk ⟨fun k => P.S t (f.seq k), hpush_bdd f hf t ht⟩ := by
    intro t ht y hy f hf hfy
    simp only [S', dite_eq_left (⟨ht, hy⟩ : 0 ≤ t ∧ y ∈ dom (uEnergy P))]
    refine Quotient.sound ?_
    have h0 : BddSeq.udist nonprincU (recSeq y hy) f = 0 := by
      rw [← Ultrapower.dist_mk, (hrec y hy).1, hfy, dist_self]
    have hle : BddSeq.udist nonprincU
        ⟨fun k => P.S t ((recSeq y hy).seq k), hpush_bdd (recSeq y hy) (hrec y hy).2.1 t ht⟩
        ⟨fun k => P.S t (f.seq k), hpush_bdd f hf t ht⟩ ≤
        BddSeq.udist nonprincU (recSeq y hy) f := by
      refine ulim_le_of_eventually_le nonprincU
        (BddSeq.dist_tendsto nonprincU _ _) (BddSeq.dist_tendsto nonprincU _ _)
        (Filter.Eventually.of_forall fun k => ?_)
      have hcontr := evi_flow_contraction P.flow ((hrec y hy).2.1 k) (hf k) ht
      simpa using hcontr
    exact le_antisymm (hle.trans h0.le) (BddSeq.udist_nonneg nonprincU _ _)
  -- Energy non-increase: `uEnergy P (S' t y) ≤ uEnergy P y` for `t ≥ 0`, `y ∈ dom (uEnergy P)`.
  have hS'_energy_le : ∀ {t : ℝ} (ht : 0 ≤ t) {y : Ultrapower P.X P.o} (hy : y ∈ dom (uEnergy P)),
      uEnergy P (S' t y) ≤ uEnergy P y := by
    intro t ht y hy
    rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hy, uEnergy_le_coe_iff]
    simp only [S', dite_eq_left (⟨ht, hy⟩ : 0 ≤ t ∧ y ∈ dom (uEnergy P))]
    rw [uEpiDist_mk]
    have hle : ∀ k, epiDist P (P.S t ((recSeq y hy).seq k)) (uEnergy P y).toReal ≤
        max (((P.φ ((recSeq y hy).seq k)).toReal - (P.φ P.o).toReal) - (uEnergy P y).toReal) 0 := by
      intro k
      have hw : (recSeq y hy).seq k ∈ dom P.φ := (hrec y hy).2.1 k
      have hStw : P.S t ((recSeq y hy).seq k) ∈ dom P.φ := P.flow.mapsTo t ht hw
      have h1 := epiDist_le P (P.S t ((recSeq y hy).seq k)) (uEnergy P y).toReal
        (P.S t ((recSeq y hy).seq k)) hStw
      simp only [dist_self, mul_zero, zero_add] at h1
      have hmon : (P.φ (P.S t ((recSeq y hy).seq k))).toReal ≤
          (P.φ ((recSeq y hy).seq k)).toReal := by
        rcases ht.eq_or_lt with rfl | htpos
        · rw [P.flow.map_zero _ hw]
        · exact (P.flow.solution _ hw).energy_le_initial P.properLSC.neverBot P.properLSC.lsc
            (P.flow.startsAt _ hw) hw htpos
      exact h1.trans (max_le_max_right 0 (by linarith))
    have hzero : Tendsto (fun k =>
        max (((P.φ ((recSeq y hy).seq k)).toReal - (P.φ P.o).toReal) - (uEnergy P y).toReal) 0)
        (nonprincU : Filter ℕ) (𝓝 0) := by
      simpa using ((hrec y hy).2.2.2.sub (tendsto_const_nhds (x := (uEnergy P y).toReal))).max
        (tendsto_const_nhds (x := (0 : ℝ)))
    exact (squeeze_zero (fun k => epiDist_nonneg P _ _) hle hzero).limUnder_eq
  have hmaps : ∀ t : ℝ, 0 ≤ t → MapsTo (S' t) (dom (uEnergy P)) (dom (uEnergy P)) :=
    fun t ht _ hy => lt_of_le_of_lt (hS'_energy_le ht hy) hy
  -- `1`-Lipschitz contraction on `dom (uEnergy P)`.
  have hcontr : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ dom (uEnergy P), ∀ y ∈ dom (uEnergy P),
      dist (S' t x) (S' t y) ≤ dist x y := by
    intro t ht x hx y hy
    simp only [S', dite_eq_left (⟨ht, hx⟩ : 0 ≤ t ∧ x ∈ dom (uEnergy P)),
      dite_eq_left (⟨ht, hy⟩ : 0 ≤ t ∧ y ∈ dom (uEnergy P))]
    rw [Ultrapower.dist_mk]
    have hle : BddSeq.udist nonprincU
        ⟨fun k => P.S t ((recSeq x hx).seq k), hpush_bdd _ (hrec x hx).2.1 t ht⟩
        ⟨fun k => P.S t ((recSeq y hy).seq k), hpush_bdd _ (hrec y hy).2.1 t ht⟩ ≤
        BddSeq.udist nonprincU (recSeq x hx) (recSeq y hy) := by
      refine ulim_le_of_eventually_le nonprincU (BddSeq.dist_tendsto nonprincU _ _)
        (BddSeq.dist_tendsto nonprincU _ _) (Filter.Eventually.of_forall fun k => ?_)
      simpa using evi_flow_contraction P.flow ((hrec x hx).2.1 k) ((hrec y hy).2.1 k) ht
    exact hle.trans_eq (by rw [← Ultrapower.dist_mk, (hrec x hx).1, (hrec y hy).1])
  -- Uniform `O(√t)` displacement bound from any `y ∈ dom (uEnergy P)`.
  have hdisp : ∀ {y : Ultrapower P.X P.o} (hy : y ∈ dom (uEnergy P)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
        dist (S' t y) y ^ 2 ≤ 2 * t * (M + P.L ^ 2 * t) := by
    intro y hy
    obtain ⟨Cy, hCy⟩ := (recSeq y hy).bdd
    obtain ⟨Mφ, hMφ⟩ := (hrec y hy).2.2.1
    have hCy0 : 0 ≤ Cy := dist_nonneg.trans (hCy 0)
    have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
    refine ⟨Mφ + P.L * Cy, by positivity [P.L_nonneg], fun t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | htpos
    · have h0 : S' 0 y = y := by
        simp only [S', dite_eq_left (⟨le_rfl, hy⟩ : (0 : ℝ) ≤ 0 ∧ y ∈ dom (uEnergy P))]
        refine (Quotient.sound ?_).trans (hrec y hy).1
        change ulim nonprincU (fun k => dist (P.S 0 ((recSeq y hy).seq k))
          ((recSeq y hy).seq k)) = 0
        have h1 : ∀ k, P.S 0 ((recSeq y hy).seq k) = (recSeq y hy).seq k :=
          fun k => P.flow.map_zero _ ((hrec y hy).2.1 k)
        simp only [h1, dist_self]; exact ulim_const nonprincU 0
      rw [h0, dist_self]; norm_num
    · -- For each `k`, apply `EVIInequality` on `[s, t]` with observer `w_k` and let `s ↓ 0`.
      have hpt : ∀ k, dist (P.S t ((recSeq y hy).seq k)) ((recSeq y hy).seq k) ^ 2 ≤
          2 * t * (Mφ + P.L * Cy + P.L ^ 2 * t) := by
        intro k
        set wk := (recSeq y hy).seq k
        have hwk : wk ∈ dom P.φ := (hrec y hy).2.1 k
        have hsol := P.flow.solution wk hwk
        have hst := P.flow.startsAt wk hwk
        have hfor_s : ∀ s : ℝ, 0 < s → s < t →
            1 / 2 * dist (P.S t wk) wk ^ 2 - 1 / 2 * dist (P.S s wk) wk ^ 2 ≤
              (t - s) * (Mφ + P.L * Cy + P.L ^ 2 * t) := by
          intro s hs hst'
          have hevi := hsol.evi wk hwk s t hs hst'
          unfold EVIInequality at hevi
          simp only [zero_div, zero_mul, add_zero] at hevi
          have hlow : ∀ r ∈ Icc s t,
              (P.φ P.o).toReal - (P.L * Cy + P.L ^ 2 * t) ≤ (P.φ (P.S r wk)).toReal := by
            intro r hr
            have hr0 : 0 ≤ r := hs.le.trans hr.1
            have hSr := P.flow.mapsTo r hr0 hwk
            have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem
              P.slope_fin (P.S r wk)
            rw [← coe_toReal_of_mem_dom P.properLSC.neverBot hSr, EReal.coe_le_coe_iff] at hlb
            have hL_eq : slopeR P.φ P.o = P.L := rfl
            rw [hL_eq] at hlb
            have hd1 : dist P.o (P.S r wk) ≤ Cy + r * P.L := by
              rw [dist_comm]
              have htri := dist_triangle (P.S r wk) (P.S r P.o) P.o
              have hc := evi_flow_contraction P.flow hwk P.o_mem hr0
              simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hc
              linarith [hCy k, hS0_dist r hr0]
            nlinarith [P.L_nonneg, hr.2]
          have hint_lb : (t - s) * ((P.φ P.o).toReal - (P.L * Cy + P.L ^ 2 * t)) ≤
              ∫ r in s..t, (P.φ (P.S r wk)).toReal := by
            have h1 := intervalIntegral.integral_mono_on hst'.le intervalIntegrable_const
              (hsol.intervalIntegrable s t hs hst'.le) hlow
            rwa [intervalIntegral.integral_const, smul_eq_mul] at h1
          have hφk : (P.φ wk).toReal - (P.φ P.o).toReal ≤ Mφ := (abs_le.1 (hMφ k)).2
          nlinarith [sub_pos.2 hst']
        have ht1 : Tendsto (fun s : ℝ =>
            1 / 2 * dist (P.S t wk) wk ^ 2 - 1 / 2 * dist (P.S s wk) wk ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 * dist (P.S t wk) wk ^ 2)) := by
          have hds : Tendsto (fun s : ℝ => dist (P.S s wk) wk) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa [dist_self] using hst.dist (tendsto_const_nhds (x := wk))
          have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ) * dist (P.S t wk) wk ^ 2)).sub
            ((hds.pow 2).const_mul (1 / 2 : ℝ))
          simpa using hsub
        have ht2 : Tendsto (fun s : ℝ => (t - s) * (Mφ + P.L * Cy + P.L ^ 2 * t))
            (𝓝[>] (0 : ℝ)) (𝓝 (t * (Mφ + P.L * Cy + P.L ^ 2 * t))) := by
          have hc : Continuous (fun s : ℝ => (t - s) * (Mφ + P.L * Cy + P.L ^ 2 * t)) := by
            fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hlim := le_of_tendsto_of_tendsto ht1 ht2 (by
          filter_upwards [Ioo_mem_nhdsGT htpos] with s hs using hfor_s s hs.1 hs.2)
        linarith
      -- Pass to ultralimit.
      rw [hS'_eq_of_rep htpos.le hy (recSeq y hy) (hrec y hy).2.1 (hrec y hy).1]
      have hy_dist : dist
          (Ultrapower.mk ⟨fun k => P.S t ((recSeq y hy).seq k),
            hpush_bdd _ (hrec y hy).2.1 t htpos.le⟩) y =
          BddSeq.udist nonprincU
            ⟨fun k => P.S t ((recSeq y hy).seq k), hpush_bdd _ (hrec y hy).2.1 t htpos.le⟩
            (recSeq y hy) := by
        conv_lhs => arg 2; rw [← (hrec y hy).1]
        rfl
      rw [hy_dist]
      have hlhs := (BddSeq.dist_tendsto nonprincU
        ⟨fun k => P.S t ((recSeq y hy).seq k), hpush_bdd _ (hrec y hy).2.1 t htpos.le⟩
        (recSeq y hy)).pow 2
      exact le_of_tendsto hlhs (Filter.Eventually.of_forall hpt)
  -- Assemble `IsEVIFlow (uEnergy P) 0 (dom (uEnergy P)) S'`.
  have hmap_zero : ∀ y ∈ dom (uEnergy P), S' 0 y = y := by
    intro y hy
    simp only [S', dite_eq_left (⟨le_rfl, hy⟩ : (0 : ℝ) ≤ 0 ∧ y ∈ dom (uEnergy P))]
    refine (Quotient.sound ?_).trans (hrec y hy).1
    change ulim nonprincU (fun k => dist (P.S 0 ((recSeq y hy).seq k))
      ((recSeq y hy).seq k)) = 0
    have h1 : ∀ k, P.S 0 ((recSeq y hy).seq k) = (recSeq y hy).seq k :=
      fun k => P.flow.map_zero _ ((hrec y hy).2.1 k)
    simp only [h1, dist_self]; exact ulim_const nonprincU 0
  have hsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ y ∈ dom (uEnergy P), S' (s + t) y = S' s (S' t y) := by
    intro s t hs ht y hy
    have hSty : S' t y ∈ dom (uEnergy P) := hmaps t ht hy
    let f : BddSeq P.X P.o :=
      ⟨fun k => P.S t ((recSeq y hy).seq k), hpush_bdd (recSeq y hy) (hrec y hy).2.1 t ht⟩
    have hf_dom : ∀ k, f.seq k ∈ dom P.φ := fun k => P.flow.mapsTo t ht ((hrec y hy).2.1 k)
    have hf_eq : Ultrapower.mk f = S' t y := by
      simp only [S', dite_eq_left (⟨ht, hy⟩ : 0 ≤ t ∧ y ∈ dom (uEnergy P)), f]
    rw [hS'_eq_of_rep hs hSty f hf_dom hf_eq]
    simp only [S', dite_eq_left (⟨add_nonneg hs ht, hy⟩ : 0 ≤ s + t ∧ y ∈ dom (uEnergy P)), f]
    exact Quotient.sound (by
      change ulim nonprincU (fun k => dist (P.S (s + t) ((recSeq y hy).seq k))
        (P.S s (P.S t ((recSeq y hy).seq k)))) = 0
      have h1 : ∀ k, P.S (s + t) ((recSeq y hy).seq k) =
          P.S s (P.S t ((recSeq y hy).seq k)) :=
        fun k => P.flow.semigroup s t hs ht _ ((hrec y hy).2.1 k)
      simp only [h1, dist_self]; exact ulim_const nonprincU 0)
  refine ⟨S', ⟨hmaps, hmap_zero, hsemi, ?_, ?_, ?_⟩, ?_⟩
  · -- `continuousOn` in space (1-Lipschitz on `dom (uEnergy P)`).
    intro t ht
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    exact ⟨ε, hε, fun y hy hxy => (hcontr t ht y hy x hx).trans_lt hxy⟩
  · -- `IsEVISolution (uEnergy P) 0 (fun t => S' t y)` for every `y ∈ dom (uEnergy P)`.
    intro y hy
    have hanti : AntitoneOn (fun r : ℝ => (uEnergy P (S' r y)).toReal) (Ioi (0 : ℝ)) := by
      intro a ha b hb hab
      have hha : 0 ≤ a := le_of_lt ha
      have hba : 0 ≤ b - a := sub_nonneg.2 hab
      have hSa : S' a y ∈ dom (uEnergy P) := hmaps a hha hy
      have hSb : S' b y ∈ dom (uEnergy P) := hmaps b (le_of_lt hb) hy
      have hle : uEnergy P (S' b y) ≤ uEnergy P (S' a y) := by
        rw [show b = (b - a) + a by ring, hsemi (b - a) a hba hha y hy]
        exact hS'_energy_le hba hSa
      rw [← coe_toReal_of_mem_dom (uEnergy_neverBot P) hSb,
        ← coe_toReal_of_mem_dom (uEnergy_neverBot P) hSa, EReal.coe_le_coe_iff] at hle
      exact hle
    refine ⟨fun t ht => hmaps t ht.le hy, ?_, ?_, ?_, fun _ hw => hw⟩
    · -- `ContinuousOn (fun t => S' t y) (Ioi 0)` via semigroup + `hdisp`.
      obtain ⟨M, hM0, hM⟩ := hdisp hy
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have ht0 : 0 < t := ht
      have hM1 : 0 < 2 * (M + P.L ^ 2 * (t + 1) + 1) := by positivity [P.L_nonneg]
      set δ : ℝ := min 1 (ε ^ 2 / (2 * (M + P.L ^ 2 * (t + 1) + 1)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      refine ⟨δ, hδ, fun r hr hrt => ?_⟩
      have hr0 : 0 < r := hr
      have hdist_sq : dist (S' r y) (S' t y) ^ 2 ≤
          2 * |r - t| * (M + P.L ^ 2 * |r - t|) := by
        rcases le_total r t with hle | hle
        · have hsem := hsemi r (t - r) hr0.le (sub_nonneg.2 hle) y hy
          rw [add_sub_cancel] at hsem
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle), dist_comm, hsem]
          have hc := hcontr r hr0.le (S' (t - r) y) (hmaps (t - r) (sub_nonneg.2 hle) hy) y hy
          exact (pow_le_pow_left₀ dist_nonneg hc 2).trans (hM (t - r) (sub_nonneg.2 hle))
        · have hsem := hsemi t (r - t) ht0.le (sub_nonneg.2 hle) y hy
          rw [add_sub_cancel] at hsem
          rw [abs_of_nonneg (sub_nonneg.2 hle), hsem]
          have hc := hcontr t ht0.le (S' (r - t) y) (hmaps (r - t) (sub_nonneg.2 hle) hy) y hy
          exact (pow_le_pow_left₀ dist_nonneg hc 2).trans (hM (r - t) (sub_nonneg.2 hle))
      have habs_lt : |r - t| < δ := by rwa [Real.dist_eq] at hrt
      have habs_1 : |r - t| ≤ 1 := habs_lt.le.trans (min_le_left _ _)
      have habs_2 : |r - t| < ε ^ 2 / (2 * (M + P.L ^ 2 * (t + 1) + 1)) :=
        habs_lt.trans_le (min_le_right _ _)
      have hsq_lt : dist (S' r y) (S' t y) ^ 2 < ε ^ 2 := by
        have h1 : M + P.L ^ 2 * |r - t| ≤ M + P.L ^ 2 * (t + 1) + 1 := by
          nlinarith [sq_nonneg P.L]
        have h2 : 2 * |r - t| * (M + P.L ^ 2 * |r - t|) ≤
            |r - t| * (2 * (M + P.L ^ 2 * (t + 1) + 1)) := by nlinarith [abs_nonneg (r - t)]
        have h3 := (lt_div_iff₀ hM1).1 habs_2
        linarith
      exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hsq_lt
    · -- `IntervalIntegrable` from antitonicity.
      intro s t hs hst
      refine (hanti.mono ?_).intervalIntegrable
      rw [uIcc_of_le hst]
      exact fun r hr => lt_of_lt_of_le hs hr.1
    · -- `EVIInequality` against every observer `w ∈ dom (uEnergy P)`.
      intro w hw s t hs hst
      unfold EVIInequality
      simp only [zero_div, zero_mul, add_zero]
      obtain ⟨Cy, hCy⟩ := (recSeq y hy).bdd
      obtain ⟨Mφ, hMφ⟩ := (hrec y hy).2.2.1
      have hCy0 : 0 ≤ Cy := dist_nonneg.trans (hCy 0)
      have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
      let f : ℕ → ℝ → ℝ := fun k r => (P.φ (P.S r ((recSeq y hy).seq k))).toReal - (P.φ P.o).toReal
      have hf_anti : ∀ k, AntitoneOn (f k) (Icc s t) := fun k a ha b hb hab => by
        have hwa := (hrec y hy).2.1 k
        have ha0 : 0 < a := lt_of_lt_of_le hs ha.1
        have hmon := (P.flow.solution _ hwa).energy_antitone P.properLSC.neverBot P.properLSC.lsc
          ha0 hab
        dsimp only [f]; linarith
      have hf_bdd : ∀ k, ∀ r ∈ Icc s t, f k r ∈ Icc (-(P.L * Cy + P.L ^ 2 * t)) Mφ := by
        intro k r hr
        have hwk := (hrec y hy).2.1 k
        have hrpos : 0 < r := lt_of_lt_of_le hs hr.1
        have hSr := P.flow.mapsTo r hrpos.le hwk
        constructor
        · have hlb := msConvex_zero_lower_bound P.properLSC.neverBot P.convex P.o_mem P.slope_fin
            (P.S r ((recSeq y hy).seq k))
          rw [← coe_toReal_of_mem_dom P.properLSC.neverBot hSr, EReal.coe_le_coe_iff] at hlb
          have hL_eq : slopeR P.φ P.o = P.L := rfl
          rw [hL_eq] at hlb
          have hd : dist P.o (P.S r ((recSeq y hy).seq k)) ≤ Cy + r * P.L := by
            rw [dist_comm]
            have htri := dist_triangle (P.S r ((recSeq y hy).seq k)) (P.S r P.o) P.o
            have hc := evi_flow_contraction P.flow hwk P.o_mem hrpos.le
            simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hc
            linarith [hCy k, hS0_dist r hrpos.le]
          dsimp only [f]; nlinarith [P.L_nonneg, hr.2]
        · have hmon := (P.flow.solution _ hwk).energy_le_initial P.properLSC.neverBot
            P.properLSC.lsc (P.flow.startsAt _ hwk) hwk hrpos
          have h1 := (abs_le.1 (hMφ k)).2
          dsimp only [f]; linarith
      have hpt : ∀ r ∈ Icc s t,
          (uEnergy P (S' r y)).toReal ≤ ulim nonprincU (fun k => f k r) := by
        intro r hr
        have hr0 : 0 ≤ r := hs.le.trans hr.1
        have hSr_dom : S' r y ∈ dom (uEnergy P) := hmaps r hr0 hy
        rw [← EReal.coe_le_coe_iff, coe_toReal_of_mem_dom (uEnergy_neverBot P) hSr_dom,
          uEnergy_le_coe_iff]
        simp only [S', dite_eq_left (⟨hr0, hy⟩ : 0 ≤ r ∧ y ∈ dom (uEnergy P)), uEpiDist_mk]
        have hf_tend := ulim_tendsto_Icc nonprincU fun k => hf_bdd k r hr
        have hle : ∀ k, epiDist P (P.S r ((recSeq y hy).seq k)) (ulim nonprincU (fun k => f k r)) ≤
            max (f k r - ulim nonprincU (fun k => f k r)) 0 := fun k => by
          have h := epiDist_le P (P.S r ((recSeq y hy).seq k)) (ulim nonprincU (fun k => f k r))
            (P.S r ((recSeq y hy).seq k)) (P.flow.mapsTo r hr0 ((hrec y hy).2.1 k))
          simpa [f] using h
        have hzero : Tendsto (fun k => max (f k r - ulim nonprincU (fun k => f k r)) 0)
            (nonprincU : Filter ℕ) (𝓝 0) := by
          have h1 := (hf_tend.sub
            (tendsto_const_nhds (x := ulim nonprincU (fun k => f k r)))).max
            (tendsto_const_nhds (x := (0 : ℝ)))
          simpa using h1
        exact (squeeze_zero (fun k => epiDist_nonneg P _ _) hle hzero).limUnder_eq
      have hint_le : (∫ r in s..t, (uEnergy P (S' r y)).toReal) ≤
          ulim nonprincU (fun k => ∫ r in s..t, f k r) :=
        antitone_integral_le_ulim nonprincU hst hf_anti hf_bdd
          (hanti.mono fun r hr => lt_of_lt_of_le hs hr.1) hpt
      -- Pass the factor `EVIInequality` on `[s, t]` to the ultralimit.
      have hfac_evi : ∀ k,
          1 / 2 * dist (P.S t ((recSeq y hy).seq k)) ((recSeq w hw).seq k) ^ 2 -
            1 / 2 * dist (P.S s ((recSeq y hy).seq k)) ((recSeq w hw).seq k) ^ 2 +
            (∫ r in s..t, f k r) ≤
            (t - s) * ((P.φ ((recSeq w hw).seq k)).toReal - (P.φ P.o).toReal) := by
        intro k
        have hsol := P.flow.solution _ ((hrec y hy).2.1 k)
        have hevi := hsol.evi _ ((hrec w hw).2.1 k) s t hs hst
        unfold EVIInequality at hevi
        simp only [zero_div, zero_mul, add_zero] at hevi
        have hsub_int : (∫ r in s..t, f k r) =
            (∫ r in s..t, (P.φ (P.S r ((recSeq y hy).seq k))).toReal) -
              (t - s) * (P.φ P.o).toReal := by
          dsimp only [f]
          rw [intervalIntegral.integral_sub (hsol.intervalIntegrable s t hs hst.le)
            intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        linarith
      have hSt_tend : Tendsto (fun k =>
          dist (P.S t ((recSeq y hy).seq k)) ((recSeq w hw).seq k)) (nonprincU : Filter ℕ)
          (𝓝 (dist (S' t y) w)) := by
        rw [hS'_eq_of_rep (hs.le.trans hst.le) hy (recSeq y hy) (hrec y hy).2.1 (hrec y hy).1]
        conv_rhs => rw [← (hrec w hw).1]
        exact BddSeq.dist_tendsto nonprincU _ _
      have hSs_tend : Tendsto (fun k =>
          dist (P.S s ((recSeq y hy).seq k)) ((recSeq w hw).seq k)) (nonprincU : Filter ℕ)
          (𝓝 (dist (S' s y) w)) := by
        rw [hS'_eq_of_rep hs.le hy (recSeq y hy) (hrec y hy).2.1 (hrec y hy).1]
        conv_rhs => rw [← (hrec w hw).1]
        exact BddSeq.dist_tendsto nonprincU _ _
      have hf_int_tend : Tendsto (fun k => ∫ r in s..t, f k r) (nonprincU : Filter ℕ)
          (𝓝 (ulim nonprincU (fun k => ∫ r in s..t, f k r))) := by
        refine ulim_tendsto_Icc nonprincU (a := -(P.L * Cy + P.L ^ 2 * t) * (t - s))
          (b := Mφ * (t - s)) fun k => ?_
        have hint : IntervalIntegrable (f k) volume s t :=
          ((uIcc_of_le hst.le).symm ▸ hf_anti k).intervalIntegrable
        constructor
        · have h1 := intervalIntegral.integral_mono_on hst.le intervalIntegrable_const hint
            fun r hr => (hf_bdd k r hr).1
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1; exact h1
        · have h1 := intervalIntegral.integral_mono_on hst.le hint intervalIntegrable_const
            fun r hr => (hf_bdd k r hr).2
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1; exact h1
      have hlhs_tend := (((hSt_tend.pow 2).const_mul (1 / 2)).sub
        ((hSs_tend.pow 2).const_mul (1 / 2))).add hf_int_tend
      have hrhs_tend := (hrec w hw).2.2.2.const_mul (t - s)
      have hlim := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (Filter.Eventually.of_forall hfac_evi)
      linarith
  · -- `StartsAt (fun t => S' t y) y` from `hdisp`.
    intro y hy
    obtain ⟨M, hM0, hM⟩ := hdisp hy
    unfold StartsAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hM1 : 0 < 2 * (M + P.L ^ 2 + 1) := by positivity [P.L_nonneg]
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (div_pos (pow_pos hε 2) hM1))] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have ht2 : t < ε ^ 2 / (2 * (M + P.L ^ 2 + 1)) := ht.2.trans_le (min_le_right _ _)
    have hsq := hM t ht0.le
    have h1 : M + P.L ^ 2 * t ≤ M + P.L ^ 2 + 1 := by nlinarith [sq_nonneg P.L]
    have h2 : 2 * t * (M + P.L ^ 2 * t) ≤ t * (2 * (M + P.L ^ 2 + 1)) := by nlinarith
    have h3 := (lt_div_iff₀ hM1).1 ht2
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (by linarith)
  · -- Preservation of the diagonal trajectory from `ι P.o`.
    intro t ht
    have ho_dom : Ultrapower.diag P.o ∈ dom (uEnergy P) := by
      show uEnergy P (Ultrapower.diag P.o) < ⊤
      rw [uEnergy_diag_origin]; exact EReal.coe_lt_top 0
    exact hS'_eq_of_rep ht ho_dom ⟨fun _ => P.o, ⟨0, fun _ => by simp⟩⟩ (fun _ => P.o_mem) rfl

end UltrapowerEnergy

/-- Assemble the ultrapower extension of a `CBB0ProblemWithFlow` as a `CBB0ProblemWithFlow`
with all-step proximal attainment and preserved diagonal steps and trajectory. -/
private noncomputable def CBB0ProblemWithFlow.ultrapower (P : CBB0ProblemWithFlow.{u}) :
    CBB0ProblemWithFlow.{u} where
  X := Ultrapower P.X P.o
  metric := inferInstance
  complete := inferInstance
  geodesic := inferInstance
  cbb0 := Ultrapower.cbb0 P.cbb0
  φ := uEnergy P
  properLSC :=
    ⟨uEnergy_neverBot P,
     ⟨Ultrapower.diag P.o, by
       show uEnergy P (Ultrapower.diag P.o) < ⊤
       rw [uEnergy_diag_origin]; exact EReal.coe_lt_top 0⟩,
     uEnergy_lsc P⟩
  convex := uEnergy_msConvex P
  o := Ultrapower.diag P.o
  o_mem := by
    show uEnergy P (Ultrapower.diag P.o) < ⊤
    rw [uEnergy_diag_origin]; exact EReal.coe_lt_top 0
  slope_fin := lt_of_le_of_lt (uEnergy_slope_origin_le P) (EReal.coe_lt_top P.L)
  S := Classical.choose (uEnergy_exists_eviFlow P)
  flow := (Classical.choose_spec (uEnergy_exists_eviFlow P)).1

end UltrapowerExt

/-! ## Section 4: Countable weighted `ℓ²` products of `CBB(0)` problems -/

section WeightedL2Prod

/-- A countable family of `CBB(0)` problems with positive summable weights `w` such that
`∑ w_i L_i^2 < ∞`. -/
private structure WeightedFamily where
  P : ℕ → CBB0ProblemWithFlow.{u}
  w : ℕ → ℝ
  hw : ∀ i, 0 < w i
  hw_sum : Summable w
  hwL : Summable (fun i => w i * (P i).L ^ 2)

/-- The weighted `ℓ²` product of the pointed metric spaces `(P_i.X, P_i.o)` with weights `w_i`. -/
private structure WeightedL2 (F : WeightedFamily.{u}) where
  val : ∀ i : ℕ, (F.P i).X
  bdd : Summable (fun i : ℕ => F.w i * dist (val i) (F.P i).o ^ 2)

namespace WeightedL2

@[ext]
private theorem ext {F : WeightedFamily.{u}} {x y : WeightedL2 F}
    (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x; cases y; congr; funext i; exact h i

/-- Basepoint `(P_i.o)_{i ∈ ℕ}` of `WeightedL2 F`. -/
private noncomputable def origin (F : WeightedFamily.{u}) : WeightedL2 F where
  val := fun i => (F.P i).o
  bdd := by simp [dist_self]

private theorem dist_sq_summable {F : WeightedFamily.{u}} (x y : WeightedL2 F) :
    Summable (fun i : ℕ => F.w i * dist (x.val i) (y.val i) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
    ((x.bdd.mul_left 2).add (y.bdd.mul_left 2))
  have htri : dist (x.val i) (y.val i) ≤
      dist (x.val i) (F.P i).o + dist (y.val i) (F.P i).o := by
    rw [dist_comm (y.val i) (F.P i).o]
    exact dist_triangle (x.val i) (F.P i).o (y.val i)
  have hsq : dist (x.val i) (y.val i) ^ 2 ≤
      2 * dist (x.val i) (F.P i).o ^ 2 + 2 * dist (y.val i) (F.P i).o ^ 2 := by
    nlinarith [sq_nonneg (dist (x.val i) (F.P i).o - dist (y.val i) (F.P i).o),
      dist_nonneg (x := x.val i) (y := y.val i)]
  have hw := (F.hw i).le
  nlinarith

private noncomputable def distFn {F : WeightedFamily.{u}} (x y : WeightedL2 F) : ℝ :=
  Real.sqrt (∑' i : ℕ, F.w i * dist (x.val i) (y.val i) ^ 2)

private theorem distFn_sq {F : WeightedFamily.{u}} (x y : WeightedL2 F) :
    distFn x y ^ 2 = ∑' i : ℕ, F.w i * dist (x.val i) (y.val i) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i => mul_nonneg (F.hw i).le (sq_nonneg _))

private theorem distFn_nonneg {F : WeightedFamily.{u}} (x y : WeightedL2 F) : 0 ≤ distFn x y :=
  Real.sqrt_nonneg _

private theorem distFn_triangle {F : WeightedFamily.{u}} (x y z : WeightedL2 F) :
    distFn x z ≤ distFn x y + distFn y z := by
  have hts : (∑' i : ℕ, F.w i * dist (x.val i) (z.val i) ^ 2) ≤
      (distFn x y + distFn y z) ^ 2 := by
    refine (dist_sq_summable x z).tsum_le_of_sum_range_le fun M => ?_
    let a : ℕ → ℝ := fun i => Real.sqrt (F.w i) * dist (x.val i) (y.val i)
    let b : ℕ → ℝ := fun i => Real.sqrt (F.w i) * dist (y.val i) (z.val i)
    have hcs : (∑ i ∈ Finset.range M, a i * b i) ^ 2 ≤
        (∑ i ∈ Finset.range M, a i ^ 2) * (∑ i ∈ Finset.range M, b i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) a b
    have ha_sq : ∑ i ∈ Finset.range M, a i ^ 2 =
        ∑ i ∈ Finset.range M, F.w i * dist (x.val i) (y.val i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [a]; rw [mul_pow, Real.sq_sqrt (F.hw i).le]
    have hb_sq : ∑ i ∈ Finset.range M, b i ^ 2 =
        ∑ i ∈ Finset.range M, F.w i * dist (y.val i) (z.val i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (F.hw i).le]
    have hA : ∑ i ∈ Finset.range M, a i ^ 2 ≤ distFn x y ^ 2 := by
      rw [ha_sq, distFn_sq]
      exact (dist_sq_summable x y).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (F.hw i).le (sq_nonneg _))
    have hB : ∑ i ∈ Finset.range M, b i ^ 2 ≤ distFn y z ^ 2 := by
      rw [hb_sq, distFn_sq]
      exact (dist_sq_summable y z).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (F.hw i).le (sq_nonneg _))
    have hAB : ∑ i ∈ Finset.range M, a i * b i ≤ distFn x y * distFn y z := by
      have hnonneg : 0 ≤ ∑ i ∈ Finset.range M, a i * b i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
          (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
      have hsq : (∑ i ∈ Finset.range M, a i * b i) ^ 2 ≤ (distFn x y * distFn y z) ^ 2 := by
        rw [mul_pow]
        exact hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg _))
      exact (pow_le_pow_iff_left₀ hnonneg
        (mul_nonneg (distFn_nonneg x y) (distFn_nonneg y z)) two_ne_zero).1 hsq
    have hstep : ∑ i ∈ Finset.range M, F.w i * dist (x.val i) (z.val i) ^ 2 ≤
        (∑ i ∈ Finset.range M, a i ^ 2) + 2 * (∑ i ∈ Finset.range M, a i * b i) +
        (∑ i ∈ Finset.range M, b i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri := dist_triangle (x.val i) (y.val i) (z.val i)
      have hsq : dist (x.val i) (z.val i) ^ 2 ≤
          (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg htri 2
      have hrhs : a i ^ 2 + 2 * (a i * b i) + b i ^ 2 =
          F.w i * (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 := by
        dsimp only [a, b]
        have hw1 : Real.sqrt (F.w i) ^ 2 = F.w i := Real.sq_sqrt (F.hw i).le
        have hw2 : Real.sqrt (F.w i) * Real.sqrt (F.w i) = F.w i :=
          Real.mul_self_sqrt (F.hw i).le
        calc (Real.sqrt (F.w i) * dist (x.val i) (y.val i)) ^ 2 +
              2 * (Real.sqrt (F.w i) * dist (x.val i) (y.val i) *
                (Real.sqrt (F.w i) * dist (y.val i) (z.val i))) +
              (Real.sqrt (F.w i) * dist (y.val i) (z.val i)) ^ 2
            = Real.sqrt (F.w i) ^ 2 * dist (x.val i) (y.val i) ^ 2 +
              2 * ((Real.sqrt (F.w i) * Real.sqrt (F.w i)) *
                (dist (x.val i) (y.val i) * dist (y.val i) (z.val i))) +
              Real.sqrt (F.w i) ^ 2 * dist (y.val i) (z.val i) ^ 2 := by ring
          _ = F.w i * (dist (x.val i) (y.val i) + dist (y.val i) (z.val i)) ^ 2 := by
              rw [hw1, hw2]; ring
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left hsq (F.hw i).le
    nlinarith
  exact Real.sqrt_le_iff.2 ⟨add_nonneg (distFn_nonneg x y) (distFn_nonneg y z), hts⟩

/-- Metric space structure on `WeightedL2 F`. -/
private noncomputable instance metricSpace {F : WeightedFamily.{u}} :
    MetricSpace (WeightedL2 F) where
  dist := distFn
  dist_self x := by simp [distFn, dist_self]
  dist_comm x y := by simp [distFn, dist_comm]
  dist_triangle := distFn_triangle
  eq_of_dist_eq_zero {x y} h := by
    have hsq : (∑' i : ℕ, F.w i * dist (x.val i) (y.val i) ^ 2) = 0 := by
      rw [← distFn_sq x y, show distFn x y = 0 from h]; norm_num
    ext i
    have hle : F.w i * dist (x.val i) (y.val i) ^ 2 ≤ 0 := by
      rw [← hsq]
      exact (dist_sq_summable x y).le_tsum i (fun j _ => mul_nonneg (F.hw j).le (sq_nonneg _))
    have h0 : dist (x.val i) (y.val i) ^ 2 = 0 := by
      nlinarith [F.hw i, sq_nonneg (dist (x.val i) (y.val i))]
    exact dist_eq_zero.1 (sq_eq_zero_iff.1 h0)

private theorem dist_sq {F : WeightedFamily.{u}} (x y : WeightedL2 F) :
    dist x y ^ 2 = ∑' i : ℕ, F.w i * dist (x.val i) (y.val i) ^ 2 :=
  distFn_sq x y

private theorem coord_dist_sq_le {F : WeightedFamily.{u}} (x y : WeightedL2 F) (i : ℕ) :
    F.w i * dist (x.val i) (y.val i) ^ 2 ≤ dist x y ^ 2 := by
  rw [dist_sq]
  exact (dist_sq_summable x y).le_tsum i (fun j _ => mul_nonneg (F.hw j).le (sq_nonneg _))

private theorem coord_dist_le {F : WeightedFamily.{u}} (x y : WeightedL2 F) (i : ℕ) :
    Real.sqrt (F.w i) * dist (x.val i) (y.val i) ≤ dist x y := by
  have hsq : (Real.sqrt (F.w i) * dist (x.val i) (y.val i)) ^ 2 ≤ dist x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (F.hw i).le]
    exact coord_dist_sq_le x y i
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    dist_nonneg two_ne_zero).1 hsq

private theorem continuous_eval {F : WeightedFamily.{u}} (i : ℕ) :
    Continuous (fun x : WeightedL2 F => x.val i) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨Real.sqrt (F.w i) * ε, mul_pos (Real.sqrt_pos.2 (F.hw i)) hε, fun y hy => ?_⟩
  have h1 := coord_dist_le y x i
  have h2 : Real.sqrt (F.w i) * dist (y.val i) (x.val i) < Real.sqrt (F.w i) * ε :=
    lt_of_le_of_lt h1 hy
  exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (F.hw i))).1 h2

/-- Completeness of `WeightedL2 F`. -/
private instance completeSpace {F : WeightedFamily.{u}} : CompleteSpace (WeightedL2 F) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ i, ∃ z : (F.P i).X, Tendsto (fun n => (u n).val i) atTop (𝓝 z) := by
    intro i
    have hci : CauchySeq (fun n => (u n).val i) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hu (Real.sqrt (F.w i) * ε) (mul_pos (Real.sqrt_pos.2 (F.hw i)) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 := coord_dist_le (u m) (u n) i
      exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 (F.hw i))).1
        (lt_of_le_of_lt h1 (hN m hm n hn))
    exact cauchySeq_tendsto_of_complete hci
  let zval : ∀ i, (F.P i).X := fun i => Classical.choose (hcoord i)
  have hzval : ∀ i, Tendsto (fun n => (u n).val i) atTop (𝓝 (zval i)) :=
    fun i => Classical.choose_spec (hcoord i)
  have htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℕ,
      ∑ i ∈ Finset.range M, F.w i * dist ((u n).val i) (zval i) ^ 2 ≤ ε ^ 2 := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn M => ?_⟩
    have htend : Tendsto
        (fun m => ∑ i ∈ Finset.range M, F.w i * dist ((u n).val i) ((u m).val i) ^ 2)
        atTop (𝓝 (∑ i ∈ Finset.range M, F.w i * dist ((u n).val i) (zval i) ^ 2)) :=
      tendsto_finsetSum (Finset.range M) fun i _ =>
        (((tendsto_const_nhds.dist (hzval i)).pow 2).const_mul (F.w i))
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have h1 : ∑ i ∈ Finset.range M, F.w i * dist ((u n).val i) ((u m).val i) ^ 2 ≤
        dist (u n) (u m) ^ 2 := by
      rw [dist_sq]
      exact (dist_sq_summable (u n) (u m)).sum_le_tsum (Finset.range M)
        (fun i _ => mul_nonneg (F.hw i).le (sq_nonneg _))
    exact h1.trans (pow_le_pow_left₀ dist_nonneg (hN n hn m hm).le 2)
  obtain ⟨N0, hN0⟩ := htail 1 one_pos
  have hsum_N0 : Summable (fun i => F.w i * dist ((u N0).val i) (zval i) ^ 2) :=
    summable_of_sum_range_le (c := 1) (fun i => mul_nonneg (F.hw i).le (sq_nonneg _))
      (fun M => (hN0 N0 le_rfl M).trans_eq (one_pow 2))
  have hz_bdd : Summable (fun i => F.w i * dist (zval i) (F.P i).o ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
      ((hsum_N0.mul_left 2).add ((u N0).bdd.mul_left 2))
    have htri := dist_triangle (zval i) ((u N0).val i) (F.P i).o
    rw [dist_comm (zval i) ((u N0).val i)] at htri
    have hsq : dist (zval i) (F.P i).o ^ 2 ≤
        2 * dist ((u N0).val i) (zval i) ^ 2 + 2 * dist ((u N0).val i) (F.P i).o ^ 2 := by
      nlinarith [sq_nonneg (dist ((u N0).val i) (zval i) - dist ((u N0).val i) (F.P i).o),
        dist_nonneg (x := zval i) (y := (F.P i).o)]
    have hw := (F.hw i).le
    nlinarith
  let z : WeightedL2 F := ⟨zval, hz_bdd⟩
  refine ⟨z, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hsq : dist (u n) z ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [dist_sq]
    exact (dist_sq_summable (u n) z).tsum_le_of_sum_range_le (fun M => hN n hn M)
  have hle : dist (u n) z ≤ ε / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (half_pos hε).le two_ne_zero).1 hsq
  linarith

/-- Geodesic space structure on `WeightedL2 F` via coordinatewise geodesics. -/
private instance geodesicSpace {F : WeightedFamily.{u}} : GeodesicSpace (WeightedL2 F) := by
  refine ⟨fun x y => ?_⟩
  let γi : ∀ i, ℝ → (F.P i).X := fun i =>
    Classical.choose ((F.P i).geodesic.exists_geodesic (x.val i) (y.val i))
  have hγi : ∀ i, IsGeodesicBetween (γi i) (x.val i) (y.val i) :=
    fun i => Classical.choose_spec ((F.P i).geodesic.exists_geodesic (x.val i) (y.val i))
  let γ : ℝ → WeightedL2 F := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨fun i => γi i t, by
        refine Summable.of_nonneg_of_le
          (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
          (((dist_sq_summable x y).mul_left 2).add (x.bdd.mul_left 2))
        have h1 := dist_triangle (γi i t) (x.val i) (F.P i).o
        have h2 := (hγi i).1.dist_eq t ht 0 zero_mem_unit
        rw [(hγi i).2.1, (hγi i).2.2, zero_sub, abs_neg, abs_of_nonneg ht.1] at h2
        have h3 : t * dist (x.val i) (y.val i) ≤ dist (x.val i) (y.val i) :=
          mul_le_of_le_one_left dist_nonneg ht.2
        have htri : dist (γi i t) (F.P i).o ≤
            dist (x.val i) (y.val i) + dist (x.val i) (F.P i).o := by linarith
        have hsq : dist (γi i t) (F.P i).o ^ 2 ≤
            2 * dist (x.val i) (y.val i) ^ 2 + 2 * dist (x.val i) (F.P i).o ^ 2 := by
          nlinarith [sq_nonneg (dist (x.val i) (y.val i) - dist (x.val i) (F.P i).o),
            dist_nonneg (x := γi i t) (y := (F.P i).o)]
        have hw := (F.hw i).le
        nlinarith⟩
    else x
  have hγ0 : γ 0 = x := by
    ext i; simp only [γ, dite_eq_left zero_mem_unit]; exact (hγi i).2.1
  have hγ1 : γ 1 = y := by
    ext i; simp only [γ, dite_eq_left one_mem_unit]; exact (hγi i).2.2
  refine ⟨γ, ⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩
  rw [hγ0, hγ1]
  have hsq : dist (γ s) (γ t) ^ 2 = (|t - s| * dist x y) ^ 2 := by
    rw [dist_sq, mul_pow, dist_sq, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    simp only [γ, dite_eq_left hs, dite_eq_left ht]
    have h := (hγi i).1.dist_eq s hs t ht
    rw [(hγi i).2.1, (hγi i).2.2] at h
    rw [h, mul_pow]; ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq

/-- `WeightedL2 F` satisfies `CBB0`, proved linearly in `d²` via `cbb0_iff_quadForm`. -/
private theorem cbb0 {F : WeightedFamily.{u}} : CBB0 (WeightedL2 F) := by
  rw [cbb0_iff_quadForm]
  intro m a b c ta tb tc hta htb htc
  have hq : ∀ i, 0 ≤ F.w i *
      ((ta + tb + tc) *
          (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
            tc * dist (m.val i) (c.val i) ^ 2) -
        (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
          tc * ta * dist (c.val i) (a.val i) ^ 2)) := fun i => by
    have hi := (cbb0_iff_quadForm.1 (F.P i).cbb0) (m.val i) (a.val i) (b.val i) (c.val i)
      ta tb tc hta htb htc
    have hring :
        (ta + tb + tc) *
            (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
              tc * dist (m.val i) (c.val i) ^ 2) -
          (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
            tc * ta * dist (c.val i) (a.val i) ^ 2) =
        ta ^ 2 * dist (m.val i) (a.val i) ^ 2 + tb ^ 2 * dist (m.val i) (b.val i) ^ 2 +
          tc ^ 2 * dist (m.val i) (c.val i) ^ 2 +
          ta * tb * (dist (m.val i) (a.val i) ^ 2 + dist (m.val i) (b.val i) ^ 2 -
            dist (a.val i) (b.val i) ^ 2) +
          tb * tc * (dist (m.val i) (b.val i) ^ 2 + dist (m.val i) (c.val i) ^ 2 -
            dist (b.val i) (c.val i) ^ 2) +
          tc * ta * (dist (m.val i) (c.val i) ^ 2 + dist (m.val i) (a.val i) ^ 2 -
            dist (c.val i) (a.val i) ^ 2) := by ring
    rw [hring]
    exact mul_nonneg (F.hw i).le hi
  have hsma := (dist_sq_summable m a).mul_left ((ta + tb + tc) * ta)
  have hsmb := (dist_sq_summable m b).mul_left ((ta + tb + tc) * tb)
  have hsmc := (dist_sq_summable m c).mul_left ((ta + tb + tc) * tc)
  have hsab := (dist_sq_summable a b).mul_left (ta * tb)
  have hsbc := (dist_sq_summable b c).mul_left (tb * tc)
  have hsca := (dist_sq_summable c a).mul_left (tc * ta)
  have heq :
      (ta + tb + tc) * (ta * dist m a ^ 2 + tb * dist m b ^ 2 + tc * dist m c ^ 2) -
        (ta * tb * dist a b ^ 2 + tb * tc * dist b c ^ 2 + tc * ta * dist c a ^ 2) =
      ∑' i : ℕ, F.w i *
        ((ta + tb + tc) *
            (ta * dist (m.val i) (a.val i) ^ 2 + tb * dist (m.val i) (b.val i) ^ 2 +
              tc * dist (m.val i) (c.val i) ^ 2) -
          (ta * tb * dist (a.val i) (b.val i) ^ 2 + tb * tc * dist (b.val i) (c.val i) ^ 2 +
            tc * ta * dist (c.val i) (a.val i) ^ 2)) := by
    have h1 := ((hsma.add hsmb).add hsmc).tsum_sub ((hsab.add hsbc).add hsca)
    rw [((hsma.add hsmb).tsum_add hsmc), (hsma.tsum_add hsmb),
      ((hsab.add hsbc).tsum_add hsca), (hsab.tsum_add hsbc),
      tsum_mul_left, tsum_mul_left, tsum_mul_left,
      tsum_mul_left, tsum_mul_left, tsum_mul_left] at h1
    rw [dist_sq m a, dist_sq m b, dist_sq m c, dist_sq a b, dist_sq b c, dist_sq c a]
    convert h1.symm using 1
    · ring
    · refine tsum_congr fun i => by ring
  have hgoal :
      ta ^ 2 * dist m a ^ 2 + tb ^ 2 * dist m b ^ 2 + tc ^ 2 * dist m c ^ 2 +
        ta * tb * (dist m a ^ 2 + dist m b ^ 2 - dist a b ^ 2) +
        tb * tc * (dist m b ^ 2 + dist m c ^ 2 - dist b c ^ 2) +
        tc * ta * (dist m c ^ 2 + dist m a ^ 2 - dist c a ^ 2) =
      (ta + tb + tc) * (ta * dist m a ^ 2 + tb * dist m b ^ 2 + tc * dist m c ^ 2) -
        (ta * tb * dist a b ^ 2 + tb * tc * dist b c ^ 2 + tc * ta * dist c a ^ 2) := by ring
  rw [hgoal, heq]
  exact tsum_nonneg hq

/-! ### Product energy, convexity, steps, and `EVI₀` flow on `WeightedL2 F` -/

/-- Effective slope bound `L_prod = (∑ w_i L_i²)^{1/2}` on `WeightedL2 F`. -/
private noncomputable def Lprod (F : WeightedFamily.{u}) : ℝ :=
  Real.sqrt (∑' i : ℕ, F.w i * (F.P i).L ^ 2)

private theorem Lprod_nonneg (F : WeightedFamily.{u}) : 0 ≤ Lprod F :=
  Real.sqrt_nonneg _

private theorem Lprod_sq (F : WeightedFamily.{u}) :
    Lprod F ^ 2 = ∑' i : ℕ, F.w i * (F.P i).L ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun i => mul_nonneg (F.hw i).le (sq_nonneg _))

/-- Nonnegative shifted coordinate energy `g_i(a) = φ_i(a) - φ_i(o_i) + L_i d_i(a, o_i)`. -/
private noncomputable def coordShift (F : WeightedFamily.{u}) (i : ℕ) (a : (F.P i).X) : ℝ :=
  ((F.P i).φ a).toReal - ((F.P i).φ (F.P i).o).toReal + (F.P i).L * dist a (F.P i).o

private theorem coordShift_nonneg (F : WeightedFamily.{u}) (i : ℕ) {a : (F.P i).X}
    (ha : a ∈ dom (F.P i).φ) : 0 ≤ coordShift F i a := by
  have hlb := msConvex_zero_lower_bound (F.P i).properLSC.neverBot (F.P i).convex
    (F.P i).o_mem (F.P i).slope_fin a
  rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot ha, EReal.coe_le_coe_iff] at hlb
  have hL : slopeR (F.P i).φ (F.P i).o = (F.P i).L := rfl
  rw [hL, dist_comm] at hlb
  unfold coordShift; linarith

private theorem coordShift_origin (F : WeightedFamily.{u}) (i : ℕ) :
    coordShift F i (F.P i).o = 0 := by
  simp [coordShift, dist_self]

/-- Summable linear correction term `∑' i, w_i L_i d_i(x_i, o_i)`. -/
private theorem linTerm_summable (F : WeightedFamily.{u}) (x : WeightedL2 F) :
    Summable (fun i : ℕ => F.w i * ((F.P i).L * dist (x.val i) (F.P i).o)) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (F.hw i).le (mul_nonneg (F.P i).L_nonneg dist_nonneg))
    (fun i => ?_) ((F.hwL.mul_left (1 / 2)).add (x.bdd.mul_left (1 / 2)))
  have h1 : (F.P i).L * dist (x.val i) (F.P i).o ≤
      1 / 2 * (F.P i).L ^ 2 + 1 / 2 * dist (x.val i) (F.P i).o ^ 2 := by
    nlinarith [sq_nonneg ((F.P i).L - dist (x.val i) (F.P i).o)]
  have hw := (F.hw i).le
  nlinarith

private theorem linTerm_pair_summable (F : WeightedFamily.{u}) (x y : WeightedL2 F) :
    Summable (fun i : ℕ => F.w i * ((F.P i).L * dist (x.val i) (y.val i))) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (F.hw i).le (mul_nonneg (F.P i).L_nonneg dist_nonneg))
    (fun i => ?_) ((F.hwL.mul_left (1 / 2)).add ((dist_sq_summable x y).mul_left (1 / 2)))
  have h1 : (F.P i).L * dist (x.val i) (y.val i) ≤
      1 / 2 * (F.P i).L ^ 2 + 1 / 2 * dist (x.val i) (y.val i) ^ 2 := by
    nlinarith [sq_nonneg ((F.P i).L - dist (x.val i) (y.val i))]
  have hw := (F.hw i).le
  nlinarith

private theorem linTerm_pair_tsum_le (F : WeightedFamily.{u}) (x y : WeightedL2 F) :
    (∑' i : ℕ, F.w i * ((F.P i).L * dist (x.val i) (y.val i))) ≤ Lprod F * dist x y := by
  refine (linTerm_pair_summable F x y).tsum_le_of_sum_range_le fun M => ?_
  let a : ℕ → ℝ := fun i => Real.sqrt (F.w i) * (F.P i).L
  let b : ℕ → ℝ := fun i => Real.sqrt (F.w i) * dist (x.val i) (y.val i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) a b
  have ha_sq : ∑ i ∈ Finset.range M, a i ^ 2 ≤ Lprod F ^ 2 := by
    rw [Lprod_sq]
    have heq : ∑ i ∈ Finset.range M, a i ^ 2 =
        ∑ i ∈ Finset.range M, F.w i * (F.P i).L ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [a]; rw [mul_pow, Real.sq_sqrt (F.hw i).le]
    rw [heq]
    exact F.hwL.sum_le_tsum (Finset.range M) (fun i _ => mul_nonneg (F.hw i).le (sq_nonneg _))
  have hb_sq : ∑ i ∈ Finset.range M, b i ^ 2 ≤ dist x y ^ 2 := by
    rw [dist_sq]
    have heq : ∑ i ∈ Finset.range M, b i ^ 2 =
        ∑ i ∈ Finset.range M, F.w i * dist (x.val i) (y.val i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by dsimp only [b]; rw [mul_pow, Real.sq_sqrt (F.hw i).le]
    rw [heq]
    exact (dist_sq_summable x y).sum_le_tsum (Finset.range M)
      (fun i _ => mul_nonneg (F.hw i).le (sq_nonneg _))
  have hsum_eq : ∑ i ∈ Finset.range M, F.w i * ((F.P i).L * dist (x.val i) (y.val i)) =
      ∑ i ∈ Finset.range M, a i * b i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [a, b]
    have hw : Real.sqrt (F.w i) * Real.sqrt (F.w i) = F.w i := Real.mul_self_sqrt (F.hw i).le
    calc F.w i * ((F.P i).L * dist (x.val i) (y.val i))
        = (Real.sqrt (F.w i) * Real.sqrt (F.w i)) * ((F.P i).L * dist (x.val i) (y.val i)) := by
          rw [hw]
      _ = Real.sqrt (F.w i) * (F.P i).L * (Real.sqrt (F.w i) * dist (x.val i) (y.val i)) := by
          ring
  rw [hsum_eq]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range M, a i * b i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (F.P i).L_nonneg)
      (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
  have hsq : (∑ i ∈ Finset.range M, a i * b i) ^ 2 ≤ (Lprod F * dist x y) ^ 2 := by
    rw [mul_pow]
    exact hcs.trans (mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _))
  exact (pow_le_pow_iff_left₀ hnonneg (mul_nonneg (Lprod_nonneg F) dist_nonneg) two_ne_zero).1 hsq

private noncomputable def linSum (F : WeightedFamily.{u}) (x : WeightedL2 F) : ℝ :=
  ∑' i : ℕ, F.w i * ((F.P i).L * dist (x.val i) (F.P i).o)

private theorem linSum_le (F : WeightedFamily.{u}) (x : WeightedL2 F) :
    linSum F x ≤ Lprod F * dist x (origin F) :=
  linTerm_pair_tsum_le F x (origin F)

private theorem linSum_lipschitz (F : WeightedFamily.{u}) (x y : WeightedL2 F) :
    |linSum F x - linSum F y| ≤ Lprod F * dist x y := by
  have hsub : linSum F x - linSum F y =
      ∑' i : ℕ, F.w i * ((F.P i).L * (dist (x.val i) (F.P i).o - dist (y.val i) (F.P i).o)) := by
    unfold linSum
    rw [← (linTerm_summable F x).tsum_sub (linTerm_summable F y)]
    exact tsum_congr fun i => by ring
  have habs_sum : Summable (fun i : ℕ =>
      |F.w i * ((F.P i).L * (dist (x.val i) (F.P i).o - dist (y.val i) (F.P i).o))|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_)
      (linTerm_pair_summable F x y)
    rw [abs_mul, abs_mul, abs_of_pos (F.hw i), abs_of_nonneg (F.P i).L_nonneg]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_dist_sub_le (x.val i) (y.val i) (F.P i).o)
        (F.P i).L_nonneg) (F.hw i).le
  rw [hsub]
  let g : ℕ → ℝ := fun i =>
    F.w i * ((F.P i).L * (dist (x.val i) (F.P i).o - dist (y.val i) (F.P i).o))
  calc |∑' i : ℕ, g i|
      ≤ ∑' i : ℕ, |g i| := by
        simpa only [Real.norm_eq_abs] using
          norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using habs_sum)
    _ ≤ ∑' i : ℕ, F.w i * ((F.P i).L * dist (x.val i) (y.val i)) := by
        refine habs_sum.tsum_le_tsum (fun i => ?_) (linTerm_pair_summable F x y)
        rw [abs_mul, abs_mul, abs_of_pos (F.hw i), abs_of_nonneg (F.P i).L_nonneg]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_dist_sub_le (x.val i) (y.val i) (F.P i).o)
            (F.P i).L_nonneg) (F.hw i).le
    _ ≤ Lprod F * dist x y := linTerm_pair_tsum_le F x y

private theorem continuous_linSum (F : WeightedFamily.{u}) : Continuous (linSum F) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (Lprod F + 1), div_pos hε (by linarith [Lprod_nonneg F]), fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := linSum_lipschitz F y x
  have h2 : Lprod F * dist y x < (Lprod F + 1) * (ε / (Lprod F + 1)) := by
    have hpos : 0 < Lprod F + 1 := by linarith [Lprod_nonneg F]
    have : Lprod F * dist y x ≤ (Lprod F + 1) * dist y x :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    exact lt_of_le_of_lt this ((mul_lt_mul_iff_right₀ hpos).2 hy)
  have h3 : (Lprod F + 1) * (ε / (Lprod F + 1)) = ε :=
    mul_div_cancel₀ ε (by linarith [Lprod_nonneg F])
  linarith

open Classical in
/-- The weighted product energy `Φ(x) = ∑ w_i (φ_i(x_i) - φ_i(o_i))`, normalized via
`coordShift` so that convergence is unconditional on `dom Φ`. -/
private noncomputable def prodEnergy (F : WeightedFamily.{u}) (x : WeightedL2 F) : EReal :=
  if (∀ i, x.val i ∈ dom (F.P i).φ) ∧
      Summable (fun i => F.w i * coordShift F i (x.val i)) then
    (((∑' i : ℕ, F.w i * coordShift F i (x.val i)) - linSum F x : ℝ) : EReal)
  else ⊤

private theorem prodEnergy_neverBot (F : WeightedFamily.{u}) : NeverBot (prodEnergy F) := by
  intro x; unfold prodEnergy; split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

private theorem prodEnergy_mem_dom_iff (F : WeightedFamily.{u}) (x : WeightedL2 F) :
    x ∈ dom (prodEnergy F) ↔
      (∀ i, x.val i ∈ dom (F.P i).φ) ∧
        Summable (fun i => F.w i * coordShift F i (x.val i)) := by
  constructor
  · intro hx
    by_contra h
    have htop : prodEnergy F x = ⊤ := by unfold prodEnergy; rw [ite_eq_right h]
    exact hx.ne htop
  · intro h
    show prodEnergy F x < ⊤
    unfold prodEnergy; rw [ite_eq_left h]; exact EReal.coe_lt_top _

private theorem prodEnergy_origin (F : WeightedFamily.{u}) :
    prodEnergy F (origin F) = 0 := by
  have hdom : (∀ i, (origin F).val i ∈ dom (F.P i).φ) ∧
      Summable (fun i => F.w i * coordShift F i ((origin F).val i)) :=
    ⟨fun i => (F.P i).o_mem, by simp [origin, coordShift_origin]⟩
  unfold prodEnergy
  rw [ite_eq_left hdom]
  simp [origin, coordShift_origin, linSum, dist_self]

private theorem prodEnergy_summable_diff (F : WeightedFamily.{u}) {x : WeightedL2 F}
    (hx : x ∈ dom (prodEnergy F)) :
    Summable (fun i : ℕ =>
      F.w i * (((F.P i).φ (x.val i)).toReal - ((F.P i).φ (F.P i).o).toReal)) := by
  obtain ⟨_, hsum⟩ := (prodEnergy_mem_dom_iff F x).1 hx
  have hsub := hsum.sub (linTerm_summable F x)
  convert hsub using 1
  ext i; unfold coordShift; ring

private theorem prodEnergy_toReal_eq_tsum (F : WeightedFamily.{u}) {x : WeightedL2 F}
    (hx : x ∈ dom (prodEnergy F)) :
    (prodEnergy F x).toReal =
      ∑' i : ℕ, F.w i * (((F.P i).φ (x.val i)).toReal - ((F.P i).φ (F.P i).o).toReal) := by
  have hdom := (prodEnergy_mem_dom_iff F x).1 hx
  unfold prodEnergy
  rw [ite_eq_left hdom, EReal.toReal_coe]
  unfold linSum
  rw [← hdom.2.tsum_sub (linTerm_summable F x)]
  refine tsum_congr fun i => by unfold coordShift; ring

private theorem prodEnergy_ge_neg_Lprod (F : WeightedFamily.{u}) (x : WeightedL2 F) :
    ((-Lprod F * dist x (origin F) : ℝ) : EReal) ≤ prodEnergy F x := by
  by_cases hx : x ∈ dom (prodEnergy F)
  · have hdom := (prodEnergy_mem_dom_iff F x).1 hx
    unfold prodEnergy
    rw [ite_eq_left hdom, EReal.coe_le_coe_iff]
    have hcs : 0 ≤ ∑' i : ℕ, F.w i * coordShift F i (x.val i) :=
      tsum_nonneg fun i => mul_nonneg (F.hw i).le (coordShift_nonneg F i (hdom.1 i))
    have hlin := linSum_le F x
    linarith
  · have htop : prodEnergy F x = ⊤ := by
      unfold prodEnergy; rw [ite_eq_right (mt (prodEnergy_mem_dom_iff F x).2 hx)]
    rw [htop]; exact le_top

private theorem prodEnergy_slope_origin_le (F : WeightedFamily.{u}) :
    metricSlope (prodEnergy F) (origin F) ≤ (Lprod F : EReal) := by
  have hdom : origin F ∈ dom (prodEnergy F) := by
    show prodEnergy F (origin F) < ⊤
    rw [prodEnergy_origin]; exact EReal.coe_lt_top 0
  rw [metricSlope, ite_eq_left hdom]
  refine max_le (EReal.coe_le_coe_iff.2 (Lprod_nonneg F)) ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hdpos : 0 < dist (origin F) y :=
    dist_pos.2 (Ne.symm (Set.mem_compl_singleton_iff.1 hy))
  rw [slopeQuotient, ite_eq_right hdpos.ne', prodEnergy_origin]
  by_cases hyd : y ∈ dom (prodEnergy F)
  · have hlb := prodEnergy_ge_neg_Lprod F y
    rw [← coe_toReal_of_mem_dom (prodEnergy_neverBot F) hyd, EReal.coe_le_coe_iff] at hlb
    rw [← coe_toReal_of_mem_dom (prodEnergy_neverBot F) hyd,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, ← EReal.coe_sub,
      (EReal.coe_strictMono.monotone.map_max).symm, ← EReal.coe_div, EReal.coe_le_coe_iff,
      div_le_iff₀ hdpos]
    rw [dist_comm] at hlb
    exact max_le (by linarith) (mul_nonneg (Lprod_nonneg F) hdpos.le)
  · have htop : prodEnergy F y = ⊤ := eq_top_iff.2 (not_lt.1 hyd)
    rw [htop]
    simp [Lprod_nonneg F]

open Classical in
/-- Extended-real nonnegative shifted coordinate energy for l.s.c. representation. -/
private noncomputable def coordShiftE (F : WeightedFamily.{u}) (i : ℕ) (a : (F.P i).X) : EReal :=
  if a ∈ dom (F.P i).φ then (coordShift F i a : EReal) else ⊤

private theorem coordShiftE_nonneg (F : WeightedFamily.{u}) (i : ℕ) (a : (F.P i).X) :
    0 ≤ coordShiftE F i a := by
  unfold coordShiftE; split_ifs with ha
  · exact EReal.coe_nonneg.2 (coordShift_nonneg F i ha)
  · exact le_top

private theorem coordShiftE_lsc (F : WeightedFamily.{u}) (i : ℕ) :
    LowerSemicontinuous (coordShiftE F i) := by
  have heq : coordShiftE F i = fun a =>
      (F.P i).φ a +
        (((F.P i).L * dist a (F.P i).o - ((F.P i).φ (F.P i).o).toReal : ℝ) : EReal) := by
    ext a
    unfold coordShiftE
    by_cases ha : a ∈ dom (F.P i).φ
    · rw [ite_eq_left ha, ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot ha, ← EReal.coe_add]
      congr 1; unfold coordShift; ring
    · have htop : (F.P i).φ a = ⊤ := eq_top_iff.2 (not_lt.1 ha)
      rw [ite_eq_right ha, htop, EReal.top_add_coe]
  rw [heq]
  intro a c hc
  induction c with
  | bot => exact Filter.Eventually.of_forall fun _ => bot_lt_iff_ne_bot.2 (by
      rw [← heq]; exact ne_bot_of_gt (lt_of_le_of_lt bot_le
        (lt_of_lt_of_le (EReal.bot_lt_coe 0) (coordShiftE_nonneg F i _))))
  | top => exact False.elim (not_top_lt hc)
  | coe r =>
    let g : (F.P i).X → ℝ := fun b =>
      (F.P i).L * dist b (F.P i).o - ((F.P i).φ (F.P i).o).toReal
    have hg_cont : Continuous g := by
      dsimp only [g]; fun_prop
    have hc' : (r : EReal) < (F.P i).φ a + (g a : EReal) := hc
    by_cases ha : a ∈ dom (F.P i).φ
    · have hga : r < ((F.P i).φ a).toReal + g a := by
        rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot ha, ← EReal.coe_add,
          EReal.coe_lt_coe_iff] at hc'
        exact hc'
      set ε : ℝ := (((F.P i).φ a).toReal + g a - r) / 2
      have hε : 0 < ε := half_pos (by linarith)
      have hφ_ev : ∀ᶠ b in 𝓝 a, (((F.P i).φ a).toReal - ε : ℝ) < (F.P i).φ b :=
        (F.P i).properLSC.lsc a (((F.P i).φ a).toReal - ε : ℝ) (by
          show ((((F.P i).φ a).toReal - ε : ℝ) : EReal) < (F.P i).φ a
          conv_rhs => rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot ha]
          rw [EReal.coe_lt_coe_iff]
          linarith)
      have hg_ev : ∀ᶠ b in 𝓝 a, g a - ε < g b :=
        (hg_cont.tendsto a).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [hφ_ev, hg_ev] with b hφb hgb
      show (r : EReal) < (F.P i).φ b + (g b : EReal)
      by_cases hb : b ∈ dom (F.P i).φ
      · rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot hb, EReal.coe_lt_coe_iff] at hφb
        rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot hb, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]
        dsimp only [ε] at hφb hgb; linarith
      · have htop : (F.P i).φ b = ⊤ := eq_top_iff.2 (not_lt.1 hb)
        rw [htop, EReal.top_add_coe]; exact EReal.coe_lt_top r
    · have hφ_ev : ∀ᶠ b in 𝓝 a, ((r - g a + 1 : ℝ) : EReal) < (F.P i).φ b :=
        (F.P i).properLSC.lsc a ((r - g a + 1 : ℝ) : EReal) (by
          show ((r - g a + 1 : ℝ) : EReal) < (F.P i).φ a
          have htop : (F.P i).φ a = ⊤ := eq_top_iff.2 (not_lt.1 ha)
          rw [htop]; exact EReal.coe_lt_top _)
      have hg_ev : ∀ᶠ b in 𝓝 a, g a - 1 < g b :=
        (hg_cont.tendsto a).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [hφ_ev, hg_ev] with b hφb hgb
      show (r : EReal) < (F.P i).φ b + (g b : EReal)
      by_cases hb : b ∈ dom (F.P i).φ
      · rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot hb, EReal.coe_lt_coe_iff] at hφb
        rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot hb, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]
        linarith
      · have htop : (F.P i).φ b = ⊤ := eq_top_iff.2 (not_lt.1 hb)
        rw [htop, EReal.top_add_coe]; exact EReal.coe_lt_top r

/-- Lower semicontinuity of `prodEnergy F` as a supremum of finite l.s.c. sums minus
the continuous correction `linSum F`. -/
private theorem prodEnergy_lsc (F : WeightedFamily.{u}) :
    LowerSemicontinuous (prodEnergy F) := by
  let S : ℕ → WeightedL2 F → EReal := fun M x =>
    ∑ i ∈ Finset.range M, ((F.w i : ℝ) : EReal) * coordShiftE F i (x.val i)
  have hterm_lsc : ∀ i, LowerSemicontinuous (fun x : WeightedL2 F =>
      ((F.w i : ℝ) : EReal) * coordShiftE F i (x.val i)) := by
    intro i x c hc
    have hcomp : LowerSemicontinuous (fun y : WeightedL2 F => coordShiftE F i (y.val i)) :=
      (coordShiftE_lsc F i).comp (continuous_eval i)
    induction c with
    | bot =>
      exact Filter.Eventually.of_forall fun y =>
        lt_of_lt_of_le (EReal.bot_lt_coe 0)
          (mul_nonneg (EReal.coe_nonneg.2 (F.hw i).le) (coordShiftE_nonneg F i (y.val i)))
    | top => exact False.elim (not_top_lt hc)
    | coe r =>
      have hc' : (r : EReal) < ((F.w i : ℝ) : EReal) * coordShiftE F i (x.val i) := hc
      have hlt : ((r / F.w i : ℝ) : EReal) < coordShiftE F i (x.val i) := by
        by_cases htop : coordShiftE F i (x.val i) = ⊤
        · rw [htop]; exact EReal.coe_lt_top _
        · have hnb : coordShiftE F i (x.val i) ≠ ⊥ :=
            ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (coordShiftE_nonneg F i (x.val i)))
          have hcoe : ((coordShiftE F i (x.val i)).toReal : EReal) = coordShiftE F i (x.val i) :=
            EReal.coe_toReal htop hnb
          rw [← hcoe, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hc'
          rw [← hcoe, EReal.coe_lt_coe_iff]
          exact (div_lt_iff₀ (F.hw i)).2 (by linarith)
      filter_upwards [hcomp x ((r / F.w i : ℝ) : EReal) hlt] with y hy
      have hy' : ((r / F.w i : ℝ) : EReal) < coordShiftE F i (y.val i) := hy
      show (r : EReal) < ((F.w i : ℝ) : EReal) * coordShiftE F i (y.val i)
      by_cases htop : coordShiftE F i (y.val i) = ⊤
      · rw [htop, EReal.coe_mul_top_of_pos (F.hw i)]; exact EReal.coe_lt_top r
      · have hnb : coordShiftE F i (y.val i) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (coordShiftE_nonneg F i (y.val i)))
        have hcoe : ((coordShiftE F i (y.val i)).toReal : EReal) = coordShiftE F i (y.val i) :=
          EReal.coe_toReal htop hnb
        rw [← hcoe, EReal.coe_lt_coe_iff] at hy'
        rw [← hcoe, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
        have := (div_lt_iff₀ (F.hw i)).1 hy'
        linarith
  have hS_lsc : ∀ M, LowerSemicontinuous (S M) := by
    intro M
    induction M with
    | zero =>
      have : S 0 = fun _ => 0 := by ext x; simp [S]
      rw [this]; exact lowerSemicontinuous_const
    | succ M ih =>
      have hsucc : S (M + 1) = fun x =>
          S M x + ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M) := by
        ext x; simp [S, Finset.sum_range_succ]
      rw [hsucc]
      intro x c hc
      have hnonneg1 : ∀ y : WeightedL2 F, (0 : EReal) ≤ S M y := fun y =>
        Finset.sum_nonneg fun i _ =>
          mul_nonneg (EReal.coe_nonneg.2 (F.hw i).le) (coordShiftE_nonneg F i (y.val i))
      have hnonneg2 : ∀ y : WeightedL2 F,
          (0 : EReal) ≤ ((F.w M : ℝ) : EReal) * coordShiftE F M (y.val M) :=
        fun y => mul_nonneg (EReal.coe_nonneg.2 (F.hw M).le) (coordShiftE_nonneg F M (y.val M))
      induction c with
      | bot =>
        exact Filter.Eventually.of_forall fun y =>
          lt_of_lt_of_le (EReal.bot_lt_coe 0) (add_nonneg (hnonneg1 y) (hnonneg2 y))
      | top => exact False.elim (not_top_lt hc)
      | coe r =>
        have hc' : (r : EReal) <
            S M x + ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M) := hc
        by_cases h1 : S M x = ⊤
        · filter_upwards [ih x (r : EReal) (by
            show (r : EReal) < S M x; rw [h1]; exact EReal.coe_lt_top r)] with y hy
          exact lt_of_lt_of_le hy (le_add_of_nonneg_right (hnonneg2 y))
        · by_cases h2 : ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M) = ⊤
          · filter_upwards [hterm_lsc M x (r : EReal) (by
              show (r : EReal) < ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M)
              rw [h2]; exact EReal.coe_lt_top r)] with y hy
            exact lt_of_lt_of_le hy (le_add_of_nonneg_left (hnonneg1 y))
          · have hnb1 : S M x ≠ ⊥ :=
              ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnonneg1 x))
            have hnb2 : ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M) ≠ ⊥ :=
              ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hnonneg2 x))
            have hcoe1 := EReal.coe_toReal h1 hnb1
            have hcoe2 := EReal.coe_toReal h2 hnb2
            rw [← hcoe1, ← hcoe2, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc'
            set ε : ℝ := ((S M x).toReal +
              (((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M)).toReal - r) / 2
            have hε : 0 < ε := half_pos (by linarith)
            have hev1 := ih x (((S M x).toReal - ε : ℝ) : EReal) (by
              show (((S M x).toReal - ε : ℝ) : EReal) < S M x
              conv_rhs => rw [← hcoe1]
              rw [EReal.coe_lt_coe_iff]; linarith)
            let tM : EReal := ((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M)
            have hev2 := hterm_lsc M x (((tM.toReal - ε : ℝ) : EReal)) (by
              show ((tM.toReal - ε : ℝ) : EReal) < tM
              conv_rhs => dsimp only [tM]; rw [← hcoe2]
              rw [EReal.coe_lt_coe_iff]; linarith)
            filter_upwards [hev1, hev2] with y hy1 hy2
            have hsum_gt : (((S M x).toReal - ε +
                (((((F.w M : ℝ) : EReal) * coordShiftE F M (x.val M)).toReal - ε)) : ℝ) : EReal) <
                S M y + ((F.w M : ℝ) : EReal) * coordShiftE F M (y.val M) := by
              rw [EReal.coe_add]
              exact EReal.add_lt_add hy1 hy2
            refine lt_of_le_of_lt ?_ hsum_gt
            rw [EReal.coe_le_coe_iff]; dsimp only [ε]; linarith
  have hsup_lsc : LowerSemicontinuous (fun x => ⨆ M : ℕ, S M x) :=
    lowerSemicontinuous_iSup hS_lsc
  have hrepr : ∀ x : WeightedL2 F,
      prodEnergy F x = (⨆ M : ℕ, S M x) + ((-linSum F x : ℝ) : EReal) := by
    intro x
    by_cases hdom : ∀ i, x.val i ∈ dom (F.P i).φ
    · have hSM : ∀ M, S M x = ((∑ i ∈ Finset.range M, F.w i * coordShift F i (x.val i) : ℝ) :
          EReal) := fun M => by
        induction M with
        | zero => simp [S]
        | succ M ih =>
          simp only [S, Finset.sum_range_succ] at ih ⊢
          rw [ih]
          unfold coordShiftE
          rw [ite_eq_left (hdom M), ← EReal.coe_mul, ← EReal.coe_add]
      by_cases hsum : Summable (fun i => F.w i * coordShift F i (x.val i))
      · unfold prodEnergy
        rw [ite_eq_left ⟨hdom, hsum⟩]
        have hsup_eq : (⨆ M : ℕ, S M x) =
            ((∑' i : ℕ, F.w i * coordShift F i (x.val i) : ℝ) : EReal) := by
          refine le_antisymm ?_ ?_
          · refine iSup_le fun M => ?_
            rw [hSM M, EReal.coe_le_coe_iff]
            exact hsum.sum_le_tsum (Finset.range M)
              (fun i _ => mul_nonneg (F.hw i).le (coordShift_nonneg F i (hdom i)))
          · refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
            induction c with
            | bot => exact bot_le
            | top => exact False.elim (not_top_lt hc)
            | coe r =>
              rw [EReal.coe_lt_coe_iff] at hc
              obtain ⟨M, hM⟩ := (hsum.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds hc)).exists
              exact le_trans (EReal.coe_le_coe_iff.2 hM.le)
                ((hSM M).symm ▸ le_iSup (fun m => S m x) M)
        rw [hsup_eq, ← EReal.coe_add, sub_eq_add_neg]
      · unfold prodEnergy
        rw [ite_eq_right (fun h => hsum h.2)]
        have hsup_top : (⨆ M : ℕ, S M x) = ⊤ := by
          rw [eq_top_iff]
          refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
          induction c with
          | bot => exact bot_le
          | top => exact False.elim (not_top_lt hc)
          | coe r =>
            have hex : ∃ M : ℕ, r < ∑ i ∈ Finset.range M, F.w i * coordShift F i (x.val i) := by
              by_contra hall
              push Not at hall
              exact hsum (summable_of_sum_range_le
                (fun i => mul_nonneg (F.hw i).le (coordShift_nonneg F i (hdom i))) hall)
            obtain ⟨M, hM⟩ := hex
            exact le_trans (EReal.coe_le_coe_iff.2 hM.le)
              ((hSM M).symm ▸ le_iSup (fun m => S m x) M)
        rw [hsup_top, EReal.top_add_coe]
    · unfold prodEnergy
      rw [ite_eq_right (fun h => hdom h.1)]
      push Not at hdom
      obtain ⟨j, hj⟩ := hdom
      have htop : S (j + 1) x = ⊤ := by
        dsimp only [S]
        have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_self j)
        rw [← Finset.add_sum_erase _ _ hmem]
        have hj_top : ((F.w j : ℝ) : EReal) * coordShiftE F j (x.val j) = ⊤ := by
          unfold coordShiftE; rw [ite_eq_right hj, EReal.coe_mul_top_of_pos (F.hw j)]
        rw [hj_top]
        have hrest_nb : (∑ i ∈ (Finset.range (j + 1)).erase j,
            ((F.w i : ℝ) : EReal) * coordShiftE F i (x.val i)) ≠ ⊥ := by
          refine ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) ?_)
          exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (EReal.coe_nonneg.2 (F.hw i).le) (coordShiftE_nonneg F i (x.val i))
        exact EReal.top_add_of_ne_bot hrest_nb
      have hsup_top : (⨆ M : ℕ, S M x) = ⊤ :=
        top_unique (htop ▸ le_iSup (fun m => S m x) (j + 1))
      rw [hsup_top, EReal.top_add_coe]
  intro x c hc
  rw [hrepr x] at hc
  induction c with
  | bot =>
    exact Filter.Eventually.of_forall fun y =>
      bot_lt_iff_ne_bot.2 (prodEnergy_neverBot F y)
  | top => exact False.elim (not_top_lt hc)
  | coe r =>
    have hc' : (r : EReal) < (⨆ M : ℕ, S M x) + ((-linSum F x : ℝ) : EReal) := hc
    have hsup_nonneg : ∀ y, (0 : EReal) ≤ ⨆ M : ℕ, S M y := fun y =>
      le_iSup_of_le 0 (by simp [S])
    by_cases htop : (⨆ M : ℕ, S M x) = ⊤
    · have h1 := hsup_lsc x ((r + linSum F x + 1 : ℝ) : EReal)
        (by
          show ((r + linSum F x + 1 : ℝ) : EReal) < ⨆ M : ℕ, S M x
          rw [htop]; exact EReal.coe_lt_top _)
      have h2 : ∀ᶠ y in 𝓝 x, linSum F y < linSum F x + 1 :=
        ((continuous_linSum F).tendsto x).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [h1, h2] with y hy1 hy2
      have hy1' : ((r + linSum F x + 1 : ℝ) : EReal) < ⨆ M : ℕ, S M y := hy1
      show (r : EReal) < prodEnergy F y
      rw [hrepr y]
      by_cases hy_top : (⨆ M : ℕ, S M y) = ⊤
      · rw [hy_top, EReal.top_add_coe]; exact EReal.coe_lt_top r
      · have hy_nb : (⨆ M : ℕ, S M y) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hsup_nonneg y))
        have hcoe := EReal.coe_toReal hy_top hy_nb
        rw [← hcoe, EReal.coe_lt_coe_iff] at hy1'
        rw [← hcoe, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
    · have hnb : (⨆ M : ℕ, S M x) ≠ ⊥ :=
        ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hsup_nonneg x))
      have hcoe := EReal.coe_toReal htop hnb
      rw [← hcoe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc'
      set ε : ℝ := ((⨆ M : ℕ, S M x).toReal + (-linSum F x) - r) / 2
      have hε : 0 < ε := half_pos (by linarith)
      have h1 := hsup_lsc x (((⨆ M : ℕ, S M x).toReal - ε : ℝ) : EReal)
        (by
          show ((((⨆ M : ℕ, S M x).toReal - ε : ℝ) : EReal)) < ⨆ M : ℕ, S M x
          conv_rhs => rw [← hcoe]
          rw [EReal.coe_lt_coe_iff]; linarith)
      have h2 : ∀ᶠ y in 𝓝 x, -linSum F x - ε < -linSum F y :=
        (((continuous_linSum F).neg).tendsto x).eventually
          (Ioi_mem_nhds (by show -linSum F x - ε < -linSum F x; linarith))
      filter_upwards [h1, h2] with y hy1 hy2
      have hy1' : (((⨆ M : ℕ, S M x).toReal - ε : ℝ) : EReal) < ⨆ M : ℕ, S M y := hy1
      show (r : EReal) < prodEnergy F y
      rw [hrepr y]
      by_cases hy_top : (⨆ M : ℕ, S M y) = ⊤
      · rw [hy_top, EReal.top_add_coe]; exact EReal.coe_lt_top r
      · have hy_nb : (⨆ M : ℕ, S M y) ≠ ⊥ :=
          ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hsup_nonneg y))
        have hy_coe := EReal.coe_toReal hy_top hy_nb
        rw [← hy_coe, EReal.coe_lt_coe_iff] at hy1'
        rw [← hy_coe, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        dsimp only [ε] at hy1' hy2; linarith

/-- `MSConvex (prodEnergy F) 0` on `WeightedL2 F` via coordinatewise convexity geodesics. -/
private theorem prodEnergy_msConvex (F : WeightedFamily.{u}) :
    MSConvex (prodEnergy F) 0 := by
  intro x hx y hy
  have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
  have hy_dom := (prodEnergy_mem_dom_iff F y).1 hy
  let γi : ∀ i, ℝ → (F.P i).X := fun i =>
    Classical.choose ((F.P i).convex (x.val i) (hx_dom.1 i) (y.val i) (hy_dom.1 i))
  have hγi : ∀ i, IsGeodesicBetween (γi i) (x.val i) (y.val i) ∧
      EndpointInequality (F.P i).φ 0 (γi i) :=
    fun i => Classical.choose_spec
      ((F.P i).convex (x.val i) (hx_dom.1 i) (y.val i) (hy_dom.1 i))
  let γ : ℝ → WeightedL2 F := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then
      ⟨fun i => γi i s, by
        refine Summable.of_nonneg_of_le
          (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
          (((dist_sq_summable x y).mul_left 2).add (x.bdd.mul_left 2))
        have h1 := dist_triangle (γi i s) (x.val i) (F.P i).o
        have h2 := (hγi i).1.1.dist_eq s hs 0 zero_mem_unit
        rw [(hγi i).1.2.1, (hγi i).1.2.2, zero_sub, abs_neg, abs_of_nonneg hs.1] at h2
        have h3 : s * dist (x.val i) (y.val i) ≤ dist (x.val i) (y.val i) :=
          mul_le_of_le_one_left dist_nonneg hs.2
        have htri : dist (γi i s) (F.P i).o ≤
            dist (x.val i) (y.val i) + dist (x.val i) (F.P i).o := by linarith
        have hsq : dist (γi i s) (F.P i).o ^ 2 ≤
            2 * dist (x.val i) (y.val i) ^ 2 + 2 * dist (x.val i) (F.P i).o ^ 2 := by
          nlinarith [sq_nonneg (dist (x.val i) (y.val i) - dist (x.val i) (F.P i).o),
            dist_nonneg (x := γi i s) (y := (F.P i).o)]
        have hw := (F.hw i).le
        nlinarith⟩
    else x
  have hγ0 : γ 0 = x := by
    ext i; simp only [γ, dite_eq_left zero_mem_unit]; exact (hγi i).1.2.1
  have hγ1 : γ 1 = y := by
    ext i; simp only [γ, dite_eq_left one_mem_unit]; exact (hγi i).1.2.2
  refine ⟨γ, ⟨⟨fun s hs t ht => ?_⟩, hγ0, hγ1⟩, fun _ _ s hs => ?_⟩
  · rw [hγ0, hγ1]
    have hsq : dist (γ s) (γ t) ^ 2 = (|t - s| * dist x y) ^ 2 := by
      rw [dist_sq, mul_pow, dist_sq, ← tsum_mul_left]
      refine tsum_congr fun i => ?_
      simp only [γ, dite_eq_left hs, dite_eq_left ht]
      have h := (hγi i).1.1.dist_eq s hs t ht
      rw [(hγi i).1.2.1, (hγi i).1.2.2] at h
      rw [h, mul_pow]; ring
    exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
  · rw [hγ0, hγ1]
    simp only [zero_div, zero_mul, sub_zero]
    have hdom_i : ∀ i, (γ s).val i ∈ dom (F.P i).φ := fun i => by
      simp only [γ, dite_eq_left hs]
      have h0d : γi i 0 ∈ dom (F.P i).φ := by rw [(hγi i).1.2.1]; exact hx_dom.1 i
      have h1d : γi i 1 ∈ dom (F.P i).φ := by rw [(hγi i).1.2.2]; exact hy_dom.1 i
      exact endpointInequality_mem_dom (hγi i).2 h0d h1d hs
    have hcv_i : ∀ i,
        ((F.P i).φ ((γ s).val i)).toReal - ((F.P i).φ (F.P i).o).toReal ≤
          (1 - s) * (((F.P i).φ (x.val i)).toReal - ((F.P i).φ (F.P i).o).toReal) +
          s * (((F.P i).φ (y.val i)).toReal - ((F.P i).φ (F.P i).o).toReal) := by
      intro i
      simp only [γ, dite_eq_left hs]
      have h0d : γi i 0 ∈ dom (F.P i).φ := by rw [(hγi i).1.2.1]; exact hx_dom.1 i
      have h1d : γi i 1 ∈ dom (F.P i).φ := by rw [(hγi i).1.2.2]; exact hy_dom.1 i
      have hcv := endpointInequality_toReal_le (hγi i).2 (F.P i).properLSC.neverBot h0d h1d hs
      rw [(hγi i).1.2.1, (hγi i).1.2.2] at hcv
      simp only [zero_div, zero_mul, sub_zero] at hcv
      linarith
    have hsum_cs : Summable (fun i => F.w i * coordShift F i ((γ s).val i)) := by
      refine Summable.of_nonneg_of_le
        (fun i => mul_nonneg (F.hw i).le (coordShift_nonneg F i (hdom_i i))) (fun i => ?_)
        (((hx_dom.2.mul_left (1 - s)).add (hy_dom.2.mul_left s)).add (linTerm_summable F (γ s)))
      have h1 := hcv_i i
      have hLx : 0 ≤ (1 - s) * ((F.P i).L * dist (x.val i) (F.P i).o) :=
        mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg (F.P i).L_nonneg dist_nonneg)
      have hLy : 0 ≤ s * ((F.P i).L * dist (y.val i) (F.P i).o) :=
        mul_nonneg hs.1 (mul_nonneg (F.P i).L_nonneg dist_nonneg)
      have hw := (F.hw i).le
      unfold coordShift at *; nlinarith
    have hγs_dom : γ s ∈ dom (prodEnergy F) := (prodEnergy_mem_dom_iff F (γ s)).2 ⟨hdom_i, hsum_cs⟩
    rw [← coe_toReal_of_mem_dom (prodEnergy_neverBot F) hγs_dom, EReal.coe_le_coe_iff,
      prodEnergy_toReal_eq_tsum F hγs_dom, prodEnergy_toReal_eq_tsum F hx,
      prodEnergy_toReal_eq_tsum F hy, ← tsum_mul_left, ← tsum_mul_left]
    have hsum_rhs := ((prodEnergy_summable_diff F hx).mul_left (1 - s)).add
      ((prodEnergy_summable_diff F hy).mul_left s)
    rw [← ((prodEnergy_summable_diff F hx).mul_left (1 - s)).tsum_add
      ((prodEnergy_summable_diff F hy).mul_left s)]
    refine (prodEnergy_summable_diff F hγs_dom).tsum_le_tsum (fun i => ?_) hsum_rhs
    have hw := (F.hw i).le
    have h1 := hcv_i i
    nlinarith

/-- Coordinatewise exact minimizing-movement steps assemble into an exact step of
`prodEnergy F` on `WeightedL2 F`. -/
private theorem prodEnergy_exists_step_of_coords (F : WeightedFamily.{u}) {τ : ℝ} (hτ : 0 < τ)
    {x : WeightedL2 F} (hx : x ∈ dom (prodEnergy F))
    (yi : ∀ i, (F.P i).X) (hyi : ∀ i, IsMMStep (F.P i).φ τ (x.val i) (yi i)) :
    ∃ y : WeightedL2 F, (∀ i, y.val i = yi i) ∧ IsMMStep (prodEnergy F) τ x y := by
  have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
  have hyi_dom : ∀ i, yi i ∈ dom (F.P i).φ := fun i => (hyi i).mem_dom hτ (hx_dom.1 i)
  have hdisp_sq : ∀ i, dist (x.val i) (yi i) ^ 2 ≤
      4 * τ * coordShift F i (x.val i) + 4 * τ ^ 2 * (F.P i).L ^ 2 := by
    intro i
    have hstep := hyi i (x.val i)
    unfold mmFunctional at hstep
    rw [dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero,
      ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hyi_dom i),
      ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hx_dom.1 i),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    have hcs_y := coordShift_nonneg F i (hyi_dom i)
    have htri := dist_triangle (yi i) (x.val i) (F.P i).o
    rw [dist_comm (yi i) (x.val i)] at htri
    have hyoung : (F.P i).L * dist (x.val i) (yi i) ≤
        dist (x.val i) (yi i) ^ 2 / (4 * τ) + τ * (F.P i).L ^ 2 := by
      have hsq : 0 ≤ (dist (x.val i) (yi i) / (2 * Real.sqrt τ) -
          Real.sqrt τ * (F.P i).L) ^ 2 := sq_nonneg _
      have hsq_exp : (dist (x.val i) (yi i) / (2 * Real.sqrt τ) -
          Real.sqrt τ * (F.P i).L) ^ 2 =
          dist (x.val i) (yi i) ^ 2 / (4 * τ) - (F.P i).L * dist (x.val i) (yi i) +
          τ * (F.P i).L ^ 2 := by
        have hrt : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
        have hrt2 : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
        field_simp [hrt]; rw [hrt2]; ring
      linarith
    have hsplit : dist (x.val i) (yi i) ^ 2 / (2 * τ) =
        dist (x.val i) (yi i) ^ 2 / (4 * τ) + dist (x.val i) (yi i) ^ 2 / (4 * τ) := by
      field_simp; ring
    have hdiv : dist (x.val i) (yi i) ^ 2 / (4 * τ) ≤
        coordShift F i (x.val i) + τ * (F.P i).L ^ 2 := by
      unfold coordShift at hcs_y ⊢
      nlinarith [(F.P i).L_nonneg, htri, hyoung, hsplit, hstep, hcs_y]
    have := (div_le_iff₀ (by positivity : 0 < 4 * τ)).1 hdiv
    linarith
  have hsum_step : Summable (fun i => F.w i * dist (x.val i) (yi i) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
      ((hx_dom.2.mul_left (4 * τ)).add (F.hwL.mul_left (4 * τ ^ 2)))
    have hw := (F.hw i).le
    have h1 := hdisp_sq i
    nlinarith
  have hy_bdd : Summable (fun i => F.w i * dist (yi i) (F.P i).o ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
      ((hsum_step.mul_left 2).add (x.bdd.mul_left 2))
    have htri := dist_triangle (yi i) (x.val i) (F.P i).o
    rw [dist_comm (yi i) (x.val i)] at htri
    have hsq : dist (yi i) (F.P i).o ^ 2 ≤
        2 * dist (x.val i) (yi i) ^ 2 + 2 * dist (x.val i) (F.P i).o ^ 2 := by
      nlinarith [sq_nonneg (dist (x.val i) (yi i) - dist (x.val i) (F.P i).o),
        dist_nonneg (x := yi i) (y := (F.P i).o)]
    have hw := (F.hw i).le
    nlinarith
  let y : WeightedL2 F := ⟨yi, hy_bdd⟩
  have hy_cs : Summable (fun i => F.w i * coordShift F i (y.val i)) := by
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (coordShift_nonneg F i (hyi_dom i))) (fun i => ?_)
      (hx_dom.2.add (linTerm_summable F y))
    have hstep := hyi i (x.val i)
    unfold mmFunctional at hstep
    rw [dist_self, zero_pow two_ne_zero, zero_div, EReal.coe_zero, add_zero,
      ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hyi_dom i),
      ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hx_dom.1 i),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    have hd0 : 0 ≤ dist (x.val i) (yi i) ^ 2 / (2 * τ) := by positivity
    have hLx : 0 ≤ (F.P i).L * dist (x.val i) (F.P i).o :=
      mul_nonneg (F.P i).L_nonneg dist_nonneg
    have hw := (F.hw i).le
    unfold coordShift; dsimp only [y]; nlinarith
  have hy_dom : y ∈ dom (prodEnergy F) := (prodEnergy_mem_dom_iff F y).2 ⟨hyi_dom, hy_cs⟩
  refine ⟨y, fun _ => rfl, fun z => ?_⟩
  by_cases hz : z ∈ dom (prodEnergy F)
  · have hz_dom := (prodEnergy_mem_dom_iff F z).1 hz
    unfold mmFunctional
    rw [← coe_toReal_of_mem_dom (prodEnergy_neverBot F) hy_dom,
      ← coe_toReal_of_mem_dom (prodEnergy_neverBot F) hz,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      prodEnergy_toReal_eq_tsum F hy_dom, prodEnergy_toReal_eq_tsum F hz,
      dist_sq x y, dist_sq x z,
      div_eq_mul_inv, div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
    have hsum_l := (prodEnergy_summable_diff F hy_dom).add
      ((dist_sq_summable x y).mul_right (2 * τ)⁻¹)
    have hsum_r := (prodEnergy_summable_diff F hz).add
      ((dist_sq_summable x z).mul_right (2 * τ)⁻¹)
    rw [← (prodEnergy_summable_diff F hy_dom).tsum_add
        ((dist_sq_summable x y).mul_right (2 * τ)⁻¹),
      ← (prodEnergy_summable_diff F hz).tsum_add
        ((dist_sq_summable x z).mul_right (2 * τ)⁻¹)]
    refine hsum_l.tsum_le_tsum (fun i => ?_) hsum_r
    have hstep := hyi i (z.val i)
    unfold mmFunctional at hstep
    rw [← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hyi_dom i),
      ← coe_toReal_of_mem_dom (F.P i).properLSC.neverBot (hz_dom.1 i),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    have hw := (F.hw i).le
    dsimp only [y]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    have h1 : F.w i * dist (x.val i) (yi i) ^ 2 / (2 * τ) =
        F.w i * (dist (x.val i) (yi i) ^ 2 / (2 * τ)) := by ring
    have h2 : F.w i * dist (x.val i) (z.val i) ^ 2 / (2 * τ) =
        F.w i * (dist (x.val i) (z.val i) ^ 2 / (2 * τ)) := by ring
    rw [h1, h2]
    nlinarith
  · have htop : prodEnergy F z = ⊤ := by
      unfold prodEnergy; rw [ite_eq_right (mt (prodEnergy_mem_dom_iff F z).2 hz)]
    unfold mmFunctional; rw [htop, EReal.top_add_coe]; exact le_top

/-- Coordinatewise `EVI₀` flow on `WeightedL2 F`. -/
private theorem prodEnergy_exists_eviFlow (F : WeightedFamily.{u}) :
    ∃ S : ℝ → WeightedL2 F → WeightedL2 F,
      IsEVIFlow (prodEnergy F) 0 (dom (prodEnergy F)) S ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ dom (prodEnergy F), ∀ i : ℕ,
        (S t x).val i = (F.P i).S t (x.val i) := by
  classical
  have hS0_dist : ∀ i, ∀ t : ℝ, 0 ≤ t →
      dist ((F.P i).S t (F.P i).o) (F.P i).o ≤ t * (F.P i).L := by
    intro i t ht
    have hcoe : ((F.P i).L : EReal) = metricSlope (F.P i).φ (F.P i).o :=
      EReal.coe_toReal (F.P i).slope_fin.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg (F.P i).φ (F.P i).o)).ne'
    have h := ((F.P i).flow.solution _ (F.P i).o_mem).dist_le_of_slope
      (F.P i).properLSC.neverBot le_rfl
      (by rw [(F.P i).flow.map_zero _ (F.P i).o_mem]; exact (F.P i).flow.startsAt _ (F.P i).o_mem)
      (by rw [(F.P i).flow.map_zero _ (F.P i).o_mem]; exact (F.P i).o_mem)
      (by rw [(F.P i).flow.map_zero _ (F.P i).o_mem, hcoe]) le_rfl ht
    simpa [(F.P i).flow.map_zero _ (F.P i).o_mem] using h
  have hdist_push : ∀ i, ∀ t : ℝ, 0 ≤ t → ∀ a ∈ dom (F.P i).φ,
      dist ((F.P i).S t a) (F.P i).o ≤ dist a (F.P i).o + t * (F.P i).L := by
    intro i t ht a ha
    have htri := dist_triangle ((F.P i).S t a) ((F.P i).S t (F.P i).o) (F.P i).o
    have hc := evi_flow_contraction (F.P i).flow ha (F.P i).o_mem ht
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hc
    linarith [hS0_dist i t ht]
  have hpush_bdd : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ dom (prodEnergy F),
      Summable (fun i => F.w i * dist ((F.P i).S t (x.val i)) (F.P i).o ^ 2) := by
    intro t ht x hx
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (sq_nonneg _)) (fun i => ?_)
      ((x.bdd.mul_left 2).add (F.hwL.mul_left (2 * t ^ 2)))
    have hd := hdist_push i t ht (x.val i) (hx_dom.1 i)
    have hsq : dist ((F.P i).S t (x.val i)) (F.P i).o ^ 2 ≤
        2 * dist (x.val i) (F.P i).o ^ 2 + 2 * t ^ 2 * (F.P i).L ^ 2 := by
      nlinarith [sq_nonneg (dist (x.val i) (F.P i).o - t * (F.P i).L),
        dist_nonneg (x := (F.P i).S t (x.val i)) (y := (F.P i).o)]
    have hw := (F.hw i).le
    nlinarith
  let S : ℝ → WeightedL2 F → WeightedL2 F := fun t x =>
    if h : 0 ≤ t ∧ x ∈ dom (prodEnergy F) then
      ⟨fun i => (F.P i).S t (x.val i), hpush_bdd t h.1 x h.2⟩
    else x
  have hS_val : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : WeightedL2 F}, x ∈ dom (prodEnergy F) →
      ∀ i, (S t x).val i = (F.P i).S t (x.val i) := by
    intro t ht x hx i
    simp only [S, dite_eq_left (⟨ht, hx⟩ : 0 ≤ t ∧ x ∈ dom (prodEnergy F))]
  have hcoordShift_flow : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : WeightedL2 F}, x ∈ dom (prodEnergy F) →
      ∀ i, coordShift F i ((F.P i).S t (x.val i)) ≤
        coordShift F i (x.val i) + t * (F.P i).L ^ 2 := by
    intro t ht x hx i
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    have hφ_le : ((F.P i).φ ((F.P i).S t (x.val i))).toReal ≤ ((F.P i).φ (x.val i)).toReal := by
      rcases eq_or_lt_of_le ht with rfl | htpos
      · rw [(F.P i).flow.map_zero _ (hx_dom.1 i)]
      · exact ((F.P i).flow.solution _ (hx_dom.1 i)).energy_le_initial
          (F.P i).properLSC.neverBot (F.P i).properLSC.lsc
          ((F.P i).flow.startsAt _ (hx_dom.1 i)) (hx_dom.1 i) htpos
    have hd := hdist_push i t ht (x.val i) (hx_dom.1 i)
    unfold coordShift
    nlinarith [(F.P i).L_nonneg]
  have hmaps : ∀ t : ℝ, 0 ≤ t → MapsTo (S t) (dom (prodEnergy F)) (dom (prodEnergy F)) := by
    intro t ht x hx
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    rw [prodEnergy_mem_dom_iff]
    refine ⟨fun i => by rw [hS_val ht hx i]; exact (F.P i).flow.mapsTo t ht (hx_dom.1 i), ?_⟩
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (F.hw i).le (coordShift_nonneg F i
        (by rw [hS_val ht hx i]; exact (F.P i).flow.mapsTo t ht (hx_dom.1 i))))
      (fun i => ?_) (hx_dom.2.add (F.hwL.mul_left t))
    rw [hS_val ht hx i]
    have h1 := hcoordShift_flow ht hx i
    have hw := (F.hw i).le
    nlinarith
  have hmap_zero : ∀ x ∈ dom (prodEnergy F), S 0 x = x := by
    intro x hx
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    ext i
    rw [hS_val le_rfl hx i, (F.P i).flow.map_zero _ (hx_dom.1 i)]
  have hsemi : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x ∈ dom (prodEnergy F),
      S (s + t) x = S s (S t x) := by
    intro s t hs ht x hx
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    ext i
    rw [hS_val (add_nonneg hs ht) hx i, hS_val hs (hmaps t ht hx) i, hS_val ht hx i,
      (F.P i).flow.semigroup s t hs ht _ (hx_dom.1 i)]
  have hcontr : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ dom (prodEnergy F), ∀ y ∈ dom (prodEnergy F),
      dist (S t x) (S t y) ≤ dist x y := by
    intro t ht x hx y hy
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    have hy_dom := (prodEnergy_mem_dom_iff F y).1 hy
    have hsq : dist (S t x) (S t y) ^ 2 ≤ dist x y ^ 2 := by
      rw [dist_sq, dist_sq]
      refine (dist_sq_summable (S t x) (S t y)).tsum_le_tsum (fun i => ?_)
        (dist_sq_summable x y)
      rw [hS_val ht hx i, hS_val ht hy i]
      have hc := evi_flow_contraction (F.P i).flow (hx_dom.1 i) (hy_dom.1 i) ht
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hc
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hc 2) (F.hw i).le
    exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
  have hstarts : ∀ x ∈ dom (prodEnergy F), StartsAt (fun t => S t x) x := by
    intro x hx
    have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
    unfold StartsAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    let Mmaj : ℕ → ℝ := fun i => F.w i * (6 * dist (x.val i) (F.P i).o ^ 2 + 4 * (F.P i).L ^ 2)
    have hMmaj_sum : Summable Mmaj := by
      convert (x.bdd.mul_left 6).add (F.hwL.mul_left 4) using 1
      ext i; dsimp only [Mmaj]; ring
    have hMmaj_bound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i,
        F.w i * dist ((S t x).val i) (x.val i) ^ 2 ≤ Mmaj i := by
      intro t ht i
      rw [hS_val ht.1.le hx i]
      have hd := hdist_push i t ht.1.le (x.val i) (hx_dom.1 i)
      have htri := dist_triangle ((F.P i).S t (x.val i)) (F.P i).o (x.val i)
      rw [dist_comm (F.P i).o (x.val i)] at htri
      have hd1 : dist ((F.P i).S t (x.val i)) (x.val i) ≤
          2 * dist (x.val i) (F.P i).o + (F.P i).L := by
        nlinarith [ht.2, (F.P i).L_nonneg]
      have hsq : dist ((F.P i).S t (x.val i)) (x.val i) ^ 2 ≤
          6 * dist (x.val i) (F.P i).o ^ 2 + 4 * (F.P i).L ^ 2 := by
        have h1 : dist ((F.P i).S t (x.val i)) (x.val i) ^ 2 ≤
            (2 * dist (x.val i) (F.P i).o + (F.P i).L) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hd1 2
        nlinarith [sq_nonneg (dist (x.val i) (F.P i).o - (F.P i).L)]
      exact mul_le_mul_of_nonneg_left hsq (F.hw i).le
    obtain ⟨N, hN⟩ := (hMmaj_sum.hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (show (∑' i, Mmaj i) - ε ^ 2 / 2 < ∑' i, Mmaj i by
        linarith [pow_pos hε 2]))).exists
    have htail_lt : (∑' k : ℕ, Mmaj (k + N)) < ε ^ 2 / 2 := by
      have hsplit := hMmaj_sum.sum_add_tsum_nat_add N
      linarith
    have hfin_tend : Tendsto
        (fun t => ∑ i ∈ Finset.range N, F.w i * dist ((F.P i).S t (x.val i)) (x.val i) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i ∈ Finset.range N, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum (Finset.range N) fun i _ => ?_
      have hs : Tendsto (fun t => dist ((F.P i).S t (x.val i)) (x.val i))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [dist_self] using ((F.P i).flow.startsAt _ (hx_dom.1 i)).dist
          (tendsto_const_nhds (x := x.val i))
      simpa using ((hs.pow 2).const_mul (F.w i))
    filter_upwards [Ioo_mem_nhdsGT one_pos,
      hfin_tend.eventually (Iio_mem_nhds (half_pos (pow_pos hε 2)))] with t ht hfin
    have hsq : dist (S t x) x ^ 2 < ε ^ 2 := by
      rw [dist_sq, ← (dist_sq_summable (S t x) x).sum_add_tsum_nat_add N]
      have hpref : ∑ i ∈ Finset.range N, F.w i * dist ((S t x).val i) (x.val i) ^ 2 <
          ε ^ 2 / 2 := by
        convert hfin using 1
        refine Finset.sum_congr rfl fun i _ => by rw [hS_val ht.1.le hx i]
      have ht_le : (∑' k : ℕ, F.w (k + N) * dist ((S t x).val (k + N)) (x.val (k + N)) ^ 2) ≤
          ∑' k : ℕ, Mmaj (k + N) :=
        ((dist_sq_summable (S t x) x).comp_injective (add_left_injective N)).tsum_le_tsum
          (fun k => hMmaj_bound t ht (k + N))
          (hMmaj_sum.comp_injective (add_left_injective N))
      linarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 hsq
  have hcont_space : ∀ t : ℝ, 0 ≤ t → ContinuousOn (S t) (dom (prodEnergy F)) := by
    intro t ht
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    exact ⟨ε, hε, fun y hy hxy => lt_of_le_of_lt (hcontr t ht y hy x hx) hxy⟩
  refine ⟨S, ⟨hmaps, hmap_zero, hsemi, hcont_space, ?_, hstarts⟩,
    fun t ht x hx i => hS_val ht hx i⟩
  intro x hx
  have hx_dom := (prodEnergy_mem_dom_iff F x).1 hx
  have hanti : AntitoneOn (fun r => (prodEnergy F (S r x)).toReal) (Ioi 0) := by
    intro a ha b hb hab
    have hSa := hmaps a (le_of_lt ha) hx
    have hSb := hmaps b (le_of_lt hb) hx
    show (prodEnergy F (S b x)).toReal ≤ (prodEnergy F (S a x)).toReal
    rw [prodEnergy_toReal_eq_tsum F hSb, prodEnergy_toReal_eq_tsum F hSa]
    refine (prodEnergy_summable_diff F hSb).tsum_le_tsum (fun i => ?_)
      (prodEnergy_summable_diff F hSa)
    rw [hS_val (le_of_lt ha) hx i, hS_val (le_of_lt hb) hx i]
    have hmon := ((F.P i).flow.solution _ (hx_dom.1 i)).energy_antitone
      (F.P i).properLSC.neverBot (F.P i).properLSC.lsc ha hab
    exact mul_le_mul_of_nonneg_left (by linarith) (F.hw i).le
  refine ⟨fun t ht => hmaps t (le_of_lt ht) hx, ?_, ?_, ?_, fun _ hw => hw⟩
  · -- `ContinuousOn (fun t => S t x) (Ioi 0)` via 0-contraction + `StartsAt`.
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have ht0 : 0 < t := ht
    have hst : {h : ℝ | dist (S h x) x < ε} ∈ 𝓝[>] (0 : ℝ) :=
      Metric.tendsto_nhds.1 (hstarts x hx) ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.1 hst
    refine ⟨δ, hδ, fun r hr hrt => ?_⟩
    have hr0 : 0 < r := hr
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · have hsem := hsemi r (t - r) hr0.le (sub_nonneg.2 hlt.le) x hx
      rw [add_sub_cancel] at hsem
      rw [dist_comm, hsem]
      have hc := hcontr r hr0.le (S (t - r) x) (hmaps (t - r) (sub_nonneg.2 hlt.le) hx) x hx
      refine lt_of_le_of_lt hc (hδ_prop ⟨?_, sub_pos.2 hlt⟩)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hlt)]
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hrt
      exact hrt
    · simpa [dist_self] using hε
    · have hsem := hsemi t (r - t) ht0.le (sub_nonneg.2 hgt.le) x hx
      rw [add_sub_cancel] at hsem
      rw [hsem]
      have hc := hcontr t ht0.le (S (r - t) x) (hmaps (r - t) (sub_nonneg.2 hgt.le) hx) x hx
      refine lt_of_le_of_lt hc (hδ_prop ⟨?_, sub_pos.2 hgt⟩)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hgt)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)] at hrt
      exact hrt
  · -- `IntervalIntegrable` from antitonicity.
    intro s t hs hst
    refine (hanti.mono ?_).intervalIntegrable
    rw [uIcc_of_le hst]
    exact fun r hr => lt_of_lt_of_le hs hr.1
  · -- `EVIInequality` via finite sums + uniform tail convergence on `[s, t]`.
    intro w hw s t hs hst
    have hw_dom := (prodEnergy_mem_dom_iff F w).1 hw
    unfold EVIInequality
    simp only [zero_div, zero_mul, add_zero]
    let f : ℕ → ℝ → ℝ := fun i r =>
      F.w i * (((F.P i).φ ((F.P i).S r (x.val i))).toReal - ((F.P i).φ (F.P i).o).toReal)
    have hf_int : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume s t := fun i => by
      have hi := ((F.P i).flow.solution _ (hx_dom.1 i)).intervalIntegrable s t hs hst.le
      exact (hi.sub intervalIntegrable_const).const_mul (F.w i)
    have hfac_evi : ∀ i,
        1 / 2 * (F.w i * dist ((S t x).val i) (w.val i) ^ 2) -
          1 / 2 * (F.w i * dist ((S s x).val i) (w.val i) ^ 2) +
          (∫ r in s..t, f i r) ≤
          (t - s) * (F.w i * (((F.P i).φ (w.val i)).toReal - ((F.P i).φ (F.P i).o).toReal)) := by
      intro i
      have hsol := (F.P i).flow.solution _ (hx_dom.1 i)
      have hevi := hsol.evi _ (hw_dom.1 i) s t hs hst
      unfold EVIInequality at hevi
      simp only [zero_div, zero_mul, add_zero] at hevi
      have hint_eq : ∫ r in s..t, f i r =
          F.w i * ((∫ r in s..t, ((F.P i).φ ((F.P i).S r (x.val i))).toReal) -
            (t - s) * ((F.P i).φ (F.P i).o).toReal) := by
        dsimp only [f]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hsol.intervalIntegrable s t hs hst.le)
            intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      rw [hS_val (hs.le.trans hst.le) hx i, hS_val hs.le hx i, hint_eq]
      have hwpos := (F.hw i).le
      nlinarith
    have hfin_evi : ∀ M : ℕ,
        1 / 2 * (∑ i ∈ Finset.range M, F.w i * dist ((S t x).val i) (w.val i) ^ 2) -
          1 / 2 * (∑ i ∈ Finset.range M, F.w i * dist ((S s x).val i) (w.val i) ^ 2) +
          (∫ r in s..t, ∑ i ∈ Finset.range M, f i r) ≤
          (t - s) * (∑ i ∈ Finset.range M,
            F.w i * (((F.P i).φ (w.val i)).toReal - ((F.P i).φ (F.P i).o).toReal)) := by
      intro M
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range M) => hfac_evi i
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        ← intervalIntegral.integral_finsetSum (fun i _ => hf_int i)] at hsum
      exact hsum
    -- Uniform tail bound on `|prodEnergy (S r x) - ∑_{i<M} f i r|` for `r ∈ [s, t]`.
    let B : ℕ → ℝ := fun i =>
      F.w i * (coordShift F i (x.val i) + t * (F.P i).L ^ 2) +
      F.w i * ((F.P i).L * dist (x.val i) (F.P i).o + t * (F.P i).L ^ 2)
    have hB_sum : Summable B := by
      have h1 : Summable (fun i => F.w i * (coordShift F i (x.val i) + t * (F.P i).L ^ 2)) := by
        convert hx_dom.2.add (F.hwL.mul_left t) using 1
        ext i; ring
      have h2 : Summable (fun i =>
          F.w i * ((F.P i).L * dist (x.val i) (F.P i).o + t * (F.P i).L ^ 2)) := by
        convert (linTerm_summable F x).add (F.hwL.mul_left t) using 1
        ext i; ring
      exact h1.add h2
    have hf_abs_le : ∀ r ∈ Icc s t, ∀ i, |f i r| ≤ B i := by
      intro r hr i
      have hr0 : 0 ≤ r := hs.le.trans hr.1
      have hSr_i : (F.P i).S r (x.val i) ∈ dom (F.P i).φ := (F.P i).flow.mapsTo r hr0 (hx_dom.1 i)
      have hcs_nonneg := coordShift_nonneg F i hSr_i
      have hcs_ub := hcoordShift_flow hr0 hx i
      have hd_ub := hdist_push i r hr0 (x.val i) (hx_dom.1 i)
      have hdiff_eq : ((F.P i).φ ((F.P i).S r (x.val i))).toReal - ((F.P i).φ (F.P i).o).toReal =
          coordShift F i ((F.P i).S r (x.val i)) -
            (F.P i).L * dist ((F.P i).S r (x.val i)) (F.P i).o := by
        unfold coordShift; ring
      have habs : |((F.P i).φ ((F.P i).S r (x.val i))).toReal - ((F.P i).φ (F.P i).o).toReal| ≤
          (coordShift F i (x.val i) + t * (F.P i).L ^ 2) +
            ((F.P i).L * dist (x.val i) (F.P i).o + t * (F.P i).L ^ 2) := by
        rw [hdiff_eq]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hcs_nonneg, abs_of_nonneg (mul_nonneg (F.P i).L_nonneg dist_nonneg)]
        nlinarith [hr.2, sq_nonneg (F.P i).L, (F.P i).L_nonneg]
      dsimp only [f, B]
      rw [abs_mul, abs_of_pos (F.hw i)]
      have hwpos := (F.hw i).le
      nlinarith
    have hint_tend : Tendsto (fun M => ∫ r in s..t, ∑ i ∈ Finset.range M, f i r)
        atTop (𝓝 (∫ r in s..t, (prodEnergy F (S r x)).toReal)) := by
      have htail_zero : Tendsto (fun M => (∑' k : ℕ, B (k + M)) * |t - s|) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun M => (∑' i, B i) - ∑ i ∈ Finset.range M, B i) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ∑' i, B i)).sub hB_sum.hasSum.tendsto_sum_nat
        have heq : ∀ M, (∑' k : ℕ, B (k + M)) = (∑' i, B i) - ∑ i ∈ Finset.range M, B i :=
          fun M => by linarith [hB_sum.sum_add_tsum_nat_add M]
        simp_rw [heq]; simpa using ht0.mul_const |t - s|
      have hprod_int : IntervalIntegrable (fun r => (prodEnergy F (S r x)).toReal)
          MeasureTheory.volume s t :=
        (hanti.mono (by
          rw [uIcc_of_le hst.le]; exact fun r hr => lt_of_lt_of_le hs hr.1)).intervalIntegrable
      have hdist_le : ∀ M : ℕ,
          dist (∫ r in s..t, ∑ i ∈ Finset.range M, f i r)
            (∫ r in s..t, (prodEnergy F (S r x)).toReal) ≤
            (∑' k : ℕ, B (k + M)) * |t - s| := by
        intro M
        have hfin_int : IntervalIntegrable (fun r => ∑ i ∈ Finset.range M, f i r)
            MeasureTheory.volume s t := by
          convert IntervalIntegrable.sum (Finset.range M) (fun i _ => hf_int i) using 1
          ext r; simp
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hfin_int hprod_int, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
        have hr_icc : r ∈ Icc s t := by
          rw [Set.uIoc_of_le hst.le] at hr; exact ⟨hr.1.le, hr.2⟩
        have hr0 : 0 ≤ r := hs.le.trans hr_icc.1
        have hSr_dom : S r x ∈ dom (prodEnergy F) := hmaps r hr0 hx
        have hsum_r : Summable (fun i => f i r) := by
          convert prodEnergy_summable_diff F hSr_dom using 1
          ext i; dsimp only [f]; rw [hS_val hr0 hx i]
        have htsum_r : (prodEnergy F (S r x)).toReal = ∑' i, f i r := by
          rw [prodEnergy_toReal_eq_tsum F hSr_dom]
          refine tsum_congr fun i => by dsimp only [f]; rw [hS_val hr0 hx i]
        have hdiff_eq : (∑ i ∈ Finset.range M, f i r) - (prodEnergy F (S r x)).toReal =
            -(∑' k : ℕ, f (k + M) r) := by
          rw [htsum_r, ← hsum_r.sum_add_tsum_nat_add M]; ring
        rw [Real.norm_eq_abs, hdiff_eq, abs_neg]
        have habs_sum : Summable (fun k : ℕ => |f (k + M) r|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun k => hf_abs_le r hr_icc (k + M))
            (hB_sum.comp_injective (add_left_injective M))
        calc |∑' k : ℕ, f (k + M) r|
            ≤ ∑' k : ℕ, |f (k + M) r| := by
              simpa only [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm (f := fun k => f (k + M) r)
                  (by simpa only [Real.norm_eq_abs] using habs_sum)
          _ ≤ ∑' k : ℕ, B (k + M) :=
              habs_sum.tsum_le_tsum (fun k => hf_abs_le r hr_icc (k + M))
                (hB_sum.comp_injective (add_left_injective M))
      exact tendsto_iff_dist_tendsto_zero.2
        (squeeze_zero (fun _ => dist_nonneg) hdist_le htail_zero)
    -- Pass `hfin_evi M` to `M → ∞`.
    have hSt_tend : Tendsto
        (fun M => ∑ i ∈ Finset.range M, F.w i * dist ((S t x).val i) (w.val i) ^ 2)
        atTop (𝓝 (dist (S t x) w ^ 2)) := by
      rw [dist_sq]; exact (dist_sq_summable (S t x) w).hasSum.tendsto_sum_nat
    have hSs_tend : Tendsto
        (fun M => ∑ i ∈ Finset.range M, F.w i * dist ((S s x).val i) (w.val i) ^ 2)
        atTop (𝓝 (dist (S s x) w ^ 2)) := by
      rw [dist_sq]; exact (dist_sq_summable (S s x) w).hasSum.tendsto_sum_nat
    have hw_tend : Tendsto
        (fun M => ∑ i ∈ Finset.range M,
          F.w i * (((F.P i).φ (w.val i)).toReal - ((F.P i).φ (F.P i).o).toReal))
        atTop (𝓝 (prodEnergy F w).toReal) := by
      rw [prodEnergy_toReal_eq_tsum F hw]
      exact (prodEnergy_summable_diff F hw).hasSum.tendsto_sum_nat
    have hlhs_tend :=
      (((hSt_tend.const_mul (1 / 2)).sub (hSs_tend.const_mul (1 / 2))).add hint_tend)
    have hrhs_tend := hw_tend.const_mul (t - s)
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hfin_evi)

end WeightedL2

/-- Assemble a `WeightedFamily` into a `CBB0ProblemWithFlow` on `WeightedL2 F`. -/
private noncomputable def WeightedFamily.toProblem (F : WeightedFamily.{u}) :
    CBB0ProblemWithFlow.{u} where
  X := WeightedL2 F
  metric := inferInstance
  complete := inferInstance
  geodesic := inferInstance
  cbb0 := WeightedL2.cbb0
  φ := WeightedL2.prodEnergy F
  properLSC :=
    ⟨WeightedL2.prodEnergy_neverBot F,
     ⟨WeightedL2.origin F, by
       show WeightedL2.prodEnergy F (WeightedL2.origin F) < ⊤
       rw [WeightedL2.prodEnergy_origin]; exact EReal.coe_lt_top 0⟩,
     WeightedL2.prodEnergy_lsc F⟩
  convex := WeightedL2.prodEnergy_msConvex F
  o := WeightedL2.origin F
  o_mem := by
    show WeightedL2.prodEnergy F (WeightedL2.origin F) < ⊤
    rw [WeightedL2.prodEnergy_origin]; exact EReal.coe_lt_top 0
  slope_fin := lt_of_le_of_lt (WeightedL2.prodEnergy_slope_origin_le F)
    (EReal.coe_lt_top (WeightedL2.Lprod F))
  S := Classical.choose (WeightedL2.prodEnergy_exists_eviFlow F)
  flow := (Classical.choose_spec (WeightedL2.prodEnergy_exists_eviFlow F)).1

end WeightedL2Prod

/-! ## Section 5: `(iii) ⇒ (ii)`, full Proposition `p:rate-unit`, and `[0, 1]` interpolation -/

section MainEquivalence

/-- Helper: extend a finite exact scheme `pref` up to step `N` to an infinite exact scheme
`IsMMScheme ψ τ U` using an all-step proximal selector `next`. -/
private def extendScheme {Y : Type*} (N : ℕ) (pref : ℕ → Y) (next : Y → Y) : ℕ → Y
  | 0 => pref 0
  | k + 1 => if k < N then pref (k + 1) else next (extendScheme N pref next k)

private theorem extendScheme_eq_pref {Y : Type*} {N : ℕ} {pref : ℕ → Y} {next : Y → Y}
    {k : ℕ} (hk : k ≤ N) :
    extendScheme N pref next k = pref k := by
  cases k with
  | zero => rfl
  | succ m =>
    unfold extendScheme
    rw [ite_eq_left (by omega : m < N)]

private theorem extendScheme_isMMScheme {Y : Type*} [MetricSpace Y] {ψ : Y → EReal}
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {pref : ℕ → Y} {next : Y → Y}
    (hpref : IsMMSchemeUpTo ψ τ N pref) (hnext : ∀ y ∈ dom ψ, IsMMStep ψ τ y (next y)) :
    IsMMScheme ψ τ (extendScheme N pref next) := by
  have hmem : ∀ k : ℕ, extendScheme N pref next k ∈ dom ψ := by
    intro k
    induction k with
    | zero => exact hpref.init_mem_dom
    | succ m ih =>
      by_cases hm : m < N
      · rw [extendScheme_eq_pref (Nat.succ_le_of_lt hm)]
        exact hpref.mem_dom hτ (m + 1) (Nat.succ_le_of_lt hm)
      · change (if m < N then pref (m + 1) else next (extendScheme N pref next m)) ∈ dom ψ
        rw [ite_eq_right hm]
        exact (hnext _ ih).mem_dom hτ ih
  refine ⟨hpref.init_mem_dom, fun k => ?_⟩
  by_cases hk : k < N
  · rw [extendScheme_eq_pref hk.le]
    change IsMMStep ψ τ (pref k) (if k < N then pref (k + 1) else _)
    rw [ite_eq_left hk]
    exact hpref.step k hk
  · change IsMMStep ψ τ (extendScheme N pref next k)
      (if k < N then pref (k + 1) else next (extendScheme N pref next k))
    rw [ite_eq_right hk]
    exact hnext _ (hmem k)

/-- Assemble coordinatewise infinite exact schemes `W i` (starting at `(F.P i).o`) into an
infinite exact scheme on `WeightedL2 F` starting at `WeightedL2.origin F`. -/
private theorem weightedL2_exists_scheme_of_coords (F : WeightedFamily.{u}) {τ : ℝ} (hτ : 0 < τ)
    (W : ∀ i : ℕ, ℕ → (F.P i).X) (hW : ∀ i, IsMMScheme (F.P i).φ τ (W i))
    (hW0 : ∀ i, W i 0 = (F.P i).o) :
    ∃ U : ℕ → WeightedL2 F,
      U 0 = WeightedL2.origin F ∧
      IsMMScheme (WeightedL2.prodEnergy F) τ U ∧
      ∀ n i, (U n).val i = W i n := by
  let State (n : ℕ) := { x : WeightedL2 F //
    x ∈ dom (WeightedL2.prodEnergy F) ∧ ∀ i, x.val i = W i n }
  have hstep_state : ∀ n (s : State n),
      ∃ s' : State (n + 1), IsMMStep (WeightedL2.prodEnergy F) τ s.1 s'.1 := by
    intro n s
    have hcoords : ∀ i, IsMMStep (F.P i).φ τ (s.1.val i) (W i (n + 1)) := fun i => by
      rw [s.2.2 i]; exact (hW i).step n
    obtain ⟨y, hy_val, hy_step⟩ :=
      WeightedL2.prodEnergy_exists_step_of_coords F hτ s.2.1 (fun i => W i (n + 1)) hcoords
    exact ⟨⟨y, hy_step.mem_dom hτ s.2.1, hy_val⟩, hy_step⟩
  have h0_dom : WeightedL2.origin F ∈ dom (WeightedL2.prodEnergy F) := by
    show WeightedL2.prodEnergy F (WeightedL2.origin F) < ⊤
    rw [WeightedL2.prodEnergy_origin]; exact EReal.coe_lt_top 0
  let seq : (n : ℕ) → State n :=
    Nat.rec ⟨WeightedL2.origin F, h0_dom, fun i => (hW0 i).symm⟩
      (fun n s => Classical.choose (hstep_state n s))
  refine ⟨fun n => (seq n).1, rfl, ⟨h0_dom, fun n => ?_⟩, fun n i => (seq n).2.2 i⟩
  exact Classical.choose_spec (hstep_state n (seq n))

/-- **Proposition `p:rate-unit`, `(iii) ⇒ (ii)`**: if unit-step unit-slope problems have
unbounded error, rescaling their ultrapower extensions to mesh `h_j = 1 / N_j → 0` and forming
their weighted `ℓ²` product with weights `4^{-(j+1)}` violates (iii). -/
theorem rateUnit_III_imp_II : RateUnitCondIII.{u} → RateUnitCondII.{u} := by
  intro hIII
  by_contra hnotII
  have hbad : ∀ j : ℕ, ∃ P : CBB0ProblemWithFlow.{u}, P.L = 1 ∧
      ∃ (N : ℕ) (U : ℕ → P.X), IsMMSchemeUpTo P.φ 1 N U ∧ U 0 = P.o ∧
        (4 : ℝ) ^ (j + 1) < dist (U N) (P.S (N : ℝ) P.o) := by
    intro j
    by_contra hall
    push Not at hall
    exact hnotII ⟨(4 : ℝ) ^ (j + 1), by positivity, fun P hL N U hU h0 => hall P hL N U hU h0⟩
  let P : ℕ → CBB0ProblemWithFlow.{u} := fun j => Classical.choose (hbad j)
  have hP_spec : ∀ j, (P j).L = 1 ∧
      ∃ (N : ℕ) (U : ℕ → (P j).X), IsMMSchemeUpTo (P j).φ 1 N U ∧ U 0 = (P j).o ∧
        (4 : ℝ) ^ (j + 1) < dist (U N) ((P j).S (N : ℝ) (P j).o) :=
    fun j => Classical.choose_spec (hbad j)
  let N : ℕ → ℕ := fun j => Classical.choose (hP_spec j).2
  have hN_spec : ∀ j, ∃ U : ℕ → (P j).X,
      IsMMSchemeUpTo (P j).φ 1 (N j) U ∧ U 0 = (P j).o ∧
        (4 : ℝ) ^ (j + 1) < dist (U (N j)) ((P j).S (N j : ℝ) (P j).o) :=
    fun j => Classical.choose_spec (hP_spec j).2
  let U : ∀ j, ℕ → (P j).X := fun j => Classical.choose (hN_spec j)
  have hU_spec : ∀ j, IsMMSchemeUpTo (P j).φ 1 (N j) (U j) ∧ U j 0 = (P j).o ∧
      (4 : ℝ) ^ (j + 1) < dist (U j (N j)) ((P j).S (N j : ℝ) (P j).o) :=
    fun j => Classical.choose_spec (hN_spec j)
  -- Muratori–Savaré `O(√N)` bound forces `N j > 16 ^ (j + 1)`, so `h j := 1 / N j → 0`.
  have hN_gt : ∀ j : ℕ, (16 : ℝ) ^ (j + 1) < (N j : ℝ) := by
    intro j
    have hsqrt := rateUnit_node_sqrt_bound (P j) zero_lt_one (hU_spec j).1 (hU_spec j).2.1
    rw [(hP_spec j).1, one_mul, one_mul, mul_one] at hsqrt
    have h4 : (4 : ℝ) ^ (j + 1) < Real.sqrt (N j : ℝ) := lt_of_lt_of_le (hU_spec j).2.2 hsqrt
    have hsq : ((4 : ℝ) ^ (j + 1)) ^ 2 < Real.sqrt (N j : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
    rw [Real.sq_sqrt (Nat.cast_nonneg (N j))] at hsq
    have h16 : ((4 : ℝ) ^ (j + 1)) ^ 2 = (16 : ℝ) ^ (j + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have hN_pos : ∀ j : ℕ, (0 : ℝ) < (N j : ℝ) :=
    fun j => lt_trans (by positivity) (hN_gt j)
  let h : ℕ → ℝ := fun j => 1 / (N j : ℝ)
  have hh_pos : ∀ j : ℕ, 0 < h j := fun j => one_div_pos.2 (hN_pos j)
  have hh_lt : ∀ j : ℕ, h j < (1 / 16 : ℝ) ^ (j + 1) := fun j => by
    dsimp only [h]
    rw [one_div_pow]
    exact one_div_lt_one_div_of_lt (by positivity) (hN_gt j)
  -- Ultrapower extension + rescaling by `A = B = h j`.
  let UP : ℕ → CBB0ProblemWithFlow.{u} := fun j => (P j).ultrapower
  let Q : ℕ → CBB0ProblemWithFlow.{u} := fun j => (UP j).rescale (hh_pos j) (hh_pos j)
  have hUP_L : ∀ j : ℕ, (UP j).L ≤ 1 := by
    intro j
    have h1 := uEnergy_slope_origin_le (P j)
    rw [(hP_spec j).1] at h1
    have hcoe : ((UP j).L : EReal) = metricSlope (uEnergy (P j)) (Ultrapower.diag (P j).o) :=
      EReal.coe_toReal (UP j).slope_fin.ne
        (lt_of_lt_of_le EReal.bot_lt_zero
          (metricSlope_nonneg (uEnergy (P j)) (Ultrapower.diag (P j).o))).ne'
    rw [← hcoe] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have hQ_L : ∀ j : ℕ, (Q j).L ≤ 1 := fun j => by
    rw [(UP j).rescale_L (hh_pos j) (hh_pos j), div_self (hh_pos j).ne', one_mul]
    exact hUP_L j
  -- Every `Q j` has all-step proximal attainment on `dom (Q j).φ` at every `τ > 0`.
  have hQ_step : ∀ (j : ℕ) {τ : ℝ}, 0 < τ → ∀ z ∈ dom (Q j).φ,
      ∃ v : (Q j).X, IsMMStep (Q j).φ τ z v := by
    intro j τ hτ z hz
    have hτ' : 0 < τ / h j := div_pos hτ (hh_pos j)
    obtain ⟨w, hw⟩ := uEnergy_exists_mmStep (P j) hτ' z.val
    have hz_up : z.val ∈ dom (UP j).φ := Rescaled.energy_mem_dom_iff.1 hz
    have hst := Rescaled.energy_isMMStep (hA := hh_pos j) (UP j).properLSC.neverBot
      (hh_pos j) ((UP j).φ (UP j).o).toReal hτ' hz_up hw
    have hstep_eq : (h j) ^ 2 * (τ / h j) / h j = τ := by
      have hh0 : h j ≠ 0 := (hh_pos j).ne'
      field_simp [hh0]
    rw [hstep_eq] at hst
    exact ⟨⟨w⟩, by cases z; exact hst⟩
  have hQ_exists_scheme : ∀ (j : ℕ) {τ : ℝ}, 0 < τ →
      ∃ W : ℕ → (Q j).X, W 0 = (Q j).o ∧ IsMMScheme (Q j).φ τ W := by
    intro j τ hτ
    classical
    let next : (Q j).X → (Q j).X := fun z =>
      if hz : z ∈ dom (Q j).φ then Classical.choose (hQ_step j hτ z hz) else z
    have hnext : ∀ z ∈ dom (Q j).φ, IsMMStep (Q j).φ τ z (next z) := fun z hz => by
      dsimp only [next]; rw [dite_eq_left hz]; exact Classical.choose_spec (hQ_step j hτ z hz)
    let pref : ℕ → (Q j).X := fun _ => (Q j).o
    have hpref : IsMMSchemeUpTo (Q j).φ τ 0 pref := ⟨(Q j).o_mem, fun k hk => by omega⟩
    exact ⟨extendScheme 0 pref next, rfl, extendScheme_isMMScheme hτ hpref hnext⟩
  -- For each `j`, lift the bad unit-step chain `U j` to an infinite scheme `V j` on `Q j`
  -- at step `h j` with time-1 error `> h j * 4 ^ (j + 1)`.
  have hQ_bad_scheme : ∀ j : ℕ, ∃ V : ℕ → (Q j).X,
      V 0 = (Q j).o ∧ IsMMScheme (Q j).φ (h j) V ∧
      h j * (4 : ℝ) ^ (j + 1) < dist (V (N j)) ((Q j).S 1 (Q j).o) := by
    intro j
    classical
    let next : (Q j).X → (Q j).X := fun z =>
      if hz : z ∈ dom (Q j).φ then Classical.choose (hQ_step j (hh_pos j) z hz) else z
    have hnext : ∀ z ∈ dom (Q j).φ, IsMMStep (Q j).φ (h j) z (next z) := fun z hz => by
      dsimp only [next]; rw [dite_eq_left hz]
      exact Classical.choose_spec (hQ_step j (hh_pos j) z hz)
    let pref : ℕ → (Q j).X := fun k => ⟨Ultrapower.diag (U j k)⟩
    have hpref0 : pref 0 = (Q j).o := by
      dsimp only [pref, Q, UP, CBB0ProblemWithFlow.rescale, CBB0ProblemWithFlow.ultrapower]
      rw [(hU_spec j).2.1]
    have hpref_up : IsMMSchemeUpTo (Q j).φ (h j) (N j) pref := by
      refine ⟨hpref0 ▸ (Q j).o_mem, fun k hk => ?_⟩
      have hdiag_step : IsMMStep (UP j).φ 1 (Ultrapower.diag (U j k))
          (Ultrapower.diag (U j (k + 1))) :=
        uEnergy_isMMStep_diag (P j) zero_lt_one
          ((hU_spec j).1.mem_dom zero_lt_one k (by omega)) ((hU_spec j).1.step k hk)
      have hdiag_dom : Ultrapower.diag (U j k) ∈ dom (UP j).φ := by
        show uEnergy (P j) (Ultrapower.diag (U j k)) < ⊤
        rw [uEnergy_diag (P j) (U j k),
          ite_eq_right ((hU_spec j).1.mem_dom zero_lt_one k (by omega)).ne]
        exact EReal.coe_lt_top _
      have hst := Rescaled.energy_isMMStep (hA := hh_pos j) (UP j).properLSC.neverBot
        (hh_pos j) ((UP j).φ (UP j).o).toReal zero_lt_one hdiag_dom hdiag_step
      have hstep_eq : (h j) ^ 2 * 1 / h j = h j := by
        have hh0 : h j ≠ 0 := (hh_pos j).ne'
        field_simp [hh0]
      rw [hstep_eq] at hst
      exact hst
    let V : ℕ → (Q j).X := extendScheme (N j) pref next
    refine ⟨V, hpref0, extendScheme_isMMScheme (hh_pos j) hpref_up hnext, ?_⟩
    have hVN : V (N j) = ⟨Ultrapower.diag (U j (N j))⟩ := extendScheme_eq_pref le_rfl
    have htime : h j * 1 / (h j) ^ 2 = (N j : ℝ) := by
      dsimp only [h]; have hN0 : (N j : ℝ) ≠ 0 := (hN_pos j).ne'
      field_simp [hN0]
    have hQS1 : (Q j).S 1 (Q j).o = ⟨Ultrapower.diag ((P j).S (N j : ℝ) (P j).o)⟩ := by
      change (⟨(UP j).S (h j * 1 / (h j) ^ 2) (UP j).o⟩ : Rescaled _ _ _) = _
      rw [htime]
      congr 1
      exact (Classical.choose_spec (uEnergy_exists_eviFlow (P j))).2 (N j : ℝ) (Nat.cast_nonneg _)
    rw [hVN, hQS1]
    change h j * (4 : ℝ) ^ (j + 1) <
      h j * dist (Ultrapower.diag (U j (N j))) (Ultrapower.diag ((P j).S (N j : ℝ) (P j).o))
    rw [Ultrapower.dist_diag]
    exact mul_lt_mul_of_pos_left (hU_spec j).2.2 (hh_pos j)
  -- Assemble the weighted `ℓ²` product with weights `w_j = 4^{-(j+1)}`.
  let w : ℕ → ℝ := fun j => (1 / 4 : ℝ) ^ (j + 1)
  have hw_pos : ∀ j, 0 < w j := fun j => by dsimp only [w]; positivity
  have hw_sum : Summable w := by
    have hgeom : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    convert hgeom.mul_left (1 / 4 : ℝ) using 1
    ext j; dsimp only [w]; rw [pow_succ']
  have hwL_sum : Summable (fun j => w j * (Q j).L ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw_pos j).le (sq_nonneg _))
      (fun j => ?_) hw_sum
    have hsq : (Q j).L ^ 2 ≤ 1 := by
      nlinarith [(Q j).L_nonneg, hQ_L j]
    exact mul_le_of_le_one_right (hw_pos j).le hsq
  let F : WeightedFamily.{u} := ⟨Q, w, hw_pos, hw_sum, hwL_sum⟩
  let Qprod : CBB0ProblemWithFlow.{u} := F.toProblem
  -- `Qprod` admits infinite exact schemes at EVERY step `τ > 0`.
  have hQprod_ex : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ W : ℕ → Qprod.X, IsMMScheme Qprod.φ τ W ∧ W 0 = Qprod.o := by
    refine ⟨1, zero_lt_one, fun τ hτ _ => ?_⟩
    let Wi : ∀ i, ℕ → (Q i).X := fun i => Classical.choose (hQ_exists_scheme i hτ)
    have hWi : ∀ i, Wi i 0 = (Q i).o ∧ IsMMScheme (Q i).φ τ (Wi i) :=
      fun i => Classical.choose_spec (hQ_exists_scheme i hτ)
    obtain ⟨W, hW0, hWsch, _⟩ := weightedL2_exists_scheme_of_coords F hτ Wi
      (fun i => (hWi i).2) (fun i => (hWi i).1)
    exact ⟨W, hWsch, hW0⟩
  -- Apply condition (iii) to `Qprod` to get `C ≥ 0` and `τ₁ > 0`.
  obtain ⟨C, hC, τ₁, hτ₁, hrate⟩ := hIII Qprod hQprod_ex
  -- Choose `j` large enough that `h j < (1/16)^(j+1) ≤ τ₁` and `C < 2^(j+1)`.
  have h16_tend : Tendsto (fun j : ℕ => (1 / 16 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)
    simpa [pow_succ'] using h1.const_mul (1 / 16 : ℝ)
  obtain ⟨j1, hj1⟩ := (Metric.tendsto_atTop.1 h16_tend τ₁ hτ₁)
  obtain ⟨j2, hj2⟩ := exists_nat_gt C
  let j : ℕ := max j1 j2
  have hj_h : h j ≤ τ₁ := by
    have h1 := hj1 j (le_max_left j1 j2)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    exact (hh_lt j).le.trans h1.le
  have hj_C : C < (2 : ℝ) ^ (j + 1) := by
    have hnat : (j : ℝ) < (2 : ℝ) ^ (j + 1) := by
      have : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      have hcast : ((j + 1 : ℕ) : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hj2' : (j2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right j1 j2
    linarith
  -- Construct a product scheme at mesh `h j` with the bad chain in coordinate `j`.
  obtain ⟨Vj, hVj0, hVjsch, hVjerr⟩ := hQ_bad_scheme j
  classical
  let Wcoord : ∀ i, ℕ → (Q i).X := fun i =>
    if hi : i = j then hi ▸ Vj else Classical.choose (hQ_exists_scheme i (hh_pos j))
  have hWcoord_0 : ∀ i, Wcoord i 0 = (Q i).o := fun i => by
    by_cases hi : i = j
    · subst hi; simp [Wcoord, hVj0]
    · simp only [Wcoord, dite_eq_right hi]
      exact (Classical.choose_spec (hQ_exists_scheme i (hh_pos j))).1
  have hWcoord_sch : ∀ i, IsMMScheme (Q i).φ (h j) (Wcoord i) := fun i => by
    by_cases hi : i = j
    · subst hi; simp [Wcoord, hVjsch]
    · simp only [Wcoord, dite_eq_right hi]
      exact (Classical.choose_spec (hQ_exists_scheme i (hh_pos j))).2
  obtain ⟨Uprod, hUprod0, hUprodsch, hUprodval⟩ :=
    weightedL2_exists_scheme_of_coords F (hh_pos j) Wcoord hWcoord_sch hWcoord_0
  have hN_time : (N j : ℝ) * h j = 1 := by
    dsimp only [h]; exact mul_one_div_cancel (hN_pos j).ne'
  have hbd := hrate (h j) (hh_pos j) hj_h Uprod hUprodsch hUprod0 (N j) hN_time.le
  rw [hN_time] at hbd
  -- Project to coordinate `j` to contradict `C < 2^(j+1)`.
  have hcoord_le := WeightedL2.coord_dist_le (Uprod (N j)) (Qprod.S 1 Qprod.o) j
  have hU_j : (Uprod (N j)).val j = Vj (N j) := by
    rw [hUprodval (N j) j]; simp [Wcoord]
  have hS_j : (Qprod.S 1 Qprod.o).val j = (Q j).S 1 (Q j).o :=
    (Classical.choose_spec (WeightedL2.prodEnergy_exists_eviFlow F)).2 1 zero_le_one
      Qprod.o Qprod.o_mem j
  rw [hU_j, hS_j] at hcoord_le
  have hsqrt_w : Real.sqrt (F.w j) = (1 / 2 : ℝ) ^ (j + 1) := by
    change Real.sqrt ((1 / 4 : ℝ) ^ (j + 1)) = (1 / 2 : ℝ) ^ (j + 1)
    rw [show (1 / 4 : ℝ) ^ (j + 1) = ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt_w] at hcoord_le
  have hmul_err : (2 : ℝ) ^ (j + 1) * h j <
      (1 / 2 : ℝ) ^ (j + 1) * dist (Vj (N j)) ((Q j).S 1 (Q j).o) := by
    have h1 := mul_lt_mul_of_pos_left hVjerr (show (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) by positivity)
    have h2 : (1 / 2 : ℝ) ^ (j + 1) * (h j * (4 : ℝ) ^ (j + 1)) = (2 : ℝ) ^ (j + 1) * h j := by
      have hpow : (1 / 2 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (j + 1) := by
        rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ (j + 1) * (h j * (4 : ℝ) ^ (j + 1))
          = ((1 / 2 : ℝ) ^ (j + 1) * (4 : ℝ) ^ (j + 1)) * h j := by ring
        _ = (2 : ℝ) ^ (j + 1) * h j := by rw [hpow]
    linarith
  have hC_lt : C * h j < (2 : ℝ) ^ (j + 1) * h j := mul_lt_mul_of_pos_right hj_C (hh_pos j)
  exact not_lt_of_ge (hcoord_le.trans hbd) (hC_lt.trans hmul_err)

/-- **Proposition `p:rate-unit` (unconditional for `CBB0ProblemWithFlow`)**: over all complete
geodesic `CBB(0)` spaces with proper l.s.c. `0`-convex `φ`, finite-slope start `o`, and an
`EVI₀` flow on `dom φ`, conditions (i), (ii), and (iii) are equivalent. -/
theorem p_rate_unit_withFlow :
    (RateUnitCondI.{u} ↔ RateUnitCondII.{u}) ∧
    (RateUnitCondII.{u} ↔ RateUnitCondIII.{u}) :=
  ⟨rateUnit_I_iff_II,
    ⟨fun hII => rateUnit_I_imp_III (rateUnit_I_iff_II.2 hII), rateUnit_III_imp_II⟩⟩

/-! ### Unbundled statement relative to `CBB0FlowExistence` (Muratori–Savaré I, Theorem 3.15) -/

/-- Unbundled condition (i) of Proposition `p:rate-unit` (quantifying over `CBB0Problem` and its
`EVI₀` flow on `closure (dom φ)`). -/
def RateUnitUnbundledI : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : CBB0Problem.{u}) (S : ℝ → P.X → P.X),
      IsEVIFlow P.φ 0 (closure (dom P.φ)) S →
      ∀ (τ : ℝ), 0 < τ →
        ∀ (N : ℕ) (U : ℕ → P.X), IsMMSchemeUpTo P.φ τ N U → U 0 = P.o →
          dist (U N) (S ((N : ℝ) * τ) P.o) ≤ C * slopeR P.φ P.o * τ

/-- Unbundled condition (ii) of Proposition `p:rate-unit`. -/
def RateUnitUnbundledII : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : CBB0Problem.{u}) (S : ℝ → P.X → P.X),
      IsEVIFlow P.φ 0 (closure (dom P.φ)) S →
      slopeR P.φ P.o = 1 →
      ∀ (N : ℕ) (U : ℕ → P.X), IsMMSchemeUpTo P.φ 1 N U → U 0 = P.o →
        dist (U N) (S (N : ℝ) P.o) ≤ C

/-- Unbundled condition (iii) of Proposition `p:rate-unit`.

Stated here on grid nodes `n τ ≤ 1`, which is equivalent to the full-interval `[0, 1]` error
bound for both `piecewiseConstant τ U` and every minimizing geodesic interpolant
`IsGeodesicInterpolant τ U u`: restricting the flow to `dom P.φ` via `isEVIFlow_restrict_dom`
and applying `rateUnit_interp_of_grid` upgrades a grid bound `C τ` to `(C + 2 L) τ` on all of
`[0, 1]` (including the last partial cell), and conversely evaluating `piecewiseConstant τ U`
at `t = n τ ∈ [0, 1]` (`piecewiseConstant_node`) recovers `U n`. -/
def RateUnitUnbundledIII : Prop :=
  ∀ (P : CBB0Problem.{u}) (S : ℝ → P.X → P.X),
    IsEVIFlow P.φ 0 (closure (dom P.φ)) S →
    (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ U : ℕ → P.X, IsMMScheme P.φ τ U ∧ U 0 = P.o) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ₁ : ℝ, 0 < τ₁ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
        ∀ (U : ℕ → P.X), IsMMScheme P.φ τ U → U 0 = P.o →
          ∀ n : ℕ, (n : ℝ) * τ ≤ 1 → dist (U n) (S ((n : ℝ) * τ) P.o) ≤ C * τ

private lemma eviFlow_eq_at_origin {X : Type*} [MetricSpace X] {φ : X → EReal}
    {D₁ D₂ : Set X} {S₁ S₂ : ℝ → X → X}
    (hS₁ : IsEVIFlow φ 0 D₁ S₁) (hS₂ : IsEVIFlow φ 0 D₂ S₂)
    {o : X} (ho₁ : o ∈ D₁) (ho₂ : o ∈ D₂) {t : ℝ} (ht : 0 ≤ t) :
    S₁ t o = S₂ t o := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hS₁.map_zero o ho₁, hS₂.map_zero o ho₂]
  · have hc := evi_contraction_of_startsAt (hS₁.solution o ho₁) (hS₂.solution o ho₂)
      (hS₁.startsAt o ho₁) (hS₂.startsAt o ho₂) htpos
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, dist_self] at hc
    exact dist_eq_zero.1 (le_antisymm hc dist_nonneg)

private def CBB0ProblemWithFlow.toUnbundled (P : CBB0ProblemWithFlow.{u}) : CBB0Problem.{u} :=
  ⟨P.X, P.metric, P.complete, P.geodesic, P.cbb0, P.φ, P.properLSC, P.convex,
    P.o, P.o_mem, P.slope_fin⟩

private def CBB0Problem.withFlow (P : CBB0Problem.{u}) {S : ℝ → P.X → P.X}
    (hS : IsEVIFlow P.φ 0 (closure (dom P.φ)) S) : CBB0ProblemWithFlow.{u} :=
  ⟨P.X, P.metric, P.complete, P.geodesic, P.cbb0, P.φ, P.properLSC, P.convex,
    P.o, P.o_mem, P.slope_fin, S, isEVIFlow_restrict_dom hS subset_closure⟩

/-- **Proposition `p:rate-unit` (unbundled paper form, conditional on `CBB0FlowExistence`)**:
given `EVI₀`-flow existence on complete geodesic `CBB(0)` spaces (Muratori–Savaré I,
Theorem 3.15), the unbundled conditions (i), (ii), and (iii) are equivalent. -/
theorem p_rate_unit (hflow : CBB0FlowExistence.{u}) :
    (RateUnitUnbundledI.{u} ↔ RateUnitUnbundledII.{u}) ∧
    (RateUnitUnbundledII.{u} ↔ RateUnitUnbundledIII.{u}) := by
  have hI : RateUnitUnbundledI.{u} ↔ RateUnitCondI.{u} := by
    constructor
    · rintro ⟨C, hC, hU⟩
      refine ⟨C, hC, fun P τ hτ N U hsch h0 => ?_⟩
      obtain ⟨S', hS'⟩ := hflow P.toUnbundled
      have heq := eviFlow_eq_at_origin P.flow hS' P.o_mem (subset_closure P.o_mem)
        (mul_nonneg (Nat.cast_nonneg N) hτ.le)
      rw [heq]
      exact hU P.toUnbundled S' hS' τ hτ N U hsch h0
    · rintro ⟨C, hC, hW⟩
      exact ⟨C, hC, fun P S hS τ hτ N U hsch h0 => hW (P.withFlow hS) τ hτ N U hsch h0⟩
  have hII : RateUnitUnbundledII.{u} ↔ RateUnitCondII.{u} := by
    constructor
    · rintro ⟨C, hC, hU⟩
      refine ⟨C, hC, fun P hL N U hsch h0 => ?_⟩
      obtain ⟨S', hS'⟩ := hflow P.toUnbundled
      have heq := eviFlow_eq_at_origin P.flow hS' P.o_mem (subset_closure P.o_mem)
        (Nat.cast_nonneg N)
      rw [heq]
      exact hU P.toUnbundled S' hS' hL N U hsch h0
    · rintro ⟨C, hC, hW⟩
      exact ⟨C, hC, fun P S hS hL N U hsch h0 => hW (P.withFlow hS) hL N U hsch h0⟩
  have hIII : RateUnitUnbundledIII.{u} ↔ RateUnitCondIII.{u} := by
    constructor
    · intro hU P hex
      obtain ⟨S', hS'⟩ := hflow P.toUnbundled
      obtain ⟨C, hC, τ₁, hτ₁, hbd⟩ := hU P.toUnbundled S' hS' hex
      refine ⟨C, hC, τ₁, hτ₁, fun τ hτ hτ1 U hsch h0 n hn => ?_⟩
      have heq := eviFlow_eq_at_origin P.flow hS' P.o_mem (subset_closure P.o_mem)
        (mul_nonneg (Nat.cast_nonneg n) hτ.le)
      rw [heq]
      exact hbd τ hτ hτ1 U hsch h0 n hn
    · intro hW P S hS hex
      exact hW (P.withFlow hS) hex
  exact ⟨hI.trans (p_rate_unit_withFlow.1.trans hII.symm),
    hII.trans (p_rate_unit_withFlow.2.trans hIII.symm)⟩

/-! ### Full-`[0, 1]` interpolation remark (piecewise-constant and geodesic interpolants) -/

/-- On a `CBB0ProblemWithFlow`, a grid-node `O(τ)` bound on `[0, 1]` upgrades to a uniform
`(C + 2 L) τ` bound on all of `t ∈ [0, 1]` (including the last partial cell) for both the
right-endpoint piecewise-constant interpolant `piecewiseConstant τ U` and every minimizing
geodesic interpolant `IsGeodesicInterpolant τ U u`. -/
theorem rateUnit_interp_of_grid (P : CBB0ProblemWithFlow.{u}) {τ C : ℝ} (hτ : 0 < τ)
    {U : ℕ → P.X} (hU : IsMMScheme P.φ τ U) (h0 : U 0 = P.o)
    (hgrid : ∀ n : ℕ, (n : ℝ) * τ ≤ 1 → dist (U n) (P.S ((n : ℝ) * τ) P.o) ≤ C * τ) :
    (∀ t ∈ Icc (0 : ℝ) 1,
      dist (piecewiseConstant τ U t) (P.S t P.o) ≤ (C + 2 * P.L) * τ) ∧
    (∀ u : ℝ → P.X, IsGeodesicInterpolant τ U u →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u t) (P.S t P.o) ≤ (C + 2 * P.L) * τ) := by
  -- Every step has length `≤ P.L * τ` via `ms_step_slope_mono_endpoint` and
  -- `ms_step_dist_le_slope_endpoint` at `λ = 0`.
  have hslope_le : ∀ k : ℕ,
      metricSlope P.φ (U k) < ⊤ ∧ (metricSlope P.φ (U k)).toReal ≤ P.L := by
    intro k
    induction k with
    | zero =>
      rw [h0]; exact ⟨P.slope_fin, le_rfl⟩
    | succ m ih =>
      have hm_dom : U m ∈ dom P.φ := hU.mem_dom hτ m
      have hfin_next : metricSlope P.φ (U (m + 1)) < ⊤ :=
        lt_of_le_of_lt (cp_euler_slope_step P.properLSC.neverBot hτ (hU.step m) hm_dom)
          (EReal.coe_lt_top _)
      obtain ⟨γ, hγ, hcv⟩ := P.convex (U m) hm_dom (U (m + 1)) (hU.mem_dom hτ (m + 1))
      have hmono := ms_step_slope_mono_endpoint P.properLSC.neverBot le_rfl hτ (by norm_num)
        (hU.step m) hm_dom ih.1 hγ hcv
      simp only [zero_mul, add_zero, one_mul] at hmono
      exact ⟨hfin_next, hmono.trans ih.2⟩
  have hstep_le : ∀ k : ℕ, dist (U k) (U (k + 1)) ≤ P.L * τ := by
    intro k
    have hk_dom : U k ∈ dom P.φ := hU.mem_dom hτ k
    obtain ⟨γ, hγ, hcv⟩ := P.convex (U k) hk_dom (U (k + 1)) (hU.mem_dom hτ (k + 1))
    have hd := ms_step_dist_le_slope_endpoint P.properLSC.neverBot le_rfl hτ
      (hU.step k) hk_dom (hslope_le k).1 hγ hcv
    simp only [zero_mul, add_zero, one_mul] at hd
    exact (div_le_iff₀ hτ).1 (hd.trans (hslope_le k).2)
  -- The flow moves at speed `≤ P.L`.
  have hflow_lip : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → dist (P.S t P.o) (P.S s P.o) ≤ (t - s) * P.L := by
    intro s t hs hst
    have hcoe : (P.L : EReal) = metricSlope P.φ P.o :=
      EReal.coe_toReal P.slope_fin.ne
        (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg P.φ P.o)).ne'
    have h := (P.flow.solution P.o P.o_mem).dist_le_of_slope P.properLSC.neverBot le_rfl
      (by rw [P.flow.map_zero P.o P.o_mem]; exact P.flow.startsAt P.o P.o_mem)
      (by rw [P.flow.map_zero P.o P.o_mem]; exact P.o_mem)
      (by rw [P.flow.map_zero P.o P.o_mem, hcoe]) hs hst
    simpa using h
  -- Shared cell decomposition at `n = ⌊t / τ⌋₊`.
  have hcell : ∀ t ∈ Icc (0 : ℝ) 1,
      let n : ℕ := ⌊t / τ⌋₊
      (n : ℝ) * τ ≤ t ∧ t < ((n : ℝ) + 1) * τ ∧
      dist (U n) (P.S t P.o) ≤ (C + P.L) * τ := by
    intro t ht
    set n : ℕ := ⌊t / τ⌋₊
    have hq_nn : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
    have hn_le : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτ).1 (Nat.floor_le hq_nn)
    have ht_lt : t < ((n : ℝ) + 1) * τ := (div_lt_iff₀ hτ).1 (Nat.lt_floor_add_one (t / τ))
    have h1 := hgrid n (hn_le.trans ht.2)
    have h2 : dist (P.S ((n : ℝ) * τ) P.o) (P.S t P.o) ≤ P.L * τ := by
      rw [dist_comm]
      exact (hflow_lip (mul_nonneg (Nat.cast_nonneg n) hτ.le) hn_le).trans
        (by nlinarith [P.L_nonneg])
    have htri := dist_triangle (U n) (P.S ((n : ℝ) * τ) P.o) (P.S t P.o)
    exact ⟨hn_le, ht_lt, by linarith⟩
  refine ⟨fun t ht => ?_, fun u hu t ht => ?_⟩
  · set n : ℕ := ⌊t / τ⌋₊
    obtain ⟨hn_le, ht_lt, hUn⟩ := hcell t ht
    have hpc_dist : dist (piecewiseConstant τ U t) (U n) ≤ P.L * τ := by
      unfold piecewiseConstant
      rcases hn_le.eq_or_lt with heq | hlt
      · have hceil : ⌈t / τ⌉₊ = n := by
          rw [← heq, mul_div_cancel_right₀ _ hτ.ne', Nat.ceil_natCast]
        rw [hceil, dist_self]; exact mul_nonneg P.L_nonneg hτ.le
      · have hceil : ⌈t / τ⌉₊ = n + 1 := by
          have h1 : (n : ℝ) < t / τ := (lt_div_iff₀ hτ).2 hlt
          have h2 : t / τ ≤ ((n + 1 : ℕ) : ℝ) := by
            push_cast; exact (div_le_iff₀ hτ).2 ht_lt.le
          have hge : n + 1 ≤ ⌈t / τ⌉₊ := Nat.succ_le_of_lt (Nat.lt_ceil.2 h1)
          have hle : ⌈t / τ⌉₊ ≤ n + 1 := Nat.ceil_le.2 h2
          omega
        rw [hceil, dist_comm]
        exact hstep_le n
    have htri := dist_triangle (piecewiseConstant τ U t) (U n) (P.S t P.o)
    linarith
  · set n : ℕ := ⌊t / τ⌋₊
    obtain ⟨hn_le, ht_lt, hUn⟩ := hcell t ht
    set θ : ℝ := (t - (n : ℝ) * τ) / τ
    have hθ : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hn_le) hτ.le,
        (div_le_one hτ).2 (by linarith)⟩
    have ht_eq : ((n : ℝ) + θ) * τ = t := by
      dsimp only [θ]; field_simp [hτ.ne']; ring
    obtain ⟨γ, hγ, huγ⟩ := hu n
    have hu_eq : u t = γ θ := by rw [← ht_eq]; exact huγ θ hθ
    have hgeo_dist : dist (u t) (U n) ≤ P.L * τ := by
      rw [hu_eq]
      have hd := hγ.1.dist_eq θ hθ 0 zero_mem_unit
      rw [hγ.2.1, hγ.2.2, zero_sub, abs_neg, abs_of_nonneg hθ.1] at hd
      rw [hd]
      exact (mul_le_of_le_one_left dist_nonneg hθ.2).trans (hstep_le n)
    have htri := dist_triangle (u t) (U n) (P.S t P.o)
    linarith

end MainEquivalence

end CurvatureSign
