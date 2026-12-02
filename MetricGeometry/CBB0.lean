module

/- Part of the shared library `MetricGeometry` (first written for the CurvatureSign project):
   Alexandrov curvature bounded below by zero, the comparison-angle condition, its equivalence
   with copositivity of the (1+3)-point quadratic form, and point-on-side comparison.
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geodesic

/-!
# Curvature bounded below by zero (`CBB(0)`)

* `compAngle`, `CBB0` — the Alexandrov `(1+3)`-point comparison-angle condition
  `∠̃₀(m; a, b) + ∠̃₀(m; b, c) + ∠̃₀(m; c, a) ≤ 2π` (Alexander–Kapovitch–Petrunin,
  Definitions 8.1 and 8.2(a)).
* `CBB0Quad`, `cbb0_iff_quadForm` — pointwise equivalence between `CBB0` and **copositivity**
  (nonnegativity on `t_a, t_b, t_c ≥ 0`, not positive semidefiniteness) of the linear-in-`d²`
  `(1+3)`-point quadratic form (Alexander–Kapovitch–Petrunin, Exercise 10.9).
* `cbb0_semiconcave_sqDist` — `CBB0` implies `1`-semiconcavity of `½ d²(·, w)` along every
  geodesic (point-on-side comparison, Alexander–Kapovitch–Petrunin, Theorem 8.14(b)).
-/

@[expose] public section

namespace MetricGeometry

open Set Filter Topology
open EVIPaper.Sec2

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

end MetricGeometry
