module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy

/-!
# Section 4.1: the reduced form of the LMS condition (`ex:reduced`)

Definition `prelim:matrix` in `sec-prelim.tex` gives `ex:eq-ARQ`, `ex:eq-F`, and `ex:eq-B`.
Proposition `ex:reduced` and its proof in `sec-examples.tex` give `ex:eq-three` and `ex:eq-hess`.

A twice differentiable density is given by three functions `E E1 E2 : ℝ → ℝ` with
`HasDerivAt E (E1 u) u` and `HasDerivAt E1 (E2 u) u` for `u > 0`.

* `Aq`, `Rq`, `Qq`, `Fq`, `Tq` — the quantities `A`, `R`, `Q`, `F_λ` and the third quantity
  `A + u(2E' - λ)/4` of `ex:eq-three`.
* `Bform` — the quadratic form of the matrix `B_λ(u)` (`ex:eq-B`); `hessForm` — the
  right-hand side of `ex:eq-hess`.
* `hessForm_eq_Bform` — the substitution `x = d(ξ₁ - ξ₂)/2`, `y = -ξ₂`;
  `det_Bform` — `det B_λ = F_λ/(4d)`; `Bform_nonneg` — the three conditions `ex:eq-three`
  imply `B_λ ≥ 0`.
* **The matrix-to-`N` bridge**, direction used by all examples:
  `convexOn_Nfun_of_hessForm_nonneg` (the second derivative of `Nfun` along every line of
  `(0,∞)²` is `m · hessForm`, computed in Lean with the chain rule),
  `antitoneOn_Nfun_of_R` (part (a)), and
  `ex_reduced_sufficient`: for a `C²` density, `(d-1)R ≥ 0` and `ex:eq-three` for all
  `u > 0` imply `LMSCondition d λ E` (Sec2).

The converse `LMSCondition ⇒ ex:eq-three` and the full equivalence `ex_reduced_iff` are in
`Sec4/ReducedConverse.lean`.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2

/-- `A(u) = u² E''(u)`. -/
def Aq (E2 : ℝ → ℝ) (u : ℝ) : ℝ := u ^ 2 * E2 u

/-- `R(u) = u E'(u) - E(u)`. -/
def Rq (E E1 : ℝ → ℝ) (u : ℝ) : ℝ := u * E1 u - E u

/-- `Q(u) = d A(u) - (d-1) R(u)`. -/
def Qq (d : ℕ) (E E1 E2 : ℝ → ℝ) (u : ℝ) : ℝ := d * Aq E2 u - (d - 1) * Rq E E1 u

/-- `F_λ(u) = Q u (2E' - λ) + R (4A - dR)` (`ex:eq-F`). -/
def Fq (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) : ℝ :=
  Qq d E E1 E2 u * u * (2 * E1 u - lam) + Rq E E1 u * (4 * Aq E2 u - d * Rq E E1 u)

/-- The third quantity of `ex:eq-three`: `A + u (2E' - λ)/4`. -/
noncomputable def Tq (lam : ℝ) (E1 E2 : ℝ → ℝ) (u : ℝ) : ℝ := Aq E2 u + u * (2 * E1 u - lam) / 4

/-- The quadratic form `(x,y) B_λ(u) (x,y)ᵀ` of the matrix `ex:eq-B`. -/
noncomputable def Bform (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  (Aq E2 u - (d - 1) / d * Rq E E1 u) * x ^ 2 + 2 * (Aq E2 u - Rq E E1 u / 2) * x * y
    + Tq lam E1 E2 u * y ^ 2

/-- The right-hand side of `ex:eq-hess`: `(u/γ²) D²N[(ρ ξ₁, γ ξ₂)]²`. -/
def hessForm (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u X Y : ℝ) : ℝ :=
  d * Qq d E E1 E2 u * X ^ 2 + 2 * d * (d * Rq E E1 u - (d + 2) * Aq E2 u) * X * Y
    + ((d + 2) ^ 2 * Aq E2 u - d * (d + 1) * Rq E E1 u + u * (2 * E1 u - lam)) * Y ^ 2

section Algebra

variable {d : ℕ} {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u : ℝ}

/-- `ex:eq-hess` is `4 (x,y) B_λ (x,y)ᵀ` with `x = d(ξ₁ - ξ₂)/2`, `y = -ξ₂`. -/
theorem hessForm_eq_Bform (hd : d ≠ 0) (X Y : ℝ) :
    hessForm d lam E E1 E2 u X Y = 4 * Bform d lam E E1 E2 u (d * (X - Y) / 2) (-Y) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [hessForm, Bform, Qq, Tq]
  field_simp
  ring

/-- `det B_λ = F_λ / (4d)`. -/
theorem det_Bform (hd : d ≠ 0) :
    (Aq E2 u - (d - 1) / d * Rq E E1 u) * Tq lam E1 E2 u - (Aq E2 u - Rq E E1 u / 2) ^ 2
      = Fq d lam E E1 E2 u / (4 * d) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [Fq, Qq, Tq]
  field_simp
  ring

/-- A real binary quadratic form with nonnegative diagonal and determinant is nonnegative. -/
theorem quad_nonneg {α β τ : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hdet : 0 ≤ α * τ - β ^ 2)
    (x y : ℝ) : 0 ≤ α * x ^ 2 + 2 * β * x * y + τ * y ^ 2 := by
  rcases hα.eq_or_lt with h0 | hpos
  · have hβ : β = 0 := by
      have h1 : β ^ 2 ≤ 0 := by rw [← h0] at hdet; linarith
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg β))
    rw [← h0, hβ]
    have := mul_nonneg hτ (sq_nonneg y)
    linarith
  · have h : α * (α * x ^ 2 + 2 * β * x * y + τ * y ^ 2)
        = (α * x + β * y) ^ 2 + (α * τ - β ^ 2) * y ^ 2 := by ring
    have h2 : 0 ≤ α * (α * x ^ 2 + 2 * β * x * y + τ * y ^ 2) := by
      rw [h]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
    exact nonneg_of_mul_nonneg_right h2 hpos

/-- **`ex:eq-three` ⇒ `B_λ(u) ≥ 0`**, including degenerate points with `Q = 0`. -/
theorem Bform_nonneg (hd : d ≠ 0) (hQ : 0 ≤ Qq d E E1 E2 u) (hF : 0 ≤ Fq d lam E E1 E2 u)
    (hT : 0 ≤ Tq lam E1 E2 u) (x y : ℝ) : 0 ≤ Bform d lam E E1 E2 u x y := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hα : Aq E2 u - (d - 1) / d * Rq E E1 u = Qq d E E1 E2 u / d := by
    simp only [Qq]
    field_simp
  refine quad_nonneg (by rw [hα]; exact div_nonneg hQ hd'.le) hT ?_ x y
  rw [det_Bform hd]
  exact div_nonneg hF (by positivity)

/-- `ex:eq-three` ⇒ the form `ex:eq-hess` is nonnegative. -/
theorem hessForm_nonneg (hd : d ≠ 0) (hQ : 0 ≤ Qq d E E1 E2 u) (hF : 0 ≤ Fq d lam E E1 E2 u)
    (hT : 0 ≤ Tq lam E1 E2 u) (X Y : ℝ) : 0 ≤ hessForm d lam E E1 E2 u X Y := by
  rw [hessForm_eq_Bform hd]
  exact mul_nonneg (by norm_num) (Bform_nonneg hd hQ hF hT _ _)

/-- "At every point with `Q(u) > 0` the third inequality in `ex:eq-three` follows from the
second." -/
theorem Tq_nonneg_of_Qq_pos (hd : d ≠ 0) (hQ : 0 < Qq d E E1 E2 u)
    (hF : 0 ≤ Fq d lam E E1 E2 u) : 0 ≤ Tq lam E1 E2 u := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hα : Aq E2 u - (d - 1) / d * Rq E E1 u = Qq d E E1 E2 u / d := by
    simp only [Qq]
    field_simp
  have hdet := det_Bform (lam := lam) (E := E) (E1 := E1) (E2 := E2) (u := u) hd
  rw [hα] at hdet
  have hα0 : 0 < Qq d E E1 E2 u / d := div_pos hQ hd'
  have h1 : 0 ≤ Fq d lam E E1 E2 u / (4 * d) := div_nonneg hF (by positivity)
  by_contra hneg
  have hneg' : Tq lam E1 E2 u < 0 := lt_of_not_ge hneg
  have h2 := mul_neg_of_pos_of_neg hα0 hneg'
  have h3 := sq_nonneg (Aq E2 u - Rq E E1 u / 2)
  linarith

end Algebra

/-! ### `Nfun` along a line of the quadrant, in exponential form -/

section Line

variable (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (ρ0 a γ0 b : ℝ)

/-- `ρ(t) = ρ₀ + t a`. -/
def lr (t : ℝ) : ℝ := ρ0 + t * a

/-- `γ(t) = γ₀ + t b`. -/
def lc (t : ℝ) : ℝ := γ0 + t * b

/-- `ξ₁(t) = a / ρ(t)`. -/
noncomputable def lξ (t : ℝ) : ℝ := a * (lr ρ0 a t)⁻¹

/-- `ξ₂(t) = b / γ(t)`. -/
noncomputable def lη (t : ℝ) : ℝ := b * (lc γ0 b t)⁻¹

/-- `m(t) = (ρ/γ)^d`, written as an exponential. -/
noncomputable def lm (t : ℝ) : ℝ :=
  Real.exp (d * (Real.log (lr ρ0 a t) - Real.log (lc γ0 b t)))

/-- `u(t) = γ^{d+2}/ρ^d`, written as an exponential. -/
noncomputable def lu (t : ℝ) : ℝ :=
  Real.exp ((d + 2) * Real.log (lc γ0 b t) - d * Real.log (lr ρ0 a t))

/-- `N` along the line. -/
noncomputable def lG (t : ℝ) : ℝ :=
  lm d ρ0 a γ0 b t * E (lu d ρ0 a γ0 b t) - lam / 2 * (lc γ0 b t * lc γ0 b t)

/-- First derivative of `N` along the line. -/
noncomputable def lG1 (t : ℝ) : ℝ :=
  lm d ρ0 a γ0 b t * (d * (lξ ρ0 a t - lη γ0 b t)) * E (lu d ρ0 a γ0 b t)
    + lm d ρ0 a γ0 b t * (E1 (lu d ρ0 a γ0 b t)
      * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)))
    - lam * lc γ0 b t * b

/-- Second derivative of `N` along the line (raw product-rule form). -/
noncomputable def lW (t : ℝ) : ℝ :=
  (lm d ρ0 a γ0 b t * (d * (lξ ρ0 a t - lη γ0 b t)) * (d * (lξ ρ0 a t - lη γ0 b t))
      + lm d ρ0 a γ0 b t * (d * (lη γ0 b t ^ 2 - lξ ρ0 a t ^ 2))) * E (lu d ρ0 a γ0 b t)
    + lm d ρ0 a γ0 b t * (d * (lξ ρ0 a t - lη γ0 b t))
      * (E1 (lu d ρ0 a γ0 b t)
        * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)))
    + (lm d ρ0 a γ0 b t * (d * (lξ ρ0 a t - lη γ0 b t))
        * (E1 (lu d ρ0 a γ0 b t)
          * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)))
      + lm d ρ0 a γ0 b t
        * (E2 (lu d ρ0 a γ0 b t)
            * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t))
            * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t))
          + E1 (lu d ρ0 a γ0 b t)
            * (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)
                * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)
              + lu d ρ0 a γ0 b t * (d * lξ ρ0 a t ^ 2 - (d + 2) * lη γ0 b t ^ 2))))
    - lam * b * b

variable {d lam E E1 E2 ρ0 a γ0 b}

theorem hasDerivAt_lr (t : ℝ) : HasDerivAt (lr ρ0 a) a t := by
  have h := ((hasDerivAt_id t).mul_const a).const_add ρ0
  show HasDerivAt (fun t : ℝ => ρ0 + t * a) a t
  simpa using h

theorem hasDerivAt_lc (t : ℝ) : HasDerivAt (lc γ0 b) b t := by
  have h := ((hasDerivAt_id t).mul_const b).const_add γ0
  show HasDerivAt (fun t : ℝ => γ0 + t * b) b t
  simpa using h

theorem hasDerivAt_lξ {t : ℝ} (hr : lr ρ0 a t ≠ 0) :
    HasDerivAt (lξ ρ0 a) (-(lξ ρ0 a t) ^ 2) t := by
  refine (((hasDerivAt_lr (ρ0 := ρ0) (a := a) t).inv hr).const_mul a).congr_deriv ?_
  simp only [lξ]
  ring

theorem hasDerivAt_lη {t : ℝ} (hc : lc γ0 b t ≠ 0) :
    HasDerivAt (lη γ0 b) (-(lη γ0 b t) ^ 2) t := by
  refine (((hasDerivAt_lc (γ0 := γ0) (b := b) t).inv hc).const_mul b).congr_deriv ?_
  simp only [lη]
  ring

theorem hasDerivAt_lm {t : ℝ} (hr : lr ρ0 a t ≠ 0) (hc : lc γ0 b t ≠ 0) :
    HasDerivAt (lm d ρ0 a γ0 b)
      (lm d ρ0 a γ0 b t * (d * (lξ ρ0 a t - lη γ0 b t))) t := by
  have h1 := (hasDerivAt_lr (ρ0 := ρ0) (a := a) t).log hr
  have h2 := (hasDerivAt_lc (γ0 := γ0) (b := b) t).log hc
  refine (((h1.sub h2).const_mul (d : ℝ)).exp).congr_deriv ?_
  simp only [lm, lξ, lη, Pi.sub_apply]
  ring

theorem hasDerivAt_lu {t : ℝ} (hr : lr ρ0 a t ≠ 0) (hc : lc γ0 b t ≠ 0) :
    HasDerivAt (lu d ρ0 a γ0 b)
      (lu d ρ0 a γ0 b t * ((d + 2) * lη γ0 b t - d * lξ ρ0 a t)) t := by
  have h1 := (hasDerivAt_lr (ρ0 := ρ0) (a := a) t).log hr
  have h2 := (hasDerivAt_lc (γ0 := γ0) (b := b) t).log hc
  refine (((h2.const_mul ((d : ℝ) + 2)).sub (h1.const_mul (d : ℝ))).exp).congr_deriv ?_
  simp only [lu, lξ, lη, Pi.sub_apply]
  ring

theorem lu_pos (t : ℝ) : 0 < lu d ρ0 a γ0 b t := Real.exp_pos _

theorem lm_pos (t : ℝ) : 0 < lm d ρ0 a γ0 b t := Real.exp_pos _

/-- First derivative of `N` along the line. -/
theorem hasDerivAt_lG (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u) {t : ℝ}
    (hr : lr ρ0 a t ≠ 0) (hc : lc γ0 b t ≠ 0) :
    HasDerivAt (lG d lam E ρ0 a γ0 b) (lG1 d lam E E1 ρ0 a γ0 b t) t := by
  have hm := hasDerivAt_lm (d := d) hr hc
  have hu := hasDerivAt_lu (d := d) hr hc
  have he : HasDerivAt (fun y : ℝ => E (lu d ρ0 a γ0 b y)) _ t :=
    (hE1 _ (lu_pos t)).comp t hu
  have hcc := (hasDerivAt_lc (γ0 := γ0) (b := b) t).mul (hasDerivAt_lc (γ0 := γ0) (b := b) t)
  refine ((hm.mul he).sub (hcc.const_mul (lam / 2))).congr_deriv ?_
  simp only [lG1]
  ring

/-- Second derivative of `N` along the line. -/
theorem hasDerivAt_lG1 (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) {t : ℝ}
    (hr : lr ρ0 a t ≠ 0) (hc : lc γ0 b t ≠ 0) :
    HasDerivAt (lG1 d lam E E1 ρ0 a γ0 b) (lW d lam E E1 E2 ρ0 a γ0 b t) t := by
  have hm := hasDerivAt_lm (d := d) hr hc
  have hu := hasDerivAt_lu (d := d) hr hc
  have hξ := hasDerivAt_lξ hr
  have hη := hasDerivAt_lη hc
  have he : HasDerivAt (fun y : ℝ => E (lu d ρ0 a γ0 b y)) _ t :=
    (hE1 _ (lu_pos t)).comp t hu
  have he1 : HasDerivAt (fun y : ℝ => E1 (lu d ρ0 a γ0 b y)) _ t :=
    (hE2 _ (lu_pos t)).comp t hu
  have hlp := (hξ.sub hη).const_mul (d : ℝ)
  have hkp := (hη.const_mul ((d : ℝ) + 2)).sub (hξ.const_mul (d : ℝ))
  have t1 := (hm.mul hlp).mul he
  have t2 := hm.mul (he1.mul (hu.mul hkp))
  have t3 := ((hasDerivAt_lc (γ0 := γ0) (b := b) t).const_mul lam).mul_const b
  refine ((t1.add t2).sub t3).congr_deriv ?_
  simp only [lW, Pi.sub_apply, Pi.mul_apply]
  ring

/-- `γ² = m u`. -/
theorem lc_sq_eq {t : ℝ} (hc : 0 < lc γ0 b t) :
    lc γ0 b t * lc γ0 b t = lm d ρ0 a γ0 b t * lu d ρ0 a γ0 b t := by
  have e : (d : ℝ) * (Real.log (lr ρ0 a t) - Real.log (lc γ0 b t))
      + ((d + 2) * Real.log (lc γ0 b t) - d * Real.log (lr ρ0 a t))
      = Real.log (lc γ0 b t) + Real.log (lc γ0 b t) := by ring
  simp only [lm, lu]
  rw [← Real.exp_add, e, Real.exp_add, Real.exp_log hc]

/-- **`ex:eq-hess`**: the second derivative of `N` along a line is `m` times the form. -/
theorem lW_eq {t : ℝ} (hc : 0 < lc γ0 b t) :
    lW d lam E E1 E2 ρ0 a γ0 b t
      = lm d ρ0 a γ0 b t
        * hessForm d lam E E1 E2 (lu d ρ0 a γ0 b t) (lξ ρ0 a t) (lη γ0 b t) := by
  have hCMU := lc_sq_eq (d := d) (ρ0 := ρ0) (a := a) hc
  have hbb : b * b = (lη γ0 b t) ^ 2 * (lc γ0 b t * lc γ0 b t) := by
    have hc' : lc γ0 b t ≠ 0 := hc.ne'
    simp only [lη]
    field_simp
  simp only [lW, hessForm, Qq, Rq, Aq]
  linear_combination (-lam) * hbb - lam * (lη γ0 b t) ^ 2 * hCMU

/-- The exponential form is `Nfun` at points of the quadrant. -/
theorem lG_eq_Nfun {t : ℝ} (hr : 0 < lr ρ0 a t) (hc : 0 < lc γ0 b t) :
    lG d lam E ρ0 a γ0 b t = Nfun d lam E (lr ρ0 a t, lc γ0 b t) := by
  have hm : lm d ρ0 a γ0 b t = (lr ρ0 a t / lc γ0 b t) ^ d := by
    simp only [lm]
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hr, Real.exp_log hc]
  have hu : lu d ρ0 a γ0 b t = lc γ0 b t ^ (d + 2) / lr ρ0 a t ^ d := by
    have e : ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
    simp only [lu]
    rw [Real.exp_sub, e, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hr, Real.exp_log hc]
  simp only [lG, Nfun, hm, hu]
  ring

end Line

/-! ### The bridge: from the matrix conditions to `LMSCondition` -/

/-- A point of a segment between positive numbers is positive. -/
theorem line_pos {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < x + t * (y - x) := by
  have hm : 0 < min x y := lt_min hx hy
  have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.2 ht.2)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) ht.1
  nlinarith

variable {d : ℕ} {lam : ℝ} {E E1 E2 : ℝ → ℝ}

/-- **Proposition `ex:reduced`(b), sufficiency.**  If `E` is twice differentiable on
`(0,∞)` and the form `ex:eq-hess` is nonnegative for every `u > 0`, then `N_{λ,E}` is convex
on `(0,∞)²`. -/
theorem convexOn_Nfun_of_hessForm_nonneg (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hH : ∀ u : ℝ, 0 < u → ∀ X Y : ℝ, 0 ≤ hessForm d lam E E1 E2 u X Y) :
    ConvexOn ℝ positiveQuadrant (Nfun d lam E) := by
  refine ⟨convex_positiveQuadrant, ?_⟩
  intro p hp q hq α β hα hβ hαβ
  have hp1 : 0 < p.1 := hp.1
  have hp2 : 0 < p.2 := hp.2
  have hq1 : 0 < q.1 := hq.1
  have hq2 : 0 < q.2 := hq.2
  have hrpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lr p.1 (q.1 - p.1) t := fun t ht => line_pos hp1 hq1 ht
  have hcpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lc p.2 (q.2 - p.2) t := fun t ht => line_pos hp2 hq2 ht
  have hD1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (lG d lam E p.1 (q.1 - p.1) p.2 (q.2 - p.2))
        (lG1 d lam E E1 p.1 (q.1 - p.1) p.2 (q.2 - p.2) t) t :=
    fun t ht => hasDerivAt_lG hE1 (hrpos t ht).ne' (hcpos t ht).ne'
  have hD2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (lG1 d lam E E1 p.1 (q.1 - p.1) p.2 (q.2 - p.2))
        (lW d lam E E1 E2 p.1 (q.1 - p.1) p.2 (q.2 - p.2) t) t :=
    fun t ht => hasDerivAt_lG1 hE1 hE2 (hrpos t ht).ne' (hcpos t ht).ne'
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ lW d lam E E1 E2 p.1 (q.1 - p.1) p.2 (q.2 - p.2) t := by
    intro t ht
    rw [lW_eq (hcpos t ht)]
    exact mul_nonneg (lm_pos t).le (hH _ (lu_pos t) _ _)
  have hmono : MonotoneOn (lG1 d lam E E1 p.1 (q.1 - p.1) p.2 (q.2 - p.2)) (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hD2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD2 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hD2 t (interior_subset ht)).deriv]
        exact hW t (interior_subset ht))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (lG d lam E p.1 (q.1 - p.1) p.2 (q.2 - p.2)) :=
    MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
      (fun t ht => (hD1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      ((hmono.mono interior_subset).congr
        (fun t ht => ((hD1 t (interior_subset ht)).deriv).symm))
  have hβ' : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
  have key := hconv.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) hα hβ hαβ
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at key
  rw [lG_eq_Nfun (hrpos β hβ') (hcpos β hβ'),
    lG_eq_Nfun (hrpos 0 ⟨le_rfl, zero_le_one⟩) (hcpos 0 ⟨le_rfl, zero_le_one⟩),
    lG_eq_Nfun (hrpos 1 ⟨zero_le_one, le_rfl⟩) (hcpos 1 ⟨zero_le_one, le_rfl⟩)] at key
  have e0 : (lr p.1 (q.1 - p.1) 0, lc p.2 (q.2 - p.2) 0) = p := by
    ext <;> simp [lr, lc]
  have e1 : (lr p.1 (q.1 - p.1) 1, lc p.2 (q.2 - p.2) 1) = q := by
    ext <;> simp [lr, lc]
  have eβ : (lr p.1 (q.1 - p.1) β, lc p.2 (q.2 - p.2) β) = α • p + β • q := by
    have hα' : α = 1 - β := by linarith
    subst hα'
    ext
    · simp only [lr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [lc, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [e0, e1, eβ] at key
  exact key

/-- **Proposition `ex:reduced`(a), sufficiency.**  If `(d-1) R(u) ≥ 0` for all `u > 0`, then
`ρ ↦ (d-1) N_{λ,E}(ρ, γ)` is non-increasing for every `γ > 0`. -/
theorem antitoneOn_Nfun_of_R (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u) {γ : ℝ} (hγ : 0 < γ) :
    AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0) := by
  have hr : ∀ t ∈ Ioi (0 : ℝ), 0 < lr 0 1 t := fun t ht => by
    simp only [lr]
    linarith [show (0 : ℝ) < t from ht]
  have hc : ∀ t : ℝ, 0 < lc γ 0 t := fun t => by
    simp only [lc]
    linarith
  have hD : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => ((d : ℝ) - 1) * lG d lam E 0 1 γ 0 t)
        (((d : ℝ) - 1) * lG1 d lam E E1 0 1 γ 0 t) t :=
    fun t ht => (hasDerivAt_lG hE1 (hr t ht).ne' (hc t).ne').const_mul _
  have hanti : AntitoneOn (fun t : ℝ => ((d : ℝ) - 1) * lG d lam E 0 1 γ 0 t) (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
    have ht0 : (0 : ℝ) < t := ht'
    rw [(hD t ht').deriv]
    have e : ((d : ℝ) - 1) * lG1 d lam E E1 0 1 γ 0 t
        = -(lm d 0 1 γ 0 t * d * t⁻¹ * (((d : ℝ) - 1) * Rq E E1 (lu d 0 1 γ 0 t))) := by
      simp only [lG1, lξ, lη, lr, Rq]
      ring
    rw [e, neg_nonpos]
    have h1 : 0 ≤ lm d 0 1 γ 0 t * d * t⁻¹ :=
      mul_nonneg (mul_nonneg (lm_pos t).le (Nat.cast_nonneg d)) (inv_nonneg.2 ht0.le)
    exact mul_nonneg h1 (hR _ (lu_pos t))
  intro x hx y hy hxy
  have h := hanti hx hy hxy
  have ex : lG d lam E 0 1 γ 0 x = Nfun d lam E (x, γ) := by
    rw [lG_eq_Nfun (hr x hx) (hc x)]
    simp [lr, lc]
  have ey : lG d lam E 0 1 γ 0 y = Nfun d lam E (y, γ) := by
    rw [lG_eq_Nfun (hr y hy) (hc y)]
    simp [lr, lc]
  show ((d : ℝ) - 1) * Nfun d lam E (y, γ) ≤ ((d : ℝ) - 1) * Nfun d lam E (x, γ)
  rw [← ex, ← ey]
  exact h

/-- **The matrix-to-`N` bridge.**  For a twice differentiable density, `(d-1)R ≥ 0` and
nonnegativity of the form `ex:eq-hess` for all `u > 0` imply the LMS condition. -/
theorem lmsCondition_of_hessForm_nonneg (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u)
    (hH : ∀ u : ℝ, 0 < u → ∀ X Y : ℝ, 0 ≤ hessForm d lam E E1 E2 u X Y) :
    LMSCondition d lam E :=
  ⟨convexOn_Nfun_of_hessForm_nonneg hE1 hE2 hH, fun _ hγ => antitoneOn_Nfun_of_R hE1 hR hγ⟩

/-- **Proposition `ex:reduced`, sufficiency.**  For `d ≥ 1` and a twice differentiable
density: if `(d-1) R ≥ 0` and the three inequalities `ex:eq-three`
(`Q ≥ 0`, `F_λ ≥ 0`, `A + u(2E'-λ)/4 ≥ 0`) hold for all `u > 0`, then `E` satisfies the LMS
condition with constant `λ`. -/
theorem ex_reduced_sufficient (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u)
    (h3 : ∀ u : ℝ, 0 < u →
      0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u) :
    LMSCondition d lam E :=
  lmsCondition_of_hessForm_nonneg hE1 hE2 hR
    (fun u hu X Y => hessForm_nonneg hd (h3 u hu).1 (h3 u hu).2.1 (h3 u hu).2.2 X Y)

end EVIPaper.Sec4
