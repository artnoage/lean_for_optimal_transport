module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.Kernel
public import EVIPaper.Sec4.ShiftedPowers

/-! Weighted internal energies. The scalar criterion, curvature bounds and counterexamples.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec4.WeightedCriterion

open Set Filter Topology Real
open EVIPaper.Sec2 EVIPaper.Sec4

/-! ### Part 1: Canonical `3×3` weighted LMS form `Mform`, determinant, and `Dlam` (Lemma 1.1) -/

/-- Reaction-transport coefficient `D_λ(u) = 6 u E'(u) - 4 E(u) - λ u`. -/
def Dlam (E E1 : ℝ → ℝ) (lam u : ℝ) : ℝ :=
  6 * (u * E1 u) - 4 * E u - lam * u

/-- Real-dimension `N` quadratic form `B_λ^(N)(u)` (extends canonical `Bform` to real `N`). -/
def BformReal (N lam : ℝ) (E E1 E2 : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  (Aq E2 u - (N - 1) / N * Rq E E1 u) * x ^ 2
    + 2 * (Aq E2 u - Rq E E1 u / 2) * x * y
    + Tq lam E1 E2 u * y ^ 2

/-- Real-dimension `N` determinant `det B_λ^(N)(u)`. -/
def detBReal (N lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Aq E2 u - (N - 1) / N * Rq E E1 u) * Tq lam E1 E2 u
    - (Aq E2 u - Rq E E1 u / 2) ^ 2

/-- Infinite-dimensional LMS quadratic form `B_λ^(∞)(u)`. -/
def BformInf (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  (Aq E2 u - Rq E E1 u) * x ^ 2
    + 2 * (Aq E2 u - Rq E E1 u / 2) * x * y
    + Tq lam E1 E2 u * y ^ 2

/-- Determinant `C_λ(u) = det B_λ^(∞)(u) = (A - R)(u E'/2 - λ u/4) - R²/4`. -/
def Clam (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Aq E2 u - Rq E E1 u) * (u * E1 u / 2 - lam * u / 4) - Rq E E1 u ^ 2 / 4

/-- The `3×3` weighted LMS quadratic form `vᵀ M_λ(u, α, κ) v` built directly on canonical
`EVIPaper.Sec4.Bform`. -/
def Mform (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u alpha kappa x1 x2 s : ℝ) : ℝ :=
  Bform d lam E E1 E2 u x1 x2
    + 2 * (Rq E E1 u * alpha / d) * x1 * s
    + (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * s ^ 2

/-- Determinant of the `3×3` weighted LMS matrix `M_λ(u, α, κ)` in terms of canonical
`Fq`, `Rq`, `Tq`. -/
def detM (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u alpha kappa : ℝ) : ℝ :=
  (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * (Fq d lam E E1 E2 u / (4 * d))
    - (Rq E E1 u * alpha / d) ^ 2 * Tq lam E1 E2 u

/-- Raw second variation `f'' - λ u (A² + g²)` from the `LMS23` characteristic equations. -/
def weightedQRaw (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u T H2 A W g2 K : ℝ) : ℝ :=
  let B := T - W
  let psi_dd := B ^ 2 - H2 - 4 * g2 - 2 * A * B - K
  Aq E2 u * (2 * A - B) ^ 2 + (u * E1 u) * (2 * A ^ 2 + 2 * g2) - Rq E E1 u * psi_dd
    - lam * u * (A ^ 2 + g2)

/-- Decomposed form `(B, -2A) B_λ^(∞) (B, -2A)ᵀ + R H² + D_λ g² + R K`. -/
def weightedQDecomp (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u T H2 A W g2 K : ℝ) : ℝ :=
  let B := T - W
  BformInf lam E E1 E2 u B (-2 * A)
    + Rq E E1 u * H2 + Dlam E E1 lam u * g2 + Rq E E1 u * K

theorem BformReal_nat (d : ℕ) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u x y : ℝ) :
    BformReal (d : ℝ) lam E E1 E2 u x y = Bform d lam E E1 E2 u x y := rfl

theorem detBReal_nat {d : ℕ} (hd : d ≠ 0) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    detBReal (d : ℝ) lam E E1 E2 u = Fq d lam E E1 E2 u / (4 * d) :=
  det_Bform hd

theorem det_BformInf (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    (Aq E2 u - Rq E E1 u) * Tq lam E1 E2 u - (Aq E2 u - Rq E E1 u / 2) ^ 2
      = Clam lam E E1 E2 u := by
  simp only [Tq, Clam]
  ring

/-- Lemma 1.1(0): exact equality between raw characteristic second variation and
the `B_λ^(∞)` decomposition. -/
theorem weightedQRaw_eq_decomp (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u T H2 A W g2 K : ℝ) :
    weightedQRaw lam E E1 E2 u T H2 A W g2 K
      = weightedQDecomp lam E E1 E2 u T H2 A W g2 K := by
  simp only [weightedQRaw, weightedQDecomp, BformInf, Tq, Dlam, Rq]
  ring

/-- Lemma 1.1(1): exact `3×3` matrix reduction onto canonical `Mform`. -/
theorem weightedQDecomp_eq_Mform {d : ℕ} (hd : d ≠ 0) (lam : ℝ) (E E1 E2 : ℝ → ℝ)
    (u alpha kappa x1 x2 s H02 : ℝ) :
    weightedQDecomp lam E E1 E2 u (x1 + alpha * s) ((x1 + alpha * s) ^ 2 / d + H02)
      (-x2 / 2) (alpha * s) (s ^ 2) (kappa * s ^ 2)
    = Rq E E1 u * H02 + Mform d lam E E1 E2 u alpha kappa x1 x2 s := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [weightedQDecomp, Mform, Bform, BformInf]
  field_simp [hd']
  ring

/-- Lemma 1.1(2): exact determinant factorization
`det M_λ = (D_λ + R κ) (F_λ / (4d)) + (R α² / d) C_λ`. -/
theorem detM_eq {d : ℕ} (hd : d ≠ 0) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u alpha kappa : ℝ) :
    detM d lam E E1 E2 u alpha kappa =
      (Dlam E E1 lam u + Rq E E1 u * kappa) * (Fq d lam E E1 E2 u / (4 * d))
        + (Rq E E1 u * alpha ^ 2 / d) * Clam lam E E1 E2 u := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [detM, Fq, Qq, Tq, Clam]
  field_simp [hd']
  ring

/-- Lemma 1.1(3) (finite real `N ≠ 0`): `D_λ = 4 ((N - 1)/N) R + 4 (1, -1) B_λ^(N) (1, -1)ᵀ`. -/
theorem Dlam_eq_BformReal {N : ℝ} (hN : N ≠ 0) (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    Dlam E E1 lam u =
      4 * ((N - 1) / N) * Rq E E1 u + 4 * BformReal N lam E E1 E2 u 1 (-1) := by
  simp only [Dlam, BformReal, Tq, Rq]
  field_simp [hN]
  ring

/-- Lemma 1.1(3) (`N = ∞`): `D_λ = 4 R + 4 (1, -1) B_λ^(∞) (1, -1)ᵀ`. -/
theorem Dlam_eq_BformInf (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u : ℝ) :
    Dlam E E1 lam u =
      4 * Rq E E1 u + 4 * BformInf lam E E1 E2 u 1 (-1) := by
  simp only [Dlam, BformInf, Tq, Rq]
  ring

/-! ### Part 2: Non-smooth `LMSInfCondition`, smooth equivalence, and no Bakry–Émery shift -/

/-- The upper half-plane `{(σ, γ) ∈ ℝ² | γ > 0}` on which `N_λ^(∞)` is defined. -/
def upperHalfPlane : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.2}

/-- The `d = ∞` LMS function `N_λ^(∞)(σ, γ) = e^(σ/γ) E(γ² e^(-σ/γ)) - (λ/2) γ²`. -/
def NfunInf (lam : ℝ) (E : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (z.1 / z.2) * E (z.2 ^ 2 * Real.exp (-(z.1 / z.2))) - lam / 2 * z.2 ^ 2

/-- Definition 2.1 (`LMS_λ^(∞)`): joint convexity of `N_λ^(∞)` on `ℝ × (0, ∞)` and
monotonicity in `σ`. -/
def LMSInfCondition (lam : ℝ) (E : ℝ → ℝ) : Prop :=
  ConvexOn ℝ upperHalfPlane (NfunInf lam E) ∧
    ∀ γ : ℝ, 0 < γ → Antitone (fun σ : ℝ => NfunInf lam E (σ, γ))

/-- Equation (2.2): linear shear-dilation covariance of `N_λ^(∞)`. -/
theorem NfunInf_shear_dilation (lam : ℝ) (E : ℝ → ℝ) (σ γ a : ℝ) (hγ : 0 < γ) :
    NfunInf lam E (σ + a * γ, γ) =
      Real.exp a * NfunInf lam E (Real.exp (-a / 2) * σ, Real.exp (-a / 2) * γ) := by
  have hea : 0 < Real.exp (-a / 2) := Real.exp_pos _
  have hdiv1 : (σ + a * γ) / γ = σ / γ + a := by field_simp [hγ.ne']
  have hdiv2 : (Real.exp (-a / 2) * σ) / (Real.exp (-a / 2) * γ) = σ / γ := by
    field_simp [hea.ne', hγ.ne']
  have hsq : (Real.exp (-a / 2) * γ) ^ 2 = Real.exp (-a) * γ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 1; ring
  have hexp_mul : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [NfunInf, hdiv1, hdiv2, hsq]
  rw [Real.exp_add, neg_add, Real.exp_add, mul_sub]
  have harg : γ ^ 2 * (Real.exp (-(σ / γ)) * Real.exp (-a)) =
      Real.exp (-a) * γ ^ 2 * Real.exp (-(σ / γ)) := by ring
  rw [harg]
  have h1 : Real.exp (σ / γ) * Real.exp a = Real.exp a * Real.exp (σ / γ) := mul_comm _ _
  have h2 : Real.exp a * (lam / 2 * (Real.exp (-a) * γ ^ 2)) =
      lam / 2 * γ ^ 2 := by
    calc Real.exp a * (lam / 2 * (Real.exp (-a) * γ ^ 2))
        = (Real.exp a * Real.exp (-a)) * (lam / 2 * γ ^ 2) := by ring
      _ = lam / 2 * γ ^ 2 := by rw [hexp_mul, one_mul]
  rw [h1, h2]
  ring

section SmoothLMSInf

private def lσ (σ0 a t : ℝ) : ℝ := σ0 + t * a
private def lγ (γ0 b t : ℝ) : ℝ := γ0 + t * b
private def lw (σ0 a γ0 b t : ℝ) : ℝ := lσ σ0 a t / lγ γ0 b t
private def lξInf (σ0 a γ0 b t : ℝ) : ℝ := (a - lw σ0 a γ0 b t * b) / lγ γ0 b t
private def lηInf (γ0 b t : ℝ) : ℝ := b / lγ γ0 b t
private def lmInf (σ0 a γ0 b t : ℝ) : ℝ := Real.exp (lw σ0 a γ0 b t)
private def luInf (σ0 a γ0 b t : ℝ) : ℝ := lγ γ0 b t ^ 2 * Real.exp (-(lw σ0 a γ0 b t))

private def lGInf (lam : ℝ) (E : ℝ → ℝ) (σ0 a γ0 b t : ℝ) : ℝ :=
  lmInf σ0 a γ0 b t * E (luInf σ0 a γ0 b t) - lam / 2 * lγ γ0 b t ^ 2

private def lGInf1 (lam : ℝ) (E E1 : ℝ → ℝ) (σ0 a γ0 b t : ℝ) : ℝ :=
  lmInf σ0 a γ0 b t *
      (2 * lηInf γ0 b t * (luInf σ0 a γ0 b t * E1 (luInf σ0 a γ0 b t))
        - lξInf σ0 a γ0 b t * Rq E E1 (luInf σ0 a γ0 b t))
    - lam * lγ γ0 b t * b

private lemma luInf_pos {σ0 a γ0 b t : ℝ} (hγ : 0 < lγ γ0 b t) :
    0 < luInf σ0 a γ0 b t := by
  unfold luInf; positivity

private lemma hasDerivAt_lσ (σ0 a t : ℝ) : HasDerivAt (lσ σ0 a) a t := by
  have h := ((hasDerivAt_id t).mul_const a).const_add σ0
  show HasDerivAt (fun s : ℝ => σ0 + s * a) a t
  simpa using h

private lemma hasDerivAt_lγ (γ0 b t : ℝ) : HasDerivAt (lγ γ0 b) b t := by
  have h := ((hasDerivAt_id t).mul_const b).const_add γ0
  show HasDerivAt (fun s : ℝ => γ0 + s * b) b t
  simpa using h

private lemma hasDerivAt_lw {σ0 a γ0 b t : ℝ} (hγ : lγ γ0 b t ≠ 0) :
    HasDerivAt (lw σ0 a γ0 b) (lξInf σ0 a γ0 b t) t := by
  refine ((hasDerivAt_lσ σ0 a t).fun_div (hasDerivAt_lγ γ0 b t) hγ).congr_deriv ?_
  simp only [lξInf, lw]
  field_simp [hγ]

private lemma hasDerivAt_lηInf {γ0 b t : ℝ} (hγ : lγ γ0 b t ≠ 0) :
    HasDerivAt (lηInf γ0 b) (-(lηInf γ0 b t ^ 2)) t := by
  refine (((hasDerivAt_const t b).fun_div (hasDerivAt_lγ γ0 b t) hγ)).congr_deriv ?_
  simp only [lηInf]
  field_simp [hγ]
  ring

private lemma hasDerivAt_lξInf {σ0 a γ0 b t : ℝ} (hγ : lγ γ0 b t ≠ 0) :
    HasDerivAt (lξInf σ0 a γ0 b) (-2 * lηInf γ0 b t * lξInf σ0 a γ0 b t) t := by
  have hnum : HasDerivAt (fun s => a - lw σ0 a γ0 b s * b) (-(lξInf σ0 a γ0 b t * b)) t :=
    ((hasDerivAt_lw hγ).mul_const b).const_sub a
  refine (hnum.fun_div (hasDerivAt_lγ γ0 b t) hγ).congr_deriv ?_
  simp only [lηInf, lξInf, lw]
  field_simp [hγ]
  ring

private lemma hasDerivAt_lmInf {σ0 a γ0 b t : ℝ} (hγ : lγ γ0 b t ≠ 0) :
    HasDerivAt (lmInf σ0 a γ0 b) (lmInf σ0 a γ0 b t * lξInf σ0 a γ0 b t) t := by
  show HasDerivAt (fun s : ℝ => Real.exp (lw σ0 a γ0 b s))
    (Real.exp (lw σ0 a γ0 b t) * lξInf σ0 a γ0 b t) t
  exact (hasDerivAt_lw hγ).exp

private lemma hasDerivAt_luInf {σ0 a γ0 b t : ℝ} (hγ : lγ γ0 b t ≠ 0) :
    HasDerivAt (luInf σ0 a γ0 b)
      (luInf σ0 a γ0 b t * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t)) t := by
  have h1 : HasDerivAt (fun s => lγ γ0 b s ^ 2) (2 * lγ γ0 b t * b) t := by
    convert (hasDerivAt_lγ γ0 b t).pow 2 using 1; ring
  have h2 : HasDerivAt (fun s => Real.exp (-(lw σ0 a γ0 b s)))
      (Real.exp (-(lw σ0 a γ0 b t)) * (-(lξInf σ0 a γ0 b t))) t :=
    (hasDerivAt_lw hγ).neg.exp
  refine (h1.fun_mul h2).congr_deriv ?_
  simp only [luInf, lηInf]
  field_simp [hγ]
  ring

private lemma hasDerivAt_lGInf {lam : ℝ} {E E1 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    {σ0 a γ0 b t : ℝ} (hγ : 0 < lγ γ0 b t) :
    HasDerivAt (lGInf lam E σ0 a γ0 b) (lGInf1 lam E E1 σ0 a γ0 b t) t := by
  have hm := hasDerivAt_lmInf (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ.ne'
  have hu := hasDerivAt_luInf (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ.ne'
  have hEu : HasDerivAt (fun s => E (luInf σ0 a γ0 b s))
      (E1 (luInf σ0 a γ0 b t) * (luInf σ0 a γ0 b t * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t))) t :=
    (hE1 _ (luInf_pos hγ)).comp t hu
  have hquad : HasDerivAt (fun s => lam / 2 * lγ γ0 b s ^ 2) (lam * lγ γ0 b t * b) t := by
    convert ((hasDerivAt_lγ γ0 b t).pow 2).const_mul (lam / 2) using 1; ring
  refine ((hm.fun_mul hEu).fun_sub hquad).congr_deriv ?_
  simp only [lGInf1, Rq]
  ring

private lemma hasDerivAt_lGInf1 {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    {σ0 a γ0 b t : ℝ} (hγ : 0 < lγ γ0 b t) :
    HasDerivAt (lGInf1 lam E E1 σ0 a γ0 b)
      (lmInf σ0 a γ0 b t *
        BformInf lam E E1 E2 (luInf σ0 a γ0 b t) (lξInf σ0 a γ0 b t) (-2 * lηInf γ0 b t)) t := by
  have hm := hasDerivAt_lmInf (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ.ne'
  have hu := hasDerivAt_luInf (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ.ne'
  have hη := hasDerivAt_lηInf (γ0 := γ0) (b := b) hγ.ne'
  have hξ := hasDerivAt_lξInf (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ.ne'
  have hupos := luInf_pos (σ0 := σ0) (a := a) (γ0 := γ0) (b := b) hγ
  have hE1u : HasDerivAt (fun s => E1 (luInf σ0 a γ0 b s))
      (E2 (luInf σ0 a γ0 b t) * (luInf σ0 a γ0 b t * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t))) t :=
    (hE2 _ hupos).comp t hu
  have hEu : HasDerivAt (fun s => E (luInf σ0 a γ0 b s))
      (E1 (luInf σ0 a γ0 b t) * (luInf σ0 a γ0 b t * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t))) t :=
    (hE1 _ hupos).comp t hu
  have huE1 : HasDerivAt (fun s => luInf σ0 a γ0 b s * E1 (luInf σ0 a γ0 b s))
      ((luInf σ0 a γ0 b t * E1 (luInf σ0 a γ0 b t) + Aq E2 (luInf σ0 a γ0 b t))
        * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t)) t := by
    refine (hu.fun_mul hE1u).congr_deriv ?_
    simp only [Aq]; ring
  have hRq : HasDerivAt (fun s => Rq E E1 (luInf σ0 a γ0 b s))
      (Aq E2 (luInf σ0 a γ0 b t) * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t)) t := by
    refine (huE1.fun_sub hEu).congr_deriv ?_
    simp only [Aq]; ring
  have hterm1 : HasDerivAt (fun s => 2 * lηInf γ0 b s * (luInf σ0 a γ0 b s * E1 (luInf σ0 a γ0 b s)))
      (2 * (-(lηInf γ0 b t ^ 2)) * (luInf σ0 a γ0 b t * E1 (luInf σ0 a γ0 b t))
        + 2 * lηInf γ0 b t *
            ((luInf σ0 a γ0 b t * E1 (luInf σ0 a γ0 b t) + Aq E2 (luInf σ0 a γ0 b t))
              * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t))) t :=
    (hη.const_mul 2).fun_mul huE1
  have hterm2 : HasDerivAt (fun s => lξInf σ0 a γ0 b s * Rq E E1 (luInf σ0 a γ0 b s))
      ((-2 * lηInf γ0 b t * lξInf σ0 a γ0 b t) * Rq E E1 (luInf σ0 a γ0 b t)
        + lξInf σ0 a γ0 b t *
            (Aq E2 (luInf σ0 a γ0 b t) * (2 * lηInf γ0 b t - lξInf σ0 a γ0 b t))) t :=
    hξ.fun_mul hRq
  have hlin : HasDerivAt (fun s => lam * lγ γ0 b s * b) (lam * b * b) t := by
    convert (((hasDerivAt_lγ γ0 b t).const_mul lam).mul_const b) using 1
  have hmain := (hm.fun_mul (hterm1.fun_sub hterm2)).fun_sub hlin
  refine hmain.congr_deriv ?_
  have hmu : lmInf σ0 a γ0 b t * luInf σ0 a γ0 b t = lγ γ0 b t ^ 2 := by
    simp only [lmInf, luInf]
    calc Real.exp (lw σ0 a γ0 b t) * (lγ γ0 b t ^ 2 * Real.exp (-(lw σ0 a γ0 b t)))
        = lγ γ0 b t ^ 2 * (Real.exp (lw σ0 a γ0 b t) * Real.exp (-(lw σ0 a γ0 b t))) := by ring
      _ = lγ γ0 b t ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hb2 : b ^ 2 = lγ γ0 b t ^ 2 * lηInf γ0 b t ^ 2 := by
    simp only [lηInf]; field_simp [hγ.ne']
  have hlam_rew : lam * b * b =
      lam * (lmInf σ0 a γ0 b t * luInf σ0 a γ0 b t) * lηInf γ0 b t ^ 2 := by
    rw [hmu]
    calc lam * b * b = lam * b ^ 2 := by ring
      _ = lam * (lγ γ0 b t ^ 2 * lηInf γ0 b t ^ 2) := by rw [hb2]
      _ = lam * lγ γ0 b t ^ 2 * lηInf γ0 b t ^ 2 := by ring
  rw [hlam_rew]
  simp only [BformInf, Tq]
  ring

/-- Proposition 2.1(1): complete smooth characterization of `LMSInfCondition lam E`.
For `C²` densities on `(0, ∞)`, `LMSInfCondition lam E` holds iff `Rq ≥ 0` and
`BformInf ≥ 0` everywhere on `(0, ∞)`. -/
theorem lmsInf_iff_smooth {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    LMSInfCondition lam E ↔
      (∀ u : ℝ, 0 < u → 0 ≤ Rq E E1 u) ∧
      (∀ u : ℝ, 0 < u → ∀ x y : ℝ, 0 ≤ BformInf lam E E1 E2 u x y) := by
  constructor
  · rintro ⟨hconv, hanti⟩
    refine ⟨?_, ?_⟩
    · intro u hu
      have h1 : Antitone (fun σ : ℝ => NfunInf lam E (σ, 1)) := hanti 1 one_pos
      have hderiv : HasDerivAt (fun σ : ℝ => NfunInf lam E (σ, 1))
          (-((Real.exp (-Real.log u)) * Rq E E1 u)) (-Real.log u) := by
        have hm : HasDerivAt (fun σ : ℝ => Real.exp σ) (Real.exp (-Real.log u)) (-Real.log u) :=
          Real.hasDerivAt_exp (-Real.log u)
        have hu_d : HasDerivAt (fun σ : ℝ => Real.exp (-σ))
            (-(Real.exp (-(-Real.log u)))) (-Real.log u) := by
          simpa using (hasDerivAt_id (-Real.log u)).neg.exp
        have hEu : HasDerivAt (fun σ : ℝ => E (Real.exp (-σ)))
            (E1 u * -(Real.exp (-(-Real.log u)))) (-Real.log u) := by
          have hc := HasDerivAt.comp (-Real.log u)
            (by simpa [neg_neg, Real.exp_log hu] using hE1 u hu) hu_d
          exact hc
        have hcomb := (hm.fun_mul hEu).sub_const (lam / 2 * (1 : ℝ) ^ 2)
        have hfun : (fun σ : ℝ => Real.exp σ * E (Real.exp (-σ)) - lam / 2 * (1 : ℝ) ^ 2) =
            fun σ : ℝ => NfunInf lam E (σ, 1) := by
          ext σ; simp [NfunInf]
        rw [hfun] at hcomb
        refine hcomb.congr_deriv ?_
        simp only [Rq, neg_neg, Real.exp_log hu]
        ring
      have hnp : -((Real.exp (-Real.log u)) * Rq E E1 u) ≤ 0 :=
        deriv_nonpos_of_antitoneOn isOpen_univ (mem_univ _)
          (h1.antitoneOn univ) hderiv
      have hexp_pos : 0 < Real.exp (-Real.log u) := Real.exp_pos _
      nlinarith
    · intro u hu x y
      set γ0 : ℝ := Real.sqrt u
      have hγ0 : 0 < γ0 := Real.sqrt_pos.2 hu
      have hγ0_sq : γ0 ^ 2 = u := Real.sq_sqrt hu.le
      set a : ℝ := x * γ0
      set b : ℝ := -(y * γ0 / 2)
      have hS : IsOpen {t : ℝ | 0 < lγ γ0 b t} :=
        isOpen_lt continuous_const (continuous_iff_continuousAt.2 fun t =>
          (hasDerivAt_lγ γ0 b t).continuousAt)
      have h0 : (0 : ℝ) ∈ {t : ℝ | 0 < lγ γ0 b t} := by simp [lγ, hγ0]
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS 0 h0
      have hconvG : ConvexOn ℝ (Metric.ball (0 : ℝ) ε) (lGInf lam E 0 a γ0 b) := by
        refine ⟨convex_ball 0 ε, ?_⟩
        intro s hs t ht α β hα hβ hαβ
        have hst : α • s + β • t ∈ Metric.ball (0 : ℝ) ε := convex_ball 0 ε hs ht hα hβ hαβ
        have hs' : (lσ 0 a s, lγ γ0 b s) ∈ upperHalfPlane := hsub hs
        have ht' : (lσ 0 a t, lγ γ0 b t) ∈ upperHalfPlane := hsub ht
        have heq : ∀ r : ℝ, lGInf lam E 0 a γ0 b r = NfunInf lam E (lσ 0 a r, lγ γ0 b r) := by
          intro r; simp [lGInf, NfunInf, lmInf, luInf, lw]
        rw [heq s, heq t, heq (α • s + β • t)]
        have hlin : (lσ 0 a (α • s + β • t), lγ γ0 b (α • s + β • t)) =
            α • (lσ 0 a s, lγ γ0 b s) + β • (lσ 0 a t, lγ γ0 b t) := by
          have hα' : α = 1 - β := by linarith
          subst hα'
          ext
          · simp only [lσ, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
          · simp only [lγ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
        rw [hlin]
        exact hconv.2 hs' ht' hα hβ hαβ
      have h2 := second_deriv_nonneg_of_convexOn Metric.isOpen_ball (Metric.mem_ball_self hε)
        hconvG (fun t ht => hasDerivAt_lGInf hE1 (hsub ht))
        (hasDerivAt_lGInf1 hE1 hE2 (hsub (Metric.mem_ball_self hε)))
      have hm0 : lmInf 0 a γ0 b 0 = 1 := by simp [lmInf, lw, lσ]
      have hu0 : luInf 0 a γ0 b 0 = u := by simp [luInf, lw, lσ, lγ, hγ0_sq]
      have hξ0 : lξInf 0 a γ0 b 0 = x := by
        simp only [lξInf, lw, lσ, lγ, zero_mul, add_zero, zero_div, sub_zero, a]
        field_simp [hγ0.ne']
      have hη0 : -2 * lηInf γ0 b 0 = y := by
        simp only [lηInf, lγ, zero_mul, add_zero, b]
        field_simp [hγ0.ne']
      rw [hm0, hu0, hξ0, hη0, one_mul] at h2
      exact h2
  · rintro ⟨hR, hB⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro z hz w hw α β hα hβ hαβ
        have hz' : 0 < z.2 := hz
        have hw' : 0 < w.2 := hw
        change 0 < (α • z + β • w).2
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rcases hα.eq_or_lt with rfl | hα'
        · have : β = 1 := by linarith
          rw [this]; simpa using hw'
        · exact add_pos_of_pos_of_nonneg (mul_pos hα' hz') (mul_nonneg hβ hw'.le)
      · intro z hz w hw α β hα hβ hαβ
        have hz' : 0 < z.2 := hz
        have hw' : 0 < w.2 := hw
        have hα' : α = 1 - β := by linarith
        subst hα'
        have hβ0 : 0 ≤ β := hβ
        have hβ1 : β ≤ 1 := by linarith
        set σ0 := z.1; set a := w.1 - z.1
        set γ0 := z.2; set b := w.2 - z.2
        have hγpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < lγ γ0 b t := by
          intro t ht
          have : lγ γ0 b t = (1 - t) * z.2 + t * w.2 := by simp [lγ, γ0, b]; ring
          rw [this]
          rcases ht.1.eq_or_lt with rfl | ht'
          · simpa using hz'
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hz'.le) (mul_pos ht' hw')
        have hmono : MonotoneOn (lGInf1 lam E E1 σ0 a γ0 b) (Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
            (fun t ht => (hasDerivAt_lGInf1 hE1 hE2 (hγpos t ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hasDerivAt_lGInf1 hE1 hE2 (hγpos t (interior_subset ht))).differentiableAt.differentiableWithinAt)
            ?_
          intro t ht
          have ht' := interior_subset ht
          rw [(hasDerivAt_lGInf1 hE1 hE2 (hγpos t ht')).deriv]
          exact mul_nonneg (Real.exp_pos _).le (hB _ (luInf_pos (hγpos t ht')) _ _)
        have hconv1 : ConvexOn ℝ (Icc 0 1) (lGInf lam E σ0 a γ0 b) := by
          refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
            (fun t ht => (hasDerivAt_lGInf hE1 (hγpos t ht)).continuousAt.continuousWithinAt)
            (fun t ht => (hasDerivAt_lGInf hE1 (hγpos t (interior_subset ht))).differentiableAt.differentiableWithinAt)
            ?_
          refine (hmono.mono interior_subset).congr fun t ht => ?_
          exact ((hasDerivAt_lGInf hE1 (hγpos t (interior_subset ht))).deriv).symm
        have hineq := hconv1.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
          hα hβ hαβ
        have heq0 : lGInf lam E σ0 a γ0 b 0 = NfunInf lam E z := by
          simp [lGInf, NfunInf, lmInf, luInf, lw, lσ, lγ, σ0, γ0]
        have heq1 : lGInf lam E σ0 a γ0 b 1 = NfunInf lam E w := by
          simp [lGInf, NfunInf, lmInf, luInf, lw, lσ, lγ, σ0, γ0, a, b]
        have heqt : lGInf lam E σ0 a γ0 b ((1 - β) • (0 : ℝ) + β • (1 : ℝ)) =
            NfunInf lam E ((1 - β) • z + β • w) := by
          have hs : lσ σ0 a ((1 - β) • (0 : ℝ) + β • (1 : ℝ)) = ((1 - β) • z + β • w).1 := by
            simp only [lσ, smul_eq_mul, mul_zero, mul_one, zero_add, Prod.fst_add,
              Prod.smul_fst, σ0, a]; ring
          have hg : lγ γ0 b ((1 - β) • (0 : ℝ) + β • (1 : ℝ)) = ((1 - β) • z + β • w).2 := by
            simp only [lγ, smul_eq_mul, mul_zero, mul_one, zero_add, Prod.snd_add,
              Prod.smul_snd, γ0, b]; ring
          simp only [lGInf, NfunInf, lmInf, luInf, lw, hs, hg]
        rw [heq0, heq1, heqt] at hineq
        exact hineq
    · intro γ hγ
      have hderiv : ∀ σ : ℝ, HasDerivAt (fun s => NfunInf lam E (s, γ))
          (-(Real.exp (σ / γ) / γ * Rq E E1 (γ ^ 2 * Real.exp (-(σ / γ))))) σ := by
        intro σ
        have h1 : HasDerivAt (fun s => s / γ) (1 / γ) σ := by
          simpa using (hasDerivAt_id σ).div_const γ
        have hm := h1.exp
        have hu : HasDerivAt (fun s => γ ^ 2 * Real.exp (-(s / γ)))
            (γ ^ 2 * (Real.exp (-(σ / γ)) * (-(1 / γ)))) σ :=
          h1.neg.exp.const_mul (γ ^ 2)
        have hupos : 0 < γ ^ 2 * Real.exp (-(σ / γ)) := by positivity
        have hEu := (hE1 _ hupos).comp σ hu
        refine ((hm.fun_mul hEu).sub_const (lam / 2 * γ ^ 2)).congr_deriv ?_
        simp only [Rq, Function.comp_apply]
        field_simp [hγ.ne']
        ring
      refine antitone_of_deriv_nonpos (fun σ => (hderiv σ).differentiableAt) fun σ => ?_
      rw [(hderiv σ).deriv]
      have hnn : 0 ≤ Real.exp (σ / γ) / γ * Rq E E1 (γ ^ 2 * Real.exp (-(σ / γ))) :=
        mul_nonneg (div_nonneg (Real.exp_pos _).le hγ.le) (hR _ (by positivity))
      linarith

end SmoothLMSInf

/-- Proposition 2.1(2) (smooth bridge to canonical `EVIPaper.Sec2.LMSCondition`):
`LMSInfCondition lam E` implies canonical `LMSCondition d lam E` for EVERY `d ≥ 1`. -/
theorem lmsInf_implies_lms_of_smooth {d : ℕ} (hd : d ≠ 0) {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hinf : LMSInfCondition lam E) :
    LMSCondition d lam E := by
  obtain ⟨hR, hBinf⟩ := (lmsInf_iff_smooth hE1 hE2).1 hinf
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  refine ex_reduced_sufficient hd hE1 hE2
    (fun u hu => mul_nonneg (by linarith) (hR u hu)) ?_
  intro u hu
  rw [← Bform_nonneg_iff hd]
  intro x y
  have hrel : Bform d lam E E1 E2 u x y =
      BformInf lam E E1 E2 u x y + Rq E E1 u * x ^ 2 / d := by
    simp only [Bform, BformInf]
    field_simp [hd_pos.ne']
    ring
  rw [hrel]
  exact add_nonneg (hBinf u hu x y) (div_nonneg (mul_nonneg (hR u hu) (sq_nonneg x)) hd_pos.le)

/-- Theorem 2.1 (algebraic sufficiency): `BformInf ≥ 0`, `Rq ≥ 0`, and convex `V` (`K ≥ 0`)
imply `weightedQRaw ≥ 0` for all jets with `H2 ≥ 0`, `g2 ≥ 0`. -/
theorem weightedQRaw_nonneg_of_BformInf {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u T H2 A W g2 K : ℝ}
    (hR : 0 ≤ Rq E E1 u)
    (hBinf : ∀ x1 x2 : ℝ, 0 ≤ BformInf lam E E1 E2 u x1 x2)
    (hH2 : 0 ≤ H2) (hg2 : 0 ≤ g2) (hK : 0 ≤ K) :
    0 ≤ weightedQRaw lam E E1 E2 u T H2 A W g2 K := by
  rw [weightedQRaw_eq_decomp]
  unfold weightedQDecomp
  have hD : 0 ≤ Dlam E E1 lam u := by
    rw [Dlam_eq_BformInf lam E E1 E2 u]
    have h1 := hBinf 1 (-1)
    linarith
  have hq := hBinf (T - W) (-2 * A)
  nlinarith [mul_nonneg hR hH2, mul_nonneg hD hg2, mul_nonneg hR hK]

/-- Theorem 2.1 (eq. (2.4)): convexity of the `γ`-density along HK geodesics for convex `V`. -/
theorem gamma_density_ddot_nonneg {A B H2 g2 K : ℝ}
    (hH2 : 0 ≤ H2) (hg2 : 0 ≤ g2) (hK : 0 ≤ K) :
    0 ≤ (2 * A - B) ^ 2 + 2 * (g2 - A ^ 2) - ((B ^ 2 - H2 - 4 * g2 - 2 * A * B - K) - B ^ 2) := by
  have hid :
      (2 * A - B) ^ 2 + 2 * (g2 - A ^ 2) - ((B ^ 2 - H2 - 4 * g2 - 2 * A * B - K) - B ^ 2) =
        A ^ 2 + (A - B) ^ 2 + H2 + 6 * g2 + K := by ring
  rw [hid]
  nlinarith [sq_nonneg A, sq_nonneg (A - B)]

/-- Corollary 1.1 (pointwise): setting `s = 0` in `Mform ≥ 0` recovers canonical `Bform ≥ 0`
at the exact same `λ`, regardless of `κ > 0`. -/
theorem no_bakry_emery_shift {d : ℕ} {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u alpha kappa : ℝ}
    (hM : ∀ x1 x2 s : ℝ, 0 ≤ Mform d lam E E1 E2 u alpha kappa x1 x2 s) :
    ∀ x1 x2 : ℝ, 0 ≤ Bform d lam E E1 E2 u x1 x2 := by
  intro x1 x2
  have h := hM x1 x2 0
  unfold Mform at h
  simpa using h

/-- Corollary 1.1 (global bridge to canonical `EVIPaper.Sec2.LMSCondition`):
for `C²` densities with `(d-1) R ≥ 0`, pointwise `Mform ≥ 0` for any `(α, κ)` forces
canonical `LMSCondition d lam E` with the exact same `λ` (no positive Bakry–Émery shift). -/
theorem no_bakry_emery_shift_lms {d : ℕ} (hd : d ≠ 0) {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u)
    (hM : ∀ u : ℝ, 0 < u → ∃ alpha kappa : ℝ,
      ∀ x1 x2 s : ℝ, 0 ≤ Mform d lam E E1 E2 u alpha kappa x1 x2 s) :
    LMSCondition d lam E := by
  refine ex_reduced_sufficient hd hE1 hE2 hR fun u hu => ?_
  rw [← Bform_nonneg_iff hd]
  obtain ⟨alpha, kappa, hMu⟩ := hM u hu
  exact no_bakry_emery_shift hMu

/-! ### Part 3: Gaussian / unbounded-ratio necessity of `LMS_λ^(∞)` & growth barrier (Thms 2.2–2.3) -/

/-- Theorem 2.2 (pointwise core): if `Mform d ≥ 0` along pairs `(α, κ)` with arbitrarily large
`α² / (1 + max κ 0)` and `Rq ≥ 0`, then `BformInf ≥ 0`. -/
theorem BformInf_of_unbounded_grad_ratio {d : ℕ} (hd : d ≠ 0) {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    {u : ℝ} (hR : 0 ≤ Rq E E1 u)
    (hseq : ∀ M : ℝ, ∃ alpha kappa : ℝ,
      M * (1 + max kappa 0) ≤ alpha ^ 2 ∧
      ∀ x1 x2 s : ℝ, 0 ≤ Mform d lam E E1 E2 u alpha kappa x1 x2 s) :
    ∀ x1 x2 : ℝ, 0 ≤ BformInf lam E E1 E2 u x1 x2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  obtain ⟨alpha0, kappa0, _, hM0⟩ := hseq 0
  have hBd : ∀ x1 x2 : ℝ, 0 ≤ Bform d lam E E1 E2 u x1 x2 := no_bakry_emery_shift hM0
  obtain ⟨hQ, hF, hT⟩ := (Bform_nonneg_iff hd).1 hBd
  set B11 := Aq E2 u - ((d : ℝ) - 1) / d * Rq E E1 u
  set B12 := Aq E2 u - Rq E E1 u / 2
  set detB := Fq d lam E E1 E2 u / (4 * d)
  have hB11_nn : 0 ≤ B11 := by
    have : B11 = Qq d E E1 E2 u / d := by simp only [B11, Qq]; field_simp [hd_pos.ne']
    rw [this]; exact div_nonneg hQ hd_pos.le
  have hdetB_nn : 0 ≤ detB := div_nonneg hF (by positivity)
  have hdetB_eq : B11 * Tq lam E1 E2 u - B12 ^ 2 = detB := det_Bform hd
  rcases hR.eq_or_lt with hR0 | hRpos
  · intro x1 x2
    have heq : BformInf lam E E1 E2 u x1 x2 = Bform d lam E E1 E2 u x1 x2 := by
      simp only [BformInf, Bform, ← hR0]; ring
    rw [heq]; exact hBd x1 x2
  have h11_inf : 0 ≤ Aq E2 u - Rq E E1 u := by
    by_contra hlt
    push Not at hlt
    set delta := -(Aq E2 u - Rq E E1 u)
    have hdelta : 0 < delta := by linarith
    set C0 := |Dlam E E1 lam u * B11| + Rq E E1 u * B11 + 1
    set M := (d : ℝ) * C0 / (Rq E E1 u * delta) + 1
    obtain ⟨alpha, kappa, hM_ineq, hM⟩ := hseq M
    have h13 : ∀ x1 s : ℝ, 0 ≤ B11 * x1 ^ 2 + 2 * (Rq E E1 u * alpha / d) * x1 * s
        + (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * s ^ 2 := by
      intro x1 s
      have h := hM x1 0 s
      simp only [Mform, Bform, zero_pow two_ne_zero, mul_zero, add_zero] at h
      exact h
    have hmin13 := (quad_nonneg_iff.1 h13).2.2
    have hmin13_id :
        B11 * (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d))
          - (Rq E E1 u * alpha / d) ^ 2
        = (Dlam E E1 lam u + Rq E E1 u * kappa) * B11
          + (Rq E E1 u * alpha ^ 2 / d) * (Aq E2 u - Rq E E1 u) := by
      simp only [B11]; field_simp [hd_pos.ne']; ring
    rw [hmin13_id] at hmin13
    have hterm1 : (Dlam E E1 lam u + Rq E E1 u * kappa) * B11 ≤ C0 * (1 + max kappa 0) := by
      have hk : kappa ≤ max kappa 0 := le_max_left _ _
      have hm0 : 0 ≤ max kappa 0 := le_max_right _ _
      have h1 : Dlam E E1 lam u * B11 ≤ |Dlam E E1 lam u * B11| := le_abs_self _
      nlinarith [mul_nonneg hRpos.le hB11_nn, abs_nonneg (Dlam E E1 lam u * B11)]
    have hpos_m : 0 < 1 + max kappa 0 := by linarith [le_max_right kappa 0]
    have hterm2 : C0 * (1 + max kappa 0) < (Rq E E1 u * alpha ^ 2 / d) * delta := by
      have hprod : ((d : ℝ) * C0 / (Rq E E1 u * delta)) * (1 + max kappa 0) < alpha ^ 2 :=
        (mul_lt_mul_of_pos_right (by linarith : (d : ℝ) * C0 / (Rq E E1 u * delta) < M) hpos_m).trans_le hM_ineq
      have hmul := mul_lt_mul_of_pos_left hprod (div_pos (mul_pos hRpos hdelta) hd_pos)
      have hcancel : (Rq E E1 u * delta / d) *
          (((d : ℝ) * C0 / (Rq E E1 u * delta)) * (1 + max kappa 0)) = C0 * (1 + max kappa 0) := by
        field_simp [hd_pos.ne', hRpos.ne', hdelta.ne']
      rw [hcancel] at hmul
      have hrhs : Rq E E1 u * delta / d * alpha ^ 2 = Rq E E1 u * alpha ^ 2 / d * delta := by ring
      linarith
    linarith
  have hC_nn : 0 ≤ Clam lam E E1 E2 u := by
    by_contra hlt
    push Not at hlt
    set delta := -Clam lam E E1 E2 u
    have hdelta : 0 < delta := by linarith
    set C0 := |Dlam E E1 lam u * detB| + Rq E E1 u * detB + 1
    set M := (d : ℝ) * C0 / (Rq E E1 u * delta) + 1
    obtain ⟨alpha, kappa, hM_ineq, hM⟩ := hseq M
    have hdetM : 0 ≤ detM d lam E E1 E2 u alpha kappa := by
      rcases hT.eq_or_lt with hT0 | hTpos
      · have hB12_0 : B12 = 0 := by
          rw [← hT0, mul_zero, zero_sub] at hdetB_eq
          nlinarith [sq_nonneg B12]
        have hdetB_0 : detB = 0 := by rw [← hdetB_eq, ← hT0, hB12_0]; ring
        unfold detM
        change (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * detB
          - (Rq E E1 u * alpha / d) ^ 2 * Tq lam E1 E2 u ≥ 0
        rw [hdetB_0, ← hT0]; norm_num
      · have hschur : ∀ x1 s : ℝ,
            0 ≤ (detB / Tq lam E1 E2 u) * x1 ^ 2 + 2 * (Rq E E1 u * alpha / d) * x1 * s
              + (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * s ^ 2 := by
          intro x1 s
          have h := hM x1 (-(B12 / Tq lam E1 E2 u) * x1) s
          have hid : Mform d lam E E1 E2 u alpha kappa x1 (-(B12 / Tq lam E1 E2 u) * x1) s =
              (detB / Tq lam E1 E2 u) * x1 ^ 2 + 2 * (Rq E E1 u * alpha / d) * x1 * s
                + (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)) * s ^ 2 := by
            rw [← hdetB_eq]
            simp only [Mform, Bform, B11, B12]
            field_simp [hTpos.ne']
            ring
          linarith
        have hdetS := (quad_nonneg_iff.1 hschur).2.2
        have hmul := mul_nonneg hdetS hTpos.le
        have hid : ((detB / Tq lam E1 E2 u) *
            (Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d))
            - (Rq E E1 u * alpha / d) ^ 2) * Tq lam E1 E2 u
          = detM d lam E E1 E2 u alpha kappa := by
          simp only [detM, detB]
          field_simp [hTpos.ne']
        linarith
    rw [detM_eq hd] at hdetM
    have hterm1 : (Dlam E E1 lam u + Rq E E1 u * kappa) * detB ≤ C0 * (1 + max kappa 0) := by
      have hk : kappa ≤ max kappa 0 := le_max_left _ _
      have hm0 : 0 ≤ max kappa 0 := le_max_right _ _
      have h1 : Dlam E E1 lam u * detB ≤ |Dlam E E1 lam u * detB| := le_abs_self _
      nlinarith [mul_nonneg hRpos.le hdetB_nn, abs_nonneg (Dlam E E1 lam u * detB)]
    have hpos_m : 0 < 1 + max kappa 0 := by linarith [le_max_right kappa 0]
    have hterm2 : C0 * (1 + max kappa 0) < (Rq E E1 u * alpha ^ 2 / d) * delta := by
      have hprod : ((d : ℝ) * C0 / (Rq E E1 u * delta)) * (1 + max kappa 0) < alpha ^ 2 :=
        (mul_lt_mul_of_pos_right (by linarith : (d : ℝ) * C0 / (Rq E E1 u * delta) < M) hpos_m).trans_le hM_ineq
      have hmul := mul_lt_mul_of_pos_left hprod (div_pos (mul_pos hRpos hdelta) hd_pos)
      have hcancel : (Rq E E1 u * delta / d) *
          (((d : ℝ) * C0 / (Rq E E1 u * delta)) * (1 + max kappa 0)) = C0 * (1 + max kappa 0) := by
        field_simp [hd_pos.ne', hRpos.ne', hdelta.ne']
      rw [hcancel] at hmul
      have hrhs : Rq E E1 u * delta / d * alpha ^ 2 = Rq E E1 u * alpha ^ 2 / d * delta := by ring
      linarith
    change 0 ≤ (Dlam E E1 lam u + Rq E E1 u * kappa) * detB
      + (Rq E E1 u * alpha ^ 2 / d) * Clam lam E E1 E2 u at hdetM
    linarith
  intro x1 x2
  refine quad_nonneg h11_inf hT ?_ x1 x2
  rw [det_BformInf]
  exact hC_nn

/-- Theorem 2.2 (global): if `Mform d ≥ 0` holds at every `u > 0` for a sequence with
unbounded `α² / (1 + max κ 0)` and `Rq ≥ 0`, then `LMSInfCondition lam E` holds. -/
theorem lmsInf_of_unbounded_grad_ratio {d : ℕ} (hd : d ≠ 0) {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hR : ∀ u : ℝ, 0 < u → 0 ≤ Rq E E1 u)
    (hseq : ∀ u : ℝ, 0 < u → ∀ M : ℝ, ∃ alpha kappa : ℝ,
      M * (1 + max kappa 0) ≤ alpha ^ 2 ∧
      ∀ x1 x2 s : ℝ, 0 ≤ Mform d lam E E1 E2 u alpha kappa x1 x2 s) :
    LMSInfCondition lam E :=
  (lmsInf_iff_smooth hE1 hE2).2 ⟨hR, fun u hu => BformInf_of_unbounded_grad_ratio hd (hR u hu) (hseq u hu)⟩

/-- Theorem 2.3(3) (growth barrier, eq. (2.6)): a supporting line of `Ψ_E` yields
`F(s) ≥ (s + a)² / (4 c)` for all `s ≥ 2 c - a`. -/
theorem lmsInf_growth_barrier {F Fstar : ℝ → ℝ} {a c : ℝ} (hc : 0 < c)
    (hdual : ∀ s p : ℝ, 0 < p → p * s - Fstar p ≤ F s)
    (hsupp : ∀ p : ℝ, 0 < p → Fstar p ≤ c * p ^ 2 - 2 * p * Real.log p - a * p) :
    ∀ s : ℝ, 2 * c - a ≤ s → (s + a) ^ 2 / (4 * c) ≤ F s := by
  intro s hs
  set p := (s + a) / (2 * c)
  have hp1 : 1 ≤ p := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)]; linarith
  have hp : 0 < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have h1 := hdual s p hp
  have h2 := hsupp p hp
  have h3 : Fstar p ≤ c * p ^ 2 - a * p := by nlinarith
  have hid : p * s - (c * p ^ 2 - a * p) = (s + a) ^ 2 / (4 * c) := by
    dsimp [p]; field_simp [hc.ne']; ring
  linarith

/-- Corollary of Theorem 2.3(3): no energy with `E(u) ≤ M u` (`E'_∞ < ∞`) can satisfy the
`u (log u)²` growth lower bound of `LMS_λ^(∞)`. -/
theorem lmsInf_rules_out_bounded_slope {E : ℝ → ℝ} {lam M a c : ℝ} (hc : 0 < c)
    (hlin : ∀ u : ℝ, 0 < u → E u ≤ M * u)
    (hgrow : ∀ u : ℝ, Real.exp (2 * c - a) ≤ u →
      (Real.log u + a) ^ 2 / (4 * c) ≤ E u / u - lam / 2) : False := by
  set K := max (2 * c - a) (2 * c * (|M - lam / 2| + 1) + 1 - a)
  set u := Real.exp K
  have hu_pos : 0 < u := Real.exp_pos K
  have hu_ge : Real.exp (2 * c - a) ≤ u := Real.exp_le_exp.mpr (le_max_left _ _)
  have h1 := hgrow u hu_ge
  have h2 : E u / u ≤ M := (div_le_iff₀ hu_pos).mpr (hlin u hu_pos)
  rw [Real.log_exp K] at h1
  have hKa : 2 * c * (|M - lam / 2| + 1) + 1 ≤ K + a := by
    linarith [le_max_right (2 * c - a) (2 * c * (|M - lam / 2| + 1) + 1 - a)]
  have hsq : 4 * c * (|M - lam / 2| + 1) < (K + a) ^ 2 := by
    have hA : 0 ≤ |M - lam / 2| + 1 := by linarith [abs_nonneg (M - lam / 2)]
    have hbase : 4 * c * (|M - lam / 2| + 1) < (2 * c * (|M - lam / 2| + 1) + 1) ^ 2 := by
      nlinarith [sq_nonneg (2 * c * (|M - lam / 2| + 1))]
    nlinarith
  have hdiv : |M - lam / 2| + 1 < (K + a) ^ 2 / (4 * c) :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * c)).2 (by linarith)
  linarith [le_abs_self (M - lam / 2)]

/-- Theorem 2.3(4a): every power `E(u) = u^m` (`m ≥ 1`) satisfies `LMSInfCondition 0`. -/
theorem power_lmsInf {m : ℝ} (hm : 1 ≤ m) :
    LMSInfCondition 0 (fun u : ℝ => u ^ m) := by
  let E1 : ℝ → ℝ := fun u => m * u ^ (m - 1)
  let E2 : ℝ → ℝ := fun u => m * (m - 1) * u ^ (m - 2)
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt (fun x : ℝ => x ^ m) (E1 u) u := fun u hu => by
    simpa [E1] using Real.hasDerivAt_rpow_const (p := m) (Or.inl hu.ne')
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u := fun u hu => by
    have h := (Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl hu.ne')).const_mul m
    refine h.congr_deriv ?_
    simp only [E2, show m - 1 - 1 = m - 2 by ring]
    ring
  rw [lmsInf_iff_smooth hE1 hE2]
  have hpow1 : ∀ u : ℝ, 0 < u → u * E1 u = m * u ^ m := fun u hu => by
    dsimp [E1]
    calc u * (m * u ^ (m - 1)) = m * (u ^ (1 : ℝ) * u ^ (m - 1)) := by rw [Real.rpow_one]; ring
      _ = m * u ^ m := by rw [← Real.rpow_add hu]; congr 2; ring
  have hpow2 : ∀ u : ℝ, 0 < u → Aq E2 u = m * (m - 1) * u ^ m := fun u hu => by
    simp only [Aq, E2]
    calc u ^ 2 * (m * (m - 1) * u ^ (m - 2))
        = m * (m - 1) * (u ^ (2 : ℝ) * u ^ (m - 2)) := by rw [Real.rpow_two]; ring
      _ = m * (m - 1) * u ^ m := by rw [← Real.rpow_add hu]; congr 2; ring
  refine ⟨fun u hu => ?_, fun u hu x y => ?_⟩
  · have hum : 0 < u ^ m := Real.rpow_pos_of_pos hu m
    simp only [Rq, hpow1 u hu]
    nlinarith
  · have hum : 0 < u ^ m := Real.rpow_pos_of_pos hu m
    have hR : Rq (fun u => u ^ m) E1 u = (m - 1) * u ^ m := by
      simp only [Rq, hpow1 u hu]; ring
    have hA : Aq E2 u = m * (m - 1) * u ^ m := hpow2 u hu
    have hT : Tq 0 E1 E2 u = m * (m - 1 / 2) * u ^ m := by
      have h1 : u * (2 * E1 u - 0) / 4 = u * E1 u / 2 := by ring
      simp only [Tq, hA, h1, hpow1 u hu]; ring
    unfold BformInf
    rw [hA, hR, hT]
    refine quad_nonneg ?_ ?_ ?_ x y
    · have : m * (m - 1) * u ^ m - (m - 1) * u ^ m = (m - 1) ^ 2 * u ^ m := by ring
      rw [this]; positivity
    · have : 0 ≤ m - 1 / 2 := by linarith
      positivity
    · have hid : (m * (m - 1) * u ^ m - (m - 1) * u ^ m) * (m * (m - 1 / 2) * u ^ m)
          - (m * (m - 1) * u ^ m - (m - 1) * u ^ m / 2) ^ 2
        = (1 / 4) * (m - 1) ^ 2 * (2 * m - 1) * (u ^ m) ^ 2 := by ring
      rw [hid]
      have : 0 ≤ 2 * m - 1 := by linarith
      positivity

/-- Theorem 2.3(4b): the critical-growth density `E(u) = u (log(1+u))²` satisfies
`LMSInfCondition 0`. -/
theorem u_log1p_sq_lmsInf :
    LMSInfCondition 0 (fun u : ℝ => u * (Real.log (1 + u)) ^ 2) := by
  let E : ℝ → ℝ := fun u => u * (Real.log (1 + u)) ^ 2
  let E1 : ℝ → ℝ := fun u => (Real.log (1 + u)) ^ 2 + 2 * Real.log (1 + u) * (u / (1 + u))
  let E2 : ℝ → ℝ := fun u =>
    (2 * Real.log (1 + u) * (u / (1 + u)) + 2 * (u / (1 + u)) ^ 2
      + 2 * Real.log (1 + u) * (u / (1 + u)) * (1 - u / (1 + u))) / u
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u.ne'
    have hsq : HasDerivAt (fun x : ℝ => (Real.log (1 + x)) ^ 2)
        (2 * Real.log (1 + u) * (1 / (1 + u))) u := by
      convert hlog.pow 2 using 1; ring
    refine ((hasDerivAt_id u).fun_mul hsq).congr_deriv ?_
    simp only [E1, id_eq]; field_simp [h1u.ne']
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u.ne'
    have hsq : HasDerivAt (fun x : ℝ => (Real.log (1 + x)) ^ 2)
        (2 * Real.log (1 + u) * (1 / (1 + u))) u := by
      convert hlog.pow 2 using 1; ring
    have hs : HasDerivAt (fun x : ℝ => x / (1 + x)) (1 / (1 + u) ^ 2) u := by
      refine ((hasDerivAt_id u).fun_div ((hasDerivAt_id u).const_add 1) h1u.ne').congr_deriv ?_
      simp only [id_eq]; field_simp [h1u.ne']; ring
    refine (hsq.fun_add ((hlog.const_mul 2).fun_mul hs)).congr_deriv ?_
    simp only [E2]
    field_simp [hu.ne', h1u.ne']
    ring
  rw [lmsInf_iff_smooth hE1 hE2]
  refine ⟨fun u hu => ?_, fun u hu x y => ?_⟩
  · have hL : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
    have h1u : 0 < 1 + u := by linarith
    have hR : Rq E E1 u = 2 * u * Real.log (1 + u) * (u / (1 + u)) := by
      simp only [Rq, E, E1]; ring
    rw [hR]; positivity
  · set L := Real.log (1 + u)
    set s := u / (1 + u)
    have h1u : 0 < 1 + u := by linarith
    have hL : 0 < L := Real.log_pos (by linarith)
    have hs_pos : 0 < s := div_pos hu h1u
    have h1s : 0 < 1 - s := by dsimp [s]; rw [sub_pos, div_lt_one h1u]; linarith
    have hR : Rq E E1 u = 2 * u * L * s := by simp only [Rq, E, E1, L, s]; ring
    have hA : Aq E2 u = u * (2 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)) := by
      simp only [Aq, E2, L, s]; field_simp [hu.ne']
    have hT : Tq 0 E1 E2 u = u * (L ^ 2 / 2 + 3 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)) := by
      simp only [Tq, hA, E1, L, s]; ring
    unfold BformInf
    rw [hA, hR, hT]
    refine quad_nonneg ?_ ?_ ?_ x y
    · have : u * (2 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)) - 2 * u * L * s =
          u * (2 * s ^ 2 + 2 * L * s * (1 - s)) := by ring
      rw [this]; positivity
    · positivity
    · have hdet : (u * (2 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)) - 2 * u * L * s)
          * (u * (L ^ 2 / 2 + 3 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)))
          - (u * (2 * L * s + 2 * s ^ 2 + 2 * L * s * (1 - s)) - 2 * u * L * s / 2) ^ 2
        = u ^ 2 * L * s * (2 * s ^ 2 + L ^ 2 * (1 - s) + 2 * L * s * (1 - s)) := by ring
      rw [hdet]; positivity

/-- Theorem 2.3(4c): the Hele-Shaw domain `{(σ, γ) : γ > 0 ∧ σ ≥ γ (2 log γ - log c*)}`
is convex. -/
theorem hele_shaw_set_convex {cstar : ℝ} :
    Convex ℝ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 * (2 * Real.log p.2 - Real.log cstar) ≤ p.1} := by
  intro p hp q hq a b ha hb hab
  have hp2 : 0 < p.2 := hp.1
  have hq2 : 0 < q.2 := hq.1
  set m := a * p.2 + b * q.2
  have hm : 0 < m := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      dsimp [m]; rw [this]; simpa using hq2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp2) (mul_nonneg hb hq2.le)
  have hlp : p.2 * (Real.log m - Real.log p.2) ≤ m - p.2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hp2)
    rw [Real.log_div hm.ne' hp2.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hp2.le
    have hr : p.2 * (m / p.2 - 1) = m - p.2 := by field_simp [hp2.ne']
    linarith
  have hlq : q.2 * (Real.log m - Real.log q.2) ≤ m - q.2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hm hq2)
    rw [Real.log_div hm.ne' hq2.ne'] at h
    have hmul := mul_le_mul_of_nonneg_left h hq2.le
    have hr : q.2 * (m / q.2 - 1) = m - q.2 := by field_simp [hq2.ne']
    linarith
  have hconv : m * Real.log m ≤ a * (p.2 * Real.log p.2) + b * (q.2 * Real.log q.2) := by
    have h1 := mul_le_mul_of_nonneg_left hlp ha
    have h2 := mul_le_mul_of_nonneg_left hlq hb
    have hsum : a * (m - p.2) + b * (m - q.2) = 0 := by
      have : a * (m - p.2) + b * (m - q.2) = (a + b) * m - (a * p.2 + b * q.2) := by ring
      rw [this, hab, one_mul]; dsimp [m]; ring
    have hlhs : a * (p.2 * (Real.log m - Real.log p.2)) + b * (q.2 * (Real.log m - Real.log q.2)) =
        m * Real.log m - (a * (p.2 * Real.log p.2) + b * (q.2 * Real.log q.2)) := by
      dsimp [m]; ring
    linarith
  refine ⟨by simpa [Prod.snd_add, Prod.smul_snd, smul_eq_mul, m] using hm, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hlin : m * (2 * Real.log m - Real.log cstar) ≤
      a * (p.2 * (2 * Real.log p.2 - Real.log cstar)) +
      b * (q.2 * (2 * Real.log q.2 - Real.log cstar)) := by
    have : a * (p.2 * (2 * Real.log p.2 - Real.log cstar)) +
        b * (q.2 * (2 * Real.log q.2 - Real.log cstar)) -
        m * (2 * Real.log m - Real.log cstar) =
        2 * (a * (p.2 * Real.log p.2) + b * (q.2 * Real.log q.2) - m * Real.log m) := by
      dsimp [m]; ring
    linarith
  have hma : a * p.2 + b * q.2 = m := rfl
  rw [hma]
  nlinarith [hp.2, hq.2]

/-- Theorem 2.3(4d): the shifted Boltzmann entropy `E(u) = (1+u)log(1+u) - u` fails
`LMSInfCondition lam` for EVERY `λ ∈ ℝ`. -/
theorem shifted_boltzmann_not_lmsInf (lam : ℝ) :
    ¬ LMSInfCondition lam (fun u : ℝ => (1 + u) * Real.log (1 + u) - u) := by
  let E : ℝ → ℝ := fun u => (1 + u) * Real.log (1 + u) - u
  let E1 : ℝ → ℝ := fun u => Real.log (1 + u)
  let E2 : ℝ → ℝ := fun u => 1 / (1 + u)
  have hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ha.log h1u.ne'
    refine ((ha.fun_mul hlog).fun_sub (hasDerivAt_id u)).congr_deriv ?_
    simp only [E1]; field_simp [h1u.ne']; ring
  have hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u := fun u hu => by
    have h1u : 0 < 1 + u := by linarith
    simpa [E1, E2] using ((hasDerivAt_id u).const_add 1).log h1u.ne'
  rw [lmsInf_iff_smooth hE1 hE2]
  rintro ⟨_, hB⟩
  set K := max (4 * |lam| + 120) 120
  set u := Real.exp K - 1
  have hK : 120 ≤ K := le_max_right _ _
  have hK_lam : 4 * |lam| + 120 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hexp_ge : 1 + K + K ^ 2 / 2 + K ^ 3 / 6 ≤ Real.exp K := by
    have h4 := Real.sum_le_exp_of_nonneg hK_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hu_ge : K ^ 3 / 6 ≤ u := by
    have : 0 ≤ K + K ^ 2 / 2 := by positivity
    dsimp [u]; linarith
  have hu_pos : 0 < u := by
    have : 0 < K ^ 3 / 6 := by positivity
    linarith
  have hC_nn : 0 ≤ Clam lam E E1 E2 u := by
    have hdet := (quad_nonneg_iff.1 (hB u hu_pos)).2.2
    rwa [det_BformInf] at hdet
  have h1u : 1 + u = Real.exp K := by dsimp [u]; ring
  have h1u_pos : 0 < 1 + u := by linarith
  have hL : Real.log (1 + u) = K := by rw [h1u, Real.log_exp]
  have hC_eval : Clam lam E E1 E2 u =
      (K - u / (1 + u)) * (u * K / 2 - lam * u / 4) - (u - K) ^ 2 / 4 := by
    simp only [Clam, Aq, Rq, E, E1, E2, hL]
    field_simp [h1u_pos.ne']
    ring
  rw [hC_eval] at hC_nn
  have hdiv_nonneg : 0 ≤ u / (1 + u) := div_nonneg hu_pos.le h1u_pos.le
  have h_factor_pos : 0 ≤ u * K / 2 - lam * u / 4 := by
    have : lam ≤ |lam| := le_abs_self lam
    nlinarith
  have h1 : (K - u / (1 + u)) * (u * K / 2 - lam * u / 4) ≤ K * (u * K / 2 + |lam| * u / 4) := by
    have ha : K - u / (1 + u) ≤ K := by linarith
    have hb : u * K / 2 - lam * u / 4 ≤ u * K / 2 + |lam| * u / 4 := by
      have : -|lam| ≤ lam := neg_abs_le lam
      nlinarith
    exact (mul_le_mul_of_nonneg_right ha h_factor_pos).trans (mul_le_mul_of_nonneg_left hb hK_pos.le)
  have h_lam_le : |lam| ≤ K / 4 := by linarith
  have hLHS : K * (u * K / 2 + |lam| * u / 4) ≤ K ^ 2 * u := by
    have hlu : |lam| * u / 4 ≤ K * u / 16 := by nlinarith
    have : u * K / 2 + |lam| * u / 4 ≤ K * u := by nlinarith
    calc K * (u * K / 2 + |lam| * u / 4) ≤ K * (K * u) := mul_le_mul_of_nonneg_left this hK_pos.le
      _ = K ^ 2 * u := by ring
  have hK2_le_u : 20 * K ^ 2 ≤ u := by
    have h120 : 120 * K ^ 2 ≤ K * K ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg K)
    have hcube : K * K ^ 2 = K ^ 3 := by ring
    linarith
  have h_uK : u / 2 ≤ u - K := by nlinarith
  have hRHS : K ^ 2 * u < (u - K) ^ 2 / 4 := by
    have hsq : (u / 2) ^ 2 ≤ (u - K) ^ 2 := by nlinarith
    nlinarith
  linarith

/-! ### Part 4: Bakry–Émery `CD(0, N)` sufficiency & Bessel determinant identity (Theorem 3.1) -/

/-- Elementary `CD(0, N)` inequality (3.2): `d > 0, N > d ⇒ B²/N ≤ (B+W)²/d + W²/(N-d)`. -/
theorem cd_N_quadratic_ineq {d N : ℝ} (hd : 0 < d) (hNd : d < N) (B W : ℝ) :
    B ^ 2 / N ≤ (B + W) ^ 2 / d + W ^ 2 / (N - d) := by
  have hN : 0 < N := by linarith
  have hdiff : 0 < N - d := by linarith
  have hid : (B + W) ^ 2 / d + W ^ 2 / (N - d) - B ^ 2 / N =
      (N / (d * (N - d))) * (W + ((N - d) / N) * B) ^ 2 := by
    field_simp [hd.ne', hN.ne', hdiff.ne']
    ring
  have hnn : 0 ≤ (N / (d * (N - d))) * (W + ((N - d) / N) * B) ^ 2 := by positivity
  linarith

/-- Theorem 3.1(1) (Bakry–Émery `CD(0, N)` sufficiency):
if `N > d ≥ 1`, `H2 ≥ T²/d`, `K ≥ W²/(N-d)`, `Rq ≥ 0`, and `BformReal N ≥ 0`, then
`weightedQRaw ≥ 0`. -/
theorem weightedQRaw_nonneg_of_CD_N {d N lam : ℝ} {E E1 E2 : ℝ → ℝ} {u T H2 A W g2 K : ℝ}
    (hd1 : 1 ≤ d) (hNd : d < N)
    (hR : 0 ≤ Rq E E1 u)
    (hBN : ∀ x1 x2 : ℝ, 0 ≤ BformReal N lam E E1 E2 u x1 x2)
    (hH2 : T ^ 2 / d ≤ H2) (hg2 : 0 ≤ g2) (hCD : W ^ 2 / (N - d) ≤ K) :
    0 ≤ weightedQRaw lam E E1 E2 u T H2 A W g2 K := by
  have hd : 0 < d := by linarith
  have hN : 0 < N := by linarith
  rw [weightedQRaw_eq_decomp]
  unfold weightedQDecomp
  have hD : 0 ≤ Dlam E E1 lam u := by
    rw [Dlam_eq_BformReal hN.ne' lam E E1 E2 u]
    have h1 := hBN 1 (-1)
    have hfrac : 0 ≤ (N - 1) / N := div_nonneg (by linarith) hN.le
    nlinarith [mul_nonneg hfrac hR]
  have hcd := cd_N_quadratic_ineq hd hNd (T - W) W
  have hTW : (T - W) + W = T := by ring
  rw [hTW] at hcd
  have hsum : (T - W) ^ 2 / N ≤ H2 + K := by linarith
  have hrel : BformReal N lam E E1 E2 u (T - W) (-2 * A) =
      BformInf lam E E1 E2 u (T - W) (-2 * A) + Rq E E1 u * ((T - W) ^ 2 / N) := by
    simp only [BformReal, BformInf]
    field_simp [hN.ne']
    ring
  have hqN := hBN (T - W) (-2 * A)
  nlinarith [mul_nonneg hR (sub_nonneg.2 hsum), mul_nonneg hD hg2]

/-- Theorem 3.1(2) (Bessel half-space determinant identity):
when `κ = α² / (N - d)`, `det M_λ = D_λ (F_λ / (4d)) + (R N α² / (d (N - d))) det B_λ^(N)`. -/
theorem bessel_detM_eq {d : ℕ} (hd : d ≠ 0) {N : ℝ} (hN : N ≠ 0) (hNd : N - d ≠ 0)
    (lam : ℝ) (E E1 E2 : ℝ → ℝ) (u alpha : ℝ) :
    detM d lam E E1 E2 u alpha (alpha ^ 2 / (N - d)) =
      Dlam E E1 lam u * (Fq d lam E E1 E2 u / (4 * d))
        + (Rq E E1 u * N * alpha ^ 2 / (d * (N - d))) * detBReal N lam E E1 E2 u := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [detM, detBReal, Fq, Qq, Tq]
  field_simp [hd', hN, hNd]
  ring

/-! ### Part 5: Negative-power counterexamples & exact `-√u` criteria (Theorem 4.1) -/

def negSqrt (u : ℝ) : ℝ := -Real.sqrt u
def negSqrt1 (u : ℝ) : ℝ := -(1 / (2 * Real.sqrt u))
def negSqrt2 (u : ℝ) : ℝ := 1 / (4 * u * Real.sqrt u)

/-- Theorem 4.1(2): in `d = 1` for `E(u) = -√u` (`u > 0`), `weightedQRaw ≥ 0` for all
`(T, A, g)` iff `V'² - V'' ≤ 2`. -/
theorem neg_sqrt_1d_iff {u Vp Vpp : ℝ} (hu : 0 < u) :
    (∀ T A g : ℝ,
      0 ≤ weightedQRaw 0 negSqrt negSqrt1 negSqrt2 u
        T (T ^ 2) A (Vp * g) (g ^ 2) (Vpp * g ^ 2))
    ↔ Vp ^ 2 - Vpp ≤ 2 := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsq2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hid : ∀ T A g : ℝ,
      weightedQRaw 0 negSqrt negSqrt1 negSqrt2 u
        T (T ^ 2) A (Vp * g) (g ^ 2) (Vpp * g ^ 2)
      = Real.sqrt u * ((1 / 4) * (T + Vp * g) ^ 2 + (1 + Vpp / 2 - Vp ^ 2 / 2) * g ^ 2) := by
    intro T A g
    simp only [weightedQRaw, Aq, Rq, negSqrt, negSqrt1, negSqrt2]
    field_simp [hu.ne', hsq.ne']
    rw [hsq2]; ring
  constructor
  · intro h
    have h0 := h (-Vp) 0 1
    rw [hid] at h0
    have : Real.sqrt u * ((1 / 4) * (-Vp + Vp * 1) ^ 2 + (1 + Vpp / 2 - Vp ^ 2 / 2) * 1 ^ 2) =
        Real.sqrt u * (1 + Vpp / 2 - Vp ^ 2 / 2) := by ring
    rw [this] at h0
    nlinarith
  · intro hle T A g
    rw [hid]
    have h1 : 0 ≤ (1 / 4) * (T + Vp * g) ^ 2 := by positivity
    have h2 : 0 ≤ (1 + Vpp / 2 - Vp ^ 2 / 2) * g ^ 2 := by nlinarith [sq_nonneg g]
    nlinarith

/-- Theorem 4.1(3): in `d = 2` for `E(u) = -√u`, whenever `α ≠ 0`, `Mform 2` fails to be
PSD for EVERY `λ ∈ ℝ` and EVERY `u > 0`. -/
theorem neg_sqrt_2d_fails {u lam alpha kappa : ℝ} (hu : 0 < u) (ha : alpha ≠ 0) :
    ∃ x1 x2 s : ℝ,
      Mform 2 lam negSqrt negSqrt1 negSqrt2 u alpha kappa x1 x2 s < 0 := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hR : Rq negSqrt negSqrt1 u = Real.sqrt u / 2 := by
    simp only [Rq, negSqrt, negSqrt1]
    field_simp [hsq.ne']
    nlinarith [hsq2]
  have hA : Aq negSqrt2 u = Real.sqrt u / 4 := by
    simp only [Aq, negSqrt2]
    field_simp [hu.ne', hsq.ne']
    nlinarith [hsq2]
  set c33 := Dlam negSqrt negSqrt1 lam u + Rq negSqrt negSqrt1 u * (kappa + alpha ^ 2 / 2)
  set m13 := Rq negSqrt negSqrt1 u * alpha / 2
  have hm13 : m13 ≠ 0 := by
    dsimp [m13]; rw [hR]
    exact div_ne_zero (mul_ne_zero (div_ne_zero hsq.ne' two_ne_zero) ha) two_ne_zero
  refine ⟨-(c33 + 1) / (2 * m13), 0, 1, ?_⟩
  have hval : Mform 2 lam negSqrt negSqrt1 negSqrt2 u alpha kappa (-(c33 + 1) / (2 * m13)) 0 1 =
      2 * m13 * (-(c33 + 1) / (2 * m13)) + c33 := by
    simp only [Mform, Bform, Nat.cast_ofNat, hA, hR, zero_pow two_ne_zero, mul_zero, add_zero,
      one_pow, mul_one]
    dsimp [m13, c33]; rw [hR]; ring
  rw [hval]
  have hcancel : 2 * m13 * (-(c33 + 1) / (2 * m13)) + c33 = -1 := by field_simp [hm13]; ring
  linarith

/-- Theorem 4.1(4): in `d = 1` for `E(u) = -u^q` with `q ∈ [1/3, 1/2)`, `detM 1 < 0`
whenever `(4 - 6q + (1 - q) κ)(3q - 1) < (1 - q)² α²`. -/
theorem neg_power_1d_fails {q u alpha kappa : ℝ} (hq0 : 1 / 3 ≤ q) (hq1 : q < 1 / 2) (hu : 0 < u)
    (hgrad : (4 - 6 * q + (1 - q) * kappa) * (3 * q - 1) < (1 - q) ^ 2 * alpha ^ 2) :
    let E : ℝ → ℝ := fun x => -(x ^ q)
    let E1 : ℝ → ℝ := fun x => -q * x ^ (q - 1)
    let E2 : ℝ → ℝ := fun x => q * (1 - q) * x ^ (q - 2)
    detM 1 0 E E1 E2 u alpha kappa < 0 := by
  intro E E1 E2
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu q
  have h1 : u * E1 u = -q * u ^ q := by
    dsimp [E1]
    calc u * (-q * u ^ (q - 1)) = -q * (u ^ (1 : ℝ) * u ^ (q - 1)) := by rw [Real.rpow_one]; ring
      _ = -q * u ^ q := by rw [← Real.rpow_add hu]; congr 2; ring
  have h2 : Aq E2 u = q * (1 - q) * u ^ q := by
    simp only [Aq, E2]
    calc u ^ 2 * (q * (1 - q) * u ^ (q - 2))
        = q * (1 - q) * (u ^ (2 : ℝ) * u ^ (q - 2)) := by rw [Real.rpow_two]; ring
      _ = q * (1 - q) * u ^ q := by rw [← Real.rpow_add hu]; congr 2; ring
  have hid : detM 1 0 E E1 E2 u alpha kappa =
      (1 / 4) * (1 - q) * (1 - 2 * q) * (u ^ q) ^ 3 *
        ((4 - 6 * q + (1 - q) * kappa) * (3 * q - 1) - (1 - q) ^ 2 * alpha ^ 2) := by
    have hE0 : E u = -(u ^ q) := rfl
    have hR : Rq E E1 u = (1 - q) * u ^ q := by simp only [Rq, h1, hE0]; ring
    have hD : Dlam E E1 0 u = (4 - 6 * q) * u ^ q := by simp only [Dlam, h1, hE0]; ring
    have hT : Tq 0 E1 E2 u = q * (1 / 2 - q) * u ^ q := by
      have h1' : u * (2 * E1 u - 0) / 4 = u * E1 u / 2 := by ring
      simp only [Tq, h2, h1', h1]; ring
    have hF : Fq 1 0 E E1 E2 u = (1 - q) * (1 - 2 * q) * (3 * q - 1) * (u ^ q) ^ 2 := by
      simp only [Fq, Qq, h2, hR, Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul]
      have h1' : u * (2 * E1 u) = 2 * (u * E1 u) := by ring
      rw [mul_assoc, h1', h1]; ring
    simp only [detM, Nat.cast_one, hD, hR, hF, hT]
    ring
  rw [hid]
  have hpos : 0 < (1 / 4) * (1 - q) * (1 - 2 * q) * (u ^ q) ^ 3 := by
    have : 0 < 1 - q := by linarith
    have : 0 < 1 - 2 * q := by linarith
    positivity
  nlinarith

/-! ### Part 6: Lipschitz semiconvex `V` gradient-penalty, `kernel`, `shifted`, and the counterexample of `codex` -/

private lemma Mform_nonneg_of_sylvester {d : ℕ} (hd : d ≠ 0) {lam : ℝ} {E E1 E2 : ℝ → ℝ}
    {u alpha kappa : ℝ}
    (hQ : 0 < Qq d E E1 E2 u)
    (hF : 0 < Fq d lam E E1 E2 u)
    (hdetM : 0 ≤ detM d lam E E1 E2 u alpha kappa) :
    ∀ x1 x2 s : ℝ, 0 ≤ Mform d lam E E1 E2 u alpha kappa x1 x2 s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  set b11 := Aq E2 u - ((d : ℝ) - 1) / d * Rq E E1 u
  set b12 := Aq E2 u - Rq E E1 u / 2
  set b22 := Tq lam E1 E2 u
  set m13 := Rq E E1 u * alpha / d
  set m33 := Dlam E E1 lam u + Rq E E1 u * (kappa + alpha ^ 2 / d)
  set Δ := Fq d lam E E1 E2 u / (4 * d)
  have hb11_pos : 0 < b11 := by
    have : b11 = Qq d E E1 E2 u / d := by simp only [b11, Qq]; field_simp [hd_pos.ne']
    rw [this]; exact div_pos hQ hd_pos
  have hΔ_pos : 0 < Δ := div_pos hF (by positivity)
  have hΔ_eq : Δ = b11 * b22 - b12 ^ 2 := (det_Bform hd).symm
  have hb22_pos : 0 < b22 := by nlinarith [sq_nonneg b12]
  intro x1 x2 s
  have hid :
      Mform d lam E E1 E2 u alpha kappa x1 x2 s =
        (b22 * x2 + b12 * x1) ^ 2 / b22
          + (Δ * x1 + m13 * b22 * s) ^ 2 / (b22 * Δ)
          + (detM d lam E E1 E2 u alpha kappa / Δ) * s ^ 2 := by
    have hdetM_eq : detM d lam E E1 E2 u alpha kappa = m33 * Δ - m13 ^ 2 * b22 := rfl
    rw [hdetM_eq]
    have hM_eq : Mform d lam E E1 E2 u alpha kappa x1 x2 s =
        b11 * x1 ^ 2 + 2 * b12 * x1 * x2 + b22 * x2 ^ 2 + 2 * m13 * x1 * s + m33 * s ^ 2 := rfl
    rw [hM_eq, hΔ_eq]
    have hΔ_ne : b11 * b22 - b12 ^ 2 ≠ 0 := by rw [← hΔ_eq]; exact hΔ_pos.ne'
    field_simp [hb22_pos.ne', hΔ_ne]
    ring
  rw [hid]
  have h1 : 0 ≤ (b22 * x2 + b12 * x1) ^ 2 / b22 := div_nonneg (sq_nonneg _) hb22_pos.le
  have h2 : 0 ≤ (Δ * x1 + m13 * b22 * s) ^ 2 / (b22 * Δ) :=
    div_nonneg (sq_nonneg _) (mul_pos hb22_pos hΔ_pos).le
  have h3 : 0 ≤ (detM d lam E E1 E2 u alpha kappa / Δ) * s ^ 2 :=
    mul_nonneg (div_nonneg hdetM hΔ_pos.le) (sq_nonneg _)
  linarith

private lemma lipschitz_V_gradient_penalty_aux {d : ℕ} (hd : d ≠ 0) {lam0 : ℝ}
    {E E1 E2 : ℝ → ℝ} {u alpha kappa L Kminus piE sigE tauE mu2 mu : ℝ}
    (hu : 0 < u) (hL : 0 ≤ L) (hKm : 0 ≤ Kminus)
    (halpha : alpha ^ 2 ≤ L ^ 2) (hkappa : -Kminus ≤ kappa)
    (hR : 0 ≤ Rq E E1 u)
    (hQ : 0 < Qq d E E1 E2 u)
    (hBd0 : ∀ x1 x2 : ℝ, 0 ≤ Bform d lam0 E E1 E2 u x1 x2)
    (hpi : Rq E E1 u ≤ piE * u)
    (hsig : Rq E E1 u ^ 2 ≤ sigE * u * (Qq d E E1 E2 u / d))
    (htau : Rq E E1 u ^ 2 * Tq lam0 E1 E2 u ≤ tauE * u ^ 2 * (Qq d E E1 E2 u / d))
    (hpi_nn : 0 ≤ piE) (hsig_nn : 0 ≤ sigE) (htau_nn : 0 ≤ tauE)
    (hmu2_1 : 2 * L ^ 2 * sigE / (d : ℝ) ^ 2 ≤ mu2)
    (hmu2_2 : 2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ) ≤ mu2)
    (hmu_eq : mu = Kminus * piE + mu2) :
    ∀ x1 x2 s : ℝ, 0 ≤ Mform d (lam0 - mu) E E1 E2 u alpha kappa x1 x2 s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  set B11 := Qq d E E1 E2 u / d
  have hB11 : 0 < B11 := div_pos hQ hd_pos
  obtain ⟨_, hF0, hT0⟩ := (Bform_nonneg_iff hd).1 hBd0
  have hdet0 : 0 ≤ Fq d lam0 E E1 E2 u / (4 * d) := div_nonneg hF0 (by positivity)
  have hD0 : 0 ≤ Dlam E E1 lam0 u := by
    rw [Dlam_eq_BformReal hd_pos.ne' lam0 E E1 E2 u, BformReal_nat]
    have h1 := hBd0 1 (-1)
    have hfrac : 0 ≤ ((d : ℝ) - 1) / d := div_nonneg (by linarith) hd_pos.le
    nlinarith [mul_nonneg hfrac hR]
  have hmu2_nn : 0 ≤ mu2 := by
    have : 0 ≤ 2 * L ^ 2 * sigE / (d : ℝ) ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
    linarith only [this, hmu2_1]
  have hKpi_nn : 0 ≤ Kminus * piE := mul_nonneg hKm hpi_nn
  have hmu_nn : 0 ≤ mu := by linarith only [hmu_eq, hKpi_nn, hmu2_nn]
  rcases hmu_nn.eq_or_lt with hmu0 | hmu_pos
  · have hKpi0 : Kminus * piE = 0 := by linarith only [hmu_eq, hmu0, hKpi_nn, hmu2_nn]
    have hmu2_0 : mu2 = 0 := by linarith only [hmu_eq, hmu0, hKpi0]
    have hRalpha0 : Rq E E1 u * alpha = 0 := by
      have h1 : 2 * L ^ 2 * sigE / (d : ℝ) ^ 2 ≤ 0 := by linarith only [hmu2_1, hmu2_0]
      have hL2s : L ^ 2 * sigE = 0 := by
        have hpos : 0 ≤ L ^ 2 * sigE := mul_nonneg (sq_nonneg L) hsig_nn
        have hrew : 2 * (L ^ 2 * sigE) / (d : ℝ) ^ 2 = 2 * L ^ 2 * sigE / (d : ℝ) ^ 2 := by ring
        have hle0 : 2 * (L ^ 2 * sigE) / (d : ℝ) ^ 2 ≤ 0 := by linarith only [h1, hrew]
        have hmul := mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg (d : ℝ))
        have hc : 2 * (L ^ 2 * sigE) / (d : ℝ) ^ 2 * (d : ℝ) ^ 2 = 2 * (L ^ 2 * sigE) := by
          field_simp [hd_pos.ne']
        linarith only [hpos, hmul, hc]
      have hRa2 : (Rq E E1 u * alpha) ^ 2 ≤ 0 := by
        have hmul1 : Rq E E1 u ^ 2 * alpha ^ 2 ≤ (sigE * u * B11) * L ^ 2 :=
          mul_le_mul hsig halpha (sq_nonneg alpha) (mul_nonneg (mul_nonneg hsig_nn hu.le) hB11.le)
        calc (Rq E E1 u * alpha) ^ 2 = Rq E E1 u ^ 2 * alpha ^ 2 := by ring
          _ ≤ (sigE * u * B11) * L ^ 2 := hmul1
          _ = (L ^ 2 * sigE) * (u * B11) := by ring
          _ = 0 := by rw [hL2s, zero_mul]
      nlinarith [sq_nonneg (Rq E E1 u * alpha)]
    have hRK : 0 ≤ Rq E E1 u * kappa := by
      have h1 : -Kminus * Rq E E1 u ≤ Rq E E1 u * kappa := by nlinarith
      have h2 : Kminus * Rq E E1 u ≤ Kminus * (piE * u) := mul_le_mul_of_nonneg_left hpi hKm
      have h3 : Kminus * (piE * u) = (Kminus * piE) * u := by ring
      rw [h3, hKpi0, zero_mul] at h2
      linarith only [h1, h2, mul_nonneg hKm hR]
    intro x1 x2 s
    rw [← hmu0, sub_zero]
    unfold Mform
    have hq0 := hBd0 x1 x2
    have hRa2 : Rq E E1 u * alpha ^ 2 = 0 := by
      rcases mul_eq_zero.1 hRalpha0 with h1 | h2
      · rw [h1, zero_mul]
      · rw [h2]; ring
    rw [hRalpha0, zero_div, mul_zero, zero_mul, zero_mul, add_zero]
    have h33 : 0 ≤ Dlam E E1 lam0 u + Rq E E1 u * (kappa + alpha ^ 2 / d) := by
      have : Rq E E1 u * (kappa + alpha ^ 2 / d) = Rq E E1 u * kappa + Rq E E1 u * alpha ^ 2 / d := by ring
      rw [this, hRa2, zero_div, add_zero]
      linarith only [hD0, hRK]
    exact add_nonneg hq0 (mul_nonneg h33 (sq_nonneg s))
  · have hT_shift : Tq (lam0 - mu) E1 E2 u = Tq lam0 E1 E2 u + (mu / 4) * u := by
      simp only [Tq]; ring
    have hdetB_shift : Fq d (lam0 - mu) E E1 E2 u / (4 * d) =
        Fq d lam0 E E1 E2 u / (4 * d) + (mu / 4) * u * B11 := by
      simp only [Fq, B11]; field_simp [hd_pos.ne']; ring
    have hdet_inc_pos : 0 < (mu / 4) * u * B11 :=
      mul_pos (mul_pos (div_pos hmu_pos (by norm_num)) hu) hB11
    have hdetB_pos : 0 < Fq d (lam0 - mu) E E1 E2 u / (4 * d) := by
      linarith only [hdetB_shift, hdet0, hdet_inc_pos]
    have hF_pos : 0 < Fq d (lam0 - mu) E E1 E2 u := by
      have h4d : (0 : ℝ) < 4 * d := by positivity
      have := mul_pos hdetB_pos h4d
      rwa [div_mul_cancel₀ _ h4d.ne'] at this
    have hD_shift : Dlam E E1 (lam0 - mu) u = Dlam E E1 lam0 u + mu * u := by
      simp only [Dlam]; ring
    have hD_lb : mu2 * u ≤ Dlam E E1 (lam0 - mu) u + Rq E E1 u * kappa := by
      have h1 : -Kminus * Rq E E1 u ≤ Rq E E1 u * kappa := by nlinarith
      have h2 : Kminus * Rq E E1 u ≤ Kminus * (piE * u) := mul_le_mul_of_nonneg_left hpi hKm
      have h3 : mu * u = Kminus * (piE * u) + mu2 * u := by rw [hmu_eq]; ring
      linarith only [hD_shift, hD0, h1, h2, h3]
    have hdetM_nn : 0 ≤ detM d (lam0 - mu) E E1 E2 u alpha kappa := by
      unfold detM
      have hdrop : 0 ≤ (Rq E E1 u * alpha ^ 2 / d) * (Fq d (lam0 - mu) E E1 E2 u / (4 * d)) :=
        mul_nonneg (div_nonneg (mul_nonneg hR (sq_nonneg alpha)) hd_pos.le) hdetB_pos.le
      have huB_nn : 0 ≤ u * B11 := mul_nonneg hu.le hB11.le
      have hu2B_nn : 0 ≤ u ^ 2 * B11 := mul_nonneg (sq_nonneg u) hB11.le
      have hterm1 : (mu / 4) * (Rq E E1 u * alpha / d) ^ 2 * u ≤
          (mu / 4) * (mu2 / 2) * u ^ 2 * B11 := by
        have hstep1 : L ^ 2 * sigE / (d : ℝ) ^ 2 ≤ mu2 / 2 := by
          have : 2 * L ^ 2 * sigE / (d : ℝ) ^ 2 = 2 * (L ^ 2 * sigE / (d : ℝ) ^ 2) := by ring
          linarith only [hmu2_1, this]
        have hstep2 : (Rq E E1 u * alpha / d) ^ 2 ≤ (L ^ 2 * sigE / (d : ℝ) ^ 2) * u * B11 := by
          have hid : (Rq E E1 u * alpha / d) ^ 2 = Rq E E1 u ^ 2 * (alpha ^ 2 / (d : ℝ) ^ 2) := by ring
          rw [hid]
          have ha_div : alpha ^ 2 / (d : ℝ) ^ 2 ≤ L ^ 2 / (d : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right halpha (sq_nonneg _)
          have h1 := mul_le_mul hsig ha_div (div_nonneg (sq_nonneg alpha) (sq_nonneg _))
            (mul_nonneg (mul_nonneg hsig_nn hu.le) hB11.le)
          have hr : sigE * u * B11 * (L ^ 2 / (d : ℝ) ^ 2) =
              L ^ 2 * sigE / (d : ℝ) ^ 2 * u * B11 := by ring
          rwa [hr] at h1
        have hstep3 : (Rq E E1 u * alpha / d) ^ 2 ≤ (mu2 / 2) * u * B11 := by
          have hmul := mul_le_mul_of_nonneg_right hstep1 huB_nn
          have hr1 : L ^ 2 * sigE / (d : ℝ) ^ 2 * (u * B11) = L ^ 2 * sigE / (d : ℝ) ^ 2 * u * B11 := by ring
          have hr2 : mu2 / 2 * (u * B11) = mu2 / 2 * u * B11 := by ring
          rw [hr1, hr2] at hmul
          exact hstep2.trans hmul
        have hmul := mul_le_mul_of_nonneg_left hstep3
          (mul_nonneg (div_nonneg hmu_pos.le (by norm_num : (0 : ℝ) ≤ 4)) hu.le)
        have hl : mu / 4 * u * (Rq E E1 u * alpha / d) ^ 2 = mu / 4 * (Rq E E1 u * alpha / d) ^ 2 * u := by ring
        have hr : mu / 4 * u * (mu2 / 2 * u * B11) = mu / 4 * (mu2 / 2) * u ^ 2 * B11 := by ring
        rwa [hl, hr] at hmul
      have hterm2 : (Rq E E1 u * alpha / d) ^ 2 * Tq lam0 E1 E2 u ≤
          (mu * mu2 / 8) * u ^ 2 * B11 := by
        have hmu2_sq : 8 * L ^ 2 * tauE / (d : ℝ) ^ 2 ≤ mu2 ^ 2 := by
          have hnn : 0 ≤ 2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hL)
              (Real.sqrt_nonneg tauE)) hd_pos.le
          have hsq := mul_self_le_mul_self hnn hmu2_2
          have hlhs : (2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ)) *
              (2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ)) = 8 * L ^ 2 * tauE / (d : ℝ) ^ 2 := by
            have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have ht : Real.sqrt tauE * Real.sqrt tauE = tauE := Real.mul_self_sqrt htau_nn
            have hrew : (2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ)) *
                (2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ)) =
                4 * (Real.sqrt 2 * Real.sqrt 2) * L ^ 2 * (Real.sqrt tauE * Real.sqrt tauE) / (d : ℝ) ^ 2 := by ring
            rw [hrew, h2, ht]; ring
          have hrhs : mu2 * mu2 = mu2 ^ 2 := (sq mu2).symm
          linarith only [hsq, hlhs, hrhs]
        have hmu_ge : mu2 ≤ mu := by linarith only [hmu_eq, hKpi_nn]
        have hprod : L ^ 2 * tauE / (d : ℝ) ^ 2 ≤ mu * mu2 / 8 := by
          have hsq2 : mu2 ^ 2 ≤ mu * mu2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hmu_ge hmu2_nn
          have h8 : 8 * L ^ 2 * tauE / (d : ℝ) ^ 2 = 8 * (L ^ 2 * tauE / (d : ℝ) ^ 2) := by ring
          linarith only [hmu2_sq, hsq2, h8]
        have hstep : (Rq E E1 u * alpha / d) ^ 2 * Tq lam0 E1 E2 u ≤
            (L ^ 2 * tauE / (d : ℝ) ^ 2) * u ^ 2 * B11 := by
          have hid : (Rq E E1 u * alpha / d) ^ 2 * Tq lam0 E1 E2 u =
              (Rq E E1 u ^ 2 * Tq lam0 E1 E2 u) * (alpha ^ 2 / (d : ℝ) ^ 2) := by ring
          rw [hid]
          have ha_div : alpha ^ 2 / (d : ℝ) ^ 2 ≤ L ^ 2 / (d : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right halpha (sq_nonneg _)
          have h1 := mul_le_mul htau ha_div (div_nonneg (sq_nonneg alpha) (sq_nonneg _))
            (mul_nonneg (mul_nonneg htau_nn (sq_nonneg u)) hB11.le)
          have hr : tauE * u ^ 2 * B11 * (L ^ 2 / (d : ℝ) ^ 2) =
              L ^ 2 * tauE / (d : ℝ) ^ 2 * u ^ 2 * B11 := by ring
          rwa [hr] at h1
        have hmul := mul_le_mul_of_nonneg_right hprod hu2B_nn
        have hr1 : L ^ 2 * tauE / (d : ℝ) ^ 2 * (u ^ 2 * B11) = L ^ 2 * tauE / (d : ℝ) ^ 2 * u ^ 2 * B11 := by ring
        have hr2 : mu * mu2 / 8 * (u ^ 2 * B11) = mu * mu2 / 8 * u ^ 2 * B11 := by ring
        rw [hr1, hr2] at hmul
        exact hstep.trans hmul
      have hmain : (Rq E E1 u * alpha / d) ^ 2 * Tq (lam0 - mu) E1 E2 u ≤
          (Dlam E E1 (lam0 - mu) u + Rq E E1 u * kappa) * (Fq d (lam0 - mu) E E1 E2 u / (4 * d)) := by
        have hdet_lb : (mu / 4) * u * B11 ≤ Fq d (lam0 - mu) E E1 E2 u / (4 * d) := by
          linarith only [hdetB_shift, hdet0]
        have hprod_lb := mul_le_mul hD_lb hdet_lb hdet_inc_pos.le
          (by linarith only [hD_lb, mul_nonneg hmu2_nn hu.le])
        have hsum_id : (mu2 * u) * ((mu / 4) * u * B11) =
            (mu / 4) * (mu2 / 2) * u ^ 2 * B11 + (mu * mu2 / 8) * u ^ 2 * B11 := by ring
        have hrhs_id : (Rq E E1 u * alpha / d) ^ 2 * (Tq lam0 E1 E2 u + (mu / 4) * u) =
            (mu / 4) * (Rq E E1 u * alpha / d) ^ 2 * u + (Rq E E1 u * alpha / d) ^ 2 * Tq lam0 E1 E2 u := by ring
        rw [hT_shift, hrhs_id]
        linarith only [hprod_lb, hsum_id, hterm1, hterm2]
      have hsplit : (Dlam E E1 (lam0 - mu) u + Rq E E1 u * (kappa + alpha ^ 2 / d)) *
            (Fq d (lam0 - mu) E E1 E2 u / (4 * d)) =
          (Dlam E E1 (lam0 - mu) u + Rq E E1 u * kappa) * (Fq d (lam0 - mu) E E1 E2 u / (4 * d))
            + (Rq E E1 u * alpha ^ 2 / d) * (Fq d (lam0 - mu) E E1 E2 u / (4 * d)) := by ring
      linarith only [hsplit, hmain, hdrop]
    exact Mform_nonneg_of_sylvester hd hQ hF_pos hdetM_nn

/-- Theorem 4.2 (General gradient-penalty sufficiency, canonical `Sec4` statement):
under `|∇V| ≤ L`, `D²V ≥ -K_- I_d`, `B_{λ₀}^(d) ⪰ 0`, `Qq > 0`, `Rq ≥ 0`, and the three finite
ratios `π, σ, τ` of (4.4), lowering `λ₀` by
`μ = K_- π + max(2 L² σ / d², 2 √2 L √τ / d)` makes `Mform d (λ₀ - μ) ≥ 0`. -/
theorem lipschitz_V_gradient_penalty {d : ℕ} (hd : d ≠ 0) {lam0 : ℝ}
    {E E1 E2 : ℝ → ℝ} {u alpha kappa L Kminus piE sigE tauE : ℝ}
    (hu : 0 < u) (hL : 0 ≤ L) (hKm : 0 ≤ Kminus)
    (halpha : alpha ^ 2 ≤ L ^ 2) (hkappa : -Kminus ≤ kappa)
    (hR : 0 ≤ Rq E E1 u)
    (hQ : 0 < Qq d E E1 E2 u)
    (hBd0 : ∀ x1 x2 : ℝ, 0 ≤ Bform d lam0 E E1 E2 u x1 x2)
    (hpi : Rq E E1 u ≤ piE * u)
    (hsig : Rq E E1 u ^ 2 ≤ sigE * u * (Qq d E E1 E2 u / d))
    (htau : Rq E E1 u ^ 2 * Tq lam0 E1 E2 u ≤ tauE * u ^ 2 * (Qq d E E1 E2 u / d))
    (hpi_nn : 0 ≤ piE) (hsig_nn : 0 ≤ sigE) (htau_nn : 0 ≤ tauE) :
    let mu2 := max (2 * L ^ 2 * sigE / (d : ℝ) ^ 2) (2 * Real.sqrt 2 * L * Real.sqrt tauE / (d : ℝ))
    let mu := Kminus * piE + mu2
    ∀ x1 x2 s : ℝ, 0 ≤ Mform d (lam0 - mu) E E1 E2 u alpha kappa x1 x2 s :=
  lipschitz_V_gradient_penalty_aux hd hu hL hKm halpha hkappa hR hQ hBd0 hpi hsig htau
    hpi_nn hsig_nn htau_nn (le_max_left _ _) (le_max_right _ _) rfl

/-- Corollary 4.1(1a) directly on canonical `EVIPaper.Sec4.kernel`, `slope`, `curvature`:
under `|∇V| ≤ L` and `D²V ≥ -K_- I_d`, `K_d` satisfies `Mform d (-2 - μ) ≥ 0` at every `u > 0`
with `μ = K_- / (4d) + max(L² / d², 3√2 L / (2d))`. -/
theorem kernel_weighted_convex {n : ℕ} (hn : n ≠ 0) {u alpha kappa L Kminus : ℝ}
    (hu : 0 < u) (hL : 0 ≤ L) (hKm : 0 ≤ Kminus)
    (halpha : alpha ^ 2 ≤ L ^ 2) (hkappa : -Kminus ≤ kappa) :
    let mu := Kminus / (4 * (n : ℝ)) + max (L ^ 2 / (n : ℝ) ^ 2) (3 * Real.sqrt 2 * L / (2 * (n : ℝ)))
    ∀ x1 x2 s : ℝ, 0 ≤ Mform n (-2 - mu) (kernel n) (slope n) (curvature n) u alpha kappa x1 x2 s := by
  intro mu
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  set t := root (n : ℝ) u
  have ht : 0 < t := root_pos hu
  have h1t : 0 < 1 + t := by linarith
  have hR_eq : Rq (kernel n) (slope n) u = u * t / (n * (1 + t) ^ 2) := Rq_kernel hn hu
  have hQ_eq : Qq n (kernel n) (slope n) (curvature n) u = 2 * u * t / (n * (1 + t) ^ 3) :=
    Qq_kernel hn hu
  have hT_eq : Tq (-2) (slope n) (curvature n) u =
      u * t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2))
        / (2 * (n : ℝ) ^ 2 * (1 + t) ^ 3) := by
    rw [Tq_kernel hn hu]
    have h1r : 1 + root (n : ℝ) u ≠ 0 := h1t.ne'
    dsimp only [t]
    field_simp [hd.ne', h1r]
    ring
  have hR_nn : 0 ≤ Rq (kernel n) (slope n) u := by rw [hR_eq]; positivity
  have hQ_pos : 0 < Qq n (kernel n) (slope n) (curvature n) u := by rw [hQ_eq]; positivity
  have hT_nn : 0 ≤ Tq (-2) (slope n) (curvature n) u := by
    rw [hT_eq]
    have : 0 ≤ (n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2) := by nlinarith
    positivity
  have hBd0 : ∀ x1 x2 : ℝ, 0 ≤ Bform n (-2) (kernel n) (slope n) (curvature n) u x1 x2 := by
    rw [Bform_nonneg_iff hn]
    have hF_nn : 0 ≤ Fq n (-2) (kernel n) (slope n) (curvature n) u := by
      rw [Fq_kernel hn hu]
      have : 0 ≤ (3 * (n : ℝ) + 2) + (3 * n - 2) * t := by nlinarith
      positivity
    exact ⟨hQ_pos.le, hF_nn, hT_nn⟩
  have hpi : Rq (kernel n) (slope n) u ≤ (1 / (4 * (n : ℝ))) * u := by
    rw [hR_eq]
    have h4t : 4 * t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have hdiv : t / (n * (1 + t) ^ 2) ≤ 1 / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have : u * t / (n * (1 + t) ^ 2) = u * (t / (n * (1 + t) ^ 2)) := by ring
    rw [this]; nlinarith
  have hsig : Rq (kernel n) (slope n) u ^ 2 ≤
      (1 / 2) * u * (Qq n (kernel n) (slope n) (curvature n) u / n) := by
    rw [hR_eq, hQ_eq]
    have hid : (1 / 2) * u * (2 * u * t / (n * (1 + t) ^ 3) / n)
        - (u * t / (n * (1 + t) ^ 2)) ^ 2 = u ^ 2 * t / ((n : ℝ) ^ 2 * (1 + t) ^ 4) := by
      field_simp [hd.ne', h1t.ne']; ring
    have hnn : 0 ≤ u ^ 2 * t / ((n : ℝ) ^ 2 * (1 + t) ^ 4) := by positivity
    linarith
  have hT_ub : Tq (-2) (slope n) (curvature n) u ≤ (9 / 8) * u := by
    rw [hT_eq]
    have h1 : t * ((3 * (n : ℝ) - 2) * t + (3 * n + 2)) ≤ (5 / 4) * (n : ℝ) ^ 2 * (1 + t) ^ 3 := by
      have ha : (3 * (n : ℝ) - 2) * t + (3 * n + 2) ≤ (3 * n + 2) * (1 + t) := by nlinarith
      have hb : 3 * (n : ℝ) + 2 ≤ 5 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
      have hc : 4 * t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      calc t * ((3 * (n : ℝ) - 2) * t + (3 * n + 2))
          ≤ t * ((3 * n + 2) * (1 + t)) := mul_le_mul_of_nonneg_left ha ht.le
        _ ≤ t * (5 * (n : ℝ) ^ 2 * (1 + t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb h1t.le) ht.le
        _ = (5 / 4) * (n : ℝ) ^ 2 * (4 * t) * (1 + t) := by ring
        _ ≤ (5 / 4) * (n : ℝ) ^ 2 * (1 + t) ^ 2 * (1 + t) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) h1t.le
        _ = (5 / 4) * (n : ℝ) ^ 2 * (1 + t) ^ 3 := by ring
    have h2 : t * ((n : ℝ) ^ 2 * (1 + t) ^ 2) ≤ (n : ℝ) ^ 2 * (1 + t) ^ 3 := by nlinarith
    have hnum : t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2)) ≤
        (9 / 4) * (n : ℝ) ^ 2 * (1 + t) ^ 3 := by linarith
    have hdiv : t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2)) /
        (2 * (n : ℝ) ^ 2 * (1 + t) ^ 3) ≤ 9 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have : u * t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2)) /
        (2 * (n : ℝ) ^ 2 * (1 + t) ^ 3) =
        u * (t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2)) /
          (2 * (n : ℝ) ^ 2 * (1 + t) ^ 3)) := by ring
    rw [this]; nlinarith
  have htau : Rq (kernel n) (slope n) u ^ 2 * Tq (-2) (slope n) (curvature n) u ≤
      (9 / 16) * u ^ 2 * (Qq n (kernel n) (slope n) (curvature n) u / n) := by
    have hmul := mul_le_mul hsig hT_ub hT_nn (by positivity)
    linarith
  have hgen := lipschitz_V_gradient_penalty hn hu hL hKm halpha hkappa hR_nn hQ_pos hBd0
    hpi hsig htau (by positivity) (by norm_num) (by norm_num)
  dsimp only at hgen
  have hmu_eq : Kminus * (1 / (4 * (n : ℝ))) +
      max (2 * L ^ 2 * (1 / 2) / (n : ℝ) ^ 2) (2 * Real.sqrt 2 * L * Real.sqrt (9 / 16) / (n : ℝ)) = mu := by
    have hsqrt : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
      rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    dsimp [mu]
    congr 1
    · ring
    · congr 1 <;> ring
  rwa [hmu_eq] at hgen

/-- Corollary 4.1(1b) (Sharpness of the `-L² / d²` penalty directly on canonical `kernel`):
if `Mform n lam (kernel n) (slope n) (curvature n) u α κ ≥ 0` for all `u > 0`, then
`λ ≤ -2` AND `λ ≤ -(α² + (n - 2)²) / (2 n²)`. -/
theorem kernel_sharp_upper_bound {n : ℕ} (hn : n ≠ 0) {lam alpha kappa : ℝ}
    (hM : ∀ u : ℝ, 0 < u → ∀ x1 x2 s : ℝ,
      0 ≤ Mform n lam (kernel n) (slope n) (curvature n) u alpha kappa x1 x2 s) :
    lam ≤ -2 ∧ lam ≤ -(alpha ^ 2 + ((n : ℝ) - 2) ^ 2) / (2 * (n : ℝ) ^ 2) := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hroot_pow : ∀ t : ℝ, 0 < t → root (n : ℝ) (t ^ n) = t := fun t ht => by
    unfold root
    rw [one_div, Real.pow_rpow_inv_natCast ht.le hn]
  have hlam_m2 : lam ≤ -2 := by
    by_contra hlt
    push Not at hlt
    set eps := lam + 2
    have heps : 0 < eps := by linarith
    set t := min 1 (eps * (n : ℝ) ^ 2 / (4 * (3 * (n : ℝ) ^ 2 + 6 * n + 4)))
    have ht : 0 < t := by positivity
    have ht1 : t ≤ 1 := min_le_left _ _
    have h1t : 0 < 1 + t := by linarith
    have hu : 0 < t ^ n := pow_pos ht n
    have h0 := hM (t ^ n) hu 0 1 0
    simp only [Mform, Bform, zero_pow two_ne_zero, mul_zero, add_zero, one_pow, mul_one, zero_add] at h0
    have hT_eq : Tq lam (slope n) (curvature n) (t ^ n) =
        (t ^ n / (4 * (n : ℝ) ^ 2 * (1 + t) ^ 3)) *
          (2 * t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2))
            - eps * (n : ℝ) ^ 2 * (1 + t) ^ 3) := by
      have hshift : Tq lam (slope n) (curvature n) (t ^ n) =
          Tq (-2) (slope n) (curvature n) (t ^ n) - eps / 4 * t ^ n := by
        simp only [Tq, eps]; ring
      rw [hshift, Tq_kernel hn hu, hroot_pow t ht]
      field_simp [hd.ne', h1t.ne']
      ring
    rw [hT_eq] at h0
    have hfac : 0 < t ^ n / (4 * (n : ℝ) ^ 2 * (1 + t) ^ 3) := by positivity
    have hnum_nn : 0 ≤ 2 * t * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2))
        - eps * (n : ℝ) ^ 2 * (1 + t) ^ 3 := by nlinarith
    have h1t2 : (1 + t) ^ 2 ≤ 4 := by nlinarith
    have hupper : 2 * ((n : ℝ) ^ 2 * (1 + t) ^ 2 + (3 * n - 2) * t + (3 * n + 2)) ≤
        2 * (4 * (n : ℝ) ^ 2 + 6 * n) := by
      have h1 : (n : ℝ) ^ 2 * (1 + t) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1t2 (sq_nonneg (n : ℝ)); linarith
      have h2 : (3 * (n : ℝ) - 2) * t ≤ 3 * n - 2 := by nlinarith
      linarith
    have h1t3 : 1 ≤ (1 + t) ^ 3 := by nlinarith
    have ht_le : t ≤ eps * (n : ℝ) ^ 2 / (4 * (3 * (n : ℝ) ^ 2 + 6 * n + 4)) := min_le_right _ _
    have hprod : t * (4 * (3 * (n : ℝ) ^ 2 + 6 * n + 4)) ≤ eps * (n : ℝ) ^ 2 :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (3 * (n : ℝ) ^ 2 + 6 * n + 4))).1 ht_le
    have hmul_u := mul_le_mul_of_nonneg_left hupper ht.le
    have hsmall : t * (2 * (4 * (n : ℝ) ^ 2 + 6 * n)) < t * (4 * (3 * (n : ℝ) ^ 2 + 6 * n + 4)) :=
      mul_lt_mul_of_pos_left (by nlinarith) ht
    have heps_lb : eps * (n : ℝ) ^ 2 ≤ eps * (n : ℝ) ^ 2 * (1 + t) ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1t3 (by positivity : 0 ≤ eps * (n : ℝ) ^ 2)
      linarith
    linarith
  refine ⟨hlam_m2, ?_⟩
  set mu := -2 - lam
  have hmu : 0 ≤ mu := by dsimp [mu]; linarith
  by_contra hlt
  push Not at hlt
  set gap := alpha ^ 2 - (2 * (n : ℝ) ^ 2 * mu + 3 * (n : ℝ) ^ 2 + 4 * n - 4)
  have hgap : 0 < gap := by
    have hmul : -(alpha ^ 2 + ((n : ℝ) - 2) ^ 2) < lam * (2 * (n : ℝ) ^ 2) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)).1 hlt
    dsimp [gap, mu]; linarith
  have hdetM_nn : ∀ t : ℝ, 0 < t →
      0 ≤ detM n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) alpha kappa := by
    intro t ht
    have hu : 0 < t ^ n := pow_pos ht n
    have h1t : 0 < 1 + t := by linarith
    have hMt := hM (t ^ n) hu
    have hlam_eq : lam = -2 - mu := by dsimp [mu]; ring
    rw [hlam_eq] at hMt
    have hT_pos : 0 < Tq (-2 - mu) (slope n) (curvature n) (t ^ n) := by
      have hshift : Tq (-2 - mu) (slope n) (curvature n) (t ^ n) =
          Tq (-2) (slope n) (curvature n) (t ^ n) + (mu / 4) * t ^ n := by
        simp only [Tq]; ring
      rw [hshift, Tq_kernel hn hu, hroot_pow t ht]
      have hnum : 0 < 2 * ((n : ℝ) + 1 + (n - 1) * t) + n * (n * t + n + 1) * (1 + t) := by
        have : 0 ≤ ((n : ℝ) - 1) * t := mul_nonneg (by linarith) ht.le
        have : 0 < (n : ℝ) * (n * t + n + 1) * (1 + t) := by positivity
        linarith
      have h1 : 0 < t ^ n * t * (2 * ((n : ℝ) + 1 + (n - 1) * t) + n * (n * t + n + 1) * (1 + t)) /
          (2 * (n : ℝ) ^ 2 * (1 + t) ^ 3) := by positivity
      linarith [show 0 ≤ (mu / 4) * t ^ n by positivity]
    set B12 := Aq (curvature n) (t ^ n) - Rq (kernel n) (slope n) (t ^ n) / 2
    set Δ := Fq n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) / (4 * n)
    have hΔ_eq : (Aq (curvature n) (t ^ n) - ((n : ℝ) - 1) / n * Rq (kernel n) (slope n) (t ^ n))
        * Tq (-2 - mu) (slope n) (curvature n) (t ^ n) - B12 ^ 2 = Δ := det_Bform hn
    have hschur : ∀ x1 s : ℝ,
        0 ≤ (Δ / Tq (-2 - mu) (slope n) (curvature n) (t ^ n)) * x1 ^ 2
          + 2 * (Rq (kernel n) (slope n) (t ^ n) * alpha / n) * x1 * s
          + (Dlam (kernel n) (slope n) (-2 - mu) (t ^ n)
              + Rq (kernel n) (slope n) (t ^ n) * (kappa + alpha ^ 2 / n)) * s ^ 2 := by
      intro x1 s
      have h := hMt x1 (-(B12 / Tq (-2 - mu) (slope n) (curvature n) (t ^ n)) * x1) s
      have hid : Mform n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) alpha kappa x1
            (-(B12 / Tq (-2 - mu) (slope n) (curvature n) (t ^ n)) * x1) s =
          (Δ / Tq (-2 - mu) (slope n) (curvature n) (t ^ n)) * x1 ^ 2
            + 2 * (Rq (kernel n) (slope n) (t ^ n) * alpha / n) * x1 * s
            + (Dlam (kernel n) (slope n) (-2 - mu) (t ^ n)
                + Rq (kernel n) (slope n) (t ^ n) * (kappa + alpha ^ 2 / n)) * s ^ 2 := by
        rw [← hΔ_eq]
        simp only [Mform, Bform, B12]
        field_simp [hT_pos.ne']
        ring
      linarith
    have hdetS := (quad_nonneg_iff.1 hschur).2.2
    have hmul := mul_nonneg hdetS hT_pos.le
    have hid : ((Δ / Tq (-2 - mu) (slope n) (curvature n) (t ^ n)) *
        (Dlam (kernel n) (slope n) (-2 - mu) (t ^ n)
          + Rq (kernel n) (slope n) (t ^ n) * (kappa + alpha ^ 2 / n))
        - (Rq (kernel n) (slope n) (t ^ n) * alpha / n) ^ 2)
        * Tq (-2 - mu) (slope n) (curvature n) (t ^ n)
      = detM n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) alpha kappa := by
      simp only [detM, Δ]; field_simp [hT_pos.ne']
    linarith
  have hlim : Tendsto (fun t : ℝ =>
      t ^ 2 * detM n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) alpha kappa / (t ^ n) ^ 3)
      atTop (𝓝 (-((mu + 2) * gap / (4 * (n : ℝ) ^ 4)))) := by
    have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have h1p : Tendsto (fun t : ℝ => t⁻¹ + 1) atTop (𝓝 (1 : ℝ)) := by
      simpa using hinv.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h1p2 := by simpa using h1p.pow 2
    have h1p3 := by simpa using h1p.pow 3
    have h1p5 := by simpa using h1p.pow 5
    have h1 : Tendsto (fun t : ℝ =>
        (mu + 2 * ((n : ℝ) + n * t⁻¹ + 3 * t⁻¹) / (n * (t⁻¹ + 1) ^ 2))
          + t⁻¹ * kappa / (n * (t⁻¹ + 1) ^ 2))
        atTop (𝓝 (mu + 2)) := by
      have ha : Tendsto (fun t : ℝ => 2 * ((n : ℝ) + n * t⁻¹ + 3 * t⁻¹)) atTop (𝓝 (2 * (n : ℝ))) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (((tendsto_const_nhds (x := (n : ℝ))).add ((tendsto_const_nhds (x := (n : ℝ))).mul hinv)).add
            ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv))
      have hb : Tendsto (fun t : ℝ => (n : ℝ) * (t⁻¹ + 1) ^ 2) atTop (𝓝 (n : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (n : ℝ))).mul h1p2
      have hc : Tendsto (fun t : ℝ => t⁻¹ * kappa) atTop (𝓝 (0 : ℝ)) := by
        simpa using hinv.mul (tendsto_const_nhds (x := kappa))
      have htot := ((tendsto_const_nhds (x := mu)).add (ha.div hb hd.ne')).add (hc.div hb hd.ne')
      convert htot using 1
      congr 1; field_simp [hd.ne']; ring
    have h2 : Tendsto (fun t : ℝ =>
        ((n : ℝ) + 2) * ((3 * n - 2) + (3 * n + 2) * t⁻¹) / (4 * (n : ℝ) ^ 4 * (t⁻¹ + 1) ^ 5)
          + mu / (2 * (n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 3))
        atTop (𝓝 ((((n : ℝ) + 2) * (3 * n - 2) + 2 * (n : ℝ) ^ 2 * mu) / (4 * (n : ℝ) ^ 4))) := by
      have ha : Tendsto (fun t : ℝ => ((n : ℝ) + 2) * ((3 * n - 2) + (3 * n + 2) * t⁻¹))
          atTop (𝓝 (((n : ℝ) + 2) * (3 * n - 2))) := by
        simpa using (tendsto_const_nhds (x := (n : ℝ) + 2)).mul
          ((tendsto_const_nhds (x := 3 * (n : ℝ) - 2)).add ((tendsto_const_nhds (x := 3 * (n : ℝ) + 2)).mul hinv))
      have hb : Tendsto (fun t : ℝ => 4 * (n : ℝ) ^ 4 * (t⁻¹ + 1) ^ 5) atTop (𝓝 (4 * (n : ℝ) ^ 4)) := by
        simpa using (tendsto_const_nhds (x := 4 * (n : ℝ) ^ 4)).mul h1p5
      have hc : Tendsto (fun t : ℝ => 2 * (n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 3) atTop (𝓝 (2 * (n : ℝ) ^ 2)) := by
        simpa using (tendsto_const_nhds (x := 2 * (n : ℝ) ^ 2)).mul h1p3
      have htot := (ha.div hb (by positivity)).add ((tendsto_const_nhds (x := mu)).div hc (by positivity))
      convert htot using 1
      congr 1; field_simp [hd.ne']; ring
    have h3 : Tendsto (fun t : ℝ =>
        (alpha ^ 2 / ((n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 2)) *
          (-(2 * (n : ℝ) + (n + 2) * t⁻¹ - (n + 2) * t⁻¹ ^ 2) / (4 * (n : ℝ) ^ 3 * (t⁻¹ + 1) ^ 5)
            + (mu / 4) * (t⁻¹ - 1) / ((n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 3)))
        atTop (𝓝 (-(alpha ^ 2 * (mu + 2) / (4 * (n : ℝ) ^ 4)))) := by
      have h3a : Tendsto (fun t : ℝ => alpha ^ 2 / ((n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 2))
          atTop (𝓝 (alpha ^ 2 / (n : ℝ) ^ 2)) :=
        (tendsto_const_nhds (x := alpha ^ 2)).div
          (by simpa using (tendsto_const_nhds (x := (n : ℝ) ^ 2)).mul h1p2) (by positivity)
      have h3b : Tendsto (fun t : ℝ =>
          -(2 * (n : ℝ) + (n + 2) * t⁻¹ - (n + 2) * t⁻¹ ^ 2) / (4 * (n : ℝ) ^ 3 * (t⁻¹ + 1) ^ 5)
            + (mu / 4) * (t⁻¹ - 1) / ((n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 3))
          atTop (𝓝 (-(mu + 2) / (4 * (n : ℝ) ^ 2))) := by
        have ha : Tendsto (fun t : ℝ => -(2 * (n : ℝ) + (n + 2) * t⁻¹ - (n + 2) * t⁻¹ ^ 2))
            atTop (𝓝 (-(2 * (n : ℝ)))) := by
          simpa using (((tendsto_const_nhds (x := 2 * (n : ℝ))).add
            ((tendsto_const_nhds (x := (n : ℝ) + 2)).mul hinv)).sub
            ((tendsto_const_nhds (x := (n : ℝ) + 2)).mul (hinv.pow 2))).neg
        have hb : Tendsto (fun t : ℝ => 4 * (n : ℝ) ^ 3 * (t⁻¹ + 1) ^ 5) atTop (𝓝 (4 * (n : ℝ) ^ 3)) := by
          simpa using (tendsto_const_nhds (x := 4 * (n : ℝ) ^ 3)).mul h1p5
        have hc : Tendsto (fun t : ℝ => (mu / 4) * (t⁻¹ - 1)) atTop (𝓝 (-(mu / 4))) := by
          simpa using (tendsto_const_nhds (x := mu / 4)).mul (hinv.sub (tendsto_const_nhds (x := (1 : ℝ))))
        have hd_den : Tendsto (fun t : ℝ => (n : ℝ) ^ 2 * (t⁻¹ + 1) ^ 3) atTop (𝓝 ((n : ℝ) ^ 2)) := by
          simpa using (tendsto_const_nhds (x := (n : ℝ) ^ 2)).mul h1p3
        have htot := (ha.div hb (by positivity)).add (hc.div hd_den (by positivity))
        convert htot using 1
        congr 1; field_simp [hd.ne']; ring
      convert h3a.mul h3b using 1
      congr 1; ring
    have hprod := (h1.mul h2).add h3
    have hlim_val : (mu + 2) * ((((n : ℝ) + 2) * (3 * n - 2) + 2 * (n : ℝ) ^ 2 * mu) / (4 * (n : ℝ) ^ 4))
        + -(alpha ^ 2 * (mu + 2) / (4 * (n : ℝ) ^ 4)) = -((mu + 2) * gap / (4 * (n : ℝ) ^ 4)) := by
      dsimp [gap]; field_simp [hd.ne']; ring
    rw [hlim_val] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1t : 0 < 1 + t := by linarith
    have hu : 0 < t ^ n := pow_pos ht n
    have ht1_ne : t⁻¹ + 1 ≠ 0 := by positivity
    rw [detM_eq hn]
    simp only [Dlam, Fq, Qq, Aq, Rq, Clam, kernel, EVIPaper.Sec4.slope, curvature, hroot_pow t ht]
    field_simp [hd.ne', ht.ne', h1t.ne', hu.ne', ht1_ne]
    ring
  have hnonneg_ev : ∀ᶠ t : ℝ in atTop,
      0 ≤ t ^ 2 * detM n (-2 - mu) (kernel n) (slope n) (curvature n) (t ^ n) alpha kappa / (t ^ n) ^ 3 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hu : 0 < t ^ n := pow_pos ht n
    exact div_nonneg (mul_nonneg (sq_nonneg t) (hdetM_nn t ht)) (by positivity)
  have hle : 0 ≤ -((mu + 2) * gap / (4 * (n : ℝ) ^ 4)) := ge_of_tendsto hlim hnonneg_ev
  have hpos : 0 < (mu + 2) * gap / (4 * (n : ℝ) ^ 4) := by positivity
  linarith

/-- Corollary 4.1(2a) directly on canonical `EVIPaper.Sec4.shifted`:
for `q ∈ ((n-1)/n, 1)` and `u > 0`, `Qq n / n ≥ (1 - q)(q - (n-1)/n) u² (1 + u)^(q - 2)`. -/
theorem shifted_B11_pos {n : ℕ} (hn : n ≠ 0) {q u : ℝ}
    (hq0 : ((n : ℝ) - 1) / n < q) (hq1 : q < 1) (hu : 0 < u) :
    (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2 * (1 + u) ^ (q - 2)
      ≤ Qq n (shifted q) (shifted1 q) (shifted2 q) u / n := by
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h1u : 0 < 1 + u := by linarith
  have h1q : 0 < 1 - q := by linarith
  set c := (1 - q) * (q - ((n : ℝ) - 1) / n)
  let f : ℝ → ℝ := fun x =>
    q * (1 - q) * x ^ 2 - (((n : ℝ) - 1) / n) *
      ((1 + x) ^ 2 - (1 + x) ^ (2 - q) - q * x * (1 + x))
  let g : ℝ → ℝ := fun x => f x - c * x ^ 2
  let gp : ℝ → ℝ := fun x =>
    2 * q * (1 - q) * x - (((n : ℝ) - 1) / n) *
      (2 * (1 + x) - (2 - q) * (1 + x) ^ (1 - q) - q * (1 + 2 * x)) - 2 * c * x
  let gpp : ℝ → ℝ := fun x =>
    2 * q * (1 - q) - (((n : ℝ) - 1) / n) *
      (2 - (2 - q) * (1 - q) * (1 + x) ^ (-q) - 2 * q) - 2 * c
  have hderiv_g : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (gp x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [mem_Ici.1 hx]
    have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (2 - q)) ((2 - q) * (1 + x) ^ (1 - q)) x := by
      have h := ((hasDerivAt_id' x).const_add 1).rpow_const (p := 2 - q) (Or.inl h1x.ne')
      rw [show (2 - q - 1 : ℝ) = 1 - q by ring] at h
      simpa using h
    have h1 : HasDerivAt (fun t : ℝ => q * (1 - q) * t ^ 2) (2 * q * (1 - q) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (q * (1 - q)) using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + x)) x := by
      convert ((hasDerivAt_id' x).const_add 1).pow 2 using 1; ring
    have h3 : HasDerivAt (fun t : ℝ => q * t * (1 + t)) (q * (1 + 2 * x)) x := by
      convert (((hasDerivAt_id' x).const_mul q).fun_mul ((hasDerivAt_id' x).const_add 1)) using 1; ring
    have hc_d : HasDerivAt (fun t : ℝ => c * t ^ 2) (2 * c * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul c using 1; ring
    exact (h1.fun_sub (((h2.fun_sub hpow).fun_sub h3).const_mul (((n : ℝ) - 1) / n))).fun_sub hc_d
  have hderiv_gp : ∀ x ∈ Ici (0 : ℝ), HasDerivAt gp (gpp x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [mem_Ici.1 hx]
    have hpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (1 - q)) ((1 - q) * (1 + x) ^ (-q)) x := by
      have h := ((hasDerivAt_id' x).const_add 1).rpow_const (p := 1 - q) (Or.inl h1x.ne')
      rw [show (1 - q - 1 : ℝ) = -q by ring] at h
      simpa using h
    have h1 : HasDerivAt (fun t : ℝ => 2 * q * (1 - q) * t) (2 * q * (1 - q)) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * q * (1 - q))
    have h2 : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 x := by
      simpa using ((hasDerivAt_id' x).const_add 1).const_mul 2
    have h3 := hpow.const_mul (2 - q)
    have h4 : HasDerivAt (fun t : ℝ => q * (1 + 2 * t)) (2 * q) x := by
      convert (((hasDerivAt_id' x).const_mul 2).const_add 1).const_mul q using 1; ring
    have h5 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * c)
    convert (h1.fun_sub (((h2.fun_sub h3).fun_sub h4).const_mul (((n : ℝ) - 1) / n))).fun_sub h5 using 1
    ring
  have hgpp_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ gpp x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [mem_Ici.1 hx]
    have hid : gpp x = (((n : ℝ) - 1) / n) * (2 - q) * (1 - q) * (1 + x) ^ (-q) := by
      dsimp [gpp, c]; field_simp [hd.ne']; ring
    rw [hid]
    have : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (by linarith) hd.le
    have : 0 ≤ 2 - q := by linarith
    positivity
  have hgp_mono : MonotoneOn gp (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hderiv_gp x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv_gp x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hderiv_gp x (interior_subset hx)).deriv]; exact hgpp_nn x (interior_subset hx))
  have hgp0 : gp 0 = 0 := by
    dsimp [gp]; simp only [add_zero, Real.one_rpow, mul_zero, sub_zero, mul_one]; ring
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv_g x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hderiv_g x (interior_subset hx)).deriv, ← hgp0]
        exact hgp_mono (mem_Ici.2 le_rfl) (interior_subset hx) (interior_subset hx))
  have hg0 : g 0 = 0 := by
    dsimp [g, f]; simp only [add_zero, Real.one_rpow, mul_zero, sub_zero, zero_pow two_ne_zero]; ring
  have hgu : 0 ≤ g u := by rw [← hg0]; exact hg_mono (mem_Ici.2 le_rfl) hu.le hu.le
  have hpow_mul : (1 + u) ^ (q - 2) * f u = Qq n (shifted q) (shifted1 q) (shifted2 q) u / n := by
    have hQ_eq : Qq n (shifted q) (shifted1 q) (shifted2 q) u / n =
        Aq (shifted2 q) u - ((n : ℝ) - 1) / n * Rq (shifted q) (shifted1 q) u := by
      simp only [Qq]; field_simp [hd.ne']
    rw [hQ_eq, Aq_shifted, Rq_shifted]
    dsimp [f, shA, shR]
    obtain ⟨hp1, hp2⟩ := shifted_power_relations q u (by linarith)
    have h1 : (1 + u) ^ (q - 2) * (1 + u) ^ 2 = (1 + u) ^ q := hp2.symm
    have h2 : (1 + u) ^ (q - 2) * (1 + u) ^ (2 - q) = 1 := by
      rw [← Real.rpow_add h1u]; norm_num
    have h3 : (1 + u) ^ (q - 2) * (1 + u) = (1 + u) ^ (q - 1) := hp1.symm
    have hexp : (1 + u) ^ (q - 2) *
        (q * (1 - q) * u ^ 2 - ((n : ℝ) - 1) / n * ((1 + u) ^ 2 - (1 + u) ^ (2 - q) - q * u * (1 + u)))
      = q * (1 - q) * u ^ 2 * (1 + u) ^ (q - 2) - ((n : ℝ) - 1) / n *
          ((1 + u) ^ (q - 2) * (1 + u) ^ 2 - (1 + u) ^ (q - 2) * (1 + u) ^ (2 - q)
            - q * u * ((1 + u) ^ (q - 2) * (1 + u))) := by ring
    rw [hexp, h1, h2, h3]
  have hpow_pos : 0 < (1 + u) ^ (q - 2) := Real.rpow_pos_of_pos h1u (q - 2)
  have hmul : 0 ≤ (1 + u) ^ (q - 2) * g u := mul_nonneg hpow_pos.le hgu
  have hrew : (1 + u) ^ (q - 2) * g u =
      Qq n (shifted q) (shifted1 q) (shifted2 q) u / n - c * u ^ 2 * (1 + u) ^ (q - 2) := by
    dsimp [g]; rw [mul_sub, hpow_mul]; ring
  linarith

/-- Corollary 4.1(2b) directly on canonical `EVIPaper.Sec4.shifted` and canonical
`EVIPaper.Sec2.LMSCondition`: given any admissible Lebesgue constant `λ₀`, under `|∇V| ≤ L`
and `D²V ≥ -K_- I_d`, `shifted q` satisfies `Mform n (λ₀ - μ) ≥ 0` at every `u > 0`. -/
theorem shifted_weighted_convex {n : ℕ} (hn : n ≠ 0) {q lam0 u alpha kappa L Kminus : ℝ}
    (hq0 : ((n : ℝ) - 1) / n < q) (hq1 : q < 1) (hu : 0 < u)
    (hL : 0 ≤ L) (hKm : 0 ≤ Kminus) (halpha : alpha ^ 2 ≤ L ^ 2) (hkappa : -Kminus ≤ kappa)
    (hLMS : LMSCondition n lam0 (shifted q)) :
    let piE := 1 - q
    let sigE := 2 * (1 - q) / (q - ((n : ℝ) - 1) / n)
    let tauE := sigE * (q * (1 - q) + |lam0| / 4)
    let mu := Kminus * piE
      + max (2 * L ^ 2 * sigE / (n : ℝ) ^ 2) (2 * Real.sqrt 2 * L * Real.sqrt tauE / (n : ℝ))
    ∀ x1 x2 s : ℝ, 0 ≤ Mform n (lam0 - mu) (shifted q) (shifted1 q) (shifted2 q) u alpha kappa x1 x2 s := by
  intro piE sigE tauE mu
  have hd : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h1u : 0 < 1 + u := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hq_pos : 0 < q := by
    have : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (by linarith) hd.le
    linarith
  have hqd : 0 < q - ((n : ℝ) - 1) / n := by linarith
  have hBd0 : ∀ x1 x2 : ℝ, 0 ≤ Bform n lam0 (shifted q) (shifted1 q) (shifted2 q) u x1 x2 := by
    rw [Bform_nonneg_iff hn]
    exact ((ex_reduced_iff hn
      (fun c hc => hasDerivAt_shifted q c (by linarith))
      (fun c hc => hasDerivAt_shifted1 q c (by linarith))).1 hLMS).2 u hu
  have hB11_lb := shifted_B11_pos hn hq0 hq1 hu
  have hQ_pos : 0 < Qq n (shifted q) (shifted1 q) (shifted2 q) u := by
    have hpos : 0 < (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2 * (1 + u) ^ (q - 2) := by positivity
    have h1 : 0 < Qq n (shifted q) (shifted1 q) (shifted2 q) u / n := lt_of_lt_of_le hpos hB11_lb
    have := mul_pos h1 hd
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  have hR_nn : 0 ≤ Rq (shifted q) (shifted1 q) u := by
    rw [Rq_shifted]; exact (shR_pos hq_pos hq1 hu).le
  have hR_ub1 : Rq (shifted q) (shifted1 q) u ≤ (1 - q) * u * (1 + u) ^ (q - 1) := by
    rw [Rq_shifted]; dsimp [shR]
    obtain ⟨hp1, _⟩ := shifted_power_relations q u (by linarith)
    have hpow : (1 + u) ^ q = (1 + u) * (1 + u) ^ (q - 1) := by
      conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [Real.rpow_add h1u, Real.rpow_one]
    have hle1 : (1 + u) ^ (q - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hR_ub2 : Rq (shifted q) (shifted1 q) u ≤ q * (1 - q) * u ^ 2 / 2 := by
    let h : ℝ → ℝ := fun x => q * (1 - q) * x ^ 2 / 2 - shR q x
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt h (q * (1 - q) * x * (1 - (1 + x) ^ (q - 2))) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [mem_Ici.1 hx]
      have ha : HasDerivAt (fun t : ℝ => (1 + t) ^ q) (q * (1 + x) ^ (q - 1)) x := by
        simpa using ((hasDerivAt_id' x).const_add 1).rpow_const (p := q) (Or.inl h1x.ne')
      have hb : HasDerivAt (fun t : ℝ => (1 + t) ^ (q - 1)) ((q - 1) * (1 + x) ^ (q - 2)) x := by
        have h' := ((hasDerivAt_id' x).const_add 1).rpow_const (p := q - 1) (Or.inl h1x.ne')
        rw [show (q - 1 - 1 : ℝ) = q - 2 by ring] at h'
        simpa using h'
      have hsq : HasDerivAt (fun t : ℝ => q * (1 - q) * t ^ 2 / 2) (q * (1 - q) * x) x := by
        convert ((hasDerivAt_pow 2 x).const_mul (q * (1 - q))).div_const 2 using 1; ring
      have hshR : HasDerivAt (shR q) (q * (1 - q) * x * (1 + x) ^ (q - 2)) x := by
        convert (ha.sub_const 1).fun_sub (((hasDerivAt_id' x).const_mul q).fun_mul hb) using 1
        · ext t; simp only [shR]
        · ring
      convert hsq.fun_sub hshR using 1; ring
    have hmono : MonotoneOn h (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hderiv x (interior_subset hx)).deriv]
          have hx0 : 0 ≤ x := interior_subset hx
          have hle1 : (1 + x) ^ (q - 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have : 0 ≤ 1 - (1 + x) ^ (q - 2) := by linarith
          positivity)
    have hh0 : h 0 = 0 := by simp [h, shR]
    have hhu : 0 ≤ h u := by rw [← hh0]; exact hmono (mem_Ici.2 le_rfl) hu.le hu.le
    rw [Rq_shifted]; dsimp [h] at hhu; linarith
  have hpi : Rq (shifted q) (shifted1 q) u ≤ piE * u := by
    have hle1 : (1 + u) ^ (q - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ (1 - q) * u := by positivity
    dsimp [piE]; nlinarith
  have hsig : Rq (shifted q) (shifted1 q) u ^ 2 ≤
      sigE * u * (Qq n (shifted q) (shifted1 q) (shifted2 q) u / n) := by
    have hsig_cancel : sigE * (q - ((n : ℝ) - 1) / n) = 2 * (1 - q) := div_mul_cancel₀ _ hqd.ne'
    rcases le_total u 1 with hu1 | hu1
    · have hpow_lb : (1 / 4 : ℝ) ≤ (1 + u) ^ (q - 2) := by
        have hstep1 : (2 : ℝ) ^ (q - 2) ≤ (1 + u) ^ (q - 2) :=
          Real.rpow_le_rpow_of_nonpos h1u (by linarith) (by linarith)
        have hstep2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (q - 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]; norm_num
        rw [h2m2] at hstep2
        linarith
      have hR2 : Rq (shifted q) (shifted1 q) u ^ 2 ≤ (q ^ 2 * (1 - q) ^ 2 / 4) * u ^ 4 := by
        have hsq := mul_self_le_mul_self hR_nn hR_ub2
        rw [← sq] at hsq
        have hrew : (q * (1 - q) * u ^ 2 / 2) * (q * (1 - q) * u ^ 2 / 2) =
            (q ^ 2 * (1 - q) ^ 2 / 4) * u ^ 4 := by ring
        linarith
      have hq2_le : q ^ 2 * u ≤ 2 := by nlinarith
      have hB_lb2 : (1 / 4) * (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2 ≤
          Qq n (shifted q) (shifted1 q) (shifted2 q) u / n := by
        have hmul := mul_le_mul_of_nonneg_left hpow_lb
          (by positivity : 0 ≤ (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2)
        linarith
      have hsig_B : (1 / 2) * (1 - q) ^ 2 * u ^ 3 ≤
          sigE * u * (Qq n (shifted q) (shifted1 q) (shifted2 q) u / n) := by
        have h1 : sigE * u * ((1 / 4) * (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2) =
            (1 / 2) * (1 - q) ^ 2 * u ^ 3 := by
          calc sigE * u * ((1 / 4) * (1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2)
              = (sigE * (q - ((n : ℝ) - 1) / n)) * ((1 / 4) * (1 - q) * u ^ 3) := by ring
            _ = (2 * (1 - q)) * ((1 / 4) * (1 - q) * u ^ 3) := by rw [hsig_cancel]
            _ = (1 / 2) * (1 - q) ^ 2 * u ^ 3 := by ring
        have hmul := mul_le_mul_of_nonneg_left hB_lb2 (by positivity : 0 ≤ sigE * u)
        linarith
      have hcmp : (q ^ 2 * (1 - q) ^ 2 / 4) * u ^ 4 ≤ (1 / 2) * (1 - q) ^ 2 * u ^ 3 := by
        have hid : (1 / 2) * (1 - q) ^ 2 * u ^ 3 - (q ^ 2 * (1 - q) ^ 2 / 4) * u ^ 4 =
            ((1 - q) ^ 2 * u ^ 3 / 4) * (2 - q ^ 2 * u) := by ring
        have hnn : 0 ≤ ((1 - q) ^ 2 * u ^ 3 / 4) * (2 - q ^ 2 * u) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    · have hR2 : Rq (shifted q) (shifted1 q) u ^ 2 ≤ (1 - q) ^ 2 * u ^ 2 * (1 + u) ^ (2 * q - 2) := by
        have hsq := mul_self_le_mul_self hR_nn hR_ub1
        rw [← sq] at hsq
        have hpow : (1 + u) ^ (q - 1) * (1 + u) ^ (q - 1) = (1 + u) ^ (2 * q - 2) := by
          rw [← Real.rpow_add h1u]; congr 1; ring
        have hrew : ((1 - q) * u * (1 + u) ^ (q - 1)) * ((1 - q) * u * (1 + u) ^ (q - 1)) =
            (1 - q) ^ 2 * u ^ 2 * ((1 + u) ^ (q - 1) * (1 + u) ^ (q - 1)) := by ring
        rwa [hrew, hpow] at hsq
      have h1uq : (1 + u) ^ q ≤ 2 * u := by
        have h1 : (1 + u) ^ q ≤ (1 + u) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hq1.le
        rw [Real.rpow_one] at h1; linarith
      have hpow_split : (1 + u) ^ (2 * q - 2) = (1 + u) ^ q * (1 + u) ^ (q - 2) := by
        rw [← Real.rpow_add h1u]; congr 1; ring
      have hsig_B : 2 * (1 - q) ^ 2 * u ^ 3 * (1 + u) ^ (q - 2) ≤
          sigE * u * (Qq n (shifted q) (shifted1 q) (shifted2 q) u / n) := by
        have h1 : sigE * u * ((1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2 * (1 + u) ^ (q - 2)) =
            2 * (1 - q) ^ 2 * u ^ 3 * (1 + u) ^ (q - 2) := by
          calc sigE * u * ((1 - q) * (q - ((n : ℝ) - 1) / n) * u ^ 2 * (1 + u) ^ (q - 2))
              = (sigE * (q - ((n : ℝ) - 1) / n)) * ((1 - q) * u ^ 3 * (1 + u) ^ (q - 2)) := by ring
            _ = (2 * (1 - q)) * ((1 - q) * u ^ 3 * (1 + u) ^ (q - 2)) := by rw [hsig_cancel]
            _ = 2 * (1 - q) ^ 2 * u ^ 3 * (1 + u) ^ (q - 2) := by ring
        have hmul := mul_le_mul_of_nonneg_left hB11_lb (by positivity : 0 ≤ sigE * u)
        linarith
      have hstep : (1 - q) ^ 2 * u ^ 2 * (1 + u) ^ (2 * q - 2) ≤
          2 * (1 - q) ^ 2 * u ^ 3 * (1 + u) ^ (q - 2) := by
        rw [hpow_split]
        have hmul := mul_le_mul_of_nonneg_left h1uq
          (by positivity : 0 ≤ (1 - q) ^ 2 * u ^ 2 * (1 + u) ^ (q - 2))
        linarith
      linarith
  have hT_nn : 0 ≤ Tq lam0 (shifted1 q) (shifted2 q) u := ((Bform_nonneg_iff hn).1 hBd0).2.2
  have hT_ub : Tq lam0 (shifted1 q) (shifted2 q) u ≤ (q * (1 - q) + |lam0| / 4) * u := by
    simp only [Tq, Aq_shifted]
    have he1_np : u * shifted1 q u ≤ 0 := by
      simp only [shifted1]
      have : 0 < q * u * (1 + u) ^ (q - 1) := by positivity
      linarith
    have he2_ub : shA q u ≤ q * (1 - q) * u := by
      dsimp [shA]
      have hpow : (1 + u) ^ (q - 2) = (1 + u) ^ (q - 1) / (1 + u) := by
        rw [show q - 2 = (q - 1) - 1 by ring, Real.rpow_sub h1u, Real.rpow_one]
      have hpow_le : (1 + u) ^ (q - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hdiv : u / (1 + u) ≤ 1 := (div_le_one h1u).2 (by linarith)
      have hcalc : q * (1 - q) * u ^ 2 * (1 + u) ^ (q - 2) =
          q * (1 - q) * u * (u / (1 + u)) * (1 + u) ^ (q - 1) := by
        rw [hpow]; field_simp [h1u.ne']
      rw [hcalc]
      have hnn : 0 ≤ q * (1 - q) * u := by positivity
      have h1 : q * (1 - q) * u * (u / (1 + u)) ≤ q * (1 - q) * u := by nlinarith
      have h2 : 0 ≤ (1 + u) ^ (q - 1) := by positivity
      nlinarith
    have hlam_abs : -lam0 ≤ |lam0| := neg_le_abs lam0
    nlinarith
  have htau : Rq (shifted q) (shifted1 q) u ^ 2 * Tq lam0 (shifted1 q) (shifted2 q) u ≤
      tauE * u ^ 2 * (Qq n (shifted q) (shifted1 q) (shifted2 q) u / n) := by
    have hmul := mul_le_mul hsig hT_ub hT_nn (by positivity)
    dsimp [tauE]; linarith
  exact lipschitz_V_gradient_penalty hn hu hL hKm halpha hkappa hR_nn hQ_pos hBd0
    hpi hsig htau h1q.le (by positivity) (by positivity)

/-! ### Counterexample of `codex` (`E(u) = u(1 - (1+u)^(-1/2))`, `V = x₁`) -/

/-- `codex`'s density `E(u) = u (1 - (1 + u)^(-1/2))` showing that bounded slopes
`0 ≤ E' < 1` + `LMS_0^(2)` + Lipschitz convex `V(x) = x₁` do NOT yield any weighted HK
semiconvexity constant when the ratios (4.4) fail (`σ_E = ∞`). -/
def codexE (u : ℝ) : ℝ := u * (1 - (1 + u) ^ (-(1 / 2 : ℝ)))

/-- First derivative `E'(u) = 1 - (2 + u) / (2 (1 + u)^(3/2))`. -/
def codexE1 (u : ℝ) : ℝ := 1 - (2 + u) / (2 * (1 + u) * Real.sqrt (1 + u))

/-- Second derivative `E''(u) = (4 + u) / (4 (1 + u)^(5/2))`. -/
def codexE2 (u : ℝ) : ℝ := (4 + u) / (4 * (1 + u) ^ 2 * Real.sqrt (1 + u))

theorem hasDerivAt_codexE {u : ℝ} (hu : 0 < u) :
    HasDerivAt codexE (codexE1 u) u := by
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq2 : Real.sqrt (1 + u) * Real.sqrt (1 + u) = 1 + u := Real.mul_self_sqrt h1u.le
  have hrp : HasDerivAt (fun x : ℝ => (1 + x) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * (1 + u) ^ (-(3 / 2 : ℝ))) u := by
    have h := ((hasDerivAt_id' u).const_add 1).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1u.ne')
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num] at h
    simpa using h
  have hpow12 : (1 + u) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + u) := by
    rw [Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow, one_div]
  have hpow32 : (1 + u) ^ (-(3 / 2 : ℝ)) = 1 / ((1 + u) * Real.sqrt (1 + u)) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num,
      Real.rpow_add h1u, Real.rpow_neg_one, hpow12]
    field_simp [h1u.ne', hsq.ne']
  refine ((hasDerivAt_id' u).fun_mul (hrp.const_sub 1)).congr_deriv ?_
  simp only [codexE1, hpow12, hpow32]
  field_simp [h1u.ne', hsq.ne']
  nlinarith [hsq2]

theorem hasDerivAt_codexE1 {u : ℝ} (hu : 0 < u) :
    HasDerivAt codexE1 (codexE2 u) u := by
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq2 : Real.sqrt (1 + u) * Real.sqrt (1 + u) = 1 + u := Real.mul_self_sqrt h1u.le
  have hnum : HasDerivAt (fun x : ℝ => 2 + x) 1 u := by simpa using (hasDerivAt_id' u).const_add 2
  have hsqrt_d : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + u))) u := by
    simpa using ((hasDerivAt_id' u).const_add 1).sqrt h1u.ne'
  have hden : HasDerivAt (fun x : ℝ => 2 * (1 + x) * Real.sqrt (1 + x))
      (3 * Real.sqrt (1 + u)) u := by
    have hlin : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 u := by
      simpa using ((hasDerivAt_id' u).const_add 1).const_mul 2
    refine (hlin.fun_mul hsqrt_d).congr_deriv ?_
    field_simp [hsq.ne']
    nlinarith [hsq2]
  have hden_ne : 2 * (1 + u) * Real.sqrt (1 + u) ≠ 0 := by positivity
  refine ((hnum.fun_div hden hden_ne).const_sub 1).congr_deriv ?_
  simp only [codexE2]
  field_simp [h1u.ne', hsq.ne']
  nlinarith [hsq2]

/-- Bounded slopes `0 < codexE1 u < 1` for every `u > 0`. -/
theorem codexE1_bounds {u : ℝ} (hu : 0 < u) :
    0 < codexE1 u ∧ codexE1 u < 1 := by
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq2 : Real.sqrt (1 + u) * Real.sqrt (1 + u) = 1 + u := Real.mul_self_sqrt h1u.le
  unfold codexE1
  constructor
  · rw [sub_pos, div_lt_one (by positivity)]
    have hlt : (2 + u) ^ 2 < (2 * (1 + u) * Real.sqrt (1 + u)) ^ 2 := by
      have hid : (2 * (1 + u) * Real.sqrt (1 + u)) ^ 2 = 4 * (1 + u) ^ 3 := by
        have : (2 * (1 + u) * Real.sqrt (1 + u)) ^ 2 =
            4 * (1 + u) ^ 2 * (Real.sqrt (1 + u) * Real.sqrt (1 + u)) := by ring
        rw [this, hsq2]; ring
      rw [hid]
      nlinarith [sq_pos_of_pos hu]
    nlinarith [sq_nonneg (2 * (1 + u) * Real.sqrt (1 + u) - (2 + u))]
  · have : 0 < (2 + u) / (2 * (1 + u) * Real.sqrt (1 + u)) := by positivity
    linarith

/-- Closed forms of `Rq` and `Qq / 2` for `codexE` in `d = 2`:
`R = u² / (2 (1 + u)^(3/2))`, `B11 = Qq/2 = 3 R / (2 (1 + u)) > 0`, and
`R² / (u B11) = u / (3 √(1 + u))` (unbounded as `u → ∞`). -/
theorem codexE_Rq_Qq_ratio {u : ℝ} (hu : 0 < u) :
    Rq codexE codexE1 u = u ^ 2 / (2 * (1 + u) * Real.sqrt (1 + u)) ∧
    Qq 2 codexE codexE1 codexE2 u / 2 =
      3 * Rq codexE codexE1 u / (2 * (1 + u)) ∧
    Rq codexE codexE1 u ^ 2 / (u * (Qq 2 codexE codexE1 codexE2 u / 2)) =
      u / (3 * Real.sqrt (1 + u)) := by
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq2 : Real.sqrt (1 + u) * Real.sqrt (1 + u) = 1 + u := Real.mul_self_sqrt h1u.le
  have hpow12 : (1 + u) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + u) := by
    rw [Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow, one_div]
  have hR : Rq codexE codexE1 u = u ^ 2 / (2 * (1 + u) * Real.sqrt (1 + u)) := by
    simp only [Rq, codexE, codexE1, hpow12]
    field_simp [h1u.ne', hsq.ne']
    nlinarith [hsq2]
  have hQ : Qq 2 codexE codexE1 codexE2 u / 2 =
      3 * u ^ 2 / (4 * (1 + u) ^ 2 * Real.sqrt (1 + u)) := by
    simp only [Qq, Aq, codexE2, Nat.cast_ofNat, hR]
    field_simp [h1u.ne', hsq.ne']
    ring
  refine ⟨hR, ?_, ?_⟩
  · rw [hQ, hR]; field_simp [h1u.ne', hsq.ne']; ring
  · rw [hQ, hR]; field_simp [hu.ne', h1u.ne', hsq.ne']; ring

/-- `codexE` satisfies canonical unweighted `EVIPaper.Sec2.LMSCondition 2 0`. -/
theorem codex_counterexample_lms : LMSCondition 2 0 codexE := by
  refine ex_reduced_sufficient (by decide : (2 : ℕ) ≠ 0)
    (fun u hu => hasDerivAt_codexE hu) (fun u hu => hasDerivAt_codexE1 hu) ?_ ?_
  · intro u hu
    obtain ⟨hR, _, _⟩ := codexE_Rq_Qq_ratio hu
    rw [Nat.cast_ofNat, hR]; positivity
  · intro u hu
    rw [← Bform_nonneg_iff (by decide : (2 : ℕ) ≠ 0)]
    obtain ⟨hR, hQ, _⟩ := codexE_Rq_Qq_ratio hu
    have hE1pos := (codexE1_bounds hu).1
    have h1u : 0 < 1 + u := by linarith
    have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
    have hRpos : 0 < Rq codexE codexE1 u := by rw [hR]; positivity
    have hB11_eq : Aq codexE2 u - ((2 : ℕ) - 1) / (2 : ℕ) * Rq codexE codexE1 u =
        Qq 2 codexE codexE1 codexE2 u / 2 := by
      simp only [Qq, Nat.cast_ofNat]; ring
    have hB12_eq : Aq codexE2 u - Rq codexE codexE1 u / 2 =
        Qq 2 codexE codexE1 codexE2 u / 2 := by
      simp only [Qq, Nat.cast_ofNat]; ring
    have hB11_pos : 0 < Qq 2 codexE codexE1 codexE2 u / 2 := by rw [hQ]; positivity
    have hB22_ge : Qq 2 codexE codexE1 codexE2 u / 2 ≤ Tq 0 codexE1 codexE2 u := by
      have hid : Tq 0 codexE1 codexE2 u - Qq 2 codexE codexE1 codexE2 u / 2 =
          (u * codexE1 u + Rq codexE codexE1 u) / 2 := by
        simp only [Tq, Qq, Nat.cast_ofNat]; ring
      linarith [mul_pos hu hE1pos]
    intro x y
    unfold Bform
    rw [hB11_eq, hB12_eq]
    refine quad_nonneg hB11_pos.le (by linarith) ?_ x y
    nlinarith

/-- For `codexE` in `d = 2` along `α = 1, κ = 0`, the scaled `(1, 3)` principal minor
`[B11 (D_λ + R/2) - (R/2)²] / u` tends to `-1/16` as `u → ∞`, for EVERY `λ ∈ ℝ`. -/
theorem codex_counterexample_minor_tendsto (lam : ℝ) :
    Tendsto (fun u : ℝ =>
      ((Qq 2 codexE codexE1 codexE2 u / 2) * (Dlam codexE codexE1 lam u + Rq codexE codexE1 u / 2)
        - (Rq codexE codexE1 u / 2) ^ 2) / u)
      atTop (𝓝 (-(1 / 16 : ℝ))) := by
  have hsqrt_top : Tendsto (fun u : ℝ => Real.sqrt (1 + u)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hw_inv : Tendsto (fun u : ℝ => (Real.sqrt (1 + u))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hsqrt_top
  -- Express as rational function of `z = (√(1+u))⁻¹ → 0`:
  -- `B11 * (D_λ + R/2) / u = (3/4) z (1 - z²) [(1 - z²)(2 - λ + z - 3 z³) + (1 - z²)² z / 4]` → `0`,
  -- while `(R/2)² / u = (1/16) (1 - z²)³` → `1/16`.
  have hmain : Tendsto (fun z : ℝ =>
      (3 / 4) * z * (1 - z ^ 2) *
          ((1 - z ^ 2) * (2 - lam + z - 3 * z ^ 3) + (1 - z ^ 2) ^ 2 * z / 4)
        - (1 / 16) * (1 - z ^ 2) ^ 3)
      (𝓝 (0 : ℝ)) (𝓝 (-(1 / 16 : ℝ))) := by
    have hcont : Continuous (fun z : ℝ =>
      (3 / 4) * z * (1 - z ^ 2) *
          ((1 - z ^ 2) * (2 - lam + z - 3 * z ^ 3) + (1 - z ^ 2) ^ 2 * z / 4)
        - (1 / 16) * (1 - z ^ 2) ^ 3) := by fun_prop
    simpa using hcont.tendsto 0
  refine (hmain.comp hw_inv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq2 : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt h1u.le
  have hpow12 : (1 + u) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + u) := by
    rw [Real.rpow_neg h1u.le, ← Real.sqrt_eq_rpow, one_div]
  obtain ⟨hR, hQ, _⟩ := codexE_Rq_Qq_ratio hu
  dsimp only [Function.comp_apply]
  rw [hQ, hR]
  simp only [Dlam, codexE, codexE1, hpow12]
  set w : ℝ := Real.sqrt (1 + u)
  have hu_eq : u = w ^ 2 - 1 := by linarith [hsq2]
  have h1u_eq : 1 + u = w ^ 2 := hsq2.symm
  have hw2_ne : w ^ 2 - 1 ≠ 0 := by linarith [hu, hu_eq]
  rw [h1u_eq, hu_eq]
  field_simp [hsq.ne', hw2_ne]
  ring

/-- Counterexample of `codex`: despite `0 < codexE1 < 1` and canonical
`LMSCondition 2 0 codexE`, along `α = 1, κ = 0` (`V(x) = x₁`), `Mform 2` fails to be PSD
for EVERY `λ ∈ ℝ`. -/
theorem codex_counterexample_fails_weighted (lam : ℝ) :
    ∃ u : ℝ, 0 < u ∧ ∃ x1 x2 s : ℝ,
      Mform 2 lam codexE codexE1 codexE2 u 1 0 x1 x2 s < 0 := by
  have hlim := codex_counterexample_minor_tendsto lam
  have hev : ∀ᶠ u : ℝ in atTop,
      ((Qq 2 codexE codexE1 codexE2 u / 2) * (Dlam codexE codexE1 lam u + Rq codexE codexE1 u / 2)
        - (Rq codexE codexE1 u / 2) ^ 2) / u < 0 :=
    hlim.eventually (Iio_mem_nhds (by norm_num : -(1 / 16 : ℝ) < 0))
  obtain ⟨u, hneg_div, hu⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
  have hneg : (Qq 2 codexE codexE1 codexE2 u / 2)
      * (Dlam codexE codexE1 lam u + Rq codexE codexE1 u / 2)
      - (Rq codexE codexE1 u / 2) ^ 2 < 0 := by
    have := mul_neg_of_neg_of_pos hneg_div hu
    rwa [div_mul_cancel₀ _ hu.ne'] at this
  obtain ⟨hR, hQ, _⟩ := codexE_Rq_Qq_ratio hu
  have h1u : 0 < 1 + u := by linarith
  have hsq : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hB11_pos : 0 < Qq 2 codexE codexE1 codexE2 u / 2 := by rw [hQ, hR]; positivity
  set b11 := Qq 2 codexE codexE1 codexE2 u / 2
  set m13 := Rq codexE codexE1 u / 2
  set m33 := Dlam codexE codexE1 lam u + Rq codexE codexE1 u / 2
  refine ⟨u, hu, -m13, 0, b11, ?_⟩
  have hval : Mform 2 lam codexE codexE1 codexE2 u 1 0 (-m13) 0 b11 =
      b11 * (b11 * m33 - m13 ^ 2) := by
    have hB11_eq : Aq codexE2 u - ((2 : ℝ) - 1) / (2 : ℝ) * Rq codexE codexE1 u = b11 := by
      simp only [b11, Qq, Nat.cast_ofNat]; ring
    simp only [Mform, Bform, Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero, add_zero, mul_one,
      one_pow, zero_add]
    rw [hB11_eq]
    dsimp only [m13, m33]
    ring
  rw [hval]
  exact mul_neg_of_pos_of_neg hB11_pos hneg

/-! ### Inline axiom audits -/


end EVIPaper.Sec4.WeightedCriterion
