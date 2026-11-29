module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Kernel
public import EVIPaper.Sec4.OneFunction

/-!
# Section 4.1–4.2: the converse halves of `ex:reduced`, `ex:Cd`, `ex:d2`

Paper: `sec-examples.tex`, Proposition `ex:reduced` ("only if" directions and the last
assertion), Proposition `ex:Cd` and Theorem `ex:d2` ("only if" directions).

`Sec4/Reduced.lean` proves that the inequalities imply the LMS condition.  Here:

* `second_deriv_nonneg_of_convexOn`, `deriv_nonpos_of_antitoneOn` — a convex function has a
  nonnegative second derivative, an antitone one a nonpositive derivative (on open sets);
* `lW_nonneg_of_convexOn` — if `N_{λ,E}` is convex on `(0,∞)²`, its second derivative along
  every line through every point of the quadrant is `≥ 0`;
  `hessForm_nonneg_of_convexOn` — every triple `(u, ξ₁, ξ₂)` is attained by a point and a
  direction, so the form `ex:eq-hess` is nonnegative for every `u > 0`;
* `quad_nonneg_iff`, `Bform_nonneg_iff`, `hessForm_nonneg_iff` — `B_λ(u) ≥ 0` is equivalent
  to the three inequalities `ex:eq-three`;
* `Rq_nonneg_of_antitoneOn` — part (a), "only if";
* **`ex_reduced_a_iff`, `ex_reduced_b_iff`, `ex_reduced_b_iff_three`, `ex_reduced_iff`** —
  the equivalences of Proposition `ex:reduced` for the Sec2 `LMSCondition`;
* `Rq_nonneg_of_convexOn`, `ex_reduced_iff_of_convex` — the last assertion (for a convex
  density with `E(0) = 0` the condition is equivalent to `ex:eq-three`);
* `tr_F2` — the Hessian identity `ex:eq-hess` of Proposition `ex:reduced`, used in
  the negative-direction test of Appendix D, Step 2. Along a line through `(ρ₀, γ₀)` the
  second derivative of `N` is `4m` times the form of `B_λ(u)`. Reference checked by codex;
* `ex_reduced_linear` — the remark after the proposition (`E(c) = c`: the third condition
  cannot be omitted); `hessForm_zero_one` — the statement about points with `Q = 0`;
* `ex_Cd_necessary`, `ex_Cd_iff`, `ex_d2_necessary`, `ex_d2_iff`, and, in the paper's
  formulation with `G(s) = E(s²)/s`, `ex_d2_iff_density`.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set
open EVIPaper.Sec2

/-! ### Scalar lemmas -/

/-- A function that is monotone on an open set has a nonnegative derivative at its points. -/
theorem deriv_nonneg_of_monotoneOn {g : ℝ → ℝ} {s : Set ℝ} {x g' : ℝ} (hs : IsOpen s)
    (hx : x ∈ s) (hg : MonotoneOn g s) (hd : HasDerivAt g g' x) : 0 ≤ g' := by
  have h := hg.derivWithin_nonneg (x := x)
  rwa [hd.hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hx)] at h

/-- A function that is antitone on an open set has a nonpositive derivative at its points. -/
theorem deriv_nonpos_of_antitoneOn {g : ℝ → ℝ} {s : Set ℝ} {x g' : ℝ} (hs : IsOpen s)
    (hx : x ∈ s) (hg : AntitoneOn g s) (hd : HasDerivAt g g' x) : g' ≤ 0 := by
  have h := hg.derivWithin_nonpos (x := x)
  rwa [hd.hasDerivWithinAt.derivWithin (hs.uniqueDiffWithinAt hx)] at h

/-- **Convex and twice differentiable ⇒ second derivative `≥ 0`.**  `f` is convex on an open
set `s`, differentiable on `s` with derivative `f1`, and `f1` has the derivative `w` at a
point of `s`. -/
theorem second_deriv_nonneg_of_convexOn {f f1 : ℝ → ℝ} {s : Set ℝ} {x w : ℝ} (hs : IsOpen s)
    (hx : x ∈ s) (hconv : ConvexOn ℝ s f) (hf : ∀ t ∈ s, HasDerivAt f (f1 t) t)
    (hf1 : HasDerivAt f1 w x) : 0 ≤ w := by
  have hmono : MonotoneOn f1 s :=
    (hconv.monotoneOn_deriv (fun t ht => (hf t ht).differentiableAt)).congr
      (fun t ht => (hf t ht).deriv)
  exact deriv_nonneg_of_monotoneOn hs hx hmono hf1

/-- A twice differentiable function on `(0,∞)` is convex there iff its second derivative is
nonnegative. -/
theorem convexOn_Ioi_iff_second_deriv_nonneg {f f1 f2 : ℝ → ℝ}
    (hf : ∀ s : ℝ, 0 < s → HasDerivAt f (f1 s) s)
    (hf1 : ∀ s : ℝ, 0 < s → HasDerivAt f1 (f2 s) s) :
    ConvexOn ℝ (Ioi 0) f ↔ ∀ s : ℝ, 0 < s → 0 ≤ f2 s := by
  constructor
  · intro h s hs
    exact second_deriv_nonneg_of_convexOn isOpen_Ioi (show s ∈ Ioi (0 : ℝ) from hs) h
      (fun t ht => hf t ht) (hf1 s hs)
  · intro h
    have hint : interior (Ioi (0 : ℝ)) = Ioi 0 := interior_Ioi
    have hmono : MonotoneOn f1 (Ioi 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun t ht => (hf1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf1 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
      rw [(hf1 t ht').deriv]
      exact h t ht'
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [hint] at ht
      exact (hf t ht).differentiableAt.differentiableWithinAt
    · rw [hint]
      exact hmono.congr (fun t ht => ((hf t ht).deriv).symm)

/-- A real binary quadratic form is nonnegative iff its diagonal entries and its determinant
are nonnegative. -/
theorem quad_nonneg_iff {α β τ : ℝ} :
    (∀ x y : ℝ, 0 ≤ α * x ^ 2 + 2 * β * x * y + τ * y ^ 2) ↔
      0 ≤ α ∧ 0 ≤ τ ∧ 0 ≤ α * τ - β ^ 2 := by
  constructor
  · intro h
    have hα : 0 ≤ α := by
      have := h 1 0
      simpa using this
    have hτ : 0 ≤ τ := by
      have := h 0 1
      simpa using this
    refine ⟨hα, hτ, ?_⟩
    rcases hα.eq_or_lt with h0 | hpos
    · have hβ : β = 0 := by
        by_contra hβ
        have h1 := h (-(τ + 1) / (2 * β)) 1
        have e : α * (-(τ + 1) / (2 * β)) ^ 2 + 2 * β * (-(τ + 1) / (2 * β)) * 1 + τ * 1 ^ 2
            = -1 := by
          rw [← h0]
          field_simp
          ring
        linarith
      rw [← h0, hβ]
      simp
    · have h1 := h (-β) α
      have e : α * (-β) ^ 2 + 2 * β * (-β) * α + τ * α ^ 2 = α * (α * τ - β ^ 2) := by ring
      rw [e] at h1
      exact nonneg_of_mul_nonneg_right h1 hpos
  · rintro ⟨hα, hτ, hdet⟩ x y
    exact quad_nonneg hα hτ hdet x y

section Algebra

variable {d : ℕ} {lam : ℝ} {E E1 E2 : ℝ → ℝ} {u : ℝ}

/-- **`B_λ(u) ≥ 0` ⇔ the three inequalities `ex:eq-three`.** -/
theorem Bform_nonneg_iff (hd : d ≠ 0) :
    (∀ x y : ℝ, 0 ≤ Bform d lam E E1 E2 u x y) ↔
      0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hα : Aq E2 u - (d - 1) / d * Rq E E1 u = Qq d E E1 E2 u / d := by
    simp only [Qq]
    field_simp
  constructor
  · intro h
    have h' : ∀ x y : ℝ, 0 ≤ (Aq E2 u - (d - 1) / d * Rq E E1 u) * x ^ 2
        + 2 * (Aq E2 u - Rq E E1 u / 2) * x * y + Tq lam E1 E2 u * y ^ 2 := h
    obtain ⟨h1, h2, h3⟩ := quad_nonneg_iff.1 h'
    rw [det_Bform hd] at h3
    rw [hα] at h1
    refine ⟨?_, ?_, h2⟩
    · have := mul_nonneg h1 hd'.le
      rwa [div_mul_cancel₀ _ hd'.ne'] at this
    · have h4 : (0 : ℝ) < 4 * d := by positivity
      have := mul_nonneg h3 h4.le
      rwa [div_mul_cancel₀ _ h4.ne'] at this
  · rintro ⟨hQ, hF, hT⟩ x y
    exact Bform_nonneg hd hQ hF hT x y

/-- The form `ex:eq-hess` is nonnegative iff the form of `B_λ(u)` is (the substitution
`x = d(ξ₁ - ξ₂)/2`, `y = -ξ₂` is invertible). -/
theorem hessForm_nonneg_iff (hd : d ≠ 0) :
    (∀ X Y : ℝ, 0 ≤ hessForm d lam E E1 E2 u X Y) ↔
      ∀ x y : ℝ, 0 ≤ Bform d lam E E1 E2 u x y := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  constructor
  · intro h x y
    have h1 := h (2 * x / d - y) (-y)
    rw [hessForm_eq_Bform hd] at h1
    have e : (d : ℝ) * (2 * x / d - y - -y) / 2 = x := by
      field_simp
      ring
    rw [e, neg_neg] at h1
    linarith
  · intro h X Y
    rw [hessForm_eq_Bform hd]
    exact mul_nonneg (by norm_num) (h _ _)

/-- "At a point with `Q(u) = 0` and `F_λ(u) ≥ 0` the third inequality is equivalent to
`∂_γ² N ≥ 0`": there the form `ex:eq-hess` at `ξ = (0,1)` equals `4 (A + u(2E' - λ)/4)`. -/
theorem hessForm_zero_one (hd : d ≠ 0) (hQ : Qq d E E1 E2 u = 0)
    (hF : 0 ≤ Fq d lam E E1 E2 u) :
    hessForm d lam E E1 E2 u 0 1 = 4 * Tq lam E1 E2 u := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  have hQ' : (d : ℝ) * Aq E2 u = ((d : ℝ) - 1) * Rq E E1 u := by
    have := hQ
    simp only [Qq] at this
    linarith
  have hF' : 0 ≤ Rq E E1 u * (4 * Aq E2 u - d * Rq E E1 u) := by
    have := hF
    simp only [Fq, hQ, zero_mul, zero_add] at this
    exact this
  have h2 : (d : ℝ) * (Rq E E1 u * (4 * Aq E2 u - d * Rq E E1 u))
      = -(((d : ℝ) - 2) * Rq E E1 u) ^ 2 := by
    linear_combination (4 * Rq E E1 u) * hQ'
  have h3 : 0 ≤ -(((d : ℝ) - 2) * Rq E E1 u) ^ 2 := by
    rw [← h2]
    exact mul_nonneg hd'.le hF'
  have hz : ((d : ℝ) - 2) * Rq E E1 u = 0 := by
    have h4 : (((d : ℝ) - 2) * Rq E E1 u) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 h4
  simp only [hessForm, Tq]
  linear_combination ((d : ℝ) + 4) * hQ' + 2 * hz

end Algebra

/-! ### From convexity of `N` to the form -/

variable {d : ℕ} {lam : ℝ} {E E1 E2 : ℝ → ℝ}

/-- For every `u > 0` there is `γ₀ > 0` with `γ₀^{d+2} = u` (in logarithmic form). -/
theorem exists_gamma (d : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ((d : ℝ) + 2) * Real.log γ0 = Real.log u := by
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  refine ⟨u ^ (1 / ((d : ℝ) + 2)), Real.rpow_pos_of_pos hu _, ?_⟩
  rw [Real.log_rpow hu]
  field_simp

/-- **Convexity of `N` on the quadrant ⇒ nonnegative second derivative along every line.**
The base point `(ρ₀, γ₀)` is any point of `(0,∞)²`, the direction `(a, b)` is arbitrary. -/
theorem lW_nonneg_of_convexOn (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hconv : ConvexOn ℝ positiveQuadrant (Nfun d lam E)) {ρ0 γ0 : ℝ} (hρ : 0 < ρ0)
    (hγ : 0 < γ0) (a b : ℝ) : 0 ≤ lW d lam E E1 E2 ρ0 a γ0 b 0 := by
  have hS : IsOpen ({t : ℝ | 0 < lr ρ0 a t} ∩ {t : ℝ | 0 < lc γ0 b t}) := by
    refine (isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)
    · exact (hasDerivAt_lr (ρ0 := ρ0) (a := a) · |>.continuousAt) |> continuous_iff_continuousAt.2
    · exact (hasDerivAt_lc (γ0 := γ0) (b := b) · |>.continuousAt) |> continuous_iff_continuousAt.2
  have h0 : (0 : ℝ) ∈ {t : ℝ | 0 < lr ρ0 a t} ∩ {t : ℝ | 0 < lc γ0 b t} := by
    refine ⟨?_, ?_⟩
    · show 0 < lr ρ0 a 0
      simpa [lr] using hρ
    · show 0 < lc γ0 b 0
      simpa [lc] using hγ
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hS 0 h0
  have hpos : ∀ t ∈ Metric.ball (0 : ℝ) ε, 0 < lr ρ0 a t ∧ 0 < lc γ0 b t :=
    fun t ht => hsub ht
  have hconvG : ConvexOn ℝ (Metric.ball (0 : ℝ) ε) (lG d lam E ρ0 a γ0 b) := by
    refine ⟨convex_ball 0 ε, ?_⟩
    intro s hs t ht α β hα hβ hαβ
    have hst : α • s + β • t ∈ Metric.ball (0 : ℝ) ε := convex_ball 0 ε hs ht hα hβ hαβ
    obtain ⟨hs1, hs2⟩ := hpos s hs
    obtain ⟨ht1, ht2⟩ := hpos t ht
    obtain ⟨hm1, hm2⟩ := hpos _ hst
    rw [lG_eq_Nfun hs1 hs2, lG_eq_Nfun ht1 ht2, lG_eq_Nfun hm1 hm2]
    have key := hconv.2 (show (lr ρ0 a s, lc γ0 b s) ∈ positiveQuadrant from ⟨hs1, hs2⟩)
      (show (lr ρ0 a t, lc γ0 b t) ∈ positiveQuadrant from ⟨ht1, ht2⟩) hα hβ hαβ
    have e : (lr ρ0 a (α • s + β • t), lc γ0 b (α • s + β • t))
        = α • (lr ρ0 a s, lc γ0 b s) + β • (lr ρ0 a t, lc γ0 b t) := by
      have hα' : α = 1 - β := by linarith
      subst hα'
      ext
      · simp only [lr, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
      · simp only [lc, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        ring
    rw [e]
    exact key
  exact second_deriv_nonneg_of_convexOn Metric.isOpen_ball (Metric.mem_ball_self hε) hconvG
    (fun t ht => hasDerivAt_lG hE1 (hpos t ht).1.ne' (hpos t ht).2.ne')
    (hasDerivAt_lG1 hE1 hE2 (hpos 0 (Metric.mem_ball_self hε)).1.ne'
      (hpos 0 (Metric.mem_ball_self hε)).2.ne')

/-- **Proposition `ex:reduced`(b), necessity.**  If `N_{λ,E}` is convex on `(0,∞)²`, then
the form `ex:eq-hess` is nonnegative for every `u > 0` and every `(ξ₁, ξ₂)`: the triple
`(u, ξ₁, ξ₂)` is attained at the point `(1, u^{1/(d+2)})` in the direction
`(ξ₁, ξ₂ u^{1/(d+2)})`. -/
theorem hessForm_nonneg_of_convexOn (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u)
    (hconv : ConvexOn ℝ positiveQuadrant (Nfun d lam E)) {u : ℝ} (hu : 0 < u) (X Y : ℝ) :
    0 ≤ hessForm d lam E E1 E2 u X Y := by
  obtain ⟨γ0, hγ, hlog⟩ := exists_gamma d hu
  have h := lW_nonneg_of_convexOn hE1 hE2 hconv one_pos hγ X (Y * γ0)
  have hc0 : 0 < lc γ0 (Y * γ0) 0 := by
    simpa [lc] using hγ
  rw [lW_eq hc0] at h
  have hu0 : lu d 1 X γ0 (Y * γ0) 0 = u := by
    simp only [lu, lr, lc, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero]
    rw [hlog, Real.exp_log hu]
  have hξ : lξ 1 X 0 = X := by simp [lξ, lr]
  have hη : lη γ0 (Y * γ0) 0 = Y := by
    simp only [lη, lc, zero_mul, add_zero]
    field_simp
  rw [hu0, hξ, hη] at h
  exact nonneg_of_mul_nonneg_right h (lm_pos 0)

/-- Hessian identity `ex:eq-hess` of Proposition `ex:reduced`, for every `λ`:
the second derivative at `t = 0` of `N_{λ,E}` along the line `t ↦ (ρ₀ + ta, γ₀ + tb)` is
`4m` times the quadratic form of `B_λ(u)` at `(d(a/ρ₀ - b/γ₀)/2, -b/γ₀)`, where
`m = (ρ₀/γ₀)^d > 0` and `u = γ₀^{d+2}/ρ₀^d`.  Since the substitution is invertible, the
Hessian of `N` at `(ρ₀, γ₀)` is congruent to `4m B_λ(u)`. -/
theorem tr_F2 (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) {ρ0 γ0 : ℝ} (hρ : 0 < ρ0) (hγ : 0 < γ0)
    (a b : ℝ) :
    HasDerivAt (lG d lam E ρ0 a γ0 b) (lG1 d lam E E1 ρ0 a γ0 b 0) 0 ∧
      HasDerivAt (lG1 d lam E E1 ρ0 a γ0 b)
        (4 * (ρ0 / γ0) ^ d * Bform d lam E E1 E2 (γ0 ^ (d + 2) / ρ0 ^ d)
          (d * (a / ρ0 - b / γ0) / 2) (-(b / γ0))) 0 := by
  have hr0 : lr ρ0 a 0 = ρ0 := by simp [lr]
  have hc0 : lc γ0 b 0 = γ0 := by simp [lc]
  have hr : 0 < lr ρ0 a 0 := by rw [hr0]; exact hρ
  have hc : 0 < lc γ0 b 0 := by rw [hc0]; exact hγ
  refine ⟨hasDerivAt_lG hE1 hr.ne' hc.ne', ?_⟩
  have h := hasDerivAt_lG1 (d := d) (lam := lam) hE1 hE2 hr.ne' hc.ne'
  rw [lW_eq hc, hessForm_eq_Bform hd] at h
  have hm : lm d ρ0 a γ0 b 0 = (ρ0 / γ0) ^ d := by
    simp only [lm]
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hr, Real.exp_log hc, hr0, hc0]
  have hu : lu d ρ0 a γ0 b 0 = γ0 ^ (d + 2) / ρ0 ^ d := by
    have e : ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
    simp only [lu]
    rw [Real.exp_sub, e, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hr, Real.exp_log hc,
      hr0, hc0]
  have hξ : lξ ρ0 a 0 = a / ρ0 := by simp [lξ, lr, div_eq_mul_inv]
  have hη : lη γ0 b 0 = b / γ0 := by simp [lη, lc, div_eq_mul_inv]
  rw [hm, hu, hξ, hη] at h
  refine h.congr_deriv ?_
  ring

/-- `(d-1)` times the `ρ`-derivative of `N` at `(t, γ)`. -/
theorem lG1_rho (γ t : ℝ) :
    ((d : ℝ) - 1) * lG1 d lam E E1 0 1 γ 0 t
      = -(lm d 0 1 γ 0 t * d * t⁻¹ * (((d : ℝ) - 1) * Rq E E1 (lu d 0 1 γ 0 t))) := by
  simp only [lG1, lξ, lη, lr, Rq]
  ring

/-- **Proposition `ex:reduced`(a), necessity.**  If `ρ ↦ (d-1) N_{λ,E}(ρ, γ)` is
non-increasing for every `γ > 0`, then `(d-1) R(u) ≥ 0` for all `u > 0`. -/
theorem Rq_nonneg_of_antitoneOn (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hanti : ∀ γ : ℝ, 0 < γ →
      AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0))
    {u : ℝ} (hu : 0 < u) : 0 ≤ ((d : ℝ) - 1) * Rq E E1 u := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd)
  obtain ⟨γ0, hγ, hlog⟩ := exists_gamma d hu
  have hr : ∀ t ∈ Ioi (0 : ℝ), 0 < lr 0 1 t := fun t ht => by
    simp only [lr]
    linarith [show (0 : ℝ) < t from ht]
  have hc : ∀ t : ℝ, 0 < lc γ0 0 t := fun t => by
    simp only [lc]
    linarith
  have hanti' : AntitoneOn (fun t : ℝ => ((d : ℝ) - 1) * lG d lam E 0 1 γ0 0 t) (Ioi 0) := by
    intro x hx y hy hxy
    have ex : lG d lam E 0 1 γ0 0 x = Nfun d lam E (x, γ0) := by
      rw [lG_eq_Nfun (hr x hx) (hc x)]
      simp [lr, lc]
    have ey : lG d lam E 0 1 γ0 0 y = Nfun d lam E (y, γ0) := by
      rw [lG_eq_Nfun (hr y hy) (hc y)]
      simp [lr, lc]
    show ((d : ℝ) - 1) * lG d lam E 0 1 γ0 0 y ≤ ((d : ℝ) - 1) * lG d lam E 0 1 γ0 0 x
    rw [ex, ey]
    exact hanti γ0 hγ hx hy hxy
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by simp
  have hD : HasDerivAt (fun t : ℝ => ((d : ℝ) - 1) * lG d lam E 0 1 γ0 0 t)
      (((d : ℝ) - 1) * lG1 d lam E E1 0 1 γ0 0 1) 1 :=
    (hasDerivAt_lG hE1 (hr 1 h1).ne' (hc 1).ne').const_mul _
  have h := deriv_nonpos_of_antitoneOn isOpen_Ioi h1 hanti' hD
  have hu1 : lu d 0 1 γ0 0 1 = u := by
    simp only [lu, lr, lc, mul_zero, add_zero, zero_add, mul_one, Real.log_one, sub_zero]
    rw [hlog, Real.exp_log hu]
  rw [lG1_rho, hu1] at h
  have hpos : 0 < lm d 0 1 γ0 0 1 * d * (1 : ℝ)⁻¹ :=
    mul_pos (mul_pos (lm_pos 1) hd') (by norm_num)
  have h2 : 0 ≤ lm d 0 1 γ0 0 1 * d * (1 : ℝ)⁻¹ * (((d : ℝ) - 1) * Rq E E1 u) := by linarith
  exact nonneg_of_mul_nonneg_right h2 hpos

/-! ### Proposition `ex:reduced`: the equivalences -/

/-- **Proposition `ex:reduced`(a).** -/
theorem ex_reduced_a_iff (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u) :
    (∀ γ : ℝ, 0 < γ →
        AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0)) ↔
      ∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u :=
  ⟨fun h _ hu => Rq_nonneg_of_antitoneOn hd hE1 h hu,
    fun h _ hγ => antitoneOn_Nfun_of_R hE1 h hγ⟩

/-- **Proposition `ex:reduced`(b)**, first equivalence: `N_{λ,E}` is convex on `(0,∞)²` iff
`B_λ(u)` is positive semidefinite for every `u > 0`. -/
theorem ex_reduced_b_iff (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    ConvexOn ℝ positiveQuadrant (Nfun d lam E) ↔
      ∀ u : ℝ, 0 < u → ∀ x y : ℝ, 0 ≤ Bform d lam E E1 E2 u x y := by
  constructor
  · intro h u hu
    exact (hessForm_nonneg_iff hd).1 (fun X Y => hessForm_nonneg_of_convexOn hE1 hE2 h hu X Y)
  · intro h
    exact convexOn_Nfun_of_hessForm_nonneg hE1 hE2
      (fun u hu => (hessForm_nonneg_iff hd).2 (h u hu))

/-- **Proposition `ex:reduced`(b)**, second equivalence: `N_{λ,E}` is convex on `(0,∞)²`
iff the three inequalities `ex:eq-three` hold for every `u > 0`. -/
theorem ex_reduced_b_iff_three (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    ConvexOn ℝ positiveQuadrant (Nfun d lam E) ↔
      ∀ u : ℝ, 0 < u →
        0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u := by
  rw [ex_reduced_b_iff hd hE1 hE2]
  exact forall₂_congr fun u _ => Bform_nonneg_iff hd

/-- **Proposition `ex:reduced`, full equivalence.**  For `d ≥ 1` and a twice differentiable
density, the LMS condition with constant `λ` (Sec2 `LMSCondition`) holds iff
`(d-1) R ≥ 0` and the three inequalities `ex:eq-three` hold for all `u > 0`. -/
theorem ex_reduced_iff (hd : d ≠ 0) (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    LMSCondition d lam E ↔
      (∀ u : ℝ, 0 < u → 0 ≤ ((d : ℝ) - 1) * Rq E E1 u) ∧
        ∀ u : ℝ, 0 < u →
          0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u := by
  unfold LMSCondition
  rw [ex_reduced_b_iff_three hd hE1 hE2, ex_reduced_a_iff hd hE1]
  exact and_comm

/-- The LMS condition implies that `B_λ(u)` is positive semidefinite for every `u > 0`. -/
theorem _root_.EVIPaper.Sec2.LMSCondition.Bform_nonneg (hd : d ≠ 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) (h : LMSCondition d lam E) {u : ℝ}
    (hu : 0 < u) (x y : ℝ) : 0 ≤ Bform d lam E E1 E2 u x y :=
  (ex_reduced_b_iff hd hE1 hE2).1 h.1 u hu x y

/-- "`R ≥ 0` because `0 = E(0) ≥ E(u) - uE'(u)`": for a density that is convex on `[0,∞)`
with `E(0) = 0`. -/
theorem Rq_nonneg_of_convexOn (hconv : ConvexOn ℝ (Ici 0) E) (h0 : E 0 = 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u) {u : ℝ} (hu : 0 < u) :
    0 ≤ Rq E E1 u := by
  have h := hconv.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
    (show u ∈ Ici (0 : ℝ) from hu.le) hu (hE1 u hu)
  rw [slope_def_field, h0, sub_zero, sub_zero, div_le_iff₀ hu] at h
  simp only [Rq]
  linarith

/-- "If `E` is convex, then `A ≥ 0`." -/
theorem Aq_nonneg_of_convexOn (hconv : ConvexOn ℝ (Ici 0) E)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) {u : ℝ} (hu : 0 < u) :
    0 ≤ Aq E2 u := by
  have h := second_deriv_nonneg_of_convexOn isOpen_Ioi (show u ∈ Ioi (0 : ℝ) from hu)
    (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)) (fun t ht => hE1 t ht) (hE2 u hu)
  exact mul_nonneg (sq_nonneg u) h

/-- **Proposition `ex:reduced`, last assertion.**  A density that is convex on `[0,∞)` with
`E(0) = 0` and twice differentiable on `(0,∞)` satisfies the LMS condition with constant
`λ` if and only if `ex:eq-three` holds for all `u > 0`. -/
theorem ex_reduced_iff_of_convex (hd : d ≠ 0) (hconv : ConvexOn ℝ (Ici 0) E) (h0 : E 0 = 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    LMSCondition d lam E ↔
      ∀ u : ℝ, 0 < u →
        0 ≤ Qq d E E1 E2 u ∧ 0 ≤ Fq d lam E E1 E2 u ∧ 0 ≤ Tq lam E1 E2 u := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  rw [ex_reduced_iff hd hE1 hE2]
  exact and_iff_right
    (fun u hu => mul_nonneg (by linarith) (Rq_nonneg_of_convexOn hconv h0 hE1 hu))

/-- **The remark after Proposition `ex:reduced`**: for `E(c) = c` we have `Q = F_λ = 0` for
every `λ`, while the LMS condition holds only for `λ ≤ 2`; the third condition in
`ex:eq-three` cannot be omitted. -/
theorem ex_reduced_linear (hd : d ≠ 0) :
    (∀ u : ℝ, Qq d (fun c : ℝ => c) (fun _ => 1) (fun _ => 0) u = 0 ∧
        Fq d lam (fun c : ℝ => c) (fun _ => 1) (fun _ => 0) u = 0) ∧
      (LMSCondition d lam (fun c : ℝ => c) ↔ lam ≤ 2) := by
  have hQ : ∀ u : ℝ, Qq d (fun c : ℝ => c) (fun _ => 1) (fun _ => 0) u = 0 := by
    intro u
    simp [Qq, Aq, Rq]
  have hF : ∀ u : ℝ, Fq d lam (fun c : ℝ => c) (fun _ => 1) (fun _ => 0) u = 0 := by
    intro u
    simp [Fq, Qq, Aq, Rq]
  refine ⟨fun u => ⟨hQ u, hF u⟩, ?_⟩
  rw [ex_reduced_iff (E := fun c : ℝ => c) (E1 := fun _ => 1) (E2 := fun _ => 0) hd
    (fun u _ => hasDerivAt_id' u) (fun u _ => hasDerivAt_const u (1 : ℝ))]
  constructor
  · rintro ⟨_, h⟩
    have h1 := (h 1 one_pos).2.2
    simp only [Tq, Aq] at h1
    linarith
  · intro hl
    refine ⟨fun u _ => by simp [Rq], fun u hu => ⟨(hQ u).ge, (hF u).ge, ?_⟩⟩
    simp only [Tq, Aq]
    have : 0 ≤ u * (2 * 1 - lam) := mul_nonneg hu.le (by linarith)
    linarith

/-! ### The converse halves of `ex:Cd` and `ex:d2` -/

/-- `(s^d)^{1/d} = s` for `s ≥ 0`. -/
theorem root_pow {n : ℕ} (hn : n ≠ 0) {s : ℝ} (hs : 0 ≤ s) : root n (s ^ n) = s := by
  simp only [root, one_div]
  exact Real.pow_rpow_inv_natCast hs hn

variable {G G1 G2 : ℝ → ℝ}

/-- **Proposition `ex:Cd`, necessity.**  If `E(c) = s^{d-1}G(s)` satisfies the LMS condition
with constant `λ`, then for every `s > 0`: `(d-1)P(s) ≥ 0`, `G''(s) ≥ 0` (McCann's condition
`Q ≥ 0`) and the inequality `ex:eq-Cd` holds.  No sign condition on `G''` and no convexity of
`E` is assumed. -/
theorem ex_Cd_necessary {n : ℕ} (hn : n ≠ 0) {lam : ℝ}
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (h : LMSCondition n lam (Eof n G)) {s : ℝ} (hs : 0 < s) :
    0 ≤ ((n : ℝ) - 1) * (s * G1 s - G s) ∧ 0 ≤ G2 s ∧
      ((n : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2
        ≤ s ^ 2 * G2 s * ((n : ℝ) ^ 2 * s * (2 * G1 s - lam)
            - 2 * ((n : ℝ) - 2) * (n + 1) * (s * G1 s - G s)) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  obtain ⟨hR, h3⟩ := (ex_reduced_iff (E1 := E1of n G G1) (E2 := E2of n G G1 G2) hn
    (fun u hu => hasDerivAt_Eof hD hG1 hu) (fun u hu => hasDerivAt_E1of hD hG1 hG2 hu)).1 h
  have hu : 0 < s ^ n := pow_pos hs n
  have hroot := root_pow hn hs.le
  have hR' := hR _ hu
  obtain ⟨hQ, hF, -⟩ := h3 _ hu
  rw [Rq_ofG hn hu, hroot] at hR'
  rw [Qq_ofG hn hu, hroot] at hQ
  rw [Fq_ofG hn hu, hroot] at hF
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < s ^ n / s / n := by positivity
    have e : ((n : ℝ) - 1) * (s ^ n / s * (s * G1 s - G s) / n)
        = s ^ n / s / n * (((n : ℝ) - 1) * (s * G1 s - G s)) := by ring
    rw [e] at hR'
    exact nonneg_of_mul_nonneg_right hR' hp
  · have hp : 0 < s ^ n * s / n := by positivity
    have e : s ^ n * s * G2 s / n = s ^ n * s / n * G2 s := by ring
    rw [e] at hQ
    exact nonneg_of_mul_nonneg_right hQ hp
  · have hp : 0 < (s ^ n / s) ^ 2 / (n : ℝ) ^ 3 := by positivity
    have := nonneg_of_mul_nonneg_right hF hp
    linarith

/-- **Proposition `ex:Cd`, the equivalence.**  If `(d-1)P ≥ 0` and `G'' > 0` on `(0,∞)`,
then `E(c) = s^{d-1}G(s)` satisfies the LMS condition with constant `λ` if and only if
`ex:eq-Cd` holds for all `s > 0`. -/
theorem ex_Cd_iff {n : ℕ} (hn : n ≠ 0) {lam : ℝ}
    (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (hP : ∀ s : ℝ, 0 < s → 0 ≤ ((n : ℝ) - 1) * (s * G1 s - G s))
    (hpos : ∀ s : ℝ, 0 < s → 0 < G2 s) :
    LMSCondition n lam (Eof n G) ↔
      ∀ s : ℝ, 0 < s → ((n : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2
        ≤ s ^ 2 * G2 s * ((n : ℝ) ^ 2 * s * (2 * G1 s - lam)
            - 2 * ((n : ℝ) - 2) * (n + 1) * (s * G1 s - G s)) :=
  ⟨fun h _ hs => (ex_Cd_necessary hn hG1 hG2 h hs).2.2,
    fun h => ex_Cd hn hG1 hG2 hP hpos h⟩

/-- **Theorem `ex:d2`, necessity.**  For `d = 2`, if `E(c) = √c G(√c)` satisfies the LMS
condition with constant `λ`, then `P = sG' - G ≥ 0`, `G'' ≥ 0` and `2G' ≥ λ` on `(0,∞)`. -/
theorem ex_d2_necessary {lam : ℝ} (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s)
    (h : LMSCondition 2 lam (Eof ((2 : ℕ) : ℝ) G)) {s : ℝ} (hs : 0 < s) :
    0 ≤ s * G1 s - G s ∧ 0 ≤ G2 s ∧ lam ≤ 2 * G1 s := by
  have h2 : (2 : ℕ) ≠ 0 := two_ne_zero
  have hD : ((2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h2
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  obtain ⟨hP, hG, hC⟩ := ex_Cd_necessary h2 hG1 hG2 h hs
  rw [hcast] at hP hC
  refine ⟨by linarith, hG, ?_⟩
  rcases hG.eq_or_lt with h0 | hpos
  · -- `G''(s) = 0`: the third inequality of `ex:eq-three`
    obtain ⟨-, h3⟩ := (ex_reduced_iff (E1 := E1of ((2 : ℕ) : ℝ) G G1)
      (E2 := E2of ((2 : ℕ) : ℝ) G G1 G2) h2
      (fun u hu => hasDerivAt_Eof hD hG1 hu) (fun u hu => hasDerivAt_E1of hD hG1 hG2 hu)).1 h
    have hu : 0 < s ^ 2 := pow_pos hs 2
    have hroot : root 2 (s ^ 2) = s := by
      have := root_pow h2 hs.le
      rwa [hcast] at this
    have hT := (h3 _ hu).2.2
    rw [hcast] at hT
    rw [Tq_ofG_two hu, hroot, ← h0] at hT
    have hp : (0 : ℝ) < s ^ 2 / 4 := by positivity
    have e : s ^ 2 * (s * 0 + (2 * G1 s - lam)) / 4 = s ^ 2 / 4 * (2 * G1 s - lam) := by ring
    rw [e] at hT
    have := nonneg_of_mul_nonneg_right hT hp
    linarith
  · -- `G''(s) > 0`: the inequality `F_λ ≥ 0`
    have e : s ^ 2 * G2 s * ((2 : ℝ) ^ 2 * s * (2 * G1 s - lam)
        - 2 * ((2 : ℝ) - 2) * (2 + 1) * (s * G1 s - G s))
        = s ^ 2 * G2 s * (4 * s) * (2 * G1 s - lam) := by ring
    have e0 : ((2 : ℝ) - 2) ^ 2 * (s * G1 s - G s) ^ 2 = 0 := by ring
    rw [e, e0] at hC
    have hp : 0 < s ^ 2 * G2 s * (4 * s) :=
      mul_pos (mul_pos (pow_pos hs 2) hpos) (by linarith)
    have := nonneg_of_mul_nonneg_right hC hp
    linarith

/-- **Theorem `ex:d2`, the equivalence** (density given through `G`).  For `d = 2` and
`E(c) = √c G(√c)` with `G` twice differentiable on `(0,∞)`, the LMS condition with constant
`λ` holds iff `P = sG' - G ≥ 0`, `G'' ≥ 0` and `2G' ≥ λ` on `(0,∞)`.  (`P ≥ 0` holds
whenever `E` is convex with `E(0) = 0`.) -/
theorem ex_d2_iff {lam : ℝ} (hG1 : ∀ s : ℝ, 0 < s → HasDerivAt G (G1 s) s)
    (hG2 : ∀ s : ℝ, 0 < s → HasDerivAt G1 (G2 s) s) :
    LMSCondition 2 lam (Eof ((2 : ℕ) : ℝ) G) ↔
      (∀ s : ℝ, 0 < s → 0 ≤ s * G1 s - G s) ∧ (∀ s : ℝ, 0 < s → 0 ≤ G2 s) ∧
        ∀ s : ℝ, 0 < s → lam ≤ 2 * G1 s :=
  ⟨fun h => ⟨fun _ hs => (ex_d2_necessary hG1 hG2 h hs).1,
      fun _ hs => (ex_d2_necessary hG1 hG2 h hs).2.1,
      fun _ hs => (ex_d2_necessary hG1 hG2 h hs).2.2⟩,
    fun h => ex_d2 hG1 hG2 h.1 h.2.1 h.2.2⟩

/-! ### Theorem `ex:d2` in the paper's formulation: `G(s) = E(s²)/s` -/

/-- `G(s) = E(s²)/s`. -/
noncomputable def Gof2 (E : ℝ → ℝ) (s : ℝ) : ℝ := E (s ^ 2) / s

/-- `G'(s) = 2E'(s²) - E(s²)/s²`. -/
noncomputable def G1of2 (E E1 : ℝ → ℝ) (s : ℝ) : ℝ := 2 * E1 (s ^ 2) - E (s ^ 2) / s ^ 2

/-- `G''(s) = 4sE''(s²) - 2E'(s²)/s + 2E(s²)/s³`. -/
noncomputable def G2of2 (E E1 E2 : ℝ → ℝ) (s : ℝ) : ℝ :=
  4 * s * E2 (s ^ 2) - 2 * E1 (s ^ 2) / s + 2 * E (s ^ 2) / s ^ 3

theorem hasDerivAt_Gof2 (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Gof2 E) (G1of2 E E1 s) s := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hk : HasDerivAt E (E1 ((fun x : ℝ => x ^ 2) s)) ((fun x : ℝ => x ^ 2) s) :=
    hE1 _ (pow_pos hs 2)
  have hc : HasDerivAt (fun x : ℝ => E (x ^ 2)) (E1 (s ^ 2) * (2 * s)) s :=
    HasDerivAt.comp (h₂ := E) (h := fun x : ℝ => x ^ 2) s hk hsq
  refine (hc.div (hasDerivAt_id s) hs.ne').congr_deriv ?_
  simp only [G1of2, id_eq]
  field_simp

theorem hasDerivAt_G1of2 (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (G1of2 E E1) (G2of2 E E1 E2 s) s := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hk : HasDerivAt E (E1 ((fun x : ℝ => x ^ 2) s)) ((fun x : ℝ => x ^ 2) s) :=
    hE1 _ (pow_pos hs 2)
  have hc : HasDerivAt (fun x : ℝ => E (x ^ 2)) (E1 (s ^ 2) * (2 * s)) s :=
    HasDerivAt.comp (h₂ := E) (h := fun x : ℝ => x ^ 2) s hk hsq
  have hk1 : HasDerivAt E1 (E2 ((fun x : ℝ => x ^ 2) s)) ((fun x : ℝ => x ^ 2) s) :=
    hE2 _ (pow_pos hs 2)
  have hc1 : HasDerivAt (fun x : ℝ => E1 (x ^ 2)) (E2 (s ^ 2) * (2 * s)) s :=
    HasDerivAt.comp (h₂ := E1) (h := fun x : ℝ => x ^ 2) s hk1 hsq
  refine ((hc1.const_mul 2).sub (hc.div hsq (pow_ne_zero 2 hs.ne'))).congr_deriv ?_
  simp only [G2of2]
  field_simp
  ring

/-- `E(c) = √c G(√c)` for `c > 0`, with `G(s) = E(s²)/s`. -/
theorem Eof_Gof2 (E : ℝ → ℝ) {c : ℝ} (hc : 0 < c) : Eof ((2 : ℕ) : ℝ) (Gof2 E) c = E c := by
  have hs := root_pos (d := ((2 : ℕ) : ℝ)) hc
  have hsq : root ((2 : ℕ) : ℝ) c ^ 2 = c := by
    simpa only [root, one_div] using Real.rpow_inv_natCast_pow hc.le (two_ne_zero)
  simp only [Eof, Gof2, hsq]
  field_simp
  rw [hsq]
  ring

/-- **Theorem `ex:d2`** (first assertion, in the paper's formulation).  Let `d = 2`, let `E`
be convex on `[0,∞)` with `E(0) = 0` and twice differentiable on `(0,∞)`, and put
`G(s) = E(s²)/s`.  Then `E` satisfies the LMS condition with constant `λ` if and only if `G`
is convex on `(0,∞)` and `2G'(s) ≥ λ` for all `s > 0`. -/
theorem ex_d2_iff_density {lam : ℝ} (hconv : ConvexOn ℝ (Ici 0) E) (h0 : E 0 = 0)
    (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) :
    LMSCondition 2 lam E ↔
      ConvexOn ℝ (Ioi 0) (Gof2 E) ∧ ∀ s : ℝ, 0 < s → lam ≤ 2 * G1of2 E E1 s := by
  have hG1 : ∀ s : ℝ, 0 < s → HasDerivAt (Gof2 E) (G1of2 E E1 s) s :=
    fun s hs => hasDerivAt_Gof2 hE1 hs
  have hG2 : ∀ s : ℝ, 0 < s → HasDerivAt (G1of2 E E1) (G2of2 E E1 E2 s) s :=
    fun s hs => hasDerivAt_G1of2 hE1 hE2 hs
  have hP : ∀ s : ℝ, 0 < s → 0 ≤ s * G1of2 E E1 s - Gof2 E s := by
    intro s hs
    have hR := Rq_nonneg_of_convexOn hconv h0 hE1 (pow_pos hs 2)
    have e : s * G1of2 E E1 s - Gof2 E s = 2 / s * Rq E E1 (s ^ 2) := by
      simp only [G1of2, Gof2, Rq]
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) hR
  have hcongr : LMSCondition 2 lam E ↔ LMSCondition 2 lam (Eof ((2 : ℕ) : ℝ) (Gof2 E)) :=
    ⟨fun h => lmsCondition_congr_density h (fun c hc => (Eof_Gof2 E hc).symm),
      fun h => lmsCondition_congr_density h (fun c hc => Eof_Gof2 E hc)⟩
  rw [hcongr, ex_d2_iff hG1 hG2, convexOn_Ioi_iff_second_deriv_nonneg hG1 hG2]
  exact and_iff_right hP

end EVIPaper.Sec4
