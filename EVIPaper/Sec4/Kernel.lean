module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Mixture

/-!
# Section 4.5: the kernel `K_d` and the complete Bernstein class (`ex:kernel`, `ex:bernstein`)

Paper: `sec-examples.tex`, Proposition `ex:kernel` (`ex:eq-kernelF`), `ex:eq-dilK`, Theorem
`ex:bernstein` (`ex:eq-f`).

* `root`, `kernel`, `slope`, `curvature` and the derivative lemmas `hasDerivAt_kernel`,
  `hasDerivAt_slope` are ported from `DimensionKernel.lean` of an earlier development by codex.
* `Rq_kernel`, `Qq_kernel`, `Fq_kernel`, `Tq_kernel` — the closed forms of `R`, `Q`,
  `F_{-2}` and of the third quantity for `K_d` (`ex:eq-kernelF`).
* `ex_kernel` — `K_d` satisfies the Sec2 `LMSCondition d (-2)`, through the bridge
  `ex_reduced_sufficient`.
* `ex_bernstein` — for a finite measure `m` concentrated on `(0,∞)` and a real `β`, the
  density `E(c) = -βc + ∫ b^d K_d(c/b^d) dm(b)` satisfies
  `LMSCondition d (-2 (β + m(ℝ)))`; `dilation_kernel` identifies the integrand with
  `-bc/(b + c^{1/d})` (`ex:eq-dilK`).

`Sec4/Bernstein.lean` proves convexity and the two endpoint slopes of the Bernstein density.
`Sec4/BernsteinRegularity.lean` gives its `C¹` regularity on the closed half-line.
The integral representations in Lemma `ex:stieltjes` are in `Sec4/Stieltjes.lean`.
References checked by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set MeasureTheory
open EVIPaper.Sec2

/-- The actual real `d`th root used in the kernel. -/
noncomputable def root (d c : ℝ) : ℝ := c ^ (1 / d)

/-- Claude's dimension-dependent rational-root kernel. -/
noncomputable def kernel (d c : ℝ) : ℝ := -c / (1 + root d c)

/-- The explicit first derivative of the kernel. -/
noncomputable def slope (d c : ℝ) : ℝ :=
  -(1 + (1 - 1 / d) * root d c) / (1 + root d c) ^ 2

/-- The explicit second derivative of the kernel on positive densities. -/
noncomputable def curvature (d c : ℝ) : ℝ :=
  root d c * (1 + 1 / d + (1 - 1 / d) * root d c) /
    (d * c * (1 + root d c) ^ 3)

theorem root_pos {d c : ℝ} (hc : 0 < c) : 0 < root d c :=
  Real.rpow_pos_of_pos hc _

theorem root_nonneg {d c : ℝ} (hc : 0 ≤ c) : 0 ≤ root d c :=
  Real.rpow_nonneg hc _

theorem hasDerivAt_root (d c : ℝ) (hc : 0 < c) :
    HasDerivAt (root d) (root d c / (d * c)) c := by
  convert! (Real.hasDerivAt_rpow_const (p := 1 / d) (Or.inl hc.ne')) using 1
  rw [Real.rpow_sub_one hc.ne']
  simp only [root, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The displayed first derivative is derived from the quotient rule. -/
theorem hasDerivAt_kernel (d c : ℝ) (hd : d ≠ 0) (hc : 0 < c) :
    HasDerivAt (kernel d) (slope d c) c := by
  have hspos := root_pos (d := d) hc
  have hs : 1 + root d c ≠ 0 := ne_of_gt (by linarith)
  convert! (hasDerivAt_id c).neg.div ((hasDerivAt_root d c hc).const_add 1) hs using 1
  simp only [slope, Pi.neg_apply, id_eq]
  field_simp [hd, hc.ne', hs]
  ring

/-- Differentiating the explicit slope gives the actual second derivative. -/
theorem hasDerivAt_slope (d c : ℝ) (hd : d ≠ 0) (hc : 0 < c) :
    HasDerivAt (slope d) (curvature d c) c := by
  have hspos := root_pos (d := d) hc
  have hs : 1 + root d c ≠ 0 := ne_of_gt (by linarith)
  have hnum := (((hasDerivAt_root d c hc).const_mul (1 - 1 / d)).const_add 1).neg
  have hden := ((hasDerivAt_root d c hc).const_add 1).pow 2
  convert! hnum.div hden (pow_ne_zero 2 hs) using 1
  simp only [curvature, Pi.neg_apply, Pi.pow_apply]
  field_simp [hd, hc.ne', hs]
  ring

/-! ### The reduced quantities of the kernel -/

section KernelQuantities

variable {n : ℕ} {u : ℝ}

theorem Rq_kernel (hn : n ≠ 0) (hu : 0 < u) :
    Rq (kernel n) (slope n) u = u * root n u / (n * (1 + root n u) ^ 2) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hs : 1 + root (n : ℝ) u ≠ 0 := ne_of_gt (by linarith [root_pos (d := (n : ℝ)) hu])
  simp only [Rq, kernel, slope]
  field_simp
  ring

/-- `Q = 2us/(d(1+s)³)` (`ex:eq-kernelF`). -/
theorem Qq_kernel (hn : n ≠ 0) (hu : 0 < u) :
    Qq n (kernel n) (slope n) (curvature n) u
      = 2 * u * root n u / (n * (1 + root n u) ^ 3) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu' : u ≠ 0 := hu.ne'
  have hs : 1 + root (n : ℝ) u ≠ 0 := ne_of_gt (by linarith [root_pos (d := (n : ℝ)) hu])
  simp only [Qq, Aq, Rq, kernel, slope, curvature]
  field_simp
  ring

/-- `F_{-2} = (d+2) u² s² [(3d+2) + (3d-2)s] / (d³ (1+s)⁵)` (`ex:eq-kernelF`). -/
theorem Fq_kernel (hn : n ≠ 0) (hu : 0 < u) :
    Fq n (-2) (kernel n) (slope n) (curvature n) u
      = ((n : ℝ) + 2) * u ^ 2 * root n u ^ 2 * ((3 * n + 2) + (3 * n - 2) * root n u)
        / ((n : ℝ) ^ 3 * (1 + root n u) ^ 5) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu' : u ≠ 0 := hu.ne'
  have hs : 1 + root (n : ℝ) u ≠ 0 := ne_of_gt (by linarith [root_pos (d := (n : ℝ)) hu])
  simp only [Fq, Qq, Aq, Rq, kernel, slope, curvature]
  field_simp
  ring

theorem Tq_kernel (hn : n ≠ 0) (hu : 0 < u) :
    Tq (-2) (slope n) (curvature n) u
      = u * root n u * (2 * ((n : ℝ) + 1 + (n - 1) * root n u)
          + n * (n * root n u + n + 1) * (1 + root n u))
        / (2 * (n : ℝ) ^ 2 * (1 + root n u) ^ 3) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu' : u ≠ 0 := hu.ne'
  have hs : 1 + root (n : ℝ) u ≠ 0 := ne_of_gt (by linarith [root_pos (d := (n : ℝ)) hu])
  simp only [Tq, Aq, slope, curvature]
  field_simp
  ring

end KernelQuantities

/-- **Proposition `ex:kernel`.**  The kernel `K_d(c) = -c/(1 + c^{1/d})` satisfies the LMS
condition with constant `λ = -2` in every dimension `d ≥ 1`. -/
theorem ex_kernel {n : ℕ} (hn : n ≠ 0) : LMSCondition n (-2) (kernel n) := by
  have hD : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hD1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hD0 : (0 : ℝ) < n := by linarith
  refine ex_reduced_sufficient (E1 := slope n) (E2 := curvature n) hn
    (fun u hu => hasDerivAt_kernel n u hD hu) (fun u hu => hasDerivAt_slope n u hD hu) ?_ ?_
  · intro u hu
    have hs := root_pos (d := (n : ℝ)) hu
    rw [Rq_kernel hn hu]
    exact mul_nonneg (by linarith) (by positivity)
  · intro u hu
    have hs := root_pos (d := (n : ℝ)) hu
    have h1 : 0 ≤ ((n : ℝ) - 1) * root n u := mul_nonneg (by linarith) hs.le
    refine ⟨?_, ?_, ?_⟩
    · rw [Qq_kernel hn hu]
      positivity
    · rw [Fq_kernel hn hu]
      have h2 : 0 ≤ (3 * (n : ℝ) + 2) + (3 * n - 2) * root n u := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) h2) (by positivity)
    · rw [Tq_kernel hn hu]
      have h2 : 0 ≤ 2 * ((n : ℝ) + 1 + (n - 1) * root n u)
          + n * (n * root n u + n + 1) * (1 + root n u) := by
        have : 0 ≤ (n : ℝ) * (n * root n u + n + 1) * (1 + root n u) := by positivity
        linarith
      exact div_nonneg (mul_nonneg (by positivity) h2) (by positivity)

/-- `|K_d(c)| ≤ c` for `c ≥ 0`. -/
theorem abs_kernel_le (d : ℝ) {c : ℝ} (hc : 0 ≤ c) : |kernel d c| ≤ 1 * c := by
  have hs := root_nonneg (d := d) hc
  have h1 : (0 : ℝ) < 1 + root d c := by linarith
  simp only [kernel]
  rw [abs_div, abs_neg, abs_of_nonneg hc, abs_of_pos h1, one_mul, div_le_iff₀ h1]
  nlinarith

/-- **`ex:eq-dilK`**: `b^d K_d(c/b^d) = -bc/(b + c^{1/d})` for `b > 0`, `c ≥ 0`. -/
theorem dilation_kernel {n : ℕ} (hn : n ≠ 0) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    dilation (b ^ n) (kernel n) c = -(b * c / (b + root n c)) := by
  have hbn : 0 < b ^ n := pow_pos hb n
  have hroot : root (n : ℝ) (c / b ^ n) = root n c / b := by
    simp only [root]
    rw [Real.div_rpow hc hbn.le, one_div, Real.pow_rpow_inv_natCast hb.le hn]
  have hs := root_nonneg (d := (n : ℝ)) hc
  have h1 : b + root (n : ℝ) c ≠ 0 := ne_of_gt (by linarith)
  simp only [dilation, kernel, hroot]
  field_simp

/-- The integrand of the Bernstein density is measurable in the scale `b`. -/
theorem measurable_dilation_kernel (n : ℕ) (c : ℝ) :
    Measurable (fun b : ℝ => dilation (b ^ n) (kernel n) c) := by
  unfold dilation kernel root
  fun_prop

/-! ### The LMS condition is stable under adding a linear function -/

/-- The LMS condition depends on the density only through its values at positive
arguments. -/
theorem lmsCondition_congr_density {d : ℕ} {lam : ℝ} {E E' : ℝ → ℝ}
    (h : LMSCondition d lam E) (hEE : ∀ c : ℝ, 0 < c → E c = E' c) : LMSCondition d lam E' := by
  refine h.congr fun z hz => ?_
  have h1 : 0 < z.1 := hz.1
  have h2 : 0 < z.2 := hz.2
  simp only [Nfun]
  rw [hEE _ (by positivity)]

/-- Adding `-βc` to the density changes the constant by `-2β` (Remark
`prelim:normalisation`: "adding `γc` changes the `HK` constant by `2γ`"). -/
theorem lmsCondition_add_linear {d : ℕ} {lam : ℝ} {E : ℝ → ℝ} (h : LMSCondition d lam E)
    (β : ℝ) : LMSCondition d (lam - 2 * β) (fun c : ℝ => -β * c + E c) := by
  refine h.congr fun z hz => ?_
  rw [prelim_normalisation_N d lam E hz,
    prelim_normalisation_N d (lam - 2 * β) (fun c : ℝ => -β * c + E c) hz]
  congr 1
  funext c
  ring

/-- **Theorem `ex:bernstein`, the LMS condition.**  Let `d ≥ 1`, let `m` be a finite
measure concentrated on `(0,∞)` and `β` a real number.  The density
`E(c) = -βc + ∫ b^d K_d(c/b^d) dm(b)` (`= -βc - ∫ bc/(b + c^{1/d}) dm(b)`, by
`dilation_kernel`) satisfies the LMS condition with constant `-2(β + m(ℝ))`.  No
measurability hypothesis is needed (`measurable_dilation_kernel`). -/
theorem ex_bernstein {n : ℕ} (hn : n ≠ 0) (m : Measure ℝ) [IsFiniteMeasure m]
    (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    LMSCondition n (-2 * (β + m.real univ))
      (fun c : ℝ => -β * c + mixture m (fun b : ℝ => dilation (b ^ n) (kernel n)) c) := by
  have h1 := criterion_dilation_mixture_of_linear_bound (μ := m)
    (Nat.one_le_iff_ne_zero.2 hn) (ex_kernel hn) (fun c hc => abs_kernel_le n hc)
    (a := fun b : ℝ => b ^ n) (hm.mono fun b hb => pow_pos hb n)
    (fun c _ => (measurable_dilation_kernel n c).aestronglyMeasurable)
  have h2 := lmsCondition_add_linear h1 β
  have e : -2 * m.real univ - 2 * β = -2 * (β + m.real univ) := by ring
  rw [e] at h2
  exact h2

end EVIPaper.Sec4
