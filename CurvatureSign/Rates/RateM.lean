module

/- Part of the formalisation of the CurvatureSign project:
   Proposition `p:rate-M` (Lipschitz `(M)` / split-weighted Lyapunov rate bound,
   Section `s:rates`).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import MetricFlows.LocalUpTo
public import MetricFlows.Endpoint

/-!
# Split-weighted Lyapunov bound (Proposition `p:rate-M`)

Paper: Section `s:rates`, Proposition `p:rate-M`.

For an exact minimizing movement `U 0, …, U (N₀ + 1)` (`N₀ = ⌈T / τ⌉`) with chosen backward and
forward curves `back`, `fwd` (not necessarily geodesics) and an `EVI_λ` flow `u` starting at `U 0`,
if a weight function `χ : X → [0, 1]` with nondecreasing modulus `ω_χ` satisfies the split-weighted
comparison with cubic excess constant `K₀ ≥ 0`, then
`sup_{t ∈ [0, T]} dist (pcInterp τ U t) (u t) ≤ C₁ τ + C₂ ω_χ(M τ) + C₃ ∑_{n=1}^{N₀} χ(U n) Δ_n`,
with `Δ_n = √(DeltaSq (back n) (fwd n))` and explicit constants `C₁, C₂, C₃` depending only on
`T, λ, |∂φ|(U 0), K₀`, where `M = exp(2 ℓ (T + 2)) |∂φ|(U 0)`, `ℓ = max(-λ, 0)`.

The proof works directly with the integrated `EVI_λ` inequality (avoiding a.e. differentiability
of `u`), via two elementary integral-inequality lemmas (`integral_ineq_mul_smooth` and
`integral_ineq_sqrt`) and integral Gronwall.

## Contents

* `barDelta p γ` — the upper initial descent `limsup_{s ↓ 0} (F_p(γ 0) - F_p(γ s)) / s`.
* `barDelta_le_of_isMMStep` — minimality and endpoint `λ`-convexity along `γ` yield
  `barDelta a γ ≤ τ (φ(v) - φ(x) - λ F_v(x))`.
* `rateM_C1`, `rateM_C2`, `rateM_C3` — explicit constants depending only on `T, λ, L, K₀`.
* `p_rate_M` — Proposition `p:rate-M`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5
open MetricFlows

variable {X : Type*} [MetricSpace X]

/-! ### Elementary integral-inequality and Gronwall helpers -/

/-- Multiplying a continuous integral inequality `g y - g x ≤ ∫_x^y f` by a nonnegative `C¹`
weight `α ≥ 0` on `[a, b]`: `α b * g b - α a * g a ≤ ∫_a^b (α * f + α' * g)`. -/
private theorem integral_ineq_mul_smooth {a b : ℝ} (hab : a ≤ b)
    {g f α α' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hf_int : IntervalIntegrable f volume a b)
    (hg_ineq : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ ∫ r in x..y, f r)
    (hα_nn : ∀ r ∈ Icc a b, 0 ≤ α r)
    (hα_deriv : ∀ r ∈ Icc a b, HasDerivAt α (α' r) r)
    (hα'_cont : ContinuousOn α' (Icc a b)) :
    α b * g b - α a * g a ≤ ∫ r in a..b, (α r * f r + α' r * g r) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hα_cont : ContinuousOn α (Icc a b) := fun r hr =>
    (hα_deriv r hr).continuousAt.continuousWithinAt
  have hα_int_f : IntervalIntegrable (fun r => α r * f r) volume a b := by
    refine hf_int.continuousOn_mul ?_
    simpa [uIcc_of_le hab] using hα_cont
  have hα'_int_g : IntervalIntegrable (fun r => α' r * g r) volume a b :=
    (hα'_cont.mul hg_cont).intervalIntegrable_of_Icc hab
  have hf_abs_int : IntervalIntegrable (fun r => |f r|) volume a b := hf_int.abs
  have hα'_abs_int : IntervalIntegrable (fun r => |α' r|) volume a b :=
    hα'_cont.abs.intervalIntegrable_of_Icc hab
  set I1 : ℝ := ∫ r in a..b, |f r|
  set I2 : ℝ := ∫ r in a..b, |α' r|
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  have hI2_nn : 0 ≤ I2 := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η : ℝ := ε / (I1 + I2 + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hα_uc := isCompact_Icc.uniformContinuousOn_of_continuous hα_cont
  have hg_uc := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  obtain ⟨δ₁, hδ₁, hα_δ⟩ := Metric.uniformContinuousOn_iff.1 hα_uc η hη
  obtain ⟨δ₂, hδ₂, hg_δ⟩ := Metric.uniformContinuousOn_iff.1 hg_uc η hη
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm_pos : 0 < m := by
    have h0 : 0 < (b - a) / δ := div_pos (sub_pos.2 hlt) hδ
    exact Nat.cast_pos.1 (lt_trans h0 hm)
  set step : ℝ := (b - a) / m
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hlt) (Nat.cast_pos.2 hm_pos)
  have hstep_lt : step < δ := by
    dsimp [step]
    rw [div_lt_iff₀ (Nat.cast_pos.2 hm_pos)]
    have := (div_lt_iff₀ hδ).1 hm
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * step
  have ht0 : t 0 = a := by simp [t]
  have htm : t m = b := by
    dsimp [t, step]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    field_simp; ring
  have ht_mem : ∀ k ≤ m, t k ∈ Icc a b := by
    intro k hk
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hk
    refine ⟨by dsimp [t]; nlinarith, ?_⟩
    have : t k ≤ t m := by dsimp [t]; nlinarith
    rwa [htm] at this
  have htel : α b * g b - α a * g a =
      ∑ k ∈ Finset.range m, (α (t (k + 1)) * g (t (k + 1)) - α (t k) * g (t k)) := by
    rw [Finset.sum_range_sub (fun k => α (t k) * g (t k)) m, ht0, htm]
  have hcell : ∀ k ∈ Finset.range m,
      α (t (k + 1)) * g (t (k + 1)) - α (t k) * g (t k) ≤
        ∫ r in t k..t (k + 1), (α r * f r + α' r * g r + η * (|f r| + |α' r|)) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.1 hk
    have htk : t k ∈ Icc a b := ht_mem k hkm.le
    have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) hkm
    have htle : t k ≤ t (k + 1) := by
      dsimp [t]; push_cast; linarith
    have hsub_icc : Icc (t k) (t (k + 1)) ⊆ Icc a b :=
      Icc_subset_Icc htk.1 htk1.2
    have hsub_uicc : uIcc (t k) (t (k + 1)) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact hsub_icc
    have hftc : ∫ r in t k..t (k + 1), α' r = α (t (k + 1)) - α (t k) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_
      · exact hα_deriv r (by rw [uIcc_of_le htle] at hr; exact hsub_icc hr)
      · exact (hα'_cont.mono hsub_icc).intervalIntegrable_of_Icc htle
    have hdiff_g : α (t k) * (g (t (k + 1)) - g (t k)) ≤
        ∫ r in t k..t (k + 1), α (t k) * f r := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hg_ineq (t k) (t (k + 1)) htk.1 htle htk1.2)
        (hα_nn (t k) htk)
    have hdiff_α : (α (t (k + 1)) - α (t k)) * g (t (k + 1)) =
        ∫ r in t k..t (k + 1), α' r * g (t (k + 1)) := by
      rw [intervalIntegral.integral_mul_const, hftc]
    have hdecomp : α (t (k + 1)) * g (t (k + 1)) - α (t k) * g (t k) =
        α (t k) * (g (t (k + 1)) - g (t k)) + (α (t (k + 1)) - α (t k)) * g (t (k + 1)) := by
      ring
    have hint_l1 : IntervalIntegrable (fun r => α (t k) * f r) volume (t k) (t (k + 1)) :=
      (hf_int.mono_set hsub_uicc).const_mul _
    have hint_l2 : IntervalIntegrable (fun r => α' r * g (t (k + 1))) volume (t k) (t (k + 1)) :=
      ((hα'_cont.mono hsub_icc).intervalIntegrable_of_Icc htle).mul_const _
    have hint_r : IntervalIntegrable
        (fun r => α r * f r + α' r * g r + η * (|f r| + |α' r|)) volume (t k) (t (k + 1)) := by
      have h1 := hα_int_f.mono_set hsub_uicc
      have h2 := hα'_int_g.mono_set hsub_uicc
      have h3 := hf_abs_int.mono_set hsub_uicc
      have h4 := hα'_abs_int.mono_set hsub_uicc
      exact (h1.add h2).add ((h3.add h4).const_mul η)
    have hstep_le : α (t (k + 1)) * g (t (k + 1)) - α (t k) * g (t k) ≤
        ∫ r in t k..t (k + 1), (α (t k) * f r + α' r * g (t (k + 1))) := by
      rw [hdecomp, intervalIntegral.integral_add hint_l1 hint_l2, ← hdiff_α]
      linarith
    refine hstep_le.trans (intervalIntegral.integral_mono_on htle (hint_l1.add hint_l2) hint_r ?_)
    intro r hr
    have hr_ab : r ∈ Icc a b := hsub_icc hr
    have hd1 : dist (t k) r < δ₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.1), neg_sub]
      have hlen : t (k + 1) - t k = step := by dsimp [t]; push_cast; ring
      have : r - t k ≤ step := by linarith [hr.2]
      exact lt_of_le_of_lt this (lt_of_lt_of_le hstep_lt (min_le_left _ _))
    have hd2 : dist (t (k + 1)) r < δ₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hr.2)]
      have hlen : t (k + 1) - t k = step := by dsimp [t]; push_cast; ring
      have : t (k + 1) - r ≤ step := by linarith [hr.1]
      exact lt_of_le_of_lt this (lt_of_lt_of_le hstep_lt (min_le_right _ _))
    have hα_close : |α (t k) - α r| < η := by
      simpa [Real.dist_eq] using hα_δ (t k) htk r hr_ab hd1
    have hg_close : |g (t (k + 1)) - g r| < η := by
      simpa [Real.dist_eq] using hg_δ (t (k + 1)) htk1 r hr_ab hd2
    have he1 : (α (t k) - α r) * f r ≤ η * |f r| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hα_close.le (abs_nonneg _))
    have he2 : α' r * (g (t (k + 1)) - g r) ≤ η * |α' r| := by
      calc α' r * (g (t (k + 1)) - g r)
          ≤ |α' r * (g (t (k + 1)) - g r)| := le_abs_self _
        _ = |α' r| * |g (t (k + 1)) - g r| := abs_mul _ _
        _ ≤ |α' r| * η := mul_le_mul_of_nonneg_left hg_close.le (abs_nonneg _)
        _ = η * |α' r| := mul_comm _ _
    linarith
  have hsum_int : ∑ k ∈ Finset.range m,
        ∫ r in t k..t (k + 1), (α r * f r + α' r * g r + η * (|f r| + |α' r|)) =
      ∫ r in a..b, (α r * f r + α' r * g r + η * (|f r| + |α' r|)) := by
    rw [← ht0, ← htm]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hkm : k < m := hk
    have htk : t k ∈ Icc a b := ht_mem k hkm.le
    have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) hkm
    have htle : t k ≤ t (k + 1) := by dsimp [t]; push_cast; linarith
    have hsub_uicc : uIcc (t k) (t (k + 1)) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact Icc_subset_Icc htk.1 htk1.2
    exact ((hα_int_f.add hα'_int_g).add ((hf_abs_int.add hα'_abs_int).const_mul η)).mono_set hsub_uicc
  have hbound : α b * g b - α a * g a ≤
      (∫ r in a..b, (α r * f r + α' r * g r)) + η * (I1 + I2) := by
    have h1 := (htel ▸ Finset.sum_le_sum hcell).trans_eq hsum_int
    rw [intervalIntegral.integral_add (hα_int_f.add hα'_int_g) ((hf_abs_int.add hα'_abs_int).const_mul η),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf_abs_int hα'_abs_int] at h1
    exact h1
  have hη_le : η * (I1 + I2) ≤ ε := by
    dsimp [η]
    have hpos : 0 < I1 + I2 + 1 := by linarith
    calc ε / (I1 + I2 + 1) * (I1 + I2)
        ≤ ε / (I1 + I2 + 1) * (I1 + I2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hpos.le)
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  linarith

/-- Square-root rule for a strictly positive continuous integral inequality:
if `0 < m₀`, `m₀² ≤ g` on `[a, b]`, and `g y - g x ≤ ∫_x^y f`, then
`√(g b) - √(g a) ≤ ∫_a^b f(r) / (2 √(g r))`. -/
private theorem integral_ineq_sqrt {a b m₀ : ℝ} (hab : a ≤ b) (hm₀ : 0 < m₀)
    {g f : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg_lb : ∀ r ∈ Icc a b, m₀ ^ 2 ≤ g r)
    (hf_int : IntervalIntegrable f volume a b)
    (hg_ineq : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ ∫ r in x..y, f r) :
    Real.sqrt (g b) - Real.sqrt (g a) ≤ ∫ r in a..b, f r / (2 * Real.sqrt (g r)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsqrt_pos : ∀ r ∈ Icc a b, 0 < Real.sqrt (g r) := fun r hr =>
    Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos hm₀ 2) (hg_lb r hr))
  let w : ℝ → ℝ := fun r => (2 * Real.sqrt (g r))⁻¹
  have hw_cont : ContinuousOn w (Icc a b) := by
    refine ContinuousOn.inv₀ (continuousOn_const.mul hg_cont.sqrt) fun r hr => ?_
    exact (mul_pos two_pos (hsqrt_pos r hr)).ne'
  have hwf_int : IntervalIntegrable (fun r => w r * f r) volume a b := by
    refine hf_int.continuousOn_mul ?_
    simpa [uIcc_of_le hab] using hw_cont
  have hf_abs_int : IntervalIntegrable (fun r => |f r|) volume a b := hf_int.abs
  set I1 : ℝ := ∫ r in a..b, |f r|
  have hI1_nn : 0 ≤ I1 := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
  have hgoal_eq : (∫ r in a..b, f r / (2 * Real.sqrt (g r))) = ∫ r in a..b, w r * f r := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp [w]; ring
  rw [hgoal_eq]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η : ℝ := ε / (I1 + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hw_uc := isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  obtain ⟨δ, hδ, hw_δ⟩ := Metric.uniformContinuousOn_iff.1 hw_uc η hη
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm_pos : 0 < m := Nat.cast_pos.1 (lt_trans (div_pos (sub_pos.2 hlt) hδ) hm)
  set step : ℝ := (b - a) / m
  have hstep_pos : 0 < step := div_pos (sub_pos.2 hlt) (Nat.cast_pos.2 hm_pos)
  have hstep_lt : step < δ := by
    dsimp [step]
    rw [div_lt_iff₀ (Nat.cast_pos.2 hm_pos)]
    have := (div_lt_iff₀ hδ).1 hm
    linarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * step
  have ht0 : t 0 = a := by simp [t]
  have htm : t m = b := by
    dsimp [t, step]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    field_simp; ring
  have ht_mem : ∀ k ≤ m, t k ∈ Icc a b := by
    intro k hk
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hk
    refine ⟨by dsimp [t]; nlinarith, ?_⟩
    have : t k ≤ t m := by dsimp [t]; nlinarith
    rwa [htm] at this
  have htel : Real.sqrt (g b) - Real.sqrt (g a) =
      ∑ k ∈ Finset.range m, (Real.sqrt (g (t (k + 1))) - Real.sqrt (g (t k))) := by
    rw [Finset.sum_range_sub (fun k => Real.sqrt (g (t k))) m, ht0, htm]
  have hcell : ∀ k ∈ Finset.range m,
      Real.sqrt (g (t (k + 1))) - Real.sqrt (g (t k)) ≤
        ∫ r in t k..t (k + 1), (w r * f r + η * |f r|) := by
    intro k hk
    have hkm : k < m := Finset.mem_range.1 hk
    have htk : t k ∈ Icc a b := ht_mem k hkm.le
    have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) hkm
    have htle : t k ≤ t (k + 1) := by dsimp [t]; push_cast; linarith
    have hsub_icc : Icc (t k) (t (k + 1)) ⊆ Icc a b := Icc_subset_Icc htk.1 htk1.2
    have hsub_uicc : uIcc (t k) (t (k + 1)) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact hsub_icc
    have hgx_nn : 0 ≤ g (t k) := le_trans (sq_nonneg m₀) (hg_lb (t k) htk)
    have hgy_nn : 0 ≤ g (t (k + 1)) := le_trans (sq_nonneg m₀) (hg_lb (t (k + 1)) htk1)
    have hsqrt_ineq : Real.sqrt (g (t (k + 1))) - Real.sqrt (g (t k)) ≤
        w (t k) * (g (t (k + 1)) - g (t k)) := by
      have hpos : 0 < 2 * Real.sqrt (g (t k)) := mul_pos two_pos (hsqrt_pos (t k) htk)
      dsimp [w]
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      have h1 : Real.sqrt (g (t k)) ^ 2 = g (t k) := Real.sq_sqrt hgx_nn
      have h2 : Real.sqrt (g (t (k + 1))) ^ 2 = g (t (k + 1)) := Real.sq_sqrt hgy_nn
      nlinarith [sq_nonneg (Real.sqrt (g (t (k + 1))) - Real.sqrt (g (t k)))]
    have hw_nn : 0 ≤ w (t k) := inv_nonneg.2 (mul_pos two_pos (hsqrt_pos (t k) htk)).le
    have hstep_int : Real.sqrt (g (t (k + 1))) - Real.sqrt (g (t k)) ≤
        ∫ r in t k..t (k + 1), w (t k) * f r := by
      rw [intervalIntegral.integral_const_mul]
      exact hsqrt_ineq.trans (mul_le_mul_of_nonneg_left
        (hg_ineq (t k) (t (k + 1)) htk.1 htle htk1.2) hw_nn)
    have hint_l : IntervalIntegrable (fun r => w (t k) * f r) volume (t k) (t (k + 1)) :=
      (hf_int.mono_set hsub_uicc).const_mul _
    have hint_r : IntervalIntegrable (fun r => w r * f r + η * |f r|) volume (t k) (t (k + 1)) :=
      (hwf_int.mono_set hsub_uicc).add ((hf_abs_int.mono_set hsub_uicc).const_mul η)
    refine hstep_int.trans (intervalIntegral.integral_mono_on htle hint_l hint_r ?_)
    intro r hr
    have hr_ab : r ∈ Icc a b := hsub_icc hr
    have hd : dist (t k) r < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr.1), neg_sub]
      have hlen : t (k + 1) - t k = step := by dsimp [t]; push_cast; ring
      have : r - t k ≤ step := by linarith [hr.2]
      exact lt_of_le_of_lt this hstep_lt
    have hw_close : |w (t k) - w r| < η := by
      simpa [Real.dist_eq] using hw_δ (t k) htk r hr_ab hd
    have he : (w (t k) - w r) * f r ≤ η * |f r| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw_close.le (abs_nonneg _))
    linarith
  have hsum_int : ∑ k ∈ Finset.range m, ∫ r in t k..t (k + 1), (w r * f r + η * |f r|) =
      ∫ r in a..b, (w r * f r + η * |f r|) := by
    rw [← ht0, ← htm]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk => ?_
    have hkm : k < m := hk
    have htk : t k ∈ Icc a b := ht_mem k hkm.le
    have htk1 : t (k + 1) ∈ Icc a b := ht_mem (k + 1) hkm
    have htle : t k ≤ t (k + 1) := by dsimp [t]; push_cast; linarith
    have hsub_uicc : uIcc (t k) (t (k + 1)) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact Icc_subset_Icc htk.1 htk1.2
    exact (hwf_int.add (hf_abs_int.const_mul η)).mono_set hsub_uicc
  have hbound : Real.sqrt (g b) - Real.sqrt (g a) ≤ (∫ r in a..b, w r * f r) + η * I1 := by
    have h1 := (htel ▸ Finset.sum_le_sum hcell).trans_eq hsum_int
    rw [intervalIntegral.integral_add hwf_int (hf_abs_int.const_mul η),
      intervalIntegral.integral_const_mul] at h1
    exact h1
  have hη_le : η * I1 ≤ ε := by
    dsimp [η]
    have hpos : 0 < I1 + 1 := by linarith
    calc ε / (I1 + 1) * I1
        ≤ ε / (I1 + 1) * (I1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hpos.le)
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  linarith

/-- Integral Gronwall inequality from `integral_ineq_mul_smooth`: if `c ≥ 0`, `v` is continuous
on `[a, b]`, `ψ ≥ 0` is integrable on `[a, b]`, and `v y - v x ≤ ∫_x^y (c * v + ψ)` for all
`a ≤ x ≤ y ≤ b`, then `v b ≤ exp (c * (b - a)) * (v a + ∫_a^b ψ)`. -/
private theorem integral_gronwall {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    {v ψ : ℝ → ℝ} (hv_cont : ContinuousOn v (Icc a b))
    (hψ_int : IntervalIntegrable ψ volume a b) (hψ_nn : ∀ r ∈ Icc a b, 0 ≤ ψ r)
    (hv_ineq : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → v y - v x ≤ ∫ r in x..y, (c * v r + ψ r)) :
    v b ≤ Real.exp (c * (b - a)) * (v a + ∫ r in a..b, ψ r) := by
  let α : ℝ → ℝ := fun r => Real.exp (-c * (r - a))
  let α' : ℝ → ℝ := fun r => -c * Real.exp (-c * (r - a))
  have hα_deriv : ∀ r ∈ Icc a b, HasDerivAt α (α' r) r := by
    intro r _
    have h1 : HasDerivAt (fun s : ℝ => -c * (s - a)) (-c) r := by
      have := ((hasDerivAt_id r).sub_const a).const_mul (-c)
      simpa using this
    simpa [α, α', mul_comm] using h1.exp
  have hα'_cont : ContinuousOn α' (Icc a b) := by
    dsimp [α']; fun_prop
  have hf_int : IntervalIntegrable (fun r => c * v r + ψ r) volume a b :=
    ((hv_cont.intervalIntegrable_of_Icc hab).const_mul c).add hψ_int
  have hmul := integral_ineq_mul_smooth hab hv_cont hf_int hv_ineq
    (fun _ _ => (Real.exp_pos _).le) hα_deriv hα'_cont
  have hcancel : ∫ r in a..b, (α r * (c * v r + ψ r) + α' r * v r) =
      ∫ r in a..b, α r * ψ r := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    dsimp [α, α']; ring
  rw [hcancel] at hmul
  have hle_psi : ∫ r in a..b, α r * ψ r ≤ ∫ r in a..b, ψ r := by
    have hα_int_ψ : IntervalIntegrable (fun r => α r * ψ r) volume a b := by
      refine hψ_int.continuousOn_mul ?_
      have : ContinuousOn α (Icc a b) := by dsimp [α]; fun_prop
      simpa [uIcc_of_le hab] using this
    refine intervalIntegral.integral_mono_on hab hα_int_ψ hψ_int fun r hr => ?_
    have hα_le1 : α r ≤ 1 := by
      dsimp [α]
      exact Real.exp_le_one_iff.2 (by nlinarith [hr.1])
    calc α r * ψ r ≤ 1 * ψ r := mul_le_mul_of_nonneg_right hα_le1 (hψ_nn r hr)
      _ = ψ r := one_mul _
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hmul
  have hstep : Real.exp (-c * (b - a)) * v b ≤ v a + ∫ r in a..b, ψ r := by linarith
  have hpos : 0 < Real.exp (c * (b - a)) := Real.exp_pos _
  have hmul2 := mul_le_mul_of_nonneg_left hstep hpos.le
  have hexp_inv : Real.exp (c * (b - a)) * (Real.exp (-c * (b - a)) * v b) = v b := by
    rw [← mul_assoc, ← Real.exp_add, show c * (b - a) + -c * (b - a) = 0 by ring, Real.exp_zero, one_mul]
  rwa [hexp_inv] at hmul2

/-- Stitching a cell-by-cell integral inequality across grid points `k * τ` on `[0, T]` (`T ≤ N₀ τ`). -/
private theorem integral_ineq_stitch {τ T : ℝ} (hτ : 0 < τ) (hT0 : 0 ≤ T) {H F : ℝ → ℝ}
    (N₀ : ℕ) (hTN : T ≤ (N₀ : ℝ) * τ) (hF_int : IntervalIntegrable F volume 0 T)
    (hcell : ∀ n : ℕ, 1 ≤ n → n ≤ N₀ →
      ∀ x y : ℝ, ((n - 1 : ℕ) : ℝ) * τ ≤ x → x ≤ y → y ≤ min ((n : ℝ) * τ) T →
        H y - H x ≤ ∫ r in x..y, F r) :
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → H y - H x ≤ ∫ r in x..y, F r := by
  have haux : ∀ k ≤ N₀, ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ min ((k : ℝ) * τ) T →
      H y - H x ≤ ∫ r in x..y, F r := by
    intro k
    induction k with
    | zero =>
      intro _ x y hx hxy hy
      have hy0 : y ≤ 0 := hy.trans (by simp)
      have hxeq : x = 0 := le_antisymm (hxy.trans hy0) hx
      have hyeq : y = 0 := le_antisymm hy0 (hx.trans hxy)
      subst hxeq; subst hyeq; simp
    | succ k ih =>
      intro hk x y hx hxy hy
      have ih' := ih (by omega)
      by_cases hyk : y ≤ min ((k : ℝ) * τ) T
      · exact ih' x y hx hxy hyk
      · push Not at hyk
        have hkT : (k : ℝ) * τ < T := by
          by_contra hge
          push Not at hge
          rw [min_eq_right hge] at hyk
          have : y ≤ T := hy.trans (min_le_right _ _)
          linarith
        have hmink : min ((k : ℝ) * τ) T = (k : ℝ) * τ := min_eq_left hkT.le
        rw [hmink] at hyk
        by_cases hxk : (k : ℝ) * τ ≤ x
        · exact hcell (k + 1) (by omega) hk x y (by simpa using hxk) hxy hy
        · push Not at hxk
          have h1 := ih' x ((k : ℝ) * τ) hx hxk.le (by rw [hmink])
          have h2 := hcell (k + 1) (by omega) hk ((k : ℝ) * τ) y (by simp) hyk.le hy
          have hyT : y ≤ T := hy.trans (min_le_right _ _)
          have hsub1 : uIcc x ((k : ℝ) * τ) ⊆ uIcc 0 T := by
            rw [uIcc_of_le hxk.le, uIcc_of_le hT0]
            exact Icc_subset_Icc hx hkT.le
          have hsub2 : uIcc ((k : ℝ) * τ) y ⊆ uIcc 0 T := by
            rw [uIcc_of_le hyk.le, uIcc_of_le hT0]
            exact Icc_subset_Icc (by positivity) hyT
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (hF_int.mono_set hsub1) (hF_int.mono_set hsub2)
          linarith
  intro x y hx hxy hy
  exact haux N₀ le_rfl x y hx hxy (le_min (hy.trans hTN) hy)

/-- Stitching continuity across closed grid cells `[(n - 1) * τ, min (n * τ) T]` on `[0, T]`. -/
private theorem continuousOn_stitch {τ T : ℝ} (hτ : 0 < τ) (hT0 : 0 ≤ T) {g : ℝ → ℝ}
    (N₀ : ℕ) (hTN : T ≤ (N₀ : ℝ) * τ)
    (hcell : ∀ n : ℕ, 1 ≤ n → n ≤ N₀ →
      ContinuousOn g (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T))) :
    ContinuousOn g (Icc 0 T) := by
  have haux : ∀ k ≤ N₀, ContinuousOn g (Icc 0 (min ((k : ℝ) * τ) T)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : min ((0 : ℕ) * τ) T = 0 := by simp [hT0]
      rw [h0, Icc_self]
      exact continuousOn_singleton g 0
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      by_cases hkT : (k : ℝ) * τ ≤ T
      · have hmink : min ((k : ℝ) * τ) T = (k : ℝ) * τ := min_eq_left hkT
        rw [hmink] at ih'
        have hc := hcell (k + 1) (by omega) hk
        simp only [Nat.add_sub_cancel] at hc
        have hunion : Icc (0 : ℝ) (min (((k + 1 : ℕ) : ℝ) * τ) T) =
            Icc 0 ((k : ℝ) * τ) ∪ Icc ((k : ℝ) * τ) (min (((k + 1 : ℕ) : ℝ) * τ) T) := by
          ext r; simp only [mem_Icc, mem_union]
          constructor
          · intro ⟨hr0, hr1⟩
            rcases le_total r ((k : ℝ) * τ) with hle | hge
            · exact Or.inl ⟨hr0, hle⟩
            · exact Or.inr ⟨hge, hr1⟩
          · rintro (⟨hr0, hr1⟩ | ⟨hr0, hr1⟩)
            · refine ⟨hr0, le_min (hr1.trans (by push_cast; nlinarith)) (hr1.trans hkT)⟩
            · exact ⟨le_trans (by positivity) hr0, hr1⟩
        rw [hunion]
        exact ih'.union_of_isClosed hc isClosed_Icc isClosed_Icc
      · push Not at hkT
        have h1 : min ((k : ℝ) * τ) T = T := min_eq_right hkT.le
        have h2 : min (((k + 1 : ℕ) : ℝ) * τ) T = T :=
          min_eq_right (le_trans hkT.le (by push_cast; nlinarith))
        rw [h2]; rwa [h1] at ih'
  have hN := haux N₀ le_rfl
  rwa [min_eq_right hTN] at hN

/-! ### Upper initial descent `barDelta` and Euler bound -/

/-- The upper initial descent `δ̄_p(γ) = limsup_{s ↓ 0} (F_p(γ 0) - F_p(γ s)) / s` along a
curve `γ`. -/
noncomputable def barDelta (p : X) (γ : ℝ → X) : ℝ :=
  Filter.limsup (fun s : ℝ => (Fsq p (γ 0) - Fsq p (γ s)) / s) (𝓝[>] (0 : ℝ))

/-- Lower bound on `(F_p(γ 0) - F_p(γ s)) / s` along a geodesic `γ` for `s ∈ (0, 1]`. -/
private theorem barDelta_quotient_ge {p : X} {γ : ℝ → X} (hγ : IsGeodesic γ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    -(dist (γ 0) (γ 1) * (dist (γ 0) p + dist (γ 0) (γ 1) / 2)) ≤
      (Fsq p (γ 0) - Fsq p (γ s)) / s := by
  have hs0 : 0 < s := hs.1
  have htri : dist (γ s) p ≤ dist (γ 0) p + s * dist (γ 0) (γ 1) := by
    have h1 := dist_triangle (γ s) (γ 0) p
    rw [dist_comm (γ s) (γ 0), hγ.dist_zero_left ⟨hs.1.le, hs.2⟩] at h1
    linarith
  have hsq : dist (γ s) p ^ 2 - dist (γ 0) p ^ 2 ≤
      s * dist (γ 0) (γ 1) * (2 * dist (γ 0) p + dist (γ 0) (γ 1)) := by
    have h1 : dist (γ s) p ^ 2 ≤ (dist (γ 0) p + s * dist (γ 0) (γ 1)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hs1 : s ≤ 1 := hs.2
    have hsq_le : s ^ 2 * dist (γ 0) (γ 1) ^ 2 ≤ s * dist (γ 0) (γ 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  rw [le_div_iff₀ hs0]
  unfold Fsq
  linarith

/-- **Euler bound for `barDelta`** (Section `s:rates`, eq. `(66.0c)`): if `x` is a minimizing
movement step from `a` at step `τ > 0` and `γ` is a geodesic from `x` to `v ∈ dom φ` along which
`φ` satisfies the endpoint `λ`-convexity inequality, then
`barDelta a γ ≤ τ (φ(v) - φ(x) - λ F_v(x))`. -/
theorem barDelta_le_of_isMMStep {φ : X → EReal} (hbot : NeverBot φ) {τ lam : ℝ} (hτ : 0 < τ)
    {a x v : X} (hx : x ∈ dom φ) (hv : v ∈ dom φ) (hstep : IsMMStep φ τ a x)
    {γ : ℝ → X} (hγ : IsGeodesicBetween γ x v) (hconv : EndpointInequality φ lam γ) :
    barDelta a γ ≤ τ * ((φ v).toReal - (φ x).toReal - lam * Fsq v x) := by
  have hpw : ∀ s ∈ Ioc (0 : ℝ) 1,
      (Fsq a (γ 0) - Fsq a (γ s)) / s ≤
        τ * ((φ v).toReal - (φ x).toReal - lam * (1 - s) * Fsq v x) := by
    intro s ⟨hs0, hs1⟩
    have hm := hstep (γ s)
    have hc := hconv (by rw [hγ.2.1]; exact hx) (by rw [hγ.2.2]; exact hv) s ⟨hs0.le, hs1⟩
    rw [hγ.2.1, hγ.2.2] at hc
    have hlhs : mmFunctional φ τ a x =
        (((φ x).toReal + dist a x ^ 2 / (2 * τ) : ℝ) : EReal) := by
      rw [mmFunctional, EReal.coe_add, EReal.coe_toReal hx.ne (hbot x)]
    have hrhs : mmFunctional φ τ a (γ s) ≤
        ((((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * dist x v ^ 2) +
          dist a (γ s) ^ 2 / (2 * τ) : ℝ) : EReal) := by
      rw [mmFunctional, EReal.coe_add]
      exact add_le_add hc le_rfl
    have hineq := EReal.coe_le_coe_iff.1 (hlhs ▸ hm.trans hrhs)
    rw [hγ.2.1, Fsq, Fsq, Fsq, dist_comm x a, dist_comm (γ s) a, div_le_iff₀ hs0]
    have hmul := mul_le_mul_of_nonneg_left hineq hτ.le
    have h1 : τ * ((φ x).toReal + dist a x ^ 2 / (2 * τ)) =
        τ * (φ x).toReal + 1 / 2 * dist a x ^ 2 := by field_simp
    have h2 : τ * ((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * dist x v ^ 2 +
        dist a (γ s) ^ 2 / (2 * τ)) =
        τ * ((1 - s) * (φ x).toReal + s * (φ v).toReal - lam / 2 * s * (1 - s) * dist x v ^ 2) +
          1 / 2 * dist a (γ s) ^ 2 := by field_simp
    linarith
  have hcob : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun s : ℝ => (Fsq a (γ 0) - Fsq a (γ s)) / s) :=
    isCoboundedUnder_le_of_eventually_le (𝓝[>] (0 : ℝ))
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun _ hs => barDelta_quotient_ge hγ.1 hs)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont : ContinuousAt (fun s : ℝ => τ * (lam * s * Fsq v x)) 0 := by fun_prop
  have htend : Tendsto (fun s : ℝ => τ * (lam * s * Fsq v x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), τ * (lam * s * Fsq v x) < ε :=
    htend.eventually (Iio_mem_nhds hε)
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hsmall] with s hs hsm
  have h1 := hpw s hs
  have h2 : τ * ((φ v).toReal - (φ x).toReal - lam * (1 - s) * Fsq v x) =
      τ * ((φ v).toReal - (φ x).toReal - lam * Fsq v x) + τ * (lam * s * Fsq v x) := by ring
  linarith

/-! ### Explicit constants for Proposition `p:rate-M` -/

/-- Explicit constants `C₁, C₂, C₃` of Proposition `p:rate-M`, depending only on `T, lam, L, K₀`. -/
noncomputable def rateM_M (T lam L : ℝ) : ℝ :=
  Real.exp (2 * max (-lam) 0 * (T + 2)) * L

noncomputable def rateM_A (T lam L K₀ : ℝ) : ℝ :=
  3 * max (-lam) 0 + 16 * K₀ * rateM_M T lam L

noncomputable def rateM_Bover2M (T lam L K₀ : ℝ) : ℝ :=
  (max (-lam) 0 / 8 + 8 * K₀ * rateM_M T lam L + 1 / 4) * rateM_M T lam L

noncomputable def rateM_C1 (T lam L K₀ : ℝ) : ℝ :=
  2 * Real.exp (rateM_A T lam L K₀ / 2 * T) *
    (3 / 2 * (3 + (max (-lam) 0 + 1) * T) * rateM_M T lam L +
      rateM_Bover2M T lam L K₀ * T)

noncomputable def rateM_C2 (T lam L K₀ : ℝ) : ℝ :=
  2 * Real.exp (rateM_A T lam L K₀ / 2 * T) *
    (1 / 2 * (3 + (max (-lam) 0 + 1) * T) * rateM_M T lam L +
      rateM_Bover2M T lam L K₀ * T + rateM_M T lam L * T)

noncomputable def rateM_C3 (T lam L K₀ : ℝ) : ℝ :=
  2 * Real.exp (rateM_A T lam L K₀ / 2 * T)

/-! ### Stationary case `L = 0` -/

/-- If `slopeR φ x₀ = 0`, then any `EVI_λ` solution starting at `x₀` is constant. -/
private theorem evi_stationary_of_slope_zero {φ : X → EReal} {lam ℓ T : ℝ} {u : ℝ → X} {x₀ : X}
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (_hlam : -ℓ ≤ lam) (_hT : 0 ≤ T)
    (hw : MSConvex φ (-ℓ)) (hx₀ : x₀ ∈ dom φ)
    (hfin : metricSlope φ x₀ < ⊤) (hL0 : slopeR φ x₀ = 0)
    (hu0 : u 0 = x₀) (hu : IsEVISolutionUpTo φ lam T u) :
    ∀ t ∈ Icc 0 T, u t = x₀ := by
  let v : ℝ → ℝ := fun r => Fsq x₀ (u r)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    continuousOn_const.mul ((continuousOn_dist hu.continuousOn continuousOn_const).pow 2)
  have hv_ineq : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
      v y - v x ≤ ∫ r in x..y, ((ℓ + |lam|) * v r + 0) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    have hevi := hu.evi x₀ hx₀ x y hx hlt hy
    unfold EVIInequality at hevi
    have hint1 := hu.intervalIntegrable_integrand hbot x₀ hx hxy hy
    have hint2 : IntervalIntegrable (fun r => (φ x₀).toReal) volume x y := intervalIntegrable_const
    have hint_diff : IntervalIntegrable
        (fun r => (φ x₀).toReal - ((φ (u r)).toReal + lam / 2 * dist (u r) x₀ ^ 2)) volume x y :=
      hint2.sub hint1
    have hint_rhs : IntervalIntegrable (fun r => (ℓ + |lam|) * v r + 0) volume x y := by
      have hc : ContinuousOn (fun r => (ℓ + |lam|) * v r + 0) (Icc x y) :=
        (continuousOn_const.mul (hv_cont.mono (Icc_subset_Icc hx hy))).add continuousOn_const
      exact hc.intervalIntegrable_of_Icc hxy
    have hstep1 : v y - v x ≤
        ∫ r in x..y, ((φ x₀).toReal - ((φ (u r)).toReal + lam / 2 * dist (u r) x₀ ^ 2)) := by
      rw [intervalIntegral.integral_sub hint2 hint1, intervalIntegral.integral_const, smul_eq_mul]
      dsimp [v, Fsq]
      linarith
    refine hstep1.trans (intervalIntegral.integral_mono_on hxy hint_diff hint_rhs fun r hr => ?_)
    have hrT : r ∈ Icc 0 T := ⟨hx.trans hr.1, hr.2.trans hy⟩
    have hsl := cp_euler_slope_endpoint hbot hℓ hw hx₀ hfin (hu.mem_dom r hrT)
    rw [hL0, zero_mul, zero_add, dist_comm x₀ (u r)] at hsl
    have hlam_bd : -(lam / 2 * dist (u r) x₀ ^ 2) ≤ |lam| / 2 * dist (u r) x₀ ^ 2 := by
      have := neg_abs_le lam
      nlinarith [sq_nonneg (dist (u r) x₀)]
    dsimp [v, Fsq]
    linarith
  intro t ht
  have hgr := integral_gronwall ht.1 (by positivity : 0 ≤ ℓ + |lam|)
    (hv_cont.mono (Icc_subset_Icc le_rfl ht.2)) intervalIntegrable_const (fun _ _ => le_rfl)
    (fun x y hx hxy hy => hv_ineq x y hx hxy (hy.trans ht.2))
  simp only [v, Fsq, hu0, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, intervalIntegral.integral_zero, add_zero] at hgr
  have hd0 : dist (u t) x₀ = 0 := by nlinarith [sq_nonneg (dist (u t) x₀)]
  exact dist_eq_zero.1 hd0

/-! ### Private residual integral bound (Step 2 of `p:rate-M`) -/

private theorem cellIdx_eq_of_Ioc {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn1 : 1 ≤ n) {r : ℝ}
    (hr1 : ((n - 1 : ℕ) : ℝ) * τ < r) (hr2 : r ≤ (n : ℝ) * τ) :
    (if r ≤ 0 then 1 else Nat.ceil (r / τ)) = n := by
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr1
  rw [ite_eq_right_iff.2 fun h => absurd hr0 (not_lt.2 h), Nat.ceil_eq_iff (by omega : n ≠ 0)]
  refine ⟨(lt_div_iff₀ hτ).2 hr1, (div_le_iff₀ hτ).2 hr2⟩

/-- Complete-step upper and lower bounds for the exact integral of `R₁` on `[(n - 1) * τ, n * τ]`. -/
private theorem rateM_R1_step_bounds {φ : X → EReal} {ℓ τ M ω_τ : ℝ}
    {N₀ : ℕ} {U : ℕ → X} {χ : X → ℝ}
    (hS : EStanding φ ℓ τ (N₀ + 1) U) (hM0 : 0 ≤ M) (hω0 : 0 ≤ ω_τ)
    (hstep_M : ∀ n ≤ N₀, dist (U n) (U (n + 1)) ≤ M * τ)
    (hslope_M : ∀ n ≤ N₀ + 1, slopeR φ (U n) ≤ M)
    (hχ_range : ∀ n ≤ N₀ + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ N₀, |χ (U (n + 1)) - χ (U n)| ≤ ω_τ)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N₀) :
    let e : ℕ → ℝ := fun k => (φ (U (k - 1))).toReal - (φ (U k)).toReal;
    let val : ℝ := (1 / 2 * (1 - χ (U n)) * (τ * e n - dseq U n ^ 2) +
      1 / 2 * (χ (U n) - χ (U (n - 1))) * τ * e n);
    -(ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) ≤ val ∧
      val ≤ τ ^ 2 / 4 * (slopeR φ (U (n - 1)) ^ 2 - slopeR φ (U n) ^ 2) +
        3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2 := by
  intro e val
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have hsmall := hS.small
  have he_lo : (1 / τ - ℓ / 2) * dseq U (m + 1) ^ 2 ≤ e (m + 1) := by
    simpa [e, dseq_succ] using hS.cp_euler_c (n := m) (by omega)
  have he_hi : e (m + 1) ≤ slopeR φ (U m) * dseq U (m + 1) + ℓ / 2 * dseq U (m + 1) ^ 2 := by
    simpa [e, dseq_succ] using cp_euler_slope_endpoint hS.neverBot hℓ hS.weak
      (hS.mem_dom (by omega)) (hS.slope_fin_all m (by omega)) (hS.mem_dom (by omega))
  have he_nn : 0 ≤ e (m + 1) := by
    have hcoef : 0 ≤ 1 / τ - ℓ / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hτ]; linarith
    exact (mul_nonneg hcoef (sq_nonneg _)).trans he_lo
  have hd_le : dseq U (m + 1) ≤ M * τ := by rw [dseq_succ]; exact hstep_M m (by omega)
  have hsq_d : dseq U (m + 1) ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ dist_nonneg hd_le 2
  have he_M : e (m + 1) ≤ 5 / 4 * M ^ 2 * τ := by
    have hmul1 : slopeR φ (U m) * dseq U (m + 1) ≤ M * (M * τ) :=
      mul_le_mul (hslope_M m (by omega)) hd_le dist_nonneg hM0
    have hmul2 : ℓ / 2 * dseq U (m + 1) ^ 2 ≤ ℓ / 2 * (M * τ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_d (by positivity)
    have hmul3 : ℓ / 2 * (M * τ) ^ 2 ≤ 1 / 4 * M ^ 2 * τ := by
      have : ℓ / 2 * (M * τ) ^ 2 = (ℓ * τ) * (M ^ 2 * τ / 2) := by ring
      rw [this]; nlinarith [sq_nonneg M]
    linarith
  have h1χ_nn : 0 ≤ 1 - χ (U (m + 1)) := by linarith [(hχ_range (m + 1) (by omega)).2]
  have h1χ_le1 : 1 - χ (U (m + 1)) ≤ 1 := by linarith [(hχ_range (m + 1) (by omega)).1]
  have hmod := hχ_mod m (by omega)
  constructor
  · -- Lower bound
    have hte_lb : -(ℓ / 2 * (M * τ) ^ 2 * τ) ≤ τ * e (m + 1) - dseq U (m + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left he_lo hτ.le
      have halg : τ * ((1 / τ - ℓ / 2) * dseq U (m + 1) ^ 2) =
          dseq U (m + 1) ^ 2 - ℓ / 2 * dseq U (m + 1) ^ 2 * τ := by field_simp
      have hmul_sq : ℓ / 2 * dseq U (m + 1) ^ 2 * τ ≤ ℓ / 2 * (M * τ) ^ 2 * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_d (by positivity)) hτ.le
      linarith
    have hp1 : -(ℓ / 4 * M ^ 2 * τ ^ 3) ≤ 1 / 2 * (1 - χ (U (m + 1))) * (τ * e (m + 1) - dseq U (m + 1) ^ 2) := by
      have hb := mul_le_mul_of_nonneg_left hte_lb (by positivity : 0 ≤ 1 / 2 * (1 - χ (U (m + 1))))
      have hc : (1 - χ (U (m + 1))) * (ℓ / 2 * (M * τ) ^ 2 * τ) ≤ 1 * (ℓ / 2 * (M * τ) ^ 2 * τ) :=
        mul_le_mul_of_nonneg_right h1χ_le1 (by positivity)
      linarith
    have hp2 : -(5 / 8 * M ^ 2 * ω_τ * τ ^ 2) ≤ 1 / 2 * (χ (U (m + 1)) - χ (U m)) * τ * e (m + 1) := by
      have hch : -ω_τ ≤ χ (U (m + 1)) - χ (U m) := (abs_le.1 hmod).1
      have ha : (-ω_τ) * (1 / 2 * τ * e (m + 1)) ≤ (χ (U (m + 1)) - χ (U m)) * (1 / 2 * τ * e (m + 1)) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
      have hb : (1 / 2 * ω_τ * τ) * e (m + 1) ≤ (1 / 2 * ω_τ * τ) * (5 / 4 * M ^ 2 * τ) :=
        mul_le_mul_of_nonneg_left he_M (by positivity)
      linarith
    dsimp [val]; linarith
  · -- Upper bound
    have hsn_le : slopeR φ (U (m + 1)) ≤ dseq U (m + 1) / τ := by
      rw [dseq_succ]
      exact ms_step_slope_toReal_le hS.neverBot hτ (hS.scheme.step m (by omega)) (hS.mem_dom (by omega))
    have hsn_nn : 0 ≤ slopeR φ (U (m + 1)) := by
      dsimp [slopeR]; exact EReal.toReal_nonneg (EVIPaper.Sec2.metricSlope_nonneg φ _)
    have hte_ub : τ * e (m + 1) - dseq U (m + 1) ^ 2 ≤
        τ ^ 2 / 2 * (slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2) + ℓ / 2 * M ^ 2 * τ ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left he_hi hτ.le
      have hcs : τ * slopeR φ (U m) * dseq U (m + 1) ≤
          τ ^ 2 / 2 * slopeR φ (U m) ^ 2 + dseq U (m + 1) ^ 2 / 2 := by
        nlinarith [sq_nonneg (τ * slopeR φ (U m) - dseq U (m + 1))]
      have hsq_sn : τ ^ 2 * slopeR φ (U (m + 1)) ^ 2 ≤ dseq U (m + 1) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hsn_le hτ.le
        rw [mul_div_cancel₀ _ hτ.ne'] at h
        have := pow_le_pow_left₀ (mul_nonneg hτ.le hsn_nn) h 2
        linarith
      have hmul_sq : τ * (ℓ / 2 * dseq U (m + 1) ^ 2) ≤ τ * (ℓ / 2 * (M * τ) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_d (by positivity)) hτ.le
      linarith
    have hd3 := hS.cp_euler_d3 (n := m) (by omega)
    have h1ℓ_nn : 0 ≤ 1 - ℓ * τ := by linarith [hS.half_le]
    have hAn_nn : 0 ≤ slopeR φ (U m) ^ 2 - (1 - ℓ * τ) ^ 2 * slopeR φ (U (m + 1)) ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg h1ℓ_nn hsn_nn) hd3 2
      linarith
    have hBn_nn : 0 ≤ (2 * ℓ * τ - (ℓ * τ) ^ 2) * slopeR φ (U (m + 1)) ^ 2 := by
      have : 0 ≤ 2 * ℓ * τ - (ℓ * τ) ^ 2 := by nlinarith [mul_nonneg hℓ hτ.le, hsmall]
      exact mul_nonneg this (sq_nonneg _)
    have hdiff_s : (1 - χ (U (m + 1))) * (slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2) ≤
        (slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2) + 2 * ℓ * M ^ 2 * τ := by
      have hA_eq : slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2 =
          (slopeR φ (U m) ^ 2 - (1 - ℓ * τ) ^ 2 * slopeR φ (U (m + 1)) ^ 2) -
          (2 * ℓ * τ - (ℓ * τ) ^ 2) * slopeR φ (U (m + 1)) ^ 2 := by ring
      have hstepA : (1 - χ (U (m + 1))) * (slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2) ≤
          slopeR φ (U m) ^ 2 - (1 - ℓ * τ) ^ 2 * slopeR φ (U (m + 1)) ^ 2 := by
        rw [hA_eq]; nlinarith
      have hsn_M : slopeR φ (U (m + 1)) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hsn_nn (hslope_M (m + 1) (by omega)) 2
      have hB_le : (2 * ℓ * τ - (ℓ * τ) ^ 2) * slopeR φ (U (m + 1)) ^ 2 ≤ 2 * ℓ * M ^ 2 * τ := by
        have h1 : (2 * ℓ * τ - (ℓ * τ) ^ 2) * slopeR φ (U (m + 1)) ^ 2 ≤
            (2 * ℓ * τ) * slopeR φ (U (m + 1)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ℓ * τ)]) (sq_nonneg _)
        have h2 : (2 * ℓ * τ) * slopeR φ (U (m + 1)) ^ 2 ≤ (2 * ℓ * τ) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsn_M (by positivity)
        linarith
      linarith
    have hp1 : 1 / 2 * (1 - χ (U (m + 1))) * (τ * e (m + 1) - dseq U (m + 1) ^ 2) ≤
        τ ^ 2 / 4 * (slopeR φ (U m) ^ 2 - slopeR φ (U (m + 1)) ^ 2) + 3 * ℓ / 4 * M ^ 2 * τ ^ 3 := by
      have ha := mul_le_mul_of_nonneg_left hte_ub (by positivity : 0 ≤ 1 / 2 * (1 - χ (U (m + 1))))
      have hb : (1 - χ (U (m + 1))) * (ℓ / 4 * M ^ 2 * τ ^ 3) ≤ 1 * (ℓ / 4 * M ^ 2 * τ ^ 3) :=
        mul_le_mul_of_nonneg_right h1χ_le1 (by positivity)
      have hc := mul_le_mul_of_nonneg_left hdiff_s (by positivity : 0 ≤ τ ^ 2 / 4)
      linarith
    have hp2 : 1 / 2 * (χ (U (m + 1)) - χ (U m)) * τ * e (m + 1) ≤ 5 / 8 * M ^ 2 * ω_τ * τ ^ 2 := by
      have hch : χ (U (m + 1)) - χ (U m) ≤ ω_τ := (abs_le.1 hmod).2
      have ha : (χ (U (m + 1)) - χ (U m)) * (1 / 2 * τ * e (m + 1)) ≤ ω_τ * (1 / 2 * τ * e (m + 1)) :=
        mul_le_mul_of_nonneg_right hch (by positivity)
      have hb : (1 / 2 * ω_τ * τ) * e (m + 1) ≤ (1 / 2 * ω_τ * τ) * (5 / 4 * M ^ 2 * τ) :=
        mul_le_mul_of_nonneg_left he_M (by positivity)
      linarith
    dsimp [val]; linarith

/-- Partial-cell remainder bound `|∫_{kτ}^t R1_cell(k+1, r) dr| ≤ 7/4 * M^2 * τ^2`. -/
private theorem rateM_R1_rem_bound {τ M χ0 χ1 e1 d1 t : ℝ} {k : ℕ}
    (hτ : 0 < τ) (_hM0 : 0 ≤ M)
    (hχ0 : 0 ≤ χ0 ∧ χ0 ≤ 1) (hχ1 : 0 ≤ χ1 ∧ χ1 ≤ 1)
    (he0 : 0 ≤ e1) (heM : e1 ≤ 5 / 4 * M ^ 2 * τ)
    (hd0 : 0 ≤ d1) (hdM : d1 ≤ M * τ)
    (hk_le : (k : ℝ) * τ ≤ t) (htk_le : t ≤ ((k + 1 : ℕ) : ℝ) * τ) :
    |∫ r in ((k : ℝ) * τ)..t,
      ((1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 - (1 - χ1) / (2 * τ) * d1 ^ 2)| ≤
      7 / 4 * M ^ 2 * τ ^ 2 := by
  have h1χ0 : 0 ≤ 1 - χ0 ∧ 1 - χ0 ≤ 1 := ⟨by linarith, by linarith⟩
  have h1χ1 : 0 ≤ 1 - χ1 ∧ 1 - χ1 ≤ 1 := ⟨by linarith, by linarith⟩
  have hd_sq : d1 ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ hd0 hdM 2
  have hterm2_nn : 0 ≤ (1 - χ1) / (2 * τ) * d1 ^ 2 :=
    mul_nonneg (div_nonneg h1χ1.1 (by positivity)) (sq_nonneg d1)
  have hterm2_le : (1 - χ1) / (2 * τ) * d1 ^ 2 ≤ 1 / 2 * M ^ 2 * τ := by
    have h1 : (1 - χ1) / (2 * τ) ≤ 1 / (2 * τ) :=
      div_le_div_of_nonneg_right h1χ1.2 (by positivity)
    have h2 := mul_le_mul h1 hd_sq (sq_nonneg _) (by positivity)
    have h3 : 1 / (2 * τ) * (M * τ) ^ 2 = 1 / 2 * M ^ 2 * τ := by field_simp
    linarith
  have hpt : ∀ r ∈ Icc ((k : ℝ) * τ) t,
      |(1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 - (1 - χ1) / (2 * τ) * d1 ^ 2| ≤
        7 / 4 * M ^ 2 * τ := by
    intro r ⟨hr1, hr2⟩
    have hθ0 : 0 ≤ (r - (k : ℝ) * τ) / τ := div_nonneg (sub_nonneg.2 hr1) hτ.le
    have hθ1 : (r - (k : ℝ) * τ) / τ ≤ 1 := by
      rw [div_le_one hτ]
      have : r ≤ ((k + 1 : ℕ) : ℝ) * τ := hr2.trans htk_le
      push_cast at this; linarith
    have h1θ : 0 ≤ 1 - (r - (k : ℝ) * τ) / τ ∧ 1 - (r - (k : ℝ) * τ) / τ ≤ 1 :=
      ⟨by linarith, by linarith⟩
    have hprod_nn : 0 ≤ (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) := mul_nonneg h1θ.1 h1χ0.1
    have hprod_le1 : (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) ≤ 1 := by
      calc (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0)
          ≤ 1 * 1 := mul_le_mul h1θ.2 h1χ0.2 h1χ0.1 zero_le_one
        _ = 1 := one_mul 1
    have hterm1_nn : 0 ≤ (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 :=
      mul_nonneg hprod_nn he0
    have hterm1_le : (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 ≤ 5 / 4 * M ^ 2 * τ :=
      (mul_le_mul hprod_le1 heM he0 zero_le_one).trans (by rw [one_mul])
    rw [abs_le]
    constructor <;> linarith
  have habs_int :
      |∫ r in ((k : ℝ) * τ)..t,
        ((1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 - (1 - χ1) / (2 * τ) * d1 ^ 2)| ≤
      (7 / 4 * M ^ 2 * τ) * (t - (k : ℝ) * τ) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 7 / 4 * M ^ 2 * τ)
      (a := (k : ℝ) * τ) (b := t)
      (f := fun r => (1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 - (1 - χ1) / (2 * τ) * d1 ^ 2)
      fun r hr => by
        rw [uIoc_of_le hk_le] at hr
        simpa [Real.norm_eq_abs] using hpt r ⟨hr.1.le, hr.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hk_le)] at h1
    linarith
  have hlen : t - (k : ℝ) * τ ≤ τ := by push_cast at htk_le; linarith
  calc |∫ r in ((k : ℝ) * τ)..t,
        ((1 - (r - (k : ℝ) * τ) / τ) * (1 - χ0) * e1 - (1 - χ1) / (2 * τ) * d1 ^ 2)|
      ≤ (7 / 4 * M ^ 2 * τ) * (t - (k : ℝ) * τ) := habs_int
    _ ≤ (7 / 4 * M ^ 2 * τ) * τ := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 7 / 4 * M ^ 2 * τ ^ 2 := by ring

/-- Step 2 bound on `∫_0^t R₁(r) dr` for `t ∈ [0, N₀ τ]` with `N₀ = ⌈T / τ⌉`. -/
private theorem rateM_R1_integral_bound {φ : X → EReal} {ℓ τ T M ω_τ : ℝ}
    {N₀ : ℕ} {U : ℕ → X} {χ : X → ℝ}
    (hS : EStanding φ ℓ τ (N₀ + 1) U) (_hT : 0 < T) (hM0 : 0 ≤ M) (hω0 : 0 ≤ ω_τ)
    (hL_le_M : slopeR φ (U 0) ≤ M)
    (hstep_M : ∀ n ≤ N₀, dist (U n) (U (n + 1)) ≤ M * τ)
    (hslope_M : ∀ n ≤ N₀ + 1, slopeR φ (U n) ≤ M)
    (hχ_range : ∀ n ≤ N₀ + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ N₀, |χ (U (n + 1)) - χ (U n)| ≤ ω_τ) :
    let e : ℕ → ℝ := fun n => (φ (U (n - 1))).toReal - (φ (U n)).toReal
    let cellIdx : ℝ → ℕ := fun r => if r ≤ 0 then 1 else Nat.ceil (r / τ)
    let R1 : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      (1 - θ) * (1 - χ (U (n - 1))) * e n - (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2
    IntervalIntegrable R1 volume 0 ((N₀ : ℝ) * τ) ∧
      ∀ t ∈ Icc (0 : ℝ) T, t ≤ (N₀ : ℝ) * τ →
        |∫ r in (0 : ℝ)..t, R1 r| ≤ (2 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) := by
  intro e cellIdx R1
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have hsmall := hS.small
  have he_nn : ∀ n, 1 ≤ n → n ≤ N₀ + 1 → 0 ≤ e n := by
    intro n hn1 hnN
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hlo : (1 / τ - ℓ / 2) * dseq U (m + 1) ^ 2 ≤ e (m + 1) := by
      simpa [e, dseq_succ] using hS.cp_euler_c (n := m) (by omega)
    have hcoef : 0 ≤ 1 / τ - ℓ / 2 := by
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hτ]; linarith
    exact (mul_nonneg hcoef (sq_nonneg _)).trans hlo
  have he_M : ∀ n, 1 ≤ n → n ≤ N₀ + 1 → e n ≤ 5 / 4 * M ^ 2 * τ := by
    intro n hn1 hnN
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : e (m + 1) ≤ slopeR φ (U m) * dseq U (m + 1) + ℓ / 2 * dseq U (m + 1) ^ 2 := by
      simpa [e, dseq_succ] using cp_euler_slope_endpoint hS.neverBot hℓ hS.weak
        (hS.mem_dom (by omega)) (hS.slope_fin_all m (by omega)) (hS.mem_dom (by omega))
    have hd : dseq U (m + 1) ≤ M * τ := by rw [dseq_succ]; exact hstep_M m (by omega)
    have hmul1 : slopeR φ (U m) * dseq U (m + 1) ≤ M * (M * τ) :=
      mul_le_mul (hslope_M m (by omega)) hd dist_nonneg hM0
    have hmul2 : ℓ / 2 * dseq U (m + 1) ^ 2 ≤ ℓ / 2 * (M * τ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) (by positivity)
    have hmul3 : ℓ / 2 * (M * τ) ^ 2 ≤ 1 / 4 * M ^ 2 * τ := by
      have : ℓ / 2 * (M * τ) ^ 2 = (ℓ * τ) * (M ^ 2 * τ / 2) := by ring
      rw [this]; nlinarith [sq_nonneg M]
    linarith
  let R1_cell : ℕ → ℝ → ℝ := fun n r =>
    (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * (1 - χ (U (n - 1))) * e n -
      (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2
  have hR1_cell_cont : ∀ n, Continuous (R1_cell n) := fun n => by dsimp [R1_cell]; fun_prop
  have hR1_cell_int : ∀ n, 1 ≤ n → ∀ x y : ℝ,
      ((n - 1 : ℕ) : ℝ) * τ ≤ x → x ≤ y → y ≤ (n : ℝ) * τ →
      IntervalIntegrable R1 volume x y ∧
      ∫ r in x..y, R1 r = ∫ r in x..y, R1_cell n r := by
    intro n hn1 x y hx hxy hy
    have hcont_int : IntervalIntegrable (R1_cell n) volume x y :=
      (hR1_cell_cont n).intervalIntegrable x y
    have hae : ∀ᵐ r ∂volume, r ∈ uIoc x y → R1 r = R1_cell n r := by
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ y := by simp [ae_iff]
      filter_upwards [hne] with r hry hr
      rw [uIoc_of_le hxy] at hr
      have hci := cellIdx_eq_of_Ioc hτ hn1 (lt_of_le_of_lt hx hr.1) (hr.2.trans hy)
      dsimp [R1, R1_cell, cellIdx]; rw [hci]
    refine ⟨hcont_int.congr_ae ?_, intervalIntegral.integral_congr_ae hae⟩
    change ∀ᵐ r ∂(volume.restrict (uIoc x y)), R1_cell n r = R1 r
    rw [ae_restrict_iff' measurableSet_uIoc]
    exact hae.mono fun r hr hrm => (hr hrm).symm
  have hR1_int_upto : ∀ k ≤ N₀, IntervalIntegrable R1 volume 0 ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (hR1_cell_int (j + 1) (by omega) ((j : ℝ) * τ)
        (((j + 1 : ℕ) : ℝ) * τ) (by simp) (by push_cast; nlinarith) le_rfl).1
  refine ⟨hR1_int_upto N₀ le_rfl, ?_⟩
  have hstep_exact : ∀ n, 1 ≤ n →
      ∫ r in (((n - 1 : ℕ) : ℝ) * τ)..((n : ℝ) * τ), R1_cell n r =
        1 / 2 * (1 - χ (U n)) * (τ * e n - dseq U n ^ 2) +
          1 / 2 * (χ (U n) - χ (U (n - 1))) * τ * e n := by
    intro n hn1
    set a := ((n - 1 : ℕ) : ℝ) * τ
    set b := (n : ℝ) * τ
    have hba : b - a = τ := by
      dsimp [a, b]; rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    let F : ℝ → ℝ := fun r =>
      -(τ / 2) * (1 - (r - a) / τ) ^ 2 * (1 - χ (U (n - 1))) * e n -
        (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * r
    have hF_deriv : ∀ r ∈ uIcc a b, HasDerivAt F (R1_cell n r) r := by
      intro r _
      have h1 : HasDerivAt (fun s : ℝ => 1 - (s - a) / τ) (-(1 / τ)) r := by
        have := ((hasDerivAt_id r).sub_const a).div_const τ
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub this
      have h2 : HasDerivAt (fun s : ℝ => (1 - (s - a) / τ) ^ 2)
          (2 * (1 - (r - a) / τ) ^ 1 * (-(1 / τ))) r := h1.pow 2
      have h3 := ((h2.const_mul (-(τ / 2))).mul_const (1 - χ (U (n - 1)))).mul_const (e n)
      have h4 := (hasDerivAt_id r).const_mul ((1 - χ (U n)) / (2 * τ) * dseq U n ^ 2)
      convert h3.fun_sub h4 using 1
      · funext i; rfl
      · dsimp only [R1_cell, a]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv ((hR1_cell_cont n).intervalIntegrable a b)]
    dsimp [F]
    have h1 : (b - a) / τ = 1 := by rw [hba, div_self hτ.ne']
    have h2 : (a - a) / τ = 0 := by simp
    rw [h1, h2]
    have h3 : (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * b -
        (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * a =
        1 / 2 * (1 - χ (U n)) * dseq U n ^ 2 := by
      have ha : (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * b -
          (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * a =
          (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2 * (b - a) := by ring
      rw [ha, hba]; field_simp
    have h5 : -(τ / 2) * (1 - 1) ^ 2 * (1 - χ (U (n - 1))) * e n = 0 := by ring
    have h6 : -(τ / 2) * (1 - 0) ^ 2 * (1 - χ (U (n - 1))) * e n =
        -(1 / 2 * (1 - χ (U (n - 1))) * τ * e n) := by ring
    linarith
  have hstep_lb : ∀ n, 1 ≤ n → n ≤ N₀ →
      -(ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) ≤
        ∫ r in (((n - 1 : ℕ) : ℝ) * τ)..((n : ℝ) * τ), R1 r := by
    intro n hn1 hnN
    rw [(hR1_cell_int n hn1 _ _ le_rfl (by rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith) le_rfl).2,
      hstep_exact n hn1]
    exact (rateM_R1_step_bounds hS hM0 hω0 hstep_M hslope_M hχ_range hχ_mod hn1 hnN).1
  have hstep_ub : ∀ n, 1 ≤ n → n ≤ N₀ →
      ∫ r in (((n - 1 : ℕ) : ℝ) * τ)..((n : ℝ) * τ), R1 r ≤
        τ ^ 2 / 4 * (slopeR φ (U (n - 1)) ^ 2 - slopeR φ (U n) ^ 2) +
          3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2 := by
    intro n hn1 hnN
    rw [(hR1_cell_int n hn1 _ _ le_rfl (by rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith) le_rfl).2,
      hstep_exact n hn1]
    exact (rateM_R1_step_bounds hS hM0 hω0 hstep_M hslope_M hχ_range hχ_mod hn1 hnN).2
  -- Bound the integral over `[0, t]` by splitting at `k = ⌊t / τ⌋` (`k * τ ≤ t ≤ (k + 1) * τ`).
  intro t ⟨ht0, htT⟩ htN
  set k : ℕ := Nat.floor (t / τ)
  have hk_le : (k : ℝ) * τ ≤ t := by
    have := (Nat.floor_le (div_nonneg ht0 hτ.le))
    exact (le_div_iff₀ hτ).1 this
  have htk_lt : t < ((k + 1 : ℕ) : ℝ) * τ := by
    have := Nat.lt_floor_add_one (t / τ)
    push_cast
    exact (div_lt_iff₀ hτ).1 this
  have hk_le_N₀ : k ≤ N₀ := by
    have h1 : (k : ℝ) * τ ≤ (N₀ : ℝ) * τ := hk_le.trans htN
    exact Nat.cast_le.1 (le_of_mul_le_mul_right h1 hτ)
  -- Sum complete steps `0 .. k * τ`.
  have hsum_k : ∫ r in (0 : ℝ)..((k : ℝ) * τ), R1 r =
      ∑ j ∈ Finset.range k, ∫ r in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), R1 r := by
    have h0 : ((0 : ℕ) : ℝ) * τ = 0 := by simp
    rw [← h0]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun j hj =>
      (hR1_cell_int (j + 1) (by omega) ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ)
        (by simp) (by push_cast; nlinarith) le_rfl).1).symm
  have hcomp_lb : -(ℓ / 4 * T * M ^ 2 * τ ^ 2 + 5 / 8 * T * M ^ 2 * ω_τ * τ) ≤
      ∫ r in (0 : ℝ)..((k : ℝ) * τ), R1 r := by
    rw [hsum_k]
    have h1 : ∑ _j ∈ Finset.range k, (-(ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2)) ≤
        ∑ j ∈ Finset.range k, ∫ r in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), R1 r :=
      Finset.sum_le_sum fun j hj => by
        have hj' : j < k := Finset.mem_range.1 hj
        simpa using hstep_lb (j + 1) (by omega) (by omega)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hkT : (k : ℝ) * τ ≤ T := hk_le.trans htT
    have hk1 : (k : ℝ) * (ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) ≤
        T * (ℓ / 4 * M ^ 2 * τ ^ 2 + 5 / 8 * M ^ 2 * ω_τ * τ) := by
      have ha : (k : ℝ) * (ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) =
          ((k : ℝ) * τ) * (ℓ / 4 * M ^ 2 * τ ^ 2 + 5 / 8 * M ^ 2 * ω_τ * τ) := by ring
      rw [ha]
      exact mul_le_mul_of_nonneg_right hkT (by positivity)
    linarith
  have hcomp_ub : ∫ r in (0 : ℝ)..((k : ℝ) * τ), R1 r ≤
      1 / 4 * M ^ 2 * τ ^ 2 + 3 * ℓ / 4 * T * M ^ 2 * τ ^ 2 + 5 / 8 * T * M ^ 2 * ω_τ * τ := by
    rw [hsum_k]
    have h1 : ∑ j ∈ Finset.range k, ∫ r in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), R1 r ≤
        ∑ j ∈ Finset.range k,
          (τ ^ 2 / 4 * (slopeR φ (U j) ^ 2 - slopeR φ (U (j + 1)) ^ 2) +
            3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) :=
      Finset.sum_le_sum fun j hj => by
        have hj' : j < k := Finset.mem_range.1 hj
        simpa using hstep_ub (j + 1) (by omega) (by omega)
    have htel : ∑ j ∈ Finset.range k, (slopeR φ (U j) ^ 2 - slopeR φ (U (j + 1)) ^ 2) =
        slopeR φ (U 0) ^ 2 - slopeR φ (U k) ^ 2 := by
      have := Finset.sum_range_sub (fun j => -(slopeR φ (U j) ^ 2)) k
      simpa [sub_eq_add_neg, add_comm] using this
    have hsum_eq : ∑ j ∈ Finset.range k,
          (τ ^ 2 / 4 * (slopeR φ (U j) ^ 2 - slopeR φ (U (j + 1)) ^ 2) +
            3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) =
        τ ^ 2 / 4 * (slopeR φ (U 0) ^ 2 - slopeR φ (U k) ^ 2) +
          (k : ℝ) * (3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum_eq] at h1
    have hL0_nn : 0 ≤ slopeR φ (U 0) := by
      dsimp [slopeR]; exact EReal.toReal_nonneg (EVIPaper.Sec2.metricSlope_nonneg φ _)
    have hL2 : slopeR φ (U 0) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hL0_nn hL_le_M 2
    have hkT : (k : ℝ) * τ ≤ T := hk_le.trans htT
    have hk2 : (k : ℝ) * (3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) ≤
        T * (3 * ℓ / 4 * M ^ 2 * τ ^ 2 + 5 / 8 * M ^ 2 * ω_τ * τ) := by
      have ha : (k : ℝ) * (3 * ℓ / 4 * M ^ 2 * τ ^ 3 + 5 / 8 * M ^ 2 * ω_τ * τ ^ 2) =
          ((k : ℝ) * τ) * (3 * ℓ / 4 * M ^ 2 * τ ^ 2 + 5 / 8 * M ^ 2 * ω_τ * τ) := by ring
      rw [ha]
      exact mul_le_mul_of_nonneg_right hkT (by positivity)
    have hlead : τ ^ 2 / 4 * (slopeR φ (U 0) ^ 2 - slopeR φ (U k) ^ 2) ≤ 1 / 4 * M ^ 2 * τ ^ 2 := by
      have : slopeR φ (U 0) ^ 2 - slopeR φ (U k) ^ 2 ≤ M ^ 2 := by linarith [sq_nonneg (slopeR φ (U k))]
      nlinarith [sq_nonneg τ]
    linarith
  -- Remainder partial cell `[k * τ, t]`.
  have hrem_abs : |∫ r in ((k : ℝ) * τ)..t, R1 r| ≤ 7 / 4 * M ^ 2 * τ ^ 2 := by
    rcases eq_or_lt_of_le hk_le with heq | hlt
    · rw [heq, intervalIntegral.integral_same, abs_zero]; positivity
    have hk_lt_N₀ : k < N₀ := by
      have : (k : ℝ) * τ < (N₀ : ℝ) * τ := lt_of_lt_of_le hlt htN
      exact Nat.cast_lt.1 (lt_of_mul_lt_mul_right this hτ.le)
    rw [(hR1_cell_int (k + 1) (by omega) ((k : ℝ) * τ) t (by simp) hk_le htk_lt.le).2]
    simpa [R1_cell, dseq_succ] using rateM_R1_rem_bound hτ hM0
      (hχ_range k (by omega)) (hχ_range (k + 1) (by omega))
      (he_nn (k + 1) (by omega) (by omega)) (he_M (k + 1) (by omega) (by omega))
      dist_nonneg (hstep_M k (by omega)) hk_le htk_lt.le
  -- Combine `[0, k * τ]` and `[k * τ, t]`.
  have hadj : ∫ r in (0 : ℝ)..t, R1 r =
      (∫ r in (0 : ℝ)..((k : ℝ) * τ), R1 r) + (∫ r in ((k : ℝ) * τ)..t, R1 r) := by
    have h1 := hR1_int_upto k hk_le_N₀
    have h2 : IntervalIntegrable R1 volume ((k : ℝ) * τ) t :=
      (hR1_int_upto N₀ le_rfl).mono_set (by
        rw [uIcc_of_le hk_le, uIcc_of_le (by positivity)]
        exact Icc_subset_Icc (by positivity) htN)
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  rw [hadj, abs_le]
  have hr1 := (abs_le.1 hrem_abs).1
  have hr2 := (abs_le.1 hrem_abs).2
  have hterm_nn1 : 0 ≤ M ^ 2 * τ ^ 2 := by positivity
  have hterm_nn2 : 0 ≤ M ^ 2 * (ω_τ * τ) := mul_nonneg (sq_nonneg M) (mul_nonneg hω0 hτ.le)
  have hterm_nn3 : 0 ≤ T * (M ^ 2 * τ ^ 2) := mul_nonneg _hT.le hterm_nn1
  have hterm_nn4 : 0 ≤ T * (M ^ 2 * (ω_τ * τ)) := mul_nonneg _hT.le hterm_nn2
  have hterm_nn5 : 0 ≤ ℓ * T * (M ^ 2 * τ ^ 2) := mul_nonneg (mul_nonneg hℓ _hT.le) hterm_nn1
  have hterm_nn6 : 0 ≤ ℓ * T * (M ^ 2 * (ω_τ * τ)) := mul_nonneg (mul_nonneg hℓ _hT.le) hterm_nn2
  have hexp : (2 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) =
      2 * (M ^ 2 * τ ^ 2) + 2 * (M ^ 2 * (ω_τ * τ)) + T * (M ^ 2 * τ ^ 2) +
        T * (M ^ 2 * (ω_τ * τ)) + ℓ * T * (M ^ 2 * τ ^ 2) + ℓ * T * (M ^ 2 * (ω_τ * τ)) := by
    ring
  have hlb_eq : ℓ / 4 * T * M ^ 2 * τ ^ 2 + 5 / 8 * T * M ^ 2 * ω_τ * τ + 7 / 4 * M ^ 2 * τ ^ 2 =
      1 / 4 * (ℓ * T * (M ^ 2 * τ ^ 2)) + 5 / 8 * (T * (M ^ 2 * (ω_τ * τ))) +
        7 / 4 * (M ^ 2 * τ ^ 2) := by ring
  have hub_eq : 1 / 4 * M ^ 2 * τ ^ 2 + 3 * ℓ / 4 * T * M ^ 2 * τ ^ 2 +
      5 / 8 * T * M ^ 2 * ω_τ * τ + 7 / 4 * M ^ 2 * τ ^ 2 =
      2 * (M ^ 2 * τ ^ 2) + 3 / 4 * (ℓ * T * (M ^ 2 * τ ^ 2)) +
        5 / 8 * (T * (M ^ 2 * (ω_τ * τ))) := by ring
  constructor <;> linarith

/-- Nonnegativity of the interpolated split weight and `(66.3)`: `dist u1 v ≤ 2 √H_r`. -/
private theorem rateM_Ftil_dist_bound {M τ θ_r χ0 χ1 H_r : ℝ} {u0 u1 u2 v : X}
    (hθ : 0 ≤ θ_r ∧ θ_r ≤ 1) (hχ0 : 0 ≤ χ0 ∧ χ0 ≤ 1) (hχ1 : 0 ≤ χ1 ∧ χ1 ≤ 1)
    (ha1 : dist u0 u1 ≤ M * τ) (ha2 : dist u1 u2 ≤ M * τ)
    (hH_ge :
      (1 - θ_r) * ((1 - χ0) * Fsq v u0 + χ0 * Fsq v u1) +
        θ_r * ((1 - χ1) * Fsq v u1 + χ1 * Fsq v u2) + (M * τ) ^ 2 ≤ H_r) :
    0 ≤ (1 - θ_r) * ((1 - χ0) * Fsq v u0 + χ0 * Fsq v u1) +
          θ_r * ((1 - χ1) * Fsq v u1 + χ1 * Fsq v u2) ∧
      dist u1 v ≤ 2 * Real.sqrt H_r := by
  set W0 := (1 - χ0) * Fsq v u0 + χ0 * Fsq v u1
  set W1 := (1 - χ1) * Fsq v u1 + χ1 * Fsq v u2
  set Ftil_r := (1 - θ_r) * W0 + θ_r * W1
  have hW0_nn : 0 ≤ W0 :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hχ0.2) (by unfold Fsq; positivity))
      (mul_nonneg hχ0.1 (by unfold Fsq; positivity))
  have hW1_nn : 0 ≤ W1 :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hχ1.2) (by unfold Fsq; positivity))
      (mul_nonneg hχ1.1 (by unfold Fsq; positivity))
  have hFtil_nn : 0 ≤ Ftil_r :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) hW0_nn) (mul_nonneg hθ.1 hW1_nn)
  have hH_nn : 0 ≤ H_r := le_trans (by positivity) hH_ge
  have hd_prev : dist u1 v ^ 2 ≤ 2 * dist u0 v ^ 2 + 2 * (M * τ) ^ 2 := by
    have h1 : dist u1 v ≤ M * τ + dist u0 v := by
      have := dist_triangle u1 u0 v; rw [dist_comm u1 u0] at this; linarith
    have h2 : dist u1 v ^ 2 ≤ (M * τ + dist u0 v) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    nlinarith [sq_nonneg (M * τ - dist u0 v)]
  have hd_next : dist u1 v ^ 2 ≤ 2 * dist u2 v ^ 2 + 2 * (M * τ) ^ 2 := by
    have h1 : dist u1 v ≤ M * τ + dist u2 v := (dist_triangle u1 u2 v).trans (by linarith)
    have h2 : dist u1 v ^ 2 ≤ (M * τ + dist u2 v) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    nlinarith [sq_nonneg (M * τ - dist u2 v)]
  have hW0_ge : dist u1 v ^ 2 ≤ 4 * W0 + 2 * (M * τ) ^ 2 := by
    have ha : (1 - χ0) * (dist u1 v ^ 2 - 2 * (M * τ) ^ 2) ≤ (1 - χ0) * (2 * dist u0 v ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hχ0.2)
    have hb : χ0 * dist u1 v ^ 2 ≤ χ0 * (2 * dist u1 v ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (dist u1 v)]) hχ0.1
    have hc : (1 - χ0) * (2 * (M * τ) ^ 2) ≤ 2 * (M * τ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 - χ0 ≤ 1) (by positivity : 0 ≤ 2 * (M * τ) ^ 2)
      linarith
    dsimp [W0, Fsq]; linarith
  have hW1_ge : dist u1 v ^ 2 ≤ 4 * W1 + 2 * (M * τ) ^ 2 := by
    have ha : (1 - χ1) * dist u1 v ^ 2 ≤ (1 - χ1) * (2 * dist u1 v ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (dist u1 v)]) (sub_nonneg.2 hχ1.2)
    have hb : χ1 * (dist u1 v ^ 2 - 2 * (M * τ) ^ 2) ≤ χ1 * (2 * dist u2 v ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hχ1.1
    have hc : χ1 * (2 * (M * τ) ^ 2) ≤ 2 * (M * τ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hχ1.2 (by positivity : 0 ≤ 2 * (M * τ) ^ 2)
      linarith
    dsimp [W1, Fsq]; linarith
  have hsq : dist u1 v ^ 2 ≤ 4 * H_r := by
    have hFtil_ge : dist u1 v ^ 2 ≤ 4 * Ftil_r + 2 * (M * τ) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hW0_ge (sub_nonneg.2 hθ.2)
      have hb := mul_le_mul_of_nonneg_left hW1_ge hθ.1
      dsimp [Ftil_r]; linarith
    have hMT_nn : 0 ≤ (M * τ) ^ 2 := sq_nonneg _
    linarith
  have hsq2 : dist u1 v ^ 2 ≤ (2 * Real.sqrt H_r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hH_nn]; linarith
  exact ⟨hFtil_nn, by nlinarith [dist_nonneg (x := u1) (y := v), Real.sqrt_nonneg H_r]⟩

/-- Pointwise algebraic bound for a single cell `[(n - 1) * τ, n * τ]` (Steps 1–3 of `p:rate-M`). -/
private theorem rateM_cell_pointwise
    {lam ℓ τ K₀ M ω_τ χ0 χ1 θ_r H_r Δn φ0 φ1 φ2 φv : ℝ}
    {u0 u1 u2 v : X}
    (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hlam_ge : -ℓ ≤ lam) (hK₀ : 0 ≤ K₀) (hMpos : 0 < M) (hω0 : 0 ≤ ω_τ)
    (hΔ_nn : 0 ≤ Δn)
    (hθ : 0 ≤ θ_r ∧ θ_r ≤ 1)
    (hχ0 : 0 ≤ χ0 ∧ χ0 ≤ 1) (hχ1 : 0 ≤ χ1 ∧ χ1 ≤ 1)
    (hχ_mod : |χ1 - χ0| ≤ ω_τ)
    (ha1 : dist u0 u1 ≤ M * τ) (ha2 : dist u1 u2 ≤ M * τ)
    (he2_lo : (1 / τ - ℓ / 2) * dist u1 u2 ^ 2 ≤ φ1 - φ2)
    (hcomp_e :
      (1 - χ1) * (Fsq v u1 - Fsq v u0 + 1 / 2 * dist u0 u1 ^ 2) +
        χ1 * (Fsq v u2 - Fsq v u1 - 1 / 2 * dist u1 u2 ^ 2) ≤
      τ * (φv - φ1 - lam * Fsq v u1) +
        χ1 * dist u1 v * Δn +
        K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2)
    (hH_ge :
      (1 - θ_r) * ((1 - χ0) * Fsq v u0 + χ0 * Fsq v u1) +
        θ_r * ((1 - χ1) * Fsq v u1 + χ1 * Fsq v u2) + (M * τ) ^ 2 ≤ H_r) :
    let W0 := (1 - χ0) * Fsq v u0 + χ0 * Fsq v u1
    let W1 := (1 - χ1) * Fsq v u1 + χ1 * Fsq v u2
    let R1n := (1 - θ_r) * (1 - χ0) * (φ0 - φ1) - (1 - χ1) / (2 * τ) * dist u0 u1 ^ 2
    let βn' := χ1 * (1 / 2 - θ_r) * (φ1 - φ2)
    (((1 - θ_r) * ((1 - χ0) * φ0 + χ0 * φ1 - φv - lam * W0) + (-(1 / τ)) * W0) +
      (θ_r * ((1 - χ1) * φ1 + χ1 * φ2 - φv - lam * W1) + (1 / τ) * W1) - R1n - βn') ≤
      (3 * ℓ + 16 * K₀ * M) * H_r +
        (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
        2 * Real.sqrt H_r * (M * ω_τ + χ1 * Δn / τ) := by
  intro W0 W1 R1n βn'
  set Ftil_r := (1 - θ_r) * W0 + θ_r * W1
  obtain ⟨hFtil_nn, hrn_le⟩ := rateM_Ftil_dist_bound hθ hχ0 hχ1 ha1 ha2 hH_ge
  have hH_nn : 0 ≤ H_r := le_trans (add_nonneg hFtil_nn (sq_nonneg _)) hH_ge
  have hrn_sq : dist u1 v ^ 2 ≤ 4 * H_r := by
    have h1 := pow_le_pow_left₀ dist_nonneg hrn_le 2
    rw [mul_pow, Real.sq_sqrt hH_nn] at h1
    linarith
  have hHn_bd : (χ1 - χ0) * (Fsq v u1 - Fsq v u0) / τ ≤
      2 * Real.sqrt H_r * (M * ω_τ) + 1 / 2 * M ^ 2 * ω_τ * τ := by
    have hFdiff : |Fsq v u1 - Fsq v u0| ≤ dist u0 u1 * (dist u1 v + 1 / 2 * dist u0 u1) := by
      have htri1 : |dist u1 v - dist u0 v| ≤ dist u0 u1 := by
        rw [dist_comm u0 u1]; exact abs_dist_sub_le u1 u0 v
      have htri2 : dist u1 v + dist u0 v ≤ 2 * dist u1 v + dist u0 u1 := by
        have := dist_triangle u0 u1 v; linarith
      have hfac : Fsq v u1 - Fsq v u0 =
          1 / 2 * ((dist u1 v - dist u0 v) * (dist u1 v + dist u0 v)) := by
        unfold Fsq; ring
      rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
        abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
      have hmul := mul_le_mul htri1 htri2 (add_nonneg dist_nonneg dist_nonneg) dist_nonneg
      linarith
    have hprod : (χ1 - χ0) * (Fsq v u1 - Fsq v u0) ≤
        ω_τ * (M * τ * (2 * Real.sqrt H_r + 1 / 2 * (M * τ))) := by
      have h1 : (χ1 - χ0) * (Fsq v u1 - Fsq v u0) ≤ |χ1 - χ0| * |Fsq v u1 - Fsq v u0| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : dist u0 u1 * (dist u1 v + 1 / 2 * dist u0 u1) ≤
          M * τ * (2 * Real.sqrt H_r + 1 / 2 * (M * τ)) :=
        mul_le_mul ha1 (by linarith) (by positivity) (by positivity)
      exact h1.trans (mul_le_mul hχ_mod (hFdiff.trans h2) (abs_nonneg _) hω0)
    have hdiv := (div_le_div_iff_of_pos_right hτ).2 hprod
    have halg : ω_τ * (M * τ * (2 * Real.sqrt H_r + 1 / 2 * (M * τ))) / τ =
        2 * Real.sqrt H_r * (M * ω_τ) + 1 / 2 * M ^ 2 * ω_τ * τ := by field_simp
    linarith
  have hR2_bd : χ1 * (dist u1 u2 ^ 2 / (2 * τ) - 1 / 2 * (φ1 - φ2)) ≤ ℓ / 4 * M ^ 2 * τ ^ 2 := by
    have hsub : dist u1 u2 ^ 2 / (2 * τ) - 1 / 2 * (φ1 - φ2) ≤ ℓ / 4 * dist u1 u2 ^ 2 := by
      have halg : 1 / 2 * ((1 / τ - ℓ / 2) * dist u1 u2 ^ 2) =
          dist u1 u2 ^ 2 / (2 * τ) - ℓ / 4 * dist u1 u2 ^ 2 := by ring
      linarith
    have hsq : dist u1 u2 ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ dist_nonneg ha2 2
    have h1 : dist u1 u2 ^ 2 / (2 * τ) - 1 / 2 * (φ1 - φ2) ≤ ℓ / 4 * M ^ 2 * τ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ℓ / 4)
      have heq : ℓ / 4 * (M * τ) ^ 2 = ℓ / 4 * M ^ 2 * τ ^ 2 := by ring
      linarith
    have h2 : χ1 * (dist u1 u2 ^ 2 / (2 * τ) - 1 / 2 * (φ1 - φ2)) ≤ χ1 * (ℓ / 4 * M ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hχ1.1
    have h3 : χ1 * (ℓ / 4 * M ^ 2 * τ ^ 2) ≤ 1 * (ℓ / 4 * M ^ 2 * τ ^ 2) :=
      mul_le_mul_of_nonneg_right hχ1.2 (by positivity)
    linarith
  have hK0_bd :
      K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 / τ ≤
      16 * K₀ * M * H_r + 16 * K₀ * M ^ 3 * τ ^ 2 := by
    have hsum_a : dist u0 u1 + dist u1 u2 ≤ 2 * M * τ := by linarith
    have hsq_in : (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 ≤ 8 * M ^ 2 * τ ^ 2 + 8 * H_r := by
      have h1 : dist u0 u1 + dist u1 u2 + dist u1 v ≤ 2 * M * τ + dist u1 v := by linarith
      have h2 : (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 ≤ (2 * M * τ + dist u1 v) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * M * τ + dist u1 v) ^ 2 ≤ 8 * M ^ 2 * τ ^ 2 + 2 * dist u1 v ^ 2 := by
        nlinarith [sq_nonneg (2 * M * τ - dist u1 v)]
      linarith
    have hnum : K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 ≤
        K₀ * (2 * M * τ) * (8 * M ^ 2 * τ ^ 2 + 8 * H_r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum_a hK₀) hsq_in (sq_nonneg _) (by positivity)
    have hdiv := (div_le_div_iff_of_pos_right hτ).2 hnum
    have halg : K₀ * (2 * M * τ) * (8 * M ^ 2 * τ ^ 2 + 8 * H_r) / τ =
        16 * K₀ * M * H_r + 16 * K₀ * M ^ 3 * τ ^ 2 := by field_simp; ring
    linarith
  have hΔ_bd : χ1 * dist u1 v * Δn / τ ≤ 2 * Real.sqrt H_r * (χ1 * Δn / τ) := by
    have h1 : χ1 * dist u1 v * Δn ≤ χ1 * (2 * Real.sqrt H_r) * Δn :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrn_le hχ1.1) hΔ_nn
    have h2 := (div_le_div_iff_of_pos_right hτ).2 h1
    have halg : χ1 * (2 * Real.sqrt H_r) * Δn / τ = 2 * Real.sqrt H_r * (χ1 * Δn / τ) := by ring
    linarith
  have hlam_bd : -lam * (Ftil_r + Fsq v u1) ≤ 3 * ℓ * H_r := by
    have hFsq_nn : 0 ≤ Fsq v u1 := by unfold Fsq; positivity
    have h1 : -lam * (Ftil_r + Fsq v u1) ≤ ℓ * (Ftil_r + Fsq v u1) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hFtil_nn hFsq_nn)
    have hFsq_le : Fsq v u1 ≤ 2 * H_r := by unfold Fsq; linarith
    have hFtil_le : Ftil_r ≤ H_r := by linarith [sq_nonneg (M * τ)]
    have h2 : ℓ * (Ftil_r + Fsq v u1) ≤ ℓ * (3 * H_r) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ
    linarith
  have hcomp_clean :
      ((1 - χ1) * (Fsq v u1 - Fsq v u0 + 1 / 2 * dist u0 u1 ^ 2) +
        χ1 * (Fsq v u2 - Fsq v u1 - 1 / 2 * dist u1 u2 ^ 2)) / τ -
      (φv - φ1 - lam * Fsq v u1) ≤
      χ1 * dist u1 v * Δn / τ +
      K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 / τ := by
    have hcomp_div := (div_le_div_iff_of_pos_right hτ).2 hcomp_e
    have halg : (τ * (φv - φ1 - lam * Fsq v u1) + χ1 * dist u1 v * Δn +
        K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2) / τ =
        (φv - φ1 - lam * Fsq v u1) + χ1 * dist u1 v * Δn / τ +
        K₀ * (dist u0 u1 + dist u1 u2) * (dist u0 u1 + dist u1 u2 + dist u1 v) ^ 2 / τ := by
      field_simp
    linarith
  have hid :
      (((1 - θ_r) * ((1 - χ0) * φ0 + χ0 * φ1 - φv - lam * W0) + (-(1 / τ)) * W0) +
        (θ_r * ((1 - χ1) * φ1 + χ1 * φ2 - φv - lam * W1) + (1 / τ) * W1) - R1n - βn') =
      ((1 - χ1) * (Fsq v u1 - Fsq v u0 + 1 / 2 * dist u0 u1 ^ 2) +
        χ1 * (Fsq v u2 - Fsq v u1 - 1 / 2 * dist u1 u2 ^ 2)) / τ -
      (φv - φ1 - lam * Fsq v u1) +
      (χ1 - χ0) * (Fsq v u1 - Fsq v u0) / τ +
      χ1 * (dist u1 u2 ^ 2 / (2 * τ) - 1 / 2 * (φ1 - φ2)) -
      lam * (Ftil_r + Fsq v u1) := by
    dsimp [W0, W1, Ftil_r, R1n, βn']
    field_simp; ring
  have hB_clean :
      1 / 2 * M ^ 2 * ω_τ * τ + ℓ / 4 * M ^ 2 * τ ^ 2 + 16 * K₀ * M ^ 3 * τ ^ 2 ≤
      (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) := by
    have h1 : 0 ≤ (ℓ / 4 + 16 * K₀ * M) * M ^ 2 * (ω_τ * τ) := by positivity
    have h2 : 0 ≤ 1 / 2 * M ^ 2 * τ ^ 2 := by positivity
    have heq : (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) =
        1 / 2 * M ^ 2 * ω_τ * τ + ℓ / 4 * M ^ 2 * τ ^ 2 + 16 * K₀ * M ^ 3 * τ ^ 2 +
          (ℓ / 4 + 16 * K₀ * M) * M ^ 2 * (ω_τ * τ) + 1 / 2 * M ^ 2 * τ ^ 2 := by ring
    linarith
  rw [hid]
  linarith

/-- Step 1–3 cell inequality for `H` on a single grid cell `[(n - 1) * τ, min (n * τ) T]`. -/
private theorem rateM_cell_ineq {φ : X → EReal} {lam τ T K₀ M ω_τ : ℝ}
    {N₀ : ℕ} {U : ℕ → X} {back fwd : ℕ → ℝ → X} {u' : ℝ → X} {χ : X → ℝ}
    (_hT : 0 < T) (hK₀ : 0 ≤ K₀) (hMpos : 0 < M) (hω0 : 0 ≤ ω_τ)
    (hS : EStanding φ (max (-lam) 0) τ (N₀ + 1) U)
    (hu'_up : IsEVISolutionUpTo φ lam T u')
    (hstep_M : ∀ n ≤ N₀, dist (U n) (U (n + 1)) ≤ M * τ)
    (hχ_range : ∀ n ≤ N₀ + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ N₀, |χ (U (n + 1)) - χ (U n)| ≤ ω_τ)
    (hcomp : ∀ n : ℕ, 1 ≤ n → n ≤ N₀ →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u' t) ∧ EndpointInequality φ lam η ∧
          (1 - χ (U n)) * (Fsq (u' t) (U n) - Fsq (u' t) (U (n - 1)) + 1 / 2 * dseq U n ^ 2) +
            χ (U n) * (Fsq (u' t) (U (n + 1)) - Fsq (u' t) (U n) - 1 / 2 * dseq U (n + 1) ^ 2) ≤
          barDelta (U (n - 1)) η +
            χ (U n) * dist (U n) (u' t) * Real.sqrt (DeltaSq (back n) (fwd n)) +
            K₀ * (dseq U n + dseq U (n + 1)) * (dseq U n + dseq U (n + 1) + dist (U n) (u' t)) ^ 2)
    (n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N₀)
    {x y : ℝ} (hx : ((n - 1 : ℕ) : ℝ) * τ ≤ x) (hxy : x ≤ y) (hy : y ≤ min ((n : ℝ) * τ) T) :
    let ℓ := max (-lam) 0
    let e : ℕ → ℝ := fun k => (φ (U (k - 1))).toReal - (φ (U k)).toReal
    let W : ℕ → X → ℝ := fun k v => (1 - χ (U k)) * Fsq v (U k) + χ (U k) * Fsq v (U (k + 1))
    let θ : ℝ → ℝ := fun r => (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
    let Ftil : ℝ → ℝ := fun r => (1 - θ r) * W (n - 1) (u' r) + θ r * W n (u' r)
    let R1n : ℝ → ℝ := fun r =>
      (1 - θ r) * (1 - χ (U (n - 1))) * e n - (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2
    let βn : ℝ → ℝ := fun r => χ (U n) * (θ r * (1 - θ r) / 2) * τ * e (n + 1)
    let Δn : ℝ := Real.sqrt (DeltaSq (back n) (fwd n))
    ∀ H : ℝ → ℝ, ContinuousOn H (Icc x y) →
      (∀ r ∈ Icc x y, Ftil r + (M * τ) ^ 2 ≤ H r) →
      (∀ r ∈ Icc x y, H y - H x = (Ftil y - Ftil x) - (∫ s in x..y, R1n s) - (βn y - βn x)) →
      H y - H x ≤ ∫ r in x..y,
        ((3 * ℓ + 16 * K₀ * M) * H r +
          (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
          2 * Real.sqrt (H r) * (M * ω_τ + χ (U n) * Δn / τ)) := by
  intro ℓ e W θ Ftil R1n βn Δn H hH_cont hH_lb hH_diff
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hτ := hS.tau_pos
  have hℓ : 0 ≤ ℓ := le_max_right _ _
  have hlam_ge : -ℓ ≤ lam := by dsimp [ℓ]; linarith [le_max_left (-lam) 0]
  have hbot := hS.neverBot
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hyT : y ≤ T := hy.trans (min_le_right _ _)
  have hy_cell : y ≤ (n : ℝ) * τ := hy.trans (min_le_left _ _)
  have hsubT : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx0 hyT
  have hu_cont : ContinuousOn u' (Icc x y) := hu'_up.continuousOn.mono hsubT
  -- Integrated EVI for any convex combination `W k (u' r)`.
  have hW_ineq : ∀ k ≤ N₀,
      ContinuousOn (fun r => W k (u' r)) (Icc x y) ∧
      IntervalIntegrable (fun r =>
        (1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal -
          (φ (u' r)).toReal - lam * W k (u' r)) volume x y ∧
      ∀ a b : ℝ, x ≤ a → a ≤ b → b ≤ y →
        W k (u' b) - W k (u' a) ≤ ∫ r in a..b,
          ((1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal -
            (φ (u' r)).toReal - lam * W k (u' r)) := by
    intro k hk
    have hχk := hχ_range k (by omega)
    have h1χk : 0 ≤ 1 - χ (U k) := by linarith [hχk.2]
    have hcont1 : ContinuousOn (fun r => Fsq (u' r) (U k)) (Icc x y) :=
      continuousOn_const.mul ((continuousOn_dist continuousOn_const hu_cont).pow 2)
    have hcont2 : ContinuousOn (fun r => Fsq (u' r) (U (k + 1))) (Icc x y) :=
      continuousOn_const.mul ((continuousOn_dist continuousOn_const hu_cont).pow 2)
    have hWcont : ContinuousOn (fun r => W k (u' r)) (Icc x y) :=
      (continuousOn_const.mul hcont1).add (continuousOn_const.mul hcont2)
    have hen_int : IntervalIntegrable (fun r => (φ (u' r)).toReal) volume x y :=
      intervalIntegrable_energy_of_anti hbot hxy
        (fun r hr => hu'_up.mem_dom r (hsubT hr))
        (fun a b ha hab hb => hu'_up.energy_anti a b (hx0.trans ha) hab (hb.trans hyT))
    have hint : IntervalIntegrable (fun r =>
        (1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal -
          (φ (u' r)).toReal - lam * W k (u' r)) volume x y :=
      ((intervalIntegrable_const.sub hen_int).sub
        ((hWcont.intervalIntegrable_of_Icc hxy).const_mul lam))
    refine ⟨hWcont, hint, fun a b ha hab hb => ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    have he1 := hu'_up.evi (U k) (hS.mem_dom (by omega)) a b (hx0.trans ha) hab_lt (hb.trans hyT)
    have he2 := hu'_up.evi (U (k + 1)) (hS.mem_dom (by omega)) a b (hx0.trans ha) hab_lt (hb.trans hyT)
    unfold EVIInequality at he1 he2
    have hi1 := hu'_up.intervalIntegrable_integrand hbot (U k) (hx0.trans ha) hab (hb.trans hyT)
    have hi2 := hu'_up.intervalIntegrable_integrand hbot (U (k + 1)) (hx0.trans ha) hab (hb.trans hyT)
    have hm1 := mul_le_mul_of_nonneg_left he1 h1χk
    have hm2 := mul_le_mul_of_nonneg_left he2 hχk.1
    have hF1 : ∀ z, Fsq z (U k) = 1 / 2 * dist z (U k) ^ 2 := fun z => by
      unfold Fsq; rw [dist_comm]
    have hF2 : ∀ z, Fsq z (U (k + 1)) = 1 / 2 * dist z (U (k + 1)) ^ 2 := fun z => by
      unfold Fsq; rw [dist_comm]
    have hcomb_int :
        (1 - χ (U k)) * (∫ r in a..b, ((φ (u' r)).toReal + lam / 2 * dist (u' r) (U k) ^ 2)) +
        χ (U k) * (∫ r in a..b, ((φ (u' r)).toReal + lam / 2 * dist (u' r) (U (k + 1)) ^ 2)) =
        ∫ r in a..b, ((φ (u' r)).toReal + lam * W k (u' r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [W]; rw [hF1, hF2]; ring
    have hconst_int :
        (b - a) * ((1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal) =
        ∫ _r in a..b, ((1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hsub_uicc : uIcc a b ⊆ uIcc x y := by
      rw [uIcc_of_le hab, uIcc_of_le hxy]; exact Icc_subset_Icc ha hb
    have hsum_int :
        ∫ r in a..b, ((1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal -
          (φ (u' r)).toReal - lam * W k (u' r)) =
        (∫ _r in a..b, ((1 - χ (U k)) * (φ (U k)).toReal + χ (U k) * (φ (U (k + 1))).toReal)) -
        ∫ r in a..b, ((φ (u' r)).toReal + lam * W k (u' r)) := by
      have h1 : IntervalIntegrable (fun r => (φ (u' r)).toReal + lam * W k (u' r)) volume a b :=
        (hen_int.mono_set hsub_uicc).add
          (((hWcont.intervalIntegrable_of_Icc hxy).mono_set hsub_uicc).const_mul lam)
      rw [← intervalIntegral.integral_sub intervalIntegrable_const h1]
      refine intervalIntegral.integral_congr fun r _ => by ring
    rw [hsum_int, ← hconst_int, ← hcomb_int]
    dsimp [W]; rw [hF1, hF1, hF2, hF2]
    linarith
  -- Apply `integral_ineq_mul_smooth` to `(1 - θ) * W (n - 1)` and `θ * W n`.
  have hθ_range : ∀ r ∈ Icc x y, 0 ≤ θ r ∧ θ r ≤ 1 := by
    intro r ⟨hrx, hry⟩
    have h1 : ((n - 1 : ℕ) : ℝ) * τ ≤ r := hx.trans hrx
    have h2 : r ≤ (n : ℝ) * τ := hry.trans hy_cell
    refine ⟨div_nonneg (sub_nonneg.2 h1) hτ.le, (div_le_one hτ).2 ?_⟩
    have hba : (n : ℝ) * τ - ((n - 1 : ℕ) : ℝ) * τ = τ := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; ring
    linarith
  have hθ_deriv : ∀ r ∈ Icc x y, HasDerivAt θ (1 / τ) r := fun r _ => by
    have := ((hasDerivAt_id r).sub_const (((n - 1 : ℕ) : ℝ) * τ)).div_const τ
    simpa [θ] using this
  have h1θ_deriv : ∀ r ∈ Icc x y, HasDerivAt (fun r => 1 - θ r) (-(1 / τ)) r := fun r hr => by
    simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hθ_deriv r hr)
  obtain ⟨hW0_cont, hW0_int, hW0_ineq⟩ := hW_ineq (n - 1) (by omega)
  obtain ⟨hW1_cont, hW1_int, hW1_ineq⟩ := hW_ineq n hnN
  have hmul0 := integral_ineq_mul_smooth hxy hW0_cont hW0_int hW0_ineq
    (fun r hr => sub_nonneg.2 (hθ_range r hr).2) h1θ_deriv continuousOn_const
  have hmul1 := integral_ineq_mul_smooth hxy hW1_cont hW1_int hW1_ineq
    (fun r hr => (hθ_range r hr).1) hθ_deriv continuousOn_const
  -- FTC for `βn` on `[x, y]`.
  let βn' : ℝ → ℝ := fun r => χ (U n) * (1 / 2 - θ r) * e (n + 1)
  have hβ_deriv : ∀ r ∈ uIcc x y, HasDerivAt βn (βn' r) r := by
    intro r hr
    rw [uIcc_of_le hxy] at hr
    have h1 := hθ_deriv r hr
    have h2 := h1θ_deriv r hr
    have hprod := h1.mul h2
    have h3 := (((hprod.div_const 2).const_mul (χ (U n))).mul_const τ).mul_const (e (n + 1))
    convert h3 using 1
    dsimp [βn']
    field_simp; ring
  have hβ'_cont : ContinuousOn βn' (Icc x y) := by dsimp [βn', θ]; fun_prop
  have hβ_ftc : βn y - βn x = ∫ r in x..y, βn' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hβ_deriv (hβ'_cont.intervalIntegrable_of_Icc hxy)).symm
  -- Combine into a single integral upper bound for `H y - H x`.
  have hθ_cont : ContinuousOn θ (Icc x y) := by dsimp [θ]; fun_prop
  have h1θ_cont : ContinuousOn (fun r => 1 - θ r) (Icc x y) := continuousOn_const.sub hθ_cont
  have hnm0 : n - 1 + 1 = n := by omega
  have hint0 : IntervalIntegrable (fun r =>
      (1 - θ r) * ((1 - χ (U (n - 1))) * (φ (U (n - 1))).toReal + χ (U (n - 1)) * (φ (U n)).toReal -
        (φ (u' r)).toReal - lam * W (n - 1) (u' r)) + (-(1 / τ)) * W (n - 1) (u' r)) volume x y := by
    rw [hnm0] at hW0_int
    exact (hW0_int.continuousOn_mul (by simpa [uIcc_of_le hxy] using h1θ_cont)).add
      ((hW0_cont.intervalIntegrable_of_Icc hxy).const_mul _)
  have hint1 : IntervalIntegrable (fun r =>
      θ r * ((1 - χ (U n)) * (φ (U n)).toReal + χ (U n) * (φ (U (n + 1))).toReal -
        (φ (u' r)).toReal - lam * W n (u' r)) + (1 / τ) * W n (u' r)) volume x y :=
    (hW1_int.continuousOn_mul (by simpa [uIcc_of_le hxy] using hθ_cont)).add
      ((hW1_cont.intervalIntegrable_of_Icc hxy).const_mul _)
  have hintR1 : IntervalIntegrable R1n volume x y :=
    (by dsimp [R1n, θ]; fun_prop : ContinuousOn R1n (Icc x y)).intervalIntegrable_of_Icc hxy
  have hintβ : IntervalIntegrable βn' volume x y := hβ'_cont.intervalIntegrable_of_Icc hxy
  have hH_step : H y - H x ≤ ∫ r in x..y,
      (((1 - θ r) * ((1 - χ (U (n - 1))) * (φ (U (n - 1))).toReal + χ (U (n - 1)) * (φ (U n)).toReal -
          (φ (u' r)).toReal - lam * W (n - 1) (u' r)) + (-(1 / τ)) * W (n - 1) (u' r)) +
        (θ r * ((1 - χ (U n)) * (φ (U n)).toReal + χ (U n) * (φ (U (n + 1))).toReal -
          (φ (u' r)).toReal - lam * W n (u' r)) + (1 / τ) * W n (u' r)) -
        R1n r - βn' r) := by
    have hdiff := hH_diff x ⟨le_rfl, hxy⟩
    rw [hdiff, hβ_ftc,
      intervalIntegral.integral_sub ((hint0.add hint1).sub hintR1) hintβ,
      intervalIntegral.integral_sub (hint0.add hint1) hintR1,
      intervalIntegral.integral_add hint0 hint1]
    have hFdiff : Ftil y - Ftil x =
        ((1 - θ y) * W (n - 1) (u' y) - (1 - θ x) * W (n - 1) (u' x)) +
        (θ y * W n (u' y) - θ x * W n (u' x)) := by dsimp [Ftil]; ring
    rw [hnm0] at hmul0
    linarith
  have hint_rhs : IntervalIntegrable (fun r =>
      (3 * ℓ + 16 * K₀ * M) * H r +
        (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
        2 * Real.sqrt (H r) * (M * ω_τ + χ (U n) * Δn / τ)) volume x y := by
    have hc : ContinuousOn (fun r =>
        (3 * ℓ + 16 * K₀ * M) * H r +
          (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
          2 * Real.sqrt (H r) * (M * ω_τ + χ (U n) * Δn / τ)) (Icc x y) :=
      ((continuousOn_const.mul hH_cont).add continuousOn_const).add
        ((continuousOn_const.mul hH_cont.sqrt).mul continuousOn_const)
    exact hc.intervalIntegrable_of_Icc hxy
  refine hH_step.trans (intervalIntegral.integral_mono_on hxy (((hint0.add hint1).sub hintR1).sub hintβ)
    hint_rhs fun r hr => ?_)
  -- Pointwise algebraic bound at `r ∈ [x, y]` via `rateM_cell_pointwise`.
  have hr_cell : r ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T) :=
    ⟨hx.trans hr.1, hr.2.trans hy⟩
  obtain ⟨η, hη, hη_conv, hη_comp⟩ := hcomp n hn1 hnN r hr_cell
  have hbar : barDelta (U (n - 1)) η ≤
      τ * ((φ (u' r)).toReal - (φ (U n)).toReal - lam * Fsq (u' r) (U n)) := by
    obtain ⟨m, hm_eq⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstep_m : IsMMStep φ τ (U (n - 1)) (U n) := by
      rw [hm_eq]; simp only [Nat.add_sub_cancel]; exact hS.scheme.step m (by omega)
    exact barDelta_le_of_isMMStep hbot hτ (hS.mem_dom (by omega)) (hu'_up.mem_dom r (hsubT hr))
      hstep_m hη hη_conv
  have hcomp_e :
      (1 - χ (U n)) * (Fsq (u' r) (U n) - Fsq (u' r) (U (n - 1)) + 1 / 2 * dist (U (n - 1)) (U n) ^ 2) +
        χ (U n) * (Fsq (u' r) (U (n + 1)) - Fsq (u' r) (U n) - 1 / 2 * dist (U n) (U (n + 1)) ^ 2) ≤
      τ * ((φ (u' r)).toReal - (φ (U n)).toReal - lam * Fsq (u' r) (U n)) +
        χ (U n) * dist (U n) (u' r) * Δn +
        K₀ * (dist (U (n - 1)) (U n) + dist (U n) (U (n + 1))) *
          (dist (U (n - 1)) (U n) + dist (U n) (U (n + 1)) + dist (U n) (u' r)) ^ 2 := by
    have hd1 : dseq U n = dist (U (n - 1)) (U n) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [dseq_succ]
    have hd2 : dseq U (n + 1) = dist (U n) (U (n + 1)) := dseq_succ U n
    rw [hd1, hd2] at hη_comp
    exact hη_comp.trans (by linarith)
  have hd1 : dseq U n = dist (U (n - 1)) (U n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [dseq_succ]
  have ha1 : dist (U (n - 1)) (U n) ≤ M * τ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using hstep_M m (by omega)
  have hmod : |χ (U n) - χ (U (n - 1))| ≤ ω_τ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using hχ_mod m (by omega)
  have he2_lo : (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2 ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal := hS.cp_euler_c (n := n) (by omega)
  have hpt := rateM_cell_pointwise (H_r := H r) (φ0 := (φ (U (n - 1))).toReal)
    hτ hℓ hlam_ge hK₀ hMpos hω0 (Real.sqrt_nonneg _)
    (hθ_range r hr) (hχ_range (n - 1) (by omega)) (hχ_range n (by omega)) hmod
    ha1 (hstep_M n hnN) he2_lo hcomp_e
    (by
      have h1 := hH_lb r hr
      dsimp [Ftil, W] at h1
      rw [hnm0] at h1
      exact h1)
  dsimp only [W, R1n, βn', e] at hpt ⊢
  rw [hd1]
  simpa [hnm0] using hpt

/-- Piecewise-constant turn function `gΔ r = χ (U (cellIdx r)) * Δ (cellIdx r) / τ`:
integrability on `[0, T]` and integral bound `∫_0^t gΔ ≤ ∑_{n=1}^{N₀} χ (U n) * Δ n`. -/
private theorem rateM_gΔ_int_and_sum {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) {N₀ : ℕ}
    (hTN : T ≤ (N₀ : ℝ) * τ) (c : ℕ → ℝ) (hc_nn : ∀ n, 1 ≤ n → n ≤ N₀ → 0 ≤ c n) :
    let cellIdx : ℝ → ℕ := fun r => if r ≤ 0 then 1 else Nat.ceil (r / τ)
    let g : ℝ → ℝ := fun r => c (cellIdx r) / τ
    IntervalIntegrable g volume 0 T ∧
      (∀ r ∈ Icc (0 : ℝ) T, 0 ≤ g r) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∫ r in (0 : ℝ)..t, g r ≤ ∑ n ∈ Finset.Icc 1 N₀, c n) := by
  intro cellIdx g
  have hcell : ∀ n, 1 ≤ n → ∀ x y : ℝ,
      ((n - 1 : ℕ) : ℝ) * τ ≤ x → x ≤ y → y ≤ (n : ℝ) * τ →
      IntervalIntegrable g volume x y ∧ ∫ r in x..y, g r = (c n / τ) * (y - x) := by
    intro n hn1 x y hx hxy hy
    have hae : ∀ᵐ r ∂volume, r ∈ uIoc x y → g r = c n / τ := by
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ y := by simp [ae_iff]
      filter_upwards [hne] with r hry hr
      rw [uIoc_of_le hxy] at hr
      have hci := cellIdx_eq_of_Ioc hτ hn1 (lt_of_le_of_lt hx hr.1) (hr.2.trans hy)
      dsimp [g, cellIdx]; rw [hci]
    have hint_c : IntervalIntegrable (fun _ : ℝ => c n / τ) volume x y := intervalIntegrable_const
    refine ⟨hint_c.congr_ae ?_, ?_⟩
    · change ∀ᵐ r ∂(volume.restrict (uIoc x y)), c n / τ = g r
      rw [ae_restrict_iff' measurableSet_uIoc]
      exact hae.mono fun r h hm => (h hm).symm
    · rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hintN : ∀ k ≤ N₀, IntervalIntegrable g volume 0 ((k : ℝ) * τ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      exact (ih (by omega)).trans (hcell (j + 1) (by omega) ((j : ℝ) * τ)
        (((j + 1 : ℕ) : ℝ) * τ) (by simp) (by push_cast; nlinarith) le_rfl).1
  have hintT : IntervalIntegrable g volume 0 T :=
    (hintN N₀ le_rfl).mono_set (by
      rw [uIcc_of_le hT.le, uIcc_of_le (by positivity)]; exact Icc_subset_Icc_right hTN)
  have hci_bd : ∀ r ∈ Icc (0 : ℝ) ((N₀ : ℝ) * τ), 1 ≤ cellIdx r ∧ cellIdx r ≤ N₀ := by
    intro r hr
    dsimp [cellIdx]
    split_ifs with h0
    · have hNpos : 1 ≤ N₀ := by
        by_contra h
        have h0' : N₀ = 0 := by omega
        subst h0'; simp at hTN; linarith
      exact ⟨le_rfl, hNpos⟩
    · push Not at h0
      exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos h0 hτ)).ne',
        Nat.ceil_le.2 ((div_le_iff₀ hτ).2 hr.2)⟩
  have hnn : ∀ r ∈ Icc (0 : ℝ) ((N₀ : ℝ) * τ), 0 ≤ g r := fun r hr =>
    div_nonneg (hc_nn (cellIdx r) (hci_bd r hr).1 (hci_bd r hr).2) hτ.le
  refine ⟨hintT, fun r hr => hnn r ⟨hr.1, hr.2.trans hTN⟩, fun t ht => ?_⟩
  have hmono : ∫ r in (0 : ℝ)..t, g r ≤ ∫ r in (0 : ℝ)..((N₀ : ℝ) * τ), g r := by
    have hsub : IntervalIntegrable g volume t ((N₀ : ℝ) * τ) :=
      (hintN N₀ le_rfl).mono_set (by
        rw [uIcc_of_le (ht.2.trans hTN), uIcc_of_le (by positivity)]
        exact Icc_subset_Icc ht.1 le_rfl)
    have hrem : 0 ≤ ∫ r in t..((N₀ : ℝ) * τ), g r :=
      intervalIntegral.integral_nonneg (ht.2.trans hTN) fun r hr => hnn r ⟨ht.1.trans hr.1, hr.2⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hintT.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)) hsub
    linarith
  have htot : ∫ r in (0 : ℝ)..((N₀ : ℝ) * τ), g r = ∑ n ∈ Finset.Icc 1 N₀, c n := by
    have h0 : ((0 : ℕ) : ℝ) * τ = 0 := by simp
    rw [← h0, ← intervalIntegral.sum_integral_adjacent_intervals (fun j hj =>
      (hcell (j + 1) (by omega) ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ)
        (by simp) (by push_cast; nlinarith) le_rfl).1)]
    have h1 : ∑ j ∈ Finset.range N₀, ∫ r in ((j : ℝ) * τ)..(((j + 1 : ℕ) : ℝ) * τ), g r =
        ∑ j ∈ Finset.range N₀, c (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hcell (j + 1) (by omega) ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ)
        (by simp) (by push_cast; nlinarith) le_rfl).2]
      have hlen : (((j + 1 : ℕ) : ℝ) * τ) - (j : ℝ) * τ = τ := by push_cast; ring
      rw [hlen, div_mul_cancel₀ _ hτ.ne']
    rw [h1]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩
    · intro _ _ _ _ h; omega
    · intro n hn; exact ⟨n - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hn; omega),
        by have := Finset.mem_Icc.1 hn; omega⟩
    · intro _ _; rfl
  linarith

/-- Bound `β r ≤ M^2 τ^2` for `r ∈ [0, T]` using the step energy estimate. -/
private theorem rateM_beta_bound {φ : X → EReal} {ℓ τ T M : ℝ} {N₀ : ℕ} {U : ℕ → X} {χ : X → ℝ}
    (hS : EStanding φ ℓ τ (N₀ + 1) U) (hT : 0 < T) (hM_nn : 0 ≤ M) (hN₀_eq : N₀ = Nat.ceil (T / τ))
    (hstep_M : ∀ n ≤ N₀, dist (U n) (U (n + 1)) ≤ M * τ)
    (hslope_M : ∀ n ≤ N₀ + 1, slopeR φ (U n) ≤ M)
    (hχ_range : ∀ n ≤ N₀ + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1) :
    ∀ r ∈ Icc (0 : ℝ) T,
      let n := if r ≤ 0 then 1 else Nat.ceil (r / τ)
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      χ (U n) * (θ * (1 - θ) / 2) * τ * ((φ (U n)).toReal - (φ (U (n + 1))).toReal) ≤
        M ^ 2 * τ ^ 2 := by
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have he_bd : ∀ m ≤ N₀,
      0 ≤ (φ (U m)).toReal - (φ (U (m + 1))).toReal ∧
        (φ (U m)).toReal - (φ (U (m + 1))).toReal ≤ 5 / 4 * M ^ 2 * τ := by
    intro m hm
    have hlo := hS.cp_euler_c (n := m) (by omega)
    have hcoef : 0 ≤ 1 / τ - ℓ / 2 := by
      have := hS.small; rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hτ]; linarith
    have hnn : 0 ≤ (φ (U m)).toReal - (φ (U (m + 1))).toReal :=
      (mul_nonneg hcoef (sq_nonneg _)).trans hlo
    have hhi := cp_euler_slope_endpoint hS.neverBot hℓ hS.weak (hS.mem_dom (by omega))
      (hS.slope_fin_all m (by omega)) (hS.mem_dom (n := m + 1) (by omega))
    have hd := hstep_M m hm
    have hs := hslope_M m (by omega)
    have h1 : slopeR φ (U m) * dist (U m) (U (m + 1)) ≤ M * (M * τ) :=
      mul_le_mul hs hd dist_nonneg hM_nn
    have h2 : ℓ / 2 * dist (U m) (U (m + 1)) ^ 2 ≤ 1 / 4 * M ^ 2 * τ := by
      have ha : dist (U m) (U (m + 1)) ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
      have hb : ℓ / 2 * (M * τ) ^ 2 = (ℓ * τ) * (M ^ 2 * τ / 2) := by ring
      nlinarith [hS.small, sq_nonneg M]
    exact ⟨hnn, by linarith⟩
  intro r hr
  dsimp only
  set n := if r ≤ 0 then 1 else Nat.ceil (r / τ)
  have hci_range : 1 ≤ n ∧ n ≤ N₀ := by
    dsimp [n]
    split_ifs with h0
    · subst hN₀_eq
      exact ⟨le_rfl, Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hT hτ)).ne'⟩
    · push Not at h0
      subst hN₀_eq
      exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos h0 hτ)).ne',
        Nat.ceil_mono (div_le_div_of_nonneg_right hr.2 hτ.le)⟩
  have hθ_bd : (r - ((n - 1 : ℕ) : ℝ) * τ) / τ * (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ - 1 / 2)]
  have hχn := hχ_range n (by omega)
  have hen := he_bd n hci_range.2
  have h1 : χ (U n) * ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ * (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) / 2) ≤ 1 / 8 := by
    nlinarith
  nlinarith [mul_nonneg hτ.le hen.1]

/-- Gronwall + square-root finish for `H` on `[0, T]` (Step 4 of `p:rate-M`). -/
private theorem rateM_gronwall_finish {lam τ T L K₀ ω_τ S_Δ : ℝ}
    (hT : 0 < T) (hτ : 0 < τ) (hK₀ : 0 ≤ K₀) (hLpos : 0 < L) (hω0 : 0 ≤ ω_τ) (_hS_nn : 0 ≤ S_Δ)
    {H gΔ : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc 0 T))
    (hH_m0 : ∀ r ∈ Icc (0 : ℝ) T, (rateM_M T lam L * τ) ^ 2 ≤ H r)
    (hH0_le : H 0 ≤ (5 + (max (-lam) 0 + 1) * T) * rateM_M T lam L ^ 2 * (τ ^ 2 + ω_τ * τ))
    (hgΔ_intT : IntervalIntegrable gΔ volume 0 T)
    (hgΔ_nn : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ gΔ r)
    (hgΔ_sum_le : ∀ t ∈ Icc (0 : ℝ) T, ∫ r in (0 : ℝ)..t, gΔ r ≤ S_Δ)
    (hH_ineq : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
      H y - H x ≤ ∫ r in x..y,
        ((3 * max (-lam) 0 + 16 * K₀ * rateM_M T lam L) * H r +
          (max (-lam) 0 / 4 + 16 * K₀ * rateM_M T lam L + 1 / 2) * rateM_M T lam L ^ 2 * (τ ^ 2 + ω_τ * τ) +
          2 * Real.sqrt (H r) * (rateM_M T lam L * ω_τ + gΔ r))) :
    ∀ t ∈ Icc (0 : ℝ) T,
      2 * Real.sqrt (H t) ≤
        rateM_C1 T lam L K₀ * τ + rateM_C2 T lam L K₀ * ω_τ + rateM_C3 T lam L K₀ * S_Δ := by
  set ℓ : ℝ := max (-lam) 0
  set M : ℝ := rateM_M T lam L
  have hℓ : 0 ≤ ℓ := le_max_right _ _
  have hMpos : 0 < M := by dsimp [M, rateM_M]; positivity
  have hA_nn : 0 ≤ rateM_A T lam L K₀ := by dsimp [rateM_A]; positivity
  have hB_nn : 0 ≤ rateM_Bover2M T lam L K₀ := by dsimp [rateM_Bover2M]; positivity
  let F_rhs : ℝ → ℝ := fun r =>
    (3 * ℓ + 16 * K₀ * M) * H r +
      (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
      2 * Real.sqrt (H r) * (M * ω_τ + gΔ r)
  have hFrhs_int : IntervalIntegrable F_rhs volume 0 T := by
    have h1 : IntervalIntegrable (fun r =>
        (3 * ℓ + 16 * K₀ * M) * H r +
          (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ)) volume 0 T :=
      ((hH_cont.intervalIntegrable_of_Icc hT.le).const_mul _).add intervalIntegrable_const
    have h2sqrt_cont : ContinuousOn (fun r => 2 * Real.sqrt (H r)) (Icc 0 T) :=
      continuousOn_const.mul hH_cont.sqrt
    have h2 : IntervalIntegrable (fun r => 2 * Real.sqrt (H r) * (M * ω_τ)) volume 0 T :=
      (h2sqrt_cont.mul continuousOn_const).intervalIntegrable_of_Icc hT.le
    have h3 : IntervalIntegrable (fun r => 2 * Real.sqrt (H r) * gΔ r) volume 0 T :=
      hgΔ_intT.continuousOn_mul (by rwa [uIcc_of_le hT.le])
    have heq : F_rhs = fun r =>
        ((3 * ℓ + 16 * K₀ * M) * H r +
          (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ)) +
        (2 * Real.sqrt (H r) * (M * ω_τ) + 2 * Real.sqrt (H r) * gΔ r) := by
      funext r; dsimp [F_rhs]; ring
    rw [heq]; exact h1.add (h2.add h3)
  let ψ_gr : ℝ → ℝ := fun r => rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ + gΔ r
  have hψ_int : IntervalIntegrable ψ_gr volume 0 T := intervalIntegrable_const.add hgΔ_intT
  have hψ_nn : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ ψ_gr r := fun r hr => by
    dsimp [ψ_gr]; have := hgΔ_nn r hr; positivity
  have hsqrt_ineq : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T →
      Real.sqrt (H y) - Real.sqrt (H x) ≤
        ∫ r in x..y, (rateM_A T lam L K₀ / 2 * Real.sqrt (H r) + ψ_gr r) := by
    intro x y hx hxy hy
    have hsub : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx hy
    have hsub_u : uIcc x y ⊆ uIcc 0 T := by rw [uIcc_of_le hxy, uIcc_of_le hT.le]; exact hsub
    have hsq := integral_ineq_sqrt hxy (mul_pos hMpos hτ) (hH_cont.mono hsub)
      (fun r hr => hH_m0 r (hsub hr)) (hFrhs_int.mono_set hsub_u)
      (fun a b ha hab hb => hH_ineq a b (hx.trans ha) hab (hb.trans hy))
    have hint_l : IntervalIntegrable (fun r => F_rhs r / (2 * Real.sqrt (H r))) volume x y := by
      have hw : ContinuousOn (fun r => (2 * Real.sqrt (H r))⁻¹) (Icc x y) := by
        refine ContinuousOn.inv₀ (continuousOn_const.mul (hH_cont.mono hsub).sqrt) fun r hr => ?_
        have hp : 0 < Real.sqrt (H r) :=
          Real.sqrt_pos.2 (lt_of_lt_of_le (pow_pos (mul_pos hMpos hτ) 2) (hH_m0 r (hsub hr)))
        exact (mul_pos two_pos hp).ne'
      have h1 := (hFrhs_int.mono_set hsub_u).continuousOn_mul (by rwa [uIcc_of_le hxy])
      exact h1.congr fun r _ => by ring
    have hint_r : IntervalIntegrable (fun r => rateM_A T lam L K₀ / 2 * Real.sqrt (H r) + ψ_gr r) volume x y :=
      (((hH_cont.mono hsub).sqrt.intervalIntegrable_of_Icc hxy).const_mul _).add (hψ_int.mono_set hsub_u)
    refine hsq.trans (intervalIntegral.integral_mono_on hxy hint_l hint_r fun r hr => ?_)
    have hHr_lb : (M * τ) ^ 2 ≤ H r := hH_m0 r (hsub hr)
    have hsqrt_ge : M * τ ≤ Real.sqrt (H r) := by
      have := Real.sqrt_le_sqrt hHr_lb; rwa [Real.sqrt_sq (mul_pos hMpos hτ).le] at this
    have hsqrt_pos : 0 < Real.sqrt (H r) := lt_of_lt_of_le (mul_pos hMpos hτ) hsqrt_ge
    have hHr_nn : 0 ≤ H r := le_trans (sq_nonneg _) hHr_lb
    rw [div_le_iff₀ (mul_pos two_pos hsqrt_pos)]
    have hsq_eq : Real.sqrt (H r) * Real.sqrt (H r) = H r := Real.mul_self_sqrt hHr_nn
    have hterm1 : (3 * ℓ + 16 * K₀ * M) * H r =
        (rateM_A T lam L K₀ / 2 * Real.sqrt (H r)) * (2 * Real.sqrt (H r)) := by
      dsimp [rateM_A, ℓ, M]; linear_combination -(3 * max (-lam) 0 + 16 * K₀ * rateM_M T lam L) * hsq_eq
    have hterm2 : (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) ≤
        (rateM_Bover2M T lam L K₀ * (τ + ω_τ)) * (2 * Real.sqrt (H r)) := by
      have h1 : (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) =
          (rateM_Bover2M T lam L K₀ * (τ + ω_τ)) * (2 * (M * τ)) := by
        dsimp [rateM_Bover2M, ℓ, M]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    dsimp [F_rhs, ψ_gr]; linarith
  have hH0_sqrt : Real.sqrt (H 0) ≤ (3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ) := by
    have hcoef_le : 5 + (ℓ + 1) * T ≤ (3 + (ℓ + 1) * T) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ℓ + 1) hT.le]
    have htw_le : τ ^ 2 + ω_τ * τ ≤ (3 / 2 * τ + 1 / 2 * ω_τ) ^ 2 := by
      nlinarith [sq_nonneg (τ - ω_τ), sq_nonneg τ]
    have hH0_sq : H 0 ≤ ((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ)) ^ 2 := by
      calc H 0 ≤ (5 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) := hH0_le
        _ ≤ (3 + (ℓ + 1) * T) ^ 2 * M ^ 2 * (3 / 2 * τ + 1 / 2 * ω_τ) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg M)) htw_le
              (by positivity) (by positivity)
        _ = ((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ)) ^ 2 := by ring
    calc Real.sqrt (H 0)
        ≤ Real.sqrt (((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ)) ^ 2) := Real.sqrt_le_sqrt hH0_sq
      _ = (3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ) := Real.sqrt_sq (by positivity)
  intro t ht
  have hgr := integral_gronwall ht.1 (by positivity : 0 ≤ rateM_A T lam L K₀ / 2)
    (hH_cont.mono (Icc_subset_Icc le_rfl ht.2)).sqrt
    (hψ_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2))
    (fun r hr => hψ_nn r ⟨hr.1, hr.2.trans ht.2⟩)
    (fun x y hx hxy hy => hsqrt_ineq x y hx hxy (hy.trans ht.2))
  have hψ_int_le : ∫ r in (0 : ℝ)..t, ψ_gr r ≤
      (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * T + S_Δ := by
    have h1 := hgΔ_sum_le t ht
    have hi_g : IntervalIntegrable gΔ volume 0 t :=
      hgΔ_intT.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
    have hsplit : ∫ r in (0 : ℝ)..t, ψ_gr r =
        (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * t + ∫ r in (0 : ℝ)..t, gΔ r := by
      dsimp [ψ_gr]
      rw [intervalIntegral.integral_add intervalIntegrable_const hi_g,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [hsplit]
    have hmul : (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * t ≤
        (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * T :=
      mul_le_mul_of_nonneg_left ht.2 (by positivity)
    linarith
  have hexp_le : Real.exp (rateM_A T lam L K₀ / 2 * (t - 0)) ≤
      Real.exp (rateM_A T lam L K₀ / 2 * T) :=
    Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hsum_nn : 0 ≤ Real.sqrt (H 0) + ∫ r in (0 : ℝ)..t, ψ_gr r :=
    add_nonneg (Real.sqrt_nonneg _) (intervalIntegral.integral_nonneg ht.1 fun r hr =>
      hψ_nn r ⟨hr.1, hr.2.trans ht.2⟩)
  have hgr2 : Real.sqrt (H t) ≤ Real.exp (rateM_A T lam L K₀ / 2 * T) *
      ((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ) +
        (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * T + S_Δ) := by
    calc Real.sqrt (H t)
        ≤ Real.exp (rateM_A T lam L K₀ / 2 * (t - 0)) *
            (Real.sqrt (H 0) + ∫ r in (0 : ℝ)..t, ψ_gr r) := hgr
      _ ≤ Real.exp (rateM_A T lam L K₀ / 2 * T) *
            (Real.sqrt (H 0) + ∫ r in (0 : ℝ)..t, ψ_gr r) :=
          mul_le_mul_of_nonneg_right hexp_le hsum_nn
      _ ≤ Real.exp (rateM_A T lam L K₀ / 2 * T) *
            ((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ) +
              (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * T + S_Δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
  have hfinal_eq :
      2 * (Real.exp (rateM_A T lam L K₀ / 2 * T) *
        ((3 + (ℓ + 1) * T) * M * (3 / 2 * τ + 1 / 2 * ω_τ) +
          (rateM_Bover2M T lam L K₀ * (τ + ω_τ) + M * ω_τ) * T + S_Δ)) =
      rateM_C1 T lam L K₀ * τ + rateM_C2 T lam L K₀ * ω_τ + rateM_C3 T lam L K₀ * S_Δ := by
    dsimp [rateM_C1, rateM_C2, rateM_C3, ℓ, M]; ring
  linarith

/-- Cellwise agreement and continuity on `[0, T]` for the piecewise-interpolated split weight
`Ftil` and quadratic bump `β`. -/
private theorem rateM_cell_val_and_cont {τ T : ℝ} {N₀ : ℕ} {U : ℕ → X} {u' : ℝ → X}
    {χ : X → ℝ} {e : ℕ → ℝ}
    (hτ : 0 < τ) (hT : 0 ≤ T) (hTN : T ≤ (N₀ : ℝ) * τ) (hu'_cont : ContinuousOn u' (Icc 0 T)) :
    let W : ℕ → X → ℝ := fun k v => (1 - χ (U k)) * Fsq v (U k) + χ (U k) * Fsq v (U (k + 1))
    let cellIdx : ℝ → ℕ := fun r => if r ≤ 0 then 1 else Nat.ceil (r / τ)
    let Ftil : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      (1 - θ) * W (n - 1) (u' r) + θ * W n (u' r)
    let β : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      χ (U n) * (θ * (1 - θ) / 2) * τ * e (n + 1)
    (∀ n, 1 ≤ n → ∀ r ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
        Ftil r = (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W (n - 1) (u' r) +
          ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W n (u' r) ∧
        β r = χ (U n) * (((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
          (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) / 2) * τ * e (n + 1)) ∧
      ContinuousOn Ftil (Icc 0 T) ∧ ContinuousOn β (Icc 0 T) := by
  intro W cellIdx Ftil β
  have hcell_val : ∀ n, 1 ≤ n → ∀ r ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
      Ftil r = (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W (n - 1) (u' r) +
        ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W n (u' r) ∧
      β r = χ (U n) * (((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
        (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) / 2) * τ * e (n + 1) := by
    intro n hn1 r ⟨hr1, hr2⟩
    rcases eq_or_lt_of_le hr1 with rfl | hgt
    · rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp [Ftil, β, cellIdx]
      · have hrpos : 0 < ((n - 1 : ℕ) : ℝ) * τ := by
          have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
          positivity
        have hci : cellIdx (((n - 1 : ℕ) : ℝ) * τ) = n - 1 := by
          dsimp [cellIdx]
          rw [ite_eq_right_iff.2 fun h => absurd hrpos (not_lt.2 h),
            mul_div_cancel_right₀ _ hτ.ne', Nat.ceil_natCast]
        have hθ1 : (((n - 1 : ℕ) : ℝ) * τ - (((n - 1) - 1 : ℕ) : ℝ) * τ) / τ = 1 := by
          have h1 : ((n - 1 : ℕ) : ℝ) - (((n - 1) - 1 : ℕ) : ℝ) = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_one]; ring
          calc (((n - 1 : ℕ) : ℝ) * τ - (((n - 1) - 1 : ℕ) : ℝ) * τ) / τ
              = (((n - 1 : ℕ) : ℝ) - (((n - 1) - 1 : ℕ) : ℝ)) * τ / τ := by ring
            _ = 1 := by rw [h1, one_mul, div_self hτ.ne']
        dsimp [Ftil, β]; rw [hci, hθ1]; simp
    · have hci : cellIdx r = n := cellIdx_eq_of_Ioc hτ hn1 hgt hr2
      dsimp [Ftil, β]; rw [hci]; exact ⟨rfl, rfl⟩
  have hFtil_cont : ContinuousOn Ftil (Icc 0 T) := by
    refine continuousOn_stitch hτ hT N₀ hTN fun n hn1 _ => ?_
    have hsub : Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T) ⊆ Icc 0 T :=
      Icc_subset_Icc (by positivity) (min_le_right _ _)
    have huc : ContinuousOn u' (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T)) :=
      hu'_cont.mono hsub
    have hW0c : ContinuousOn (fun r => W (n - 1) (u' r)) (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T)) :=
      (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_dist continuousOn_const huc).pow 2))).add
        (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_dist continuousOn_const huc).pow 2)))
    have hW1c : ContinuousOn (fun r => W n (u' r)) (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T)) :=
      (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_dist continuousOn_const huc).pow 2))).add
        (continuousOn_const.mul (continuousOn_const.mul ((continuousOn_dist continuousOn_const huc).pow 2)))
    have hθc : ContinuousOn (fun r => (r - ((n - 1 : ℕ) : ℝ) * τ) / τ)
        (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T)) := by fun_prop
    have hc := (((continuousOn_const (c := (1 : ℝ))).sub hθc).mul hW0c).add (hθc.mul hW1c)
    exact hc.congr fun r hr => (hcell_val n hn1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).1
  have hβ_cont : ContinuousOn β (Icc 0 T) := by
    refine continuousOn_stitch hτ hT N₀ hTN fun n hn1 _ => ?_
    have hc : ContinuousOn (fun r => χ (U n) * (((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
        (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) / 2) * τ * e (n + 1))
        (Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T)) := by fun_prop
    exact hc.congr fun r hr => (hcell_val n hn1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).2
  exact ⟨hcell_val, hFtil_cont, hβ_cont⟩

/-! ### Main theorem: Proposition `p:rate-M` -/

/-- **Proposition `p:rate-M`**: split-weighted Lyapunov distance bound for a convex-combination
comparison with weight `χ : X → [0, 1]`, modulus `ω_χ`, and cubic excess constant `K₀ ≥ 0`. -/
theorem p_rate_M {φ : X → EReal} {lam τ T K₀ : ℝ} {U : ℕ → X} {back fwd : ℕ → ℝ → X}
    {u : ℝ → X} {χ : X → ℝ} {ω_χ : ℝ → ℝ}
    (hT : 0 < T) (hK₀ : 0 ≤ K₀) (hlsc : LowerSemicontinuous φ)
    (hS : EStanding φ (max (-lam) 0) τ (Nat.ceil (T / τ) + 1) U)
    (hu : IsEVISolution φ lam u) (hustart : StartsAt u (U 0)) (hu0 : u 0 = U 0)
    (hω_mono : MonotoneOn ω_χ (Ici 0)) (hω_nn : ∀ r ≥ 0, 0 ≤ ω_χ r)
    (hχ_range : ∀ n ≤ Nat.ceil (T / τ) + 1, 0 ≤ χ (U n) ∧ χ (U n) ≤ 1)
    (hχ_mod : ∀ n ≤ Nat.ceil (T / τ), |χ (U (n + 1)) - χ (U n)| ≤ ω_χ (dist (U n) (U (n + 1))))
    (hcomp : ∀ n : ℕ, 1 ≤ n → n ≤ Nat.ceil (T / τ) →
      ∀ t ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) (min ((n : ℝ) * τ) T),
        ∃ η : ℝ → X, IsGeodesicBetween η (U n) (u t) ∧ EndpointInequality φ lam η ∧
          (1 - χ (U n)) * (Fsq (u t) (U n) - Fsq (u t) (U (n - 1)) + 1 / 2 * dseq U n ^ 2) +
            χ (U n) * (Fsq (u t) (U (n + 1)) - Fsq (u t) (U n) - 1 / 2 * dseq U (n + 1) ^ 2) ≤
          barDelta (U (n - 1)) η +
            χ (U n) * dist (U n) (u t) * Real.sqrt (DeltaSq (back n) (fwd n)) +
            K₀ * (dseq U n + dseq U (n + 1)) * (dseq U n + dseq U (n + 1) + dist (U n) (u t)) ^ 2) :
    let L := slopeR φ (U 0)
    let M := rateM_M T lam L
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (u t) ≤
        rateM_C1 T lam L K₀ * τ +
          rateM_C2 T lam L K₀ * ω_χ (M * τ) +
          rateM_C3 T lam L K₀ *
            ∑ n ∈ Finset.Icc 1 (Nat.ceil (T / τ)),
              χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := by
  intro L M
  set ℓ : ℝ := max (-lam) 0
  have hℓ : 0 ≤ ℓ := le_max_right _ _
  have hlam_ge : -ℓ ≤ lam := by dsimp [ℓ]; linarith [le_max_left (-lam) 0]
  have hτ := hS.tau_pos
  have hτ1 := hS.tau_le_one
  set N₀ : ℕ := Nat.ceil (T / τ)
  have hT_le_N₀ : T ≤ (N₀ : ℝ) * τ := (div_le_iff₀ hτ).1 (Nat.le_ceil (T / τ))
  have hL_nn : 0 ≤ L := by
    dsimp [L, slopeR]; exact EReal.toReal_nonneg (EVIPaper.Sec2.metricSlope_nonneg φ _)
  have hM_nn : 0 ≤ M := by dsimp [M, rateM_M]; positivity
  have hA_nn : 0 ≤ rateM_A T lam L K₀ := by dsimp [rateM_A]; positivity
  have hB_nn : 0 ≤ rateM_Bover2M T lam L K₀ := by dsimp [rateM_Bover2M]; positivity
  have hC1_nn : 0 ≤ rateM_C1 T lam L K₀ := by dsimp [rateM_C1]; positivity
  have hC2_nn : 0 ≤ rateM_C2 T lam L K₀ := by dsimp [rateM_C2]; positivity
  have hC3_nn : 0 ≤ rateM_C3 T lam L K₀ := by dsimp [rateM_C3]; positivity
  have hsumΔ_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N₀,
      χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) :=
    Finset.sum_nonneg fun n hn => mul_nonneg
      (hχ_range n (by have := (Finset.mem_Icc.1 hn).2; omega)).1 (Real.sqrt_nonneg _)
  have hstep_M : ∀ n ≤ N₀, dist (U n) (U (n + 1)) ≤ M * τ := by
    intro n hn
    have hle := hS.dist_le_exp (n := n) (by omega)
    have htime : (((n + 1 : ℕ) : ℝ) * τ) ≤ T + 2 := by
      have hN_lt : (N₀ : ℝ) < T / τ + 1 := Nat.ceil_lt_add_one (div_nonneg hT.le hτ.le)
      have hN_τ : (N₀ : ℝ) * τ < T + τ := by
        have := (lt_div_iff₀ hτ).1 (by linarith : ((N₀ : ℝ) - 1) < T / τ)
        linarith
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.2 hn
      push_cast; nlinarith
    have hexp : Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) ≤ Real.exp (2 * ℓ * (T + 2)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h2 : τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * L ≤ M * τ := by
      dsimp [M, rateM_M, ℓ]
      have := mul_le_mul_of_nonneg_left hexp hτ.le
      nlinarith
    exact hle.trans h2
  have hslope_M : ∀ n ≤ N₀ + 1, slopeR φ (U n) ≤ M := by
    intro n hn
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · dsimp [M, rateM_M, L, ℓ]
      have hexp1 : 1 ≤ Real.exp (2 * max (-lam) 0 * (T + 2)) := Real.one_le_exp (by positivity)
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hd1 : slopeR φ (U (m + 1)) ≤ dist (U m) (U (m + 1)) / τ :=
        ms_step_slope_toReal_le hS.neverBot hτ (hS.scheme.step m (by omega)) (hS.mem_dom (by omega))
      have hdM := hstep_M m (by omega)
      exact hd1.trans ((div_le_iff₀ hτ).2 hdM)
  let u' : ℝ → X := fun r => if r ≤ 0 then U 0 else u r
  have hu'_eq : ∀ r ≥ 0, u' r = u r := by
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hpos
    · simp [u', hu0]
    · simp [u', not_le.2 hpos]
  have hu'_up : IsEVISolutionUpTo φ lam T u' :=
    IsEVISolutionUpTo.of_isEVISolution hS.neverBot hlsc hu (hS.mem_dom (Nat.zero_le _)) hustart T
  -- Split into `L = 0` (stationary) and `L > 0`.
  rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
  · have hU_const : ∀ n ≤ N₀ + 1, U n = U 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hd0 : dist (U k) (U (k + 1)) = 0 := by
          have h := hstep_M k (by omega)
          have hM0 : M = 0 := by dsimp [M, rateM_M]; rw [← hL0, mul_zero]
          rw [hM0, zero_mul] at h
          exact le_antisymm h dist_nonneg
        rw [← dist_eq_zero.1 hd0, ih (by omega)]
    have hu_const : ∀ t ∈ Icc (0 : ℝ) T, u' t = U 0 :=
      evi_stationary_of_slope_zero hS.neverBot hℓ hlam_ge hT.le hS.weak
        (hS.mem_dom (Nat.zero_le _)) hS.slope_fin hL0.symm (by simp [u']) hu'_up
    intro t ht
    have hceil_le : Nat.ceil (t / τ) ≤ N₀ := Nat.ceil_mono (div_le_div_of_nonneg_right ht.2 hτ.le)
    have hpc : pcInterp τ U t = U 0 := hU_const (Nat.ceil (t / τ)) (by omega)
    rw [hpc, ← hu'_eq t ht.1, hu_const t ht, dist_self]
    have hω_nonneg : 0 ≤ ω_χ (M * τ) := hω_nn (M * τ) (by positivity)
    have h1 : 0 ≤ rateM_C1 T lam L K₀ * τ := mul_nonneg hC1_nn hτ.le
    have h2 : 0 ≤ rateM_C2 T lam L K₀ * ω_χ (M * τ) := mul_nonneg hC2_nn hω_nonneg
    have h3 : 0 ≤ rateM_C3 T lam L K₀ * ∑ n ∈ Finset.Icc 1 N₀,
        χ (U n) * Real.sqrt (DeltaSq (back n) (fwd n)) := mul_nonneg hC3_nn hsumΔ_nn
    linarith
  · have hMpos : 0 < M := by dsimp [M, rateM_M]; positivity
    set ω_τ : ℝ := ω_χ (M * τ)
    have hω0 : 0 ≤ ω_τ := hω_nn (M * τ) (by positivity)
    have hχ_mod_ω : ∀ n ≤ N₀, |χ (U (n + 1)) - χ (U n)| ≤ ω_τ := fun n hn =>
      (hχ_mod n hn).trans (hω_mono (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (by positivity)) (hstep_M n hn))
    have hL_le_M : L ≤ M := hslope_M 0 (Nat.zero_le _)
    -- Define `e`, `W`, `cellIdx`, `Ftil`, `R1`, `β`, `H`.
    let e : ℕ → ℝ := fun k => (φ (U (k - 1))).toReal - (φ (U k)).toReal
    let W : ℕ → X → ℝ := fun k v => (1 - χ (U k)) * Fsq v (U k) + χ (U k) * Fsq v (U (k + 1))
    let cellIdx : ℝ → ℕ := fun r => if r ≤ 0 then 1 else Nat.ceil (r / τ)
    let Ftil : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      (1 - θ) * W (n - 1) (u' r) + θ * W n (u' r)
    let R1 : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      (1 - θ) * (1 - χ (U (n - 1))) * e n - (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2
    let β : ℝ → ℝ := fun r =>
      let n := cellIdx r
      let θ := (r - ((n - 1 : ℕ) : ℝ) * τ) / τ
      χ (U n) * (θ * (1 - θ) / 2) * τ * e (n + 1)
    set C0 : ℝ := (4 + (ℓ + 1) * T) * M ^ 2
    let H : ℝ → ℝ := fun r => Ftil r - (∫ s in (0 : ℝ)..r, R1 s) - β r + C0 * (τ ^ 2 + ω_τ * τ)
    -- Step 2 bound on `∫_0^r R1`.
    obtain ⟨hR1_intN, hR1_bd⟩ := rateM_R1_integral_bound hS hT hM_nn hω0 hL_le_M hstep_M hslope_M
      hχ_range hχ_mod_ω
    have hR1_intT : IntervalIntegrable R1 volume 0 T :=
      hR1_intN.mono_set (by rw [uIcc_of_le hT.le, uIcc_of_le (by positivity)]; exact Icc_subset_Icc_right hT_le_N₀)
    -- Cellwise formulas and continuity of `Ftil`, `β`, and `H` on `Icc 0 T`.
    obtain ⟨hcell_val_raw, hFtil_cont_raw, hβ_cont_raw⟩ :=
      rateM_cell_val_and_cont (U := U) (χ := χ) (e := e) hτ hT.le hT_le_N₀ hu'_up.continuousOn
    have hcell_val : ∀ n, 1 ≤ n → ∀ r ∈ Icc (((n - 1 : ℕ) : ℝ) * τ) ((n : ℝ) * τ),
        Ftil r = (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W (n - 1) (u' r) +
          ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) * W n (u' r) ∧
        β r = χ (U n) * (((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
          (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) / 2) * τ * e (n + 1) := hcell_val_raw
    have hFtil_cont : ContinuousOn Ftil (Icc 0 T) := hFtil_cont_raw
    have hβ_cont : ContinuousOn β (Icc 0 T) := hβ_cont_raw
    have hIntR1_cont : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, R1 s) (Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hR1_intT
        (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
      simpa [uIcc_of_le hT.le] using h
    have hH_cont : ContinuousOn H (Icc 0 T) :=
      ((hFtil_cont.sub hIntR1_cont).sub hβ_cont).add continuousOn_const
    -- Bound `β r ≤ M^2 τ^2` and lower bound `H r ≥ Ftil r + (M τ)^2` on `Icc 0 T`.
    have hβ_bd := rateM_beta_bound hS hT hM_nn rfl hstep_M hslope_M hχ_range
    have hH_lb : ∀ r ∈ Icc (0 : ℝ) T, Ftil r + (M * τ) ^ 2 ≤ H r := by
      intro r hr
      have hR1r := (abs_le.1 (hR1_bd r hr (hr.2.trans hT_le_N₀))).2
      have hβ_le : β r ≤ M ^ 2 * τ ^ 2 := by simpa [β, cellIdx, e] using hβ_bd r hr
      dsimp [H, C0]
      nlinarith [sq_nonneg M, sq_nonneg τ, mul_nonneg hω0 hτ.le]
    -- Global integral inequality for `H` on `Icc 0 T`.
    let Δ : ℕ → ℝ := fun n => Real.sqrt (DeltaSq (back n) (fwd n))
    let gΔ : ℝ → ℝ := fun r => (χ (U (cellIdx r)) * Δ (cellIdx r)) / τ
    let F_rhs : ℝ → ℝ := fun r =>
      (3 * ℓ + 16 * K₀ * M) * H r +
        (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ) +
        2 * Real.sqrt (H r) * (M * ω_τ + gΔ r)
    obtain ⟨hgΔ_intT, hgΔ_nn, hgΔ_sum_le⟩ := rateM_gΔ_int_and_sum hτ hT hT_le_N₀
      (fun n => χ (U n) * Δ n) fun n _ hnN =>
        mul_nonneg (hχ_range n (by omega)).1 (Real.sqrt_nonneg _)
    have hFrhs_int : IntervalIntegrable F_rhs volume 0 T := by
      have h1 : IntervalIntegrable (fun r =>
          (3 * ℓ + 16 * K₀ * M) * H r +
            (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ)) volume 0 T :=
        ((hH_cont.intervalIntegrable_of_Icc hT.le).const_mul _).add intervalIntegrable_const
      have h2sqrt_cont : ContinuousOn (fun r => 2 * Real.sqrt (H r)) (Icc 0 T) :=
        continuousOn_const.mul hH_cont.sqrt
      have h2 : IntervalIntegrable (fun r => 2 * Real.sqrt (H r) * (M * ω_τ)) volume 0 T :=
        (h2sqrt_cont.mul continuousOn_const).intervalIntegrable_of_Icc hT.le
      have h3 : IntervalIntegrable (fun r => 2 * Real.sqrt (H r) * gΔ r) volume 0 T :=
        hgΔ_intT.continuousOn_mul (by rwa [uIcc_of_le hT.le])
      have heq : F_rhs = fun r =>
          ((3 * ℓ + 16 * K₀ * M) * H r +
            (ℓ / 4 + 16 * K₀ * M + 1 / 2) * M ^ 2 * (τ ^ 2 + ω_τ * τ)) +
          (2 * Real.sqrt (H r) * (M * ω_τ) + 2 * Real.sqrt (H r) * gΔ r) := by
        funext r; dsimp [F_rhs]; ring
      rw [heq]
      exact h1.add (h2.add h3)
    have hH_ineq : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → H y - H x ≤ ∫ r in x..y, F_rhs r := by
      refine integral_ineq_stitch hτ hT.le N₀ hT_le_N₀ hFrhs_int fun n hn1 hnN x y hx hxy hy => ?_
      have hx0 : 0 ≤ x := le_trans (by positivity) hx
      have hyT : y ≤ T := hy.trans (min_le_right _ _)
      have hy_c : y ≤ (n : ℝ) * τ := hy.trans (min_le_left _ _)
      have hcomp' : ∀ m, 1 ≤ m → m ≤ N₀ →
          ∀ r ∈ Icc (((m - 1 : ℕ) : ℝ) * τ) (min ((m : ℝ) * τ) T),
            ∃ η : ℝ → X, IsGeodesicBetween η (U m) (u' r) ∧ EndpointInequality φ lam η ∧
              (1 - χ (U m)) * (Fsq (u' r) (U m) - Fsq (u' r) (U (m - 1)) + 1 / 2 * dseq U m ^ 2) +
                χ (U m) * (Fsq (u' r) (U (m + 1)) - Fsq (u' r) (U m) - 1 / 2 * dseq U (m + 1) ^ 2) ≤
              barDelta (U (m - 1)) η +
                χ (U m) * dist (U m) (u' r) * Real.sqrt (DeltaSq (back m) (fwd m)) +
                K₀ * (dseq U m + dseq U (m + 1)) * (dseq U m + dseq U (m + 1) + dist (U m) (u' r)) ^ 2 := by
        intro m hm1 hmN r hr
        have hr0 : 0 ≤ r := le_trans (by positivity) hr.1
        rw [hu'_eq r hr0]
        exact hcomp m hm1 hmN r hr
      have hcell_H := rateM_cell_ineq hT hK₀ hMpos hω0 hS hu'_up hstep_M hχ_range hχ_mod_ω
        hcomp' n hn1 hnN hx hxy hy H (hH_cont.mono (Icc_subset_Icc hx0 hyT))
        (fun r hr => by
          have h1 := hH_lb r ⟨hx0.trans hr.1, hr.2.trans hyT⟩
          rw [(hcell_val n hn1 r ⟨hx.trans hr.1, hr.2.trans hy_c⟩).1] at h1
          exact h1)
        (fun _ _ => by
          have hvx := hcell_val n hn1 x ⟨hx, hxy.trans hy_c⟩
          have hvy := hcell_val n hn1 y ⟨hx.trans hxy, hy_c⟩
          have hint_sub : (∫ s in (0 : ℝ)..y, R1 s) - (∫ s in (0 : ℝ)..x, R1 s) = ∫ s in x..y, R1 s := by
            have hi1 : IntervalIntegrable R1 volume 0 x :=
              hR1_intT.mono_set (by rw [uIcc_of_le hx0, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl (hxy.trans hyT))
            have hi2 : IntervalIntegrable R1 volume x y :=
              hR1_intT.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le hT.le]; exact Icc_subset_Icc hx0 hyT)
            linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have hR1_eq : ∫ s in x..y, R1 s =
              ∫ s in x..y, ((1 - (s - ((n - 1 : ℕ) : ℝ) * τ) / τ) * (1 - χ (U (n - 1))) * e n -
                (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2) := by
            refine intervalIntegral.integral_congr_ae ?_
            have hne : ∀ᵐ s : ℝ ∂volume, s ≠ y := by simp [ae_iff]
            filter_upwards [hne] with s hsy hs
            rw [uIoc_of_le hxy] at hs
            have hci := cellIdx_eq_of_Ioc hτ hn1 (lt_of_le_of_lt hx hs.1) (hs.2.trans hy_c)
            dsimp [R1, cellIdx]; rw [hci]
          have hnm : n - 1 + 1 = n := by omega
          dsimp only [H]
          rw [hvx.1, hvx.2, hvy.1, hvy.2]
          dsimp only [W, e] at hR1_eq ⊢
          rw [hnm]
          simp only [Nat.add_sub_cancel] at hR1_eq ⊢
          have hsub_R1 : (∫ s in (0 : ℝ)..y, R1 s) - (∫ s in (0 : ℝ)..x, R1 s) =
              ∫ s in x..y, ((1 - (s - ((n - 1 : ℕ) : ℝ) * τ) / τ) * (1 - χ (U (n - 1))) *
                ((φ (U (n - 1))).toReal - (φ (U n)).toReal) -
                (1 - χ (U n)) / (2 * τ) * dseq U n ^ 2) := hint_sub.trans hR1_eq
          linear_combination -hsub_R1)
      refine hcell_H.trans_eq (intervalIntegral.integral_congr_ae ?_)
      have hne : ∀ᵐ r : ℝ ∂volume, r ≠ y := by simp [ae_iff]
      filter_upwards [hne] with r hry hr
      rw [uIoc_of_le hxy] at hr
      have hci := cellIdx_eq_of_Ioc hτ hn1 (lt_of_le_of_lt hx hr.1) (hr.2.trans hy_c)
      dsimp [F_rhs, gΔ, Δ, cellIdx]; rw [hci]
    -- Helper: cell membership & bounds for any `r ∈ Icc 0 T`.
    have hci_cell : ∀ r ∈ Icc (0 : ℝ) T,
        1 ≤ cellIdx r ∧ cellIdx r ≤ N₀ ∧
          r ∈ Icc (((cellIdx r - 1 : ℕ) : ℝ) * τ) ((cellIdx r : ℝ) * τ) := by
      intro r hr
      dsimp [cellIdx]
      split_ifs with h0
      · have hN0_pos : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hT hτ)).ne'
        refine ⟨le_rfl, hN0_pos, ?_⟩
        simp; exact ⟨hr.1, (le_antisymm h0 hr.1) ▸ hτ.le⟩
      · push Not at h0
        have h1 : 1 ≤ Nat.ceil (r / τ) :=
          Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos h0 hτ)).ne'
        have h2 : Nat.ceil (r / τ) ≤ N₀ := Nat.ceil_mono (div_le_div_of_nonneg_right hr.2 hτ.le)
        refine ⟨h1, h2, ?_, (div_le_iff₀ hτ).1 (Nat.le_ceil (r / τ))⟩
        have hlt := Nat.ceil_lt_add_one (div_nonneg hr.1 hτ.le)
        rw [Nat.cast_sub h1, Nat.cast_one]
        exact (le_div_iff₀ hτ).1 (by linarith)
    have hH_m0_and_dist : ∀ r ∈ Icc (0 : ℝ) T,
        (M * τ) ^ 2 ≤ H r ∧ dist (U (cellIdx r)) (u' r) ≤ 2 * Real.sqrt (H r) := by
      intro r hr
      obtain ⟨hn1, hnN, hr_in⟩ := hci_cell r hr
      set n := cellIdx r
      have hθ0 : 0 ≤ (r - ((n - 1 : ℕ) : ℝ) * τ) / τ := div_nonneg (sub_nonneg.2 hr_in.1) hτ.le
      have hθ1 : (r - ((n - 1 : ℕ) : ℝ) * τ) / τ ≤ 1 := by
        rw [div_le_one hτ]
        have : (n : ℝ) * τ - ((n - 1 : ℕ) : ℝ) * τ = τ := by
          rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        linarith [hr_in.2]
      have ha1 : dist (U (n - 1)) (U n) ≤ M * τ := by
        obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [hm]; simpa using hstep_M m (by omega)
      have hnm : n - 1 + 1 = n := by omega
      have hF_eq : Ftil r =
          (1 - (r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
            ((1 - χ (U (n - 1))) * Fsq (u' r) (U (n - 1)) + χ (U (n - 1)) * Fsq (u' r) (U n)) +
          ((r - ((n - 1 : ℕ) : ℝ) * τ) / τ) *
            ((1 - χ (U n)) * Fsq (u' r) (U n) + χ (U n) * Fsq (u' r) (U (n + 1))) := by
        have h := (hcell_val n hn1 r hr_in).1
        dsimp only [W] at h; rwa [hnm] at h
      have hH_ge := hH_lb r hr
      rw [hF_eq] at hH_ge
      obtain ⟨hFnn, hdist⟩ := rateM_Ftil_dist_bound ⟨hθ0, hθ1⟩ (hχ_range (n - 1) (by omega))
        (hχ_range n (by omega)) ha1 (hstep_M n hnN) hH_ge
      exact ⟨by linarith, hdist⟩
    have hH0_le : H 0 ≤ (5 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) := by
      have hF0 : Ftil 0 = 1 / 2 * χ (U 0) * dist (U 0) (U 1) ^ 2 := by
        dsimp [Ftil, cellIdx, W, Fsq, u']; simp [dist_comm]; ring
      have hβ0 : β 0 = 0 := by dsimp [β, cellIdx]; simp
      have hF0_le : Ftil 0 ≤ 1 / 2 * M ^ 2 * τ ^ 2 := by
        rw [hF0]
        have hd : dist (U 0) (U 1) ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ dist_nonneg (hstep_M 0 (Nat.zero_le _)) 2
        have hχ0 := hχ_range 0 (Nat.zero_le _)
        have h1 : 1 / 2 * χ (U 0) * dist (U 0) (U 1) ^ 2 ≤ 1 / 2 * χ (U 0) * (M * τ) ^ 2 :=
          mul_le_mul_of_nonneg_left hd (by linarith)
        have h2 : 1 / 2 * χ (U 0) * (M * τ) ^ 2 ≤ 1 / 2 * 1 * (M * τ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith [show 1 / 2 * 1 * (M * τ) ^ 2 = 1 / 2 * M ^ 2 * τ ^ 2 by ring]
      dsimp [H, C0]
      rw [intervalIntegral.integral_same, hβ0]
      have hM2_nn : 0 ≤ M ^ 2 * (ω_τ * τ) := mul_nonneg (sq_nonneg M) (mul_nonneg hω0 hτ.le)
      have hM2t_nn : 0 ≤ M ^ 2 * τ ^ 2 := by positivity
      linarith [show (5 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) -
          (4 + (ℓ + 1) * T) * M ^ 2 * (τ ^ 2 + ω_τ * τ) = M ^ 2 * τ ^ 2 + M ^ 2 * (ω_τ * τ) by ring]
    have hgr_all := rateM_gronwall_finish hT hτ hK₀ hLpos hω0 hsumΔ_nn hH_cont
      (fun r hr => (hH_m0_and_dist r hr).1) hH0_le hgΔ_intT hgΔ_nn hgΔ_sum_le hH_ineq
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hpc0 : pcInterp τ U 0 = U 0 := by simp [pcInterp]
      rw [hpc0, hu0, dist_self]; positivity
    · have hci_t : cellIdx t = Nat.ceil (t / τ) := by
        dsimp [cellIdx]; exact ite_eq_right_iff.2 fun h => absurd htpos (not_lt.2 h)
      have hdist := (hH_m0_and_dist t ht).2
      rw [hci_t, hu'_eq t ht.1] at hdist
      exact hdist.trans (hgr_all t ht)

end CurvatureSign
