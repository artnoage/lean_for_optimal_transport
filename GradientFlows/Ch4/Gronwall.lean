module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch1.VectorDerivative

/-!
# AGS Lemma 4.1.8: Gronwall-type lemma for quadratic differential inequalities

Formalises `AGS-4.1.8` (Lemma 4.1.8, pp. 88–89, (4.1.28)–(4.1.33)): if `x : ℝ → ℝ` is continuous
on `[0, T]` with `t ↦ x(t)²` absolutely continuous on `[0, T]`, `a, b` are interval-integrable on
`[0, T]`, and
`(x²)'(t) + 2 λ x²(t) ≤ a(t) + 2 b(t) x(t)` for a.e. `t ∈ (0, T)`,
then for every `t ∈ [0, T]`,
`e^{λ t} |x(t)| ≤ B + √(B² + x(0)² + A) ≤ √(x(0)² + A) + 2 B`,
where `A = sup_{s ∈ [0, T]} ∫_0^s e^{2 λ r} a(r) dr` and `B = ∫_0^T e^{λ r} |b(r)| dr`.

Assuming only continuity of `x` and absolute continuity of `x²` (rather than absolute continuity of
`x` itself) is strictly stronger and applies directly to `x(t) = √(d²_{τη}(t, t))` in Corollary
4.1.7, where `d²_{τη}(t, t)` is piecewise quadratic. Corollaries assuming
`AbsolutelyContinuousOnInterval x 0 T` or `IsACp 1 x (Icc 0 T)` are also provided.

## Main theorems
* `GradientFlows.gronwall_sq_sup_le` — core uniform-on-`[0, T]` bound (both quadratic-formula and
  AGS (4.1.29) forms) under `ContinuousOn x (Icc 0 T)` and `AbsolutelyContinuousOnInterval (x ^ 2)`.
* `GradientFlows.gronwall_sq_le` — AGS (4.1.29) at `t = T`.
* `GradientFlows.gronwall_sq_le_of_ac` — AGS Lemma 4.1.8 for `AbsolutelyContinuousOnInterval x 0 T`.
* `GradientFlows.gronwall_sq_le_of_isACp` — AGS Lemma 4.1.8 for `IsACp 1 x (Icc 0 T)`.
* `GradientFlows.sSup_integral_add_le`, `GradientFlows.sSup_integral_le_integral_posPart` —
  sup-integral helpers for AGS (4.1.26)–(4.1.27).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- `s ↦ exp (c * s)` is absolutely continuous on `[0, T]`. -/
private theorem absolutelyContinuousOnInterval_exp_mul (c T : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (c * s)) 0 T := by
  have hint : IntervalIntegrable (fun s : ℝ => c * Real.exp (c * s)) volume 0 T :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 T
  have hac_int := hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 T := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hε⟩
  refine (hconst.add hac_int).congr fun t _ => ?_
  have hftc : ∫ s in (0 : ℝ)..t, c * Real.exp (c * s) = Real.exp (c * t) - Real.exp (c * 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => Real.exp (c * r))
      (fun x _ => by
        have h1 : HasDerivAt (fun r : ℝ => c * r) c x := by simpa using (hasDerivAt_id x).const_mul c
        convert h1.exp using 1
        ring)
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
  simp only [Pi.add_apply, hftc, mul_zero, Real.exp_zero, add_sub_cancel]

/-- The integral functional `t ↦ ∫_0^t f(s) ds` is continuous on `[0, T]` when `f` is
interval-integrable on `[0, T]`, hence bounded above on `[0, T]`. -/
theorem bddAbove_image_integral_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    BddAbove ((fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) '' Icc 0 T) := by
  have hcont : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (Icc 0 T) := by
    have h := hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc |>.continuousOn
    rwa [uIcc_of_le hT] at h
  exact (isCompact_Icc.image_of_continuousOn hcont).bddAbove

/-- `0 ≤ sup_{t ∈ [0, T]} ∫_0^t f(s) ds` for any `T ≥ 0` and interval-integrable `f`. -/
theorem nonneg_sSup_image_integral_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    0 ≤ sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) '' Icc 0 T) := by
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) '' Icc 0 T :=
    ⟨0, left_mem_Icc.2 hT, by simp⟩
  exact le_csSup (bddAbove_image_integral_Icc hT hf) h0

/-- Subadditivity of `sup_{t ∈ [0, T]} ∫_0^t`: used in AGS (4.1.26). -/
theorem sSup_integral_add_le {f g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, (f s + g s)) '' Icc 0 T) ≤
      sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) '' Icc 0 T) +
        sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) '' Icc 0 T) := by
  refine csSup_le ((nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_add (hf.mono_set hsub) (hg.mono_set hsub)]
  exact add_le_add
    (le_csSup (bddAbove_image_integral_Icc hT hf) (mem_image_of_mem _ ht))
    (le_csSup (bddAbove_image_integral_Icc hT hg) (mem_image_of_mem _ ht))

/-- For nonnegative `g` on `[0, T]`, `sup_{t ∈ [0, T]} ∫_0^t g(s) ds = ∫_0^T g(s) ds`. -/
theorem sSup_integral_eq_of_nonneg {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (hnn : ∀ s ∈ Ioc 0 T, 0 ≤ g s) :
    sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) '' Icc 0 T) = ∫ s in (0 : ℝ)..T, g s := by
  refine le_antisymm ?_ (le_csSup (bddAbove_image_integral_Icc hT hg)
    (mem_image_of_mem _ (right_mem_Icc.2 hT)))
  refine csSup_le ((nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
  refine setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hnn))
    (Ioc_subset_Ioc_right ht.2).eventuallyLE

/-- **AGS (4.1.27):** `sup_{t ∈ [0, T]} ∫_0^t f(s) ds ≤ ∫_0^T max (f s) 0 ds`. -/
theorem sSup_integral_le_integral_posPart {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) '' Icc 0 T) ≤
      ∫ s in (0 : ℝ)..T, max (f s) 0 := by
  have hpos_int : IntervalIntegrable (fun s => max (f s) 0) volume 0 T := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hf
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (h1.sup integrableOn_zero)
  refine csSup_le ((nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right ht.2
  have hle1 : ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..t, max (f s) 0 :=
    intervalIntegral.integral_mono_on ht.1 (hf.mono_set hsub) (hpos_int.mono_set hsub)
      fun s _ => le_max_left _ _
  have hle2 : ∫ s in (0 : ℝ)..t, max (f s) 0 ≤ ∫ s in (0 : ℝ)..T, max (f s) 0 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hpos_int)
      (Eventually.of_forall fun _ => le_max_right _ _)
      (Ioc_subset_Ioc_right ht.2).eventuallyLE
  exact hle1.trans hle2

/-- **AGS Lemma 4.1.8 (core uniform-on-`[0, T]` form, pp. 88–89):**
let `x : ℝ → ℝ` be continuous on `[0, T]` with `t ↦ x(t)²` absolutely continuous on `[0, T]`,
and let `a, b` be interval-integrable on `[0, T]` satisfying (4.1.28):
`(x²)'(t) + 2 λ x²(t) ≤ a(t) + 2 b(t) x(t)` for a.e. `t ∈ (0, T)`.
Then setting `A = sup_{t ∈ [0, T]} ∫_0^t e^{2 λ s} a(s) ds` and
`B = ∫_0^T e^{λ s} |b(s)| ds`, we have `0 ≤ A`, `0 ≤ B`, and for every `t ∈ [0, T]`:
1. `e^{λ t} |x(t)| ≤ B + √(B² + x(0)² + A)`, and
2. `e^{λ t} |x(t)| ≤ √(x(0)² + A) + 2 B` (AGS (4.1.29)). -/
theorem gronwall_sq_sup_le {x a b : ℝ → ℝ} {lam T : ℝ} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx2_ac : AbsolutelyContinuousOnInterval (fun t => x t ^ 2) 0 T)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv (fun s => x s ^ 2) t + 2 * lam * x t ^ 2 ≤ a t + 2 * b t * x t) :
    let A : ℝ := sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * a s) '' Icc 0 T)
    let B : ℝ := ∫ s in (0 : ℝ)..T, Real.exp (lam * s) * |b s|
    0 ≤ A ∧ 0 ≤ B ∧
      (∀ t ∈ Icc 0 T, Real.exp (lam * t) * |x t| ≤ B + Real.sqrt (B ^ 2 + (x 0 ^ 2 + A))) ∧
      (∀ t ∈ Icc 0 T, Real.exp (lam * t) * |x t| ≤ Real.sqrt (x 0 ^ 2 + A) + 2 * B) := by
  intro A B
  have hexp2_cont : ContinuousOn (fun s : ℝ => Real.exp (2 * lam * s)) (uIcc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hexp1_cont : ContinuousOn (fun s : ℝ => Real.exp (lam * s)) (uIcc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have ha_exp : IntervalIntegrable (fun s => Real.exp (2 * lam * s) * a s) volume 0 T :=
    ha.continuousOn_mul hexp2_cont
  have hb_abs : IntervalIntegrable (fun s => |b s|) volume 0 T := hb.abs
  have hb_exp : IntervalIntegrable (fun s => Real.exp (lam * s) * |b s|) volume 0 T :=
    hb_abs.continuousOn_mul hexp1_cont
  have hA0 : 0 ≤ A := nonneg_sSup_image_integral_Icc hT ha_exp
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hT fun s _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  -- Set `y(t) = exp (lam * t) * x(t)` and attain `Y = max_{t ∈ [0, T]} |y(t)|`
  let y : ℝ → ℝ := fun t => Real.exp (lam * t) * x t
  have hy_cont : ContinuousOn (fun t => |y t|) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hx_cont).abs
  obtain ⟨tMax, htMax, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hy_cont
  set Y : ℝ := |y tMax| with hY_def
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hy_le_Y : ∀ t ∈ Icc 0 T, |y t| ≤ Y := fun t ht => hMax ht
  -- Key identity: `y(t)² = exp (2 * lam * t) * x(t)²`
  have hy_sq : ∀ t : ℝ, y t ^ 2 = Real.exp (2 * lam * t) * x t ^ 2 := fun t => by
    dsimp only [y]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hexp2_ac : AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (2 * lam * s)) 0 T :=
    absolutelyContinuousOnInterval_exp_mul (2 * lam) T
  -- Integrate `(e^{2λs} x(s)²)'` on `[0, tMax]`
  have hsub : uIcc 0 tMax ⊆ uIcc 0 T := by
    rw [uIcc_of_le htMax.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right htMax.2
  have hIBP := (hexp2_ac.mono hsub).integral_deriv_mul_eq_sub (hx2_ac.mono hsub)
  have hderiv_exp : ∀ s : ℝ, deriv (fun r : ℝ => Real.exp (2 * lam * r)) s =
      2 * lam * Real.exp (2 * lam * s) := fun s => by
    have h1 : HasDerivAt (fun r : ℝ => 2 * lam * r) (2 * lam) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * lam)
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (2 * lam * r)) (2 * lam * Real.exp (2 * lam * s)) s := by
      simpa [mul_comm] using h1.exp
    exact h2.deriv
  have hY_sq_sub : Y ^ 2 - x 0 ^ 2 =
      ∫ s in (0 : ℝ)..tMax,
        Real.exp (2 * lam * s) * (deriv (fun r => x r ^ 2) s + 2 * lam * x s ^ 2) := by
    have hLHS : Y ^ 2 - x 0 ^ 2 =
        Real.exp (2 * lam * tMax) * x tMax ^ 2 - Real.exp (2 * lam * 0) * x 0 ^ 2 := by
      rw [hY_def, sq_abs, hy_sq tMax, mul_zero, Real.exp_zero, one_mul]
    rw [hLHS, ← hIBP]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hderiv_exp s]
    ring
  have hLHS_int : IntervalIntegrable (fun s =>
      Real.exp (2 * lam * s) * (deriv (fun r => x r ^ 2) s + 2 * lam * x s ^ 2)) volume 0 tMax := by
    have h1 := ((hexp2_ac.mono hsub).intervalIntegrable_deriv.mul_continuousOn
      (hx2_ac.mono hsub).continuousOn).add
      ((hx2_ac.mono hsub).intervalIntegrable_deriv.continuousOn_mul
        (hexp2_ac.mono hsub).continuousOn)
    refine h1.congr fun s _ => ?_
    rw [hderiv_exp s]
    ring
  have hRHS_int : IntervalIntegrable
      (fun s => Real.exp (2 * lam * s) * a s + 2 * Y * (Real.exp (lam * s) * |b s|))
      volume 0 tMax :=
    (ha_exp.mono_set hsub).add ((hb_exp.mono_set hsub).const_mul (2 * Y))
  have hmono_int : ∫ s in (0 : ℝ)..tMax,
      Real.exp (2 * lam * s) * (deriv (fun r => x r ^ 2) s + 2 * lam * x s ^ 2) ≤
      ∫ s in (0 : ℝ)..tMax,
        (Real.exp (2 * lam * s) * a s + 2 * Y * (Real.exp (lam * s) * |b s|)) := by
    rw [intervalIntegral.integral_of_le htMax.1, intervalIntegral.integral_of_le htMax.1]
    refine setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htMax.1).1 hLHS_int)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le htMax.1).1 hRHS_int) ?_
    have hne_T : ∀ᵐ s, s ≠ T := by simp [ae_iff, measure_singleton]
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hineq, hne_T] with s hs hsT hsIoc
    have hsIoo : s ∈ Ioo 0 T := ⟨hsIoc.1, lt_of_le_of_ne (hsIoc.2.trans htMax.2) hsT⟩
    have h1 := mul_le_mul_of_nonneg_left (hs hsIoo) (Real.exp_pos (2 * lam * s)).le
    have hexp_mul : Real.exp (2 * lam * s) = Real.exp (lam * s) * Real.exp (lam * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (2 * lam * s) * (2 * b s * x s) ≤
        2 * Y * (Real.exp (lam * s) * |b s|) := by
      have hterm : Real.exp (2 * lam * s) * (2 * b s * x s) =
          2 * (Real.exp (lam * s) * b s) * y s := by
        dsimp only [y]; rw [hexp_mul]; ring
      rw [hterm]
      have habs : b s * y s ≤ |b s| * |y s| := by
        have := le_abs_self (b s * y s)
        rwa [abs_mul] at this
      have hys : |y s| ≤ Y := hy_le_Y s ⟨hsIoc.1.le, hsIoc.2.trans htMax.2⟩
      have hby : b s * y s ≤ |b s| * Y :=
        habs.trans (mul_le_mul_of_nonneg_left hys (abs_nonneg _))
      have hexp_nn : 0 ≤ Real.exp (lam * s) := (Real.exp_pos _).le
      nlinarith [hby]
    linarith [mul_add (Real.exp (2 * lam * s)) (a s) (2 * b s * x s)]
  -- Bound the RHS integral by `A + 2 * Y * B`
  have hA_ge : ∫ s in (0 : ℝ)..tMax, Real.exp (2 * lam * s) * a s ≤ A :=
    le_csSup (bddAbove_image_integral_Icc hT ha_exp) (mem_image_of_mem _ htMax)
  have hB_ge : ∫ s in (0 : ℝ)..tMax, Real.exp (lam * s) * |b s| ≤ B := by
    dsimp only [B]
    rw [intervalIntegral.integral_of_le htMax.1, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hb_exp)
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (Ioc_subset_Ioc_right htMax.2).eventuallyLE
  have hY_quad : Y ^ 2 ≤ x 0 ^ 2 + A + 2 * B * Y := by
    rw [intervalIntegral.integral_add (ha_exp.mono_set hsub) ((hb_exp.mono_set hsub).const_mul (2 * Y)),
      intervalIntegral.integral_const_mul] at hmono_int
    nlinarith [hY_sq_sub]
  -- Complete the square: `(Y - B)² ≤ B² + (x 0² + A)`
  have hcomp : (Y - B) ^ 2 ≤ B ^ 2 + (x 0 ^ 2 + A) := by nlinarith
  have hY_tight : Y ≤ B + Real.sqrt (B ^ 2 + (x 0 ^ 2 + A)) := by
    have hle : Y - B ≤ Real.sqrt (B ^ 2 + (x 0 ^ 2 + A)) :=
      (le_abs_self (Y - B)).trans (Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hcomp))
    linarith
  have hsqrt_le : Real.sqrt (B ^ 2 + (x 0 ^ 2 + A)) ≤ B + Real.sqrt (x 0 ^ 2 + A) := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg hB0 (Real.sqrt_nonneg _), ?_⟩
    have hnn : 0 ≤ x 0 ^ 2 + A := add_nonneg (sq_nonneg _) hA0
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (x 0 ^ 2 + A)]
  have hY_ags : Y ≤ Real.sqrt (x 0 ^ 2 + A) + 2 * B := by linarith
  have hy_abs : ∀ t : ℝ, Real.exp (lam * t) * |x t| = |y t| := fun t => by
    dsimp only [y]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine ⟨hA0, hB0, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hy_abs t]; exact (hy_le_Y t ht).trans hY_tight
  · rw [hy_abs t]; exact (hy_le_Y t ht).trans hY_ags

/-- **AGS Lemma 4.1.8, (4.1.29) at `t = T`** (under `ContinuousOn x (Icc 0 T)` and
`AbsolutelyContinuousOnInterval (x ^ 2) 0 T`). -/
theorem gronwall_sq_le {x a b : ℝ → ℝ} {lam T : ℝ} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx2_ac : AbsolutelyContinuousOnInterval (fun t => x t ^ 2) 0 T)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv (fun s => x s ^ 2) t + 2 * lam * x t ^ 2 ≤ a t + 2 * b t * x t) :
    Real.exp (lam * T) * |x T| ≤
      Real.sqrt (x 0 ^ 2 + sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * a s) '' Icc 0 T)) +
        2 * ∫ t in (0 : ℝ)..T, Real.exp (lam * t) * |b t| :=
  (gronwall_sq_sup_le hT hx_cont hx2_ac ha hb hineq).2.2.2 T (right_mem_Icc.2 hT)

/-- **AGS Lemma 4.1.8, (4.1.29)** for an absolutely continuous function `x` on `[0, T]`. -/
theorem gronwall_sq_le_of_ac {x a b : ℝ → ℝ} {lam T : ℝ} (hT : 0 ≤ T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv (fun s => x s ^ 2) t + 2 * lam * x t ^ 2 ≤ a t + 2 * b t * x t) :
    Real.exp (lam * T) * |x T| ≤
      Real.sqrt (x 0 ^ 2 + sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * a s) '' Icc 0 T)) +
        2 * ∫ t in (0 : ℝ)..T, Real.exp (lam * t) * |b t| := by
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have := hx.continuousOn; rwa [uIcc_of_le hT] at this
  have hx2_ac : AbsolutelyContinuousOnInterval (fun t => x t ^ 2) 0 T :=
    (hx.fun_mul hx).congr fun t _ => (sq (x t)).symm
  exact gronwall_sq_le hT hx_cont hx2_ac ha hb hineq

/-- **AGS Lemma 4.1.8, (4.1.29)** for `IsACp 1 x (Icc 0 T)`. -/
theorem gronwall_sq_le_of_isACp {x a b : ℝ → ℝ} {lam T : ℝ} (hT : 0 ≤ T)
    (hx : IsACp 1 x (Icc 0 T))
    (ha : IntervalIntegrable a volume 0 T) (hb : IntervalIntegrable b volume 0 T)
    (hineq : ∀ᵐ t, t ∈ Ioo 0 T → deriv (fun s => x s ^ 2) t + 2 * lam * x t ^ 2 ≤ a t + 2 * b t * x t) :
    Real.exp (lam * T) * |x T| ≤
      Real.sqrt (x 0 ^ 2 + sSup ((fun t : ℝ => ∫ s in (0 : ℝ)..t, Real.exp (2 * lam * s) * a s) '' Icc 0 T)) +
        2 * ∫ t in (0 : ℝ)..T, Real.exp (lam * t) * |b t| :=
  gronwall_sq_le_of_ac hT
    (hx.absolutelyContinuousOnInterval ordConnected_Icc le_rfl
      (left_mem_Icc.2 hT) (right_mem_Icc.2 hT))
    ha hb hineq

end GradientFlows
