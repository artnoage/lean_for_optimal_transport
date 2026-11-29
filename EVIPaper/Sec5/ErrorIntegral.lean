module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Section 5.4, scalar part: the error function and its time integral

Paper: `sec-compact.tex`, Lemma `cp:error` (`cp:eq-Er`, `cp:eq-telescope`, `cp:eq-sumD`,
`cp:eq-error`) and Example `cp:ex-error`.

This file is the scalar core of Lemma `cp:error`, **ported from**
`ErrorEstimate.lean` of an earlier development by codex and `IntegralErrorEstimate.lean` of an earlier development by codex
(statements unchanged, namespace changed).  It is about sequences of real numbers
`d, D : ℕ → ℝ` and contains no metric space; `Sec5/Scheme.lean` supplies the hypotheses
(`hSpeed`, `hDpos`, `hMismatch`) for an actual minimizing movement scheme from Lemma
`cp:euler`.

* `errorValue τ ℓ κ S d D n` is `Er_n` of `cp:eq-Er` (`S = |∂φ|(x₀)`, `d n = d_n`,
  `D n = D_n`).
* `errorFunction τ T ℓ κ S d D N` is the paper's `Er^{τ,κ}` on `[0,T)`, extended by zero
  outside `[0,T)`; `N` is the number of cells (`⌈T/τ⌉`).
* `mismatch_le`, `sum_mismatch_le`, `scaled_sum_mismatch_le`: `cp:eq-telescope` and
  `cp:eq-sumD` from the Euler inequality and the energy decrease.
* `paper_integral_error`: `cp:eq-error`; `weighted_integral_error_le`: the weighted form.
* New here: `errorFunction_eventually_eq` (the error function is constant to the right of
  every `t ∈ [0,T)`), `errorFunction_intervalIntegrable`, and the scalar part of Example
  `cp:ex-error` (`ex_error_scalar`).
-/

@[expose] public section

namespace EVIPaper.Sec5

open MeasureTheory Set
open scoped BigOperators

/-! ### Telescoping (from `ErrorEstimate.lean` of an earlier development by codex) -/


/-- Keep the energy decrease in the directional Euler estimate. -/
theorem mismatch_le (τ ell a b D f g : ℝ) (hτ : 0 < τ)
    (hEuler : D ≤ a ^ 2 + b ^ 2 + 2 * τ * (g - f) + ell * τ * b ^ 2)
    (hDecrease : (1 / τ - ell / 2) * b ^ 2 ≤ f - g) :
    D ≤ a ^ 2 - b ^ 2 + 2 * ell * τ * b ^ 2 := by
  have hd := mul_le_mul_of_nonneg_left hDecrease (show 0 ≤ 2 * τ by positivity)
  have hid : 2 * τ * ((1 / τ - ell / 2) * b ^ 2) = (2 - ell * τ) * b ^ 2 := by
    field_simp
  rw [hid] at hd
  linarith

/-- Summing the mismatch preserves the cancellation of consecutive squared increments. -/
theorem sum_mismatch_le (v D : ℕ → ℝ) (N : ℕ) (ell τ : ℝ)
    (hD : ∀ n ∈ Finset.range N,
      D n ≤ (v n) ^ 2 - (v (n + 1)) ^ 2 + 2 * ell * τ * (v (n + 1)) ^ 2) :
    ∑ n ∈ Finset.range N, D n ≤
      (v 0) ^ 2 - (v N) ^ 2 + 2 * ell * τ *
        ∑ n ∈ Finset.range N, (v (n + 1)) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        ((v n) ^ 2 - (v (n + 1)) ^ 2 + 2 * ell * τ * (v (n + 1)) ^ 2) :=
      Finset.sum_le_sum hD
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']

/-- The nonnegative terminal square can be discarded after, rather than before, summing. -/
theorem sum_mismatch_le_initial (v D : ℕ → ℝ) (N : ℕ) (ell τ : ℝ)
    (hD : ∀ n ∈ Finset.range N,
      D n ≤ (v n) ^ 2 - (v (n + 1)) ^ 2 + 2 * ell * τ * (v (n + 1)) ^ 2) :
    ∑ n ∈ Finset.range N, D n ≤
      (v 0) ^ 2 + 2 * ell * τ * ∑ n ∈ Finset.range N, (v (n + 1)) ^ 2 := by
  have h := sum_mismatch_le v D N ell τ hD
  nlinarith [sq_nonneg (v N)]

/-- A speed bound makes the accumulated mismatch divided by the step size tend to zero. -/
theorem scaled_sum_mismatch_le (v D : ℕ → ℝ) (N : ℕ) (ell τ M T : ℝ)
    (hτ : 0 < τ) (hell : 0 ≤ ell) (hTime : (N : ℝ) * τ ≤ T)
    (hInitial : (v 0) ^ 2 ≤ τ ^ 2 * M ^ 2)
    (hSpeed : ∀ n ∈ Finset.range N, (v (n + 1)) ^ 2 ≤ τ ^ 2 * M ^ 2)
    (hD : ∀ n ∈ Finset.range N,
      D n ≤ (v n) ^ 2 - (v (n + 1)) ^ 2 + 2 * ell * τ * (v (n + 1)) ^ 2) :
    (∑ n ∈ Finset.range N, D n) / τ ≤ τ * M ^ 2 * (1 + 2 * ell * T) := by
  have hSum : (∑ n ∈ Finset.range N, (v (n + 1)) ^ 2) ≤
      (N : ℝ) * (τ ^ 2 * M ^ 2) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range N, τ ^ 2 * M ^ 2 := Finset.sum_le_sum hSpeed
      _ = _ := by simp
  have h := sum_mismatch_le_initial v D N ell τ hD
  have hScaled := mul_le_mul_of_nonneg_left hSum
    (show 0 ≤ 2 * ell * τ by positivity)
  have hTimeScaled := mul_le_mul_of_nonneg_left hTime
    (show 0 ≤ 2 * ell * τ ^ 2 * M ^ 2 by positivity)
  apply (div_le_iff₀ hτ).2
  nlinarith

/-- The exponential weight in the counterexample is at least three fifths. -/
theorem counterexample_weight_lower (t : ℝ) (ht : t ≤ 1 / 10) :
    (3 / 5 : ℝ) ≤ Real.exp (-4 * t) := by
  have h := Real.add_one_le_exp (-4 * t)
  linarith

/-- Exact rational contradiction once the counterexample's time-integral lower bound is used. -/
theorem printed_bound_contradiction :
    (1 / 100 : ℝ) * (4 + (1 / 100) * 100) <
      (3 / 5) * (2 / 100 + 9 / 100) := by
  norm_num


/-! ### The time integral (from `IntegralErrorEstimate.lean` of an earlier development by codex) -/


/-- The time cell clipped at the final observation time. -/
def timeCell (τ T : ℝ) (n : ℕ) : Set ℝ :=
  Ico (min T ((n : ℝ) * τ)) (min T (((n + 1 : ℕ) : ℝ) * τ))

/-- The length of a clipped time cell. -/
def cellWidth (τ T : ℝ) (n : ℕ) : ℝ :=
  min T (((n + 1 : ℕ) : ℝ) * τ) - min T ((n : ℝ) * τ)

/-- The paper's error on time cell `n`, with the distinct initial-cell formula. -/
noncomputable def errorValue (τ ell κ S : ℝ) (d D : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then (1 + 2 * ell) * d 1 ^ 2 + (1 + (1 - ell * τ)⁻¹) * S ^ 2
  else (1 + 2 * ell + κ / τ) * d (n + 1) ^ 2 + D n / τ ^ 2

/-- The actual error on `[0,T)`, extended by zero outside that interval. -/
noncomputable def errorFunction (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ) : ℝ → ℝ :=
  fun t ↦ ∑ n ∈ Finset.range N,
    (timeCell τ T n).indicator (fun _ ↦ errorValue τ ell κ S d D n) t

theorem cellWidth_nonneg (τ T : ℝ) (n : ℕ) (hτ : 0 ≤ τ) :
    0 ≤ cellWidth τ T n := by
  unfold cellWidth
  apply sub_nonneg.mpr
  gcongr
  exact_mod_cast Nat.le_succ n

theorem cellWidth_le (τ T : ℝ) (n : ℕ) (hτ : 0 ≤ τ) :
    cellWidth τ T n ≤ τ := by
  unfold cellWidth
  have hn : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
  rw [hn]
  by_cases h : T ≤ (n : ℝ) * τ
  · rw [min_eq_left h, min_eq_left (by linarith)]
    simpa using hτ
  · rw [min_eq_right (le_of_not_ge h)]
    exact sub_le_iff_le_add.mpr (by simp [add_comm])

theorem sum_cellWidth (τ T : ℝ) (N : ℕ) (hT : 0 ≤ T) (hcover : T ≤ N * τ) :
    ∑ n ∈ Finset.range N, cellWidth τ T n = T := by
  unfold cellWidth
  rw [Finset.sum_range_sub (fun n : ℕ ↦ min T ((n : ℝ) * τ)) N]
  simp [min_eq_left hcover, min_eq_right hT]

theorem timeCell_subset (τ T : ℝ) (n : ℕ) (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    timeCell τ T n ⊆ Ico 0 T := by
  intro t ht
  exact ⟨le_trans (le_min hT (by positivity)) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩

theorem integrable_cell (τ T C : ℝ) (n : ℕ) :
    Integrable ((timeCell τ T n).indicator (fun _ ↦ C)) := by
  exact (integrableOn_const (by simp [timeCell])).integrable_indicator measurableSet_Ico

theorem integral_cell (τ T C : ℝ) (n : ℕ) (hτ : 0 ≤ τ) :
    ∫ t, (timeCell τ T n).indicator (fun _ ↦ C) t = cellWidth τ T n * C := by
  rw [integral_indicator_const _ (show MeasurableSet (timeCell τ T n) from measurableSet_Ico)]
  rw [show volume.real (timeCell τ T n) = cellWidth τ T n by
    simpa [timeCell, cellWidth] using Real.volume_real_Ico_of_le
      (show min T ((n : ℝ) * τ) ≤ min T (((n + 1 : ℕ) : ℝ) * τ) by
        exact sub_nonneg.mp (cellWidth_nonneg τ T n hτ))]
  rfl

theorem integral_errorFunction (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ)
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    ∫ t in Ico 0 T, errorFunction τ T ell κ S d D N t =
      ∑ n ∈ Finset.range N, cellWidth τ T n * errorValue τ ell κ S d D n := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold errorFunction
    rw [integral_finsetSum _ (fun n _ ↦ integrable_cell _ _ _ n)]
    apply Finset.sum_congr rfl
    intro n hn
    exact integral_cell _ _ _ n hτ
  · intro t ht
    apply Finset.sum_eq_zero
    intro n hn
    exact indicator_of_notMem (fun hc ↦ ht (timeCell_subset τ T n hτ hT hc)) _

theorem integrable_errorFunction (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ) :
    Integrable (errorFunction τ T ell κ S d D N) := by
  exact integrable_finsetSum _ (fun n _ ↦ integrable_cell τ T _ n)

theorem errorFunction_nonneg (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ)
    (hτ : 0 < τ) (hell : 0 ≤ ell) (hκ : 0 ≤ κ) (hsmall : ell * τ ≤ 1 / 2)
    (hDpos : ∀ n < N - 1, 0 ≤ D (n + 1)) (t : ℝ) :
    0 ≤ errorFunction τ T ell κ S d D N t := by
  have hdenom : 0 < 1 - ell * τ := by linarith
  apply Finset.sum_nonneg
  intro n hn
  apply indicator_nonneg
  intro x hx
  unfold errorValue
  split_ifs with hn0
  · positivity
  · have hnD : 0 ≤ D n := by
      have : n - 1 < N - 1 := by have := Finset.mem_range.mp hn; omega
      simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hDpos (n - 1) this
    positivity

/-- Every nonincreasing exponential weight bounded by one on positive times lowers
the integral of the nonnegative error. Integrability is derived from domination. -/
theorem weighted_integral_error_le (τ T ell κ S β : ℝ) (d D : ℕ → ℝ) (N : ℕ)
    (hτ : 0 < τ) (hell : 0 ≤ ell) (hκ : 0 ≤ κ) (hsmall : ell * τ ≤ 1 / 2)
    (hDpos : ∀ n < N - 1, 0 ≤ D (n + 1)) (hβ : β ≤ 0) :
    ∫ t in Ico 0 T, Real.exp (β * t) * errorFunction τ T ell κ S d D N t ≤
      ∫ t in Ico 0 T, errorFunction τ T ell κ S d D N t := by
  have hi := (integrable_errorFunction τ T ell κ S d D N).integrableOn
    (s := Ico 0 T)
  have hpos (t : ℝ) := errorFunction_nonneg τ T ell κ S d D N hτ hell hκ hsmall hDpos t
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      0 ≤ Real.exp (β * t) * errorFunction τ T ell κ S d D N t := by
    exact Filter.Eventually.of_forall (fun t ↦ mul_nonneg (Real.exp_pos _).le (hpos t))
  have hbound : ∀ᵐ t ∂volume.restrict (Ico 0 T),
      Real.exp (β * t) * errorFunction τ T ell κ S d D N t ≤
        errorFunction τ T ell κ S d D N t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have he : Real.exp (β * t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ ht.1)
    simpa using mul_le_mul_of_nonneg_right he (hpos t)
  have hc : Continuous (fun t : ℝ ↦ Real.exp (β * t)) := by fun_prop
  have hw : IntegrableOn (fun t ↦ Real.exp (β * t) * errorFunction τ T ell κ S d D N t)
      (Ico 0 T) :=
    hi.mono_nonneg (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) hnonneg hbound
  exact integral_mono_ae hw hi hbound

theorem intervalIntegral_eq_setIntegral (T : ℝ) (f : ℝ → ℝ) (hT : 0 ≤ T) :
    (∫ t in 0..T, f t) = ∫ t in Ico 0 T, f t := by
  rw [intervalIntegral.integral_of_le hT, integral_Ico_eq_integral_Ioc]

theorem initial_slope_factor_le (ell τ : ℝ) (hsmall : ell * τ ≤ 1 / 2) :
    1 + (1 - ell * τ)⁻¹ ≤ 3 := by
  have hpos : 0 < 1 - ell * τ := by linarith
  have hi : (1 - ell * τ)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hpos).2 (by linarith)
  linarith

/-- The complete time integral, with an arbitrary increment envelope `M`.
The final cell can be shorter than `τ`; its exact width is used in the integration. -/
theorem integral_error_le (τ T ell κ S M : ℝ) (d D : ℕ → ℝ) (K : ℕ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hT : 0 ≤ T) (hell : 0 ≤ ell) (hκ : 0 ≤ κ)
    (hsmall : ell * τ ≤ 1 / 2) (hstart : (K : ℝ) * τ ≤ T)
    (hcover : T ≤ (K + 1 : ℕ) * τ) (hS : S ^ 2 ≤ M ^ 2)
    (hSpeed : ∀ n ≤ K, d (n + 1) ^ 2 ≤ τ ^ 2 * M ^ 2)
    (hDpos : ∀ n ∈ Finset.range K, 0 ≤ D (n + 1))
    (hMismatch : ∀ n ∈ Finset.range K,
      D (n + 1) ≤ d (n + 1) ^ 2 - d (n + 2) ^ 2 +
        2 * ell * τ * d (n + 2) ^ 2) :
    ∫ t in Ico 0 T, errorFunction τ T ell κ S d D (K + 1) t ≤
      τ * M ^ 2 * (4 + T * (1 + 4 * ell + κ)) := by
  let A := (1 + 2 * ell + κ / τ) * (τ ^ 2 * M ^ 2)
  have hcoeff : 0 ≤ 1 + 2 * ell + κ / τ := by positivity
  have hbase : (1 + 2 * ell) * d 1 ^ 2 ≤ A := by
    calc
      _ ≤ (1 + 2 * ell + κ / τ) * d 1 ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (div_nonneg hκ hτ.le)) (sq_nonneg (d 1))
      _ ≤ A := mul_le_mul_of_nonneg_left (hSpeed 0 (Nat.zero_le K)) hcoeff
  have hzero : cellWidth τ T 0 * errorValue τ ell κ S d D 0 ≤
      cellWidth τ T 0 * A + 3 * τ * S ^ 2 := by
    have hf := mul_le_mul_of_nonneg_right (initial_slope_factor_le ell τ hsmall) (sq_nonneg S)
    have hb := mul_le_mul_of_nonneg_left (add_le_add hbase hf) (cellWidth_nonneg τ T 0 hτ.le)
    have hw := mul_le_mul_of_nonneg_right (cellWidth_le τ T 0 hτ.le)
      (show 0 ≤ 3 * S ^ 2 by positivity)
    simp only [errorValue, ite_true] at hb ⊢
    nlinarith
  have hn (n : ℕ) (hn : n ∈ Finset.range K) :
      cellWidth τ T (n + 1) * errorValue τ ell κ S d D (n + 1) ≤
        cellWidth τ T (n + 1) * A + D (n + 1) / τ := by
    have hs := mul_le_mul_of_nonneg_left (hSpeed (n + 1) (by simpa using Finset.mem_range.mp hn))
      hcoeff
    have hb := mul_le_mul_of_nonneg_left hs (cellWidth_nonneg τ T (n + 1) hτ.le)
    have hd : 0 ≤ D (n + 1) / τ ^ 2 := div_nonneg (hDpos n hn) (sq_nonneg τ)
    have hw := mul_le_mul_of_nonneg_right (cellWidth_le τ T (n + 1) hτ.le) hd
    have hid : τ * (D (n + 1) / τ ^ 2) = D (n + 1) / τ := by field_simp
    rw [hid] at hw
    simp only [errorValue, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    nlinarith
  have hsum := Finset.sum_le_sum hn
  have hDsum := scaled_sum_mismatch_le
    (fun n ↦ d (n + 1)) (fun n ↦ D (n + 1)) K ell τ M T hτ hell hstart
    (hSpeed 0 (Nat.zero_le K))
    (fun n hn ↦ hSpeed (n + 1) (by simpa using Finset.mem_range.mp hn))
    (by simpa [Nat.add_assoc] using hMismatch)
  have hwidth := sum_cellWidth τ T (K + 1) hT hcover
  rw [Finset.sum_range_succ'] at hwidth
  rw [integral_errorFunction _ _ _ _ _ _ _ _ hτ.le hT, Finset.sum_range_succ']
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div] at hsum
  have hcombined :
      (∑ n ∈ Finset.range K, cellWidth τ T (n + 1) *
        errorValue τ ell κ S d D (n + 1)) + cellWidth τ T 0 *
        errorValue τ ell κ S d D 0 ≤ T * A + 3 * τ * S ^ 2 +
          τ * M ^ 2 * (1 + 2 * ell * T) := by
    have hwA := congrArg (fun x : ℝ ↦ x * A) hwidth
    simp only [add_mul] at hwA
    linarith
  have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ 3 * τ by positivity)
  have hτsq : τ ^ 2 ≤ τ := by nlinarith
  have hregular := mul_le_mul_of_nonneg_right hτsq
    (show 0 ≤ T * (1 + 2 * ell) * M ^ 2 by positivity)
  have hA : T * A = T * ((1 + 2 * ell) * τ ^ 2 + κ * τ) * M ^ 2 := by
    dsimp [A]
    field_simp
  rw [hA] at hcombined
  nlinarith

theorem errorFunction_eq_on_cell (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N n : ℕ)
    (hτ : 0 < τ) (hn : n < N) (t : ℝ)
    (ht0 : (n : ℝ) * τ ≤ t) (ht1 : t < (n + 1 : ℕ) * τ) (htT : t < T) :
    errorFunction τ T ell κ S d D N t = errorValue τ ell κ S d D n := by
  have hcell : t ∈ timeCell τ T n :=
    ⟨le_trans (min_le_right _ _) ht0, lt_min htT ht1⟩
  unfold errorFunction
  rw [Finset.sum_eq_single n]
  · exact indicator_of_mem hcell _
  · intro j hj hjn
    apply indicator_of_notMem
    intro hjcell
    have htj : (j : ℝ) * τ ≤ t := by
      have : min T ((j : ℝ) * τ) ≤ t := hjcell.1
      rcases le_total T ((j : ℝ) * τ) with h | h
      · rw [min_eq_left h] at this
        linarith
      · simpa [min_eq_right h] using this
    have htj1 : t < (j + 1 : ℕ) * τ := lt_of_lt_of_le hjcell.2 (min_le_right _ _)
    have hnj : n = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hij : (n + 1 : ℕ) ≤ j := h
        have hm := mul_le_mul_of_nonneg_right (show ((n + 1 : ℕ) : ℝ) ≤ j by exact_mod_cast hij) hτ.le
        linarith
      · have hij : (j + 1 : ℕ) ≤ n := h
        have hm := mul_le_mul_of_nonneg_right (show ((j + 1 : ℕ) : ℝ) ≤ n by exact_mod_cast hij) hτ.le
        linarith
    exact hjn hnj.symm
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hn))

/-- The manuscript's full exponential bound with exactly `ceil (T / τ)` time cells.
Only the numerical increment and mismatch statements are hypotheses. -/
theorem paper_integral_error (τ T ell κ S : ℝ) (d D : ℕ → ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hT : 0 < T) (hell : 0 ≤ ell) (hκ : 0 ≤ κ)
    (hS : 0 ≤ S) (hsmall : ell * τ ≤ 1 / 2)
    (hd : ∀ n < ⌈T / τ⌉₊, 0 ≤ d (n + 1))
    (hSpeed : ∀ n < ⌈T / τ⌉₊,
      d (n + 1) ≤ τ * Real.exp (2 * ell * ((n + 1 : ℕ) * τ)) * S)
    (hDpos : ∀ n < ⌈T / τ⌉₊ - 1, 0 ≤ D (n + 1))
    (hMismatch : ∀ n < ⌈T / τ⌉₊ - 1,
      D (n + 1) ≤ d (n + 1) ^ 2 - d (n + 2) ^ 2 +
        2 * ell * τ * d (n + 2) ^ 2) :
    ∫ t in Ico 0 T, errorFunction τ T ell κ S d D ⌈T / τ⌉₊ t ≤
      τ * Real.exp (4 * ell * (T + 1)) * S ^ 2 * (4 + T * (1 + 4 * ell + κ)) := by
  let N := ⌈T / τ⌉₊
  let K := N - 1
  have hNpos : 0 < N := Nat.ceil_pos.mpr (div_pos hT hτ)
  have hKN : K + 1 = N := Nat.sub_add_cancel hNpos
  have hstart : (K : ℝ) * τ ≤ T := by
    have hk : K < ⌈T / τ⌉₊ := by dsimp [K]; omega
    exact (lt_div_iff₀ hτ).mp (Nat.lt_ceil.mp hk) |>.le
  have hcover : T ≤ (K + 1 : ℕ) * τ := by
    rw [hKN]
    exact (div_le_iff₀ hτ).mp (Nat.le_ceil (T / τ))
  have hNtime : (N : ℝ) * τ ≤ T + 1 := by
    have hn := Nat.ceil_lt_add_one (show 0 ≤ T / τ by positivity)
    have hm := mul_lt_mul_of_pos_right hn hτ
    have hid : (T / τ + 1) * τ = T + τ := by field_simp
    rw [hid] at hm
    exact le_trans hm.le (by linarith)
  let M := Real.exp (2 * ell * (T + 1)) * S
  have hM : 0 ≤ M := by positivity
  have hSM : S ≤ M := by
    have he : 1 ≤ Real.exp (2 * ell * (T + 1)) := Real.one_le_exp (by positivity)
    simpa [M] using mul_le_mul_of_nonneg_right he hS
  have hMsq : M ^ 2 = Real.exp (4 * ell * (T + 1)) * S ^ 2 := by
    have he : Real.exp (2 * ell * (T + 1)) ^ 2 = Real.exp (4 * ell * (T + 1)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    dsimp [M]
    rw [mul_pow, he]
  have hs (n : ℕ) (hn : n ≤ K) : d (n + 1) ^ 2 ≤ τ ^ 2 * M ^ 2 := by
    have hnN : n < N := by omega
    have htime : (n + 1 : ℕ) * τ ≤ T + 1 := by
      have hnn : (n + 1 : ℕ) ≤ N := hnN
      exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnn) hτ.le) hNtime
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (show 0 ≤ 2 * ell by positivity))
    have hp : d (n + 1) ≤ τ * M := by
      calc
        _ ≤ τ * Real.exp (2 * ell * ((n + 1 : ℕ) * τ)) * S := hSpeed n hnN
        _ ≤ τ * M := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hτ.le hS)]
    nlinarith [mul_self_le_mul_self (hd n hnN) hp]
  have h := integral_error_le τ T ell κ S M d D K hτ hτ1 hT.le hell hκ hsmall
    hstart hcover (by nlinarith [mul_self_le_mul_self hS hSM]) hs
    (fun n hn ↦ hDpos n (Finset.mem_range.mp hn))
    (fun n hn ↦ hMismatch n (Finset.mem_range.mp hn))
  rw [hKN, hMsq] at h
  simpa [N, mul_assoc] using h

/-- The complete scalar-to-integral statement of the corrected lemma, including
the ordinary and weighted time integrals. The scalar directional Euler inequality,
strengthened energy decrease, and increment estimate are explicit hypotheses;
no geometric realization of these sequences is assumed or asserted in Lean. -/
theorem paper_error_estimate_of_euler (τ T ell κ S : ℝ) (d D φ : ℕ → ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hT : 0 < T) (hell : 0 ≤ ell) (hκ : 0 ≤ κ)
    (hS : 0 ≤ S) (hsmall : ell * τ ≤ 1 / 2)
    (hd : ∀ n < ⌈T / τ⌉₊, 0 ≤ d (n + 1))
    (hSpeed : ∀ n < ⌈T / τ⌉₊,
      d (n + 1) ≤ τ * Real.exp (2 * ell * ((n + 1 : ℕ) * τ)) * S)
    (hDpos : ∀ n < ⌈T / τ⌉₊ - 1, 0 ≤ D (n + 1))
    (hEuler : ∀ n < ⌈T / τ⌉₊ - 1,
      D (n + 1) ≤ d (n + 1) ^ 2 + d (n + 2) ^ 2 +
        2 * τ * (φ (n + 2) - φ (n + 1)) + ell * τ * d (n + 2) ^ 2)
    (hDecrease : ∀ n < ⌈T / τ⌉₊ - 1,
      (1 / τ - ell / 2) * d (n + 2) ^ 2 ≤ φ (n + 1) - φ (n + 2)) :
    (∀ n < ⌈T / τ⌉₊ - 1,
      D (n + 1) ≤ d (n + 1) ^ 2 - d (n + 2) ^ 2 +
        2 * ell * τ * d (n + 2) ^ 2) ∧
    (∫ t in 0..T, errorFunction τ T ell κ S d D ⌈T / τ⌉₊ t) ≤
      τ * Real.exp (4 * ell * (T + 1)) * S ^ 2 * (4 + T * (1 + 4 * ell + κ)) ∧
    (∫ t in 0..T, Real.exp (-4 * (ell + 1) * t) *
      errorFunction τ T ell κ S d D ⌈T / τ⌉₊ t) ≤
      τ * Real.exp (4 * ell * (T + 1)) * S ^ 2 * (4 + T * (1 + 4 * ell + κ)) := by
  have hMismatch (n : ℕ) (hn : n < ⌈T / τ⌉₊ - 1) :
      D (n + 1) ≤ d (n + 1) ^ 2 - d (n + 2) ^ 2 +
        2 * ell * τ * d (n + 2) ^ 2 :=
    mismatch_le τ ell (d (n + 1)) (d (n + 2)) (D (n + 1))
      (φ (n + 1)) (φ (n + 2)) hτ (hEuler n hn) (hDecrease n hn)
  have h := paper_integral_error τ T ell κ S d D hτ hτ1 hT hell hκ hS hsmall
    hd hSpeed hDpos hMismatch
  have hw := weighted_integral_error_le τ T ell κ S (-4 * (ell + 1)) d D
    ⌈T / τ⌉₊ hτ hell hκ hsmall hDpos (by linarith)
  exact ⟨hMismatch,
    (intervalIntegral_eq_setIntegral T _ hT.le).trans_le h,
    (intervalIntegral_eq_setIntegral T _ hT.le).trans_le (hw.trans h)⟩


/-! ### Additions for the metric part -/

/-- Every `t ∈ [0,T)` lies in a cell `[nτ,(n+1)τ)` with `n < ⌈T/τ⌉`. -/
theorem exists_cell_index {τ T t : ℝ} (hτ : 0 < τ) (ht0 : 0 ≤ t) (htT : t < T) :
    ∃ n : ℕ, n < ⌈T / τ⌉₊ ∧ (n : ℝ) * τ ≤ t ∧ t < ((n + 1 : ℕ) : ℝ) * τ := by
  have h0 : 0 ≤ t / τ := div_nonneg ht0 hτ.le
  refine ⟨⌊t / τ⌋₊, ?_, ?_, ?_⟩
  · have h1 : ((⌊t / τ⌋₊ : ℕ) : ℝ) ≤ t / τ := Nat.floor_le h0
    have h2 : t / τ < T / τ := div_lt_div_of_pos_right htT hτ
    have h3 : T / τ ≤ (⌈T / τ⌉₊ : ℝ) := Nat.le_ceil _
    exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  · have h1 : ((⌊t / τ⌋₊ : ℕ) : ℝ) ≤ t / τ := Nat.floor_le h0
    exact (le_div_iff₀ hτ).1 h1
  · have h1 : t / τ < (⌊t / τ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 := (div_lt_iff₀ hτ).1 h1
    push_cast
    exact h2

/-- The error function is constant on `[t, t+δ)` for some `δ > 0`, for every `t ∈ [0,T)`:
it is right-continuous. -/
theorem errorFunction_eventually_eq (τ T ell κ S : ℝ) (d D : ℕ → ℝ) {t : ℝ} (hτ : 0 < τ)
    (ht0 : 0 ≤ t) (htT : t < T) :
    ∀ᶠ z in nhdsWithin t (Ici t), errorFunction τ T ell κ S d D ⌈T / τ⌉₊ z
      = errorFunction τ T ell κ S d D ⌈T / τ⌉₊ t := by
  obtain ⟨n, hn, h1, h2⟩ := exists_cell_index hτ ht0 htT
  have hmem : Ico t (min T (((n + 1 : ℕ) : ℝ) * τ)) ∈ nhdsWithin t (Ici t) :=
    Ico_mem_nhdsGE (lt_min htT h2)
  filter_upwards [hmem] with z hz
  rw [errorFunction_eq_on_cell τ T ell κ S d D _ n hτ hn z (h1.trans hz.1)
      (lt_of_lt_of_le hz.2 (min_le_right _ _)) (lt_of_lt_of_le hz.2 (min_le_left _ _)),
    errorFunction_eq_on_cell τ T ell κ S d D _ n hτ hn t h1 h2 htT]

theorem errorFunction_intervalIntegrable (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (errorFunction τ T ell κ S d D N) volume a b :=
  (integrable_errorFunction τ T ell κ S d D N).intervalIntegrable

/-! ### Example `cp:ex-error`, scalar part -/

/-- **Example `cp:ex-error`, scalar part.**  With `τ = 1/100`, `T = 1/10`, `κ = 100`,
`ℓ = 0`, slope `1`, step lengths `d_n = τ` and mismatches `D_n = 0` (the values of the scheme
`x_n = nτ` for `φ(x) = -x` on `[0,1]`), the weighted integral of the error function is at
least `33/500`, which exceeds the bound `τ(4 + τκ)|∂φ|²(x₀) = 1/20` claimed in
\cite[Lemma 5.17]{LaM22}. -/
theorem ex_error_scalar :
    (33 / 500 : ℝ) ≤ ∫ t in Ico (0 : ℝ) (1 / 10), Real.exp (-4 * t) *
        errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100) (fun _ => 0)
          ⌈(1 / 10 : ℝ) / (1 / 100)⌉₊ t ∧
      (1 / 100 : ℝ) * (4 + 1 / 100 * 100) * 1 ^ 2 < 33 / 500 := by
  refine ⟨?_, by norm_num⟩
  have hN : ⌈(1 / 10 : ℝ) / (1 / 100)⌉₊ = 10 := by
    have : (1 / 10 : ℝ) / (1 / 100) = ((10 : ℕ) : ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  rw [hN]
  have hpos : ∀ t : ℝ, 0 ≤ errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100)
      (fun _ => 0) 10 t :=
    fun t => errorFunction_nonneg _ _ _ _ _ _ _ _ (by norm_num) le_rfl (by norm_num)
      (by norm_num) (fun _ _ => le_rfl) t
  have hi := (integrable_errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100)
    (fun _ => 0) 10).integrableOn (s := Ico (0 : ℝ) (1 / 10))
  have hc : Continuous (fun t : ℝ => Real.exp (-4 * t)) := by fun_prop
  have hbound : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) (1 / 10)),
      Real.exp (-4 * t) * errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100)
        (fun _ => 0) 10 t ≤
      errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100) (fun _ => 0) 10 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have he : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    simpa using mul_le_mul_of_nonneg_right he (hpos t)
  have hnonneg : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) (1 / 10)),
      0 ≤ Real.exp (-4 * t) * errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100)
        (fun _ => 0) 10 t :=
    Filter.Eventually.of_forall (fun t => mul_nonneg (Real.exp_pos _).le (hpos t))
  have hw : IntegrableOn (fun t => Real.exp (-4 * t) *
      errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100) (fun _ => 0) 10 t)
      (Ico (0 : ℝ) (1 / 10)) :=
    hi.mono_nonneg (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) hnonneg hbound
  have hlow : ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) (1 / 10)),
      3 / 5 * errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100) (fun _ => 0) 10 t
        ≤ Real.exp (-4 * t) * errorFunction (1 / 100) (1 / 10) 0 100 1 (fun _ => 1 / 100)
          (fun _ => 0) 10 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact mul_le_mul_of_nonneg_right (counterexample_weight_lower t ht.2.le) (hpos t)
  have hmono := integral_mono_ae (hi.const_mul (3 / 5)) hw hlow
  rw [integral_const_mul, integral_errorFunction _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
    at hmono
  refine le_trans ?_ hmono
  have hsum : (11 / 100 : ℝ) ≤ ∑ n ∈ Finset.range 10, cellWidth (1 / 100) (1 / 10) n *
      errorValue (1 / 100) 0 100 1 (fun _ => 1 / 100) (fun _ => 0) n := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cellWidth, errorValue]
    norm_num
  linarith

/-! ### Step functions on the time cells -/

/-- The step function with value `c n` on the `n`-th clipped time cell, `n < N`, and zero
outside `[0,T)`.  The error function is the case `c = errorValue …`. -/
noncomputable def cellStep (τ T : ℝ) (c : ℕ → ℝ) (N : ℕ) : ℝ → ℝ :=
  fun t ↦ ∑ n ∈ Finset.range N, (timeCell τ T n).indicator (fun _ ↦ c n) t

theorem errorFunction_eq_cellStep (τ T ell κ S : ℝ) (d D : ℕ → ℝ) (N : ℕ) :
    errorFunction τ T ell κ S d D N = cellStep τ T (errorValue τ ell κ S d D) N := rfl

theorem integrable_cellStep (τ T : ℝ) (c : ℕ → ℝ) (N : ℕ) : Integrable (cellStep τ T c N) :=
  integrable_finsetSum _ (fun n _ ↦ integrable_cell τ T _ n)

theorem cellStep_eq_on_cell (τ T : ℝ) (c : ℕ → ℝ) (N n : ℕ) (hτ : 0 < τ) (hn : n < N) (t : ℝ)
    (ht0 : (n : ℝ) * τ ≤ t) (ht1 : t < (n + 1 : ℕ) * τ) (htT : t < T) :
    cellStep τ T c N t = c n := by
  have hcell : t ∈ timeCell τ T n :=
    ⟨le_trans (min_le_right _ _) ht0, lt_min htT ht1⟩
  unfold cellStep
  rw [Finset.sum_eq_single n]
  · exact indicator_of_mem hcell _
  · intro j hj hjn
    apply indicator_of_notMem
    intro hjcell
    have htj : (j : ℝ) * τ ≤ t := by
      have : min T ((j : ℝ) * τ) ≤ t := hjcell.1
      rcases le_total T ((j : ℝ) * τ) with h | h
      · rw [min_eq_left h] at this
        linarith
      · simpa [min_eq_right h] using this
    have htj1 : t < (j + 1 : ℕ) * τ := lt_of_lt_of_le hjcell.2 (min_le_right _ _)
    have hnj : n = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hij : (n + 1 : ℕ) ≤ j := h
        have hm := mul_le_mul_of_nonneg_right
          (show ((n + 1 : ℕ) : ℝ) ≤ j by exact_mod_cast hij) hτ.le
        linarith
      · have hij : (j + 1 : ℕ) ≤ n := h
        have hm := mul_le_mul_of_nonneg_right
          (show ((j + 1 : ℕ) : ℝ) ≤ n by exact_mod_cast hij) hτ.le
        linarith
    exact hjn hnj.symm
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hn))

/-- A step function on the cells is right-continuous at every `t ∈ [0,T)`. -/
theorem cellStep_continuousWithinAt (τ T : ℝ) (c : ℕ → ℝ) {t : ℝ} (hτ : 0 < τ) (ht0 : 0 ≤ t)
    (htT : t < T) : ContinuousWithinAt (cellStep τ T c ⌈T / τ⌉₊) (Ioi t) t := by
  obtain ⟨n, hn, h1, h2⟩ := exists_cell_index hτ ht0 htT
  have hmem : Ico t (min T (((n + 1 : ℕ) : ℝ) * τ)) ∈ nhdsWithin t (Ici t) :=
    Ico_mem_nhdsGE (lt_min htT h2)
  have hev : ∀ᶠ z in nhdsWithin t (Ici t), cellStep τ T c ⌈T / τ⌉₊ t
      = cellStep τ T c ⌈T / τ⌉₊ z := by
    filter_upwards [hmem] with z hz
    rw [cellStep_eq_on_cell τ T c _ n hτ hn z (h1.trans hz.1)
        (lt_of_lt_of_le hz.2 (min_le_right _ _)) (lt_of_lt_of_le hz.2 (min_le_left _ _)),
      cellStep_eq_on_cell τ T c _ n hτ hn t h1 h2 htT]
  have hc : ContinuousWithinAt (cellStep τ T c ⌈T / τ⌉₊) (Ici t) t :=
    Filter.Tendsto.congr' hev tendsto_const_nhds
  exact hc.mono Ioi_subset_Ici_self

/-- The error function is right-continuous at every `t ∈ [0,T)`. -/
theorem errorFunction_continuousWithinAt (τ T ell κ S : ℝ) (d D : ℕ → ℝ) {t : ℝ} (hτ : 0 < τ)
    (ht0 : 0 ≤ t) (htT : t < T) :
    ContinuousWithinAt (errorFunction τ T ell κ S d D ⌈T / τ⌉₊) (Ioi t) t :=
  cellStep_continuousWithinAt τ T _ hτ ht0 htT

/-- `T ≤ ⌈T/τ⌉ τ`. -/
theorem le_ceil_mul {τ T : ℝ} (hτ : 0 < τ) : T ≤ (⌈T / τ⌉₊ : ℝ) * τ :=
  (div_le_iff₀ hτ).1 (Nat.le_ceil (T / τ))

/-- `⌈T/τ⌉ τ ≤ T + 1` for `0 < τ ≤ 1`, `T ≥ 0`. -/
theorem ceil_mul_le {τ T : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hT : 0 ≤ T) :
    (⌈T / τ⌉₊ : ℝ) * τ ≤ T + 1 := by
  have hn := Nat.ceil_lt_add_one (show 0 ≤ T / τ by positivity)
  have hm := mul_lt_mul_of_pos_right hn hτ
  have hid : (T / τ + 1) * τ = T + τ := by field_simp
  rw [hid] at hm
  linarith

/-- Every `t ∈ [0,T]` lies in a closed cell `[nτ,(n+1)τ]` with `n < ⌈T/τ⌉`. -/
theorem exists_cell_index_closed {τ T t : ℝ} (hτ : 0 < τ) (hT : 0 < T) (ht0 : 0 ≤ t)
    (htT : t ≤ T) :
    ∃ n : ℕ, n < ⌈T / τ⌉₊ ∧ (n : ℝ) * τ ≤ t ∧ t ≤ ((n : ℝ) + 1) * τ := by
  rcases lt_or_eq_of_le htT with hlt | heq
  · obtain ⟨n, hn, h1, h2⟩ := exists_cell_index hτ ht0 hlt
    push_cast at h2
    exact ⟨n, hn, h1, h2.le⟩
  · have hNpos : 0 < ⌈T / τ⌉₊ := Nat.ceil_pos.2 (div_pos hT hτ)
    have hlt : ⌈T / τ⌉₊ - 1 < ⌈T / τ⌉₊ := Nat.sub_lt hNpos one_pos
    have hcast : ((⌈T / τ⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈T / τ⌉₊ : ℝ) := by
      have : ⌈T / τ⌉₊ - 1 + 1 = ⌈T / τ⌉₊ := Nat.sub_add_cancel hNpos
      exact_mod_cast this
    refine ⟨⌈T / τ⌉₊ - 1, hlt, ?_, ?_⟩
    · have h1 : ((⌈T / τ⌉₊ - 1 : ℕ) : ℝ) < T / τ := Nat.lt_ceil.1 hlt
      have h2 := (lt_div_iff₀ hτ).1 h1
      rw [heq]
      exact h2.le
    · rw [hcast, heq]
      exact le_ceil_mul hτ

end EVIPaper.Sec5
