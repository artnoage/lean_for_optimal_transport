module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Consequences
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.Slopes

/-!
# Section 4.6: shifted powers (`ex:shifted`, `ex:counter`)

Paper: `sec-examples.tex`, Theorem `ex:shifted` (a), (b), (c), `ex:eq-shiftF`,
Proposition `ex:counter` (`ex:eq-counter`).

The density is `shifted q c = 1 - (1+c)^q` with derivatives `shifted1`, `shifted2`.
Scalar lemmas are ported from `MatrixCriterion.lean` of an earlier development by codex, `ImprovedPowers.lean`,
`SharpOneDimensional.lean`, `Counterexample.lean`, `RegularizedEnergy.lean` and restated on
`Rq`, `Aq`, `Qq`, `Fq`; the conclusions are the Sec2 `LMSCondition`, obtained through
`ex_reduced_sufficient`, and the failure statements through `ex_reduced_iff`.

* `Rq_shifted`, `Aq_shifted` — closed forms `shR`, `shA` of `R` and `A`.
* Step 1: `shR_pos` (`R > 0`), `shA_gt_mul_shR` (`A > qR`).
  Step 2: `shR_le_half` (`R ≤ (q/2) u (1 - z)`, `z = (1+u)^{q-1}`).
  Step 3: **`ex_eq_shiftF`** (`F_{-2qθ} ≥ R² [4θd(q-a) + 4q - d]` for `q ≥ a`, `θ ≥ 1`).
* **`ex_shifted_a`** (constant `-2L_*`, all `d`, `q > (d-1)/d`), **`ex_shifted_b`**
  (constant `-2q` for `q ≥ q_d`), **`ex_shifted_c`** (`d = 1`, all `q ∈ (0,1)`, by the direct
  determinant argument of `SharpOneDimensional.lean`, not through `ex:bernstein`).
* `qd`, `qd_values`, `one_le_qd`, `Lstar_eq_iff` — the statements about `q_d`.
* `isEnergyDensity_shifted`, `slopeZero_shifted` (`e₀ = -q`), `slopeInf_shifted`
  (`E'_∞ = 0`); `ex_shifted_consequences` and its three instances.
* **`ex_counter_formula`** (`ex:eq-counter`), `ex_counter_neg`, **`ex_counter`**: for `d = 3`
  there is `ε > 0` such that `E_q` does not satisfy the LMS condition with constant `-2q`
  for `q ∈ [2/3, 2/3 + ε)`.
* **`ex_rem_shifted_a`** (Remark `ex:rem-shifted`(a)): for `0 < q < (d-1)/d` the LMS
  condition fails for every constant.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology
open EVIPaper.Sec2

/-- The shifted power `E_q(c) = 1 - (1+c)^q`. -/
noncomputable def shifted (q c : ℝ) : ℝ := 1 - (1 + c) ^ q

/-- `E_q'(c) = -q (1+c)^{q-1}`. -/
noncomputable def shifted1 (q c : ℝ) : ℝ := -q * (1 + c) ^ (q - 1)

/-- `E_q''(c) = q(1-q) (1+c)^{q-2}`. -/
noncomputable def shifted2 (q c : ℝ) : ℝ := q * (1 - q) * (1 + c) ^ (q - 2)

theorem hasDerivAt_shifted (q c : ℝ) (hc : -1 < c) :
    HasDerivAt (shifted q) (shifted1 q c) c := by
  have hbase := (hasDerivAt_id c).const_add 1
  have hp := hbase.rpow_const (p := q) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  convert! hp.const_sub 1 using 1
  simp [shifted1]

theorem hasDerivAt_shifted1 (q c : ℝ) (hc : -1 < c) :
    HasDerivAt (shifted1 q) (shifted2 q c) c := by
  have hbase := (hasDerivAt_id c).const_add 1
  have hp := hbase.rpow_const (p := q - 1) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  convert! hp.const_mul (-q) using 1
  simp only [shifted2, id_eq, show q - 1 - 1 = q - 2 by ring]
  ring

/-! ### Closed forms of `R`, `A` and the auxiliary functions of the proof -/

/-- `R = w^q - 1 - q u w^{q-1}`, `w = 1 + u`. -/
noncomputable def shR (q c : ℝ) : ℝ := (1 + c) ^ q - 1 - q * c * (1 + c) ^ (q - 1)

/-- `A = q(1-q) u² w^{q-2}`. -/
noncomputable def shA (q c : ℝ) : ℝ := q * (1 - q) * c ^ 2 * (1 + c) ^ (q - 2)

/-- `z = w^{q-1}`. -/
noncomputable def shZ (q c : ℝ) : ℝ := (1 + c) ^ (q - 1)

/-- `ζ = 1 - w^{q-1} - (1-q) u w^{q-2}` (Step 2). -/
noncomputable def zeta (q c : ℝ) : ℝ := 1 - shZ q c - (1 - q) * c * (1 + c) ^ (q - 2)

/-- `ψ = (q/2) x - R`, `x = u(1 - z)` (Step 2). -/
noncomputable def shGap (q c : ℝ) : ℝ := q / 2 * c * (1 - shZ q c) - shR q c

theorem Rq_shifted (q c : ℝ) : Rq (shifted q) (shifted1 q) c = shR q c := by
  simp only [Rq, shifted, shifted1, shR]
  ring

theorem Aq_shifted (q c : ℝ) : Aq (shifted2 q) c = shA q c := by
  simp only [Aq, shifted2, shA]
  ring

theorem shifted_power_relations (q c : ℝ) (hc : -1 < c) :
    (1 + c) ^ (q - 1) = (1 + c) ^ (q - 2) * (1 + c) ∧
    (1 + c) ^ q = (1 + c) ^ (q - 2) * (1 + c) ^ 2 := by
  have hx : 0 < 1 + c := by linarith
  constructor
  · calc
      (1 + c) ^ (q - 1) = (1 + c) ^ ((q - 2) + 1) := by congr 1; ring
      _ = (1 + c) ^ (q - 2) * (1 + c) := by
        rw [Real.rpow_add hx, Real.rpow_one]
  · calc
      (1 + c) ^ q = (1 + c) ^ ((q - 2) + 2) := by congr 1; ring
      _ = (1 + c) ^ (q - 2) * (1 + c) ^ 2 := by
        rw [Real.rpow_add hx, Real.rpow_two]

/-- `0 < z ≤ 1`. -/
theorem shZ_bounds {q c : ℝ} (hq1 : q ≤ 1) (hc : 0 ≤ c) : 0 < shZ q c ∧ shZ q c ≤ 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

/-- **Step 1**: `R > 0` for `u > 0`. -/
theorem shR_pos {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) : 0 < shR q c := by
  have hx : 0 < 1 + c := by linarith
  have hz : 0 < (1 + c) ^ (q - 1) := Real.rpow_pos_of_pos hx _
  have hbern := rpow_one_add_lt_one_add_mul_self
    (s := c) (by linarith) hc.ne' (p := 1 - q) (by linarith) (by linarith)
  have hprod : (1 + c) ^ (1 - q) * (1 + c) ^ (q - 1) = 1 := by
    rw [← Real.rpow_add hx]
    have he : (1 - q) + (q - 1) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hpow : (1 + c) ^ q = (1 + c) ^ (q - 1) * (1 + c) := by
    calc
      (1 + c) ^ q = (1 + c) ^ ((q - 1) + 1) := by congr 1; ring
      _ = (1 + c) ^ (q - 1) * (1 + c) := by
        rw [Real.rpow_add hx, Real.rpow_one]
  have hm := mul_lt_mul_of_pos_right hbern hz
  rw [hprod] at hm
  unfold shR
  rw [hpow]
  nlinarith

theorem zeta_eq_bernoulli_gap (q c : ℝ) (hc : -1 < c) :
    zeta q c = 1 - (1 + (2 - q) * c) * (1 + c) ^ (q - 2) := by
  unfold zeta shZ
  rw [(shifted_power_relations q c hc).1]
  ring

/-- `ζ ≥ 0` (Bernoulli's inequality). -/
theorem zeta_nonneg {q c : ℝ} (hq : q ≤ 1) (hc : 0 ≤ c) : 0 ≤ zeta q c := by
  have hx : 0 < 1 + c := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add
    (s := c) (by linarith) (p := 2 - q) (by linarith)
  have hw := (Real.rpow_pos_of_pos hx (q - 2)).le
  have hprod : (1 + c) ^ (2 - q) * (1 + c) ^ (q - 2) = 1 := by
    rw [← Real.rpow_add hx]
    have he : (2 - q) + (q - 2) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hm := mul_le_mul_of_nonneg_right hbern hw
  rw [hprod] at hm
  rw [zeta_eq_bernoulli_gap q c (by linarith)]
  linarith

/-- `ζ > 0` for `u > 0`, `q < 1`. -/
theorem zeta_pos {q c : ℝ} (hq : q < 1) (hc : 0 < c) : 0 < zeta q c := by
  have hx : 0 < 1 + c := by linarith
  have hbern := one_add_mul_self_lt_rpow_one_add
    (s := c) (by linarith) hc.ne' (p := 2 - q) (by linarith)
  have hw := Real.rpow_pos_of_pos hx (q - 2)
  have hprod : (1 + c) ^ (2 - q) * (1 + c) ^ (q - 2) = 1 := by
    rw [← Real.rpow_add hx]
    have he : (2 - q) + (q - 2) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hm := mul_lt_mul_of_pos_right hbern hw
  rw [hprod] at hm
  rw [zeta_eq_bernoulli_gap q c (by linarith)]
  linarith

/-- `A - qR = q ζ`. -/
theorem shA_sub_mul_shR (q c : ℝ) (hc : -1 < c) : shA q c - q * shR q c = q * zeta q c := by
  obtain ⟨hp1, hp2⟩ := shifted_power_relations q c hc
  unfold shA shR zeta shZ
  rw [hp1, hp2]
  ring

/-- **Step 1** with `κ = q`: `A > qR` for `u > 0`. -/
theorem shA_gt_mul_shR {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) :
    q * shR q c < shA q c := by
  have h := mul_pos hq0 (zeta_pos hq1 hc)
  rw [← shA_sub_mul_shR q c (by linarith)] at h
  linarith

theorem hasDerivAt_shGap (q c : ℝ) (hc : -1 < c) :
    HasDerivAt (shGap q) (q / 2 * zeta q c) c := by
  have hbase := (hasDerivAt_id c).const_add 1
  have hz := hbase.rpow_const (p := q - 1) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  have hp := ((hasDerivAt_id c).const_mul (q / 2)).mul (hz.const_add 1)
  have he := (hasDerivAt_shifted q c hc).add hp
  convert! he using 1
  · ext x
    simp [shGap, shR, shZ, shifted]
    ring
  · simp [zeta, shZ, shifted1, show q - 1 - 1 = q - 2 by ring]
    ring

theorem monotoneOn_shGap {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : MonotoneOn (shGap q) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro c hc
    have hc0 : 0 ≤ c := hc
    exact (hasDerivAt_shGap q c (by linarith)).continuousAt.continuousWithinAt
  · intro c hc
    have hc0 : 0 ≤ c := interior_subset hc
    exact (hasDerivAt_shGap q c (by linarith)).differentiableAt.differentiableWithinAt
  · intro c hc
    have hc0 : 0 ≤ c := interior_subset hc
    rw [(hasDerivAt_shGap q c (by linarith)).deriv]
    exact mul_nonneg (by positivity) (zeta_nonneg hq1 hc0)

/-- **Step 2**: `R ≤ (q/2) u (1 - z)`. -/
theorem shR_le_half {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    shR q c ≤ q / 2 * c * (1 - shZ q c) := by
  have h := monotoneOn_shGap hq0 hq1 (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) hc hc
  have hzero : shGap q 0 = 0 := by simp [shGap, shR, shZ]
  rw [hzero] at h
  exact sub_nonneg.mp h

/-! ### Step 3: the lower bound `ex:eq-shiftF` -/

/-- **`ex:eq-shiftF`.**  Let `q ≥ a = (d-1)/d`, `0 < q < 1`, `θ ≥ 1` and `λ = -2qθ`.  Then
`F_λ(u) ≥ R(u)² [4θd(q - a) + 4q - d]` for `u > 0`. -/
theorem ex_eq_shiftF {n : ℕ} (hn : n ≠ 0) {q θ c : ℝ} (hq0 : 0 < q)
    (hq : ((n : ℝ) - 1) / n ≤ q) (hq1 : q < 1) (hθ : 1 ≤ θ) (hc : 0 < c) :
    shR q c ^ 2 * (4 * θ * n * (q - ((n : ℝ) - 1) / n) + 4 * q - n)
      ≤ Fq n (-2 * q * θ) (shifted q) (shifted1 q) (shifted2 q) c := by
  have hd0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hR := shR_pos hq0 hq1 hc
  have hA := shA_gt_mul_shR hq0 hq1 hc
  have hhalf := shR_le_half hq0.le hq1.le hc.le
  obtain ⟨hz0, hz1⟩ := shZ_bounds hq1.le hc.le
  have hnq : (n : ℝ) - 1 ≤ q * n := (div_le_iff₀ hd0).1 hq
  -- `u (2E' - λ) ≥ 4θR`
  have hX : 4 * θ * shR q c ≤ c * (2 * shifted1 q c - -2 * q * θ) := by
    have ha := mul_le_mul_of_nonneg_left hhalf (by linarith : (0 : ℝ) ≤ 4 * θ)
    have h5 : 0 ≤ 2 * q * c * (shZ q c * (θ - 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq0.le) hc.le)
        (mul_nonneg hz0.le (by linarith))
    simp only [shifted1]
    simp only [shZ] at ha h5
    nlinarith
  -- `Q ≥ (dq - (d-1)) R ≥ 0`
  have hQe : Qq n (shifted q) (shifted1 q) (shifted2 q) c
      = n * shA q c - ((n : ℝ) - 1) * shR q c := by
    simp only [Qq, Rq_shifted, Aq_shifted]
  have hQlow : (q * n - ((n : ℝ) - 1)) * shR q c
      ≤ Qq n (shifted q) (shifted1 q) (shifted2 q) c := by
    rw [hQe]
    have := mul_le_mul_of_nonneg_left hA.le hd0.le
    nlinarith
  have hQ0 : 0 ≤ Qq n (shifted q) (shifted1 q) (shifted2 q) c :=
    le_trans (mul_nonneg (by linarith) hR.le) hQlow
  have s1 := mul_le_mul_of_nonneg_left hX hQ0
  have s2 := mul_le_mul_of_nonneg_right hQlow
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * θ) hR.le)
  have s3 : shR q c * (4 * (q * shR q c) - n * shR q c)
      ≤ shR q c * (4 * shA q c - n * shR q c) :=
    mul_le_mul_of_nonneg_left (by linarith) hR.le
  have e : shR q c ^ 2 * (4 * θ * n * (q - ((n : ℝ) - 1) / n) + 4 * q - n)
      = (q * n - ((n : ℝ) - 1)) * shR q c * (4 * θ * shR q c)
        + shR q c * (4 * (q * shR q c) - n * shR q c) := by
    field_simp
    ring
  have eF : Fq n (-2 * q * θ) (shifted q) (shifted1 q) (shifted2 q) c
      = Qq n (shifted q) (shifted1 q) (shifted2 q) c * (c * (2 * shifted1 q c - -2 * q * θ))
        + shR q c * (4 * shA q c - n * shR q c) := by
    simp only [Fq, Rq_shifted, Aq_shifted]
    ring
  rw [e, eF]
  linarith

/-- If the bracket of `ex:eq-shiftF` is nonnegative, `E_q` satisfies the LMS condition with
constant `-2qθ` (Steps 3 and 4). -/
theorem lmsCondition_shifted_of_bracket {n : ℕ} (hn : n ≠ 0) {q θ : ℝ} (hq0 : 0 < q)
    (hq : ((n : ℝ) - 1) / n ≤ q) (hq1 : q < 1) (hθ : 1 ≤ θ)
    (hb : 0 ≤ 4 * θ * n * (q - ((n : ℝ) - 1) / n) + 4 * q - n) :
    LMSCondition n (-2 * q * θ) (shifted q) := by
  have hd0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hnq : (n : ℝ) - 1 ≤ q * n := (div_le_iff₀ hd0).1 hq
  refine ex_reduced_sufficient (E1 := shifted1 q) (E2 := shifted2 q) hn
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith)) ?_ ?_
  · intro u hu
    rw [Rq_shifted]
    exact mul_nonneg (by linarith) (shR_pos hq0 hq1 hu).le
  · intro u hu
    have hR := shR_pos hq0 hq1 hu
    have hA := shA_gt_mul_shR hq0 hq1 hu
    have hQ : 0 < Qq n (shifted q) (shifted1 q) (shifted2 q) u := by
      simp only [Qq, Rq_shifted, Aq_shifted]
      have h1 := mul_lt_mul_of_pos_left hA hd0
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ q * n - (n - 1)) hR.le
      nlinarith
    have hF : 0 ≤ Fq n (-2 * q * θ) (shifted q) (shifted1 q) (shifted2 q) u :=
      le_trans (mul_nonneg (sq_nonneg _) hb) (ex_eq_shiftF hn hq0 hq hq1 hθ hu)
    exact ⟨hQ.le, hF, Tq_nonneg_of_Qq_pos hn hQ hF⟩

/-! ### The constants `b`, `L_*`, `q_d` -/

/-- `b = max {0, (1/4 - q/d)/(q - (d-1)/d)}`. -/
noncomputable def shiftBuffer (d q : ℝ) : ℝ := max 0 ((1 / 4 - q / d) / (q - (d - 1) / d))

/-- `L_* = q max {1, b}`. -/
noncomputable def Lstar (d q : ℝ) : ℝ := q * max 1 (shiftBuffer d q)

/-- `q_d = (5d-4)/(4d+4)`. -/
noncomputable def qd (d : ℝ) : ℝ := (5 * d - 4) / (4 * d + 4)

theorem shiftBuffer_nonneg (d q : ℝ) : 0 ≤ shiftBuffer d q := le_max_left _ _

theorem shiftBuffer_gap {d q : ℝ} (hq : (d - 1) / d < q) :
    1 / 4 - q / d ≤ shiftBuffer d q * (q - (d - 1) / d) := by
  have hratio : (1 / 4 - q / d) / (q - (d - 1) / d) ≤ shiftBuffer d q := le_max_right _ _
  exact (div_le_iff₀ (sub_pos.mpr hq)).mp hratio

theorem ratio_nonneg {d : ℝ} (hd : 1 ≤ d) : 0 ≤ (d - 1) / d :=
  div_nonneg (by linarith) (by linarith)

theorem qd_pos {d : ℝ} (hd : 1 ≤ d) : 0 < qd d := by
  apply div_pos <;> linarith

/-- `q_d ≥ (d-1)/d`, because `d(5d-4) - 4(d-1)(d+1) = (d-2)²`. -/
theorem ratio_le_qd {d : ℝ} (hd : 1 ≤ d) : (d - 1) / d ≤ qd d := by
  have hd0 : 0 < d := by linarith
  have hden : 0 < 4 * d + 4 := by linarith
  have hid : qd d - (d - 1) / d = (d - 2) ^ 2 / (d * (4 * d + 4)) := by
    unfold qd
    field_simp
    ring
  have h : 0 ≤ qd d - (d - 1) / d := by
    rw [hid]
    positivity
  linarith

/-- `q ≥ q_d` iff `1/4 - q/d ≤ q - (d-1)/d` (the bracket of `ex:eq-shiftF` with `θ = 1`). -/
theorem qd_le_iff {d q : ℝ} (hd : 1 ≤ d) : qd d ≤ q ↔ 1 / 4 - q / d ≤ q - (d - 1) / d := by
  have hd0 : 0 < d := by linarith
  have hden : 0 < 4 * d + 4 := by linarith
  have h4 : (0 : ℝ) < 4 * d := by linarith
  have e : (q - (d - 1) / d) - (1 / 4 - q / d) = (q * (4 * d + 4) - (5 * d - 4)) / (4 * d) := by
    field_simp
    ring
  unfold qd
  rw [div_le_iff₀ hden]
  constructor
  · intro h
    have : 0 ≤ (q * (4 * d + 4) - (5 * d - 4)) / (4 * d) := div_nonneg (by linarith) h4.le
    linarith
  · intro h
    have h1 : 0 ≤ (q * (4 * d + 4) - (5 * d - 4)) / (4 * d) := by linarith
    have h2 := mul_nonneg h1 h4.le
    rw [div_mul_cancel₀ _ h4.ne'] at h2
    linarith

/-- **Theorem `ex:shifted`(b)**, first sentence: for `q > (d-1)/d`, `L_* = q` iff
`q ≥ q_d`. -/
theorem Lstar_eq_iff {d q : ℝ} (hd : 1 ≤ d) (hq : (d - 1) / d < q) :
    Lstar d q = q ↔ qd d ≤ q := by
  have hq0 : 0 < q := lt_of_le_of_lt (ratio_nonneg hd) hq
  have hpos : 0 < q - (d - 1) / d := sub_pos.mpr hq
  rw [qd_le_iff hd]
  constructor
  · intro h
    have h1 : max 1 (shiftBuffer d q) = 1 := by
      have h2 : q * max 1 (shiftBuffer d q) = q * 1 := by
        rw [mul_one]
        exact h
      exact mul_left_cancel₀ hq0.ne' h2
    have h3 : shiftBuffer d q ≤ 1 := by
      rw [← h1]
      exact le_max_right _ _
    have h4 := shiftBuffer_gap hq
    nlinarith
  · intro h
    have h1 : (1 / 4 - q / d) / (q - (d - 1) / d) ≤ 1 := (div_le_one hpos).2 h
    have h2 : shiftBuffer d q ≤ 1 := max_le zero_le_one h1
    unfold Lstar
    rw [max_eq_left h2, mul_one]

/-- The values `q_1, …, q_7` of Theorem `ex:shifted`(b). -/
theorem qd_values :
    qd 1 = 1 / 8 ∧ qd 2 = 1 / 2 ∧ qd 3 = 11 / 16 ∧ qd 4 = 4 / 5 ∧ qd 5 = 7 / 8 ∧
      qd 6 = 13 / 14 ∧ qd 7 = 31 / 32 := by
  unfold qd
  norm_num

/-- `q_d ≥ 1` for `d ≥ 8`. -/
theorem one_le_qd {d : ℝ} (hd : 8 ≤ d) : 1 ≤ qd d := by
  unfold qd
  rw [le_div_iff₀ (by linarith : 0 < 4 * d + 4)]
  linarith

/-- `q_d < 1` for `d < 8` (`d ≥ 1`). -/
theorem qd_lt_one {d : ℝ} (hd : 1 ≤ d) (hd8 : d < 8) : qd d < 1 := by
  unfold qd
  rw [div_lt_one (by linarith : 0 < 4 * d + 4)]
  linarith

/-! ### Theorem `ex:shifted` -/

/-- **Theorem `ex:shifted`(a).**  Let `d ≥ 1` and `(d-1)/d < q < 1`.  Then
`E_q(c) = 1 - (1+c)^q` satisfies the LMS condition with constant `-2L_*`,
`L_* = q max{1, b}`, `b = max{0, (1/4 - q/d)/(q - (d-1)/d)}`. -/
theorem ex_shifted_a {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : ((n : ℝ) - 1) / n < q) (hq1 : q < 1) :
    LMSCondition n (-2 * Lstar n q) (shifted q) := by
  have hd0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hq0 : 0 < q := lt_of_le_of_lt (ratio_nonneg hd1) hq
  have hpos : 0 < q - ((n : ℝ) - 1) / n := sub_pos.mpr hq
  have hθ1 : 1 ≤ max 1 (shiftBuffer n q) := le_max_left _ _
  have hθb : shiftBuffer n q ≤ max 1 (shiftBuffer n q) := le_max_right _ _
  have hb : 0 ≤ 4 * max 1 (shiftBuffer n q) * n * (q - ((n : ℝ) - 1) / n) + 4 * q - n := by
    have h1 := mul_le_mul_of_nonneg_right hθb hpos.le
    have h2 := mul_le_mul_of_nonneg_left ((shiftBuffer_gap hq).trans h1)
      (by linarith : (0 : ℝ) ≤ 4 * n)
    have e : 4 * (n : ℝ) * (1 / 4 - q / n) = n - 4 * q := by
      field_simp
    rw [e] at h2
    linarith
  have h := lmsCondition_shifted_of_bracket hn hq0 hq.le hq1 hθ1 hb
  have e2 : -2 * q * max 1 (shiftBuffer n q) = -2 * Lstar n q := by
    unfold Lstar
    ring
  rwa [e2] at h

/-- **Theorem `ex:shifted`(b).**  Let `d ≥ 1` and `q_d = (5d-4)/(4d+4) ≤ q < 1` (a nonempty
range exactly for `d ≤ 7`).  Then `E_q` satisfies the LMS condition with constant `-2q`.
This includes `d = 2`, `q = 1/2`. -/
theorem ex_shifted_b {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : qd n ≤ q) (hq1 : q < 1) :
    LMSCondition n (-2 * q) (shifted q) := by
  have hd0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hq0 : 0 < q := lt_of_lt_of_le (qd_pos hd1) hq
  have ha : ((n : ℝ) - 1) / n ≤ q := (ratio_le_qd hd1).trans hq
  have hb : 0 ≤ 4 * 1 * n * (q - ((n : ℝ) - 1) / n) + 4 * q - n := by
    have h1 := (qd_le_iff hd1).1 hq
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 4 * n)
    have e : 4 * (n : ℝ) * (1 / 4 - q / n) = n - 4 * q := by
      field_simp
    rw [e] at h2
    linarith
  have h := lmsCondition_shifted_of_bracket hn hq0 ha hq1 le_rfl hb
  have e2 : -2 * q * 1 = -2 * q := by ring
  rwa [e2] at h

/-- The boundary case of Theorem `ex:shifted`(b): `d = 2`, `q = 1/2`. -/
theorem ex_shifted_two_half : LMSCondition 2 (-2 * (1 / 2)) (shifted (1 / 2)) :=
  ex_shifted_b two_ne_zero (by rw [Nat.cast_ofNat, qd_values.2.1]) (by norm_num)

/-! ### Part (c): dimension one, every exponent -/

/-- `(E_q + q c)' = q - q z`. -/
noncomputable def shSlope (q c : ℝ) : ℝ := q - q * shZ q c

/-- `A' = q(1-q) u w^{q-3} (2 + q u)`. -/
noncomputable def shASlope (q c : ℝ) : ℝ := q * (1 - q) * c * (1 + c) ^ (q - 3) * (2 + q * c)

/-- The remainder `2u (E_q + qu)' A - R²` controlling `F_{-2q}` for `d = 1`. -/
noncomputable def detRem (q c : ℝ) : ℝ := 2 * c * shSlope q c * shA q c - shR q c ^ 2

theorem hasDerivAt_shSlope (q c : ℝ) (hc : -1 < c) :
    HasDerivAt (shSlope q) (shifted2 q c) c := by
  convert! (hasDerivAt_shifted1 q c hc).const_add q using 1
  ext x
  simp [shSlope, shZ, shifted1]
  ring

theorem hasDerivAt_shR (q c : ℝ) (hc : -1 < c) : HasDerivAt (shR q) (c * shifted2 q c) c := by
  have hbase := (hasDerivAt_id c).const_add 1
  have hp := hbase.rpow_const (p := q) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  have hz := hbase.rpow_const (p := q - 1) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  convert! (hp.sub_const 1).sub (((hasDerivAt_id c).const_mul q).mul hz) using 1
  simp only [shifted2, id_eq, show q - 1 - 1 = q - 2 by ring]
  ring

theorem hasDerivAt_shA (q c : ℝ) (hc : -1 < c) : HasDerivAt (shA q) (shASlope q c) c := by
  have hbase := (hasDerivAt_id c).const_add 1
  have hp := hbase.rpow_const (p := q - 2) (Or.inl (by linarith : (0 : ℝ) < 1 + c).ne')
  have hpow : (1 + c) ^ (q - 2) = (1 + c) ^ (q - 3) * (1 + c) := by
    calc
      (1 + c) ^ (q - 2) = (1 + c) ^ ((q - 3) + 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by linarith : 0 < 1 + c), Real.rpow_one]
  convert! (((hasDerivAt_id c).pow 2).const_mul (q * (1 - q))).mul hp using 1
  simp only [shASlope, id_eq, show q - 2 - 1 = q - 3 by ring,
    Nat.cast_ofNat, Pi.pow_apply]
  rw [hpow]
  ring

theorem shSlope_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) : 0 ≤ shSlope q c := by
  have h := (shZ_bounds hq1 hc).2
  unfold shSlope
  nlinarith

/-- `E_q(c) + qc ≥ 0` (Bernoulli's inequality). -/
theorem shifted_add_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    0 ≤ q * c + shifted q c := by
  have hlo := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ c) hq0 hq1
  unfold shifted
  linarith

/-- `E_q ≤ 0` on `[0,∞)`. -/
theorem shifted_nonpos {q c : ℝ} (hq0 : 0 ≤ q) (hc : 0 ≤ c) : shifted q c ≤ 0 := by
  have hhi := Real.one_le_rpow (by linarith : 1 ≤ 1 + c) hq0
  unfold shifted
  linarith

theorem shifted2_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    0 ≤ shifted2 q c := by
  unfold shifted2
  exact mul_nonneg (mul_nonneg hq0 (by linarith)) (Real.rpow_nonneg (by linarith) _)

theorem shA_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) : 0 ≤ shA q c := by
  unfold shA
  exact mul_nonneg (mul_nonneg (mul_nonneg hq0 (by linarith)) (sq_nonneg c))
    (Real.rpow_nonneg (by linarith) _)

theorem shASlope_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) :
    0 ≤ shASlope q c := by
  unfold shASlope
  apply mul_nonneg
  · exact mul_nonneg (mul_nonneg (mul_nonneg hq0 (by linarith)) hc)
      (Real.rpow_nonneg (by linarith) _)
  · nlinarith

theorem hasDerivAt_detRem (q c : ℝ) (hc : -1 < c) :
    HasDerivAt (detRem q)
      (2 * c * shifted2 q c * (q * c + shifted q c + shA q c)
        + 2 * c * shSlope q c * shASlope q c) c := by
  have hA := hasDerivAt_shA q c hc
  have hR := hasDerivAt_shR q c hc
  have hS := hasDerivAt_shSlope q c hc
  convert! ((((hasDerivAt_id c).const_mul 2).mul hS).mul hA).sub (hR.pow 2) using 1
  simp only [Nat.cast_ofNat, id_eq, Pi.mul_apply]
  unfold shSlope shZ shA shR shifted shifted2
  ring

theorem monotoneOn_detRem {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    MonotoneOn (detRem q) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro c hc
    have hc0 : 0 ≤ c := hc
    exact (hasDerivAt_detRem q c (by linarith)).continuousAt.continuousWithinAt
  · intro c hc
    have hc0 : 0 ≤ c := interior_subset hc
    exact (hasDerivAt_detRem q c (by linarith)).differentiableAt.differentiableWithinAt
  · intro c hc
    have hc0 : 0 ≤ c := interior_subset hc
    rw [(hasDerivAt_detRem q c (by linarith)).deriv]
    apply add_nonneg
    · exact mul_nonneg
        (mul_nonneg (by positivity) (shifted2_nonneg hq0 hq1 hc0))
        (add_nonneg (shifted_add_nonneg hq0 hq1 hc0) (shA_nonneg hq0 hq1 hc0))
    · exact mul_nonneg (mul_nonneg (by positivity) (shSlope_nonneg hq0 hq1 hc0))
        (shASlope_nonneg hq0 hq1 hc0)

theorem detRem_nonneg {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 ≤ c) : 0 ≤ detRem q c := by
  have h := monotoneOn_detRem hq0 hq1 (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) hc hc
  have hzero : detRem q 0 = 0 := by simp [detRem, shR]
  rwa [hzero] at h

/-- For `d = 1`: `F_{-2q} = (2u (E_q + qu)' A - R²) + 4AR`. -/
theorem Fq_shifted_one (q c : ℝ) :
    Fq 1 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) c
      = detRem q c + 4 * shA q c * shR q c := by
  simp only [Fq, Qq, Rq_shifted, Aq_shifted, Nat.cast_one, detRem, shSlope, shZ, shifted1]
  ring

/-- **Theorem `ex:shifted`(c).**  For `d = 1` and every `q ∈ (0,1)`, `E_q` satisfies the LMS
condition with constant `-2q`. -/
theorem ex_shifted_c {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    LMSCondition 1 (-2 * q) (shifted q) := by
  refine ex_reduced_sufficient (E1 := shifted1 q) (E2 := shifted2 q) one_ne_zero
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith)) ?_ ?_
  · intro u hu
    simp
  · intro u hu
    have hA : 0 < shA q u := by
      unfold shA
      exact mul_pos (mul_pos (mul_pos hq0 (by linarith)) (sq_pos_of_pos hu))
        (Real.rpow_pos_of_pos (by linarith) _)
    have hQ : 0 < Qq 1 (shifted q) (shifted1 q) (shifted2 q) u := by
      simp only [Qq, Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul, Aq_shifted]
      exact hA
    have hF : 0 ≤ Fq 1 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u := by
      rw [Fq_shifted_one]
      have h1 := detRem_nonneg hq0.le hq1.le hu.le
      have h2 := mul_nonneg hA.le (shR_pos hq0 hq1 hu).le
      linarith
    exact ⟨hQ.le, hF, Tq_nonneg_of_Qq_pos one_ne_zero hQ hF⟩

/-! ### Convexity and slopes of `E_q` -/

/-- `E_q` is an energy density for `0 ≤ q ≤ 1`: convex on `[0,∞)`, `E_q(0) = 0`, continuous. -/
theorem isEnergyDensity_shifted {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsEnergyDensity (shifted q) := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hmono : MonotoneOn (shifted1 q) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht
      have ht0 : (0 : ℝ) < t := ht
      exact (hasDerivAt_shifted1 q t (by linarith)).continuousAt.continuousWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) < t := interior_subset ht
      exact (hasDerivAt_shifted1 q t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) < t := interior_subset ht
      rw [(hasDerivAt_shifted1 q t (by linarith)).deriv]
      exact shifted2_nonneg hq0 hq1 ht0.le
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_, by simp [shifted], ?_⟩
  · intro c hc
    have hc0 : (0 : ℝ) ≤ c := hc
    exact (hasDerivAt_shifted q c (by linarith)).continuousAt.continuousWithinAt
  · intro c hc
    rw [hint] at hc
    have hc0 : (0 : ℝ) < c := hc
    exact (hasDerivAt_shifted q c (by linarith)).differentiableAt.differentiableWithinAt
  · rw [hint]
    refine hmono.congr (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    exact ((hasDerivAt_shifted q t (by linarith)).deriv).symm
  · exact (hasDerivAt_shifted q 0 (by norm_num)).continuousAt.continuousWithinAt

/-- **`e₀ = E_q'(0⁺) = -q`.** -/
theorem slopeZero_shifted {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    slopeZero (shifted q) = ((-q : ℝ) : EReal) := by
  have h := hasDerivAt_shifted q 0 (by norm_num)
  have e : shifted1 q 0 = -q := by simp [shifted1]
  rw [e] at h
  exact slopeZero_eq_of_hasDerivAt (isEnergyDensity_shifted hq0 hq1) h

/-- `E_q(c)/c → 0` as `c → ∞`, for `q < 1`. -/
theorem tendsto_shifted_div {q : ℝ} (hq1 : q < 1) :
    Tendsto (fun c : ℝ => shifted q c / c) atTop (𝓝 0) := by
  have h0 : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun c : ℝ => (1 + c) ^ (q - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 1 - q) (by linarith)).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    refine h.congr (fun c => ?_)
    simp only [Function.comp_apply, id_eq, neg_sub]
  have h3 : Tendsto (fun c : ℝ => c⁻¹ - (1 + c) ^ (q - 1) * (1 + c⁻¹)) atTop
      (𝓝 (0 - 0 * (1 + 0))) := h0.sub (h1.mul (h0.const_add 1))
  rw [show (0 : ℝ) - 0 * (1 + 0) = 0 by ring] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hx : 0 < 1 + c := by linarith
  have hpow : (1 + c) ^ q = (1 + c) ^ (q - 1) * (1 + c) := by
    calc
      (1 + c) ^ q = (1 + c) ^ ((q - 1) + 1) := by congr 1; ring
      _ = (1 + c) ^ (q - 1) * (1 + c) := by
        rw [Real.rpow_add hx, Real.rpow_one]
  unfold shifted
  rw [hpow]
  field_simp
  ring

/-- **`(E_q)'_∞ = 0`** for `0 ≤ q < 1`. -/
theorem slopeInf_shifted {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    slopeInf (shifted q) = ((0 : ℝ) : EReal) :=
  slopeInf_eq_of_tendsto (isEnergyDensity_shifted hq0 hq1.le) (tendsto_shifted_div hq1)

/-! ### Composites with `tr:consequences` -/

section Consequences

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} {S : H.Sphere P}
  [Nonempty P] {𝓔 : M → EReal}

/-- If `E_q` satisfies the LMS condition with constant `λ`, the functional has the same
constant `λ` on `HK` and on `SHK` (because `(E_q)'_∞ = 0`). -/
theorem ex_shifted_consequences {n : ℕ} {q lam : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h : IsInternalEnergy S n (shifted q) 𝓔) (hcond : LMSCondition n lam (shifted q)) :
    StronglyGeodesicallyConvex 𝓔 lam ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) lam := by
  have h1 := tr_consequences h hcond
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 0 (by rw [slopeInf_shifted hq0 hq1])
  have e : lam - 2 * 0 = lam := by ring
  rwa [e] at h2

/-- **Theorem `ex:shifted`(a) on both spaces**, at interface level: constant `-2L_*`. -/
theorem ex_shifted_a_consequences {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : ((n : ℝ) - 1) / n < q)
    (hq1 : q < 1) (h : IsInternalEnergy S n (shifted q) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2 * Lstar n q) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2 * Lstar n q) := by
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  exact ex_shifted_consequences (lt_of_le_of_lt (ratio_nonneg hd1) hq).le hq1 h
    (ex_shifted_a hn hq hq1)

/-- **Theorem `ex:shifted`(b) on both spaces**, at interface level: constant `-2q`. -/
theorem ex_shifted_b_consequences {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq : qd n ≤ q) (hq1 : q < 1)
    (h : IsInternalEnergy S n (shifted q) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2 * q) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2 * q) := by
  have hd1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  exact ex_shifted_consequences (lt_of_lt_of_le (qd_pos hd1) hq).le hq1 h
    (ex_shifted_b hn hq hq1)

/-- **Theorem `ex:shifted`(c) on both spaces**, at interface level: `d = 1`, constant
`-2q`. -/
theorem ex_shifted_c_consequences {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (h : IsInternalEnergy S 1 (shifted q) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2 * q) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2 * q) :=
  ex_shifted_consequences hq0.le hq1 h (ex_shifted_c hq0 hq1)

end Consequences

/-! ### Proposition `ex:counter`: failure of the constant `-2q` near `q = 2/3`, `d = 3` -/

/-- **`ex:eq-counter`**: for `d = 3`, `q = 2/3` and `u = t³ - 1`,
`F_{-4/3}(t³ - 1) = -(t-1)⁴ (t⁵ - 68t⁴ - 140t³ - 208t² - 112t - 40)/(27 t⁵)`. -/
theorem ex_counter_formula {t : ℝ} (ht : 0 < t) :
    Fq 3 (-4 / 3) (shifted (2 / 3)) (shifted1 (2 / 3)) (shifted2 (2 / 3)) (t ^ 3 - 1)
      = -((t - 1) ^ 4 * (t ^ 5 - 68 * t ^ 4 - 140 * t ^ 3 - 208 * t ^ 2 - 112 * t - 40))
        / (27 * t ^ 5) := by
  have hbase : 1 + (t ^ 3 - 1) = t ^ 3 := by ring
  have hpow : (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num
  have hpow₁ : (t ^ 3) ^ ((2 / 3 : ℝ) - 1) = t⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num [Real.rpow_neg_one]
  have hpow₂ : (t ^ 3) ^ ((2 / 3 : ℝ) - 2) = (t ^ 4)⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le]
    norm_num [Real.rpow_neg]
  simp only [Fq, Qq, Aq, Rq, shifted, shifted1, shifted2, hbase, hpow, hpow₁, hpow₂,
    Nat.cast_ofNat]
  field_simp
  ring

/-- `F_{-4/3}` is negative at `t = 100`, i.e. at `u = 999999`. -/
theorem ex_counter_neg :
    Fq 3 (-4 / 3) (shifted (2 / 3)) (shifted1 (2 / 3)) (shifted2 (2 / 3)) (100 ^ 3 - 1) < 0 := by
  rw [ex_counter_formula (by norm_num : (0 : ℝ) < 100)]
  norm_num

/-- For fixed `u ≥ 0` the number `F_{-2q}(u)` of `E_q` depends continuously on `q`. -/
theorem continuous_Fq_shifted (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Continuous (fun q : ℝ => Fq n (-2 * q) (shifted q) (shifted1 q) (shifted2 q) u) := by
  have hbase : 1 + u ≠ 0 := by positivity
  have hp : Continuous (fun q : ℝ => (1 + u) ^ q) := Real.continuous_const_rpow hbase
  have hp1 : Continuous (fun q : ℝ => (1 + u) ^ (q - 1)) :=
    hp.comp (continuous_id.sub continuous_const)
  have hp2 : Continuous (fun q : ℝ => (1 + u) ^ (q - 2)) :=
    hp.comp (continuous_id.sub continuous_const)
  simp only [Fq, Qq, Aq, Rq, shifted, shifted1, shifted2]
  fun_prop

/-- If the LMS condition holds with constant `λ`, then `F_λ ≥ 0` (necessity in
`ex:reduced`), for the shifted powers. -/
theorem Fq_shifted_nonneg_of_lmsCondition {n : ℕ} (hn : n ≠ 0) {q lam : ℝ}
    (h : LMSCondition n lam (shifted q)) {u : ℝ} (hu : 0 < u) :
    0 ≤ Fq n lam (shifted q) (shifted1 q) (shifted2 q) u :=
  (((ex_reduced_iff (E1 := shifted1 q) (E2 := shifted2 q) hn
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith))).1 h).2 u hu).2.1

/-- **Proposition `ex:counter`, `d = 3`.**  There is `ε > 0` such that for every
`q ∈ [2/3, 2/3 + ε)` the function `E_q` does not satisfy the LMS condition with constant
`-2q` in dimension three. -/
theorem ex_counter :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℝ, 2 / 3 ≤ q → q < 2 / 3 + ε →
      ¬ LMSCondition 3 (-2 * q) (shifted q) := by
  have hu : (0 : ℝ) < 100 ^ 3 - 1 := by norm_num
  have hneg : Fq 3 (-2 * (2 / 3)) (shifted (2 / 3)) (shifted1 (2 / 3)) (shifted2 (2 / 3))
      (100 ^ 3 - 1) < 0 := by
    have e : (-2 * (2 / 3) : ℝ) = -4 / 3 := by norm_num
    rw [e]
    exact ex_counter_neg
  have hev := (continuous_Fq_shifted 3 hu.le).continuousAt.eventually_lt
    continuousAt_const hneg
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := hev.exists_Ioo_subset
  refine ⟨r - 2 / 3, by linarith, ?_⟩
  intro q hq1 hq2 hcond
  have h1 : Fq 3 (-2 * q) (shifted q) (shifted1 q) (shifted2 q) (100 ^ 3 - 1) < 0 :=
    hsub ⟨by linarith, by linarith⟩
  have h2 := Fq_shifted_nonneg_of_lmsCondition (by norm_num : (3 : ℕ) ≠ 0) hcond hu
  linarith

/-- In particular the constant `-2q = -4/3` fails at the critical exponent `q = 2/3` in
dimension three. -/
theorem ex_counter_boundary : ¬ LMSCondition 3 (-4 / 3) (shifted (2 / 3)) := by
  intro h
  have hu : (0 : ℝ) < 100 ^ 3 - 1 := by norm_num
  have h2 := Fq_shifted_nonneg_of_lmsCondition (by norm_num : (3 : ℕ) ≠ 0) h hu
  linarith [ex_counter_neg]

/-! ### Remark `ex:rem-shifted`(a): the restriction `q ≥ (d-1)/d` is necessary -/

/-- `R ≥ (1-q) w^q - 1`. -/
theorem shR_ge {q c : ℝ} (hq0 : 0 ≤ q) (hc : 0 ≤ c) : (1 - q) * (1 + c) ^ q - 1 ≤ shR q c := by
  have hx : 0 < 1 + c := by linarith
  have hpow : (1 + c) ^ q = (1 + c) ^ (q - 1) * (1 + c) := by
    calc
      (1 + c) ^ q = (1 + c) ^ ((q - 1) + 1) := by congr 1; ring
      _ = (1 + c) ^ (q - 1) * (1 + c) := by
        rw [Real.rpow_add hx, Real.rpow_one]
  have hz : 0 ≤ (1 + c) ^ (q - 1) := (Real.rpow_pos_of_pos hx _).le
  have h1 := mul_nonneg hq0 hz
  unfold shR
  rw [hpow]
  linarith

/-- `ζ ≤ 1`. -/
theorem zeta_le_one {q c : ℝ} (hq : q ≤ 2) (hc : 0 ≤ c) : zeta q c ≤ 1 := by
  have hw : 0 ≤ (1 + c) ^ (q - 2) := (Real.rpow_pos_of_pos (by linarith) _).le
  have h1 : 0 ≤ (1 + (2 - q) * c) * (1 + c) ^ (q - 2) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith) hc)) hw
  rw [zeta_eq_bernoulli_gap q c (by linarith)]
  linarith

/-- `Q = d q ζ - (d - 1 - dq) R`. -/
theorem Qq_shifted (n : ℕ) (q c : ℝ) (hc : -1 < c) :
    Qq n (shifted q) (shifted1 q) (shifted2 q) c
      = n * q * zeta q c - ((n : ℝ) - 1 - n * q) * shR q c := by
  simp only [Qq, Rq_shifted, Aq_shifted]
  linear_combination (n : ℝ) * shA_sub_mul_shR q c hc

/-- **Remark `ex:rem-shifted`(a).**  If `0 < q < (d-1)/d`, then `Q(u) < 0` for large `u`, so
`E_q` does not satisfy the LMS condition with any constant: the restriction `q ≥ (d-1)/d`
is necessary. -/
theorem ex_rem_shifted_a {n : ℕ} (hn : n ≠ 0) {q : ℝ} (hq0 : 0 < q)
    (hq : q < ((n : ℝ) - 1) / n) (lam : ℝ) : ¬ LMSCondition n lam (shifted q) := by
  intro h
  have hd0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hq1 : q < 1 := by
    have h1 : ((n : ℝ) - 1) / n < 1 := by
      rw [div_lt_one hd0]
      linarith
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (n : ℝ) - 1 - n * q := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    have := (lt_div_iff₀ hd0).1 hq
    rw [hδdef]
    linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (n * q / δ + 1) / (1 - q) + 1 := ⟨_, rfl⟩
  have h1q : 0 < 1 - q := by linarith
  have hnq : 0 ≤ (n : ℝ) * q / δ := div_nonneg (mul_nonneg hd0.le hq0.le) hδ.le
  have hM1 : 1 < M := by
    have : 0 < (n * q / δ + 1) / (1 - q) := div_pos (by linarith) h1q
    rw [hMdef]
    linarith
  have hMe : (1 - q) * M = n * q / δ + 1 + (1 - q) := by
    rw [hMdef]
    field_simp
  obtain ⟨w, hw1, hwq⟩ : ∃ w : ℝ, 1 < w ∧ w ^ q = M := by
    refine ⟨M ^ (1 / q), Real.one_lt_rpow hM1 (one_div_pos.2 hq0), ?_⟩
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ M)]
    have : 1 / q * q = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hu : 0 < w - 1 := by linarith
  have hQ := (((ex_reduced_iff (E1 := shifted1 q) (E2 := shifted2 q) hn
    (fun u hu => hasDerivAt_shifted q u (by linarith))
    (fun u hu => hasDerivAt_shifted1 q u (by linarith))).1 h).2 (w - 1) hu).1
  rw [Qq_shifted n q (w - 1) (by linarith), ← hδdef] at hQ
  have hζ := zeta_le_one (q := q) (c := w - 1) (by linarith) hu.le
  have hR := shR_ge (q := q) (c := w - 1) hq0.le hu.le
  rw [show 1 + (w - 1) = w by ring, hwq] at hR
  have hbig : (n : ℝ) * q / δ < shR q (w - 1) := by linarith
  have h2 := (div_lt_iff₀ hδ).1 hbig
  have h3 := mul_le_mul_of_nonneg_left hζ (mul_nonneg hd0.le hq0.le)
  linarith

end EVIPaper.Sec4
