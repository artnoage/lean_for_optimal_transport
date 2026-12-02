module

/- Part of the formalisation of the CurvatureSign project:
   Local length budget in a metric ball along an exact minimizing movement
   (Section `s:rates`, Lemma `l:rate-length` (i)).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import MetricFlows.Endpoint

/-!
# Local length budget in a ball

Paper: Section `s:rates`, Lemma `l:rate-length` (i).

On any metric space with a proper, `(-ℓ)`-convex functional `φ` (in the endpoint sense `MSConvex`)
and an exact minimizing movement `U 0, …, U N` with `0 < τ`, `ℓ τ ≤ 1 / 2`, `N τ ≤ T`, and finite
initial slope `L = |∂φ|(U 0)` (with no `τ ≤ 1` restriction), the sum of step lengths
`dist (U (n - 1)) (U n)` over all steps `1 ≤ n ≤ N` whose arrival endpoint `U n` lies in any ball
of radius `R > 0` around any center `m` is bounded by
`4 e^{2ℓT} L τ + (e^{2ℓT} + 8ℓT) R + 8 e^{2ℓT} R ⌈max(0, log₂(L T / R))⌉`.
No curvature, dimension, or compactness assumption is needed.

## Contents

* `l_rate_length_ball` — Lemma `l:rate-length` (i) on the closed ball `{x | dist x m ≤ R}` with
  explicit constants (no `τ ≤ 1` hypothesis).
* `l_rate_length_openBall` — immediate specialization to the open ball `{x | dist x m < R}`.
* `l_rate_length_ball_of_eStanding`, `l_rate_length_openBall_of_eStanding` — `EStanding`
  specializations.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open MetricFlows

variable {X : Type*} [MetricSpace X]

/-! ### Elementary summation and dyadic-shell helpers -/

private theorem sum_pow_two_le (P : ℕ) :
    ∑ p ∈ Finset.Icc 1 P, (2 : ℝ) ^ p ≤ 2 * (2 : ℝ) ^ P := by
  induction P with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp [Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    linarith

private theorem sum_inv_pow_two_eq (P : ℕ) :
    ∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p = 1 - 1 / (2 : ℝ) ^ P := by
  induction P with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp [Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), ih]
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [hpow]
    field_simp; ring

private theorem sum_inv_pow_two_le (P : ℕ) :
    ∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p ≤ 1 := by
  rw [sum_inv_pow_two_eq]
  have : 0 ≤ 1 / (2 : ℝ) ^ P := by positivity
  linarith

private theorem telescope_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Icc (a + 1) b, (g (j - 1) - g j) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hempty : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, sub_self]
  | succ k hak ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem shell_mem_of_le {v_min x : ℝ} (P : ℕ)
    (hlo : v_min < x) (hhi : x ≤ (2 : ℝ) ^ P * v_min) :
    ∃ p ∈ Finset.Icc 1 P, (2 : ℝ) ^ (p - 1) * v_min < x ∧ x ≤ (2 : ℝ) ^ p * v_min := by
  induction P with
  | zero =>
    simp only [pow_zero, one_mul] at hhi
    linarith
  | succ k ih =>
    by_cases hmid : x ≤ (2 : ℝ) ^ k * v_min
    · obtain ⟨p, hp, h1, h2⟩ := ih hmid
      exact ⟨p, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hp).1, (Finset.mem_Icc.1 hp).2.trans (Nat.le_succ k)⟩, h1, h2⟩
    · push Not at hmid
      exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, by simpa using hmid, hhi⟩

private theorem sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-! ### Private step-speed and shell-length lemmas for `Standing` -/

/-- Internal bundle of the hypotheses of Lemma `l:rate-length` (i), identical to `EStanding`
without the `τ ≤ 1` cutoff. -/
private structure LengthStanding (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  neverBot : NeverBot φ
  ell_nonneg : 0 ≤ ℓ
  weak : MSConvex φ (-ℓ)
  tau_pos : 0 < τ
  small : ℓ * τ ≤ 1 / 2
  scheme : IsMMSchemeUpTo φ τ N U
  slope_fin : metricSlope φ (U 0) < ⊤

private theorem LengthStanding.half_le {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) : 1 / 2 ≤ 1 - ℓ * τ := by linarith [h.small]

private theorem LengthStanding.mem_dom {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ dom φ :=
  h.scheme.mem_dom h.tau_pos n hn

private theorem LengthStanding.slope_fin_all {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) : ∀ n : ℕ, n ≤ N → metricSlope φ (U n) < ⊤ := by
  intro n
  cases n with
  | zero => exact fun _ => h.slope_fin
  | succ n =>
    exact fun hn => lt_of_le_of_lt (cp_euler_slope_step h.neverBot h.tau_pos
      (h.scheme.step n hn) (h.mem_dom (Nat.le_of_succ_le hn))) (EReal.coe_lt_top _)

private theorem LengthStanding.cp_euler_c {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2 ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U (n + 1)) (h.mem_dom hn) (U n) (h.mem_dom hn.le)
  have h1 := ms_step_energy_endpoint h.neverBot h.tau_pos (h.scheme.step n hn)
    (h.mem_dom hn.le) hγ hc
  have hτ1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ h.tau_pos.ne'
  have e : (1 + -ℓ * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ) =
      (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2 := by
    linear_combination (-(ℓ / 2 * dist (U n) (U (n + 1)) ^ 2)) * hτ1
  rwa [e] at h1

private theorem LengthStanding.cp_euler_d2 {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U n) (h.mem_dom hn.le) (U (n + 1)) (h.mem_dom hn)
  have h1 := ms_step_dist_le_slope_endpoint h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (h.scheme.step n hn) (h.mem_dom hn.le) (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (dist (U n) (U (n + 1)) / τ) =
      (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ := by ring
  rwa [e] at h1

private theorem LengthStanding.one_le_pow_mul_exp {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : LengthStanding φ ℓ τ N U) (n : ℕ) :
    1 ≤ (1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
  have h0 := one_le_one_sub_pow_mul_exp_pow (mul_nonneg h.ell_nonneg h.tau_pos.le) h.small n
  have e : Real.exp (2 * ℓ * ((n : ℝ) * τ)) = Real.exp (2 * (ℓ * τ)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rwa [e]

private theorem standing_damped_speed_anti {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : LengthStanding φ ℓ τ N U) :
    ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → j ≤ N →
      (1 - ℓ * τ) ^ j * (dseq U j / τ) ≤ (1 - ℓ * τ) ^ i * (dseq U i / τ) := by
  have h1ℓ : 0 ≤ 1 - ℓ * τ := by linarith [hS.half_le]
  intro i j hi hij hjN
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have ih' := ih (by omega)
    have hk1 : 1 ≤ k := by omega
    have hkN : k < N := by omega
    have hstep1 : (1 - ℓ * τ) * (dseq U (k + 1) / τ) ≤ slopeR φ (U k) := by
      have h := hS.cp_euler_d2 hkN
      rw [dseq_succ, ← mul_div_assoc]
      exact h
    have hstep2 : slopeR φ (U k) ≤ dseq U k / τ := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [dseq_succ]
      exact ms_step_slope_toReal_le hS.neverBot hS.tau_pos (hS.scheme.step m (by omega))
        (hS.mem_dom (by omega))
    have hstep : (1 - ℓ * τ) ^ (k + 1) * (dseq U (k + 1) / τ) ≤
        (1 - ℓ * τ) ^ k * (dseq U k / τ) := by
      have hpow : (1 - ℓ * τ) ^ (k + 1) * (dseq U (k + 1) / τ) =
          (1 - ℓ * τ) ^ k * ((1 - ℓ * τ) * (dseq U (k + 1) / τ)) := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (pow_nonneg h1ℓ k)
    exact hstep.trans ih'

private theorem standing_shell_bound {φ : X → EReal} {ℓ τ T R v_min : ℝ} {N : ℕ} {U : ℕ → X}
    {m : X} (hS : LengthStanding φ ℓ τ N U) (hNT : (N : ℝ) * τ ≤ T) (hR : 0 < R) (hv : 0 < v_min)
    {p : ℕ} (hp : 1 ≤ p) :
    let u : ℕ → ℝ := fun i => (1 - ℓ * τ) ^ i * (dseq U i / τ)
    let Sp := ((Finset.Icc 1 N).filter (fun i => dist (U i) m ≤ R)).filter
      (fun i => (2 : ℝ) ^ (p - 1) * v_min < u i ∧ u i ≤ (2 : ℝ) ^ p * v_min)
    ∑ i ∈ Sp, dseq U i ≤
      Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * τ +
        8 * Real.exp (2 * ℓ * T) * R + 8 * ℓ * R ^ 2 / ((2 : ℝ) ^ p * v_min) := by
  intro u Sp
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have h1ℓ_pos : 0 < 1 - ℓ * τ := by linarith [hS.half_le]
  have h1ℓ_le : 1 - ℓ * τ ≤ 1 := by nlinarith
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  by_cases hne : Sp.Nonempty
  · set imin := Sp.min' hne
    set imax := Sp.max' hne
    have hmin_mem : imin ∈ Sp := Finset.min'_mem Sp hne
    have hmax_mem : imax ∈ Sp := Finset.max'_mem Sp hne
    have hmin_I : imin ∈ Finset.Icc 1 N ∧ dist (U imin) m ≤ R := by
      have := (Finset.mem_filter.1 hmin_mem).1
      exact Finset.mem_filter.1 this
    have hmax_I : imax ∈ Finset.Icc 1 N ∧ dist (U imax) m ≤ R := by
      have := (Finset.mem_filter.1 hmax_mem).1
      exact Finset.mem_filter.1 this
    have hmin_le_max : imin ≤ imax := Finset.min'_le Sp imax hmax_mem
    have hspeed_bound : ∀ i ∈ Finset.Icc 1 N, dseq U i / τ ≤ Real.exp (2 * ℓ * T) * u i := by
      intro i hi
      have hiN : i ≤ N := (Finset.mem_Icc.1 hi).2
      have h1 := hS.one_le_pow_mul_exp i
      have hexp_le : Real.exp (2 * ℓ * ((i : ℝ) * τ)) ≤ Real.exp (2 * ℓ * T) := by
        apply Real.exp_le_exp.2
        have hiT : (i : ℝ) * τ ≤ T := le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hiN) hτ.le) hNT
        nlinarith
      have hpow_pos : 0 < (1 - ℓ * τ) ^ i := pow_pos h1ℓ_pos i
      have h1' : 1 ≤ (1 - ℓ * τ) ^ i * Real.exp (2 * ℓ * T) :=
        h1.trans (mul_le_mul_of_nonneg_left hexp_le hpow_pos.le)
      have hd_nn : 0 ≤ dseq U i / τ := div_nonneg dist_nonneg hτ.le
      calc dseq U i / τ
          = 1 * (dseq U i / τ) := (one_mul _).symm
        _ ≤ ((1 - ℓ * τ) ^ i * Real.exp (2 * ℓ * T)) * (dseq U i / τ) :=
            mul_le_mul_of_nonneg_right h1' hd_nn
        _ = Real.exp (2 * ℓ * T) * u i := by dsimp [u]; ring
    -- First step bound: `dseq U imin ≤ exp(2 ℓ T) * (2^p v_min) * τ`.
    have hfirst_speed : dseq U imin / τ ≤ Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) := by
      have hu_hi : u imin ≤ (2 : ℝ) ^ p * v_min := (Finset.mem_filter.1 hmin_mem).2.2
      exact (hspeed_bound imin hmin_I.1).trans
        (mul_le_mul_of_nonneg_left hu_hi (Real.exp_nonneg _))
    have hfirst : dseq U imin ≤ Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * τ := by
      have := mul_le_mul_of_nonneg_right hfirst_speed hτ.le
      rwa [div_mul_cancel₀ _ hτ.ne'] at this
    -- Split `Sp = {imin} ∪ (Sp.erase imin)`.
    have hsplit : ∑ i ∈ Sp, dseq U i = dseq U imin + ∑ i ∈ Sp.erase imin, dseq U i :=
      (Finset.add_sum_erase Sp (fun i => dseq U i) hmin_mem).symm
    -- Remaining indices `i ∈ Sp.erase imin` lie in `Icc (imin + 1) imax`.
    have herase_sub : Sp.erase imin ⊆ Finset.Icc (imin + 1) imax := by
      intro i hi
      have hne_i : i ≠ imin := (Finset.mem_erase.1 hi).1
      have hmem_i : i ∈ Sp := (Finset.mem_erase.1 hi).2
      have hge : imin ≤ i := Finset.min'_le Sp i hmem_i
      have hle : i ≤ imax := Finset.le_max' Sp i hmem_i
      exact Finset.mem_Icc.2 ⟨by omega, hle⟩
    -- Energy dissipation for each `j ∈ Icc (imin + 1) imax`.
    have hen_nn : ∀ j ∈ Finset.Icc (imin + 1) imax,
        0 ≤ (φ (U (j - 1))).toReal - (φ (U j)).toReal := by
      intro j hj
      have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
      have hjN : j ≤ N := (Finset.mem_Icc.1 hj).2.trans (Finset.mem_Icc.1 hmax_I.1).2
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hc := hS.cp_euler_c (n := k) (by omega)
      have hcoef : 0 ≤ 1 / τ - ℓ / 2 := by
        have hsmall := hS.small
        rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hτ]
        linarith
      simp only [Nat.add_sub_cancel]
      exact (mul_nonneg hcoef (sq_nonneg _)).trans hc
    -- Bound `(1/2) * 2^(p-1) v_min * dseq U i ≤ φ(U (i-1)) - φ(U i)` for `i ∈ Sp.erase imin`.
    have hterm_le : ∀ i ∈ Sp.erase imin,
        (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) * dseq U i ≤
          (φ (U (i - 1))).toReal - (φ (U i)).toReal := by
      intro i hi
      have hmem_i : i ∈ Sp := (Finset.mem_erase.1 hi).2
      have hu_lo : (2 : ℝ) ^ (p - 1) * v_min < u i := (Finset.mem_filter.1 hmem_i).2.1
      have hu_le_speed : u i ≤ dseq U i / τ := by
        have hpow_le : (1 - ℓ * τ) ^ i ≤ 1 := pow_le_one₀ h1ℓ_pos.le h1ℓ_le
        calc u i = (1 - ℓ * τ) ^ i * (dseq U i / τ) := rfl
          _ ≤ 1 * (dseq U i / τ) := mul_le_mul_of_nonneg_right hpow_le (div_nonneg dist_nonneg hτ.le)
          _ = dseq U i / τ := one_mul _
      have hstep_sq : (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) * dseq U i ≤ dseq U i ^ 2 / (2 * τ) := by
        have h1 : (2 : ℝ) ^ (p - 1) * v_min ≤ dseq U i / τ := le_trans hu_lo.le hu_le_speed
        have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := U (i - 1)) (y := U i))
        have hd_eq : dseq U i = dist (U (i - 1)) (U i) := by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hmem_i).1).1).1
          obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          simp [dseq_succ]
        rw [← hd_eq] at h2
        have halg : dseq U i / τ * dseq U i / 2 = dseq U i ^ 2 / (2 * τ) := by ring
        linarith
      have hi_range : i ∈ Finset.Icc 1 N := (Finset.mem_filter.1 (Finset.mem_filter.1 hmem_i).1).1
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi_range).1
      have hiN : i ≤ N := (Finset.mem_Icc.1 hi_range).2
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hc := hS.cp_euler_c (n := k) (by omega)
      have hcoef : 1 / (2 * τ) ≤ 1 / τ - ℓ / 2 := by
        have hsmall := hS.small
        have : 1 / τ - ℓ / 2 - 1 / (2 * τ) = (1 - ℓ * τ) / (2 * τ) := by field_simp; ring
        have hnn : 0 ≤ (1 - ℓ * τ) / (2 * τ) := div_nonneg h1ℓ_pos.le (by positivity)
        linarith
      have hsq_le : dseq U (k + 1) ^ 2 / (2 * τ) ≤ (1 / τ - ℓ / 2) * dist (U k) (U (k + 1)) ^ 2 := by
        rw [dseq_succ, div_eq_inv_mul]
        simpa [one_div] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg (dist (U k) (U (k + 1))))
      simp only [Nat.add_sub_cancel] at hc ⊢
      exact hstep_sq.trans (hsq_le.trans hc)
    -- Sum over `Sp.erase imin` and telescope to `φ(U imin) - φ(U imax)`.
    have hsum_en : (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) * (∑ i ∈ Sp.erase imin, dseq U i) ≤
        (φ (U imin)).toReal - (φ (U imax)).toReal := by
      calc (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) * (∑ i ∈ Sp.erase imin, dseq U i)
          = ∑ i ∈ Sp.erase imin, (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) * dseq U i := by
            rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Sp.erase imin, ((φ (U (i - 1))).toReal - (φ (U i)).toReal) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ j ∈ Finset.Icc (imin + 1) imax, ((φ (U (j - 1))).toReal - (φ (U j)).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg herase_sub fun j hj _ => hen_nn j hj
        _ = (φ (U imin)).toReal - (φ (U imax)).toReal :=
            telescope_sub (fun j => (φ (U j)).toReal) hmin_le_max
    -- Bound `φ(U imin) - φ(U imax)` via `cp_euler_slope_endpoint`.
    have hmin_dom : U imin ∈ dom φ := hS.mem_dom (Finset.mem_Icc.1 hmin_I.1).2
    have hmax_dom : U imax ∈ dom φ := hS.mem_dom (Finset.mem_Icc.1 hmax_I.1).2
    have hmin_fin : metricSlope φ (U imin) < ⊤ := hS.slope_fin_all imin (Finset.mem_Icc.1 hmin_I.1).2
    have hslope_drop := cp_euler_slope_endpoint hS.neverBot hℓ hS.weak hmin_dom hmin_fin hmax_dom
    have hdist_mm : dist (U imin) (U imax) ≤ 2 * R := by
      have htri := dist_triangle (U imin) m (U imax)
      rw [dist_comm m (U imax)] at htri
      linarith [hmin_I.2, hmax_I.2]
    have hslope_min : slopeR φ (U imin) ≤ Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) := by
      have hi1 : 1 ≤ imin := (Finset.mem_Icc.1 hmin_I.1).1
      have hiN : imin ≤ N := (Finset.mem_Icc.1 hmin_I.1).2
      obtain ⟨k, hk⟩ : ∃ k, imin = k + 1 := ⟨imin - 1, by omega⟩
      have hd1 : slopeR φ (U imin) ≤ dseq U imin / τ := by
        rw [hk, dseq_succ]
        exact ms_step_slope_toReal_le hS.neverBot hS.tau_pos (hS.scheme.step k (by omega))
          (hS.mem_dom (by omega))
      exact hd1.trans hfirst_speed
    have hdrop_le : (φ (U imin)).toReal - (φ (U imax)).toReal ≤
        2 * Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * R + 2 * ℓ * R ^ 2 := by
      have h1 : slopeR φ (U imin) * dist (U imin) (U imax) ≤
          (Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min)) * (2 * R) :=
        mul_le_mul hslope_min hdist_mm dist_nonneg (by positivity)
      have h2 : ℓ / 2 * dist (U imin) (U imax) ^ 2 ≤ ℓ / 2 * (2 * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hdist_mm 2) (by positivity)
      linarith
    -- Divide by `(1/2) * 2^(p-1) * v_min = (2^p * v_min) / 4`.
    have hpow_p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hcoef_eq : (1 / 2) * ((2 : ℝ) ^ (p - 1) * v_min) = (2 : ℝ) ^ p * v_min / 4 := by
      rw [hpow_p]; ring
    have hcoef_pos : 0 < (2 : ℝ) ^ p * v_min / 4 := by positivity
    have hrest : ∑ i ∈ Sp.erase imin, dseq U i ≤
        8 * Real.exp (2 * ℓ * T) * R + 8 * ℓ * R ^ 2 / ((2 : ℝ) ^ p * v_min) := by
      have hcomb : ((2 : ℝ) ^ p * v_min / 4) * (∑ i ∈ Sp.erase imin, dseq U i) ≤
          2 * Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * R + 2 * ℓ * R ^ 2 := by
        rw [← hcoef_eq]; exact hsum_en.trans hdrop_le
      have hdiv := (le_div_iff₀' hcoef_pos).2 hcomb
      have halg : (2 * Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * R + 2 * ℓ * R ^ 2) /
          ((2 : ℝ) ^ p * v_min / 4) =
          8 * Real.exp (2 * ℓ * T) * R + 8 * ℓ * R ^ 2 / ((2 : ℝ) ^ p * v_min) := by
        field_simp; ring
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    positivity

/-! ### Main theorem: Lemma `l:rate-length` (i) -/

/-- **Lemma `l:rate-length` (i)** (closed-ball form): along any exact minimizing movement
`U 0, …, U N` of a `(-ℓ)`-convex functional (`MSConvex φ (-ℓ)`) with `0 < τ`, `ℓ τ ≤ 1 / 2`,
`N τ ≤ T`, and finite initial slope `L = slopeR φ (U 0)` (with no `τ ≤ 1` assumption), the total
step length of steps landing in the closed ball `{x | dist x m ≤ R}` (`R > 0`) is at most
`4 e^{2ℓT} L τ + (e^{2ℓT} + 8ℓT) R + 8 e^{2ℓT} R ⌈max(0, log₂(L T / R))⌉`. -/
theorem l_rate_length_ball {φ : X → EReal} {ℓ τ T R : ℝ} {N : ℕ} {U : ℕ → X}
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hτ : 0 < τ)
    (hsmall : ℓ * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤)
    (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (m : X) (hR : 0 < R) :
    let L := slopeR φ (U 0)
    ∑ i ∈ (Finset.Icc 1 N).filter (fun i => dist (U i) m ≤ R), dseq U i ≤
      4 * Real.exp (2 * ℓ * T) * L * τ +
        (Real.exp (2 * ℓ * T) + 8 * ℓ * T) * R +
        8 * Real.exp (2 * ℓ * T) * R *
          (Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2)) : ℝ) := by
  intro L
  have hS : LengthStanding φ ℓ τ N U := ⟨hbot, hℓ, hw, hτ, hsmall, hsch, hfin⟩
  have hL_nn : 0 ≤ L := by
    dsimp [L, slopeR]
    exact EReal.toReal_nonneg (EVIPaper.Sec2.metricSlope_nonneg φ (U 0))
  have h1ℓ_pos : 0 < 1 - ℓ * τ := by linarith [hS.half_le]
  set v_min := R / T
  have hv_pos : 0 < v_min := div_pos hR hT
  set I := (Finset.Icc 1 N).filter (fun i => dist (U i) m ≤ R)
  let u : ℕ → ℝ := fun i => (1 - ℓ * τ) ^ i * (dseq U i / τ)
  -- Upper bound `u i ≤ L` for all `1 ≤ i ≤ N`.
  have hu_le_L : ∀ i ∈ Finset.Icc 1 N, u i ≤ L := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hiN : i ≤ N := (Finset.mem_Icc.1 hi).2
    have hanti := standing_damped_speed_anti hS le_rfl hi1 hiN
    have hu1 : (1 - ℓ * τ) ^ 1 * (dseq U 1 / τ) ≤ L := by
      have h := hS.cp_euler_d2 (n := 0) (by omega)
      simpa [dseq_succ, pow_one, mul_div_assoc] using h
    exact hanti.trans hu1
  -- Upper bound `dseq U i / τ ≤ exp(2 ℓ T) * u i` for all `1 ≤ i ≤ N`.
  have hspeed_bound : ∀ i ∈ Finset.Icc 1 N, dseq U i / τ ≤ Real.exp (2 * ℓ * T) * u i := by
    intro i hi
    have hiN : i ≤ N := (Finset.mem_Icc.1 hi).2
    have h1 := hS.one_le_pow_mul_exp i
    have hexp_le : Real.exp (2 * ℓ * ((i : ℝ) * τ)) ≤ Real.exp (2 * ℓ * T) := by
      apply Real.exp_le_exp.2
      have hiT : (i : ℝ) * τ ≤ T := le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hiN) hτ.le) hNT
      nlinarith
    have h1' : 1 ≤ (1 - ℓ * τ) ^ i * Real.exp (2 * ℓ * T) :=
      h1.trans (mul_le_mul_of_nonneg_left hexp_le (pow_pos h1ℓ_pos i).le)
    have hd_nn : 0 ≤ dseq U i / τ := div_nonneg dist_nonneg hτ.le
    calc dseq U i / τ
        = 1 * (dseq U i / τ) := (one_mul _).symm
      _ ≤ ((1 - ℓ * τ) ^ i * Real.exp (2 * ℓ * T)) * (dseq U i / τ) :=
          mul_le_mul_of_nonneg_right h1' hd_nn
      _ = Real.exp (2 * ℓ * T) * u i := by dsimp [u]; ring
  -- Split `I` into slow (`u i ≤ v_min`) and fast (`v_min < u i`) indices.
  have hsplit : ∑ i ∈ I, dseq U i =
      ∑ i ∈ I.filter (fun i => u i ≤ v_min), dseq U i +
      ∑ i ∈ I.filter (fun i => v_min < u i), dseq U i := by
    have := (Finset.sum_filter_add_sum_filter_not I (fun i => u i ≤ v_min) (fun i => dseq U i)).symm
    simpa [not_le] using this
  -- Slow sum ≤ `exp(2 ℓ T) * R`.
  have hslow : ∑ i ∈ I.filter (fun i => u i ≤ v_min), dseq U i ≤ Real.exp (2 * ℓ * T) * R := by
    have hcard : (I.filter (fun i => u i ≤ v_min)).card ≤ N := by
      calc (I.filter (fun i => u i ≤ v_min)).card
          ≤ (Finset.Icc 1 N).card := Finset.card_le_card
            ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        _ = N := by simp
    have hterm : ∀ i ∈ I.filter (fun i => u i ≤ v_min),
        dseq U i ≤ Real.exp (2 * ℓ * T) * v_min * τ := by
      intro i hi
      have hI : i ∈ Finset.Icc 1 N := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
      have hle : u i ≤ v_min := (Finset.mem_filter.1 hi).2
      have h1 := (hspeed_bound i hI).trans (mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _))
      have h2 := mul_le_mul_of_nonneg_right h1 hτ.le
      rwa [div_mul_cancel₀ _ hτ.ne'] at h2
    calc ∑ i ∈ I.filter (fun i => u i ≤ v_min), dseq U i
        ≤ ∑ _i ∈ I.filter (fun i => u i ≤ v_min), (Real.exp (2 * ℓ * T) * v_min * τ) :=
          Finset.sum_le_sum hterm
      _ = ((I.filter (fun i => u i ≤ v_min)).card : ℝ) * (Real.exp (2 * ℓ * T) * v_min * τ) := by
          simp
      _ ≤ (N : ℝ) * (Real.exp (2 * ℓ * T) * v_min * τ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
      _ = Real.exp (2 * ℓ * T) * v_min * ((N : ℝ) * τ) := by ring
      _ ≤ Real.exp (2 * ℓ * T) * v_min * T :=
          mul_le_mul_of_nonneg_left hNT (by positivity)
      _ = Real.exp (2 * ℓ * T) * R := by dsimp [v_min]; field_simp
  -- Fast sum: either `L ≤ v_min` (empty) or `v_min < L` (dyadic shells `1, …, P`).
  by_cases hLv : L ≤ v_min
  · have hfast_empty : I.filter (fun i => v_min < u i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro hi
      exact (hu_le_L i (Finset.mem_filter.1 hi).1).trans hLv
    rw [hsplit, hfast_empty, Finset.sum_empty, add_zero]
    have hnn1 : 0 ≤ 4 * Real.exp (2 * ℓ * T) * L * τ := by positivity
    have hnn2 : 0 ≤ 8 * ℓ * T * R := by positivity
    have hnn3 : 0 ≤ 8 * Real.exp (2 * ℓ * T) * R *
        (Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2)) : ℝ) := by positivity
    linarith
  · push Not at hLv
    have hL_pos : 0 < L := lt_trans hv_pos hLv
    have hratio_gt : 1 < L * T / R := by
      have : v_min < L := hLv
      dsimp [v_min] at this
      rwa [one_lt_div hR, ← div_lt_iff₀ hT]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_pos : 0 < Real.log (L * T / R) / Real.log 2 :=
      div_pos (Real.log_pos hratio_gt) hlog2_pos
    set P : ℕ := Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2))
    have hP_eq : P = Nat.ceil (Real.log (L * T / R) / Real.log 2) := by
      dsimp [P]; rw [max_eq_right hlog_pos.le]
    have hP_pos : 1 ≤ P := by
      rw [hP_eq]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hlog_pos).ne'
    have hP_ge : Real.log (L * T / R) / Real.log 2 ≤ (P : ℝ) := by
      rw [hP_eq]; exact Nat.le_ceil _
    have hP_lt : ((P : ℝ) - 1) < Real.log (L * T / R) / Real.log 2 := by
      rw [hP_eq]
      have h := Nat.ceil_lt_add_one hlog_pos.le
      linarith
    have hL_le_pow : L ≤ (2 : ℝ) ^ P * v_min := by
      have h1 : Real.log (L * T / R) ≤ (P : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).1 hP_ge
      have h2 : L * T / R ≤ (2 : ℝ) ^ P := by
        calc L * T / R
            = Real.exp (Real.log (L * T / R)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((P : ℝ) * Real.log 2) := Real.exp_le_exp.2 h1
          _ = (2 : ℝ) ^ P := by
            rw [mul_comm (P : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      have h3 : L / v_min = L * T / R := by dsimp [v_min]; field_simp
      rw [← h3, div_le_iff₀ hv_pos] at h2
      exact h2
    have hpow_lt_2L : (2 : ℝ) ^ P * v_min < 2 * L := by
      have h1 : ((P : ℝ) - 1) * Real.log 2 < Real.log (L * T / R) := (lt_div_iff₀ hlog2_pos).1 hP_lt
      have h2 : (2 : ℝ) ^ (P - 1) < L * T / R := by
        have hP1 : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hP_pos
        calc (2 : ℝ) ^ (P - 1)
            = Real.exp (((P - 1 : ℕ) : ℝ) * Real.log 2) := by
              rw [mul_comm ((P - 1 : ℕ) : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                Real.rpow_natCast]
          _ = Real.exp (((P : ℝ) - 1) * Real.log 2) := by rw [hP1]
          _ < Real.exp (Real.log (L * T / R)) := Real.exp_lt_exp.2 h1
          _ = L * T / R := Real.exp_log (by positivity)
      have hpow_eq : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]; ring
      have h3 : L / v_min = L * T / R := by dsimp [v_min]; field_simp
      rw [← h3, lt_div_iff₀ hv_pos] at h2
      rw [hpow_eq]
      linarith
    -- Cover fast indices by shells `1, …, P`.
    let shell : ℕ → Finset ℕ := fun p =>
      I.filter (fun i => (2 : ℝ) ^ (p - 1) * v_min < u i ∧ u i ≤ (2 : ℝ) ^ p * v_min)
    have hfast_sub : I.filter (fun i => v_min < u i) ⊆ (Finset.Icc 1 P).biUnion shell := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      have hhi : u i ≤ (2 : ℝ) ^ P * v_min :=
        (hu_le_L i (Finset.mem_filter.1 hi.1).1).trans hL_le_pow
      obtain ⟨p, hp, h1, h2⟩ := shell_mem_of_le P hi.2 hhi
      exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hi.1, h1, h2⟩⟩
    have hfast : ∑ i ∈ I.filter (fun i => v_min < u i), dseq U i ≤
        4 * Real.exp (2 * ℓ * T) * L * τ + 8 * ℓ * T * R +
          8 * Real.exp (2 * ℓ * T) * R * (P : ℝ) := by
      have h1 : ∑ i ∈ I.filter (fun i => v_min < u i), dseq U i ≤
          ∑ p ∈ Finset.Icc 1 P, ∑ i ∈ shell p, dseq U i :=
        (Finset.sum_le_sum_of_subset_of_nonneg hfast_sub fun _ _ _ => dist_nonneg).trans
          (sum_biUnion_le_nonneg (Finset.Icc 1 P) shell (fun i => dseq U i) fun _ => dist_nonneg)
      have h2 : ∑ p ∈ Finset.Icc 1 P, ∑ i ∈ shell p, dseq U i ≤
          ∑ p ∈ Finset.Icc 1 P,
            (Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * τ +
              8 * Real.exp (2 * ℓ * T) * R + 8 * ℓ * R ^ 2 / ((2 : ℝ) ^ p * v_min)) :=
        Finset.sum_le_sum fun p hp =>
          standing_shell_bound hS hNT hR hv_pos (Finset.mem_Icc.1 hp).1
      -- Split the RHS sum into three elementary sums.
      have hsum_split : ∑ p ∈ Finset.Icc 1 P,
            (Real.exp (2 * ℓ * T) * ((2 : ℝ) ^ p * v_min) * τ +
              8 * Real.exp (2 * ℓ * T) * R + 8 * ℓ * R ^ 2 / ((2 : ℝ) ^ p * v_min)) =
          (Real.exp (2 * ℓ * T) * v_min * τ) * (∑ p ∈ Finset.Icc 1 P, (2 : ℝ) ^ p) +
          (8 * Real.exp (2 * ℓ * T) * R) * (P : ℝ) +
          (8 * ℓ * R ^ 2 / v_min) * (∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun p _ => by ring
          · simp [mul_comm]
        · refine Finset.sum_congr rfl fun p _ => by ring
      have hA : (Real.exp (2 * ℓ * T) * v_min * τ) * (∑ p ∈ Finset.Icc 1 P, (2 : ℝ) ^ p) ≤
          4 * Real.exp (2 * ℓ * T) * L * τ := by
        have hsum2 := sum_pow_two_le P
        calc (Real.exp (2 * ℓ * T) * v_min * τ) * (∑ p ∈ Finset.Icc 1 P, (2 : ℝ) ^ p)
            ≤ (Real.exp (2 * ℓ * T) * v_min * τ) * (2 * (2 : ℝ) ^ P) :=
              mul_le_mul_of_nonneg_left hsum2 (by positivity)
          _ = 2 * Real.exp (2 * ℓ * T) * τ * ((2 : ℝ) ^ P * v_min) := by ring
          _ ≤ 2 * Real.exp (2 * ℓ * T) * τ * (2 * L) :=
              mul_le_mul_of_nonneg_left hpow_lt_2L.le (by positivity)
          _ = 4 * Real.exp (2 * ℓ * T) * L * τ := by ring
      have hC : (8 * ℓ * R ^ 2 / v_min) * (∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p) ≤
          8 * ℓ * T * R := by
        have hsum_inv := sum_inv_pow_two_le P
        have hcoef_eq : 8 * ℓ * R ^ 2 / v_min = 8 * ℓ * T * R := by
          dsimp [v_min]; field_simp
        rw [hcoef_eq]
        calc (8 * ℓ * T * R) * (∑ p ∈ Finset.Icc 1 P, (1 : ℝ) / (2 : ℝ) ^ p)
            ≤ (8 * ℓ * T * R) * 1 := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
          _ = 8 * ℓ * T * R := mul_one _
      linarith
    linarith

/-- **Lemma `l:rate-length` (i)** (open-ball form): specialization of `l_rate_length_ball` to
steps landing in the open ball `B_R(m) = {x | dist x m < R}` (no `τ ≤ 1` assumption). -/
theorem l_rate_length_openBall {φ : X → EReal} {ℓ τ T R : ℝ} {N : ℕ} {U : ℕ → X}
    (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ) (hw : MSConvex φ (-ℓ)) (hτ : 0 < τ)
    (hsmall : ℓ * τ ≤ 1 / 2) (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤)
    (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (m : X) (hR : 0 < R) :
    let L := slopeR φ (U 0)
    ∑ i ∈ (Finset.Icc 1 N).filter (fun i => dist (U i) m < R), dseq U i ≤
      4 * Real.exp (2 * ℓ * T) * L * τ +
        (Real.exp (2 * ℓ * T) + 8 * ℓ * T) * R +
        8 * Real.exp (2 * ℓ * T) * R *
          (Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2)) : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun i => dist (U i) m < R) ⊆
      (Finset.Icc 1 N).filter (fun i => dist (U i) m ≤ R) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, le_of_lt hi.2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => dist_nonneg).trans
    (l_rate_length_ball hbot hℓ hw hτ hsmall hsch hfin hT hNT m hR)

/-- `EStanding` specialization of `l_rate_length_ball`. -/
theorem l_rate_length_ball_of_eStanding {φ : X → EReal} {ℓ τ T R : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : EStanding φ ℓ τ N U) (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (m : X) (hR : 0 < R) :
    let L := slopeR φ (U 0)
    ∑ i ∈ (Finset.Icc 1 N).filter (fun i => dist (U i) m ≤ R), dseq U i ≤
      4 * Real.exp (2 * ℓ * T) * L * τ +
        (Real.exp (2 * ℓ * T) + 8 * ℓ * T) * R +
        8 * Real.exp (2 * ℓ * T) * R *
          (Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2)) : ℝ) :=
  l_rate_length_ball hS.neverBot hS.ell_nonneg hS.weak hS.tau_pos hS.small hS.scheme hS.slope_fin
    hT hNT m hR

/-- `EStanding` specialization of `l_rate_length_openBall`. -/
theorem l_rate_length_openBall_of_eStanding {φ : X → EReal} {ℓ τ T R : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : EStanding φ ℓ τ N U) (hT : 0 < T) (hNT : (N : ℝ) * τ ≤ T) (m : X) (hR : 0 < R) :
    let L := slopeR φ (U 0)
    ∑ i ∈ (Finset.Icc 1 N).filter (fun i => dist (U i) m < R), dseq U i ≤
      4 * Real.exp (2 * ℓ * T) * L * τ +
        (Real.exp (2 * ℓ * T) + 8 * ℓ * T) * R +
        8 * Real.exp (2 * ℓ * T) * R *
          (Nat.ceil (max 0 (Real.log (L * T / R) / Real.log 2)) : ℝ) :=
  l_rate_length_openBall hS.neverBot hS.ell_nonneg hS.weak hS.tau_pos hS.small hS.scheme
    hS.slope_fin hT hNT m hR

end CurvatureSign
