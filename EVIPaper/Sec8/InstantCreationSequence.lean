module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Scalar recursion for the positive-time density bound

The recursion in E6 Proposition 4.3(3) determines the limit of the discrete
density bound as the time step goes to zero. Proofs by antigravity. Canonical
integration and the telescoping Cesàro argument by codex.
-/

@[expose] public section

noncomputable section
namespace EVIPaper.E6

open Filter Real Set Topology

/-- `[scalar]` Auxiliary map `y ↦ y * (1 - 1 / y) ^ (2 * (1 - q))` governing the Proposition 4.3(3)
discrete instant-creation recursion `u_{n+1} (1 - 1 / u_{n+1})^{2(1-q)} = u_n`. -/
def instantCreationMap (q y : ℝ) : ℝ :=
  y * (1 - 1 / y) ^ (2 * (1 - q))

private theorem instantCreationMap_strictMonoOn {q : ℝ} (hq1 : q < 1) :
    StrictMonoOn (instantCreationMap q) (Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hα : 0 < 2 * (1 - q) := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy_pos : 0 < y := hx_pos.trans hxy
  have h1x_nn : 0 ≤ 1 - 1 / x := by
    have : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx_pos.le
    linarith
  have h1xy : 1 - 1 / x < 1 - 1 / y := by
    have : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx_pos hxy
    linarith
  have hpow_lt : (1 - 1 / x) ^ (2 * (1 - q)) < (1 - 1 / y) ^ (2 * (1 - q)) :=
    Real.rpow_lt_rpow h1x_nn h1xy hα
  unfold instantCreationMap
  calc
    x * (1 - 1 / x) ^ (2 * (1 - q))
        < x * (1 - 1 / y) ^ (2 * (1 - q)) := mul_lt_mul_of_pos_left hpow_lt hx_pos
    _ < y * (1 - 1 / y) ^ (2 * (1 - q)) :=
          mul_lt_mul_of_pos_right hxy (Real.rpow_pos_of_pos (lt_of_le_of_lt h1x_nn h1xy) _)

private theorem instantCreationMap_continuousOn {q : ℝ} (hq1 : q < 1) :
    ContinuousOn (instantCreationMap q) (Ici (1 : ℝ)) := by
  have hα : 0 < 2 * (1 - q) := by linarith
  have hbase : ContinuousOn (fun y : ℝ ↦ 1 - 1 / y) (Ici (1 : ℝ)) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun y hy ↦
      (lt_of_lt_of_le zero_lt_one hy).ne')
  have hpow : ContinuousOn (fun y : ℝ ↦ (1 - 1 / y) ^ (2 * (1 - q))) (Ici (1 : ℝ)) :=
    ContinuousOn.rpow_const hbase fun _ _ ↦ Or.inr hα.le
  exact continuousOn_id.mul hpow

/-- `[scalar]` For `q < 1` and every `x > 0`, there is a unique `y > 1` solving
`y * (1 - 1 / y) ^ (2 * (1 - q)) = x`. -/
theorem existsUnique_instantCreationNext {q x : ℝ} (hq1 : q < 1) (hx : 0 < x) :
    ∃! y : ℝ, 1 < y ∧ instantCreationMap q y = x := by
  have hα : 0 < 2 * (1 - q) := by linarith
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * (1 - q)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  let B : ℝ := max 2 (x / (1 / 2 : ℝ) ^ (2 * (1 - q)))
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hf1 : instantCreationMap q 1 = 0 := by
    unfold instantCreationMap
    simp [Real.zero_rpow hα.ne']
  have hfB : x ≤ instantCreationMap q B := by
    have hB_pos : 0 < B := by linarith
    have h1B : (1 / 2 : ℝ) ≤ 1 - 1 / B := by
      have : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hB2
      linarith
    have hpow : (1 / 2 : ℝ) ^ (2 * (1 - q)) ≤ (1 - 1 / B) ^ (2 * (1 - q)) :=
      Real.rpow_le_rpow (by norm_num) h1B hα.le
    have hB_ge : x / (1 / 2 : ℝ) ^ (2 * (1 - q)) ≤ B := le_max_right _ _
    have hx_le : x ≤ B * (1 / 2 : ℝ) ^ (2 * (1 - q)) :=
      (div_le_iff₀ hhalf_pos).mp hB_ge
    unfold instantCreationMap
    exact hx_le.trans (mul_le_mul_of_nonneg_left hpow hB_pos.le)
  have hcont : ContinuousOn (instantCreationMap q) (Icc 1 B) :=
    (instantCreationMap_continuousOn hq1).mono Icc_subset_Ici_self
  have hx_mem : x ∈ Icc (instantCreationMap q 1) (instantCreationMap q B) := by
    rw [hf1]
    exact ⟨hx.le, hfB⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hB1 hcont hx_mem
  have hy_gt1 : 1 < y := by
    rcases hy_mem.1.eq_or_lt with rfl | hlt
    · linarith [hf1, hy_eq]
    · exact hlt
  refine ⟨y, ⟨hy_gt1, hy_eq⟩, fun z hz ↦ ?_⟩
  exact (instantCreationMap_strictMonoOn hq1).injOn hz.1.le hy_gt1.le (hz.2.trans hy_eq.symm)

/-- `[scalar]` Single-step update `x ↦ u_{n+1}` of the Proposition 4.3(3) recursion. -/
def instantCreationNext (q x : ℝ) : ℝ :=
  if h : q < 1 ∧ 0 < x then (existsUnique_instantCreationNext h.1 h.2).exists.choose else x + 1

private theorem instantCreationNext_spec {q x : ℝ} (hq1 : q < 1) (hx : 0 < x) :
    1 < instantCreationNext q x ∧ instantCreationMap q (instantCreationNext q x) = x := by
  unfold instantCreationNext
  rw [dite_eq_left ⟨hq1, hx⟩]
  exact (existsUnique_instantCreationNext hq1 hx).exists.choose_spec

/-- `[scalar]` Proposition 4.3(3) discrete instant-creation sequence `(u_n)_{n ≥ 1}`:
`u 1 = 1` and `u (n + 1) * (1 - 1 / u (n + 1)) ^ (2 * (1 - q)) = u n` for all `n ≥ 1`
(with `u 0 = 0` by convention). -/
def instantCreationSeq (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => instantCreationNext q (instantCreationSeq q (n + 1))

private theorem cesaro_of_diff_tendsto {a : ℕ → ℝ} {L : ℝ}
    (hdiff : Tendsto (fun n : ℕ ↦ a (n + 1) - a n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ a n / (n : ℝ)) atTop (𝓝 L) := by
  have havg := hdiff.cesaro
  simp only [Finset.sum_range_sub] at havg
  have hoff : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * a 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (a 0)
  simpa only [← mul_add, sub_add_cancel, add_zero, div_eq_inv_mul] using havg.add hoff

/-- `[scalar]` **Proposition 4.3(3) recursion and asymptotics (`E6.md` §4.4bis).**
For every `q < 1`, the sequence `u := instantCreationSeq q` satisfies:
1. `u 1 = 1`;
2. `∀ n ≥ 1, 1 < u (n + 1)`, `u (n + 1) * (1 - 1 / u (n + 1)) ^ (2 * (1 - q)) = u n`, and
   `u n < u (n + 1)`;
3. `Tendsto u atTop atTop`;
4. `Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 (2 * (1 - q)))`;
5. `Tendsto (fun n ↦ u n / (n : ℝ)) atTop (𝓝 (2 * (1 - q)))`. -/
theorem instantCreationSeq_spec {q : ℝ} (hq1 : q < 1) :
    let u := instantCreationSeq q
    u 1 = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        1 < u (n + 1) ∧ u (n + 1) * (1 - 1 / u (n + 1)) ^ (2 * (1 - q)) = u n ∧
          u n < u (n + 1)) ∧
      Tendsto u atTop atTop ∧
      Tendsto (fun n : ℕ ↦ u (n + 1) - u n) atTop (𝓝 (2 * (1 - q))) ∧
      Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 (2 * (1 - q))) := by
  intro u
  have hα : 0 < 2 * (1 - q) := by linarith
  have hu1 : u 1 = 1 := rfl
  have hpos_all : ∀ n : ℕ, 1 ≤ n → 1 ≤ u n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m with
    | zero => simp [u, instantCreationSeq]
    | succ m ih =>
      have hpos_prev : 0 < u (m + 1) := lt_of_lt_of_le zero_lt_one ih
      have hspec := instantCreationNext_spec hq1 hpos_prev
      change 1 ≤ instantCreationNext q (u (m + 1))
      exact hspec.1.le
  have hstep : ∀ n : ℕ, 1 ≤ n →
      1 < u (n + 1) ∧ u (n + 1) * (1 - 1 / u (n + 1)) ^ (2 * (1 - q)) = u n ∧
        u n < u (n + 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hpos_prev : 0 < u (m + 1) := lt_of_lt_of_le zero_lt_one (hpos_all (m + 1) (Nat.succ_pos m))
    have hspec := instantCreationNext_spec hq1 hpos_prev
    have hrec_eq : u (m + 1 + 1) = instantCreationNext q (u (m + 1)) := rfl
    rw [hrec_eq]
    have hlt1 : 1 - 1 / instantCreationNext q (u (m + 1)) < 1 := by
      have : 0 < 1 / instantCreationNext q (u (m + 1)) :=
        one_div_pos.mpr (zero_lt_one.trans hspec.1)
      linarith
    have h0lt : 0 < 1 - 1 / instantCreationNext q (u (m + 1)) := by
      have : 1 / instantCreationNext q (u (m + 1)) < 1 :=
        (div_lt_one (zero_lt_one.trans hspec.1)).mpr hspec.1
      linarith
    have hpow_lt1 : (1 - 1 / instantCreationNext q (u (m + 1))) ^ (2 * (1 - q)) < 1 :=
      Real.rpow_lt_one h0lt.le hlt1 hα
    have hstrict : u (m + 1) < instantCreationNext q (u (m + 1)) := by
      calc
        u (m + 1) = instantCreationNext q (u (m + 1)) *
            (1 - 1 / instantCreationNext q (u (m + 1))) ^ (2 * (1 - q)) := hspec.2.symm
        _ < instantCreationNext q (u (m + 1)) * 1 :=
              mul_lt_mul_of_pos_left hpow_lt1 (zero_lt_one.trans hspec.1)
        _ = instantCreationNext q (u (m + 1)) := mul_one _
    exact ⟨hspec.1, hspec.2, hstrict⟩
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rcases n with _ | n
    · simp [u, instantCreationSeq]
    · exact (hstep (n + 1) (Nat.succ_pos n)).2.2.le
  -- Unboundedness: if `u` were bounded above, its limit `L > 1` would satisfy `f L = L`, contradiction
  have hunbdd : Tendsto u atTop atTop := by
    by_contra hnot
    have hbdd : BddAbove (range u) := by
      by_contra hnb
      apply hnot
      rw [tendsto_atTop_atTop]
      intro b
      have hex : ∃ n : ℕ, b ≤ u n := by
        by_contra hall
        push Not at hall
        exact hnb ⟨b, by rintro _ ⟨n, rfl⟩; exact (hall n).le⟩
      obtain ⟨N, hN⟩ := hex
      exact ⟨N, fun n hn ↦ hN.trans (hmono hn)⟩
    let L : ℝ := ⨆ n, u n
    have hL : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hL_gt1 : 1 < L := by
      have h2_gt1 : 1 < u 2 := (hstep 1 le_rfl).1
      exact h2_gt1.trans_le (le_ciSup hbdd 2)
    have hL_shift : Tendsto (fun n : ℕ ↦ u (n + 1)) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hL
    have hf_cont : ContinuousAt (instantCreationMap q) L :=
      (instantCreationMap_continuousOn hq1).continuousAt (Ici_mem_nhds hL_gt1)
    have hf_lim : Tendsto (fun n : ℕ ↦ instantCreationMap q (u (n + 1))) atTop
        (𝓝 (instantCreationMap q L)) := hf_cont.tendsto.comp hL_shift
    have hf_ev : (fun n : ℕ ↦ instantCreationMap q (u (n + 1))) =ᶠ[atTop] u := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hstep n hn).2.1
    have hL_eq : instantCreationMap q L = L :=
      tendsto_nhds_unique (hf_lim.congr' hf_ev) hL
    have h0lt : 0 < 1 - 1 / L := by
      have : 1 / L < 1 := (div_lt_one (zero_lt_one.trans hL_gt1)).mpr hL_gt1
      linarith
    have hlt1 : 1 - 1 / L < 1 := by
      have : 0 < 1 / L := one_div_pos.mpr (zero_lt_one.trans hL_gt1)
      linarith
    have hpow_lt : (1 - 1 / L) ^ (2 * (1 - q)) < 1 := Real.rpow_lt_one h0lt.le hlt1 hα
    have hlt_L : instantCreationMap q L < L := by
      unfold instantCreationMap
      have h1 := mul_lt_mul_of_pos_left hpow_lt (zero_lt_one.trans hL_gt1)
      simpa only [mul_one] using h1
    exact hlt_L.ne hL_eq
  -- Asymptotic increment `u (n + 1) - u n → 2 * (1 - q)` via derivative of `(1 - t) ^ (2(1-q))` at `0`
  have hdiff : Tendsto (fun n : ℕ ↦ u (n + 1) - u n) atTop (𝓝 (2 * (1 - q))) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (2 * (1 - q))) (-(2 * (1 - q))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) 0 :=
        (hasDerivAt_id' (0 : ℝ)).const_sub 1
      have h2 := h1.rpow_const (p := 2 * (1 - q)) (Or.inl (by norm_num : (1 : ℝ) - 0 ≠ 0))
      simpa [Real.one_rpow] using h2
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv)
    have hslope_neg : Tendsto (fun t : ℝ ↦ (1 - (1 - t) ^ (2 * (1 - q))) / t) (𝓝[≠] 0)
        (𝓝 (2 * (1 - q))) := by
      have h := hslope.neg
      have heq : (fun t : ℝ ↦ -(t⁻¹ • ((1 - (0 + t)) ^ (2 * (1 - q)) - (1 - 0) ^ (2 * (1 - q))))) =
          fun t : ℝ ↦ (1 - (1 - t) ^ (2 * (1 - q))) / t := by
        funext t
        simp only [zero_add, sub_zero, Real.one_rpow, smul_eq_mul]
        ring
      rw [heq, neg_neg] at h
      exact h
    have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / u (n + 1)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hshift : Tendsto (fun n : ℕ ↦ u (n + 1)) atTop atTop :=
          (tendsto_add_atTop_iff_nat 1).mpr hunbdd
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hshift
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact (one_div_pos.mpr (zero_lt_one.trans (hstep n hn).1)).ne'
    have hcomp := hslope_neg.comp hinv_lim
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < u (n + 1) := zero_lt_one.trans (hstep n hn).1
    have hrec := (hstep n hn).2.1
    change (1 - (1 - 1 / u (n + 1)) ^ (2 * (1 - q))) / (1 / u (n + 1)) = u (n + 1) - u n
    rw [← hrec]
    field_simp [hpos.ne']
  exact ⟨hu1, hstep, hunbdd, hdiff, cesaro_of_diff_tendsto hdiff⟩

/-- `[scalar]` **Proposition 4.3(3) continuous-time limit `1 / (2 * τ̃_k * u_{k+1}) → 1 / (4(1-q)t)`**
for `τ_k = t / (k + 1)` and `τ̃_k = τ_k * (1 - D * τ_k / 3)` (`t > 0`, `q < 1`, any `D : ℝ`). -/
theorem instantCreation_time_limit {q t : ℝ} (hq1 : q < 1) (ht : 0 < t) (D : ℝ) :
    let τ : ℕ → ℝ := fun k ↦ t / ((k : ℝ) + 1)
    let τ_tilde : ℕ → ℝ := fun k ↦ τ k * (1 - D * τ k / 3)
    Tendsto (fun k : ℕ ↦ 1 / (2 * τ_tilde k * instantCreationSeq q (k + 1))) atTop
      (𝓝 (1 / (4 * (1 - q) * t))) := by
  intro τ τ_tilde
  have hcesaro : Tendsto (fun k : ℕ ↦ instantCreationSeq q (k + 1) / ((k + 1 : ℕ) : ℝ))
      atTop (𝓝 (2 * (1 - q))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (instantCreationSeq_spec hq1).2.2.2.2
  have hτ_zero : Tendsto τ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [τ, div_eq_mul_inv, mul_zero] using h1.const_mul t
  have hcorr : Tendsto (fun k : ℕ ↦ 1 - D * τ k / 3) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((hτ_zero.const_mul D).div_const 3)
    simpa only [mul_zero, zero_div, sub_zero] using h
  have hden : Tendsto (fun k : ℕ ↦ 2 * τ_tilde k * instantCreationSeq q (k + 1)) atTop
      (𝓝 (4 * (1 - q) * t)) := by
    have hprod := ((hcorr.const_mul (2 * t)).mul hcesaro)
    have hval : 2 * t * 1 * (2 * (1 - q)) = 4 * (1 - q) * t := by ring
    rw [hval] at hprod
    refine hprod.congr fun k ↦ ?_
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [τ_tilde, τ]
    push_cast
    field_simp [hk_ne]
  have h4_pos : 0 < 4 * (1 - q) * t := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    positivity
  simpa only [one_div] using hden.inv₀ h4_pos.ne'

end EVIPaper.E6
