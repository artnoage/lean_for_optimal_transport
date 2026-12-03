module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Comparison
public import GradientFlows.Ch4.ResidualIntegrals

/-!
# AGS Section 4.4.2: optimal residual and defect bounds for `λ ≠ 0` (Propositions 4.4.4 and 4.4.5)

Formalises `AGS-4.4.4` (Proposition 4.4.4, pp. 99–100, `λ < 0`) and `AGS-4.4.5` (Proposition 4.4.5,
pp. 100–102, `λ > 0`), together with the shared cell-splitting estimate (4.4.13)–(4.4.14) and the
`λ > 0` weighted quadratic-defect bounds needed for `exp_sqrt_bilinearDistSq_diag_le_of_le`.

## Main theorems
* `GradientFlows.residualSup_le_of_cell_split` — AGS (4.4.13a)–(4.4.13c).
* `GradientFlows.IsDiscreteSolution.integral_exp_posPart_residual_cell_le_slope` — AGS (4.4.14).
* `GradientFlows.IsDiscreteSolution.residualSup_le_of_neg` — **Proposition 4.4.4, (4.4.15)** (`λ < 0`).
* `GradientFlows.IsDiscreteSolution.integral_exp_interpStepDist_sq_le_of_neg`,
  `GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_neg` —
  **Proposition 4.4.4, (4.4.16)** (`λ < 0`).
* `GradientFlows.IsDiscreteSolution.residualSup_le_of_pos` — **Proposition 4.4.5, (4.4.19)** (`λ > 0`).
* `GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_pos`,
  `GradientFlows.IsDiscreteSolution.integral_exp_interpStepDist_le_of_pos` —
  **Proposition 4.4.5, (4.4.20)** (`λ > 0`).
* `GradientFlows.IsDiscreteSolution.residualSup_le_slope_of_pos` —
  **Proposition 4.4.5, (4.4.21)** (`λ > 0`).
* `GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_slope_of_pos` —
  **Proposition 4.4.5, (4.4.22)** (`λ > 0`).
* `GradientFlows.IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_of_pos`,
  `GradientFlows.IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_slope_of_pos` —
  weighted `λ (1 − ℓ_τ) d²(Ū_τ, U̲_τ)` bounds for `λ > 0`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

/-! ### Discrete exponent and cell-splitting helpers -/

section Helpers

variable {X : Type*} [MetricSpace X]

/-- Admissibility of every step follows from `1 + λ |τ| > 0`. -/
theorem one_add_mul_step_pos {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh) (n : ℕ) :
    0 < 1 + lam * P.step n := by
  have h1 := P.step_pos n
  have h2 := P.step_le_mesh n
  rcases le_or_gt 0 lam with hlam | hlam <;> nlinarith

/-- `λ_τ ≤ λ` whenever `1 + λ |τ| > 0`. -/
theorem lamTau_le {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh) :
    lamTau lam P ≤ lam :=
  (lamTau_le_log_div_step hmesh 0).1.trans (lamTau_le_log_div_step hmesh 0).2

/-- `λ_τ ≤ 0` when `λ ≤ 0` and `1 + λ |τ| > 0`. -/
theorem lamTau_nonpos {lam : ℝ} {P : Partition} (hlam : lam ≤ 0) (hmesh : 0 < 1 + lam * P.mesh) :
    lamTau lam P ≤ 0 :=
  (lamTau_le hmesh).trans hlam

/-- `0 ≤ λ_τ` when `0 ≤ λ`. -/
theorem lamTau_nonneg {lam : ℝ} {P : Partition} (hlam : 0 ≤ lam) :
    0 ≤ lamTau lam P :=
  div_nonneg (Real.log_nonneg (by nlinarith [P.mesh_pos])) P.mesh_pos.le

/-- `exp (λ_τ τ_n) ≤ 1 + λ τ_n` (rearranged AGS (3.4.10)). -/
theorem exp_lamTau_step_le {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh) (n : ℕ) :
    Real.exp (lamTau lam P * P.step n) ≤ 1 + lam * P.step n := by
  have h1 := inv_one_add_le_exp_neg_lamTau hmesh n
  have hadm := one_add_mul_step_pos hmesh n
  rw [Real.exp_neg] at h1
  exact (inv_le_inv₀ hadm (Real.exp_pos _)).1 h1

/-- `exp (2 λ_τ t_{n+1}) / (1 + λ τ_n)² ≤ exp (2 λ_τ t_n)`. -/
theorem exp_two_lamTau_t_succ_div_sq_le {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (n : ℕ) :
    Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ^ 2 ≤
      Real.exp (2 * lamTau lam P * P.t n) := by
  have hadm := one_add_mul_step_pos hmesh n
  have hstep := exp_lamTau_step_le hmesh n
  have hsq : Real.exp (2 * lamTau lam P * P.step n) ≤ (1 + lam * P.step n) ^ 2 := by
    have heq : Real.exp (2 * lamTau lam P * P.step n) =
        Real.exp (lamTau lam P * P.step n) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 2
  rw [div_le_iff₀ (sq_pos_of_pos hadm), P.t_succ n, mul_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le

/-- `exp (λ_τ t_{n+1}) / (1 + λ τ_n) ≤ exp (λ_τ t_n)`. -/
theorem exp_lamTau_t_succ_div_le {lam : ℝ} {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (n : ℕ) :
    Real.exp (lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ≤
      Real.exp (lamTau lam P * P.t n) := by
  have hadm := one_add_mul_step_pos hmesh n
  rw [div_le_iff₀ hadm, P.t_succ n, mul_add, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (exp_lamTau_step_le hmesh n) (Real.exp_pos _).le

/-- Real-valued monotonicity of `n ↦ exp (λ_τ t_n) |∂φ|(U n)` when `|∂φ|(U 0) < ∞`. -/
theorem antitone_exp_mul_metricSlope_toReal {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {P : Partition}
    (hmesh : 0 < 1 + lam * P.mesh) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) (hfin0 : metricSlope φ (U 0) ≠ ⊤) :
    (∀ n, metricSlope φ (U n) ≠ ⊤) ∧
      Antitone (fun n : ℕ => Real.exp (lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal) := by
  have hanti := antitone_exp_mul_metricSlope_discrete hnb hconv hmesh hU hU0
  have hfin : ∀ n, metricSlope φ (U n) ≠ ⊤ := by
    intro n
    have hle := hanti (Nat.zero_le n)
    dsimp only at hle
    rw [P.t_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hle
    intro htop
    rw [htop, EReal.toENNReal_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'] at hle
    exact hfin0 (EReal.toENNReal_eq_top_iff.1 (top_unique hle))
  refine ⟨hfin, fun m n hmn => ?_⟩
  have hle := hanti hmn
  dsimp only at hle ⊢
  rw [EReal.toENNReal_of_ne_top (hfin m), EReal.toENNReal_of_ne_top (hfin n),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hle
  have hnn : 0 ≤ Real.exp (lamTau lam P * P.t m) * (metricSlope φ (U m)).toReal :=
    mul_nonneg (Real.exp_pos _).le (EReal.toReal_nonneg (metricSlope_nonneg φ _))
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hle

/-- Real-valued monotonicity of `n ↦ exp (2 λ_τ t_n) |∂φ|²(U n)` when `|∂φ|(U 0) < ∞`. -/
theorem antitone_exp_two_mul_metricSlope_sq {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) {P : Partition}
    (hmesh : 0 < 1 + lam * P.mesh) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) (hfin0 : metricSlope φ (U 0) ≠ ⊤) :
    Antitone (fun n : ℕ => Real.exp (2 * lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal ^ 2) := by
  have h1 := (antitone_exp_mul_metricSlope_toReal hnb hconv hmesh hU hU0 hfin0).2
  intro m n hmn
  have hstep := h1 hmn
  have hnn : 0 ≤ Real.exp (lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal :=
    mul_nonneg (Real.exp_pos _).le (EReal.toReal_nonneg (metricSlope_nonneg φ _))
  have hsq := pow_le_pow_left₀ hnn hstep 2
  have heq : ∀ k, (Real.exp (lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal) ^ 2 =
      Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2 := fun k => by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rwa [heq n, heq m] at hsq

/-- **AGS (4.4.13a)–(4.4.13c):** cell-splitting bound for the weighted residual supremum `R_τ(T)`.
If `0 ≤ T ≤ P.t N` and for every `m < N` the sum of full cells `0..m-1` plus the positive part on
cell `m` is at most `B` (with `0 ≤ B`), then `R_τ(T) ≤ B`. -/
theorem residualSup_le_of_cell_split (P : Partition) (φ : X → EReal) (U : ℕ → X) (mu : ℝ)
    {T B : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) (hB : 0 ≤ B)
    (hcell : ∀ m < N,
      (∑ k ∈ Finset.range m,
          ∫ r in P.t k..P.t (k + 1), Real.exp (2 * mu * r) * residual P φ U r) +
        (∫ r in P.t m..P.t (m + 1), Real.exp (2 * mu * r) * max (residual P φ U r) 0) ≤ B) :
    residualSup P φ U mu T ≤ B := by
  refine csSup_le ((nonempty_Icc.2 hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hB
  · set m := P.index t - 1
    have hmem : t ∈ Ioc (P.t m) (P.t (m + 1)) := by
      have h1 := P.mem_Ioc_index_of_pos ht_pos
      have h2 := P.index_eq_sub_one_add_one ht_pos
      rwa [h2] at h1
    have hmN : m < N := by
      have hle : P.index t ≤ N := P.index_le_of_le_t (ht.2.trans hTN)
      have h2 := P.index_eq_sub_one_add_one ht_pos
      omega
    have hint_all : ∀ k, IntervalIntegrable
        (fun r => Real.exp (2 * mu * r) * residual P φ U r) volume (P.t k) (P.t (k + 1)) := by
      intro k
      have hi := intervalIntegrable_exp_mul_residual P φ U (2 * mu) (P.t_nonneg (k + 1))
      refine hi.mono_set ?_
      rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
      exact Icc_subset_Icc (P.t_nonneg k) le_rfl
    have hsplit : ∫ r in (0 : ℝ)..t, Real.exp (2 * mu * r) * residual P φ U r =
        (∫ r in (0 : ℝ)..P.t m, Real.exp (2 * mu * r) * residual P φ U r) +
          (∫ r in P.t m..t, Real.exp (2 * mu * r) * residual P φ U r) := by
      have hi0 : IntervalIntegrable (fun r => Real.exp (2 * mu * r) * residual P φ U r)
          volume 0 (P.t m) :=
        intervalIntegrable_exp_mul_residual P φ U (2 * mu) (P.t_nonneg m)
      have him : IntervalIntegrable (fun r => Real.exp (2 * mu * r) * residual P φ U r)
          volume (P.t m) t := by
        refine (hint_all m).mono_set ?_
        rw [uIcc_of_le hmem.1.le, uIcc_of_le (P.t_strictMono (Nat.lt_succ_self m)).le]
        exact Icc_subset_Icc_right hmem.2
      exact (intervalIntegral.integral_add_adjacent_intervals hi0 him).symm
    have hsum_eq : ∫ r in (0 : ℝ)..P.t m, Real.exp (2 * mu * r) * residual P φ U r =
        ∑ k ∈ Finset.range m,
          ∫ r in P.t k..P.t (k + 1), Real.exp (2 * mu * r) * residual P φ U r := by
      rw [← P.t_zero]
      exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
    have hpos_int : IntervalIntegrable
        (fun r => Real.exp (2 * mu * r) * max (residual P φ U r) 0) volume (P.t m) (P.t (m + 1)) := by
      have hab : P.t m ≤ P.t (m + 1) := (P.t_strictMono (Nat.lt_succ_self m)).le
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hint_all m)
      have h2 : IntegrableOn (fun r => max (Real.exp (2 * mu * r) * residual P φ U r) 0)
          (Ioc (P.t m) (P.t (m + 1))) volume := h1.sup integrableOn_zero
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_
      refine h2.congr_fun (fun r _ => ?_) measurableSet_Ioc
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    have hlast : ∫ r in P.t m..t, Real.exp (2 * mu * r) * residual P φ U r ≤
        ∫ r in P.t m..P.t (m + 1), Real.exp (2 * mu * r) * max (residual P φ U r) 0 := by
      have hsub : uIcc (P.t m) t ⊆ uIcc (P.t m) (P.t (m + 1)) := by
        rw [uIcc_of_le hmem.1.le, uIcc_of_le (P.t_strictMono (Nat.lt_succ_self m)).le]
        exact Icc_subset_Icc_right hmem.2
      have hle1 : ∫ r in P.t m..t, Real.exp (2 * mu * r) * residual P φ U r ≤
          ∫ r in P.t m..t, Real.exp (2 * mu * r) * max (residual P φ U r) 0 := by
        refine intervalIntegral.integral_mono_on hmem.1.le ((hint_all m).mono_set hsub)
          (hpos_int.mono_set hsub) fun r _ => ?_
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
      have hle2 : ∫ r in P.t m..t, Real.exp (2 * mu * r) * max (residual P φ U r) 0 ≤
          ∫ r in P.t m..P.t (m + 1), Real.exp (2 * mu * r) * max (residual P φ U r) 0 :=
        intervalIntegral.integral_mono_interval le_rfl hmem.1.le hmem.2
          (ae_of_all _ fun r => mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) hpos_int
      exact hle1.trans hle2
    rw [hsplit, hsum_eq]
    exact (add_le_add le_rfl hlast).trans (hcell m hmN)

/-- **AGS (4.4.14):** on cell `n`, for any `μ : ℝ` and `U n ∈ D(|∂φ|)`,
`∫_{t_n}^{t_{n+1}} e^{2 μ r} (R_τ(r))⁺ dr ≤ τ_{n+1}² max(e^{2 μ t_n}, e^{2 μ t_{n+1}}) / (2 (1 + λ τ_{n+1})) |∂φ|²(U n)`. -/
theorem IsDiscreteSolution.integral_exp_posPart_residual_cell_le_slope {φ : X → EReal} {lam : ℝ}
    {P : Partition} (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (hP : ∀ k, 0 < 1 + lam * P.step k)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ}
    (hn : U n ∈ dom φ) (hfin : metricSlope φ (U n) ≠ ⊤) (mu : ℝ) :
    ∫ r in P.t n..P.t (n + 1), Real.exp (2 * mu * r) * max (residual P φ U r) 0 ≤
      P.step n ^ 2 * (max (Real.exp (2 * mu * P.t n)) (Real.exp (2 * mu * P.t (n + 1))) /
        (2 * (1 + lam * P.step n))) * (metricSlope φ (U n)).toReal ^ 2 := by
  have hτ := P.step_pos n
  have hadm := hP n
  have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
  let M : ℝ := max (Real.exp (2 * mu * P.t n)) (Real.exp (2 * mu * P.t (n + 1)))
  have hM_nn : 0 ≤ M := (Real.exp_pos _).le.trans (le_max_left _ _)
  let C : ℝ := P.step n / (1 + lam * P.step n) * (metricSlope φ (U n)).toReal ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hint_lhs : IntervalIntegrable (fun r => Real.exp (2 * mu * r) * max (residual P φ U r) 0)
      volume (P.t n) (P.t (n + 1)) := by
    have h1 := intervalIntegrable_exp_mul_residual P φ U (2 * mu) (P.t_nonneg (n + 1))
    have hsub : uIcc (P.t n) (P.t (n + 1)) ⊆ uIcc 0 (P.t (n + 1)) := by
      rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (n + 1))]
      exact Icc_subset_Icc (P.t_nonneg n) le_rfl
    have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (h1.mono_set hsub)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_
    refine IntegrableOn.congr_fun (h2.sup integrableOn_zero) (fun r _ => ?_) measurableSet_Ioc
    rw [Pi.sup_apply, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  have hint_rhs : IntervalIntegrable (fun r => (1 - P.ell r) * (M * C))
      volume (P.t n) (P.t (n + 1)) := by
    have h1 : IntervalIntegrable (fun r => (1 - (r - P.t n) / P.step n) * (M * C))
        volume (P.t n) (P.t (n + 1)) := (by fun_prop : Continuous _).intervalIntegrable _ _
    refine (intervalIntegrable_congr ?_).2 h1
    intro r hr
    rw [uIoc_of_le hab] at hr
    simp only [Partition.ell_of_mem_Ioc hr]
  calc
    ∫ r in P.t n..P.t (n + 1), Real.exp (2 * mu * r) * max (residual P φ U r) 0
      ≤ ∫ r in P.t n..P.t (n + 1), (1 - P.ell r) * (M * C) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_lhs hint_rhs fun r hr => ?_
        have hmem : r ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨hr.1, hr.2.le⟩
        have hℓ := P.ell_mem_Icc hmem
        have hres := IsDiscreteSolution.residual_le hlsc hnb hconv hP hU hn hfin hmem
        have hD_nn : 0 ≤ P.ell r * P.step n * discreteDerivSq P U n :=
          mul_nonneg (mul_nonneg hℓ.1 hτ.le) (div_nonneg (sq_nonneg _) (sq_nonneg _))
        have hpos_le : max (residual P φ U r) 0 ≤ (1 - P.ell r) * C := by
          refine max_le ?_ (mul_nonneg (by linarith [hℓ.2]) hC_nn)
          dsimp only [C]
          have heq : P.step n * (1 - P.ell r) / (1 + lam * P.step n) *
              (metricSlope φ (U n)).toReal ^ 2 =
              (1 - P.ell r) * (P.step n / (1 + lam * P.step n) *
                (metricSlope φ (U n)).toReal ^ 2) := by ring
          linarith
        have hexp_le : Real.exp (2 * mu * r) ≤ M := by
          rcases le_or_gt 0 mu with hmu | hmu
          · exact (Real.exp_le_exp.2 (by nlinarith [hr.2])).trans (le_max_right _ _)
          · exact (Real.exp_le_exp.2 (by nlinarith [hr.1])).trans (le_max_left _ _)
        calc Real.exp (2 * mu * r) * max (residual P φ U r) 0
            ≤ M * ((1 - P.ell r) * C) :=
              mul_le_mul hexp_le hpos_le (le_max_right _ _) hM_nn
          _ = (1 - P.ell r) * (M * C) := by ring
    _ = P.step n ^ 2 * (M / (2 * (1 + lam * P.step n))) * (metricSlope φ (U n)).toReal ^ 2 := by
        rw [intervalIntegral.integral_mul_const]
        have hm := P.integral_one_sub_ell_pow n 1
        norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
        rw [hm]
        dsimp only [C]
        field_simp

end Helpers

/-! ### AGS Proposition 4.4.4 (`λ < 0`) -/

section Proposition444

variable {X : Type*} [MetricSpace X]

/-- Elementary hyperbolic inequality: for `s ≥ 0`,
`2 s cosh (s / 2) ≤ sinh (3 s / 2) + sinh (s / 2)`. -/
private theorem two_mul_cosh_le_sinh_add {s : ℝ} (hs : 0 ≤ s) :
    2 * s * Real.cosh (s / 2) ≤ Real.sinh (3 * s / 2) + Real.sinh (s / 2) := by
  let g : ℝ → ℝ := fun x => Real.sinh (3 * x / 2) + Real.sinh (x / 2) - 2 * x * Real.cosh (x / 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x : ℝ, HasDerivAt g
      ((3 * Real.sinh x - x) * Real.sinh (x / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun r => 3 * r / 2) (3 / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 3).div_const 2
    have h2 : HasDerivAt (fun r => r / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have h3 : HasDerivAt (fun r => 2 * r) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hcomb := (h1.sinh.add h2.sinh).sub (h3.mul h2.cosh)
    refine hcomb.congr_deriv ?_
    -- Use `cosh (3 a) - cosh a = 2 sinh (2 a) sinh a` with `a = x / 2`.
    have htrig : Real.cosh (3 * x / 2) - Real.cosh (x / 2) =
        2 * Real.sinh x * Real.sinh (x / 2) := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, Real.sinh_eq]
      have he1 : Real.exp (3 * x / 2) = Real.exp x * Real.exp (x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(3 * x / 2)) = Real.exp (-x) * Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp x * Real.exp (-(x / 2)) = Real.exp (x / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have he4 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he1, he2]
      linarith [he3, he4]
    linarith
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hx
    rw [(hderiv x).deriv]
    have hsinh_ge : x ≤ Real.sinh x := by
      have hm : MonotoneOn (fun r => Real.sinh r - r) (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun r _ => (Real.continuous_sinh.sub continuous_id).continuousAt.continuousWithinAt)
          (fun r _ => ((Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)).differentiableAt.differentiableWithinAt)
          fun r _ => by
            have hd : HasDerivAt (fun t => Real.sinh t - t) (Real.cosh r - 1) r :=
              (Real.hasDerivAt_sinh r).sub (hasDerivAt_id r)
            rw [hd.deriv]
            linarith [Real.one_le_cosh r]
      have h0 : (0 : ℝ) ≤ Real.sinh x - x := by simpa using hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx_pos.le hx_pos.le
      linarith
    have hsinh_half : 0 ≤ Real.sinh (x / 2) := Real.sinh_nonneg_iff.2 (by linarith)
    exact mul_nonneg (by linarith) hsinh_half
  have hge := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- Key moment inequality for `s > 0`:
`∫_0^1 u e^{-2 s u} du ≥ e^{-s} ∫_0^1 (1 - u) e^{-2 s u} du`. -/
private theorem integral_u_exp_ge_exp_mul_one_sub {s : ℝ} (hs : 0 < s) :
    Real.exp (-s) * (∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-2 * s * u)) ≤
      ∫ u in (0 : ℝ)..1, u * Real.exp (-2 * s * u) := by
  have hs0 : s ≠ 0 := hs.ne'
  have hI0 : ∫ u in (0 : ℝ)..1, Real.exp (-2 * s * u) = (1 - Real.exp (-2 * s)) / (2 * s) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -Real.exp (-2 * s * u) / (2 * s))
      (f' := fun u : ℝ => Real.exp (-2 * s * u)) (a := 0) (b := 1)
      (fun u _ => by
        have hlin : HasDerivAt (fun r : ℝ => -2 * s * r) (-2 * s) u := by
          simpa using (hasDerivAt_id u).const_mul (-2 * s)
        convert hlin.exp.neg.div_const (2 * s) using 1
        field_simp)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    rw [h, mul_one, mul_zero, Real.exp_zero]
    ring
  have hI2 : ∫ u in (0 : ℝ)..1, u * Real.exp (-2 * s * u) =
      (1 - (1 + 2 * s) * Real.exp (-2 * s)) / (4 * s ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => -(2 * s * u + 1) * Real.exp (-2 * s * u) / (4 * s ^ 2))
      (f' := fun u : ℝ => u * Real.exp (-2 * s * u)) (a := 0) (b := 1)
      (fun u _ => by
        have h1 : HasDerivAt (fun r : ℝ => -(2 * s * r + 1)) (-(2 * s)) u :=
          (((hasDerivAt_id u).const_mul (2 * s)).add_const 1).neg |>.congr_deriv (by ring)
        have h2 : HasDerivAt (fun r : ℝ => -2 * s * r) (-2 * s) u := by
          simpa using (hasDerivAt_id u).const_mul (-2 * s)
        convert (h1.mul h2.exp).div_const (4 * s ^ 2) using 1
        field_simp
        ring)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    rw [h]
    simp only [mul_one, mul_zero, zero_add, Real.exp_zero]
    ring
  have hI1 : ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-2 * s * u) =
      (2 * s - 1 + Real.exp (-2 * s)) / (4 * s ^ 2) := by
    have hsub : (fun u : ℝ => (1 - u) * Real.exp (-2 * s * u)) =
        fun u => Real.exp (-2 * s * u) - u * Real.exp (-2 * s * u) := by
      ext u; ring
    rw [hsub, intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1), hI0, hI2]
    field_simp
    ring
  rw [hI1, hI2]
  rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity : 0 < 4 * s ^ 2)]
  -- Show `e^{-s} (2 s - 1 + e^{-2 s}) ≤ 1 - (1 + 2 s) e^{-2 s}`, equivalent to
  -- `2 s cosh (s / 2) ≤ sinh (3 s / 2) + sinh (s / 2)` multiplied by `2 e^{-3 s / 2}`.
  have hhyp := two_mul_cosh_le_sinh_add hs.le
  rw [Real.cosh_eq, Real.sinh_eq, Real.sinh_eq] at hhyp
  have hmul := mul_le_mul_of_nonneg_left hhyp (Real.exp_pos (-(3 * s / 2))).le
  have he1 : Real.exp (-(3 * s / 2)) * Real.exp (3 * s / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he2 : Real.exp (-(3 * s / 2)) * Real.exp (-(3 * s / 2)) = Real.exp (-s) * Real.exp (-2 * s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he3 : Real.exp (-(3 * s / 2)) * Real.exp (s / 2) = Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (-(3 * s / 2)) * Real.exp (-(s / 2)) = Real.exp (-2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hL : Real.exp (-(3 * s / 2)) * (2 * s * ((Real.exp (s / 2) + Real.exp (-(s / 2))) / 2)) =
      s * Real.exp (-s) + s * Real.exp (-2 * s) := by
    calc Real.exp (-(3 * s / 2)) * (2 * s * ((Real.exp (s / 2) + Real.exp (-(s / 2))) / 2))
        = s * (Real.exp (-(3 * s / 2)) * Real.exp (s / 2)) +
            s * (Real.exp (-(3 * s / 2)) * Real.exp (-(s / 2))) := by ring
      _ = s * Real.exp (-s) + s * Real.exp (-2 * s) := by rw [he3, he4]
  have hR : Real.exp (-(3 * s / 2)) *
        ((Real.exp (3 * s / 2) - Real.exp (-(3 * s / 2))) / 2 +
          (Real.exp (s / 2) - Real.exp (-(s / 2))) / 2) =
      (1 - Real.exp (-s) * Real.exp (-2 * s) + Real.exp (-s) - Real.exp (-2 * s)) / 2 := by
    calc Real.exp (-(3 * s / 2)) *
          ((Real.exp (3 * s / 2) - Real.exp (-(3 * s / 2))) / 2 +
            (Real.exp (s / 2) - Real.exp (-(s / 2))) / 2)
        = (Real.exp (-(3 * s / 2)) * Real.exp (3 * s / 2) -
            Real.exp (-(3 * s / 2)) * Real.exp (-(3 * s / 2)) +
            Real.exp (-(3 * s / 2)) * Real.exp (s / 2) -
            Real.exp (-(3 * s / 2)) * Real.exp (-(s / 2))) / 2 := by ring
      _ = (1 - Real.exp (-s) * Real.exp (-2 * s) + Real.exp (-s) - Real.exp (-2 * s)) / 2 := by
          rw [he1, he2, he3, he4]
  rw [hL, hR] at hmul
  linarith

/-- Full-cell weighted residual bound for `λ < 0` (telescoping step of Proposition 4.4.4):
`∫_{t_n}^{t_{n+1}} e^{2 λ_τ t} R_τ(t) dt ≤ (τ_{n+1}² / (2 (1 + λ τ_{n+1}))) * (e^{2 λ_τ t_n} |∂φ|²(U n) − e^{2 λ_τ t_{n+1}} |∂φ|²(U (n+1)))`. -/
theorem IsDiscreteSolution.integral_exp_residual_cell_le_of_neg {φ : X → EReal} {lam : ℝ}
    (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) (n : ℕ) :
    ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * residual P φ U t ≤
      P.step n ^ 2 / (2 * (1 + lam * P.step n)) *
        (Real.exp (2 * lamTau lam P * P.t n) * (metricSlope φ (U n)).toReal ^ 2 -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * (metricSlope φ (U (n + 1))).toReal ^ 2) := by
  have hP : ∀ k, 0 < 1 + lam * P.step k := one_add_mul_step_pos hmesh
  have hτ := P.step_pos n
  have hadm := hP n
  have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have hfin_all := (antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0).1
  obtain ⟨hslope1, hslope2, hslope3⟩ :=
    IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom n)
  have hD_ge : (metricSlope φ (U (n + 1))).toReal ^ 2 ≤ discreteDerivSq P U n :=
    le_of_mul_le_mul_left hslope1 hadm
  -- Also `(1 + λ τ_n)² |∂φ|²(U (n+1)) ≤ |∂φ|²(U n)`:
  have hX_ge_r2Y : (1 + lam * P.step n) ^ 2 * (metricSlope φ (U (n + 1))).toReal ^ 2 ≤
      (metricSlope φ (U n)).toReal ^ 2 := by
    have hcomb := hslope1.trans (hslope2.trans (hslope3 (hfin_all n)))
    have hmul := mul_le_mul_of_nonneg_right hcomb hadm.le
    rw [div_mul_cancel₀ _ hadm.ne'] at hmul
    nlinarith
  set L := lamTau lam P
  have hL_neg : L < 0 := (lamTau_le hmesh).trans_lt hlam
  set s : ℝ := -L * P.step n
  have hs_pos : 0 < s := by dsimp only [s]; nlinarith
  set r : ℝ := 1 + lam * P.step n
  have hr_ge : Real.exp (-s) ≤ r := by
    have h := exp_lamTau_step_le hmesh n
    have heq : -s = L * P.step n := by dsimp only [s, L]; ring
    rwa [heq]
  set X_n := (metricSlope φ (U n)).toReal ^ 2
  set Y_n := (metricSlope φ (U (n + 1))).toReal ^ 2
  -- Bound the integral using (4.1.11) and `D_τ^n ≥ |∂φ|²(U (n+1))`:
  have hint_lhs : IntervalIntegrable (fun t => Real.exp (2 * L * t) * residual P φ U t)
      volume (P.t n) (P.t (n + 1)) := by
    have hi := intervalIntegrable_exp_mul_residual P φ U (2 * L) (P.t_nonneg (n + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (n + 1))]
    exact Icc_subset_Icc (P.t_nonneg n) le_rfl
  let rhsFn : ℝ → ℝ := fun t =>
    Real.exp (2 * L * t) *
      (P.step n * (1 - (t - P.t n) / P.step n) / r * X_n -
        (t - P.t n) / P.step n * P.step n * Y_n)
  have hint_rhs : IntervalIntegrable rhsFn volume (P.t n) (P.t (n + 1)) :=
    (by dsimp only [rhsFn]; fun_prop : Continuous rhsFn).intervalIntegrable _ _
  have hle_int : ∫ t in P.t n..P.t (n + 1), Real.exp (2 * L * t) * residual P φ U t ≤
      ∫ t in P.t n..P.t (n + 1), rhsFn t := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_lhs hint_rhs fun t ht => ?_
    have hmem : t ∈ Ioc (P.t n) (P.t (n + 1)) := ⟨ht.1, ht.2.le⟩
    have hres := IsDiscreteSolution.residual_le hlsc hnb hconv hP hU (hdom n) (hfin_all n) hmem
    have hℓ := P.ell_mem_Icc hmem
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← P.ell_of_mem_Ioc hmem]
    have hmul : P.ell t * P.step n * Y_n ≤ P.ell t * P.step n * discreteDerivSq P U n :=
      mul_le_mul_of_nonneg_left hD_ge (mul_nonneg hℓ.1 hτ.le)
    linarith
  -- Change of variable `t = P.t n + u * P.step n` on `[0, 1]`:
  set I1 := ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-2 * s * u)
  set I2 := ∫ u in (0 : ℝ)..1, u * Real.exp (-2 * s * u)
  have hrhs_eq : ∫ t in P.t n..P.t (n + 1), rhsFn t =
      P.step n ^ 2 * Real.exp (2 * L * P.t n) * (I1 / r * X_n - I2 * Y_n) := by
    have hsub1 : ∫ t in P.t n..P.t (n + 1),
        Real.exp (2 * L * t) * (1 - (t - P.t n) / P.step n) =
        P.step n * Real.exp (2 * L * P.t n) * I1 := by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun t => Real.exp (2 * L * t) * (1 - (t - P.t n) / P.step n))
        (a := (0 : ℝ)) (b := 1) (c := P.step n) (d := P.t n) hτ.ne'
      simp only [mul_zero, zero_add, mul_one, add_comm (P.step n) (P.t n), ← P.t_succ n,
        smul_eq_mul] at hcomp
      have hcongr : ∫ u in (0 : ℝ)..1,
          Real.exp (2 * L * (P.step n * u + P.t n)) *
            (1 - (P.step n * u + P.t n - P.t n) / P.step n) =
          Real.exp (2 * L * P.t n) * I1 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h1 : (P.step n * u + P.t n - P.t n) / P.step n = u := by
          rw [add_sub_cancel_right]; field_simp [hτ.ne']
        have h2 : Real.exp (2 * L * (P.step n * u + P.t n)) =
            Real.exp (2 * L * P.t n) * Real.exp (-2 * s * u) := by
          rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
        rw [h1, h2]; ring
      rw [hcongr] at hcomp
      field_simp [hτ.ne'] at hcomp ⊢
      linarith
    have hsub2 : ∫ t in P.t n..P.t (n + 1),
        Real.exp (2 * L * t) * ((t - P.t n) / P.step n) =
        P.step n * Real.exp (2 * L * P.t n) * I2 := by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun t => Real.exp (2 * L * t) * ((t - P.t n) / P.step n))
        (a := (0 : ℝ)) (b := 1) (c := P.step n) (d := P.t n) hτ.ne'
      simp only [mul_zero, zero_add, mul_one, add_comm (P.step n) (P.t n), ← P.t_succ n,
        smul_eq_mul] at hcomp
      have hcongr : ∫ u in (0 : ℝ)..1,
          Real.exp (2 * L * (P.step n * u + P.t n)) *
            ((P.step n * u + P.t n - P.t n) / P.step n) =
          Real.exp (2 * L * P.t n) * I2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        have h1 : (P.step n * u + P.t n - P.t n) / P.step n = u := by
          rw [add_sub_cancel_right]; field_simp [hτ.ne']
        have h2 : Real.exp (2 * L * (P.step n * u + P.t n)) =
            Real.exp (2 * L * P.t n) * Real.exp (-2 * s * u) := by
          rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
        rw [h1, h2]; ring
      rw [hcongr] at hcomp
      field_simp [hτ.ne'] at hcomp ⊢
      linarith
    have hfn : rhsFn = fun t =>
        (P.step n / r * X_n) * (Real.exp (2 * L * t) * (1 - (t - P.t n) / P.step n)) -
        (P.step n * Y_n) * (Real.exp (2 * L * t) * ((t - P.t n) / P.step n)) := by
      ext t; dsimp only [rhsFn]; ring
    rw [hfn, intervalIntegral.integral_sub
        (((by fun_prop : Continuous _).intervalIntegrable _ _).const_mul _)
        (((by fun_prop : Continuous _).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsub1, hsub2]
    ring
  -- Now prove `I1 / r * X_n - I2 * Y_n ≤ (1 / (2 * r)) * (X_n - exp (-2 * s) * Y_n)`:
  have hkey : I1 / r * X_n - I2 * Y_n ≤ 1 / (2 * r) * (X_n - Real.exp (-2 * s) * Y_n) := by
    have hI1_le : I1 ≤ 1 / 2 := by
      have h1 : ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (-2 * s * u) ≤
          ∫ u in (0 : ℝ)..1, (1 - u) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous _).intervalIntegrable 0 1)
          ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun u hu => by
          have hexp : Real.exp (-2 * s * u) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hu.1])
          nlinarith [hu.2]
      have h2 : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
        rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (1 : ℝ),
          sub_zero, sub_self, integral_id]
        norm_num
      linarith
    have hI2_nn : 0 ≤ I2 :=
      intervalIntegral.integral_nonneg zero_le_one fun u hu =>
        mul_nonneg hu.1 (Real.exp_pos _).le
    have hI2_ge := integral_u_exp_ge_exp_mul_one_sub hs_pos
    -- `r² (1/2 - I1) + r * I2 ≥ exp(-2s) / 2` because LHS is increasing in `r ≥ exp(-s)`:
    have h12 : Real.exp (-2 * s) / 2 ≤ r ^ 2 * (1 / 2 - I1) + r * I2 := by
      have hr_sq : Real.exp (-2 * s) ≤ r ^ 2 := by
        have heq : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [heq]
        exact pow_le_pow_left₀ (Real.exp_pos _).le hr_ge 2
      have h1 : Real.exp (-2 * s) * (1 / 2 - I1) ≤ r ^ 2 * (1 / 2 - I1) :=
        mul_le_mul_of_nonneg_right hr_sq (by linarith)
      have h2 : Real.exp (-s) * I2 ≤ r * I2 :=
        mul_le_mul_of_nonneg_right hr_ge hI2_nn
      have h3 : Real.exp (-2 * s) * I1 ≤ Real.exp (-s) * I2 := by
        have hmul := mul_le_mul_of_nonneg_left hI2_ge (Real.exp_pos (-s)).le
        change Real.exp (-s) * (Real.exp (-s) * I1) ≤ Real.exp (-s) * I2 at hmul
        have heq : Real.exp (-s) * Real.exp (-s) = Real.exp (-2 * s) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← mul_assoc, heq] at hmul
        exact hmul
      linarith
    have hY_nn : 0 ≤ Y_n := sq_nonneg _
    have hstep1 : (1 / 2 - I1) * (r ^ 2 * Y_n) ≤ (1 / 2 - I1) * X_n :=
      mul_le_mul_of_nonneg_left hX_ge_r2Y (by linarith)
    have hstep2 : (Real.exp (-2 * s) / 2 - r * I2) * Y_n ≤ (r ^ 2 * (1 / 2 - I1)) * Y_n :=
      mul_le_mul_of_nonneg_right (by linarith) hY_nn
    have hcomb : (Real.exp (-2 * s) / 2 - r * I2) * Y_n ≤ (1 / 2 - I1) * X_n := by linarith
    -- Divide by `r > 0`:
    have hdiv := div_le_div_of_nonneg_right hcomb hadm.le
    have hL_eq : (Real.exp (-2 * s) / 2 - r * I2) * Y_n / r =
        Real.exp (-2 * s) / (2 * r) * Y_n - I2 * Y_n := by field_simp [hadm.ne']
    have hR_eq : (1 / 2 - I1) * X_n / r = 1 / (2 * r) * X_n - I1 / r * X_n := by
      field_simp [hadm.ne']
    rw [hL_eq, hR_eq] at hdiv
    have hrew : 1 / (2 * r) * (X_n - Real.exp (-2 * s) * Y_n) =
        1 / (2 * r) * X_n - Real.exp (-2 * s) / (2 * r) * Y_n := by ring
    linarith
  have hexp_succ : Real.exp (2 * L * P.t (n + 1)) =
      Real.exp (2 * L * P.t n) * Real.exp (-2 * s) := by
    rw [P.t_succ n, ← Real.exp_add]; congr 1; dsimp only [s]; ring
  calc
    ∫ t in P.t n..P.t (n + 1), Real.exp (2 * L * t) * residual P φ U t
      ≤ P.step n ^ 2 * Real.exp (2 * L * P.t n) * (I1 / r * X_n - I2 * Y_n) := by
        rwa [← hrhs_eq]
    _ ≤ P.step n ^ 2 * Real.exp (2 * L * P.t n) * (1 / (2 * r) * (X_n - Real.exp (-2 * s) * Y_n)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = P.step n ^ 2 / (2 * r) *
          (Real.exp (2 * L * P.t n) * X_n - Real.exp (2 * L * P.t (n + 1)) * Y_n) := by
        rw [hexp_succ]; ring

/-- **AGS Proposition 4.4.4, (4.4.15):** for `λ < 0` with `1 + λ |τ| > 0`, `U 0 ∈ D(|∂φ|)`,
and `T ≥ 0`, `R_τ(T) ≤ |τ|² / (2 (1 + λ |τ|)) |∂φ|²(U 0)` (with weight `λ_τ`). -/
theorem IsDiscreteSolution.residualSup_le_of_neg {φ : X → EReal} {lam : ℝ}
    (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} (hT : 0 ≤ T) :
    residualSup P φ U (lamTau lam P) T ≤
      P.mesh ^ 2 / (2 * (1 + lam * P.mesh)) * (metricSlope φ (U 0)).toReal ^ 2 := by
  have hP := one_add_mul_step_pos hmesh
  have hL_nonpos : lamTau lam P ≤ 0 := lamTau_nonpos hlam.le hmesh
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have hfin_all := (antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0).1
  have hanti_sq := antitone_exp_two_mul_metricSlope_sq hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  have hcoef : ∀ k, P.step k ^ 2 / (2 * (1 + lam * P.step k)) ≤
      P.mesh ^ 2 / (2 * (1 + lam * P.mesh)) := fun k => by
    have h1 : P.step k ^ 2 ≤ P.mesh ^ 2 :=
      pow_le_pow_left₀ (P.step_pos k).le (P.step_le_mesh k) 2
    have h2 : 2 * (1 + lam * P.mesh) ≤ 2 * (1 + lam * P.step k) := by
      nlinarith [P.step_le_mesh k]
    exact div_le_div₀ (sq_nonneg P.mesh) h1 (by positivity) h2
  refine residualSup_le_of_cell_split P φ U (lamTau lam P) hT (P.le_t_index T) (by positivity) ?_
  intro m _
  set C := P.mesh ^ 2 / (2 * (1 + lam * P.mesh))
  set g : ℕ → ℝ := fun k => Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2
  have hsum : ∑ k ∈ Finset.range m,
      ∫ r in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * r) * residual P φ U r ≤
      C * (g 0 - g m) := by
    calc ∑ k ∈ Finset.range m,
          ∫ r in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * r) * residual P φ U r
        ≤ ∑ k ∈ Finset.range m, C * (g k - g (k + 1)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 := IsDiscreteSolution.integral_exp_residual_cell_le_of_neg hlam hmesh hlsc hnb
            hconv hU hU0 hfin0 k
          have h2 : 0 ≤ g k - g (k + 1) := sub_nonneg.2 (hanti_sq (Nat.le_succ k))
          exact h1.trans (mul_le_mul_of_nonneg_right (hcoef k) h2)
      _ = C * (g 0 - g m) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hlast : ∫ r in P.t m..P.t (m + 1),
        Real.exp (2 * lamTau lam P * r) * max (residual P φ U r) 0 ≤ C * g m := by
    have h1 := IsDiscreteSolution.integral_exp_posPart_residual_cell_le_slope hlsc hnb hconv hP hU
      (hdom m) (hfin_all m) (lamTau lam P)
    have hmax : max (Real.exp (2 * lamTau lam P * P.t m))
        (Real.exp (2 * lamTau lam P * P.t (m + 1))) =
        Real.exp (2 * lamTau lam P * P.t m) := by
      refine max_eq_left (Real.exp_le_exp.2 ?_)
      nlinarith [P.t_strictMono (Nat.lt_succ_self m)]
    rw [hmax] at h1
    have hrew : P.step m ^ 2 *
        (Real.exp (2 * lamTau lam P * P.t m) / (2 * (1 + lam * P.step m))) *
        (metricSlope φ (U m)).toReal ^ 2 =
        P.step m ^ 2 / (2 * (1 + lam * P.step m)) * g m := by
      dsimp only [g]; ring
    rw [hrew] at h1
    have hgm : 0 ≤ g m := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (hcoef m) hgm)
  have hg0 : g 0 = (metricSlope φ (U 0)).toReal ^ 2 := by simp [g]
  rw [hg0] at hsum
  linarith

/-- **AGS Proposition 4.4.4, (4.4.16), first inequality:** for `λ < 0` with `1 + λ |τ| > 0`,
`U 0 ∈ D(|∂φ|)`, and `0 ≤ T ≤ P.t N`,
`|λ| ∫_0^T e^{2 λ_τ t} 𝒟_τ²(t) dt ≤ |τ|² (|λ| P.t N / (3 (1 + λ |τ|)²)) |∂φ|²(U 0)`. -/
theorem IsDiscreteSolution.integral_exp_interpStepDist_sq_le_of_neg {φ : X → EReal} {lam : ℝ}
    (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    |lam| * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 ≤
      P.mesh ^ 2 * (|lam| * P.t N / (3 * (1 + lam * P.mesh) ^ 2)) *
        (metricSlope φ (U 0)).toReal ^ 2 := by
  have hP := one_add_mul_step_pos hmesh
  have hL_nonpos : lamTau lam P ≤ 0 := lamTau_nonpos hlam.le hmesh
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have hfin_all := (antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0).1
  have hanti_sq := antitone_exp_two_mul_metricSlope_sq hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2)
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lamTau lam P) (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_node : ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 ≤
      ∑ k ∈ Finset.range N,
        ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 := by
    have h0N := intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lamTau lam P) (P.t_nonneg N)
    calc ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2
        ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) h0N
      _ = ∑ k ∈ Finset.range N,
            ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 := by
          rw [← P.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
  have hcell : ∀ k, |lam| * (∫ t in P.t k..P.t (k + 1),
        Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2) ≤
      (|lam| * P.mesh ^ 2 / (3 * (1 + lam * P.mesh) ^ 2) * (metricSlope φ (U 0)).toReal ^ 2) *
        P.step k := by
    intro k
    have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
    have hτ := P.step_pos k
    have hadm := hP k
    have h1 : ∫ t in P.t k..P.t (k + 1),
          Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 ≤
        Real.exp (2 * lamTau lam P * P.t k) * (P.step k / 3 * dist (U k) (U (k + 1)) ^ 2) := by
      have hiD := intervalIntegrable_interpStepDist_sq P U (P.t_nonneg (k + 1))
      have hiDk : IntervalIntegrable (fun t => interpStepDist P U t ^ 2)
          volume (P.t k) (P.t (k + 1)) := by
        refine hiD.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
        exact Icc_subset_Icc (P.t_nonneg k) le_rfl
      calc ∫ t in P.t k..P.t (k + 1),
              Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2
          ≤ ∫ t in P.t k..P.t (k + 1),
              Real.exp (2 * lamTau lam P * P.t k) * interpStepDist P U t ^ 2 :=
            intervalIntegral.integral_mono_on hab (hint_all k) (hiDk.const_mul _) fun t ht =>
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.2 (by nlinarith [ht.1])) (sq_nonneg _)
        _ = Real.exp (2 * lamTau lam P * P.t k) *
              (P.step k / 3 * dist (U k) (U (k + 1)) ^ 2) := by
            rw [intervalIntegral.integral_const_mul, integral_interpStepDist_sq_cell]
    obtain ⟨-, hslope2, hslope3⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom k)
    have hdist_sq : dist (U k) (U (k + 1)) ^ 2 ≤
        P.step k ^ 2 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 := by
      have hcomb := hslope2.trans (hslope3 (hfin_all k))
      have hD_le : discreteDerivSq P U k ≤
          (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hadm)]
        have hmul := mul_le_mul_of_nonneg_right hcomb hadm.le
        rw [div_mul_cancel₀ _ hadm.ne'] at hmul
        linarith
      rw [discreteDerivSq, div_le_iff₀ (sq_pos_of_pos hτ)] at hD_le
      calc dist (U k) (U (k + 1)) ^ 2
          ≤ (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) ^ 2 * P.step k ^ 2 := hD_le
        _ = P.step k ^ 2 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 := by ring
    have hmono0 : Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2 ≤
        (metricSlope φ (U 0)).toReal ^ 2 := by
      have h := hanti_sq (Nat.zero_le k)
      simpa [P.t_zero] using h
    have hstep_ratio : P.step k ^ 2 / (1 + lam * P.step k) ^ 2 ≤
        P.mesh ^ 2 / (1 + lam * P.mesh) ^ 2 := by
      refine div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hτ.le (P.step_le_mesh k) 2)
        (sq_pos_of_pos hmesh) (pow_le_pow_left₀ hmesh.le (by nlinarith [P.step_le_mesh k]) 2)
    calc |lam| * ∫ t in P.t k..P.t (k + 1),
            Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2
        ≤ |lam| * (Real.exp (2 * lamTau lam P * P.t k) *
            (P.step k / 3 * dist (U k) (U (k + 1)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |lam| * (Real.exp (2 * lamTau lam P * P.t k) *
            (P.step k / 3 * (P.step k ^ 2 / (1 + lam * P.step k) ^ 2 *
              (metricSlope φ (U k)).toReal ^ 2))) := by
          gcongr
      _ = |lam| * (P.step k ^ 2 / (1 + lam * P.step k) ^ 2) *
            (Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2) *
            (P.step k / 3) := by ring
      _ ≤ |lam| * (P.mesh ^ 2 / (1 + lam * P.mesh) ^ 2) *
            (metricSlope φ (U 0)).toReal ^ 2 * (P.step k / 3) := by
          gcongr
      _ = (|lam| * P.mesh ^ 2 / (3 * (1 + lam * P.mesh) ^ 2) *
            (metricSlope φ (U 0)).toReal ^ 2) * P.step k := by
          field_simp [hmesh.ne']
  calc |lam| * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2
      ≤ |lam| * ∑ k ∈ Finset.range N,
          ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 :=
        mul_le_mul_of_nonneg_left hle_node (abs_nonneg _)
    _ = ∑ k ∈ Finset.range N, |lam| *
          ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range N,
          (|lam| * P.mesh ^ 2 / (3 * (1 + lam * P.mesh) ^ 2) * (metricSlope φ (U 0)).toReal ^ 2) *
            P.step k := Finset.sum_le_sum fun k _ => hcell k
    _ = P.mesh ^ 2 * (|lam| * P.t N / (3 * (1 + lam * P.mesh) ^ 2)) *
          (metricSlope φ (U 0)).toReal ^ 2 := by
        rw [← Finset.mul_sum, show ∑ k ∈ Finset.range N, P.step k = P.t N from rfl]; ring

/-- **AGS Proposition 4.4.4, (4.4.16), second inequality:** for `λ < 0` with `1 + λ |τ| > 0`,
`U 0 ∈ D(|∂φ|)`, and `0 ≤ T ≤ P.t N`,
`2 |λ| ∫_0^T e^{λ_τ t} 𝒟_τ(t) dt ≤ |τ| (|λ| P.t N / (1 + λ |τ|)) |∂φ|(U 0)`. -/
theorem IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_neg {φ : X → EReal} {lam : ℝ}
    (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    2 * |lam| * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      P.mesh * (|lam| * P.t N / (1 + lam * P.mesh)) * (metricSlope φ (U 0)).toReal := by
  have hP := one_add_mul_step_pos hmesh
  have hL_nonpos : lamTau lam P ≤ 0 := lamTau_nonpos hlam.le hmesh
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have ⟨hfin_all, hanti⟩ := antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (lamTau lam P * t) * interpStepDist P U t)
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_node : ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      ∑ k ∈ Finset.range N,
        ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
    have h0N := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg N)
    calc ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
        ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (lamTau lam P * t) * interpStepDist P U t :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (interpStepDist_nonneg P U t)) h0N
      _ = ∑ k ∈ Finset.range N,
            ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
          rw [← P.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
  have hcell : ∀ k, 2 * |lam| * (∫ t in P.t k..P.t (k + 1),
        Real.exp (lamTau lam P * t) * interpStepDist P U t) ≤
      (|lam| * P.mesh / (1 + lam * P.mesh) * (metricSlope φ (U 0)).toReal) * P.step k := by
    intro k
    have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
    have hτ := P.step_pos k
    have hadm := hP k
    have h1 : 2 * ∫ t in P.t k..P.t (k + 1),
          Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
        P.step k * Real.exp (lamTau lam P * P.t k) * dist (U (k + 1)) (U k) := by
      have hiD := intervalIntegrable_interpStepDist P U (P.t_nonneg (k + 1))
      have hiDk : IntervalIntegrable (interpStepDist P U) volume (P.t k) (P.t (k + 1)) := by
        refine hiD.mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
        exact Icc_subset_Icc (P.t_nonneg k) le_rfl
      have hint_D : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
          P.step k / 2 * dist (U (k + 1)) (U k) := by
        have hcongr : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
            ∫ t in P.t k..P.t (k + 1), (1 - P.ell t) * dist (U (k + 1)) (U k) :=
          intervalIntegral.integral_congr_Ioo_of_le hab fun t ht =>
            interpStepDist_of_mem_Ioc P U ⟨ht.1, ht.2.le⟩
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hm := P.integral_one_sub_ell_pow k 1
        norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
        rw [hm]
      have hmono_int : ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
          Real.exp (lamTau lam P * P.t k) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
        calc ∫ t in P.t k..P.t (k + 1),
              Real.exp (lamTau lam P * t) * interpStepDist P U t
            ≤ ∫ t in P.t k..P.t (k + 1),
                Real.exp (lamTau lam P * P.t k) * interpStepDist P U t :=
              intervalIntegral.integral_mono_on hab (hint_all k) (hiDk.const_mul _) fun t ht =>
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.2 (by nlinarith [ht.1])) (interpStepDist_nonneg P U t)
          _ = Real.exp (lamTau lam P * P.t k) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
              rw [intervalIntegral.integral_const_mul, hint_D]
      linarith
    obtain ⟨-, hslope2, hslope3⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom k)
    have hdist_le : dist (U (k + 1)) (U k) ≤
        P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal := by
      have hcomb := hslope2.trans (hslope3 (hfin_all k))
      have hsq : dist (U (k + 1)) (U k) ^ 2 ≤
          (P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal) ^ 2 := by
        rw [dist_comm]
        have hmul := mul_le_mul_of_nonneg_right hcomb hadm.le
        rw [div_mul_cancel₀ _ hadm.ne'] at hmul
        rw [discreteDerivSq] at hmul
        have h1 : dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 ≤
            (metricSlope φ (U k)).toReal ^ 2 := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (P.step k / (1 + lam * P.step k)))
        have hL : dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 *
            (P.step k / (1 + lam * P.step k)) ^ 2 = dist (U k) (U (k + 1)) ^ 2 := by
          rw [div_pow]
          have h1' : (1 + lam * P.step k) ^ 2 ≠ 0 := (sq_pos_of_pos hadm).ne'
          have h2' : P.step k ^ 2 ≠ 0 := (sq_pos_of_pos hτ).ne'
          calc dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 *
                (P.step k ^ 2 / (1 + lam * P.step k) ^ 2)
              = dist (U k) (U (k + 1)) ^ 2 * ((P.step k ^ 2 / P.step k ^ 2) *
                  ((1 + lam * P.step k) ^ 2 / (1 + lam * P.step k) ^ 2)) := by ring
            _ = dist (U k) (U (k + 1)) ^ 2 := by rw [div_self h2', div_self h1', mul_one, mul_one]
        rw [hL] at h2
        calc dist (U k) (U (k + 1)) ^ 2 ≤ _ := h2
          _ = _ := by ring
      have hnn : 0 ≤ P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal :=
        mul_nonneg (div_nonneg hτ.le hadm.le) (EReal.toReal_nonneg (metricSlope_nonneg φ _))
      nlinarith [dist_nonneg (x := U (k + 1)) (y := U k)]
    have hmono0 : Real.exp (lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ≤
        (metricSlope φ (U 0)).toReal := by
      have h := hanti (Nat.zero_le k)
      simpa [P.t_zero] using h
    have hstep_ratio : P.step k / (1 + lam * P.step k) ≤ P.mesh / (1 + lam * P.mesh) :=
      div_le_div₀ P.mesh_pos.le (P.step_le_mesh k) hmesh (by nlinarith [P.step_le_mesh k])
    have hms_nn : 0 ≤ (metricSlope φ (U k)).toReal :=
      EReal.toReal_nonneg (metricSlope_nonneg φ _)
    have hmesh_nn : 0 ≤ P.mesh := P.mesh_pos.le
    calc 2 * |lam| * ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t
        = |lam| * (2 * ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t) := by ring
      _ ≤ |lam| * (P.step k * Real.exp (lamTau lam P * P.t k) * dist (U (k + 1)) (U k)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |lam| * (P.step k * Real.exp (lamTau lam P * P.t k) *
            (P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal)) := by
          gcongr
      _ = |lam| * (P.step k / (1 + lam * P.step k)) *
            (Real.exp (lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal) * P.step k := by ring
      _ ≤ |lam| * (P.mesh / (1 + lam * P.mesh)) * (metricSlope φ (U 0)).toReal * P.step k := by
          gcongr
      _ = (|lam| * P.mesh / (1 + lam * P.mesh) * (metricSlope φ (U 0)).toReal) * P.step k := by ring
  calc 2 * |lam| * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
      ≤ 2 * |lam| * ∑ k ∈ Finset.range N,
          ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t :=
        mul_le_mul_of_nonneg_left hle_node (by positivity)
    _ = ∑ k ∈ Finset.range N, 2 * |lam| *
          ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range N,
          (|lam| * P.mesh / (1 + lam * P.mesh) * (metricSlope φ (U 0)).toReal) * P.step k :=
        Finset.sum_le_sum fun k _ => hcell k
    _ = P.mesh * (|lam| * P.t N / (1 + lam * P.mesh)) * (metricSlope φ (U 0)).toReal := by
        rw [← Finset.mul_sum, show ∑ k ∈ Finset.range N, P.step k = P.t N from rfl]; ring

end Proposition444

/-! ### AGS Proposition 4.4.5 (`λ > 0`) -/

section Proposition445

variable {X : Type*} [MetricSpace X]

/-- Energy-slope inequality in real form against `inf φ` for `λ > 0` (from Lemma 2.4.13):
`2 λ (φ(u) − inf φ) ≤ |∂φ|²(u)` whenever `u ∈ D(φ)`, `|∂φ|(u) < ∞`, and `inf φ > -∞`. -/
private theorem two_mul_lam_mul_sub_iInf_le_metricSlope_sq {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam)
    {u : X} (hu : u ∈ dom φ) (hfin : metricSlope φ u ≠ ⊤) (hinf_bot : ⊥ < ⨅ v : X, φ v) :
    2 * lam * ((φ u).toReal - (⨅ v : X, φ v).toReal) ≤ (metricSlope φ u).toReal ^ 2 := by
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u).trans_lt hu
  have hle : (((φ u).toReal - (metricSlope φ u).toReal ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      ⨅ v : X, φ v := by
    refine le_iInf fun v => ?_
    by_cases hv : v ∈ dom φ
    · rw [← EReal.coe_toReal (mem_dom.1 hv).ne (hnb v), EReal.coe_le_coe_iff]
      linarith [sub_le_metricSlope_sq_div hnb hconv hlam hu hv (lt_top_iff_ne_top.2 hfin)]
    · have htop : φ v = ⊤ := not_lt.1 (by simpa [mem_dom] using hv) |> top_unique
      rw [htop]; exact le_top
  rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', EReal.coe_le_coe_iff] at hle
  have h1 : (φ u).toReal - (⨅ v : X, φ v).toReal ≤ (metricSlope φ u).toReal ^ 2 / (2 * lam) := by
    linarith
  have h2 := (le_div_iff₀ (by positivity : 0 < 2 * lam)).1 h1
  linarith

/-- One-step energy-gap estimate for `λ > 0` (AGS (4.4.23) and the key step of (4.4.19)):
`Φ(U n) − (1 + λ τ_n) Φ(U (n+1))` weighted by `exp (2 λ_τ t_{n+1}) / (1 + λ τ_n)` is bounded by
`λ τ_n Φ(U 0) + exp (2 λ_τ t_n) Φ(U n) − exp (2 λ_τ t_{n+1}) Φ(U (n+1))`. -/
private theorem exp_energy_step_le_of_pos {φ : X → EReal} (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hlam : 0 < lam) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) (n : ℕ) :
    let Φ := fun k => (φ (U k)).toReal - (⨅ v : X, φ v).toReal
    Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) *
        (Φ n - (1 + lam * P.step n) * Φ (n + 1)) ≤
      lam * P.step n * Φ 0 +
        (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1)) := by
  intro Φ
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hadm : 0 < 1 + lam * P.step n := one_add_mul_step_pos hmesh n
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hUdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact mem_dom_of_mem_resolvent hnb hD (hU j)
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ (U 0)).trans_lt hU0
  have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k => by
    have hle : ⨅ v : X, φ v ≤ φ (U k) := iInf_le φ (U k)
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne',
      ← EReal.coe_toReal (hUdom k).ne (hnb _), EReal.coe_le_coe_iff] at hle
    dsimp only [Φ]; linarith
  have hanti := antitone_exp_mul_sub_iInf_discrete hnb hconv hlam.le hU hU0 hinf_bot
  have hΦn_le : Real.exp (2 * lamTau lam P * P.t n) * Φ n ≤ Φ 0 := by
    simpa [Φ, P.t_zero] using hanti (Nat.zero_le n)
  have hexp_sq := exp_two_lamTau_t_succ_div_sq_le hmesh n
  have hsplit : Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) *
        (Φ n - (1 + lam * P.step n) * Φ (n + 1)) =
      lam * P.step n * (Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ^ 2 * Φ n) +
        (Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ^ 2 * Φ n -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1)) := by
    field_simp [hadm.ne']; ring
  rw [hsplit]
  have h1 : Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ^ 2 * Φ n ≤
      Real.exp (2 * lamTau lam P * P.t n) * Φ n :=
    mul_le_mul_of_nonneg_right hexp_sq (hΦ_nn n)
  have h2 : lam * P.step n *
        (Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) ^ 2 * Φ n) ≤
      lam * P.step n * Φ 0 :=
    mul_le_mul_of_nonneg_left (h1.trans hΦn_le) (mul_nonneg hlam.le (P.step_pos n).le)
  linarith

/-- **AGS (4.4.23), summed:** for `λ > 0`, `U 0 ∈ D(φ)`, `inf φ > -∞`, and any `N`,
`∑_{n < N} τ_{n+1} e^{2 λ_τ t_{n+1}} D_τ^{n+1} / 2 ≤ (1 + λ P.t N) (φ(U 0) − inf φ)`. -/
theorem IsDiscreteSolution.sum_step_exp_discreteDerivSq_le_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) (N : ℕ) :
    ∑ n ∈ Finset.range N,
      P.step n * Real.exp (2 * lamTau lam P * P.t (n + 1)) * discreteDerivSq P U n / 2 ≤
      (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hUdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact mem_dom_of_mem_resolvent hnb hD (hU j)
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ (U 0)).trans_lt hU0
  set Φ := fun k => (φ (U k)).toReal - (⨅ v : X, φ v).toReal
  have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k => by
    have hle : ⨅ v : X, φ v ≤ φ (U k) := iInf_le φ (U k)
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne',
      ← EReal.coe_toReal (hUdom k).ne (hnb _), EReal.coe_le_coe_iff] at hle
    dsimp only [Φ]; linarith
  have hstep : ∀ n, P.step n * Real.exp (2 * lamTau lam P * P.t (n + 1)) *
        discreteDerivSq P U n / 2 ≤
      lam * P.step n * Φ 0 +
        (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1)) := by
    intro n
    have hτ := P.step_pos n
    have hadm := hP n
    obtain ⟨hslope1, hslope2, -⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hUdom n)
    have hfin_succ : metricSlope φ (U (n + 1)) ≠ ⊤ :=
      (lt_of_le_of_lt (metricSlope_le_of_mem_resolvent hnb hD (by norm_num : (1 : ℝ) < 2) hτ (hU n))
        (EReal.coe_lt_top _)).ne
    have hPL := two_mul_lam_mul_sub_iInf_le_metricSlope_sq hnb hconv.hasConvexMMFunctional hlam
      (hUdom (n + 1)) hfin_succ hinf_bot
    have hD_ge : 2 * lam * Φ (n + 1) ≤ discreteDerivSq P U n :=
      hPL.trans (le_of_mul_le_mul_left hslope1 hadm)
    -- `(1 + λ τ_n) (τ_n D_τ^n / 2) ≤ Φ n - (1 + λ τ_n) Φ (n+1)` (AGS (4.4.23)):
    have h4423 : (1 + lam * P.step n) * (P.step n * discreteDerivSq P U n / 2) ≤
        Φ n - (1 + lam * P.step n) * Φ (n + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hslope2 (div_nonneg hτ.le (by norm_num : (0 : ℝ) ≤ 2))
      have hR : P.step n / 2 * (2 / P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
          P.step n / 2 * discreteDerivSq P U n)) =
          Φ n - Φ (n + 1) - P.step n / 2 * discreteDerivSq P U n := by
        dsimp only [Φ]; field_simp [hτ.ne']; ring
      rw [hR] at hmul
      have hL : P.step n / 2 * ((1 + lam * P.step n) * discreteDerivSq P U n) =
          (1 + lam * P.step n) * (P.step n * discreteDerivSq P U n / 2) := by ring
      rw [hL] at hmul
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left h4423
      (div_nonneg (Real.exp_pos (2 * lamTau lam P * P.t (n + 1))).le hadm.le)
    have hL_eq : Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) *
          ((1 + lam * P.step n) * (P.step n * discreteDerivSq P U n / 2)) =
        P.step n * Real.exp (2 * lamTau lam P * P.t (n + 1)) * discreteDerivSq P U n / 2 := by
      field_simp [hadm.ne']
    rw [hL_eq] at h1
    exact h1.trans (exp_energy_step_le_of_pos hnb hconv.hasConvexMMFunctional hlam hU hU0 hinf_bot n)
  calc ∑ n ∈ Finset.range N,
        P.step n * Real.exp (2 * lamTau lam P * P.t (n + 1)) * discreteDerivSq P U n / 2
      ≤ ∑ n ∈ Finset.range N, (lam * P.step n * Φ 0 +
          (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
            Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1))) :=
        Finset.sum_le_sum fun n _ => hstep n
    _ = (∑ n ∈ Finset.range N, lam * P.step n * Φ 0) +
          (Real.exp (2 * lamTau lam P * P.t 0) * Φ 0 -
            Real.exp (2 * lamTau lam P * P.t N) * Φ N) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ (1 + lam * P.t N) * Φ 0 := by
        have hsum_step : ∑ n ∈ Finset.range N, lam * P.step n * Φ 0 = lam * P.t N * Φ 0 := by
          have : (fun n => lam * P.step n * Φ 0) = fun n => (lam * Φ 0) * P.step n := by
            ext n; ring
          rw [this, ← Finset.mul_sum, show ∑ n ∈ Finset.range N, P.step n = P.t N from rfl]; ring
        rw [hsum_step, P.t_zero, mul_zero, Real.exp_zero, one_mul]
        have hN_nn : 0 ≤ Real.exp (2 * lamTau lam P * P.t N) * Φ N :=
          mul_nonneg (Real.exp_pos _).le (hΦ_nn N)
        linarith

/-- **AGS Proposition 4.4.5, (4.4.19):** for `λ > 0`, `U 0 ∈ D(φ)`, `inf φ > -∞`, and
`0 ≤ T ≤ P.t N`,
`R_τ(T) ≤ ∫_0^T e^{2 λ_τ t} (R_τ(t))⁺ dt ≤ |τ| (1 + λ |τ|) (1 + λ P.t N) (φ(U 0) − inf φ)`. -/
theorem IsDiscreteSolution.residualSup_le_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    residualSup P φ U (lamTau lam P) T ≤
        ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 ∧
      ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 ≤
        P.mesh * (1 + lam * P.mesh) * (1 + lam * P.t N) *
          ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by
  refine ⟨residualSup_le_integral_posPart P φ U (lamTau lam P) hT, ?_⟩
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  have hUdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact mem_dom_of_mem_resolvent hnb hD (hU j)
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ (U 0)).trans_lt hU0
  set Φ := fun k => (φ (U k)).toReal - (⨅ v : X, φ v).toReal
  have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k => by
    have hle : ⨅ v : X, φ v ≤ φ (U k) := iInf_le φ (U k)
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne',
      ← EReal.coe_toReal (hUdom k).ne (hnb _), EReal.coe_le_coe_iff] at hle
    dsimp only [Φ]; linarith
  have hanti := antitone_exp_mul_sub_iInf_discrete hnb hconv.hasConvexMMFunctional hlam.le
    hU hU0 hinf_bot
  have hint_pos_cell : ∀ n, IntervalIntegrable
      (fun t => Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0)
      volume (P.t n) (P.t (n + 1)) := fun n => by
    have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
    have h1 := intervalIntegrable_exp_mul_residual P φ U (2 * lamTau lam P) (P.t_nonneg (n + 1))
    have hsub : uIcc (P.t n) (P.t (n + 1)) ⊆ uIcc 0 (P.t (n + 1)) := by
      rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (n + 1))]
      exact Icc_subset_Icc (P.t_nonneg n) le_rfl
    have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (h1.mono_set hsub)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_
    refine IntegrableOn.congr_fun (h2.sup integrableOn_zero) (fun r _ => ?_) measurableSet_Ioc
    rw [Pi.sup_apply, mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  have hle_sum : ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 ≤
      ∑ n ∈ Finset.range N,
        ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 := by
    have h0N : IntervalIntegrable
        (fun t => Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0) volume 0 (P.t N) := by
      rw [← P.t_zero]
      exact IntervalIntegrable.trans_iterate fun n _ => hint_pos_cell n
    calc ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0
        ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) h0N
      _ = ∑ n ∈ Finset.range N,
            ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 := by
          rw [← P.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun n _ => hint_pos_cell n).symm
  have hcell : ∀ n,
      ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 ≤
      P.mesh * (1 + lam * P.mesh) *
        (lam * P.step n * Φ 0 +
          (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
            Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1))) := by
    intro n
    have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
    have hτ := P.step_pos n
    have hadm := hP n
    have hi_pos : IntervalIntegrable (fun t => max (residual P φ U t) 0)
        volume (P.t n) (P.t (n + 1)) := by
      have h1 := intervalIntegrable_residual P φ U (P.t_nonneg (n + 1))
      have hsub : uIcc (P.t n) (P.t (n + 1)) ⊆ uIcc 0 (P.t (n + 1)) := by
        rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (n + 1))]
        exact Icc_subset_Icc (P.t_nonneg n) le_rfl
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (h1.mono_set hsub)).sup
          integrableOn_zero)
    have h1 : ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0 ≤
        Real.exp (2 * lamTau lam P * P.t (n + 1)) *
          (P.step n * (Φ n - Φ (n + 1) - dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n))) := by
      calc ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0
          ≤ ∫ t in P.t n..P.t (n + 1),
              Real.exp (2 * lamTau lam P * P.t (n + 1)) * max (residual P φ U t) 0 :=
            intervalIntegral.integral_mono_on hab (hint_pos_cell n) (hi_pos.const_mul _)
              fun t ht => mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.2 (by nlinarith [ht.2])) (le_max_right _ _)
        _ = Real.exp (2 * lamTau lam P * P.t (n + 1)) *
              ∫ t in P.t n..P.t (n + 1), max (residual P φ U t) 0 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Real.exp (2 * lamTau lam P * P.t (n + 1)) *
              (P.step n * (Φ n - Φ (n + 1) - dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n))) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have h424 := hU.integral_posPart_residual_cell_le hnb hU0 n
            have heq : (φ (U n)).toReal - (φ (U (n + 1))).toReal = Φ n - Φ (n + 1) := by
              dsimp only [Φ]; ring
            rwa [heq] at h424
    obtain ⟨hslope1, -, -⟩ := IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hUdom n)
    have hfin_succ : metricSlope φ (U (n + 1)) ≠ ⊤ :=
      (lt_of_le_of_lt (metricSlope_le_of_mem_resolvent hnb hD (by norm_num : (1 : ℝ) < 2) hτ (hU n))
        (EReal.coe_lt_top _)).ne
    have hPL := two_mul_lam_mul_sub_iInf_le_metricSlope_sq hnb hconv.hasConvexMMFunctional hlam
      (hUdom (n + 1)) hfin_succ hinf_bot
    have hD_ge : 2 * lam * Φ (n + 1) ≤ discreteDerivSq P U n :=
      hPL.trans (le_of_mul_le_mul_left hslope1 hadm)
    have hpen_ge : lam * P.step n * Φ (n + 1) ≤ dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) := by
      have hrew : dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) =
          P.step n / 2 * discreteDerivSq P U n := by
        rw [discreteDerivSq]; field_simp [hτ.ne']
      rw [hrew]; nlinarith
    have h2 : Φ n - Φ (n + 1) - dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) ≤
        Φ n - (1 + lam * P.step n) * Φ (n + 1) := by linarith
    have h3 : P.step n * (1 + lam * P.step n) ≤ P.mesh * (1 + lam * P.mesh) :=
      mul_le_mul (P.step_le_mesh n) (by nlinarith [P.step_le_mesh n]) hadm.le P.mesh_pos.le
    have h4 := exp_energy_step_le_of_pos hnb hconv.hasConvexMMFunctional hlam hU hU0 hinf_bot n
    have h4_nn : 0 ≤ lam * P.step n * Φ 0 +
        (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1)) := by
      have hdiff : 0 ≤ Real.exp (2 * lamTau lam P * P.t n) * Φ n -
          Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1) :=
        sub_nonneg.2 (hanti (Nat.le_succ n))
      have hterm : 0 ≤ lam * P.step n * Φ 0 := mul_nonneg (mul_nonneg hlam.le hτ.le) (hΦ_nn 0)
      linarith
    calc ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0
        ≤ Real.exp (2 * lamTau lam P * P.t (n + 1)) *
            (P.step n * (Φ n - (1 + lam * P.step n) * Φ (n + 1))) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 hτ.le) (Real.exp_pos _).le)
      _ = P.step n * (1 + lam * P.step n) *
            (Real.exp (2 * lamTau lam P * P.t (n + 1)) / (1 + lam * P.step n) *
              (Φ n - (1 + lam * P.step n) * Φ (n + 1))) := by
          field_simp [hadm.ne']
      _ ≤ P.step n * (1 + lam * P.step n) *
            (lam * P.step n * Φ 0 +
              (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
                Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1))) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hτ.le hadm.le)
      _ ≤ P.mesh * (1 + lam * P.mesh) *
            (lam * P.step n * Φ 0 +
              (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
                Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1))) :=
          mul_le_mul_of_nonneg_right h3 h4_nn
  calc ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (residual P φ U t) 0
      ≤ ∑ n ∈ Finset.range N, P.mesh * (1 + lam * P.mesh) *
          (lam * P.step n * Φ 0 +
            (Real.exp (2 * lamTau lam P * P.t n) * Φ n -
              Real.exp (2 * lamTau lam P * P.t (n + 1)) * Φ (n + 1))) :=
        hle_sum.trans (Finset.sum_le_sum fun n _ => hcell n)
    _ = P.mesh * (1 + lam * P.mesh) *
          ((∑ n ∈ Finset.range N, lam * P.step n * Φ 0) +
            (Real.exp (2 * lamTau lam P * P.t 0) * Φ 0 -
              Real.exp (2 * lamTau lam P * P.t N) * Φ N)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ P.mesh * (1 + lam * P.mesh) * (1 + lam * P.t N) * Φ 0 := by
        have hsum_step : ∑ n ∈ Finset.range N, lam * P.step n * Φ 0 = lam * P.t N * Φ 0 := by
          have : (fun n => lam * P.step n * Φ 0) = fun n => (lam * Φ 0) * P.step n := by
            ext n; ring
          rw [this, ← Finset.mul_sum, show ∑ n ∈ Finset.range N, P.step n = P.t N from rfl]; ring
        rw [hsum_step, P.t_zero, mul_zero, Real.exp_zero, one_mul]
        have hN_nn : 0 ≤ Real.exp (2 * lamTau lam P * P.t N) * Φ N :=
          mul_nonneg (Real.exp_pos _).le (hΦ_nn N)
        have h1 : lam * P.t N * Φ 0 + (Φ 0 - Real.exp (2 * lamTau lam P * P.t N) * Φ N) ≤
            (1 + lam * P.t N) * Φ 0 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg P.mesh_pos.le hmesh.le)
        linarith

/-- **AGS Proposition 4.4.5, (4.4.20) (sharp factor-2 form from p. 101):** for `λ > 0`,
`U 0 ∈ D(φ)`, `inf φ > -∞`, and `0 ≤ T ≤ P.t N`,
`2 ∫_0^T e^{λ_τ t} 𝒟_τ(t) dt ≤ |τ| √(2 P.t N (1 + λ P.t N) (φ(U 0) − inf φ))`. -/
theorem IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      P.mesh * Real.sqrt (2 * P.t N * (1 + lam * P.t N) *
        ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal)) := by
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (lamTau lam P * t) * interpStepDist P U t)
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_sum : 2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      ∑ k ∈ Finset.range N,
        P.step k ^ 2 * Real.exp (lamTau lam P * P.t (k + 1)) * Real.sqrt (discreteDerivSq P U k) := by
    have h0N := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg N)
    have h1 : ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
        ∑ k ∈ Finset.range N,
          ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
      calc ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
          ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (lamTau lam P * t) * interpStepDist P U t :=
            intervalIntegral.integral_mono_interval le_rfl hT hTN
              (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (interpStepDist_nonneg P U t)) h0N
        _ = ∑ k ∈ Finset.range N,
              ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
            rw [← P.t_zero]
            exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
    have hcell : ∀ k, 2 * ∫ t in P.t k..P.t (k + 1),
          Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
        P.step k ^ 2 * Real.exp (lamTau lam P * P.t (k + 1)) *
          Real.sqrt (discreteDerivSq P U k) := by
      intro k
      have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
      have hτ := P.step_pos k
      have hiD : IntervalIntegrable (interpStepDist P U) volume (P.t k) (P.t (k + 1)) := by
        refine (intervalIntegrable_interpStepDist P U (P.t_nonneg (k + 1))).mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
        exact Icc_subset_Icc (P.t_nonneg k) le_rfl
      have hint_D : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
          P.step k / 2 * dist (U (k + 1)) (U k) := by
        have hcongr : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
            ∫ t in P.t k..P.t (k + 1), (1 - P.ell t) * dist (U (k + 1)) (U k) :=
          intervalIntegral.integral_congr_Ioo_of_le hab fun t ht =>
            interpStepDist_of_mem_Ioc P U ⟨ht.1, ht.2.le⟩
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hm := P.integral_one_sub_ell_pow k 1
        norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
        rw [hm]
      have hmono : ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
          Real.exp (lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
        calc ∫ t in P.t k..P.t (k + 1),
              Real.exp (lamTau lam P * t) * interpStepDist P U t
            ≤ ∫ t in P.t k..P.t (k + 1),
                Real.exp (lamTau lam P * P.t (k + 1)) * interpStepDist P U t :=
              intervalIntegral.integral_mono_on hab (hint_all k) (hiD.const_mul _) fun t ht =>
                mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.2 (by nlinarith [ht.2])) (interpStepDist_nonneg P U t)
          _ = Real.exp (lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
              rw [intervalIntegral.integral_const_mul, hint_D]
      have hsqrt_D : P.step k * Real.sqrt (discreteDerivSq P U k) = dist (U (k + 1)) (U k) := by
        rw [discreteDerivSq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq dist_nonneg,
          Real.sqrt_sq hτ.le, dist_comm]
        field_simp [hτ.ne']
      calc 2 * ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t
          ≤ 2 * (Real.exp (lamTau lam P * P.t (k + 1)) *
              (P.step k / 2 * dist (U (k + 1)) (U k))) := by linarith
        _ = P.step k ^ 2 * Real.exp (lamTau lam P * P.t (k + 1)) *
              Real.sqrt (discreteDerivSq P U k) := by
            rw [← hsqrt_D]; ring
    calc 2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
        ≤ 2 * ∑ k ∈ Finset.range N,
            ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
          linarith
      _ = ∑ k ∈ Finset.range N,
            2 * ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
          rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun k _ => hcell k
  -- Cauchy–Schwarz on `∑ τ_k² e^{λ_τ t_{k+1}} √D_k`:
  let f : ℕ → ℝ := fun k => Real.sqrt (2 * P.step k)
  let g : ℕ → ℝ := fun k =>
    Real.sqrt (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2)
  have hterm : ∀ k, P.step k ^ 2 * Real.exp (lamTau lam P * P.t (k + 1)) *
        Real.sqrt (discreteDerivSq P U k) ≤ P.mesh * (f k * g k) := by
    intro k
    have hτ := P.step_pos k
    have hD_nn : 0 ≤ discreteDerivSq P U k := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hfg : f k * g k = P.step k * Real.exp (lamTau lam P * P.t (k + 1)) *
        Real.sqrt (discreteDerivSq P U k) := by
      dsimp only [f, g]
      rw [← Real.sqrt_mul (by positivity)]
      have hsq : 2 * P.step k *
          (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2) =
          (P.step k * Real.exp (lamTau lam P * P.t (k + 1))) ^ 2 * discreteDerivSq P U k := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hfg]
    have hnn : 0 ≤ P.step k * Real.exp (lamTau lam P * P.t (k + 1)) *
        Real.sqrt (discreteDerivSq P U k) := by positivity
    calc P.step k ^ 2 * Real.exp (lamTau lam P * P.t (k + 1)) * Real.sqrt (discreteDerivSq P U k)
        = P.step k * (P.step k * Real.exp (lamTau lam P * P.t (k + 1)) *
            Real.sqrt (discreteDerivSq P U k)) := by ring
      _ ≤ P.mesh * (P.step k * Real.exp (lamTau lam P * P.t (k + 1)) *
            Real.sqrt (discreteDerivSq P U k)) :=
          mul_le_mul_of_nonneg_right (P.step_le_mesh k) hnn
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
  have hf_sq : ∑ k ∈ Finset.range N, f k ^ 2 = 2 * P.t N := by
    have h1 : ∀ k, f k ^ 2 = 2 * P.step k := fun k => Real.sq_sqrt (by positivity [P.step_pos k])
    simp_rw [h1, ← Finset.mul_sum]; rfl
  have hg_sq : ∑ k ∈ Finset.range N, g k ^ 2 =
      ∑ k ∈ Finset.range N,
        P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2 := by
    refine Finset.sum_congr rfl fun k _ => Real.sq_sqrt ?_
    have : 0 ≤ discreteDerivSq P U k := div_nonneg (sq_nonneg _) (sq_nonneg _)
    positivity [P.step_pos k]
  rw [hf_sq, hg_sq] at hcs
  have hsum_D := IsDiscreteSolution.sum_step_exp_discreteDerivSq_le_of_pos hlam hlsc hnb hconv
    hU hU0 hinf_bot N
  have hfg_sum : ∑ k ∈ Finset.range N, f k * g k ≤
      Real.sqrt (2 * P.t N * (1 + lam * P.t N) *
        ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal)) := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, f k * g k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod_le : (∑ k ∈ Finset.range N, f k * g k) ^ 2 ≤
        2 * P.t N * (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by
      calc (∑ k ∈ Finset.range N, f k * g k) ^ 2
          ≤ (2 * P.t N) *
              ∑ k ∈ Finset.range N,
                P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2 := hcs
        _ ≤ (2 * P.t N) * ((1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal)) :=
            mul_le_mul_of_nonneg_left hsum_D (by positivity [P.t_nonneg N])
        _ = 2 * P.t N * (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by ring
    exact Real.le_sqrt_of_sq_le hprod_le
  calc 2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
      ≤ ∑ k ∈ Finset.range N, P.mesh * (f k * g k) :=
        hle_sum.trans (Finset.sum_le_sum fun k _ => hterm k)
    _ = P.mesh * ∑ k ∈ Finset.range N, f k * g k := by rw [← Finset.mul_sum]
    _ ≤ P.mesh * Real.sqrt (2 * P.t N * (1 + lam * P.t N) *
          ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal)) :=
        mul_le_mul_of_nonneg_left hfg_sum P.mesh_pos.le

/-- **AGS Proposition 4.4.5, (4.4.20):** direct corollary without the leading factor of `2`. -/
theorem IsDiscreteSolution.integral_exp_interpStepDist_le_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      P.mesh * Real.sqrt (2 * P.t N * (1 + lam * P.t N) *
        ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal)) := by
  have h := IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_pos hlam hlsc hnb hconv
    hU hU0 hinf_bot hT hTN
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t :=
    intervalIntegral.integral_nonneg_of_forall hT fun t =>
      mul_nonneg (Real.exp_pos _).le (interpStepDist_nonneg P U t)
  linarith

/-- Weighted `λ (1 − ℓ_τ) d²(Ū_τ, U̲_τ)` bound for `λ > 0`, `U 0 ∈ D(φ)`:
`∫_0^T e^{2 λ_τ t} λ (1 − ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t)) dt ≤ λ |τ|² (1 + λ P.t N) (φ(U 0) − inf φ)`. -/
theorem IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    lam * ∫ t in (0 : ℝ)..T,
        Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      lam * P.mesh ^ 2 * (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2))
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * lamTau lam P)
      (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_sum : ∫ t in (0 : ℝ)..T,
        Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      P.mesh ^ 2 * ∑ k ∈ Finset.range N,
        P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2 := by
    have h0N := intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * lamTau lam P)
      (P.t_nonneg N)
    have h1 : ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
        ∑ k ∈ Finset.range N, ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) := by
      calc _ ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * lamTau lam P * t) *
              ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) :=
            intervalIntegral.integral_mono_interval le_rfl hT hTN
              (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le
                (mul_nonneg (by linarith [(P.ell_mem_Icc_all t).2]) (sq_nonneg _))) h0N
        _ = _ := by
            rw [← P.t_zero]
            exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
    have hcell : ∀ k, ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
        P.mesh ^ 2 * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
          discreteDerivSq P U k / 2) := by
      intro k
      have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
      have hτ := P.step_pos k
      have hi1 : IntervalIntegrable
          (fun t => (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
          volume (P.t k) (P.t (k + 1)) := by
        refine (intervalIntegrable_one_sub_ell_mul_dist_sq P U (P.t_nonneg (k + 1))).mono_set ?_
        rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
        exact Icc_subset_Icc (P.t_nonneg k) le_rfl
      have hint_eq : ∫ t in P.t k..P.t (k + 1),
            (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 =
          P.step k / 2 * dist (U (k + 1)) (U k) ^ 2 := by
        have hcongr : ∫ t in P.t k..P.t (k + 1),
              (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 =
            ∫ t in P.t k..P.t (k + 1), (1 - P.ell t) * dist (U (k + 1)) (U k) ^ 2 :=
          intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => by
            have hm : t ∈ Ioc (P.t k) (P.t (k + 1)) := ⟨ht.1, ht.2.le⟩
            rw [P.interp_of_mem_Ioc U hm, P.delayed_of_mem_Ioc U hm]
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hm := P.integral_one_sub_ell_pow k 1
        norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
        rw [hm]
      have hmono : ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
          Real.exp (2 * lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k) ^ 2) := by
        calc _ ≤ ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * P.t (k + 1)) *
                ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) :=
              intervalIntegral.integral_mono_on hab (hint_all k) (hi1.const_mul _) fun t ht =>
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2]))
                  (mul_nonneg (by linarith [(P.ell_mem_Icc_all t).2]) (sq_nonneg _))
          _ = Real.exp (2 * lamTau lam P * P.t (k + 1)) *
                (P.step k / 2 * dist (U (k + 1)) (U k) ^ 2) := by
              rw [intervalIntegral.integral_const_mul, hint_eq]
      have hd_eq : dist (U (k + 1)) (U k) ^ 2 = P.step k ^ 2 * discreteDerivSq P U k := by
        rw [discreteDerivSq, dist_comm]; field_simp [hτ.ne']
      rw [hd_eq] at hmono
      have hD_nn : 0 ≤ discreteDerivSq P U k := div_nonneg (sq_nonneg _) (sq_nonneg _)
      calc _ ≤ P.step k ^ 2 * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              discreteDerivSq P U k / 2) := by linarith
        _ ≤ P.mesh ^ 2 * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              discreteDerivSq P U k / 2) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le (P.step_le_mesh k) 2) (by positivity)
    rw [Finset.mul_sum]
    exact h1.trans (Finset.sum_le_sum fun k _ => hcell k)
  have hsum_D := IsDiscreteSolution.sum_step_exp_discreteDerivSq_le_of_pos hlam hlsc hnb hconv
    hU hU0 hinf_bot N
  calc lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
      ≤ lam * (P.mesh ^ 2 * ∑ k ∈ Finset.range N,
          P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2) :=
        mul_le_mul_of_nonneg_left hle_sum hlam.le
    _ ≤ lam * (P.mesh ^ 2 * ((1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_D (sq_nonneg _)) hlam.le
    _ = lam * P.mesh ^ 2 * (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by ring

/-- **AGS (4.4.24):** for `μ ≥ 0`, `∫_{t_n}^{t_{n+1}} e^{2 μ t} (1 − 2 ℓ_τ(t)) dt ≤ 0`. -/
theorem integral_exp_one_sub_two_ell_nonpos (P : Partition) {mu : ℝ} (hmu : 0 ≤ mu) (n : ℕ) :
    ∫ t in P.t n..P.t (n + 1), Real.exp (2 * mu * t) * (1 - 2 * P.ell t) ≤ 0 := by
  have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
  have hτ := P.step_pos n
  have hcongr : ∫ t in P.t n..P.t (n + 1), Real.exp (2 * mu * t) * (1 - 2 * P.ell t) =
      ∫ t in P.t n..P.t (n + 1), Real.exp (2 * mu * t) * (1 - 2 * ((t - P.t n) / P.step n)) :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => by
      rw [P.ell_of_mem_Ioc ⟨ht.1, ht.2.le⟩]
  rw [hcongr]
  -- Change variable `t = P.t n + u * P.step n`, `u ∈ [0, 1]`:
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun t => Real.exp (2 * mu * t) * (1 - 2 * ((t - P.t n) / P.step n)))
    (a := (0 : ℝ)) (b := 1) (c := P.step n) (d := P.t n) hτ.ne'
  simp only [mul_zero, zero_add, mul_one, add_comm (P.step n) (P.t n), ← P.t_succ n, smul_eq_mul] at hcomp
  have hcongr_u : ∫ u in (0 : ℝ)..1,
      Real.exp (2 * mu * (P.step n * u + P.t n)) *
        (1 - 2 * ((P.step n * u + P.t n - P.t n) / P.step n)) =
      Real.exp (2 * mu * P.t n) *
        ∫ u in (0 : ℝ)..1, Real.exp (2 * mu * P.step n * u) * (1 - 2 * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have h1 : (P.step n * u + P.t n - P.t n) / P.step n = u := by
      rw [add_sub_cancel_right]; field_simp [hτ.ne']
    have h2 : Real.exp (2 * mu * (P.step n * u + P.t n)) =
        Real.exp (2 * mu * P.t n) * Real.exp (2 * mu * P.step n * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  set c := 2 * mu * P.step n
  have hc : 0 ≤ c := by positivity
  -- Split `[0, 1]` at `1 / 2` and reflect `[1/2, 1]` via `u ↦ 1 - u`:
  have hunit : ∫ u in (0 : ℝ)..1, Real.exp (c * u) * (1 - 2 * u) ≤ 0 := by
    have hcont : Continuous (fun u : ℝ => Real.exp (c * u) * (1 - 2 * u)) := by fun_prop
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hcont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    rw [hsplit]
    have hrefl : ∫ u in (1 / 2 : ℝ)..1, Real.exp (c * u) * (1 - 2 * u) =
        ∫ u in (0 : ℝ)..1 / 2, Real.exp (c * (1 - u)) * (2 * u - 1) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => Real.exp (c * x) * (1 - 2 * x)) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
      norm_num at h
      rw [← h]
      refine intervalIntegral.integral_congr fun u _ => by ring
    rw [hrefl, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    have hcont2 : Continuous (fun u : ℝ => Real.exp (c * (1 - u)) * (2 * u - 1)) := by fun_prop
    refine (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((hcont.intervalIntegrable (μ := volume) 0 (1 / 2)).add
        (hcont2.intervalIntegrable (μ := volume) 0 (1 / 2)))
      (intervalIntegrable_const (c := (0 : ℝ))) fun u hu => ?_).trans_eq (by simp)
    have heq : Real.exp (c * u) * (1 - 2 * u) + Real.exp (c * (1 - u)) * (2 * u - 1) =
        (1 - 2 * u) * (Real.exp (c * u) - Real.exp (c * (1 - u))) := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hu.2])
      (sub_nonpos.2 (Real.exp_le_exp.2 (by nlinarith [hu.2])))
  have hval : ∫ t in P.t n..P.t (n + 1),
      Real.exp (2 * mu * t) * (1 - 2 * ((t - P.t n) / P.step n)) =
      P.step n * Real.exp (2 * mu * P.t n) *
        ∫ u in (0 : ℝ)..1, Real.exp (c * u) * (1 - 2 * u) := by
    rw [hcongr_u] at hcomp
    field_simp [hτ.ne'] at hcomp ⊢
    linarith
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hunit

/-- **AGS (4.4.25):** for `λ ≥ 0`, `∫_{t_n}^{t_{n+1}} e^{2 λ_τ t} R_τ(t) dt ≤ τ_{n+1}² e^{2 λ_τ t_{n+1}} E_τ^{n+1}`. -/
theorem IsDiscreteSolution.integral_exp_residual_cell_le_discreteE {φ : X → EReal} {lam : ℝ}
    (hlam : 0 ≤ lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ} (hn : U n ∈ dom φ) :
    ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * residual P φ U t ≤
      P.step n ^ 2 * Real.exp (2 * lamTau lam P * P.t (n + 1)) * discreteE P φ U n := by
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam
  have hab : P.t n ≤ P.t (n + 1) := (P.t_strictMono (Nat.lt_succ_self n)).le
  have hτ := P.step_pos n
  obtain ⟨-, hslope2, -⟩ := IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU hn
  have hD_nn : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_nn : 0 ≤ discreteE P φ U n := by
    rw [discreteE]
    have hmul := mul_le_mul_of_nonneg_left hslope2 (div_nonneg hτ.le (by norm_num : (0 : ℝ) ≤ 2))
    have h1 : P.step n / 2 * (2 / P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
        P.step n / 2 * discreteDerivSq P U n)) =
        (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n := by
      field_simp [hτ.ne']
    rw [h1] at hmul
    have hnonneg : 0 ≤ lam * P.step n ^ 2 / 2 * discreteDerivSq P U n := by positivity
    have hrew : P.step n / 2 * ((1 + lam * P.step n) * discreteDerivSq P U n) =
        P.step n / 2 * discreteDerivSq P U n + lam * P.step n ^ 2 / 2 * discreteDerivSq P U n := by
      ring
    rw [hrew] at hmul
    have h2 : P.step n * discreteDerivSq P U n ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
      linarith
    have h3 := (le_div_iff₀ hτ).2 (by linarith : discreteDerivSq P U n * P.step n ≤
      (φ (U n)).toReal - (φ (U (n + 1))).toReal)
    linarith
  have hcongr : ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * residual P φ U t =
      (2 * P.step n * discreteE P φ U n) *
          (∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * (1 - P.ell t)) +
        (P.step n * discreteDerivSq P U n) *
          (∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * (1 - 2 * P.ell t)) := by
    have hi1 : IntervalIntegrable (fun t => Real.exp (2 * lamTau lam P * t) * (1 - P.ell t))
        volume (P.t n) (P.t (n + 1)) := by
      refine (intervalIntegrable_congr (g := fun t =>
        Real.exp (2 * lamTau lam P * t) * (1 - (t - P.t n) / P.step n)) ?_).2
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro t ht; rw [uIoc_of_le hab] at ht; simp [P.ell_of_mem_Ioc ht]
    have hi2 : IntervalIntegrable (fun t => Real.exp (2 * lamTau lam P * t) * (1 - 2 * P.ell t))
        volume (P.t n) (P.t (n + 1)) := by
      refine (intervalIntegrable_congr (g := fun t =>
        Real.exp (2 * lamTau lam P * t) * (1 - 2 * ((t - P.t n) / P.step n))) ?_).2
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro t ht; rw [uIoc_of_le hab] at ht; simp [P.ell_of_mem_Ioc ht]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _)]
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => ?_
    rw [residual_eq P φ U ⟨ht.1, ht.2.le⟩]; ring
  rw [hcongr]
  have hterm2 : (P.step n * discreteDerivSq P U n) *
      (∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * (1 - 2 * P.ell t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ.le hD_nn)
      (integral_exp_one_sub_two_ell_nonpos P hL_nn n)
  have hterm1 : ∫ t in P.t n..P.t (n + 1), Real.exp (2 * lamTau lam P * t) * (1 - P.ell t) ≤
      Real.exp (2 * lamTau lam P * P.t (n + 1)) * (P.step n / 2) := by
    have hi1 : IntervalIntegrable (fun t => Real.exp (2 * lamTau lam P * t) * (1 - P.ell t))
        volume (P.t n) (P.t (n + 1)) := by
      refine (intervalIntegrable_congr (g := fun t =>
        Real.exp (2 * lamTau lam P * t) * (1 - (t - P.t n) / P.step n)) ?_).2
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro t ht; rw [uIoc_of_le hab] at ht; simp [P.ell_of_mem_Ioc ht]
    have hi2 : IntervalIntegrable (fun t => 1 - P.ell t) volume (P.t n) (P.t (n + 1)) := by
      refine (intervalIntegrable_congr (g := fun t => 1 - (t - P.t n) / P.step n) ?_).2
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro t ht; rw [uIoc_of_le hab] at ht; simp [P.ell_of_mem_Ioc ht]
    calc _ ≤ ∫ t in P.t n..P.t (n + 1),
            Real.exp (2 * lamTau lam P * P.t (n + 1)) * (1 - P.ell t) :=
          intervalIntegral.integral_mono_on hab hi1 (hi2.const_mul _) fun t ht =>
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2]))
              (by linarith [(P.ell_mem_Icc_all t).2])
      _ = Real.exp (2 * lamTau lam P * P.t (n + 1)) * (P.step n / 2) := by
          rw [intervalIntegral.integral_const_mul]
          have hm := P.integral_one_sub_ell_pow n 1
          norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
          rw [hm]
  have h1 := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 2 * P.step n * discreteE P φ U n)
  linarith

/-- **AGS Proposition 4.4.5, (4.4.21):** for `λ > 0`, `U 0 ∈ D(|∂φ|)`, and `0 ≤ T ≤ P.t N`,
`R_τ(T) ≤ (1/2) |τ|² (1 + λ P.t N) |∂φ|²(U 0)`. -/
theorem IsDiscreteSolution.residualSup_le_slope_of_pos {φ : X → EReal} {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    residualSup P φ U (lamTau lam P) T ≤
      P.mesh ^ 2 / 2 * (1 + lam * P.t N) * (metricSlope φ (U 0)).toReal ^ 2 := by
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have hfin_all := (antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0).1
  have hanti_sq := antitone_exp_two_mul_metricSlope_sq hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  set g : ℕ → ℝ := fun k => Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2
  have hg0 : g 0 = (metricSlope φ (U 0)).toReal ^ 2 := by simp [g]
  have hg_le0 : ∀ k, g k ≤ g 0 := fun k => hanti_sq (Nat.zero_le k)
  refine residualSup_le_of_cell_split P φ U (lamTau lam P) hT hTN
    (by positivity [P.t_nonneg N]) ?_
  intro m hmN
  -- Bound each full cell `k < m` via (4.4.25) and (4.1.10):
  have hfull : ∀ k, ∫ r in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * r) * residual P φ U r ≤
      P.mesh ^ 2 / 2 * (g k - g (k + 1)) + lam * P.mesh ^ 2 / 2 * P.step k * g 0 := by
    intro k
    have hτ := P.step_pos k
    have hadm := hP k
    have h4425 := IsDiscreteSolution.integral_exp_residual_cell_le_discreteE hlam.le hlsc hnb hconv
      hU (hdom k)
    obtain ⟨hslope1, -, hslope3⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom k)
    have hD_ge : (metricSlope φ (U (k + 1))).toReal ^ 2 ≤ discreteDerivSq P U k :=
      le_of_mul_le_mul_left hslope1 hadm
    have h2E : 2 * discreteE P φ U k ≤
        (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) -
          (metricSlope φ (U (k + 1))).toReal ^ 2 := by
      have h3 := hslope3 (hfin_all k)
      have hid : 2 * discreteE P φ U k =
          2 / P.step k * ((φ (U k)).toReal - (φ (U (k + 1))).toReal -
            P.step k / 2 * discreteDerivSq P U k) - discreteDerivSq P U k := by
        rw [discreteE]; field_simp [hτ.ne']; ring
      linarith
    have hsplit : (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) -
          (metricSlope φ (U (k + 1))).toReal ^ 2 =
        lam * P.step k / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 +
          (1 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 -
            (metricSlope φ (U (k + 1))).toReal ^ 2) := by
      field_simp [hadm.ne']; ring
    have hexp_sq := exp_two_lamTau_t_succ_div_sq_le hmesh k
    have hcell1 : P.step k ^ 2 * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteE P φ U k ≤
        P.step k ^ 2 / 2 * (g k - g (k + 1)) + lam * P.step k ^ 3 / 2 * g k := by
      have hmul := mul_le_mul_of_nonneg_left (h2E.trans_eq hsplit)
        (by positivity : 0 ≤ P.step k ^ 2 / 2 * Real.exp (2 * lamTau lam P * P.t (k + 1)))
      have hL : P.step k ^ 2 / 2 * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
          (2 * discreteE P φ U k) =
          P.step k ^ 2 * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteE P φ U k := by ring
      rw [hL] at hmul
      have hterm_sq : Real.exp (2 * lamTau lam P * P.t (k + 1)) / (1 + lam * P.step k) ^ 2 *
            (metricSlope φ (U k)).toReal ^ 2 ≤ g k :=
        mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
      have hR : P.step k ^ 2 / 2 * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
            (lam * P.step k / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 +
              (1 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 -
                (metricSlope φ (U (k + 1))).toReal ^ 2)) =
          lam * P.step k ^ 3 / 2 *
            (Real.exp (2 * lamTau lam P * P.t (k + 1)) / (1 + lam * P.step k) ^ 2 *
              (metricSlope φ (U k)).toReal ^ 2) +
          P.step k ^ 2 / 2 *
            (Real.exp (2 * lamTau lam P * P.t (k + 1)) / (1 + lam * P.step k) ^ 2 *
              (metricSlope φ (U k)).toReal ^ 2 - g (k + 1)) := by
        dsimp only [g]; ring
      rw [hR] at hmul
      have h1 := mul_le_mul_of_nonneg_left hterm_sq (by positivity : 0 ≤ lam * P.step k ^ 3 / 2)
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hterm_sq (g (k + 1)))
        (by positivity : 0 ≤ P.step k ^ 2 / 2)
      linarith
    have hdiff_nn : 0 ≤ g k - g (k + 1) := sub_nonneg.2 (hanti_sq (Nat.le_succ k))
    have hstep_sq : P.step k ^ 2 ≤ P.mesh ^ 2 := pow_le_pow_left₀ hτ.le (P.step_le_mesh k) 2
    have hA : P.step k ^ 2 / 2 * (g k - g (k + 1)) ≤ P.mesh ^ 2 / 2 * (g k - g (k + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
    have hB : lam * P.step k ^ 3 / 2 * g k ≤ lam * P.mesh ^ 2 / 2 * P.step k * g 0 := by
      have hg_nn : 0 ≤ g k := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      calc lam * P.step k ^ 3 / 2 * g k
          = (lam * P.step k / 2) * (P.step k ^ 2 * g k) := by ring
        _ ≤ (lam * P.step k / 2) * (P.mesh ^ 2 * g 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hstep_sq (hg_le0 k) hg_nn (sq_nonneg _))
              (by positivity)
        _ = lam * P.mesh ^ 2 / 2 * P.step k * g 0 := by ring
    exact h4425.trans (hcell1.trans (by linarith))
  -- Bound the last cell `m` via (4.4.14):
  have hlast : ∫ r in P.t m..P.t (m + 1),
        Real.exp (2 * lamTau lam P * r) * max (residual P φ U r) 0 ≤
      P.mesh ^ 2 / 2 * g m + lam * P.mesh ^ 2 / 2 * P.step m * g 0 := by
    have hτ := P.step_pos m
    have hadm := hP m
    have h4414 := IsDiscreteSolution.integral_exp_posPart_residual_cell_le_slope hlsc hnb hconv hP
      hU (hdom m) (hfin_all m) (lamTau lam P)
    have hmax : max (Real.exp (2 * lamTau lam P * P.t m))
        (Real.exp (2 * lamTau lam P * P.t (m + 1))) =
        Real.exp (2 * lamTau lam P * P.t (m + 1)) := by
      refine max_eq_right (Real.exp_le_exp.2 ?_)
      nlinarith [P.t_strictMono (Nat.lt_succ_self m)]
    rw [hmax] at h4414
    have hexp_sq := exp_two_lamTau_t_succ_div_sq_le hmesh m
    have hrew : P.step m ^ 2 *
          (Real.exp (2 * lamTau lam P * P.t (m + 1)) / (2 * (1 + lam * P.step m))) *
          (metricSlope φ (U m)).toReal ^ 2 =
        (P.step m ^ 2 / 2 + lam * P.step m ^ 3 / 2) *
          (Real.exp (2 * lamTau lam P * P.t (m + 1)) / (1 + lam * P.step m) ^ 2 *
            (metricSlope φ (U m)).toReal ^ 2) := by
      field_simp [hadm.ne']
    rw [hrew] at h4414
    have hterm_sq : Real.exp (2 * lamTau lam P * P.t (m + 1)) / (1 + lam * P.step m) ^ 2 *
          (metricSlope φ (U m)).toReal ^ 2 ≤ g m :=
      mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
    have hstep_sq : P.step m ^ 2 ≤ P.mesh ^ 2 := pow_le_pow_left₀ hτ.le (P.step_le_mesh m) 2
    have hgm_nn : 0 ≤ g m := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    calc _ ≤ (P.step m ^ 2 / 2 + lam * P.step m ^ 3 / 2) * g m :=
          h4414.trans (mul_le_mul_of_nonneg_left hterm_sq (by positivity))
      _ = P.step m ^ 2 / 2 * g m + (lam * P.step m / 2) * (P.step m ^ 2 * g m) := by ring
      _ ≤ P.mesh ^ 2 / 2 * g m + (lam * P.step m / 2) * (P.mesh ^ 2 * g 0) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hgm_nn)
            (mul_le_mul_of_nonneg_left (mul_le_mul hstep_sq (hg_le0 m) hgm_nn (sq_nonneg _))
              (by positivity))
      _ = P.mesh ^ 2 / 2 * g m + lam * P.mesh ^ 2 / 2 * P.step m * g 0 := by ring
  -- Combine telescoping sum `0..m-1` + last cell `m`:
  have hsum : ∑ k ∈ Finset.range m,
        ∫ r in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * r) * residual P φ U r ≤
      P.mesh ^ 2 / 2 * (g 0 - g m) + lam * P.mesh ^ 2 / 2 * P.t m * g 0 := by
    calc _ ≤ ∑ k ∈ Finset.range m,
            (P.mesh ^ 2 / 2 * (g k - g (k + 1)) + lam * P.mesh ^ 2 / 2 * P.step k * g 0) :=
          Finset.sum_le_sum fun k _ => hfull k
      _ = P.mesh ^ 2 / 2 * (g 0 - g m) + lam * P.mesh ^ 2 / 2 * P.t m * g 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub']
          have hst : ∑ k ∈ Finset.range m, lam * P.mesh ^ 2 / 2 * P.step k * g 0 =
              lam * P.mesh ^ 2 / 2 * P.t m * g 0 := by
            have : (fun k => lam * P.mesh ^ 2 / 2 * P.step k * g 0) =
                fun k => (lam * P.mesh ^ 2 / 2 * g 0) * P.step k := by ext k; ring
            rw [this, ← Finset.mul_sum, show ∑ k ∈ Finset.range m, P.step k = P.t m from rfl]; ring
          rw [hst]
  have htmN : P.t (m + 1) ≤ P.t N := P.t_strictMono.monotone (Nat.succ_le_of_lt hmN)
  have hcomb : (P.mesh ^ 2 / 2 * (g 0 - g m) + lam * P.mesh ^ 2 / 2 * P.t m * g 0) +
        (P.mesh ^ 2 / 2 * g m + lam * P.mesh ^ 2 / 2 * P.step m * g 0) =
      P.mesh ^ 2 / 2 * (1 + lam * P.t (m + 1)) * g 0 := by
    rw [P.t_succ m]; ring
  have hmon : P.mesh ^ 2 / 2 * (1 + lam * P.t (m + 1)) * g 0 ≤
      P.mesh ^ 2 / 2 * (1 + lam * P.t N) * g 0 := by
    have hg0_nn : 0 ≤ g 0 := by rw [hg0]; exact sq_nonneg _
    gcongr
  rw [hg0] at hmon hcomb hsum hlast
  linarith

/-- **AGS Proposition 4.4.5, (4.4.22):** for `λ > 0`, `U 0 ∈ D(|∂φ|)`, and `0 ≤ T ≤ P.t N`,
`2 ∫_0^T e^{λ_τ t} 𝒟_τ(t) dt ≤ P.t N * |τ| * |∂φ|(U 0)`. -/
theorem IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_slope_of_pos {φ : X → EReal}
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      P.t N * P.mesh * (metricSlope φ (U 0)).toReal := by
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have ⟨hfin_all, hanti⟩ := antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (lamTau lam P * t) * interpStepDist P U t)
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_sum : 2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      ∑ k ∈ Finset.range N,
        2 * ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t := by
    have h0N := intervalIntegrable_exp_mul_interpStepDist P U (lamTau lam P) (P.t_nonneg N)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
        ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (lamTau lam P * t) * interpStepDist P U t :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (interpStepDist_nonneg P U t)) h0N
      _ = _ := by
          rw [← P.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
  have hcell : ∀ k, 2 * ∫ t in P.t k..P.t (k + 1),
        Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
      (P.mesh * (metricSlope φ (U 0)).toReal) * P.step k := by
    intro k
    have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
    have hτ := P.step_pos k
    have hadm := hP k
    have hiD : IntervalIntegrable (interpStepDist P U) volume (P.t k) (P.t (k + 1)) := by
      refine (intervalIntegrable_interpStepDist P U (P.t_nonneg (k + 1))).mono_set ?_
      rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
      exact Icc_subset_Icc (P.t_nonneg k) le_rfl
    have hint_D : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
        P.step k / 2 * dist (U (k + 1)) (U k) := by
      have hcongr : ∫ t in P.t k..P.t (k + 1), interpStepDist P U t =
          ∫ t in P.t k..P.t (k + 1), (1 - P.ell t) * dist (U (k + 1)) (U k) :=
        intervalIntegral.integral_congr_Ioo_of_le hab fun t ht =>
          interpStepDist_of_mem_Ioc P U ⟨ht.1, ht.2.le⟩
      rw [hcongr, intervalIntegral.integral_mul_const]
      have hm := P.integral_one_sub_ell_pow k 1
      norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
      rw [hm]
    have h1 : 2 * ∫ t in P.t k..P.t (k + 1),
          Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
        P.step k * Real.exp (lamTau lam P * P.t (k + 1)) * dist (U (k + 1)) (U k) := by
      have hmono : ∫ t in P.t k..P.t (k + 1),
            Real.exp (lamTau lam P * t) * interpStepDist P U t ≤
          Real.exp (lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
        calc _ ≤ ∫ t in P.t k..P.t (k + 1),
                Real.exp (lamTau lam P * P.t (k + 1)) * interpStepDist P U t :=
              intervalIntegral.integral_mono_on hab (hint_all k) (hiD.const_mul _) fun t ht =>
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2]))
                  (interpStepDist_nonneg P U t)
          _ = Real.exp (lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k)) := by
              rw [intervalIntegral.integral_const_mul, hint_D]
      linarith
    obtain ⟨-, hslope2, hslope3⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom k)
    have hdist_le : dist (U (k + 1)) (U k) ≤
        P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal := by
      have hcomb := hslope2.trans (hslope3 (hfin_all k))
      have hsq : dist (U (k + 1)) (U k) ^ 2 ≤
          (P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal) ^ 2 := by
        rw [dist_comm]
        have hmul := mul_le_mul_of_nonneg_right hcomb hadm.le
        rw [div_mul_cancel₀ _ hadm.ne'] at hmul
        rw [discreteDerivSq] at hmul
        have h2 := mul_le_mul_of_nonneg_right (by linarith :
          dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 ≤
            (metricSlope φ (U k)).toReal ^ 2) (sq_nonneg (P.step k / (1 + lam * P.step k)))
        have hL : dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 *
            (P.step k / (1 + lam * P.step k)) ^ 2 = dist (U k) (U (k + 1)) ^ 2 := by
          rw [div_pow]
          have h1' : (1 + lam * P.step k) ^ 2 ≠ 0 := (sq_pos_of_pos hadm).ne'
          have h2' : P.step k ^ 2 ≠ 0 := (sq_pos_of_pos hτ).ne'
          calc dist (U k) (U (k + 1)) ^ 2 / P.step k ^ 2 * (1 + lam * P.step k) ^ 2 *
                (P.step k ^ 2 / (1 + lam * P.step k) ^ 2)
              = dist (U k) (U (k + 1)) ^ 2 * ((P.step k ^ 2 / P.step k ^ 2) *
                  ((1 + lam * P.step k) ^ 2 / (1 + lam * P.step k) ^ 2)) := by ring
            _ = dist (U k) (U (k + 1)) ^ 2 := by rw [div_self h2', div_self h1', mul_one, mul_one]
        rw [hL] at h2
        calc dist (U k) (U (k + 1)) ^ 2 ≤ _ := h2
          _ = _ := by ring
      have hnn : 0 ≤ P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal :=
        mul_nonneg (div_nonneg hτ.le hadm.le) (EReal.toReal_nonneg (metricSlope_nonneg φ _))
      nlinarith [dist_nonneg (x := U (k + 1)) (y := U k)]
    have hexp_div := exp_lamTau_t_succ_div_le hmesh k
    have hmono0 : Real.exp (lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ≤
        (metricSlope φ (U 0)).toReal := by
      simpa [P.t_zero] using hanti (Nat.zero_le k)
    have hms_nn : 0 ≤ (metricSlope φ (U k)).toReal :=
      EReal.toReal_nonneg (metricSlope_nonneg φ _)
    have hmesh_nn : 0 ≤ P.mesh := P.mesh_pos.le
    calc 2 * ∫ t in P.t k..P.t (k + 1), Real.exp (lamTau lam P * t) * interpStepDist P U t
        ≤ P.step k * Real.exp (lamTau lam P * P.t (k + 1)) * dist (U (k + 1)) (U k) := h1
      _ ≤ P.step k * Real.exp (lamTau lam P * P.t (k + 1)) *
            (P.step k / (1 + lam * P.step k) * (metricSlope φ (U k)).toReal) := by
          gcongr
      _ = P.step k * (Real.exp (lamTau lam P * P.t (k + 1)) / (1 + lam * P.step k) *
            (metricSlope φ (U k)).toReal) * P.step k := by ring
      _ ≤ P.step k * (Real.exp (lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal) *
            P.step k := by
          gcongr
      _ ≤ P.mesh * (metricSlope φ (U 0)).toReal * P.step k := by
          gcongr
          exact P.step_le_mesh k
  calc 2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t
      ≤ ∑ k ∈ Finset.range N, (P.mesh * (metricSlope φ (U 0)).toReal) * P.step k :=
        hle_sum.trans (Finset.sum_le_sum fun k _ => hcell k)
    _ = P.t N * P.mesh * (metricSlope φ (U 0)).toReal := by
        rw [← Finset.mul_sum, show ∑ k ∈ Finset.range N, P.step k = P.t N from rfl]; ring

/-- Weighted `λ (1 − ℓ_τ) d²(Ū_τ, U̲_τ)` bound for `λ > 0`, `U 0 ∈ D(|∂φ|)`:
`λ ∫_0^T e^{2 λ_τ t} (1 − ℓ_τ(t)) d²(Ū_τ(t), U̲_τ(t)) dt ≤ (λ / 2) |τ|² P.t N |∂φ|²(U 0)`. -/
theorem IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_slope_of_pos {φ : X → EReal}
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin0 : metricSlope φ (U 0) ≠ ⊤) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    lam * ∫ t in (0 : ℝ)..T,
        Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      lam / 2 * P.mesh ^ 2 * P.t N * (metricSlope φ (U 0)).toReal ^ 2 := by
  have hmesh : 0 < 1 + lam * P.mesh := by nlinarith [P.mesh_pos]
  have hP := one_add_mul_step_pos hmesh
  have hL_nn : 0 ≤ lamTau lam P := lamTau_nonneg hlam.le
  have hdom : ∀ k, U k ∈ dom φ := fun k => by
    cases k with
    | zero => exact hU0
    | succ j => exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU
        (subset_closure hU0) j).2
  have hfin_all := (antitone_exp_mul_metricSlope_toReal hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0).1
  have hanti_sq := antitone_exp_two_mul_metricSlope_sq hnb hconv.hasConvexMMFunctional
    hmesh hU hU0 hfin0
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2))
      volume (P.t k) (P.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * lamTau lam P)
      (P.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (P.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (P.t_nonneg (k + 1))]
    exact Icc_subset_Icc (P.t_nonneg k) le_rfl
  have hle_sum : ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      ∑ k ∈ Finset.range N, ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) := by
    have h0N := intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * lamTau lam P)
      (P.t_nonneg N)
    calc _ ≤ ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * lamTau lam P * t) *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (by linarith [(P.ell_mem_Icc_all t).2]) (sq_nonneg _))) h0N
      _ = _ := by
          rw [← P.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
  have hcell : ∀ k, ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      (P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2) * P.step k := by
    intro k
    have hab : P.t k ≤ P.t (k + 1) := (P.t_strictMono (Nat.lt_succ_self k)).le
    have hτ := P.step_pos k
    have hadm := hP k
    have hi1 : IntervalIntegrable
        (fun t => (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
        volume (P.t k) (P.t (k + 1)) := by
      refine (intervalIntegrable_one_sub_ell_mul_dist_sq P U (P.t_nonneg (k + 1))).mono_set ?_
      rw [uIcc_of_le hab, uIcc_of_le (P.t_nonneg (k + 1))]
      exact Icc_subset_Icc (P.t_nonneg k) le_rfl
    have hint_eq : ∫ t in P.t k..P.t (k + 1),
          (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 =
        P.step k / 2 * dist (U (k + 1)) (U k) ^ 2 := by
      have hcongr : ∫ t in P.t k..P.t (k + 1),
            (1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 =
          ∫ t in P.t k..P.t (k + 1), (1 - P.ell t) * dist (U (k + 1)) (U k) ^ 2 :=
        intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => by
          have hm : t ∈ Ioc (P.t k) (P.t (k + 1)) := ⟨ht.1, ht.2.le⟩
          rw [P.interp_of_mem_Ioc U hm, P.delayed_of_mem_Ioc U hm]
      rw [hcongr, intervalIntegral.integral_mul_const]
      have hm := P.integral_one_sub_ell_pow k 1
      norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
      rw [hm]
    have hmono : ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
        Real.exp (2 * lamTau lam P * P.t (k + 1)) * (P.step k / 2 * dist (U (k + 1)) (U k) ^ 2) := by
      calc _ ≤ ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) :=
            intervalIntegral.integral_mono_on hab (hint_all k) (hi1.const_mul _) fun t ht =>
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [ht.2]))
                (mul_nonneg (by linarith [(P.ell_mem_Icc_all t).2]) (sq_nonneg _))
        _ = Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              (P.step k / 2 * dist (U (k + 1)) (U k) ^ 2) := by
            rw [intervalIntegral.integral_const_mul, hint_eq]
    obtain ⟨-, hslope2, hslope3⟩ :=
      IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU (hdom k)
    have hdist_sq : dist (U (k + 1)) (U k) ^ 2 ≤
        P.step k ^ 2 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 := by
      rw [dist_comm]
      have hcomb := hslope2.trans (hslope3 (hfin_all k))
      have hD_le : discreteDerivSq P U k ≤
          (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hadm)]
        have hmul := mul_le_mul_of_nonneg_right hcomb hadm.le
        rw [div_mul_cancel₀ _ hadm.ne'] at hmul
        linarith
      rw [discreteDerivSq, div_le_iff₀ (sq_pos_of_pos hτ)] at hD_le
      calc dist (U k) (U (k + 1)) ^ 2
          ≤ (metricSlope φ (U k)).toReal ^ 2 / (1 + lam * P.step k) ^ 2 * P.step k ^ 2 := hD_le
        _ = P.step k ^ 2 / (1 + lam * P.step k) ^ 2 * (metricSlope φ (U k)).toReal ^ 2 := by ring
    have hexp_sq := exp_two_lamTau_t_succ_div_sq_le hmesh k
    have hmono0 : Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2 ≤
        (metricSlope φ (U 0)).toReal ^ 2 := by
      simpa [P.t_zero] using hanti_sq (Nat.zero_le k)
    calc ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
        ≤ Real.exp (2 * lamTau lam P * P.t (k + 1)) *
            (P.step k / 2 * (P.step k ^ 2 / (1 + lam * P.step k) ^ 2 *
              (metricSlope φ (U k)).toReal ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdist_sq (by positivity)) (Real.exp_pos _).le)
      _ = P.step k ^ 2 / 2 *
            (Real.exp (2 * lamTau lam P * P.t (k + 1)) / (1 + lam * P.step k) ^ 2 *
              (metricSlope φ (U k)).toReal ^ 2) * P.step k := by ring
      _ ≤ P.step k ^ 2 / 2 *
            (Real.exp (2 * lamTau lam P * P.t k) * (metricSlope φ (U k)).toReal ^ 2) *
            P.step k := by
          gcongr
      _ ≤ P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2 * P.step k := by
          gcongr
          exact P.step_le_mesh k
  calc lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
      ≤ lam * ∑ k ∈ Finset.range N, (P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2) * P.step k :=
        mul_le_mul_of_nonneg_left (hle_sum.trans (Finset.sum_le_sum fun k _ => hcell k)) hlam.le
    _ = lam / 2 * P.mesh ^ 2 * P.t N * (metricSlope φ (U 0)).toReal ^ 2 := by
        rw [← Finset.mul_sum, show ∑ k ∈ Finset.range N, P.step k = P.t N from rfl]; ring

end Proposition445

end GradientFlows
