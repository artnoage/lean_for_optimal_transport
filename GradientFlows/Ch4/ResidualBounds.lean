module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Interpolation

/-!
# AGS Section 4.4.1: the residual for `λ = 0` (Lemma 4.4.1, Corollary 4.4.2)

Formalises `AGS-4.4.1` (p. 97) and `AGS-4.4.2` (pp. 97–98). Cells are `(t_n, t_{n+1}]` with step
`τ = P.step n`; the book's `N`-th cell is our cell `n = N − 1`, and the book's `I_τ(T)` is
`∫_{t_n}^T R_τ` for `T ∈ (t_n, t_{n+1}]`.

* `residual_eqOn` : on a cell `R_τ` is the affine function (4.1.9b) of time.
* `intervalIntegrable_residual_nodes` : `R_τ` is integrable between any two nodes.
* `integral_residual_cell` : **(4.4.2)**, `∫_{cell} R_τ = τ² E_τ` (any `λ`).
* `integral_residual_partial_le` : **(4.4.3), first inequality**,
  `∫_{t_n}^T R_τ ≤ τ (φ(Uⁿ) − φ(Uⁿ⁺¹) − τD/2)` for `T` in the cell (any `λ`).
* `IsDiscreteSolution.integral_residual_partial_le_slope` : **(4.4.3), second inequality**.
* `IsDiscreteSolution.discreteE_le` : **(4.4.4)**.
* `integral_residual_eq_sum` : **(4.4.5)**, with equality.
* `IsDiscreteSolution.sum_residual_le_moreauYosida` : **(4.4.7), corrected**: the bound holds with
  `φ_{T_τ}`, `T_τ = t_{n+1}` the first node `≥ T` (as printed, with `φ_T`, it fails
  between nodes).
* `IsDiscreteSolution.sum_residual_le_slope` : **(4.4.8)**.
* `IsDiscreteSolution.step_mul_discreteE_le` : **(4.4.11)**.
* `IsDiscreteSolution.integral_residual_le_uniform` : **(4.4.9)** for uniform partitions.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2 MeasureTheory intervalIntegral

variable {X : Type*} [MetricSpace X]

section Integrals

variable (P : Partition) (φ : X → EReal) (U : ℕ → X)

/-- An antiderivative of `residualCell`. -/
theorem hasDerivAt_residualCell_primitive (n : ℕ) (s : ℝ) :
    HasDerivAt (fun r => P.step n * discreteE P φ U n * (2 * (r - P.t n) - (r - P.t n) ^ 2 / P.step n) +
      P.step n * discreteDerivSq P U n * ((r - P.t n) - (r - P.t n) ^ 2 / P.step n))
      (residualCell P φ U n s) s := by
  have hτ := (P.step_pos n).ne'
  have h1 : HasDerivAt (fun r => r - P.t n) 1 s := (hasDerivAt_id s).sub_const _
  have h2 := h1.pow 2
  have := (((h1.const_mul 2).sub (h2.div_const (P.step n))).const_mul
      (P.step n * discreteE P φ U n)).add
    ((h1.sub (h2.div_const (P.step n))).const_mul (P.step n * discreteDerivSq P U n))
  convert this using 1
  simp only [residualCell, Nat.cast_ofNat]
  field_simp
  ring

/-- `R_τ` is interval integrable between any two nodes. -/
theorem intervalIntegrable_residual_nodes {m n : ℕ} :
    IntervalIntegrable (residual P φ U) volume (P.t m) (P.t n) := by
  wlog hmn : m ≤ n generalizing m n
  · exact (this (le_of_not_ge hmn)).symm
  induction n, hmn using Nat.le_induction with
  | base => exact IntervalIntegrable.refl
  | succ k hk ih =>
    exact ih.trans (intervalIntegrable_residual_cell P φ U k le_rfl
      (P.t_strictMono (Nat.lt_succ_self k)).le le_rfl)

/-- **AGS (4.4.2):** `∫_{t_n}^{t_{n+1}} R_τ = τ² E_τ`. -/
theorem integral_residual_cell (n : ℕ) :
    ∫ s in P.t n..P.t (n + 1), residual P φ U s = P.step n ^ 2 * discreteE P φ U n := by
  have hlt := P.t_strictMono (Nat.lt_succ_self n)
  rw [integral_congr_uIoo (g := residualCell P φ U n) fun s hs => by
    rw [uIoo_of_le hlt.le] at hs
    exact residual_eqOn P φ U n ⟨hs.1, hs.2.le⟩]
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_residualCell_primitive P φ U n s)
    ((continuous_residualCell P φ U n).intervalIntegrable _ _), P.t_succ]
  have := (P.step_pos n).ne'
  field_simp
  ring

/-- **AGS (4.4.3), first inequality** (any `λ`): for `T ∈ (t_n, t_{n+1}]`,
`∫_{t_n}^T R_τ ≤ τ (φ(Uⁿ) − φ(Uⁿ⁺¹) − τD/2)` when the bracket is nonnegative. -/
theorem integral_residual_partial_le (n : ℕ) {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1)))
    (hg : 0 ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n)
    (hD : 0 ≤ discreteDerivSq P U n) :
    ∫ s in P.t n..T, residual P φ U s ≤
      P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
        P.step n / 2 * discreteDerivSq P U n) := by
  set g := (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n
  have hτ := P.step_pos n
  have hcell := P.t_succ n
  rw [integral_congr_uIoo (g := residualCell P φ U n) fun s hs => by
    rw [uIoo_of_le hT.1.le] at hs
    exact residual_eqOn P φ U n ⟨hs.1, hs.2.le.trans hT.2⟩]
  -- the bound `R ≤ 2(1 − ℓ) g` on the cell
  set B : ℝ → ℝ := fun s => 2 * (1 - (s - P.t n) / P.step n) * g
  have hB : ∀ s ∈ Icc (P.t n) T, residualCell P φ U n s ≤ B s := by
    intro s hs
    have hℓ0 : 0 ≤ (s - P.t n) / P.step n := div_nonneg (by linarith [hs.1]) hτ.le
    have hE : P.step n * discreteE P φ U n = (φ (U n)).toReal - (φ (U (n + 1))).toReal -
        P.step n * discreteDerivSq P U n := by
      rw [discreteE]; field_simp
    simp only [residualCell, B, g]
    nlinarith [mul_nonneg (mul_nonneg hℓ0 hτ.le) hD]
  have hBc : Continuous B := by simp only [B]; fun_prop
  refine (integral_mono_on hT.1.le ((continuous_residualCell P φ U n).intervalIntegrable _ _)
    (hBc.intervalIntegrable _ _) hB).trans ?_
  have hprim : ∀ s, HasDerivAt (fun r => g * (2 * (r - P.t n) - (r - P.t n) ^ 2 / P.step n))
      (B s) s := by
    intro s
    have h1 : HasDerivAt (fun r => r - P.t n) 1 s := (hasDerivAt_id s).sub_const _
    have := (((h1.const_mul 2).sub ((h1.pow 2).div_const (P.step n))).const_mul g)
    convert this using 1
    simp only [B, Nat.cast_ofNat]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hprim s) (hBc.intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, zero_pow two_ne_zero, zero_div, sub_zero]
  have hx : T - P.t n ≤ P.step n := by linarith [hT.2]
  have hx0 : 0 ≤ T - P.t n := by linarith [hT.1]
  have key : 2 * (T - P.t n) - (T - P.t n) ^ 2 / P.step n ≤ P.step n := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hτ]
    nlinarith [sq_nonneg (T - P.t n - P.step n)]
  nlinarith

/-- **AGS (4.4.5)** (with equality): for `T ∈ (t_n, t_{n+1}]`,
`∫_0^T R_τ = ∑_{k<n} τ_k² E_τ^k + ∫_{t_n}^T R_τ`. -/
theorem integral_residual_eq_sum (n : ℕ) {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    ∫ s in (0 : ℝ)..T, residual P φ U s =
      ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k +
        ∫ s in P.t n..T, residual P φ U s := by
  have hsum := sum_integral_adjacent_intervals (μ := volume) (f := residual P φ U) (a := P.t)
    (n := n) fun k _ => intervalIntegrable_residual_nodes P φ U
  simp only [P.t_zero] at hsum
  rw [← integral_add_adjacent_intervals (b := P.t n)
    (by simpa [P.t_zero] using intervalIntegrable_residual_nodes P φ U (m := 0) (n := n))
    (intervalIntegrable_residual_cell P φ U n le_rfl hT.1.le hT.2), ← hsum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => integral_residual_cell P φ U k

end Integrals

section LambdaZero

variable {φ : X → EReal}

private theorem hP0 (P : Partition) : ∀ n, 0 < 1 + (0 : ℝ) * P.step n := fun _ => by simp

/-- The points of a discrete solution with `U⁰ ∈ D(φ)` all lie in `D(φ)`. -/
theorem IsDiscreteSolution.mem_dom_all {P : Partition} {lam : ℝ}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) (n : ℕ) : U n ∈ dom φ := by
  rcases n with _ | m
  · exact hU0
  · exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU (subset_closure hU0) m).2

/-- For `λ = 0` the slope bounds (4.1.10) at the step from `Uⁿ ∈ D(φ)`, in the form used in §4.4:
`D ≥ |∂φ|²(Uⁿ⁺¹)`, `E ≥ 0`, `2g/τ ≥ D` and, if `|∂φ|(Uⁿ) < ∞`, `2g/τ ≤ |∂φ|²(Uⁿ)`, with
`g = φ(Uⁿ) − φ(Uⁿ⁺¹) − τD/2`. -/
theorem IsDiscreteSolution.zero_slope_bounds {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ} (hn : U n ∈ dom φ) :
    (metricSlope φ (U (n + 1))).toReal ^ 2 ≤ discreteDerivSq P U n ∧
      0 ≤ discreteE P φ U n ∧
      0 ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n ∧
      (metricSlope φ (U n) ≠ ⊤ →
        2 / P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
          P.step n / 2 * discreteDerivSq P U n) ≤ (metricSlope φ (U n)).toReal ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := IsDiscreteSolution.slope_bounds hlsc hnb hconv (hP0 P) hU hn
  simp only [zero_mul, add_zero, one_mul, div_one] at h1 h2 h3
  have hτ := P.step_pos n
  have hD0 : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
  set g := (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n
  have hg : P.step n * discreteDerivSq P U n ≤ 2 * g := by
    have := mul_le_mul_of_nonneg_left h2 hτ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hτ.ne'] at this
  refine ⟨h1, ?_, by nlinarith, h3⟩
  rw [discreteE, sub_nonneg, le_div_iff₀ hτ]
  simp only [g] at hg
  nlinarith

/-- **AGS (4.4.3), second inequality**, for `λ = 0`: for `T ∈ (t_n, t_{n+1}]` with `Uⁿ ∈ D(|∂φ|)`,
`∫_{t_n}^T R_τ ≤ τ²/2 |∂φ|²(Uⁿ)`. -/
theorem IsDiscreteSolution.integral_residual_partial_le_slope {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ} (hn : U n ∈ dom φ)
    (hfin : metricSlope φ (U n) ≠ ⊤) {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    ∫ s in P.t n..T, residual P φ U s ≤ P.step n ^ 2 / 2 * (metricSlope φ (U n)).toReal ^ 2 := by
  obtain ⟨-, -, hg, h3⟩ := IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU hn
  have hD0 : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (integral_residual_partial_le P φ U n hT hg hD0).trans ?_
  have hτ := P.step_pos n
  have h3 := h3 hfin
  rw [div_mul_eq_mul_div, div_le_iff₀ hτ] at h3
  nlinarith

/-- **AGS (4.4.4)**, for `λ = 0`: if `Uⁿ ∈ D(|∂φ|)`,
`E_τ ≤ ½(|∂φ|²(Uⁿ) − D) ≤ ½(|∂φ|²(Uⁿ) − |∂φ|²(Uⁿ⁺¹))`. -/
theorem IsDiscreteSolution.discreteE_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ} (hn : U n ∈ dom φ)
    (hfin : metricSlope φ (U n) ≠ ⊤) :
    discreteE P φ U n ≤ 1 / 2 * ((metricSlope φ (U n)).toReal ^ 2 - discreteDerivSq P U n) ∧
      1 / 2 * ((metricSlope φ (U n)).toReal ^ 2 - discreteDerivSq P U n) ≤
        1 / 2 * ((metricSlope φ (U n)).toReal ^ 2 - (metricSlope φ (U (n + 1))).toReal ^ 2) := by
  obtain ⟨h1, -, -, h3⟩ := IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU hn
  have hτ := P.step_pos n
  have h3 := h3 hfin
  refine ⟨?_, by linarith⟩
  rw [discreteE]
  set g := (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n
    with hgdef
  have hφ : (φ (U n)).toReal - (φ (U (n + 1))).toReal = g + P.step n / 2 * discreteDerivSq P U n :=
    by rw [hgdef]; ring
  have hE : (g + P.step n / 2 * discreteDerivSq P U n) / P.step n - discreteDerivSq P U n =
      g / P.step n - discreteDerivSq P U n / 2 := by
    field_simp; ring
  rw [hφ, hE]
  have : g / P.step n ≤ (metricSlope φ (U n)).toReal ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hτ] at h3
    rw [div_le_iff₀ hτ]; linarith
  nlinarith

/-- **AGS Corollary 4.4.2, (4.4.7), corrected.** Let `λ = 0`,
`U⁰ ∈ D(φ)` and `T ∈ (t_n, t_{n+1}]`. Then
`∑_{k<n} τ_k² E_τ^k + ∫_{t_n}^T R_τ ≤ |τ| (φ(U⁰) − φ_{T_τ}(U⁰))` with `T_τ = t_{n+1}` the first node
`≥ T`. (With `φ_T` in place of `φ_{T_τ}`, as printed, the bound fails between nodes.) -/
theorem IsDiscreteSolution.sum_residual_le_moreauYosida {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) {n : ℕ} {T : ℝ}
    (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k + ∫ s in P.t n..T, residual P φ U s ≤
      P.mesh * ((φ (U 0)).toReal - (moreauYosidaP φ 2 (P.t (n + 1)) (U 0)).toReal) := by
  have hdom := IsDiscreteSolution.mem_dom_all hlsc hnb hconv (hP0 P) hU hU0
  have hb := fun k => IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU (hdom k)
  set τ := P.mesh
  set d : ℕ → ℝ := fun k => dist (U k) (U (k + 1)) with hd
  set Δ : ℕ → ℝ := fun k => (φ (U k)).toReal - (φ (U (k + 1))).toReal with hΔ
  have hτD : ∀ k, P.step k * discreteDerivSq P U k = d k ^ 2 / P.step k := fun k =>
    step_mul_discreteDerivSq P U k
  have hτE : ∀ k, P.step k * discreteE P φ U k = Δ k - P.step k * discreteDerivSq P U k :=
    fun k => by
      have := P.step_pos k
      simp only [discreteE, Δ]; field_simp
  -- (a) the full cells
  have ha : ∀ k, P.step k ^ 2 * discreteE P φ U k ≤ τ * (Δ k - d k ^ 2 / P.step k) := fun k => by
    have hE := (hb k).2.1
    have hk := P.step_le_mesh k
    have hτk := P.step_pos k
    calc P.step k ^ 2 * discreteE P φ U k = P.step k * (P.step k * discreteE P φ U k) := by ring
      _ ≤ τ * (P.step k * discreteE P φ U k) :=
        mul_le_mul_of_nonneg_right hk (mul_nonneg hτk.le hE)
      _ = τ * (Δ k - d k ^ 2 / P.step k) := by rw [hτE, hτD]
  -- (b) the last, partial cell
  have hD0 : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI := integral_residual_partial_le P φ U n hT (hb n).2.2.1 hD0
  have hgn := (hb n).2.2.1
  have hI' : ∫ s in P.t n..T, residual P φ U s ≤ τ * (Δ n - d n ^ 2 / (2 * P.step n)) := by
    have h1 : P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
        P.step n / 2 * discreteDerivSq P U n) ≤
        τ * ((φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n) :=
      mul_le_mul_of_nonneg_right (P.step_le_mesh n) hgn
    have h2 : P.step n / 2 * discreteDerivSq P U n = d n ^ 2 / (2 * P.step n) := by
      have := hτD n
      have hτn := (P.step_pos n).ne'
      field_simp at this ⊢; linarith
    rw [h2] at h1 hI
    exact hI.trans h1
  -- (c) telescoping
  have htel : ∑ k ∈ Finset.range (n + 1), Δ k = (φ (U 0)).toReal - (φ (U (n + 1))).toReal :=
    Finset.sum_range_sub' (fun k => (φ (U k)).toReal) (n + 1)
  -- (d) Cauchy–Schwarz with weights `τ_0, …, τ_{n−1}, 2τ_n`
  set w : ℕ → ℝ := fun k => if k = n then 2 * P.step k else P.step k with hw
  have hwpos : ∀ k ∈ Finset.range (n + 1), 0 < w k := fun k _ => by
    simp only [w]; split_ifs <;> linarith [P.step_pos k]
  have hcs := Finset.sq_sum_div_le_sum_sq_div (Finset.range (n + 1)) d hwpos
  have hwsum : ∑ k ∈ Finset.range (n + 1), w k = P.t (n + 1) + P.step n := by
    rw [Finset.sum_range_succ]
    have : ∑ k ∈ Finset.range n, w k = P.t n := by
      rw [Partition.t]; exact Finset.sum_congr rfl fun k hk => by
        simp [w, (Finset.mem_range.1 hk).ne]
    rw [this, P.t_succ]; simp [w]; ring
  have hQ : ∑ k ∈ Finset.range (n + 1), d k ^ 2 / w k =
      ∑ k ∈ Finset.range n, d k ^ 2 / P.step k + d n ^ 2 / (2 * P.step n) := by
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k hk => by simp [w, (Finset.mem_range.1 hk).ne]
    · simp [w]
  have htn : 0 < P.t (n + 1) := (P.t_nonneg n).trans_lt (P.t_strictMono (Nat.lt_succ_self n))
  have hstep_le : P.step n ≤ P.t (n + 1) := by rw [P.t_succ]; linarith [P.t_nonneg n]
  have hdist : dist (U 0) (U (n + 1)) ≤ ∑ k ∈ Finset.range (n + 1), d k :=
    dist_le_range_sum_dist U (n + 1)
  have hsumd0 : 0 ≤ ∑ k ∈ Finset.range (n + 1), d k := Finset.sum_nonneg fun k _ => dist_nonneg
  have hCS : dist (U 0) (U (n + 1)) ^ 2 / (2 * P.t (n + 1)) ≤
      ∑ k ∈ Finset.range n, d k ^ 2 / P.step k + d n ^ 2 / (2 * P.step n) := by
    rw [← hQ]
    refine le_trans ?_ hcs
    rw [hwsum]
    calc dist (U 0) (U (n + 1)) ^ 2 / (2 * P.t (n + 1))
        ≤ (∑ k ∈ Finset.range (n + 1), d k) ^ 2 / (2 * P.t (n + 1)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg hdist 2) (by positivity)
      _ ≤ (∑ k ∈ Finset.range (n + 1), d k) ^ 2 / (P.t (n + 1) + P.step n) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [P.step_pos n]) (by linarith)
  -- (e) the Moreau–Yosida value at `t_{n+1}`
  have hMY : (moreauYosidaP φ 2 (P.t (n + 1)) (U 0)).toReal ≤
      (φ (U (n + 1))).toReal + dist (U 0) (U (n + 1)) ^ 2 / (2 * P.t (n + 1)) := by
    have hM := moreauYosidaP_two_eq_coe hlsc hnb hconv htn (by simp) (subset_closure hU0)
    have hle : moreauYosidaP φ 2 (P.t (n + 1)) (U 0) ≤ mmFunctionalP φ 2 (P.t (n + 1)) (U 0) (U (n + 1)) :=
      iInf_le _ _
    rw [hM, mmFunctionalP_two_eq_coe hnb (hdom (n + 1))] at hle
    exact EReal.coe_le_coe_iff.1 hle
  -- combine
  have hsum_a : ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k ≤
      τ * ∑ k ∈ Finset.range n, (Δ k - d k ^ 2 / P.step k) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => ha k
  rw [Finset.sum_range_succ] at htel
  rw [Finset.sum_sub_distrib] at hsum_a
  have hτ0 : 0 ≤ τ := P.mesh_pos.le
  have : ∑ k ∈ Finset.range n, Δ k - ∑ k ∈ Finset.range n, d k ^ 2 / P.step k +
      (Δ n - d n ^ 2 / (2 * P.step n)) ≤
      (φ (U 0)).toReal - (moreauYosidaP φ 2 (P.t (n + 1)) (U 0)).toReal := by linarith
  nlinarith

/-- The last inequality in AGS (4.4.7). The extended-real formulation also covers energies
unbounded below. The penalisation is nonnegative for every positive time and `p ≥ 0`. -/
theorem mul_moreauYosida_gap_le_sub_iInf (φ : X → EReal) {p τ c : ℝ}
    (hp : 0 ≤ p) (hτ : 0 < τ) (hc : 0 ≤ c) (u : X) :
    (c : EReal) * (φ u - moreauYosidaP φ p τ u) ≤ (c : EReal) * (φ u - ⨅ v, φ v) := by
  apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr hc)
  apply EReal.sub_le_sub le_rfl
  refine le_iInf fun v ↦ (iInf_le φ v).trans ?_
  rw [mmFunctionalP]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (div_nonneg (Real.rpow_nonneg dist_nonneg _)
    (mul_nonneg hp (Real.rpow_nonneg hτ.le _))))

/-- **AGS Corollary 4.4.2, (4.4.8)**, for `λ = 0`: if `U⁰ ∈ D(|∂φ|)` and `T ∈ (t_n, t_{n+1}]`,
`∑_{k<n} τ_k² E_τ^k + ∫_{t_n}^T R_τ ≤ |τ|²/2 |∂φ|²(U⁰)`. -/
theorem IsDiscreteSolution.sum_residual_le_slope {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin : metricSlope φ (U 0) ≠ ⊤) {n : ℕ} {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k + ∫ s in P.t n..T, residual P φ U s ≤
      P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2 := by
  have hdom := IsDiscreteSolution.mem_dom_all hlsc hnb hconv (hP0 P) hU hU0
  have hD : (dom φ).Nonempty := ⟨U 0, hU0⟩
  -- all slopes are finite
  have hfinAll : ∀ k, metricSlope φ (U k) ≠ ⊤ := fun k => by
    rcases k with _ | m
    · exact hfin
    · have h := metricSlope_le_of_mem_resolvent hnb hD (p := 2) one_lt_two (P.step_pos m) (hU m)
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  set sl : ℕ → ℝ := fun k => (metricSlope φ (U k)).toReal ^ 2
  have hcell : ∀ k, P.step k ^ 2 * discreteE P φ U k ≤ P.mesh ^ 2 / 2 * (sl k - sl (k + 1)) :=
    fun k => by
      obtain ⟨h1, h2⟩ := IsDiscreteSolution.discreteE_le hlsc hnb hconv hU (hdom k) (hfinAll k)
      have hE := (IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU (hdom k)).2.1
      have hk : P.step k ^ 2 ≤ P.mesh ^ 2 :=
        pow_le_pow_left₀ (P.step_pos k).le (P.step_le_mesh k) 2
      calc P.step k ^ 2 * discreteE P φ U k ≤ P.mesh ^ 2 * discreteE P φ U k :=
            mul_le_mul_of_nonneg_right hk hE
        _ ≤ P.mesh ^ 2 * (1 / 2 * (sl k - sl (k + 1))) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
        _ = _ := by ring
  have hsum : ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k ≤
      P.mesh ^ 2 / 2 * (sl 0 - sl n) := by
    calc _ ≤ ∑ k ∈ Finset.range n, P.mesh ^ 2 / 2 * (sl k - sl (k + 1)) :=
          Finset.sum_le_sum fun k _ => hcell k
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hI := IsDiscreteSolution.integral_residual_partial_le_slope hlsc hnb hconv hU (hdom n)
    (hfinAll n) hT
  have hn : P.step n ^ 2 / 2 * sl n ≤ P.mesh ^ 2 / 2 * sl n :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (P.step_pos n).le (P.step_le_mesh n) 2) (by norm_num)) (sq_nonneg _)
  simp only [sl] at hsum hn
  linarith

/-- **AGS (4.4.11)**, for `λ = 0` and `Uⁿ ∈ D(φ)`: with `G_k = φ(U^k) − φ_τ(U^k)` at the step
`τ = τ_{n+1}`, `τ E_τ^{n+1} ≤ G_n − G_{n+1}`. Both `G` use the same `τ`, so on a uniform
partition the bounds telescope. -/
theorem IsDiscreteSolution.step_mul_discreteE_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ} (hn : U n ∈ dom φ) :
    P.step n * discreteE P φ U n ≤
      ((φ (U n)).toReal - (moreauYosidaP φ 2 (P.step n) (U n)).toReal) -
        ((φ (U (n + 1))).toReal - (moreauYosidaP φ 2 (P.step n) (U (n + 1))).toReal) := by
  have hτ := P.step_pos n
  have hD : (dom φ).Nonempty := ⟨U n, hn⟩
  obtain ⟨hdom1, -, -, -⟩ := slope_le_dist_le_moreauYosida_of_convex hnb
    hconv.hasConvexMMFunctional hn hτ (by simp) (hU n)
  -- `φ_τ(Uⁿ) = φ(Uⁿ⁺¹) + τD/2`
  have hMτ : (moreauYosidaP φ 2 (P.step n) (U n)).toReal =
      (φ (U (n + 1))).toReal + P.step n / 2 * discreteDerivSq P U n := by
    rw [← mmFunctionalP_eq_moreauYosidaP (hU n), mmFunctionalP_two_eq_coe hnb hdom1,
      EReal.toReal_coe, discreteDerivSq]
    field_simp
  -- `2 (φ − φ_τ)(Uⁿ⁺¹)/τ ≤ |∂φ|²(Uⁿ⁺¹) ≤ D`
  have hfin : metricSlope φ (U (n + 1)) ≠ ⊤ := by
    have h := metricSlope_le_of_mem_resolvent hnb hD (p := 2) one_lt_two hτ (hU n)
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
  have hM1 := moreauYosidaP_two_eq_coe hlsc hnb hconv hτ (by simp) (subset_closure hdom1)
  have hgap := moreauYosida_gap_le_metricSlope_sq hnb hconv.hasConvexMMFunctional hdom1 hfin hτ
    (by simp) hM1
  simp only [zero_mul, add_zero, div_one] at hgap
  have hs1 := (IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU hn).1
  rw [hMτ, discreteE]
  set gap := (φ (U (n + 1))).toReal - (moreauYosidaP φ 2 (P.step n) (U (n + 1))).toReal
  have : gap ≤ P.step n / 2 * discreteDerivSq P U n := by
    have h1 : 2 * gap / P.step n ≤ discreteDerivSq P U n := by
      exact hgap.trans hs1
    have h2 := (div_le_iff₀ hτ).1 h1
    nlinarith
  have h2 : P.step n * (((φ (U n)).toReal - (φ (U (n + 1))).toReal) / P.step n -
      discreteDerivSq P U n) = (φ (U n)).toReal - (φ (U (n + 1))).toReal -
        P.step n * discreteDerivSq P U n := by
    field_simp
  rw [h2]
  linarith

/-- **AGS (4.4.9)**, for `λ = 0` and a uniform partition (`τ_k = |τ|` for all `k`), `U⁰ ∈ D(φ)`,
`T ∈ (t_n, t_{n+1}]`: `∫_0^T R_τ = ∑_{k<n} τ² E_τ^k + ∫_{t_n}^T R_τ ≤ τ (φ(U⁰) − φ_τ(U⁰))`, and
`≤ τ²/2 |∂φ|²(U⁰)` when `U⁰ ∈ D(|∂φ|)`. -/
theorem IsDiscreteSolution.integral_residual_le_uniform {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ 0)
    (hunif : ∀ k, P.step k = P.mesh) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) {n : ℕ} {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    ∫ s in (0 : ℝ)..T, residual P φ U s ≤
        P.mesh * ((φ (U 0)).toReal - (moreauYosidaP φ 2 P.mesh (U 0)).toReal) ∧
      (metricSlope φ (U 0) ≠ ⊤ →
        P.mesh * ((φ (U 0)).toReal - (moreauYosidaP φ 2 P.mesh (U 0)).toReal) ≤
          P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2) := by
  have hdom := IsDiscreteSolution.mem_dom_all hlsc hnb hconv (hP0 P) hU hU0
  set τ := P.mesh with hτdef
  have hτ : 0 < τ := P.mesh_pos
  set G : ℕ → ℝ := fun k => (φ (U k)).toReal - (moreauYosidaP φ 2 τ (U k)).toReal
  have hcell : ∀ k, P.step k ^ 2 * discreteE P φ U k ≤ τ * (G k - G (k + 1)) := fun k => by
    have h := IsDiscreteSolution.step_mul_discreteE_le hlsc hnb hconv hU (hdom k)
    rw [hunif k] at h ⊢
    calc τ ^ 2 * discreteE P φ U k = τ * (τ * discreteE P φ U k) := by ring
      _ ≤ τ * (G k - G (k + 1)) := mul_le_mul_of_nonneg_left h hτ.le
  have hsum : ∑ k ∈ Finset.range n, P.step k ^ 2 * discreteE P φ U k ≤ τ * (G 0 - G n) := by
    calc _ ≤ ∑ k ∈ Finset.range n, τ * (G k - G (k + 1)) := Finset.sum_le_sum fun k _ => hcell k
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  -- the last cell: `∫_{t_n}^T R ≤ τ g_n = τ G_n`
  obtain ⟨hdom1, -, -, -⟩ := slope_le_dist_le_moreauYosida_of_convex hnb
    hconv.hasConvexMMFunctional (hdom n) (P.step_pos n) (by simp) (hU n)
  have hD0 : 0 ≤ discreteDerivSq P U n := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hI := integral_residual_partial_le P φ U n hT
    (IsDiscreteSolution.zero_slope_bounds hlsc hnb hconv hU (hdom n)).2.2.1 hD0
  have hGn : G n = (φ (U n)).toReal - (φ (U (n + 1))).toReal -
      P.step n / 2 * discreteDerivSq P U n := by
    simp only [G]
    rw [← hunif n, ← mmFunctionalP_eq_moreauYosidaP (hU n), mmFunctionalP_two_eq_coe hnb hdom1,
      EReal.toReal_coe, discreteDerivSq]
    have := P.step_pos n
    field_simp; ring
  rw [← hGn, hunif n] at hI
  refine ⟨?_, fun hfin => ?_⟩
  · rw [integral_residual_eq_sum P φ U n hT]
    have : τ * (G 0 - G n) + τ * G n = τ * G 0 := by ring
    linarith
  · have hM0 := moreauYosidaP_two_eq_coe hlsc hnb hconv hτ (by simp) (subset_closure hU0)
    have hgap := moreauYosida_gap_le_metricSlope_sq hnb hconv.hasConvexMMFunctional hU0 hfin hτ
      (by simp) hM0
    simp only [zero_mul, add_zero, div_one] at hgap
    rw [div_le_iff₀ hτ] at hgap
    nlinarith

end LambdaZero

end GradientFlows
