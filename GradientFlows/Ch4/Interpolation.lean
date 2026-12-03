module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Resolvent
public import GradientFlows.Ch2.APriori

/-!
# AGS Section 4.1.2: piecewise affine interpolation and Theorem 4.1.4

Formalises the definitions (4.1.4)–(4.1.9) and Theorem 4.1.4 (`AGS-4.1.4`, pp. 84–86).

For a partition `P` with nodes `t_n` and steps `τ_{n+1} = P.step n`, and `s ∈ (t_n, t_{n+1}]`:

* `Partition.ell P s = (s − t_n)/τ_{n+1}` : the interpolating function `ℓ_τ` (4.1.4), `0` for `s ≤ 0`.
* `Partition.delayed P U s = U n` : the delayed piecewise constant interpolant `U̲_τ` (4.1.4)
  (`P.interp U s = U (n+1)` is `Ū_τ`).
* `Partition.affineInterp P f s = (1 − ℓ) f n + ℓ f (n+1)` : the affine interpolation (4.1.5) of the
  values `f n`. With `f n = d²(Uⁿ, V)` it is `d²_τ(s; V)` (4.1.6); with `f n = φ(Uⁿ)` it is `ϕ_τ(s)`
  (4.1.7).
* `discreteDerivSq P U n = d²(Uⁿ, Uⁿ⁺¹)/τ²_{n+1}` : `D_τ^{n+1}` (4.1.8).
* `residual P φ U s = 2(1 − ℓ)(φ(Uⁿ) − φ(Uⁿ⁺¹) − τ D/2) − ℓ τ D` : `R_τ(s)` (4.1.9a), and
  `residual_eq` the form (4.1.9b) with `E_τ` from (4.0.20).

Main results:
* `Partition.affineInterp_of_mem_Icc`, `Partition.hasDerivAt_affineInterp` : the formula on a
  closed cell and the derivative `(f(n+1) − f n)/τ_{n+1}` inside the cell.
* `IsDiscreteSolution.interp_variational_ineq` : **Theorem 4.1.4, (4.1.12)**, on every open cell
  `(t_n, t_{n+1})`, i.e. off the countable set of nodes.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

namespace Partition

variable (P : Partition)

/-- **The interpolating function `ℓ_τ`** (AGS (4.1.4)): `(s − t_n)/τ_{n+1}` for
`s ∈ (t_n, t_{n+1}]`, and `0` for `s ≤ 0`. -/
noncomputable def ell (s : ℝ) : ℝ :=
  if P.index s = 0 then 0 else (s - P.t (P.index s - 1)) / P.step (P.index s - 1)

/-- **The delayed piecewise constant interpolant `U̲_τ`** (AGS (4.1.4)): `U n` for
`s ∈ (t_n, t_{n+1}]`, and `U 0` for `s ≤ 0`. -/
noncomputable def delayed {X : Type*} (U : ℕ → X) (s : ℝ) : X := U (P.index s - 1)

/-- **The affine interpolation** of the values `f n` at the nodes (AGS (4.1.5)):
`(1 − ℓ_τ(s)) f n + ℓ_τ(s) f (n+1)` for `s ∈ (t_n, t_{n+1}]`, and `f 0` for `s ≤ 0`. -/
noncomputable def affineInterp (f : ℕ → ℝ) (s : ℝ) : ℝ :=
  if P.index s = 0 then f 0 else (1 - P.ell s) * f (P.index s - 1) + P.ell s * f (P.index s)

variable {P}

theorem ell_of_mem_Ioc {n : ℕ} {s : ℝ} (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.ell s = (s - P.t n) / P.step n := by
  simp [ell, P.index_of_mem_Ioc hs]

theorem ell_mem_Icc {n : ℕ} {s : ℝ} (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.ell s ∈ Icc (0 : ℝ) 1 := by
  rw [ell_of_mem_Ioc hs]
  have hτ := P.step_pos n
  have h1 := P.t_succ n
  refine ⟨div_nonneg (by linarith [hs.1]) hτ.le, (div_le_one hτ).2 (by linarith [hs.2])⟩

theorem delayed_of_mem_Ioc {X : Type*} (U : ℕ → X) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) : P.delayed U s = U n := by
  simp [delayed, P.index_of_mem_Ioc hs]

theorem interp_of_mem_Ioc {X : Type*} (U : ℕ → X) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) : P.interp U s = U (n + 1) := by
  simp [interp, P.index_of_mem_Ioc hs]

theorem affineInterp_of_mem_Ioc (f : ℕ → ℝ) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.affineInterp f s = f n + (s - P.t n) / P.step n * (f (n + 1) - f n) := by
  simp only [affineInterp, P.index_of_mem_Ioc hs, Nat.add_sub_cancel, Nat.succ_ne_zero,
    ite_false, ell_of_mem_Ioc hs]
  ring

/-- The affine interpolation on a closed cell `[t_n, t_{n+1}]`. -/
theorem affineInterp_of_mem_Icc (f : ℕ → ℝ) {n : ℕ} {s : ℝ}
    (hs : s ∈ Icc (P.t n) (P.t (n + 1))) :
    P.affineInterp f s = f n + (s - P.t n) / P.step n * (f (n + 1) - f n) := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : P.index 0 = 0 := P.index_eq_zero_iff.2 le_rfl
      simp [affineInterp, h0]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hmem : P.t (m + 1) ∈ Ioc (P.t m) (P.t (m + 1)) :=
        ⟨P.t_strictMono (Nat.lt_succ_self m), le_rfl⟩
      rw [affineInterp_of_mem_Ioc f hmem, P.t_succ m]
      have := P.step_pos m
      field_simp
      ring
  · exact affineInterp_of_mem_Ioc f ⟨h, hs.2⟩

/-- Inside a cell, the affine interpolation has derivative `(f(n+1) − f n)/τ_{n+1}`. -/
theorem hasDerivAt_affineInterp (f : ℕ → ℝ) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioo (P.t n) (P.t (n + 1))) :
    HasDerivAt (P.affineInterp f) ((f (n + 1) - f n) / P.step n) s := by
  have hlin : HasDerivAt (fun r => f n + (r - P.t n) / P.step n * (f (n + 1) - f n))
      ((f (n + 1) - f n) / P.step n) s := by
    have h1 := ((((hasDerivAt_id s).sub_const (P.t n)).div_const (P.step n)).mul_const
      (f (n + 1) - f n)).const_add (f n)
    convert h1 using 1
    simp only [id]
    ring
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
  exact affineInterp_of_mem_Ioc f ⟨hr.1, hr.2.le⟩

end Partition

section Residual

variable {X : Type*} [MetricSpace X]

/-- The interpolation defect in AGS (4.1.22), used in the comparison and residual estimates. -/
noncomputable def interpStepDist (P : Partition) (U : ℕ → X) (t : ℝ) : ℝ :=
  (1 - P.ell t) * dist (P.interp U t) (P.delayed U t)

/-- **The squared discrete derivative** `D_τ^{n+1} = d²(Uⁿ, Uⁿ⁺¹)/τ²_{n+1}` (AGS (4.1.8)). -/
noncomputable def discreteDerivSq (P : Partition) (U : ℕ → X) (n : ℕ) : ℝ :=
  dist (U n) (U (n + 1)) ^ 2 / P.step n ^ 2

/-- **The quantity `E_τ^{n+1}`** (AGS (4.0.20)):
`(φ(Uⁿ) − φ(Uⁿ⁺¹))/τ_{n+1} − d²(Uⁿ, Uⁿ⁺¹)/τ²_{n+1}`. -/
noncomputable def discreteE (P : Partition) (φ : X → EReal) (U : ℕ → X) (n : ℕ) : ℝ :=
  ((φ (U n)).toReal - (φ (U (n + 1))).toReal) / P.step n - discreteDerivSq P U n

/-- **The residual `R_τ`** (AGS (4.1.9a)): for `s ∈ (t_n, t_{n+1}]`, with `ℓ = ℓ_τ(s)`,
`τ = τ_{n+1}`, `D = D_τ^{n+1}`: `2(1 − ℓ)(φ(Uⁿ) − φ(Uⁿ⁺¹) − τ D/2) − ℓ τ D`; `0` for `s ≤ 0`. -/
noncomputable def residual (P : Partition) (φ : X → EReal) (U : ℕ → X) (s : ℝ) : ℝ :=
  if P.index s = 0 then 0 else
    2 * (1 - P.ell s) * ((φ (U (P.index s - 1))).toReal - (φ (U (P.index s))).toReal -
      P.step (P.index s - 1) / 2 * discreteDerivSq P U (P.index s - 1)) -
    P.ell s * P.step (P.index s - 1) * discreteDerivSq P U (P.index s - 1)

theorem residual_of_mem_Ioc (P : Partition) (φ : X → EReal) (U : ℕ → X) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    residual P φ U s = 2 * (1 - P.ell s) * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
      P.step n / 2 * discreteDerivSq P U n) - P.ell s * P.step n * discreteDerivSq P U n := by
  simp [residual, P.index_of_mem_Ioc hs]

/-- **AGS (4.1.9b):** `R_τ(s) = 2(1 − ℓ) τ E_τ + (1 − 2ℓ) τ D_τ` on `(t_n, t_{n+1}]`. -/
theorem residual_eq (P : Partition) (φ : X → EReal) (U : ℕ → X) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    residual P φ U s = 2 * (1 - P.ell s) * P.step n * discreteE P φ U n +
      (1 - 2 * P.ell s) * P.step n * discreteDerivSq P U n := by
  rw [residual_of_mem_Ioc P φ U hs, discreteE]
  have := P.step_pos n
  field_simp
  ring

/-- `τ D_τ = d²(Uⁿ, Uⁿ⁺¹)/τ`. -/
theorem step_mul_discreteDerivSq (P : Partition) (U : ℕ → X) (n : ℕ) :
    P.step n * discreteDerivSq P U n = dist (U n) (U (n + 1)) ^ 2 / P.step n := by
  have := P.step_pos n
  rw [discreteDerivSq]; field_simp

section Cell

open MeasureTheory

variable (P : Partition) (φ : X → EReal) (U : ℕ → X)

/-- The affine function of time that `R_τ` equals on the cell `(t_n, t_{n+1}]` (AGS (4.1.9b)). -/
noncomputable def residualCell (n : ℕ) (s : ℝ) : ℝ :=
  2 * (1 - (s - P.t n) / P.step n) * P.step n * discreteE P φ U n +
    (1 - 2 * ((s - P.t n) / P.step n)) * P.step n * discreteDerivSq P U n

theorem residual_eqOn (n : ℕ) :
    EqOn (residual P φ U) (residualCell P φ U n) (Ioc (P.t n) (P.t (n + 1))) := fun s hs => by
  rw [residual_eq P φ U hs, Partition.ell_of_mem_Ioc hs, residualCell]

theorem continuous_residualCell (n : ℕ) : Continuous (residualCell P φ U n) := by
  unfold residualCell; fun_prop

/-- `R_τ` is interval integrable on every subinterval of a closed cell. -/
theorem intervalIntegrable_residual_cell (n : ℕ) {a b : ℝ} (ha : P.t n ≤ a) (hab : a ≤ b)
    (hb : b ≤ P.t (n + 1)) : IntervalIntegrable (residual P φ U) volume a b := by
  rw [intervalIntegrable_iff]
  have hg := ((continuous_residualCell P φ U n).intervalIntegrable (μ := volume) a b)
  rw [intervalIntegrable_iff] at hg
  refine hg.congr_fun (fun s hs => ?_) measurableSet_uIoc
  rw [uIoc_of_le hab] at hs
  exact (residual_eqOn P φ U n ⟨ha.trans_lt hs.1, hs.2.trans hb⟩).symm

end Cell

end Residual

section Theorem414

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {lam : ℝ}

/-- **AGS Theorem 4.1.4, (4.1.12).** Let `U` be a discrete solution with `U⁰ ∈ cl D(φ)` on a partition
with `1 + λτ_n > 0`. On every open cell `(t_n, t_{n+1})` the interpolation
`d²_τ(·; V)` (4.1.6) has derivative `(d²(Uⁿ⁺¹, V) − d²(Uⁿ, V))/τ_{n+1}`, and
`½ (d/ds) d²_τ(s; V) + (λ/2) d²(Ū_τ(s), V) + ϕ_τ(s) − φ(V) ≤ ½ R_τ(s)` for every `V ∈ D(φ)`.
The inequality itself holds on the half-open cell `(t_n, t_{n+1}]`. -/
theorem IsDiscreteSolution.interp_variational_ineq {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) {V : X} (hV : V ∈ dom φ) (n : ℕ) :
    (∀ s ∈ Ioo (P.t n) (P.t (n + 1)),
      HasDerivAt (P.affineInterp fun k => dist (U k) V ^ 2)
        ((dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / P.step n) s) ∧
    ∀ s ∈ Ioc (P.t n) (P.t (n + 1)),
      1 / 2 * ((dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / P.step n) +
        lam / 2 * dist (P.interp U s) V ^ 2 +
        P.affineInterp (fun k => (φ (U k)).toReal) s - (φ V).toReal ≤
      1 / 2 * residual P φ U s := by
  refine ⟨fun s hs => Partition.hasDerivAt_affineInterp _ hs, fun s hs => ?_⟩
  have h := IsDiscreteSolution.variational_ineq hlsc hnb hconv hP hU hU0 n hV
  rw [Partition.interp_of_mem_Ioc U hs, Partition.affineInterp_of_mem_Ioc _ hs,
    residual_of_mem_Ioc P φ U hs, Partition.ell_of_mem_Ioc hs]
  have hτ := P.step_pos n
  have hD := step_mul_discreteDerivSq P U n
  set ℓ := (s - P.t n) / P.step n
  have hd : dist (U (n + 1)) (U n) = dist (U n) (U (n + 1)) := dist_comm _ _
  rw [hd] at h
  have hsplit : (dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / (2 * P.step n) =
      1 / 2 * ((dist (U (n + 1)) V ^ 2 - dist (U n) V ^ 2) / P.step n) := by
    field_simp
  rw [hsplit] at h
  have hdd : dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) =
      1 / 2 * (P.step n * discreteDerivSq P U n) := by
    rw [hD]; field_simp
  rw [hdd] at h
  nlinarith

omit [CompleteSpace X] in
/-- Real form of the third inequality of AGS (3.1.20): for `u ∈ D(φ)` with `|∂φ|(u) < ∞` and finite
`φ_τ(u)`, `2 (φ(u) − φ_τ(u))/τ ≤ |∂φ|²(u)/(1 + λτ)`. -/
theorem moreauYosida_gap_le_metricSlope_sq {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) {u : X} (hu : u ∈ dom φ) (hfin : metricSlope φ u ≠ ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hτadm : 0 < 1 + lam * τ)
    (hM : moreauYosidaP φ 2 τ u = ((moreauYosidaP φ 2 τ u).toReal : EReal)) :
    2 * ((φ u).toReal - (moreauYosidaP φ 2 τ u).toReal) / τ ≤
      (metricSlope φ u).toReal ^ 2 / (1 + lam * τ) := by
  have h := moreauYosida_sub_le_metricSlope_sq_of_convex hnb hconv hu hτ hτadm
  set a := (φ u).toReal - (moreauYosidaP φ 2 τ u).toReal
  have hφu : φ u = ((φ u).toReal : EReal) := (EReal.coe_toReal (mem_dom.1 hu).ne (hnb u)).symm
  have hgap : φ u - moreauYosidaP φ 2 τ u = (a : EReal) := by
    rw [hφu, hM, ← EReal.coe_sub]
  have hM0 : 0 ≤ (metricSlope φ u).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ u)
  rw [hgap, EReal.real_coe_toENNReal, EReal.toENNReal_of_ne_top hfin,
    ← ENNReal.ofReal_div_of_pos hτ, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_pow hM0, ← ENNReal.ofReal_div_of_pos hτadm] at h
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rw [mul_div_assoc]; exact this

omit [CompleteSpace X] in
/-- **AGS (4.1.10)** for a discrete solution, at the step from `Uⁿ ∈ D(φ)` to `Uⁿ⁺¹`, with
`τ = τ_{n+1}` and `D = D_τ^{n+1}`: `(1 + λτ)|∂φ|²(Uⁿ⁺¹) ≤ (1 + λτ) D ≤ (2/τ)(φ(Uⁿ) − φ(Uⁿ⁺¹) − τD/2)`,
and, when `|∂φ|(Uⁿ) < ∞`, `(2/τ)(φ(Uⁿ) − φ(Uⁿ⁺¹) − τD/2) ≤ |∂φ|²(Uⁿ)/(1 + λτ)`. -/
theorem IsDiscreteSolution.slope_bounds {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ}
    (hn : U n ∈ dom φ) :
    (1 + lam * P.step n) * (metricSlope φ (U (n + 1))).toReal ^ 2 ≤
        (1 + lam * P.step n) * discreteDerivSq P U n ∧
      (1 + lam * P.step n) * discreteDerivSq P U n ≤
        2 / P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
          P.step n / 2 * discreteDerivSq P U n) ∧
      (metricSlope φ (U n) ≠ ⊤ →
        2 / P.step n * ((φ (U n)).toReal - (φ (U (n + 1))).toReal -
          P.step n / 2 * discreteDerivSq P U n) ≤
        (metricSlope φ (U n)).toReal ^ 2 / (1 + lam * P.step n)) := by
  have hτ := P.step_pos n
  obtain ⟨hdom, h1, h2, -⟩ :=
    slope_le_dist_le_moreauYosida_of_convex hnb hconv.hasConvexMMFunctional hn hτ (hP n) (hU n)
  have hD : (dist (U (n + 1)) (U n) / P.step n) ^ 2 = discreteDerivSq P U n := by
    rw [discreteDerivSq, div_pow, dist_comm]
  have hMτ : (moreauYosidaP φ 2 (P.step n) (U n)).toReal =
      (φ (U (n + 1))).toReal + P.step n / 2 * discreteDerivSq P U n := by
    rw [← mmFunctionalP_eq_moreauYosidaP (hU n), mmFunctionalP_two_eq_coe hnb hdom,
      EReal.toReal_coe, discreteDerivSq]
    field_simp
  rw [hD] at h1 h2
  refine ⟨h1, ?_, fun hfin => ?_⟩
  · rw [hMτ] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  · have hM := moreauYosidaP_two_eq_coe hlsc hnb hconv hτ (hP n) (subset_closure hn)
    have h3 := moreauYosida_gap_le_metricSlope_sq hnb hconv.hasConvexMMFunctional hn hfin hτ
      (hP n) hM
    rw [hMτ] at h3
    calc _ = _ := by ring
      _ ≤ _ := h3

omit [CompleteSpace X] in
/-- **AGS (4.1.11).** If `Uⁿ ∈ D(|∂φ|)`, then on `(t_n, t_{n+1}]`
`R_τ(s) ≤ τ (1 − ℓ_τ(s))/(1 + λτ) |∂φ|²(Uⁿ) − ℓ_τ(s) τ D_τ`, with `τ = τ_{n+1}`, `D = D_τ^{n+1}`. -/
theorem IsDiscreteSolution.residual_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) {n : ℕ}
    (hn : U n ∈ dom φ) (hfin : metricSlope φ (U n) ≠ ⊤) {s : ℝ}
    (hs : s ∈ Ioc (P.t n) (P.t (n + 1))) :
    residual P φ U s ≤ P.step n * (1 - P.ell s) / (1 + lam * P.step n) *
        (metricSlope φ (U n)).toReal ^ 2 - P.ell s * P.step n * discreteDerivSq P U n := by
  have hτ := P.step_pos n
  obtain ⟨-, -, h3⟩ := IsDiscreteSolution.slope_bounds hlsc hnb hconv hP hU hn
  have h3 := h3 hfin
  have hℓ := Partition.ell_mem_Icc hs
  rw [residual_of_mem_Ioc P φ U hs]
  set g := (φ (U n)).toReal - (φ (U (n + 1))).toReal - P.step n / 2 * discreteDerivSq P U n
  have hg : g ≤ P.step n / 2 * ((metricSlope φ (U n)).toReal ^ 2 / (1 + lam * P.step n)) := by
    have : 2 / P.step n * g ≤ _ := h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hτ] at this
    linarith
  have h1ℓ : 0 ≤ 1 - P.ell s := by linarith [hℓ.2]
  have := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 2 * (1 - P.ell s))
  have heq : 2 * (1 - P.ell s) * (P.step n / 2 *
      ((metricSlope φ (U n)).toReal ^ 2 / (1 + lam * P.step n))) =
      P.step n * (1 - P.ell s) / (1 + lam * P.step n) * (metricSlope φ (U n)).toReal ^ 2 := by
    field_simp
  linarith

end Theorem414

end GradientFlows
