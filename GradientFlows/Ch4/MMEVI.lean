module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch4.Convergence
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Flow

/-!
# The minimizing movement solves the evolution variational inequality

AGS Theorem 4.3.2 (p. 94), in the integrated form (4.3.5), for initial data of finite energy.

* `IsDiscreteSolution.integrated_evi` : (4.1.12) integrated over `[s, t]`.
* `IsDiscreteSolution.dist_sq_le_of_bound`, `IsDiscreteSolution.dist_sq_le_of_local_bounds` : a
  discrete ½-Hölder bound (Corollary 4.1.3 with `V = Uⁿ`, summed).
* `eventually_local_bounds` : energy drop and distance bounds along a family (Lemma 3.2.2).
* `energy_intervalIntegrable_of_continuousOn` : integrability of `φ ∘ u` along a continuous curve.
* `isEVISolution_of_tendsto_interp` : **Theorem 4.3.2**. The limit of discrete solutions with data
  of finite energy is continuous on `[0, ∞)` (½-Hölder), starts at `u₀`, and solves the integrated
  `EVI_λ` (4.3.5) for every observer in `D(φ)`, for every `λ`. The energy term passes to the limit
  by Fatou's lemma (`EVIPaper.Sec2.fatou_intervalIntegral`), the distance term by dominated
  convergence, and the residual term vanishes by Lemma 4.2.1.
* `IsMM.isEVISolution` : the same for `u ∈ MM(Φ; u₀)` with `u(0) = u₀ ∈ D(φ)`.
* `isEVISolution_of_tendsto_interp_of_closure`, `exists_isMM_isEVISolution_of_closure` : data in
  `cl D(φ)`, by approximation from `D(φ)`, stability of EVI solutions
  (`EVIPaper.Sec2.exists_limit_solution`) and Proposition 4.3.1.
* `IsMM.dist_le_exp_of_isEVI` : Proposition 4.3.1 for every `λ` (data of finite energy).
* `IsMM.exists_isEVISolution_eq`, `IsMM.eq_of_isMM_of_closure` : every minimizing movement from
  `u₀ ∈ cl D(φ)` with `u(0) = u₀` agrees at positive times with an `EVI_λ` solution starting at
  `u₀`, hence the minimizing movement is unique (Theorem 4.0.4 (i)). The discrete data may lie
  outside `cl D(φ)`: the families are shifted by one step on uniform partitions
  (`IsDiscreteSolution.shift`, `Partition.uniform_interp_shift`), and the first step tends to `0`
  (`IsDiscreteSolution.dist_one_sq_le`).
* `iota`, `energy_le_moreauYosida_iota`, `weighted_evi`, `integral_exp_energy_bounds`,
  `energy_le_average_le_moreauYosida` : **(4.3.3)** for every `EVI_λ` solution starting at `u₀`,
  hence for the minimizing movements above.

The book's proof uses the local Lipschitz continuity of Theorem 2.4.15, whose Chapter 2 form
assumes compactness; here continuity comes from the discrete Hölder bound.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology MeasureTheory EVIPaper.Sec2

section Discrete

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

/-- **(4.1.12) integrated over `[s, t]`**: for `0 ≤ s ≤ t` and `w ∈ D(φ)`,
`½ d²_τ(t; w) − ½ d²_τ(s; w) + ∫_s^t (λ/2 d²(Ū_τ, w) + φ_τ) ≤ (t − s) φ(w) + ½ ∫_s^t R_τ`. -/
theorem IsDiscreteSolution.integrated_evi (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition}
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ closure (dom φ)) {w : X} (hw : w ∈ dom φ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    1 / 2 * P.affineInterp (fun k => dist (U k) w ^ 2) t -
        1 / 2 * P.affineInterp (fun k => dist (U k) w ^ 2) s +
        ∫ r in s..t, (lam / 2 * dist (P.interp U r) w ^ 2 +
          P.affineInterp (fun k => (φ (U k)).toReal) r) ≤
      (t - s) * (φ w).toReal + 1 / 2 * ∫ r in s..t, residual P φ U r := by
  set f : ℕ → ℝ := fun k => dist (U k) w ^ 2
  set g := P.affineInterp f
  have ht : 0 ≤ t := hs.trans hst
  have hsub : uIcc s t ⊆ Icc 0 t := by rw [uIcc_of_le hst]; exact Icc_subset_Icc_left hs
  have hsub' : uIcc s t ⊆ uIcc 0 t := by rw [uIcc_of_le ht]; exact hsub
  obtain ⟨K, hK⟩ := P.exists_lipschitzOnWith_affineInterp f t
  have hac : AbsolutelyContinuousOnInterval g s t := (hK.mono hsub).absolutelyContinuousOnInterval
  have hftc : ∫ r in s..t, deriv g r = g t - g s := hac.integral_deriv_eq_sub
  have hD := hac.intervalIntegrable_deriv
  have hi1 : IntervalIntegrable (fun r => lam / 2 * dist (P.interp U r) w ^ 2) volume s t := by
    refine (P.intervalIntegrable_of_eqOn_continuousOn (fun n => ⟨fun _ => lam / 2 *
      dist (U (n + 1)) w ^ 2, continuousOn_const, fun r hr => ?_⟩) ht).mono_set hsub'
    simp only [P.interp_of_mem_Ioc U hr]
  have hi2 : IntervalIntegrable (P.affineInterp fun k => (φ (U k)).toReal) volume s t := by
    obtain ⟨K', hK'⟩ := P.exists_lipschitzOnWith_affineInterp (fun k => (φ (U k)).toReal) t
    exact (hK'.continuousOn.mono hsub).intervalIntegrable
  have hR : IntervalIntegrable (residual P φ U) volume s t :=
    (intervalIntegrable_residual P φ U ht).mono_set hsub'
  have hnull : volume (range P.t) = 0 := (countable_range P.t).measure_zero volume
  have hae : ∀ᵐ r ∂volume, r ∈ Icc s t →
      1 / 2 * deriv g r + (lam / 2 * dist (P.interp U r) w ^ 2 +
        P.affineInterp (fun k => (φ (U k)).toReal) r) ≤
      (φ w).toReal + 1 / 2 * residual P φ U r := by
    have hnot : ∀ᵐ r ∂volume, r ∉ range P.t := compl_mem_ae_iff.2 (by simpa using hnull)
    filter_upwards [hnot] with r hr hrI
    have hr0 : 0 < r := lt_of_le_of_ne (hs.trans hrI.1) fun h => hr ⟨0, by rw [P.t_zero, h]⟩
    obtain ⟨n, -, hn⟩ := P.exists_cell hr0 (P.le_t_index r)
    have hIoo : r ∈ Ioo (P.t n) (P.t (n + 1)) :=
      ⟨hn.1, lt_of_le_of_ne hn.2 fun h => hr ⟨n + 1, h.symm⟩⟩
    have hvi := hU.interp_variational_ineq hlsc hnb hconv hP hU0 hw n
    have hd := (hvi.1 r hIoo).deriv
    have hi := hvi.2 r hn
    rw [hd]
    linarith
  have hint := intervalIntegral.integral_mono_ae_restrict hst
    ((hD.const_mul (1 / 2)).add (hi1.add hi2)) (intervalIntegrable_const.add (hR.const_mul (1 / 2)))
    ((ae_restrict_iff' measurableSet_Icc).2 hae)
  rw [intervalIntegral.integral_add (hD.const_mul (1 / 2)) (hi1.add hi2),
    intervalIntegral.integral_const_mul, hftc,
    intervalIntegral.integral_add intervalIntegrable_const (hR.const_mul (1 / 2)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hint
  linarith

/-- **Discrete ½-Hölder bound** (from Corollary 4.1.3 with `V = Uⁿ`): if
`φ(Uⁿ) − φ(U^{k+1}) − λ/2 d²(U^{k+1}, Uⁿ) ≤ B` for `n ≤ k < m`, then
`d²(U^m, Uⁿ) ≤ 2 (t_m − t_n) B`. -/
theorem IsDiscreteSolution.dist_sq_le_of_bound (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition}
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) {n m : ℕ} (hnm : n ≤ m) {B : ℝ}
    (hB : ∀ k, n ≤ k → k < m →
      (φ (U n)).toReal - (φ (U (k + 1))).toReal - lam / 2 * dist (U (k + 1)) (U n) ^ 2 ≤ B) :
    dist (U m) (U n) ^ 2 ≤ 2 * (P.t m - P.t n) * B := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hV : U n ∈ dom φ := hU.mem_dom hnb hU0 n
    have hvi := hU.variational_ineq hlsc hnb hconv hP (subset_closure hU0) m hV
    have hτ := P.step_pos m
    have hb := hB m hnm (Nat.lt_succ_self m)
    have ih' := ih fun k hk hkm => hB k hk (hkm.trans (Nat.lt_succ_self m))
    have hsq : 0 ≤ dist (U (m + 1)) (U m) ^ 2 / (2 * P.step m) := by positivity
    have h1 : (dist (U (m + 1)) (U n) ^ 2 - dist (U m) (U n) ^ 2) / (2 * P.step m) ≤ B := by
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [P.t_succ]
    nlinarith

omit [CompleteSpace X] in
/-- The a priori distance bound of Lemma 3.2.2 up to the first node `≥ T`. -/
theorem IsDiscreteSolution.dist_sq_le_apriori' (hnb : NeverBot φ) {τs m : ℝ} (hτs : 0 < τs)
    {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ 2 τs us) {P : Partition}
    (hmesh : aprioriRate 2 τs * P.mesh ≤ 1 / 2) (hmesh1 : P.mesh ≤ 1) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {S R : ℝ} (hS : (φ (U 0)).toReal ≤ S)
    (hR : dist (U 0) us ≤ R) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : n ≤ P.index T) :
    dist (U n) us ^ 2 ≤
      2 * (2 * R ^ 2 + 2 * τs * (S - m)) * Real.exp (2 * aprioriRate 2 τs * (T + 1)) := by
  have h1 := dist_rpow_le_apriori hnb one_lt_two hτs hm hmesh hU h0 n
  have e1 : ((2 : ℝ) - 1) = 1 := by norm_num
  rw [e1, Real.rpow_one, Real.rpow_two, Real.rpow_two] at h1
  have htN : P.t n ≤ T + 1 :=
    (P.t_strictMono.monotone hn).trans ((P.t_index_le_add_mesh hT).trans (by linarith))
  set α := aprioriRate 2 τs
  have hα : 0 ≤ α := by simp only [α, aprioriRate]; norm_num; positivity
  have hexp : Real.exp (2 * α * P.t n) ≤ Real.exp (2 * α * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htN (by positivity))
  set A := 2 * dist (U 0) us ^ 2 + 2 * τs * ((φ (U 0)).toReal - m)
  set A' := 2 * R ^ 2 + 2 * τs * (S - m)
  have hAA : A ≤ A' := by
    have : dist (U 0) us ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hR 2
    have : τs * ((φ (U 0)).toReal - m) ≤ τs * (S - m) :=
      mul_le_mul_of_nonneg_left (by linarith) hτs.le
    linarith
  have hA0 : 0 ≤ A := by
    have he := Real.exp_pos (2 * α * P.t n)
    by_contra hneg
    have : 2 * A * Real.exp (2 * α * P.t n) < 0 := mul_neg_of_neg_of_pos (by linarith) he
    nlinarith [sq_nonneg (dist (U n) us)]
  exact h1.trans (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith))

omit [CompleteSpace X] in
/-- `∫_s^t R_τ ≤ |τ| (φ(U⁰) − φ(U^N))` for `0 ≤ s ≤ t ≤ t_N` (from (4.2.1) with `λ = 0`). -/
theorem IsDiscreteSolution.integral_residual_le_mesh' (hnb : NeverBot φ) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {N : ℕ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htN : t ≤ P.t N) :
    ∫ r in s..t, residual P φ U r ≤ P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal) := by
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨h1, -, -⟩ := hU.residual_integral_bounds hnb h0 (lam := 0) le_rfl
    (fun n => by simp) ht htN
  have hR := intervalIntegrable_residual P φ U ht
  have hiR : IntervalIntegrable (fun r => max (residual P φ U r) 0) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hR ⊢
    exact hR.sup integrableOn_zero
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst, uIcc_of_le ht]; exact Icc_subset_Icc_left hs
  calc ∫ r in s..t, residual P φ U r ≤ ∫ r in s..t, max (residual P φ U r) 0 :=
        intervalIntegral.integral_mono_on hst (hR.mono_set hsub) (hiR.mono_set hsub)
          fun r _ => le_max_left _ _
    _ ≤ ∫ r in (0 : ℝ)..t, max (residual P φ U r) 0 :=
        intervalIntegral.integral_mono_interval hs hst le_rfl
          (Eventually.of_forall fun r => le_max_right _ _) hiR
    _ = ∫ r in (0 : ℝ)..t, Real.exp (2 * 0 * r) *
          (max (residual P φ U r) 0 + |(0 : ℝ)| * interpStepDist P U r ^ 2) :=
        intervalIntegral.integral_congr fun r _ => by simp
    _ ≤ _ := h1

end Discrete

section Helpers

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- The piecewise constant distance term is interval-integrable. -/
theorem intervalIntegrable_dist_interp_sq (P : Partition) (U : ℕ → X) (w : X) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => c * dist (P.interp U r) w ^ 2) volume s t := by
  have ht : 0 ≤ t := hs.trans hst
  have hsub' : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst, uIcc_of_le ht]; exact Icc_subset_Icc_left hs
  refine (P.intervalIntegrable_of_eqOn_continuousOn (fun n => ⟨fun _ => c *
    dist (U (n + 1)) w ^ 2, continuousOn_const, fun r hr => ?_⟩) ht).mono_set hsub'
  simp only [P.interp_of_mem_Ioc U hr]

/-- On a cell, the affine interpolation is within `|f (n+1) − f n|` of `f (n+1)`, and lies above
`f (n+1)` when `f (n+1) ≤ f n`. -/
theorem Partition.affineInterp_cell_bounds (P : Partition) (f : ℕ → ℝ) {n : ℕ} {r : ℝ}
    (hr : r ∈ Ioc (P.t n) (P.t (n + 1))) :
    |P.affineInterp f r - f (n + 1)| ≤ |f (n + 1) - f n| ∧
      (f (n + 1) ≤ f n → f (n + 1) ≤ P.affineInterp f r) := by
  have hℓ := P.ell_mem_Icc hr
  rw [P.ell_of_mem_Ioc hr] at hℓ
  rw [P.affineInterp_of_mem_Ioc f hr]
  set a := (r - P.t n) / P.step n
  constructor
  · have : f n + a * (f (n + 1) - f n) - f (n + 1) = (1 - a) * (f n - f (n + 1)) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith [hℓ.2] : (0 : ℝ) ≤ 1 - a), abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hℓ.1])
  · intro h; nlinarith [hℓ.1, hℓ.2]

/-- The energy decreases along a discrete solution (in `EReal`). -/
theorem IsDiscreteSolution.energy_antitone {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) {m n : ℕ} (hmn : m ≤ n) : φ (U n) ≤ φ (U m) :=
  (antitone_nat_of_succ_le fun k => le_of_mem_resolvent (φ := φ) two_pos (P.step_pos k) (hU k) :
    Antitone (φ ∘ U)) hmn

/-- Along a curve continuous on `[0, ∞)` with energy at most `S`, the energy is interval-integrable
on every `[s, t] ⊂ [0, ∞)` and bounded below there (lower semicontinuity and compactness). -/
theorem energy_intervalIntegrable_of_continuousOn (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {u : ℝ → X} (hcont : ContinuousOn u (Ici 0)) {S : ℝ}
    (hS : ∀ r, 0 ≤ r → φ (u r) ≤ S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t ∧
      ∃ c : ℝ, ∀ r ∈ Icc s t, c ≤ (φ (u r)).toReal := by
  have hcomp : Continuous (fun r : ℝ => u (max r s)) :=
    hcont.comp_continuous (continuous_id.max continuous_const)
      fun r => le_trans hs (le_max_right r s)
  have hψ : LowerSemicontinuous (fun r : ℝ => φ (u (max r s))) :=
    fun r y hy => (hcomp.tendsto r).eventually (hlsc _ y hy)
  obtain ⟨a, ha, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn (nonempty_Icc.2 hst)
    isCompact_Icc (hψ.lowerSemicontinuousOn _)
  have hmax : ∀ r ∈ Icc s t, max r s = r := fun r hr => max_eq_left hr.1
  have hfin : ∀ r, 0 ≤ r → φ (u r) ≠ ⊤ := fun r hr =>
    ne_top_of_le_ne_top (EReal.coe_ne_top S) (hS r hr)
  have hlow : ∀ r ∈ Icc s t, (φ (u a)).toReal ≤ (φ (u r)).toReal := by
    intro r hr
    have h1 : φ (u (max a s)) ≤ φ (u (max r s)) := isMinOn_iff.1 hmin r hr
    rw [hmax a ha, hmax r hr] at h1
    exact EReal.toReal_le_toReal h1 (hnb _) (hfin r (hs.trans hr.1))
  have hup : ∀ r ∈ Icc s t, (φ (u r)).toReal ≤ S := by
    intro r hr
    have := EReal.toReal_le_toReal (hS r (hs.trans hr.1)) (hnb _) (EReal.coe_ne_top S)
    rwa [EReal.toReal_coe] at this
  refine ⟨?_, (φ (u a)).toReal, hlow⟩
  have hmeas : Measurable (fun r : ℝ => (φ (u (max r s))).toReal) := hψ.measurable.ereal_toReal
  have hg : IntervalIntegrable (fun r : ℝ => (φ (u (max r s))).toReal) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    have hconst : IntegrableOn (fun _ : ℝ => |(φ (u a)).toReal| + |S|) (Ioc s t) volume :=
      (continuous_const.integrableOn_Icc (a := s) (b := t)).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' hconst hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : r ∈ Icc s t := ⟨hr.1.le, hr.2⟩
    rw [hmax r hr', Real.norm_eq_abs, abs_le]
    have h1 := hlow r hr'
    have h2 := hup r hr'
    constructor <;>
      linarith [neg_abs_le (φ (u a)).toReal, le_abs_self S, abs_nonneg S,
        abs_nonneg (φ (u a)).toReal]
  refine (intervalIntegrable_congr ?_).1 hg
  intro r hr
  rw [uIoc_of_le hst] at hr
  show (φ (u (max r s))).toReal = (φ (u r)).toReal
  rw [max_eq_left hr.1.le]

end Helpers

section Bounds

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- **Local bounds along a family**: for `T ≥ 0` there are `u*`, `K`, `D` such that eventually the
steps are admissible and, up to the first node `≥ T`, the energy drop is at most `K` and the
distance to `u*` at most `D`. -/
theorem eventually_local_bounds (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {S : ℝ} {Ps : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (us : X) (K D : ℝ), 0 ≤ K ∧ 0 ≤ D ∧ ∀ᶠ k in atTop,
      IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ dom φ ∧
      (∀ n, 0 < 1 + lam * (Ps k).step n) ∧
      ∀ n ≤ (Ps k).index T, (φ (Us k 0)).toReal - (φ (Us k n)).toReal ≤ K ∧
        dist (Us k n) us ≤ D := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := hUs.exists
  have hD : (dom φ).Nonempty := ⟨Us k1 0, lt_of_le_of_lt hk1.2 (EReal.coe_lt_top S)⟩
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv hD
  set R := 1 + dist u₀ us
  set D2 := 2 * (2 * R ^ 2 + 2 * τs * (S - m)) * Real.exp (2 * aprioriRate 2 τs * (T + 1))
  refine ⟨us, dropBound S m τs R T, Real.sqrt (max D2 0), dropBound_nonneg _ _ _ _ _,
    Real.sqrt_nonneg _, ?_⟩
  set α := aprioriRate 2 τs
  have hα : 0 < α := by simp only [α, aprioriRate]; norm_num; positivity
  have ev1 := hPs.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * α)))
  have ev2 := hPs.eventually (eventually_lt_nhds (one_pos : (0 : ℝ) < 1))
  have ev4 := (Metric.tendsto_nhds.1 hU0) 1 one_pos
  filter_upwards [eventually_good hnb hl hτs hm hPs hUs hU0 hT, ev1, ev2, ev4, hUs]
    with k hk h1 h2 h4 h5
  obtain ⟨hU, hUd, hadm, hdrop⟩ := hk
  have hm0 := (Ps k).mesh_pos
  refine ⟨hU, hUd, fun n => ?_, fun n hn => ⟨?_, ?_⟩⟩
  · have := hadm n
    have hs := (Ps k).step_pos n
    have : l * (Ps k).step n ≤ lam * (Ps k).step n :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
    linarith
  · have := hU.toReal_energy_antitone hnb hUd hn
    linarith
  · have hSr : (φ (Us k 0)).toReal ≤ S := by
      have h := EReal.toReal_le_toReal h5.2 (hnb _) (EReal.coe_ne_top S)
      rwa [EReal.toReal_coe] at h
    have hR : dist (Us k 0) us ≤ R := by
      have := dist_triangle (Us k 0) u₀ us
      simp only [R]; linarith
    have hmesh : α * (Ps k).mesh ≤ 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have hd := hU.dist_sq_le_apriori' hnb hτs hm hmesh h2.le hUd hSr hR hT hn
    exact (le_abs_self _).trans (Real.abs_le_sqrt (hd.trans (le_max_left _ _)))

end Bounds

section Main

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

private theorem lt_toReal_of_coe_lt {x : EReal} {y : ℝ} (h : (y : EReal) < x) (hx : x ≠ ⊤) :
    y < x.toReal := by
  have hb : x ≠ ⊥ := ne_bot_of_gt h
  rw [← EReal.coe_toReal hx hb] at h
  exact EReal.coe_lt_coe_iff.1 h

private theorem coe_lt_of_lt_toReal {x : EReal} {y : ℝ} (h : y < x.toReal) (hx : x ≠ ⊤)
    (hb : x ≠ ⊥) : (y : EReal) < x := by
  rw [← EReal.coe_toReal hx hb]; exact EReal.coe_lt_coe_iff.2 h

private theorem tendsto_of_abs_sub_le {a b c : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hc : Tendsto c atTop (𝓝 0)) (h : ∀ᶠ k in atTop, |b k - a k| ≤ c k) :
    Tendsto b atTop (𝓝 L) := by
  have : Tendsto (fun k => b k - a k) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hc
  simpa using this.add ha

/-- The ½-Hölder bound under the local bounds of `eventually_local_bounds`. -/
theorem IsDiscreteSolution.dist_sq_le_of_local_bounds (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition}
    (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U)
    (hU0 : U 0 ∈ dom φ) {us : X} {K D T : ℝ}
    (hb : ∀ n ≤ P.index T, (φ (U 0)).toReal - (φ (U n)).toReal ≤ K ∧ dist (U n) us ≤ D)
    {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ P.index T) :
    dist (U m) (U n) ^ 2 ≤ 2 * (P.t m - P.t n) * (K + 2 * |lam| * D ^ 2) := by
  refine hU.dist_sq_le_of_bound hlsc hnb hconv hP hU0 hnm fun j hj hjm => ?_
  have h1 := (hb (j + 1) (by omega)).1
  have h2 : (φ (U n)).toReal ≤ (φ (U 0)).toReal := hU.toReal_energy_antitone hnb hU0 (Nat.zero_le _)
  have hd1 := (hb (j + 1) (by omega)).2
  have hd2 := (hb n (by omega)).2
  have hdd : dist (U (j + 1)) (U n) ≤ 2 * D := by
    have := dist_triangle_right (U (j + 1)) (U n) us; linarith
  have hsq : dist (U (j + 1)) (U n) ^ 2 ≤ 4 * D ^ 2 := by
    nlinarith [dist_nonneg (x := U (j + 1)) (y := U n)]
  have hl := neg_le_abs lam
  have : -lam / 2 * dist (U (j + 1)) (U n) ^ 2 ≤ |lam| / 2 * (4 * D ^ 2) := by
    have h0 := sq_nonneg (dist (U (j + 1)) (U n))
    have : -lam / 2 * dist (U (j + 1)) (U n) ^ 2 ≤ |lam| / 2 * dist (U (j + 1)) (U n) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    exact this.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  linarith

/-- **AGS Theorem 4.3.2**, integrated form (4.3.5), for data of finite energy: if a family of
discrete solutions with mesh `→ 0`, `U_k⁰ → u₀` and `φ(U_k⁰) ≤ S` converges pointwise on `[0, ∞)`
to `u`, then `u` is an `EVI_λ` solution (integrated form, every observer in `D(φ)`) starting at
`u₀`, continuous on `[0, ∞)`, with `φ(u(t)) ≤ S`. -/
theorem isEVISolution_of_tendsto_interp (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {S : ℝ}
    {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {u : ℝ → X}
    (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t))) :
    IsEVISolution φ lam u ∧ StartsAt u u₀ ∧ ContinuousOn u (Ici 0) ∧
      ∀ t, 0 ≤ t → φ (u t) ≤ S := by
  have hu0 : u 0 = u₀ := by
    have h0 := hu 0 le_rfl
    simp only [Partition.interp_zero] at h0
    exact tendsto_nhds_unique h0 hU0
  -- the energy bound
  have hSu : ∀ t, 0 ≤ t → φ (u t) ≤ S := by
    intro t ht
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have h1 := (hu t ht).eventually (hlsc (u t) S hlt)
    obtain ⟨k, hk1, hk2⟩ := (h1.and hUs).exists
    have := hk2.1.energy_antitone (Nat.zero_le ((Ps k).index t))
    simp only [Partition.interp] at hk1
    exact absurd (lt_of_lt_of_le hk1 (this.trans hk2.2)) (lt_irrefl _)
  -- the ½-Hölder bound
  have hHolder : ∀ T, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      dist (u t) (u s) ^ 2 ≤ C * (t - s) := by
    intro T hT
    obtain ⟨us, K, D, hK, hD, hev⟩ := eventually_local_bounds hlsc hnb hconv hPs hUs hU0 hT
    refine ⟨2 * (K + 2 * |lam| * D ^ 2), by positivity, fun s hs t ht hst => ?_⟩
    have hbound : ∀ᶠ k in atTop, dist ((Ps k).interp (Us k) t) ((Ps k).interp (Us k) s) ^ 2 ≤
        2 * (K + 2 * |lam| * D ^ 2) * (t - s + (Ps k).mesh) := by
      filter_upwards [hev] with k hk
      obtain ⟨hU, hUd, hadm, hb⟩ := hk
      have his : (Ps k).index s ≤ (Ps k).index t :=
        (Ps k).index_le_of_le_t (hst.trans ((Ps k).le_t_index t))
      have hit : (Ps k).index t ≤ (Ps k).index T :=
        (Ps k).index_le_of_le_t (ht.2.trans ((Ps k).le_t_index T))
      have hH := hU.dist_sq_le_of_local_bounds hlsc hnb hconv hadm hUd hb his hit
      have h1 : (Ps k).t ((Ps k).index t) ≤ t + (Ps k).mesh := (Ps k).t_index_le_add_mesh ht.1
      have h2 : s ≤ (Ps k).t ((Ps k).index s) := (Ps k).le_t_index s
      simp only [Partition.interp]
      refine hH.trans ?_
      have hB : 0 ≤ K + 2 * |lam| * D ^ 2 := by positivity
      nlinarith
    have hlim := ((hu t ht.1).dist (hu s hs.1)).pow 2
    have hR : Tendsto (fun k => 2 * (K + 2 * |lam| * D ^ 2) * (t - s + (Ps k).mesh)) atTop
        (𝓝 (2 * (K + 2 * |lam| * D ^ 2) * (t - s + 0))) :=
      (tendsto_const_nhds.add hPs).const_mul _
    have := le_of_tendsto_of_tendsto hlim hR hbound
    rwa [add_zero] at this
  -- continuity
  have hcont : ContinuousOn u (Ici 0) := by
    intro t0 ht0
    have ht0' : (0 : ℝ) ≤ t0 := ht0
    obtain ⟨C, hC, hH⟩ := hHolder (t0 + 1) (by linarith)
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 (ε ^ 2 / (C + 1)), by positivity, fun x hx hdx => ?_⟩
    have hx0 : (0 : ℝ) ≤ x := hx
    rw [Real.dist_eq] at hdx
    have hxT : x ≤ t0 + 1 := by linarith [(abs_lt.1 (hdx.trans_le (min_le_left _ _))).2]
    have hsq : dist (u x) (u t0) ^ 2 ≤ C * |x - t0| := by
      rcases le_total t0 x with h | h
      · rw [abs_of_nonneg (by linarith)]
        exact hH t0 ⟨ht0', by linarith⟩ x ⟨hx0, hxT⟩ h
      · rw [abs_of_nonpos (by linarith), dist_comm]
        have := hH x ⟨hx0, hxT⟩ t0 ⟨ht0', by linarith⟩ h
        linarith
    have h1 : |x - t0| < ε ^ 2 / (C + 1) := hdx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    have : C * |x - t0| < ε ^ 2 := by nlinarith [abs_nonneg (x - t0)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt this)
  have hstart : StartsAt u u₀ := by
    have h := (hcont 0 (mem_Ici.2 le_rfl)).tendsto
    rw [hu0] at h
    exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hint : ∀ s t, 0 ≤ s → s ≤ t →
      IntervalIntegrable (fun r => (φ (u r)).toReal) volume s t ∧
        ∃ c : ℝ, ∀ r ∈ Icc s t, c ≤ (φ (u r)).toReal :=
    fun s t hs hst => energy_intervalIntegrable_of_continuousOn hlsc hnb hcont hSu hs hst
  refine ⟨⟨fun t ht => lt_of_le_of_lt (hSu t ht.le) (EReal.coe_lt_top S),
    hcont.mono Ioi_subset_Ici_self, fun s t hs hst => (hint s t hs.le hst).1, ?_, Subset.rfl⟩,
    hstart, hcont, hSu⟩
  -- the evolution variational inequality
  intro w hw s t hs hst
  have ht0 : 0 ≤ t := hs.le.trans hst.le
  have htpos : 0 < t := hs.trans hst
  obtain ⟨us, K, D, hK, hD, hev⟩ := eventually_local_bounds hlsc hnb hconv hPs hUs hU0 ht0
  set C := 2 * (K + 2 * |lam| * D ^ 2) with hCdef
  have hC : 0 ≤ C := by positivity
  set E := D + dist us w
  have hu₀dom : u₀ ∈ dom φ := by
    rw [← hu0]; exact lt_of_le_of_lt (hSu 0 le_rfl) (EReal.coe_lt_top S)
  have hφ0 : ∀ᶠ k in atTop, (φ u₀).toReal - 1 < (φ (Us k 0)).toReal := by
    have hlt : (((φ u₀).toReal - 1 : ℝ) : EReal) < φ u₀ :=
      coe_lt_of_lt_toReal (by linarith) hu₀dom.ne (hnb u₀)
    filter_upwards [hU0.eventually (hlsc u₀ _ hlt), hUs] with k hk hk'
    exact lt_toReal_of_coe_lt hk (ne_top_of_le_ne_top (EReal.coe_ne_top S) hk'.2)
  -- the step at a cell of `(0, t]`
  have hstep : ∀ k, IsDiscreteSolution φ 2 (Ps k) (Us k) → Us k 0 ∈ dom φ →
      (∀ n, 0 < 1 + lam * (Ps k).step n) →
      (∀ n ≤ (Ps k).index t, (φ (Us k 0)).toReal - (φ (Us k n)).toReal ≤ K ∧
        dist (Us k n) us ≤ D) →
      ∀ n, n + 1 ≤ (Ps k).index t → dist (Us k n) (Us k (n + 1)) ≤ Real.sqrt (C * (Ps k).mesh) := by
    intro k hU hUd hadm hb n hn
    have h := hU.dist_sq_le_of_local_bounds hlsc hnb hconv hadm hUd hb (Nat.le_succ n) hn
    rw [(Ps k).t_succ, add_sub_cancel_left, dist_comm] at h
    have h' : dist (Us k n) (Us k (n + 1)) ^ 2 ≤ C * (Ps k).mesh := by
      refine h.trans ?_
      have hB : 0 ≤ K + 2 * |lam| * D ^ 2 := by positivity
      have := (Ps k).step_le_mesh n
      simp only [hCdef]; nlinarith
    exact (le_abs_self _).trans (Real.abs_le_sqrt h')
  -- (a) the interpolated squared distances converge
  have hg_lim : ∀ r, 0 < r → r ≤ t → Tendsto (fun k => (Ps k).affineInterp
      (fun j => dist (Us k j) w ^ 2) r) atTop (𝓝 (dist (u r) w ^ 2)) := by
    intro r hr hrt
    refine tendsto_of_abs_sub_le (((hu r hr.le).dist tendsto_const_nhds).pow 2)
      (c := fun k => 2 * E * Real.sqrt (C * (Ps k).mesh)) ?_ ?_
    · have := ((hPs.const_mul C).sqrt).const_mul (2 * E)
      simpa using this
    filter_upwards [hev] with k hk
    obtain ⟨hU, hUd, hadm, hb⟩ := hk
    obtain ⟨n, -, hn⟩ := (Ps k).exists_cell hr ((Ps k).le_t_index r)
    have hidx : (Ps k).index r = n + 1 := (Ps k).index_of_mem_Ioc hn
    have hn1 : n + 1 ≤ (Ps k).index t := hidx ▸ (Ps k).index_le_of_le_t (hrt.trans ((Ps k).le_t_index t))
    have hcell := ((Ps k).affineInterp_cell_bounds (fun j => dist (Us k j) w ^ 2) hn).1
    rw [(Ps k).interp_of_mem_Ioc _ hn]
    have hd0 : dist (Us k n) w ≤ E := by
      have := (hb n (by omega)).2; have := dist_triangle (Us k n) us w; simp only [E]; linarith
    have hd1 : dist (Us k (n + 1)) w ≤ E := by
      have := (hb (n + 1) hn1).2; have := dist_triangle (Us k (n + 1)) us w; simp only [E]; linarith
    have hs1 := hstep k hU hUd hadm hb n hn1
    have hdiff : |dist (Us k (n + 1)) w ^ 2 - dist (Us k n) w ^ 2| ≤
        2 * E * Real.sqrt (C * (Ps k).mesh) := by
      have hab := abs_dist_sub_le (Us k (n + 1)) (Us k n) w
      rw [dist_comm (Us k (n + 1)) (Us k n)] at hab
      have e : dist (Us k (n + 1)) w ^ 2 - dist (Us k n) w ^ 2 =
          (dist (Us k (n + 1)) w - dist (Us k n) w) * (dist (Us k (n + 1)) w + dist (Us k n) w) := by
        ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ dist (Us k (n + 1)) w +
        dist (Us k n) w)]
      have hsum : dist (Us k (n + 1)) w + dist (Us k n) w ≤ 2 * E := by linarith
      calc |dist (Us k (n + 1)) w - dist (Us k n) w| * (dist (Us k (n + 1)) w + dist (Us k n) w)
          ≤ Real.sqrt (C * (Ps k).mesh) * (2 * E) :=
            mul_le_mul (hab.trans hs1) hsum (by positivity) (Real.sqrt_nonneg _)
        _ = _ := by ring
    exact hcell.trans hdiff
  -- (b) the distance term converges (dominated convergence)
  have hst' : s ≤ t := hst.le
  have hIl : Tendsto (fun k => ∫ r in s..t, lam / 2 * dist ((Ps k).interp (Us k) r) w ^ 2) atTop
      (𝓝 (∫ r in s..t, lam / 2 * dist (u r) w ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => |lam| / 2 * E ^ 2) (Eventually.of_forall fun k =>
        (intervalIntegrable_dist_interp_sq (Ps k) (Us k) w (lam / 2) hs.le hst').def'.aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with k hk
      obtain ⟨hU, hUd, hadm, hb⟩ := hk
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hst'] at hx
      have hx0 : 0 < x := hs.trans hx.1
      have hix : (Ps k).index x ≤ (Ps k).index t :=
        (Ps k).index_le_of_le_t (hx.2.trans ((Ps k).le_t_index t))
      have hd : dist ((Ps k).interp (Us k) x) w ≤ E := by
        have := (hb _ hix).2
        have := dist_triangle ((Ps k).interp (Us k) x) us w
        simp only [Partition.interp] at *; simp only [E]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_two,
        abs_of_nonneg (sq_nonneg (dist ((Ps k).interp (Us k) x) w))]
      have := pow_le_pow_left₀ dist_nonneg hd 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    · refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hst'] at hx
      exact (((hu x (hs.trans hx.1).le).dist tendsto_const_nhds).pow 2).const_mul _
  -- (c) Fatou for the energy term
  obtain ⟨hgint, cg, hcg⟩ := hint s t hs.le hst'
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((hev.and hφ0).and hUs)
  set c₀ := max (K + 1 - (φ u₀).toReal) (-cg)
  set f : ℕ → ℝ → ℝ := fun k r =>
    (Ps (k + K0)).affineInterp (fun j => (φ (Us (k + K0) j)).toReal) r with hfdef
  set g : ℝ → ℝ := fun r => (φ (u r)).toReal
  set Rk : ℕ → ℝ := fun k => (t - s) * (φ w).toReal + 1 / 2 * ((Ps k).mesh * K) -
    1 / 2 * (Ps k).affineInterp (fun j => dist (Us k j) w ^ 2) t +
    1 / 2 * (Ps k).affineInterp (fun j => dist (Us k j) w ^ 2) s -
    ∫ r in s..t, lam / 2 * dist ((Ps k).interp (Us k) r) w ^ 2 with hRkdef
  have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.le
  have hf : ∀ k, IntervalIntegrable (f k) volume s t := fun k => by
    obtain ⟨K', hK'⟩ := (Ps (k + K0)).exists_lipschitzOnWith_affineInterp
      (fun j => (φ (Us (k + K0) j)).toReal) t
    exact (hK'.continuousOn.mono (by rw [uIcc_of_le hst']; exact hsub)).intervalIntegrable
  -- `φ_τ(r) ≥ φ(Ū_τ(r))` on `(0, t]`
  have hfge : ∀ k, ∀ r, 0 < r → r ≤ t →
      (φ ((Ps (k + K0)).interp (Us (k + K0)) r)).toReal ≤ f k r ∧
        φ ((Ps (k + K0)).interp (Us (k + K0)) r) ≤ S := by
    intro k r hr hrt
    obtain ⟨⟨⟨hU, hUd, hadm, hb⟩, -⟩, -, hSk⟩ := hK0 (k + K0) (Nat.le_add_left _ _)
    obtain ⟨n, -, hn⟩ := (Ps (k + K0)).exists_cell hr ((Ps (k + K0)).le_t_index r)
    rw [(Ps (k + K0)).interp_of_mem_Ioc _ hn]
    exact ⟨((Ps (k + K0)).affineInterp_cell_bounds (fun j => (φ (Us (k + K0) j)).toReal) hn).2
      (hU.toReal_energy_antitone hnb hUd (Nat.le_succ n)),
      (hU.energy_antitone (Nat.zero_le _)).trans hSk⟩
  have hlow : ∀ k, ∀ r ∈ Ioc s t, -c₀ ≤ f k r := by
    intro k r hr
    obtain ⟨⟨⟨hU, hUd, hadm, hb⟩, hφk⟩, -⟩ := hK0 (k + K0) (Nat.le_add_left _ _)
    have h1 := (hfge k r (hs.trans hr.1) hr.2).1
    have hidx : (Ps (k + K0)).index r ≤ (Ps (k + K0)).index t :=
      (Ps (k + K0)).index_le_of_le_t (hr.2.trans ((Ps (k + K0)).le_t_index t))
    have h2 := (hb _ hidx).1
    simp only [Partition.interp] at h1
    have : -c₀ ≤ (φ u₀).toReal - 1 - K := by
      simp only [c₀]; linarith [le_max_left (K + 1 - (φ u₀).toReal) (-cg)]
    linarith
  have hglow : ∀ r ∈ Ioc s t, -c₀ ≤ g r := fun r hr => by
    have h1 := hcg r ⟨hr.1.le, hr.2⟩
    have h2 : -c₀ ≤ cg := by
      simp only [c₀]; linarith [le_max_right (K + 1 - (φ u₀).toReal) (-cg)]
    simp only [g]; linarith
  have hlsc' : ∀ r ∈ Ioc s t, ∀ y : ℝ, y < g r → ∀ᶠ k in atTop, y < f k r := by
    intro r hr y hy
    have hr0 : 0 < r := hs.trans hr.1
    have hfin : φ (u r) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top S) (hSu r hr0.le)
    have hyE : (y : EReal) < φ (u r) := coe_lt_of_lt_toReal hy hfin (hnb _)
    have hcv := (hu r hr0.le).comp (tendsto_add_atTop_nat K0)
    filter_upwards [hcv.eventually (hlsc (u r) y hyE)] with k hk
    obtain ⟨h1, h2⟩ := hfge k r hr0 hr.2
    exact (lt_toReal_of_coe_lt hk (ne_top_of_le_ne_top (EReal.coe_ne_top S) h2)).trans_le h1
  have hR : Tendsto (fun k => Rk (k + K0)) atTop
      (𝓝 ((t - s) * (φ w).toReal + 1 / 2 * (0 * K) - 1 / 2 * dist (u t) w ^ 2 +
        1 / 2 * dist (u s) w ^ 2 - ∫ r in s..t, lam / 2 * dist (u r) w ^ 2)) := by
    have h := ((((tendsto_const_nhds (x := (t - s) * (φ w).toReal)).add
      ((hPs.mul_const K).const_mul (1 / 2))).sub
      ((hg_lim t htpos le_rfl).const_mul (1 / 2))).add
        ((hg_lim s hs hst').const_mul (1 / 2))).sub hIl
    exact h.comp (tendsto_add_atTop_nat K0)
  have hle : ∀ᶠ k in atTop, ∫ r in s..t, f k r ≤ Rk (k + K0) := by
    refine Eventually.of_forall fun k => ?_
    obtain ⟨⟨⟨hU, hUd, hadm, hb⟩, -⟩, -⟩ := hK0 (k + K0) (Nat.le_add_left _ _)
    have hie := hU.integrated_evi hlsc hnb hconv hadm (subset_closure hUd) hw hs.le hst'
    have hres := hU.integral_residual_le_mesh' hnb hUd hs.le hst' ((Ps (k + K0)).le_t_index t)
    have hdrop := (hb _ le_rfl).1
    have hres' : ∫ r in s..t, residual (Ps (k + K0)) φ (Us (k + K0)) r ≤
        (Ps (k + K0)).mesh * K :=
      hres.trans (mul_le_mul_of_nonneg_left hdrop (Ps (k + K0)).mesh_pos.le)
    have hf' : IntervalIntegrable (fun r => (Ps (k + K0)).affineInterp
        (fun j => (φ (Us (k + K0) j)).toReal) r) volume s t := hf k
    rw [intervalIntegral.integral_add (intervalIntegrable_dist_interp_sq _ _ w _ hs.le hst') hf']
      at hie
    simp only [Rk, f]
    linarith
  have hfatou := fatou_intervalIntegral hst' hf hgint hlow hglow hlsc' hR hle
  -- (d) the conclusion
  have hlint : IntervalIntegrable (fun r => lam / 2 * dist (u r) w ^ 2) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hst']
    have hc : ContinuousOn u (Icc s t) :=
      hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs.le))
    exact continuousOn_const.mul ((continuousOn_dist hc continuousOn_const).pow 2)
  show 1 / 2 * dist (u t) w ^ 2 - 1 / 2 * dist (u s) w ^ 2 +
    ∫ r in s..t, ((φ (u r)).toReal + lam / 2 * dist (u r) w ^ 2) ≤ (t - s) * (φ w).toReal
  rw [intervalIntegral.integral_add hgint hlint]
  simp only [g] at hfatou
  linarith

/-- **AGS Theorem 4.3.2** for minimizing movements with initial datum of finite energy: if
`u ∈ MM(Φ; u₀)` (`σ` the metric topology), `u(0) = u₀ ∈ D(φ)`, then `u` is an `EVI_λ` solution
(integrated form (4.3.5), hence (4.0.13)) starting at `u₀`, continuous on `[0, ∞)`. -/
theorem IsMM.isEVISolution (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) :
    IsEVISolution φ lam u ∧ StartsAt u u₀ ∧ ContinuousOn u (Ici 0) := by
  obtain ⟨δ, hδ, U, hU, -, hL⟩ := hu
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨hE, hT⟩ := hL uniformSeq hPs
  have hlt : φ u₀ < (((φ u₀).toReal + 1 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal hu₀.ne (hnb u₀)]
    exact EReal.coe_lt_coe_iff.2 (by rw [EReal.toReal_coe]; exact lt_add_one _)
  have hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (U (uniformSeq k)) ∧
      φ (U (uniformSeq k) 0) ≤ (((φ u₀).toReal + 1 : ℝ) : EReal) := by
    filter_upwards [hPs.eventually (eventually_lt_nhds hδ), hE.eventually (eventually_lt_nhds hlt)]
      with k hk hk'
    exact ⟨hU _ hk, hk'.le⟩
  have h0 : Tendsto (fun k => U (uniformSeq k) 0) atTop (𝓝 u₀) := by
    simpa only [Partition.interp_zero, hu0] using hT 0 le_rfl
  obtain ⟨h1, h2, h3, -⟩ := isEVISolution_of_tendsto_interp hlsc hnb hconv hPs hUs h0 hT
  exact ⟨h1, h2, h3⟩

/-- **AGS Proposition 4.3.1 for every `λ`** (data of finite energy), via the EVI: if
`u ∈ MM(Φ; u₀)`, `v ∈ MM(Φ; v₀)`, `u(0) = u₀`, `v(0) = v₀` in `D(φ)`, then
`d(u(t), v(t)) ≤ e^{−λt} d(u₀, v₀)` for `t ≥ 0`. (For `λ > 0` the book's proof through (4.2.12)
does not apply; the EVI gives it.) -/
theorem IsMM.dist_le_exp_of_isEVI (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ v₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hv₀ : v₀ ∈ dom φ) {u v : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u)
    (hv : IsMM inferInstance φ 2 v₀ v) (hu0 : u 0 = u₀) (hv0 : v 0 = v₀) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (v t) ≤ Real.exp (-lam * t) * dist u₀ v₀ := by
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0; rw [hu0, hv0, mul_zero, Real.exp_zero, one_mul]
  obtain ⟨hue, hus, -⟩ := hu.isEVISolution hlsc hnb hconv hu₀ hu0
  obtain ⟨hve, hvs, -⟩ := hv.isEVISolution hlsc hnb hconv hv₀ hv0
  exact evi_contraction_of_startsAt hue hve hus hvs htpos

end Main

section ClosureEVI

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

/-- **AGS Theorem 4.3.2 for data in `cl D(φ)`** (the approximation argument of p. 94): if a family
of discrete solutions with data in `cl D(φ)`, `U_k⁰ → u₀`, converges pointwise on `[0, ∞)` to `u`,
then `u` is an `EVI_λ` solution starting at `u₀`. The proof approximates `u₀` by `vₙ ∈ D(φ)`,
uses the finite-energy case, the stability of EVI solutions
(`EVIPaper.Sec2.exists_limit_solution`) and the contraction of Proposition 4.3.1. -/
theorem isEVISolution_of_tendsto_interp_of_closure (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X}
    {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {u : ℝ → X}
    (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t))) :
    IsEVISolution φ lam u ∧ StartsAt u u₀ := by
  have hu₀ : u₀ ∈ closure (dom φ) :=
    isClosed_closure.mem_of_tendsto hU0 (hUs.mono fun k hk => hk.2)
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1 hu₀
  -- the minimizing movements from `vₙ` and their EVI
  choose w hw0 hwMM keyw using fun n => exists_isMM hlsc hnb hconv (hv n)
  have hwE : ∀ n, IsEVISolution φ lam (w n) ∧ StartsAt (w n) (v n) := fun n => by
    obtain ⟨h1, h2, -⟩ := (hwMM n).isEVISolution hlsc hnb hconv (hv n) (hw0 n)
    exact ⟨h1, h2⟩
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel φ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨W, hWe, hWs, hWlim⟩ := exists_limit_solution hnb hlsc hcomplete hvlim hwE
  -- `u = W` at positive times
  have heq : ∀ t, 0 < t → u t = W t := by
    intro t ht
    set l := min lam 0
    have hl : l ≤ 0 := min_le_right _ _
    have hconv0 : HasConvexMMFunctionalAllBases φ l := hconv.mono (min_le_left _ _)
    have hbound : ∀ n, dist (u t) (w n t) ≤ Real.exp (-l * t) * dist u₀ (v n) := by
      intro n
      obtain ⟨Vs, hVs, hV0, -⟩ := exists_family_near hlsc hnb hl hconv0 (hv n) hPs hUs hU0 ht.le
      have hVs' : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Vs k) ∧
          Vs k 0 ∈ closure (dom φ) :=
        hVs.mono fun k hk => ⟨hk.1, subset_closure (lt_of_le_of_lt hk.2 (EReal.coe_lt_top _))⟩
      have hvt : ∀ r, 0 ≤ r → Tendsto (fun k => (Ps k).interp (Vs k) r) atTop (𝓝 (w n r)) :=
        fun r hr => (keyw n _ Ps hPs Vs hVs hV0 r).tendsto_at ⟨hr, le_rfl⟩
      exact dist_le_exp_of_tendsto_interp hlsc hnb hl hconv0 hPs hUs hVs' hU0 hV0 hu hvt ht.le
    have hlim0 : Tendsto (fun n => Real.exp (-l * t) * dist u₀ (v n)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := u₀)).dist hvlim).const_mul (Real.exp (-l * t)))
    have hwu : Tendsto (fun n => w n t) atTop (𝓝 (u t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact hbound n) hlim0
    exact tendsto_nhds_unique hwu (hWlim t ht)
  refine ⟨hWe.congr heq, ?_⟩
  refine hWs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heq t ht).symm

/-- **AGS Theorem 4.3.2, `u₀ ∈ cl D(φ)`**: the minimizing movement of Corollary 4.2.5 is an
`EVI_λ` solution starting at `u₀`. -/
theorem exists_isMM_isEVISolution_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X}
    (hu₀ : u₀ ∈ closure (dom φ)) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsMM inferInstance φ 2 u₀ u ∧ IsEVISolution φ lam u ∧
      StartsAt u u₀ := by
  obtain ⟨u, hu0, huMM, key⟩ := exists_isMM_of_closure hlsc hnb hconv hu₀
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right _ _
  have hconv0 : HasConvexMMFunctionalAllBases φ l := hconv.mono (min_le_left _ _)
  set δ := 1 / (1 - l)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  have hex : ∀ k, (uniformSeq k).mesh < δ →
      ∃ V : ℕ → X, V 0 = u₀ ∧ IsDiscreteSolution φ 2 (uniformSeq k) V := fun k h =>
    exists_isDiscreteSolution_of_convex hlsc hnb hconv0
      ((uniformSeq k).admissible_of_mesh_lt hl h) hu₀
  let Us : ℕ → ℕ → X := fun k => if h : (uniformSeq k).mesh < δ then (hex k h).choose
    else fun _ => u₀
  have hUs' : ∀ k, (uniformSeq k).mesh < δ → Us k 0 = u₀ ∧
      IsDiscreteSolution φ 2 (uniformSeq k) (Us k) :=
    fun k h => by simp only [Us, h, ↓reduceDIte]; exact (hex k h).choose_spec
  have hev := hPs.eventually (eventually_lt_nhds hδ)
  have hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (Us k) ∧
      Us k 0 ∈ closure (dom φ) :=
    hev.mono fun k hk => ⟨(hUs' k hk).2, by rw [(hUs' k hk).1]; exact hu₀⟩
  have hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀) :=
    tendsto_const_nhds.congr' (hev.mono fun k hk => (hUs' k hk).1.symm)
  have hut : ∀ t, 0 ≤ t → Tendsto (fun k => (uniformSeq k).interp (Us k) t) atTop (𝓝 (u t)) :=
    fun t ht => (key uniformSeq hPs Us hUs hU0 t).tendsto_at ⟨ht, le_rfl⟩
  obtain ⟨h1, h2⟩ := isEVISolution_of_tendsto_interp_of_closure hlsc hnb hconv hPs hUs hU0 hut
  exact ⟨u, hu0, huMM, h1, h2⟩

/-- On a uniform partition the index shifts by one under `t ↦ t + τ`, for `t ≥ 0`. -/
theorem Partition.uniform_index_add {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    (Partition.uniform τ hτ).index (t + τ) = (Partition.uniform τ hτ).index t + 1 := by
  set P := Partition.uniform τ hτ
  set n := P.index t
  refine (P.index_eq_iff (Nat.succ_pos n)).2 ⟨?_, ?_⟩
  · show P.t (n + 1 - 1) < t + τ
    rw [Nat.add_sub_cancel]
    simp only [P, Partition.uniform_t]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]; simp; linarith
    · have h := ((P.index_eq_iff hn).1 rfl).1
      simp only [P, Partition.uniform_t] at h
      have e : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      rw [e] at h
      nlinarith
  · have h := P.le_t_index t
    simp only [P, Partition.uniform_t] at h ⊢
    push_cast; nlinarith

omit [CompleteSpace X] in
/-- A discrete solution on a uniform partition, shifted by one step, is a discrete solution on
the same partition, and its interpolant is the time-shifted interpolant. -/
theorem IsDiscreteSolution.shift {φ : X → EReal} {τ : ℝ} {hτ : 0 < τ} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 (Partition.uniform τ hτ) U) :
    IsDiscreteSolution φ 2 (Partition.uniform τ hτ) (fun n => U (n + 1)) :=
  fun n => hU (n + 1)

omit [MetricSpace X] [CompleteSpace X] in
theorem Partition.uniform_interp_shift {τ : ℝ} (hτ : 0 < τ) (U : ℕ → X) {t : ℝ} (ht : 0 ≤ t) :
    (Partition.uniform τ hτ).interp (fun n => U (n + 1)) t =
      (Partition.uniform τ hτ).interp U (t + τ) := by
  simp only [Partition.interp, Partition.uniform_index_add hτ ht]

omit [CompleteSpace X] in
/-- The first step of a discrete solution lands in `D(φ)`. -/
theorem IsDiscreteSolution.one_mem_dom {φ : X → EReal} {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hD : (dom φ).Nonempty) : U 1 ∈ dom φ := by
  obtain ⟨w, hw⟩ := hD
  have h1 : mmFunctionalP φ 2 (P.step 0) (U 0) (U 1) ≤ mmFunctionalP φ 2 (P.step 0) (U 0) w := by
    rw [mmFunctionalP_eq_moreauYosidaP (hU 0)]; exact iInf_le _ _
  have h2 : mmFunctionalP φ 2 (P.step 0) (U 0) w < ⊤ := by
    rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff]; exact hw
  have h3 := h1.trans_lt h2
  rw [mmFunctionalP_two, mmFunctional, add_coe_lt_top_iff] at h3
  exact h3

omit [CompleteSpace X] in
/-- The size of the first step, from an arbitrary initial point: with a lower bound
`m ≤ φ_{τs}(us)` and `4h ≤ τs`, `d²(U⁰, U¹) ≤ 4h (φ(w) − m + d²(us, U⁰)/τs) + 2 d²(U⁰, w)` for
every `w ∈ D(φ)`. -/
theorem IsDiscreteSolution.dist_one_sq_le {φ : X → EReal} (hnb : NeverBot φ) {h : ℝ}
    (hh : 0 < h) {U : ℕ → X} (hU : IsDiscreteSolution φ 2 (Partition.uniform h hh) U)
    {τs : ℝ} (hτs : 4 * h ≤ τs) {us : X} {m : ℝ} (hm : (m : EReal) ≤ moreauYosidaP φ 2 τs us)
    {w : X} (hw : w ∈ dom φ) :
    dist (U 0) (U 1) ^ 2 ≤
      4 * h * ((φ w).toReal - m + dist us (U 0) ^ 2 / τs) + 2 * dist (U 0) w ^ 2 := by
  have hτs0 : 0 < τs := by linarith
  have hD : (dom φ).Nonempty := ⟨w, hw⟩
  have h1d := hU.one_mem_dom hD
  -- the resolvent inequality against `w`
  have hres : mmFunctionalP φ 2 h (U 0) (U 1) ≤ mmFunctionalP φ 2 h (U 0) w := by
    have := mmFunctionalP_eq_moreauYosidaP (hU 0)
    simp only [Partition.uniform] at this
    rw [this]; exact iInf_le _ _
  rw [mmFunctionalP_two_eq_coe hnb h1d, mmFunctionalP_two_eq_coe hnb hw] at hres
  have hres' := EReal.coe_le_coe_iff.1 hres
  -- the lower bound at `U 1`
  have hlow : (m : EReal) ≤ mmFunctionalP φ 2 τs us (U 1) := hm.trans (iInf_le _ _)
  rw [mmFunctionalP_two_eq_coe hnb h1d] at hlow
  have hlow' := EReal.coe_le_coe_iff.1 hlow
  have htri : dist us (U 1) ^ 2 ≤ 2 * dist (U 0) (U 1) ^ 2 + 2 * dist us (U 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ dist_nonneg (dist_triangle us (U 0) (U 1)) 2
    nlinarith [sq_nonneg (dist us (U 0) - dist (U 0) (U 1))]
  set D := dist (U 0) (U 1) ^ 2
  set A := dist us (U 1) ^ 2
  set B := dist us (U 0) ^ 2
  set E := dist (U 0) w ^ 2
  set q := h / τs with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : 4 * q ≤ 1 := by
    rw [hqdef, ← mul_div_assoc, div_le_one hτs0]; exact hτs
  have r1 : 4 * h * (φ (U 1)).toReal + 2 * D ≤ 4 * h * (φ w).toReal + 2 * E := by
    have := mul_le_mul_of_nonneg_left hres' (by positivity : (0 : ℝ) ≤ 4 * h)
    have e1 : 4 * h * ((φ (U 1)).toReal + D / (2 * h)) = 4 * h * (φ (U 1)).toReal + 2 * D := by
      field_simp; ring
    have e2 : 4 * h * ((φ w).toReal + E / (2 * h)) = 4 * h * (φ w).toReal + 2 * E := by
      field_simp; ring
    rw [e1, e2] at this; exact this
  have r2 : 4 * h * m ≤ 4 * h * (φ (U 1)).toReal + 2 * q * A := by
    have := mul_le_mul_of_nonneg_left hlow' (by positivity : (0 : ℝ) ≤ 4 * h)
    have e1 : 4 * h * ((φ (U 1)).toReal + A / (2 * τs)) = 4 * h * (φ (U 1)).toReal + 2 * q * A := by
      rw [hqdef]; field_simp; ring
    rw [e1] at this; exact this
  have r3 : 2 * q * A ≤ D + 4 * q * B := by
    have h1 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * q)
    have h2 := mul_le_mul_of_nonneg_right hq1 (sq_nonneg (dist (U 0) (U 1)))
    nlinarith
  have e3 : 4 * h * ((φ w).toReal - m + B / τs) = 4 * h * (φ w).toReal - 4 * h * m + 4 * q * B := by
    rw [hqdef]; field_simp
  rw [e3]
  linarith

/-- A minimizing movement from `u₀ ∈ cl D(φ)` with `u(0) = u₀` agrees at positive times with an
`EVI_λ` solution starting at `u₀`. The discrete data of the minimizing movement may lie outside
`cl D(φ)`; the families are shifted by one step, which lands in `D(φ)`. -/
theorem IsMM.exists_isEVISolution_eq (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ))
    {u : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) :
    ∃ w : ℝ → X, IsEVISolution φ lam w ∧ StartsAt w u₀ ∧ ∀ t, 0 < t → u t = w t := by
  obtain ⟨δ, hδ, U, hU, -, hL⟩ := hu
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨-, hT⟩ := hL uniformSeq hPs
  have hD : (dom φ).Nonempty := closure_nonempty_iff.1 ⟨u₀, hu₀⟩
  set hk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hkdef
  have hkpos : ∀ k, 0 < hk k := fun k => by positivity
  have hmesh : ∀ k, (uniformSeq k).mesh = hk k := fun k => by
    simp only [uniformSeq, Partition.uniform_mesh, hk]
  have hktend : Tendsto hk atTop (𝓝 0) := by
    simpa only [hmesh] using hPs
  set Us : ℕ → ℕ → X := fun k => U (uniformSeq k)
  set Vs : ℕ → ℕ → X := fun k n => Us k (n + 1)
  have hsol : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (Us k) :=
    (hPs.eventually (eventually_lt_nhds hδ)).mono fun k hk' => hU _ hk'
  have ha : Tendsto (fun k => Us k 0) atTop (𝓝 u₀) := by
    simpa only [Partition.interp_zero, hu0] using hT 0 le_rfl
  -- the first steps converge to `u₀`
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv hD
  have hdist : Tendsto (fun k => dist (Us k 0) (Us k 1)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun k => hc.trans_le dist_nonneg,
      fun ε hε => ?_⟩
    obtain ⟨w, hw, hwu⟩ := Metric.mem_closure_iff.1 hu₀ (ε / 4) (by positivity)
    have hB : Tendsto (fun k => 4 * hk k * ((φ w).toReal - m + dist us (Us k 0) ^ 2 / τs) +
        2 * dist (Us k 0) w ^ 2) atTop
        (𝓝 (4 * 0 * ((φ w).toReal - m + dist us u₀ ^ 2 / τs) + 2 * dist u₀ w ^ 2)) :=
      ((hktend.const_mul 4).mul (tendsto_const_nhds.add
        (((tendsto_const_nhds.dist ha).pow 2).div_const τs))).add
        (((ha.dist tendsto_const_nhds).pow 2).const_mul 2)
    have hlim : 4 * 0 * ((φ w).toReal - m + dist us u₀ ^ 2 / τs) + 2 * dist u₀ w ^ 2 < ε ^ 2 := by
      have : dist u₀ w ^ 2 < (ε / 4) ^ 2 := pow_lt_pow_left₀ hwu dist_nonneg two_ne_zero
      nlinarith
    filter_upwards [hsol, hB.eventually (eventually_lt_nhds hlim),
      hktend.eventually (eventually_le_nhds (show (0 : ℝ) < τs / 4 by positivity))]
      with k hsk hBk hhk
    have hsk' : IsDiscreteSolution φ 2 (Partition.uniform (hk k) (hkpos k)) (Us k) := hsk
    have h1 := hsk'.dist_one_sq_le hnb (hkpos k) (by linarith) hm hw
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (h1.trans_lt hBk)
  have hb : Tendsto (fun k => Vs k 0) atTop (𝓝 u₀) := ha.congr_dist hdist
  -- the shifted family
  have hVs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (Vs k) ∧
      Vs k 0 ∈ closure (dom φ) := by
    filter_upwards [hsol] with k hsk
    have hsk' : IsDiscreteSolution φ 2 (Partition.uniform (hk k) (hkpos k)) (Us k) := hsk
    exact ⟨hsk'.shift, subset_closure (hsk.one_mem_dom hD)⟩
  obtain ⟨w, hw⟩ := tendstoUniformlyOn_interp_of_closure hlsc hnb hconv hPs hVs hb
  have hpt : ∀ t, 0 ≤ t → Tendsto (fun k => (uniformSeq k).interp (Vs k) t) atTop (𝓝 (w t)) :=
    fun t ht => (hw t).tendsto_at ⟨ht, le_rfl⟩
  obtain ⟨hwE, hwS⟩ := isEVISolution_of_tendsto_interp_of_closure hlsc hnb hconv hPs hVs hb hpt
  refine ⟨w, hwE, hwS, fun t ht => ?_⟩
  -- `interp Us t = interp Vs (t − h_k)` once `h_k ≤ t`
  have hg : Tendsto (fun k => t - hk k) atTop (𝓝[Icc 0 t] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub hktend, ?_⟩
    filter_upwards [hktend.eventually (eventually_le_nhds ht)] with k hk'
    exact ⟨by linarith, by linarith [hkpos k]⟩
  have hwc : ContinuousWithinAt w (Icc 0 t) t :=
    (hwE.continuousOn.continuousAt (Ioi_mem_nhds ht)).continuousWithinAt
  have hconvV := (hw t).tendsto_comp hwc hg
  have heq : ∀ᶠ k in atTop, (uniformSeq k).interp (Vs k) (t - hk k) =
      (uniformSeq k).interp (Us k) t := by
    filter_upwards [hktend.eventually (eventually_le_nhds ht)] with k hk'
    have := Partition.uniform_interp_shift (hkpos k) (Us k) (show 0 ≤ t - hk k by linarith)
    rw [sub_add_cancel] at this
    exact this
  exact tendsto_nhds_unique (hT t ht.le) (hconvV.congr' heq)

/-- **Uniqueness of the minimizing movement (AGS Theorem 4.0.4 (i)) for `u₀ ∈ cl D(φ)`**: two
minimizing movements from `u₀` with `u(0) = v(0) = u₀` coincide. Their discrete data need not lie
in `cl D(φ)`. -/
theorem IsMM.eq_of_isMM_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ))
    {u v : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u) (hv : IsMM inferInstance φ 2 u₀ v)
    (hu0 : u 0 = u₀) (hv0 : v 0 = u₀) {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  rcases ht.eq_or_lt with rfl | htpos
  · rw [hu0, hv0]
  obtain ⟨w₁, hw₁, hs₁, he₁⟩ := hu.exists_isEVISolution_eq hlsc hnb hconv hu₀ hu0
  obtain ⟨w₂, hw₂, hs₂, he₂⟩ := hv.exists_isEVISolution_eq hlsc hnb hconv hu₀ hv0
  rw [he₁ t htpos, he₂ t htpos]
  exact evi_unique hw₁ hw₂ hs₁ hs₂ htpos

end ClosureEVI

section Regularizing

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- `ι(T) = ∫_0^T e^{λt} dt` (AGS (4.3.2); its closed form is `(e^{λT} − 1)/λ` for `λ ≠ 0`). -/
noncomputable def iota (lam T : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, Real.exp (lam * t)

theorem iota_eq (lam T : ℝ) : iota lam T = Real.exp (lam * T) * expWeight lam T := by
  rw [iota, expWeight, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_sub_left (fun x => Real.exp (lam * x))
    (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r _ => ?_
  show Real.exp (lam * (T - r)) = Real.exp (lam * T) * Real.exp (-lam * r)
  rw [← Real.exp_add]; ring_nf

theorem iota_pos (lam : ℝ) {T : ℝ} (hT : 0 < T) : 0 < iota lam T := by
  rw [iota_eq]; exact mul_pos (Real.exp_pos _) (expWeight_pos lam hT)

/-- **AGS (4.3.3)**, the energy bound: an `EVI_λ` solution starting at `u₀` satisfies
`φ(u(T)) ≤ φ_{ι(T)}(u₀)` for `T > 0`. With `IsMM.isEVISolution` and
`exists_isMM_isEVISolution_of_closure` this applies to minimizing movements. -/
theorem energy_le_moreauYosida_iota (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ) {lam : ℝ}
    {u : ℝ → X} (hu : IsEVISolution φ lam u) {u₀ : X} (hx : StartsAt u u₀) {T : ℝ}
    (hT : 0 < T) : φ (u T) ≤ moreauYosidaP φ 2 (iota lam T) u₀ := by
  refine le_iInf fun w => ?_
  by_cases hw : w ∈ dom φ
  · have h := IsEVISolutionOn.energy_le_of_startsAt hnb hlsc hu hx hw hT
    rw [mmFunctionalP_two_eq_coe hnb hw]
    have hfin := hu.mem_dom T hT
    rw [← EReal.coe_toReal hfin.ne (hnb _)]
    refine EReal.coe_le_coe_iff.2 (h.trans_eq ?_)
    have hE := expWeight_pos lam hT
    rw [iota_eq, show -lam * T = -(lam * T) by ring, Real.exp_neg]
    field_simp
  · have htop : φ w = ⊤ := not_lt_top_iff.1 hw
    rw [mmFunctionalP_two, mmFunctional, htop, EReal.top_add_coe]
    exact le_top

/-- The `e^{λt}`-weighted integrated EVI on `[s, t]`, `0 < s`: with `G = ½d²(u(·), V)`,
`e^{λt}G(t) − e^{λs}G(s) ≤ ∫_s^t e^{λr}(φ(V) − φ(u(r))) dr` (the integrating factor of the proof of
AGS (4.3.3)). -/
theorem weighted_evi (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ) {lam : ℝ} {u : ℝ → X}
    (hu : IsEVISolution φ lam u) {V : X} (hV : V ∈ dom φ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.exp (lam * t) * (1 / 2 * dist (u t) V ^ 2) -
        Real.exp (lam * s) * (1 / 2 * dist (u s) V ^ 2) ≤
      ∫ r in s..t, Real.exp (lam * r) * ((φ V).toReal - (φ (u r)).toReal) := by
  have hcs : ContinuousOn u (Icc s t) := hu.continuousOn.mono fun r hr => hs.trans_le hr.1
  have hG : ContinuousOn (fun r => 1 / 2 * dist (u r) V ^ 2) (Icc s t) :=
    continuousOn_const.mul ((continuousOn_dist hcs continuousOn_const).pow 2)
  have hk : IntervalIntegrable (fun r => (φ V).toReal - (φ (u r)).toReal) volume s t :=
    intervalIntegrable_const.sub (hu.intervalIntegrable s t hs hst)
  have hkrc : ∀ x ∈ Ico s t,
      ContinuousWithinAt (fun r => (φ V).toReal - (φ (u r)).toReal) (Ioi x) x := fun x hx =>
    continuousWithinAt_const.sub
      (IsEVISolutionOn.continuousWithinAt_energy hnb hlsc hu (hs.trans_le hx.1))
  have H : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t →
      1 / 2 * dist (u b) V ^ 2 - 1 / 2 * dist (u a) V ^ 2 ≤
        ∫ r in a..b, ((φ V).toReal - (φ (u r)).toReal - lam * (1 / 2 * dist (u r) V ^ 2)) := by
    intro a b hsa hab hbt
    have ha : 0 < a := hs.trans_le hsa
    have he := hu.evi V hV a b ha hab
    unfold EVIInequality at he
    have hca : ContinuousOn u (Icc a b) := hu.continuousOn.mono fun r hr => ha.trans_le hr.1
    have hd : IntervalIntegrable (fun r => dist (u r) V ^ 2) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab.le]; exact (continuousOn_dist hca continuousOn_const).pow 2
    have hg := hu.intervalIntegrable a b ha hab.le
    have e1 : ∫ r in a..b, ((φ (u r)).toReal + lam / 2 * dist (u r) V ^ 2) =
        (∫ r in a..b, (φ (u r)).toReal) + lam / 2 * ∫ r in a..b, dist (u r) V ^ 2 := by
      rw [intervalIntegral.integral_add hg (hd.const_mul _), intervalIntegral.integral_const_mul]
    have e2 : ∫ r in a..b, ((φ V).toReal - (φ (u r)).toReal - lam * (1 / 2 * dist (u r) V ^ 2)) =
        (b - a) * (φ V).toReal - (∫ r in a..b, (φ (u r)).toReal) -
          lam / 2 * ∫ r in a..b, dist (u r) V ^ 2 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hg)
        ((hd.const_mul (1 / 2)).const_mul lam), intervalIntegral.integral_sub intervalIntegrable_const hg,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    rw [e1] at he; rw [e2]; linarith
  have h := exp_mul_sub_le_integral hst hG hk hkrc H (c' := lam)
  simpa only [sub_self, zero_mul, add_zero] using h

/-- **AGS (4.3.3), all three terms**, for an `EVI_λ` solution starting at `u₀` and `T > 0`:
`t ↦ e^{λt}φ(u(t))` is integrable on `(0, T)`,
`ι(T)φ(u(T)) ≤ ∫_0^T e^{λt}φ(u(t)) dt`, and for every `V ∈ D(φ)`,
`∫_0^T e^{λt}φ(u(t)) dt ≤ ι(T)φ(V) + ½d²(u₀, V) − ½e^{λT}d²(u(T), V)`. -/
theorem integral_exp_energy_bounds (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ) {lam : ℝ}
    {u : ℝ → X} (hu : IsEVISolution φ lam u) {u₀ : X} (hx : StartsAt u u₀) {T : ℝ}
    (hT : 0 < T) :
    IntervalIntegrable (fun r => Real.exp (lam * r) * (φ (u r)).toReal) volume 0 T ∧
      iota lam T * (φ (u T)).toReal ≤ ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * (φ (u r)).toReal ∧
      ∀ V ∈ dom φ, ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * (φ (u r)).toReal ≤
        iota lam T * (φ V).toReal + 1 / 2 * dist u₀ V ^ 2 -
          Real.exp (lam * T) * (1 / 2 * dist (u T) V ^ 2) := by
  set g : ℝ → ℝ := fun r => (φ (u r)).toReal with hgdef
  have hexp : Continuous fun r : ℝ => Real.exp (lam * r) := by fun_prop
  have hei : ∀ a b : ℝ, IntervalIntegrable (fun r => Real.exp (lam * r)) volume a b :=
    fun a b => hexp.intervalIntegrable a b
  have heg : ∀ a, 0 < a → a ≤ T →
      IntervalIntegrable (fun r => Real.exp (lam * r) * g r) volume a T := fun a ha haT =>
    (hu.intervalIntegrable a T ha haT).continuousOn_mul hexp.continuousOn
  -- the bound on `[s, T]`
  have hbound : ∀ V ∈ dom φ, ∀ s, 0 < s → s ≤ T →
      ∫ r in s..T, Real.exp (lam * r) * g r ≤
        (∫ r in s..T, Real.exp (lam * r)) * (φ V).toReal +
          Real.exp (lam * s) * (1 / 2 * dist (u s) V ^ 2) -
            Real.exp (lam * T) * (1 / 2 * dist (u T) V ^ 2) := by
    intro V hV s hs hsT
    have h := weighted_evi hnb hlsc hu hV hs hsT
    have e : ∫ r in s..T, Real.exp (lam * r) * ((φ V).toReal - g r) =
        (∫ r in s..T, Real.exp (lam * r)) * (φ V).toReal - ∫ r in s..T, Real.exp (lam * r) * g r := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub ((hei s T).mul_const _) (heg s hs hsT),
        intervalIntegral.integral_mul_const]
    simp only [hgdef] at e
    rw [e] at h
    linarith
  -- integrability near `0`
  have hgT : ∀ r, 0 < r → r ≤ T → g T ≤ g r := fun r hr hrT =>
    IsEVISolutionOn.energy_antitone hnb hlsc hu hr hrT
  set f : ℝ → ℝ := fun r => Real.exp (lam * r) * g r - Real.exp (lam * r) * g T with hfdef
  have hfnn : ∀ r, 0 < r → r ≤ T → 0 ≤ f r := fun r hr hrT => by
    simp only [hfdef, ← mul_sub]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hgT r hr hrT))
  have hfi : ∀ a, 0 < a → a ≤ T → IntervalIntegrable f volume a T := fun a ha haT =>
    (heg a ha haT).sub ((hei a T).mul_const _)
  set a : ℕ → ℝ := fun i => T * (1 / ((i : ℝ) + 1)) with hadef
  have ha0 : ∀ i, 0 < a i := fun i => mul_pos hT (by positivity)
  have haT : ∀ i, a i ≤ T := fun i => by
    have : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    simpa [hadef] using mul_le_mul_of_nonneg_left this hT.le
  have hatend : Tendsto a atTop (𝓝 0) := by
    simpa [hadef] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  have hatend' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hatend, Eventually.of_forall ha0⟩
  have hTd : u T ∈ dom φ := hu.mem_dom T hT
  have hclose : ∀ᶠ i in atTop, dist (u (a i)) u₀ ≤ 1 :=
    (hx.comp hatend').eventually (Metric.closedBall_mem_nhds u₀ one_pos)
  have hfint : IntegrableOn f (Ioc 0 T) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded
      (I := Real.exp (|lam| * T) * (1 / 2 * (1 + dist u₀ (u T)) ^ 2)) (a := a) (b := fun _ => T)
      (fun i => (hfi (a i) (ha0 i) (haT i)).1) hatend tendsto_const_nhds ?_
    filter_upwards [hclose] with i hi
    have e1 : ∫ x in Ioc (a i) T, ‖f x‖ = ∫ x in (a i)..T, f x := by
      rw [intervalIntegral.integral_of_le (haT i)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      exact Real.norm_of_nonneg (hfnn x ((ha0 i).trans hx.1) hx.2)
    have e2 : ∫ x in (a i)..T, f x = (∫ x in (a i)..T, Real.exp (lam * x) * g x) -
        (∫ x in (a i)..T, Real.exp (lam * x)) * g T := by
      rw [intervalIntegral.integral_sub (heg _ (ha0 i) (haT i)) ((hei _ _).mul_const _),
        intervalIntegral.integral_mul_const]
    have hb := hbound (u T) hTd (a i) (ha0 i) (haT i)
    have hgTT : (φ (u T)).toReal = g T := rfl
    rw [hgTT, dist_self] at hb
    have hexpa : Real.exp (lam * a i) ≤ Real.exp (|lam| * T) := by
      apply Real.exp_le_exp.2
      calc lam * a i ≤ |lam| * a i := mul_le_mul_of_nonneg_right (le_abs_self _) (ha0 i).le
        _ ≤ |lam| * T := mul_le_mul_of_nonneg_left (haT i) (abs_nonneg _)
    have hd : dist (u (a i)) (u T) ^ 2 ≤ (1 + dist u₀ (u T)) ^ 2 := by
      have h1 := dist_triangle (u (a i)) u₀ (u T)
      exact pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have hprod : Real.exp (lam * a i) * (1 / 2 * dist (u (a i)) (u T) ^ 2) ≤
        Real.exp (|lam| * T) * (1 / 2 * (1 + dist u₀ (u T)) ^ 2) :=
      mul_le_mul hexpa (by linarith) (by positivity) (Real.exp_pos _).le
    rw [e1, e2]
    nlinarith
  have hfII : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hfint
  have hint : IntervalIntegrable (fun r => Real.exp (lam * r) * g r) volume 0 T := by
    refine (hfII.add ((hei 0 T).mul_const (g T))).congr ?_
    exact fun r _ => by simp only [hfdef]; ring
  refine ⟨hint, ?_, ?_⟩
  · -- the lower bound
    have hf0 : 0 ≤ ∫ r in (0 : ℝ)..T, f r := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_nonneg measurableSet_Ioc fun r hr => hfnn r hr.1 hr.2
    have e : ∫ r in (0 : ℝ)..T, f r = (∫ r in (0 : ℝ)..T, Real.exp (lam * r) * g r) -
        iota lam T * g T := by
      rw [intervalIntegral.integral_sub hint ((hei 0 T).mul_const _),
        intervalIntegral.integral_mul_const, iota]
    show iota lam T * g T ≤ _
    linarith
  · -- the upper bound: let `s ↓ 0`
    intro V hV
    have hIcc : ∀ {h : ℝ → ℝ}, IntervalIntegrable h volume 0 T →
        Tendsto (fun s => ∫ r in s..T, h r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..T, h r)) := by
      intro h hh
      have hc := intervalIntegral.continuousOn_primitive_interval_left
        ((intervalIntegrable_iff' enorm_ne_top).1 hh)
      have hcw := hc 0 (by rw [uIcc_of_le hT.le]; exact left_mem_Icc.2 hT.le)
      rw [uIcc_of_le hT.le] at hcw
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hT]
        exact nhdsWithin_mono _ Ioo_subset_Icc_self
      exact hcw.tendsto.mono_left hle
    have hL := hIcc hint
    have hR : Tendsto (fun s => (∫ r in s..T, Real.exp (lam * r)) * (φ V).toReal +
          Real.exp (lam * s) * (1 / 2 * dist (u s) V ^ 2) -
            Real.exp (lam * T) * (1 / 2 * dist (u T) V ^ 2)) (𝓝[>] 0)
        (𝓝 (iota lam T * (φ V).toReal + 1 / 2 * dist u₀ V ^ 2 -
          Real.exp (lam * T) * (1 / 2 * dist (u T) V ^ 2))) := by
      have h1 := (hIcc (hei 0 T)).mul_const (φ V).toReal
      have h2 : Tendsto (fun s => Real.exp (lam * s)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have := (hexp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      have h3 := h2.mul (((hx.dist (tendsto_const_nhds (x := V))).pow 2).const_mul (1 / 2))
      rw [one_mul] at h3
      exact ((h1.add h3).sub tendsto_const_nhds)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    exact hbound V hV s hs.1 hs.2.le

/-- **AGS (4.3.3)**: for an `EVI_λ` solution starting at `u₀` and `T > 0`,
`φ(u(T)) ≤ ι(T)⁻¹ ∫_0^T φ(u(t)) e^{λt} dt ≤ φ_{ι(T)}(u₀)`. -/
theorem energy_le_average_le_moreauYosida (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    {lam : ℝ} {u : ℝ → X} (hu : IsEVISolution φ lam u) {u₀ : X} (hx : StartsAt u u₀) {T : ℝ}
    (hT : 0 < T) :
    (φ (u T)).toReal ≤
        (iota lam T)⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * (φ (u r)).toReal ∧
      ((((iota lam T)⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (lam * r) * (φ (u r)).toReal : ℝ)) : EReal) ≤
        moreauYosidaP φ 2 (iota lam T) u₀ := by
  obtain ⟨-, hlow, hup⟩ := integral_exp_energy_bounds hnb hlsc hu hx hT
  have hι := iota_pos lam hT
  refine ⟨by rw [le_inv_mul_iff₀ hι]; exact hlow, le_iInf fun w => ?_⟩
  by_cases hw : w ∈ dom φ
  · rw [mmFunctionalP_two_eq_coe hnb hw]
    refine EReal.coe_le_coe_iff.2 ?_
    have h := hup w hw
    have hnn : 0 ≤ Real.exp (lam * T) * (1 / 2 * dist (u T) w ^ 2) := by positivity
    rw [inv_mul_le_iff₀ hι]
    have e : iota lam T * ((φ w).toReal + dist u₀ w ^ 2 / (2 * iota lam T)) =
        iota lam T * (φ w).toReal + 1 / 2 * dist u₀ w ^ 2 := by
      field_simp
    rw [e]; linarith
  · have htop : φ w = ⊤ := not_lt_top_iff.1 hw
    rw [mmFunctionalP_two, mmFunctional, htop, EReal.top_add_coe]
    exact le_top

end Regularizing

end GradientFlows
