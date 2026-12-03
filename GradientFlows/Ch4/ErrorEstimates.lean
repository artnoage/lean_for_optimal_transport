module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Convergence
public import GradientFlows.Ch4.ResidualBounds
public import GradientFlows.Ch4.OptimalBounds

/-!
# AGS Section 4.4 & Theorems 4.0.7, 4.0.9, 4.0.10: optimal a priori error estimates

Formalises the optimal error bounds between a discrete solution `U` on a partition `P` and the
unique minimizing movement `u ∈ MM(Φ; u₀)` from `u₀ ∈ D(φ)`:

* **Section 1 (Extended Corollary 4.2.3 & (4.4.12)):** comparison between a discrete solution and
  `u ∈ MM(Φ; u₀)` for arbitrary `λ ∈ ℝ`, `μ ≤ λ`, and arbitrary time `T ≥ 0` in terms of the
  interpolated squared distance `d²_τ(T; u(T)) = P.affineInterp (fun k => dist (U k) (u T) ^ 2) T`,
  which equals `dist (U N) (u (P.t N)) ^ 2` at every partition node `T = P.t N`.
* **Section 2 (`AGS-4.4.3`, `AGS-4.0.7`, `AGS-4.0.4(v)`):** optimal error estimates for `λ ≥ 0`
  (Theorem 4.0.7, (4.0.19)–(4.0.24); Theorem 4.0.4(v), (4.0.15); Corollary 4.4.3).
* **Section 3 (`AGS-4.0.9`):** optimal error estimates for `λ < 0` (Theorem 4.0.9, (4.0.26)–(4.0.27)).
* **Section 4 (`AGS-4.0.10`):** optimal error estimates for `λ > 0` (Theorem 4.0.10, (4.0.28)–(4.0.29)).
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2 MeasureTheory intervalIntegral

variable {X : Type*} [MetricSpace X]

/-! ### Section 1: Extended comparison with minimizing movements (Corollary 4.2.3 & (4.4.12)) -/

section DiscreteVsMM

variable {φ : X → EReal}

/-- Passing to the limit in `bilinearDistSq P Q U V T T` as the second family converges to `u T`
with vanishing step size yields `P.affineInterp (fun k => dist (U k) (u T) ^ 2) T`. -/
private theorem tendsto_bilinearDistSq_diag_of_tendsto (P : Partition) (U : ℕ → X)
    {Qs : ℕ → Partition} {Vs : ℕ → ℕ → X} {x : X} {T : ℝ} (hT : 0 ≤ T)
    (hlim : Tendsto (fun k => (Qs k).interp (Vs k) T) atTop (𝓝 x))
    (hstep : Tendsto (fun k => dist ((Qs k).interp (Vs k) T) ((Qs k).delayed (Vs k) T))
      atTop (𝓝 0)) :
    Tendsto (fun k => bilinearDistSq P (Qs k) U (Vs k) T T) atTop
      (𝓝 (P.affineInterp (fun n => dist (U n) x ^ 2) T)) := by
  let f : X → ℝ := fun y => P.affineInterp (fun n => dist (U n) y ^ 2) T
  have hf_cont : Continuous f := by
    unfold f Partition.affineInterp
    split_ifs
    · fun_prop
    · fun_prop
  have hlim_del : Tendsto (fun k => (Qs k).delayed (Vs k) T) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    filter_upwards [hlim (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 hstep (ε / 2) (half_pos hε)] with k hk1 hk2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk2
    calc dist ((Qs k).delayed (Vs k) T) x
        ≤ dist ((Qs k).delayed (Vs k) T) ((Qs k).interp (Vs k) T) +
            dist ((Qs k).interp (Vs k) T) x := dist_triangle _ _ _
      _ = dist ((Qs k).interp (Vs k) T) ((Qs k).delayed (Vs k) T) +
            dist ((Qs k).interp (Vs k) T) x := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hk2 hk1
      _ = ε := add_halves ε
  have hf_interp : Tendsto (fun k => f ((Qs k).interp (Vs k) T)) atTop (𝓝 (f x)) :=
    (hf_cont.tendsto x).comp hlim
  have hf_del : Tendsto (fun k => f ((Qs k).delayed (Vs k) T)) atTop (𝓝 (f x)) :=
    (hf_cont.tendsto x).comp hlim_del
  rw [Metric.tendsto_nhds] at hf_interp hf_del ⊢
  intro ε hε
  filter_upwards [hf_interp ε hε, hf_del ε hε] with k hk1 hk2
  have hbi : bilinearDistSq P (Qs k) U (Vs k) T T =
      (1 - (Qs k).ell T) * f ((Qs k).delayed (Vs k) T) +
        (Qs k).ell T * f ((Qs k).interp (Vs k) T) := by
    unfold bilinearDistSq f
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have h0 : (Qs k).index 0 = 0 := (Qs k).index_eq_zero_iff.2 le_rfl
      simp [Partition.affineInterp, Partition.ell, Partition.interp, Partition.delayed, h0]
    · obtain ⟨m, -, htQ⟩ := (Qs k).exists_cell hTpos ((Qs k).le_t_index T)
      have hidx : (Qs k).index T = m + 1 := (Qs k).index_of_mem_Ioc htQ
      rw [(Qs k).interp_of_mem_Ioc (Vs k) htQ, (Qs k).delayed_of_mem_Ioc (Vs k) htQ]
      simp [Partition.affineInterp, hidx]
  rw [Real.dist_eq] at hk1 hk2
  rw [hbi, Real.dist_eq]
  have hℓ := (Qs k).ell_mem_Icc_all T
  have hdiff : (1 - (Qs k).ell T) * f ((Qs k).delayed (Vs k) T) +
      (Qs k).ell T * f ((Qs k).interp (Vs k) T) - f x =
      (1 - (Qs k).ell T) * (f ((Qs k).delayed (Vs k) T) - f x) +
      (Qs k).ell T * (f ((Qs k).interp (Vs k) T) - f x) := by ring
  rw [hdiff]
  have h1 : |(1 - (Qs k).ell T) * (f ((Qs k).delayed (Vs k) T) - f x)| ≤
      (1 - (Qs k).ell T) * |f ((Qs k).delayed (Vs k) T) - f x| := by
    rw [abs_mul, abs_of_nonneg (by linarith [hℓ.2])]
  have h2 : |(Qs k).ell T * (f ((Qs k).interp (Vs k) T) - f x)| ≤
      (Qs k).ell T * |f ((Qs k).interp (Vs k) T) - f x| := by
    rw [abs_mul, abs_of_nonneg hℓ.1]
  have h3 : (1 - (Qs k).ell T) * |f ((Qs k).delayed (Vs k) T) - f x| +
      (Qs k).ell T * |f ((Qs k).interp (Vs k) T) - f x| < ε := by
    have ha := mul_le_mul_of_nonneg_left hk2.le (by linarith [hℓ.2] : 0 ≤ 1 - (Qs k).ell T)
    rcases eq_or_lt_of_le hℓ.1 with h0 | hpos
    · rw [← h0]; linarith
    · have hb' := mul_lt_mul_of_pos_left hk1 hpos; linarith
  exact (abs_add_le _ _).trans_lt ((add_le_add h1 h2).trans_lt h3)

/-- Step-penalty bound for the unweighted `(1 - ℓ_Q) d²(Q.interp V, Q.delayed V)` integral. -/
private theorem integral_one_sub_ell_dist_sq_le_mesh_sq_drop (hnb : NeverBot φ)
    {Q : Partition} {V : ℕ → X} (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ)
    {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ Q.t N) :
    ∫ t in (0 : ℝ)..T, (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 ≤
      Q.mesh ^ 2 * ((φ (V 0)).toReal - (φ (V N)).toReal) := by
  have hint_all : ∀ k, IntervalIntegrable
      (fun t => (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)
      volume (Q.t k) (Q.t (k + 1)) := fun k => by
    have hi := intervalIntegrable_one_sub_ell_mul_dist_sq Q V (Q.t_nonneg (k + 1))
    refine hi.mono_set ?_
    rw [uIcc_of_le (Q.t_strictMono (Nat.lt_succ_self k)).le, uIcc_of_le (Q.t_nonneg (k + 1))]
    exact Icc_subset_Icc (Q.t_nonneg k) le_rfl
  have h0N := intervalIntegrable_one_sub_ell_mul_dist_sq Q V (Q.t_nonneg N)
  have h1 : ∫ t in (0 : ℝ)..T, (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 ≤
      ∑ k ∈ Finset.range N, ∫ t in Q.t k..Q.t (k + 1),
        (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 := by
    calc _ ≤ ∫ t in (0 : ℝ)..Q.t N, (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 :=
          intervalIntegral.integral_mono_interval le_rfl hT hTN
            (ae_of_all _ fun t => mul_nonneg (by linarith [(Q.ell_mem_Icc_all t).2]) (sq_nonneg _))
            h0N
      _ = _ := by
          rw [← Q.t_zero]
          exact (intervalIntegral.sum_integral_adjacent_intervals fun k _ => hint_all k).symm
  have hcell : ∀ k, ∫ t in Q.t k..Q.t (k + 1),
        (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 ≤
      Q.mesh ^ 2 * ((φ (V k)).toReal - (φ (V (k + 1))).toReal) := fun k => by
    have hab : Q.t k ≤ Q.t (k + 1) := (Q.t_strictMono (Nat.lt_succ_self k)).le
    have hτ := Q.step_pos k
    have hcongr : ∫ t in Q.t k..Q.t (k + 1),
          (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2 =
        ∫ t in Q.t k..Q.t (k + 1), (1 - Q.ell t) * dist (V (k + 1)) (V k) ^ 2 :=
      intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => by
        have hm : t ∈ Ioc (Q.t k) (Q.t (k + 1)) := ⟨ht.1, ht.2.le⟩
        rw [Q.interp_of_mem_Ioc V hm, Q.delayed_of_mem_Ioc V hm]
    rw [hcongr, intervalIntegral.integral_mul_const]
    have hm := Q.integral_one_sub_ell_pow k 1
    norm_num only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two] at hm
    rw [hm, dist_comm]
    have hpen := toReal_add_le_of_mem_resolvent hnb hτ (hV k)
      (hV.mem_dom hnb hV0 (k + 1)) (hV.mem_dom hnb hV0 k)
    norm_num [coeffP, Real.rpow_natCast] at hpen
    rw [Real.rpow_neg_one] at hpen
    have hd_le : dist (V k) (V (k + 1)) ^ 2 ≤
        2 * Q.step k * ((φ (V k)).toReal - (φ (V (k + 1))).toReal) := by
      have h1' : dist (V k) (V (k + 1)) ^ 2 / (2 * Q.step k) ≤
          (φ (V k)).toReal - (φ (V (k + 1))).toReal := by
        simp only [div_eq_mul_inv, mul_inv_rev] at hpen ⊢; linarith
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Q.step k)).1 h1' |>.trans_eq (by ring)
    have hdrop_nn : 0 ≤ (φ (V k)).toReal - (φ (V (k + 1))).toReal := by
      have : 0 ≤ dist (V k) (V (k + 1)) ^ 2 := sq_nonneg _
      nlinarith
    calc Q.step k / 2 * dist (V k) (V (k + 1)) ^ 2
        ≤ Q.step k / 2 * (2 * Q.step k * ((φ (V k)).toReal - (φ (V (k + 1))).toReal)) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = Q.step k ^ 2 * ((φ (V k)).toReal - (φ (V (k + 1))).toReal) := by ring
      _ ≤ Q.mesh ^ 2 * ((φ (V k)).toReal - (φ (V (k + 1))).toReal) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le (Q.step_le_mesh k) 2) hdrop_nn
  calc _ ≤ ∑ k ∈ Finset.range N, Q.mesh ^ 2 * ((φ (V k)).toReal - (φ (V (k + 1))).toReal) :=
        h1.trans (Finset.sum_le_sum fun k _ => hcell k)
    _ = Q.mesh ^ 2 * ((φ (V 0)).toReal - (φ (V N)).toReal) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub']

/-- **Extended AGS Corollary 4.2.3, (4.2.10)**, for `λ = 0` and arbitrary `T ≥ 0`:
`d²_τ(T; u(T)) ≤ d²(U⁰, u₀) + ∫_0^T R_τ`. At every node `T = P.t N`, the left-hand side equals
`dist (U N) (u (P.t N)) ^ 2`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_of_isMM [CompleteSpace X]
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ 0) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      dist (U 0) u₀ ^ 2 + ∫ t in (0 : ℝ)..T, residual P φ U t := by
  set C := dist (U 0) u₀ ^ 2 + ∫ t in (0 : ℝ)..T, residual P φ U t
  obtain ⟨Vs, K, hK, hlim, hgood⟩ := exists_family_tendsto hlsc hnb le_rfl hconv hu₀ hu hu0 hT
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  have hstep : Tendsto
      (fun k => dist ((uniformSeq k).interp (Vs k) T) ((uniformSeq k).delayed (Vs k) T))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => Real.sqrt (2 * (uniformSeq k).mesh * K)) atTop (𝓝 0) := by
      simpa using ((hPs.const_mul 2).mul_const K).sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, -, hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have h0' : Q.index 0 = 0 := Q.index_eq_zero_iff.2 le_rfl
      simp [Partition.interp, Partition.delayed, h0']
    · obtain ⟨mm, -, htQ⟩ := Q.exists_cell hTpos (Q.le_t_index T)
      rw [Q.interp_of_mem_Ioc V htQ, Q.delayed_of_mem_Ioc V htQ, dist_comm]
      exact hV.dist_step_le_of_drop hnb (by rw [hV0]; exact hu₀) htQ hdQ
  have hlhs := tendsto_bilinearDistSq_diag_of_tendsto P U hT hlim hstep
  have hrhs : Tendsto (fun k => C + (uniformSeq k).mesh * K) atTop (𝓝 C) := by
    simpa using (hPs.mul_const K).const_add C
  have hbound : ∀ᶠ k in atTop,
      bilinearDistSq P (uniformSeq k) U (Vs k) T T ≤ C + (uniformSeq k).mesh * K := by
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, -, hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    have hV0d : V 0 ∈ dom φ := by rw [hV0]; exact hu₀
    have hbil := IsDiscreteSolution.bilinearDistSq_diag_le_zero hlsc hnb hconv hU hU0 hV hV0d hT
    rw [intervalIntegral.integral_add (intervalIntegrable_residual P φ U hT)
      (intervalIntegrable_residual Q φ V hT), hV0] at hbil
    have hRQ := hV.integral_residual_le_mesh hnb hV0d hT (Q.le_t_index T)
    have hRQ' := mul_le_mul_of_nonneg_left hdQ Q.mesh_pos.le
    simp only [C]; linarith
  exact le_of_tendsto_of_tendsto hlhs hrhs hbound

/-- **Extended AGS Corollary 4.2.3 (4.2.11) & (4.4.12)**, for arbitrary `λ ∈ ℝ`, `μ ≤ λ`, and
arbitrary `T ≥ 0`:
`e^{μT} √(d²_τ(T; u(T))) ≤ √(d²(U⁰, u₀) + R_τ(T) + ∫_0^T e^{2μt} λ⁻ 𝒟_τ² + ∫_0^T e^{2μt} λ⁺ (1 - ℓ_τ) d²(Ū_τ, U̲_τ)) + 2 ∫_0^T |λ| e^{μt} 𝒟_τ`. -/
theorem IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM [CompleteSpace X]
    {lam mu : ℝ} (hmu : mu ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀)
    {P : Partition} (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (mu * T) * Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U mu T +
        (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
        ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist P U t := by
  set lam' := min lam 0
  have hlam'_le : lam' ≤ 0 := min_le_right lam 0
  have hconv' : HasConvexMMFunctionalAllBases φ lam' := hconv.mono (min_le_left lam 0)
  obtain ⟨Vs, K, hK, hlim, hgood⟩ := exists_family_tendsto hlsc hnb hlam'_le hconv' hu₀ hu hu0 hT
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  have hstep : Tendsto
      (fun k => dist ((uniformSeq k).interp (Vs k) T) ((uniformSeq k).delayed (Vs k) T))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => Real.sqrt (2 * (uniformSeq k).mesh * K)) atTop (𝓝 0) := by
      simpa using ((hPs.const_mul 2).mul_const K).sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, -, hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have h0' : Q.index 0 = 0 := Q.index_eq_zero_iff.2 le_rfl
      simp [Partition.interp, Partition.delayed, h0']
    · obtain ⟨mm, -, htQ⟩ := Q.exists_cell hTpos (Q.le_t_index T)
      rw [Q.interp_of_mem_Ioc V htQ, Q.delayed_of_mem_Ioc V htQ, dist_comm]
      exact hV.dist_step_le_of_drop hnb (by rw [hV0]; exact hu₀) htQ hdQ
  have hlhs : Tendsto (fun k => Real.exp (mu * T) *
        Real.sqrt (bilinearDistSq P (uniformSeq k) U (Vs k) T T)) atTop
      (𝓝 (Real.exp (mu * T) * Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T))) :=
    (tendsto_bilinearDistSq_diag_of_tendsto P U hT hlim hstep).sqrt.const_mul _
  set A := dist (U 0) u₀ ^ 2 + residualSup P φ U mu T +
    (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
    ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
      ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
  set B := ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist P U t
  set E2 := Real.exp (2 * |mu| * T)
  set E1 := Real.exp (|mu| * T)
  set G : ℝ → ℝ := fun h =>
    Real.sqrt (A + E2 * (h * K + max (-lam) 0 * (2 / 3 * h ^ 2 * K) + max lam 0 * (h ^ 2 * K))) +
    2 * (B + |lam| * E1 * h * Real.sqrt (2 / 3 * T * K))
  have hG : Tendsto (fun k => G (uniformSeq k).mesh) atTop (𝓝 (Real.sqrt A + 2 * B)) := by
    have h1 : Tendsto (fun k => (uniformSeq k).mesh * K +
        max (-lam) 0 * (2 / 3 * (uniformSeq k).mesh ^ 2 * K) +
        max lam 0 * ((uniformSeq k).mesh ^ 2 * K)) atTop (𝓝 0) := by
      have ha : Tendsto (fun k => (uniformSeq k).mesh * K) atTop (𝓝 0) := by
        simpa using hPs.mul_const K
      have hb : Tendsto (fun k => max (-lam) 0 * (2 / 3 * (uniformSeq k).mesh ^ 2 * K))
          atTop (𝓝 0) := by
        simpa using (((hPs.pow 2).const_mul (2 / 3)).mul_const K).const_mul (max (-lam) 0)
      have hc : Tendsto (fun k => max lam 0 * ((uniformSeq k).mesh ^ 2 * K)) atTop (𝓝 0) := by
        simpa using ((hPs.pow 2).mul_const K).const_mul (max lam 0)
      simpa using (ha.add hb).add hc
    have h2 : Tendsto (fun k => |lam| * E1 * (uniformSeq k).mesh * Real.sqrt (2 / 3 * T * K))
        atTop (𝓝 0) := by
      simpa using (hPs.const_mul (|lam| * E1)).mul_const (Real.sqrt (2 / 3 * T * K))
    have hA' := ((h1.const_mul E2).const_add A).sqrt
    have hB' := (h2.const_add B).const_mul 2
    simpa [G] using hA'.add hB'
  have hbound : ∀ᶠ k in atTop,
      Real.exp (mu * T) * Real.sqrt (bilinearDistSq P (uniformSeq k) U (Vs k) T T) ≤
        G (uniformSeq k).mesh := by
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, hQa', hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    have hV0d : V 0 ∈ dom φ := by rw [hV0]; exact hu₀
    have hQa : ∀ m, 0 < 1 + lam * Q.step m := fun m => by
      have hm := hQa' m
      have : lam' ≤ lam := min_le_left lam 0
      nlinarith [Q.step_pos m]
    have hcomp := IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_le hmu hlsc hnb hconv
      hP hQa hU hU0 hV hV0d hT
    -- Split the integrals in `hcomp`
    have hiP_neg := (intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * mu) hT).const_mul
      (max (-lam) 0)
    have hiQ_neg := (intervalIntegrable_exp_mul_interpStepDist_sq Q V (2 * mu) hT).const_mul
      (max (-lam) 0)
    have hiP_pos := (intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq P U (2 * mu) hT).const_mul
      (max lam 0)
    have hiQ_pos := (intervalIntegrable_exp_mul_one_sub_ell_mul_dist_sq Q V (2 * mu) hT).const_mul
      (max lam 0)
    have hiP1 := (intervalIntegrable_exp_mul_interpStepDist P U mu hT).const_mul |lam|
    have hiQ1 := (intervalIntegrable_exp_mul_interpStepDist Q V mu hT).const_mul |lam|
    have hsplit_q : ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) *
          (max (-lam) 0 * (interpStepDist P U t ^ 2 + interpStepDist Q V t ^ 2) +
           max lam 0 * ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2 +
             (1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) =
        (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
        (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist Q V t ^ 2) +
        ((∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
          ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) := by
      have e1 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) =
          ∫ t in (0 : ℝ)..T, max (-lam) 0 * (Real.exp (2 * mu * t) * interpStepDist P U t ^ 2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      have e2 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist Q V t ^ 2) =
          ∫ t in (0 : ℝ)..T, max (-lam) 0 * (Real.exp (2 * mu * t) * interpStepDist Q V t ^ 2) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      have e3 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) =
          ∫ t in (0 : ℝ)..T, max lam 0 * (Real.exp (2 * mu * t) *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      have e4 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) =
          ∫ t in (0 : ℝ)..T, max lam 0 * (Real.exp (2 * mu * t) *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) :=
        intervalIntegral.integral_congr fun _ _ => by ring
      rw [e1, e2, e3, e4, ← intervalIntegral.integral_add hiP_neg hiQ_neg,
        ← intervalIntegral.integral_add hiP_pos hiQ_pos,
        ← intervalIntegral.integral_add (hiP_neg.add hiQ_neg) (hiP_pos.add hiQ_pos)]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hsplit_b : ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) *
          (interpStepDist P U t + interpStepDist Q V t) =
        B + ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist Q V t := by
      have e1 : B = ∫ t in (0 : ℝ)..T, |lam| * (Real.exp (mu * t) * interpStepDist P U t) :=
        intervalIntegral.integral_congr fun t _ => by ring
      have e2 : (∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist Q V t) =
          ∫ t in (0 : ℝ)..T, |lam| * (Real.exp (mu * t) * interpStepDist Q V t) :=
        intervalIntegral.integral_congr fun t _ => by ring
      rw [e1, e2, ← intervalIntegral.integral_add hiP1 hiQ1]
      refine intervalIntegral.integral_congr fun t _ => ?_; ring
    rw [hsplit_q, hsplit_b, hV0] at hcomp
    -- Bound the four Q-terms uniformly using `E2`, `E1`, `Q.mesh`, and `hdQ`.
    have hE2_le : ∀ t ∈ Icc 0 T, Real.exp (2 * mu * t) ≤ E2 := fun t ht =>
      Real.exp_le_exp.2 (by
        have h1 : mu * t ≤ |mu| * t := mul_le_mul_of_nonneg_right (le_abs_self mu) ht.1
        have h2 : |mu| * t ≤ |mu| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg mu)
        linarith)
    have hE1_le : ∀ t ∈ Icc 0 T, Real.exp (mu * t) ≤ E1 := fun t ht =>
      Real.exp_le_exp.2 (by
        have h1 : mu * t ≤ |mu| * t := mul_le_mul_of_nonneg_right (le_abs_self mu) ht.1
        have h2 : |mu| * t ≤ |mu| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg mu)
        linarith)
    -- 1. `residualSup Q φ V mu T ≤ E2 * (Q.mesh * K)`
    have hRQ_sup : residualSup Q φ V mu T ≤ E2 * (Q.mesh * K) := by
      have hpos_int : IntervalIntegrable (fun r => max (residual Q φ V r) 0) volume 0 T := by
        have hi := intervalIntegrable_residual Q φ V hT
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi ⊢
        exact hi.sup integrableOn_zero
      have hRQ_0 := (hV.residual_integral_bounds hnb hV0d (lam := 0) le_rfl
        (fun _ => by norm_num) hT (Q.le_t_index T)).1
      simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, abs_zero, add_zero] at hRQ_0
      calc residualSup Q φ V mu T
          ≤ ∫ r in (0 : ℝ)..T, Real.exp (2 * mu * r) * max (residual Q φ V r) 0 :=
            residualSup_le_integral_posPart Q φ V mu hT
        _ ≤ ∫ r in (0 : ℝ)..T, E2 * max (residual Q φ V r) 0 :=
            intervalIntegral.integral_mono_on hT
              (hpos_int.continuousOn_mul (by fun_prop)) (hpos_int.const_mul E2) fun r hr =>
              mul_le_mul_of_nonneg_right (hE2_le r hr) (le_max_right _ _)
        _ = E2 * ∫ r in (0 : ℝ)..T, max (residual Q φ V r) 0 :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ E2 * (Q.mesh * ((φ (V 0)).toReal - (φ (V (Q.index T))).toReal)) :=
            mul_le_mul_of_nonneg_left hRQ_0 (Real.exp_pos _).le
        _ ≤ E2 * (Q.mesh * K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdQ Q.mesh_pos.le)
              (Real.exp_pos _).le
    -- 2. Unweighted squared defect bound: `∫_0^T 𝒟_Q² ≤ 2/3 * Q.mesh² * K`
    have hQmesh_pos : 0 < Q.mesh := Q.mesh_pos
    have hD2_unw : ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 ≤ 2 / 3 * Q.mesh ^ 2 * K := by
      have hres := (hV.residual_integral_bounds hnb hV0d (lam := -1 / (2 * Q.mesh))
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        (fun m => by
          have hm := Q.step_le_mesh m
          have h1 : Q.step m / (2 * Q.mesh) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          have heq : -1 / (2 * Q.mesh) * Q.step m = -(Q.step m / (2 * Q.mesh)) := by ring
          linarith) hT (Q.le_t_index T)).2.2
      have hneg_abs : |-1 / (2 * Q.mesh)| = 1 / (2 * Q.mesh) := by
        rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))]
        ring
      rw [hneg_abs, intervalIntegral.integral_const_mul] at hres
      have h1 : ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 ≤
          2 / 3 * Q.mesh ^ 2 * ((φ (V 0)).toReal - (φ (V (Q.index T))).toReal) := by
        have hmul := mul_le_mul_of_nonneg_left hres (by positivity : 0 ≤ 2 * (2 * Q.mesh))
        have hl : 2 * (2 * Q.mesh) * (1 / 2 * (1 / (2 * Q.mesh) *
            ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2)) =
            ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 := by
          field_simp [hQmesh_pos.ne']
        have hr : 2 * (2 * Q.mesh) * (1 / (2 * Q.mesh) * Q.mesh ^ 2 / 3 *
            ((φ (V 0)).toReal - (φ (V (Q.index T))).toReal)) =
            2 / 3 * Q.mesh ^ 2 * ((φ (V 0)).toReal - (φ (V (Q.index T))).toReal) := by
          field_simp [hQmesh_pos.ne']
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hdQ (by positivity))
    -- 2b. Weighted negative-λ squared defect
    have hQ_neg : ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 *
          interpStepDist Q V t ^ 2 ≤ E2 * (max (-lam) 0 * (2 / 3 * Q.mesh ^ 2 * K)) := by
      have hiD2 := intervalIntegrable_interpStepDist_sq Q V hT
      have h1 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 *
            interpStepDist Q V t ^ 2) ≤
          ∫ t in (0 : ℝ)..T, (E2 * max (-lam) 0) * interpStepDist Q V t ^ 2 := by
        refine intervalIntegral.integral_mono_on hT
          (hiQ_neg.congr fun t _ => by ring) (hiD2.const_mul _) fun t ht => ?_
        have hnn : 0 ≤ max (-lam) 0 * interpStepDist Q V t ^ 2 :=
          mul_nonneg (le_max_right _ _) (sq_nonneg _)
        have := mul_le_mul_of_nonneg_right (hE2_le t ht) hnn
        linarith
      rw [intervalIntegral.integral_const_mul] at h1
      calc _ ≤ E2 * max (-lam) 0 * (2 / 3 * Q.mesh ^ 2 * K) :=
            h1.trans (mul_le_mul_of_nonneg_left hD2_unw
              (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)))
        _ = E2 * (max (-lam) 0 * (2 / 3 * Q.mesh ^ 2 * K)) := by ring
    -- 3. Weighted positive-λ quadratic defect
    have hQ_pos : ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
          ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) ≤
        E2 * (max lam 0 * (Q.mesh ^ 2 * K)) := by
      have hi1 := intervalIntegrable_one_sub_ell_mul_dist_sq Q V hT
      have h1 : (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)) ≤
          ∫ t in (0 : ℝ)..T, (E2 * max lam 0) *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) := by
        refine intervalIntegral.integral_mono_on hT
          (hiQ_pos.congr fun t _ => by ring) (hi1.const_mul _) fun t ht => ?_
        have hnn : 0 ≤ max lam 0 * ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2) :=
          mul_nonneg (le_max_right _ _)
            (mul_nonneg (by linarith [(Q.ell_mem_Icc_all t).2]) (sq_nonneg _))
        have := mul_le_mul_of_nonneg_right (hE2_le t ht) hnn
        linarith
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 := (integral_one_sub_ell_dist_sq_le_mesh_sq_drop hnb hV hV0d hT (Q.le_t_index T)).trans
        (mul_le_mul_of_nonneg_left hdQ (sq_nonneg _))
      calc _ ≤ E2 * max lam 0 * (Q.mesh ^ 2 * K) :=
            h1.trans (mul_le_mul_of_nonneg_left h2
              (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)))
        _ = E2 * (max lam 0 * (Q.mesh ^ 2 * K)) := by ring
    -- 4. Weighted first-moment defect by Cauchy–Schwarz: `(∫_0^T 𝒟_Q)² ≤ T * ∫_0^T 𝒟_Q²`
    have hQ_lin : ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist Q V t ≤
        |lam| * E1 * Q.mesh * Real.sqrt (2 / 3 * T * K) := by
      have hiD1 := intervalIntegrable_interpStepDist Q V hT
      have hiD2 := intervalIntegrable_interpStepDist_sq Q V hT
      have h1 : (∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist Q V t) ≤
          (|lam| * E1) * ∫ t in (0 : ℝ)..T, interpStepDist Q V t := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hT
          (hiQ1.congr fun t _ => by ring) (hiD1.const_mul _) fun t ht => ?_
        have := mul_le_mul_of_nonneg_left (hE1_le t ht) (abs_nonneg lam)
        have := mul_le_mul_of_nonneg_right this (interpStepDist_nonneg Q V t)
        linarith
      have hcs : (∫ t in (0 : ℝ)..T, interpStepDist Q V t) ^ 2 ≤
          T * ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 := by
        have hquad : ∀ c : ℝ, 2 * c * (∫ t in (0 : ℝ)..T, interpStepDist Q V t) ≤
            c ^ 2 * T + ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 := fun c => by
          have hcT : c ^ 2 * T = ∫ _ in (0 : ℝ)..T, c ^ 2 := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
          rw [hcT, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add intervalIntegrable_const hiD2]
          exact intervalIntegral.integral_mono hT (hiD1.const_mul _)
            (intervalIntegrable_const.add hiD2) fun t => by
              nlinarith [sq_nonneg (c - interpStepDist Q V t)]
        have hdisc := discrim_le_zero (a := T)
          (b := -2 * ∫ t in (0 : ℝ)..T, interpStepDist Q V t)
          (c := ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2) fun c => by linarith [hquad c]
        rw [discrim] at hdisc; nlinarith
      have hD1_le : ∫ t in (0 : ℝ)..T, interpStepDist Q V t ≤
          Q.mesh * Real.sqrt (2 / 3 * T * K) := by
        have hsq : (∫ t in (0 : ℝ)..T, interpStepDist Q V t) ^ 2 ≤
            (Q.mesh * Real.sqrt (2 / 3 * T * K)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          calc (∫ t in (0 : ℝ)..T, interpStepDist Q V t) ^ 2
              ≤ T * ∫ t in (0 : ℝ)..T, interpStepDist Q V t ^ 2 := hcs
            _ ≤ T * (2 / 3 * Q.mesh ^ 2 * K) := mul_le_mul_of_nonneg_left hD2_unw hT
            _ = Q.mesh ^ 2 * (2 / 3 * T * K) := by ring
        have hnn : 0 ≤ Q.mesh * Real.sqrt (2 / 3 * T * K) := by positivity
        nlinarith [sq_nonneg ((∫ t in (0 : ℝ)..T, interpStepDist Q V t) -
          Q.mesh * Real.sqrt (2 / 3 * T * K))]
      calc _ ≤ (|lam| * E1) * (Q.mesh * Real.sqrt (2 / 3 * T * K)) :=
            h1.trans (mul_le_mul_of_nonneg_left hD1_le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
        _ = |lam| * E1 * Q.mesh * Real.sqrt (2 / 3 * T * K) := by ring
    -- Combine into `G Q.mesh`.
    have hsq_le : Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U mu T + residualSup Q φ V mu T +
        ((∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
         (∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist Q V t ^ 2) +
         ((∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
          ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max lam 0 *
            ((1 - Q.ell t) * dist (Q.interp V t) (Q.delayed V t) ^ 2)))) ≤
        Real.sqrt (A + E2 * (Q.mesh * K + max (-lam) 0 * (2 / 3 * Q.mesh ^ 2 * K) +
          max lam 0 * (Q.mesh ^ 2 * K))) := by
      apply Real.sqrt_le_sqrt
      simp only [A]; linarith
    simp only [G]; linarith
  exact le_of_tendsto_of_tendsto hlhs hG hbound

/-- **Extended AGS Corollary 4.2.3 (4.2.11) & (4.4.12)**, for `λ ≤ 0` and `μ ≤ λ`, arbitrary `T ≥ 0`. -/
theorem IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM_of_nonpos [CompleteSpace X]
    {lam mu : ℝ} (hlam : lam ≤ 0) (hmu : mu ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀)
    {P : Partition} (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (mu * T) * Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U mu T +
        ∫ t in (0 : ℝ)..T, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
      2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (mu * t) * interpStepDist P U t := by
  have h := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM hmu hlsc hnb hconv
    hu₀ hu hu0 hP hU hU0 hT
  have hpos : max lam 0 = 0 := max_eq_right hlam
  simpa [hpos] using h

/-- Node specialization of `exp_sqrt_affineInterp_dist_sq_le_of_isMM`: at `T = P.t N`,
`√(P.affineInterp _ (P.t N)) = dist (U N) (u (P.t N))`. -/
theorem IsDiscreteSolution.exp_dist_le_of_isMM_of_le [CompleteSpace X]
    {lam mu : ℝ} (hmu : mu ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀)
    {P : Partition} (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) (N : ℕ) :
    Real.exp (mu * P.t N) * dist (U N) (u (P.t N)) ≤
      Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U mu (P.t N) +
        (∫ t in (0 : ℝ)..P.t N, Real.exp (2 * mu * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
        ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * mu * t) * max lam 0 *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) +
      2 * ∫ t in (0 : ℝ)..P.t N, |lam| * Real.exp (mu * t) * interpStepDist P U t := by
  have h := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM hmu hlsc hnb hconv
    hu₀ hu hu0 hP hU hU0 (P.t_nonneg N)
  rw [P.affineInterp_t, Real.sqrt_sq dist_nonneg] at h
  exact h

end DiscreteVsMM

/-! ### Section 2: `λ ≥ 0` — Theorem 4.0.7, Theorem 4.0.4(v), Corollary 4.4.3 -/

section LambdaNonneg

variable {φ : X → EReal}

/-- Integral of `residual` up to a node `P.t N` equals `∑_{k < N} τ_k² E_τ^k`. -/
theorem integral_residual_t_eq_sum (P : Partition) (φ : X → EReal) (U : ℕ → X) (N : ℕ) :
    ∫ s in (0 : ℝ)..P.t N, residual P φ U s =
      ∑ k ∈ Finset.range N, P.step k ^ 2 * discreteE P φ U k := by
  rw [← P.t_zero, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
    intervalIntegrable_residual_cell P φ U k le_rfl (P.t_strictMono (Nat.lt_succ_self k)).le le_rfl)]
  exact Finset.sum_congr rfl fun k _ => integral_residual_cell P φ U k

/-- **AGS Theorem 4.0.7 (4.0.19) & Corollary 4.4.3**, for `λ ≥ 0`, at every node `T = P.t N`:
`d²(U^N, u(t_N)) ≤ d²(U⁰, u₀) + ∑_{k < N} τ_k² E_τ^k`. -/
theorem IsDiscreteSolution.dist_sq_le_sum_discreteE [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤
      dist (U 0) u₀ ^ 2 + ∑ k ∈ Finset.range N, P.step k ^ 2 * discreteE P φ U k := by
  have h := IsDiscreteSolution.dist_sq_le_of_isMM hlsc hnb (hconv.mono hlam) hu₀ hu hu0 hU hU0 N
  rwa [integral_residual_t_eq_sum] at h

/-- **AGS Theorem 4.0.7 (4.0.21) & Corollary 4.4.3**, for `λ ≥ 0`: at any positive node `N > 0`,
`∑_{k < N} τ_k² E_τ^k ≤ |τ| (φ(U⁰) − φ_{t_N}(U⁰))`. -/
theorem IsDiscreteSolution.sum_discreteE_le_moreauYosida
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, P.step k ^ 2 * discreteE P φ U k ≤
      P.mesh * ((φ (U 0)).toReal - (moreauYosidaP φ 2 (P.t N) (U 0)).toReal) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hT : P.t (n + 1) ∈ Ioc (P.t n) (P.t (n + 1)) :=
    ⟨P.t_strictMono (Nat.lt_succ_self n), le_rfl⟩
  have h := IsDiscreteSolution.sum_residual_le_moreauYosida hlsc hnb (hconv.mono hlam) hU hU0 hT
  rw [integral_residual_cell, ← Finset.sum_range_succ] at h
  exact h

/-- **AGS Theorem 4.0.7 (4.0.23) & Corollary 4.4.3**, for `λ ≥ 0`:
`∑_{k < N} τ_k² E_τ^k ≤ |τ|²/2 |∂φ|²(U⁰)`. -/
theorem IsDiscreteSolution.sum_discreteE_le_slope
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hfin : metricSlope φ (U 0) ≠ ⊤) (N : ℕ) :
    ∑ k ∈ Finset.range N, P.step k ^ 2 * discreteE P φ U k ≤
      P.mesh ^ 2 / 2 * (metricSlope φ (U 0)).toReal ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hT : P.t (n + 1) ∈ Ioc (P.t n) (P.t (n + 1)) :=
      ⟨P.t_strictMono (Nat.lt_succ_self n), le_rfl⟩
    have h := IsDiscreteSolution.sum_residual_le_slope hlsc hnb (hconv.mono hlam) hU hU0 hfin hT
    rw [integral_residual_cell, ← Finset.sum_range_succ] at h
    exact h

/-- **AGS Theorem 4.0.7 (4.0.22) & Corollary 4.4.3**, for `λ ≥ 0` and arbitrary `T > 0` in the
interpolated-distance form (`T ∈ (t_n, t_{n+1}]`, `T_τ = t_{n+1}`):
`d²_τ(T; u(T)) ≤ |τ| (φ(u₀) − φ_{T_τ}(u₀))`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_moreauYosida [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀)
    {n : ℕ} {T : ℝ} (hT : T ∈ Ioc (P.t n) (P.t (n + 1))) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 (P.t (n + 1)) u₀).toReal) := by
  have hT0 : 0 ≤ T := (P.t_nonneg n).trans hT.1.le
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have h1 := IsDiscreteSolution.affineInterp_dist_sq_le_of_isMM hlsc hnb (hconv.mono hlam)
    hu₀ hu hu0 hU hU0d hT0
  rw [hU0, dist_self, sq, mul_zero, zero_add, integral_residual_eq_sum P φ U n hT] at h1
  have h2 := IsDiscreteSolution.sum_residual_le_moreauYosida hlsc hnb (hconv.mono hlam) hU hU0d hT
  rw [hU0] at h2
  exact h1.trans h2

/-- **AGS Theorem 4.0.7 (4.0.22) & Corollary 4.4.3**, for `λ ≥ 0`, at every positive node
`T = P.t N`: `d²(U^N, u(T)) ≤ |τ| (φ(u₀) − φ_T(u₀))`, and `≤ |τ| (φ(u₀) − inf φ)` when `φ` is
bounded below. -/
theorem IsDiscreteSolution.dist_sq_le_moreauYosida_of_isMM [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) {N : ℕ} (hN : 0 < N) :
    dist (U N) (u (P.t N)) ^ 2 ≤
      P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 (P.t N) u₀).toReal) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hT : P.t (n + 1) ∈ Ioc (P.t n) (P.t (n + 1)) :=
    ⟨P.t_strictMono (Nat.lt_succ_self n), le_rfl⟩
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_moreauYosida hlam hlsc hnb hconv
    hu₀ hu hu0 hU hU0 hT
  rwa [P.affineInterp_t] at h

/-- Second inequality of **AGS (4.0.22)** when `⊥ < ⨅ v, φ v`:
`φ(u₀) − φ_τ(u₀) ≤ φ(u₀) − inf φ` in `ℝ`. -/
theorem toReal_sub_moreauYosida_le_sub_iInf
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ 0) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {τ : ℝ} (hτ : 0 < τ) :
    (φ u₀).toReal - (moreauYosidaP φ 2 τ u₀).toReal ≤
      (φ u₀).toReal - (⨅ v : X, φ v).toReal := by
  have hM := moreauYosidaP_two_eq_coe hlsc hnb hconv hτ (by simp) (subset_closure hu₀)
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u₀).trans_lt hu₀
  have hle : ⨅ v : X, φ v ≤ moreauYosidaP φ 2 τ u₀ :=
    le_iInf fun v => (iInf_le φ v).trans (by
      rw [mmFunctionalP]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))
  rw [hM, ← EReal.coe_toReal hinf_lt.ne hinf_bot.ne', EReal.coe_le_coe_iff] at hle
  linarith

/-- **AGS Theorem 4.0.7 (4.0.24) & Corollary 4.4.3**, for `λ ≥ 0` and arbitrary `T ≥ 0` in the
interpolated-distance form: `d²_τ(T; u(T)) ≤ (|τ|² / 2) |∂φ|²(u₀)`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_slope [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) {T : ℝ} (hT : 0 ≤ T) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      P.mesh ^ 2 / 2 * (metricSlope φ u₀).toReal ^ 2 := by
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rw [← P.t_zero, P.affineInterp_t, P.t_zero, hu0, hU0, dist_self, sq, mul_zero]
    positivity
  · obtain ⟨n, -, hTn⟩ := P.exists_cell hTpos (P.le_t_index T)
    have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
    have hfin0 : metricSlope φ (U 0) ≠ ⊤ := by rw [hU0]; exact hfin
    have h1 := IsDiscreteSolution.affineInterp_dist_sq_le_of_isMM hlsc hnb (hconv.mono hlam)
      hu₀ hu hu0 hU hU0d hT
    rw [hU0, dist_self, sq, mul_zero, zero_add, integral_residual_eq_sum P φ U n hTn] at h1
    have h2 := IsDiscreteSolution.sum_residual_le_slope hlsc hnb (hconv.mono hlam) hU hU0d
      hfin0 hTn
    rw [hU0] at h2
    exact h1.trans h2

/-- **AGS Theorem 4.0.7 (4.0.24) & Corollary 4.4.3**, for `λ ≥ 0`, at every node `T = P.t N`:
`d²(U^N, u(T)) ≤ (|τ|² / 2) |∂φ|²(u₀)`. -/
theorem IsDiscreteSolution.dist_sq_le_slope_of_isMM [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤ P.mesh ^ 2 / 2 * (metricSlope φ u₀).toReal ^ 2 := by
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_slope hlam hlsc hnb hconv hu₀ hfin
    hu hu0 hU hU0 (P.t_nonneg N)
  rwa [P.affineInterp_t] at h

/-- **AGS Theorem 4.0.4(v) (4.0.15) & Corollary 4.4.3**, for `λ ≥ 0` and a uniform partition
(`∀ k, P.step k = P.mesh`), at arbitrary `T ≥ 0` in interpolated-distance form:
`d²_τ(T; u(T)) ≤ τ (φ(u₀) − φ_τ(u₀))`, and `≤ (τ² / 2) |∂φ|²(u₀)` when `u₀ ∈ D(|∂φ|)`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_uniform [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (P : Partition)
    (hunif : ∀ k, P.step k = P.mesh) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) {T : ℝ} (hT : 0 ≤ T) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
        P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 P.mesh u₀).toReal) ∧
      (metricSlope φ u₀ ≠ ⊤ →
        P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 P.mesh u₀).toReal) ≤
          P.mesh ^ 2 / 2 * (metricSlope φ u₀).toReal ^ 2) := by
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hM0 := moreauYosidaP_two_eq_coe hlsc hnb (hconv.mono hlam) P.mesh_pos (by simp)
    (subset_closure hu₀)
  have hsecond : metricSlope φ u₀ ≠ ⊤ →
      P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 P.mesh u₀).toReal) ≤
        P.mesh ^ 2 / 2 * (metricSlope φ u₀).toReal ^ 2 := fun hfin => by
    have hgap := moreauYosida_gap_le_metricSlope_sq hnb (hconv.mono hlam).hasConvexMMFunctional
      hu₀ hfin P.mesh_pos (by simp) hM0
    simp only [zero_mul, add_zero, div_one] at hgap
    rw [div_le_iff₀ P.mesh_pos] at hgap
    nlinarith [P.mesh_pos]
  refine ⟨?_, hsecond⟩
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · rw [← P.t_zero, P.affineInterp_t, P.t_zero, hu0, hU0, dist_self, sq, mul_zero]
    have hle : moreauYosidaP φ 2 P.mesh u₀ ≤ φ u₀ := by
      calc moreauYosidaP φ 2 P.mesh u₀ ≤ mmFunctionalP φ 2 P.mesh u₀ u₀ := iInf_le _ u₀
        _ = φ u₀ := by simp [mmFunctionalP]
    rw [hM0, ← EReal.coe_toReal hu₀.ne (hnb u₀), EReal.coe_le_coe_iff] at hle
    exact mul_nonneg P.mesh_pos.le (sub_nonneg.2 hle)
  · obtain ⟨n, -, hTn⟩ := P.exists_cell hTpos (P.le_t_index T)
    have h1 := IsDiscreteSolution.affineInterp_dist_sq_le_of_isMM hlsc hnb (hconv.mono hlam)
      hu₀ hu hu0 hU hU0d hT
    rw [hU0, dist_self, sq, mul_zero, zero_add] at h1
    have h2 := (IsDiscreteSolution.integral_residual_le_uniform hlsc hnb (hconv.mono hlam)
      hunif hU hU0d hTn).1
    rw [hU0] at h2
    exact h1.trans h2

/-- **AGS Theorem 4.0.4(v) (4.0.15) & Corollary 4.4.3**, for `λ ≥ 0` and a uniform partition,
at every node `T = P.t N`:
`d²(U^N, u(P.t N)) ≤ |τ| (φ(u₀) − φ_{|τ|}(u₀))`, and `≤ (|τ|² / 2) |∂φ|²(u₀)` when
`u₀ ∈ D(|∂φ|)`. -/
theorem IsDiscreteSolution.dist_sq_le_uniform_of_isMM [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) (P : Partition)
    (hunif : ∀ k, P.step k = P.mesh) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤
        P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 P.mesh u₀).toReal) ∧
      (metricSlope φ u₀ ≠ ⊤ →
        P.mesh * ((φ u₀).toReal - (moreauYosidaP φ 2 P.mesh u₀).toReal) ≤
          P.mesh ^ 2 / 2 * (metricSlope φ u₀).toReal ^ 2) := by
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_uniform hlam hlsc hnb hconv P hunif
    hu₀ hu hu0 hU hU0 (P.t_nonneg N)
  rwa [P.affineInterp_t] at h

/-- **AGS Theorem 4.0.4(v), (4.0.15)** stated directly for step size `t / N` (`N > 0`, `t > 0`):
with `U` a discrete solution on `Partition.uniform (t / N)` starting at `u₀`,
`d²(U^N, u(t)) ≤ (t / N) (φ(u₀) − φ_{t / N}(u₀))` and `≤ (t² / (2 N²)) |∂φ|²(u₀)`. -/
theorem IsDiscreteSolution.dist_sq_le_div_of_uniform [CompleteSpace X]
    {lam : ℝ} (hlam : 0 ≤ lam) (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 (Partition.uniform (t / N) (by positivity)) U)
    (hU0 : U 0 = u₀) :
    dist (U N) (u t) ^ 2 ≤
        (t / N) * ((φ u₀).toReal - (moreauYosidaP φ 2 (t / N) u₀).toReal) ∧
      (metricSlope φ u₀ ≠ ⊤ →
        (t / N) * ((φ u₀).toReal - (moreauYosidaP φ 2 (t / N) u₀).toReal) ≤
          t ^ 2 / (2 * (N : ℝ) ^ 2) * (metricSlope φ u₀).toReal ^ 2) := by
  set τ := t / N
  have hτ : 0 < τ := by positivity
  set P := Partition.uniform τ hτ
  have hmesh : P.mesh = τ := Partition.uniform_mesh τ hτ
  have hunif : ∀ k, P.step k = P.mesh := fun k => by rw [hmesh]; rfl
  have htN : P.t N = t := by
    rw [Partition.uniform_t]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp [τ]; field_simp [hN']
  have h := IsDiscreteSolution.dist_sq_le_uniform_of_isMM hlam hlsc hnb hconv P hunif
    hu₀ hu hu0 hU hU0 N
  rw [htN, hmesh] at h
  refine ⟨h.1, fun hfin => (h.2 hfin).trans_eq ?_⟩
  simp only [τ]; ring

end LambdaNonneg

/-! ### Section 3: `λ < 0` — Theorem 4.0.9 -/

section LambdaNeg

variable {φ : X → EReal}

/-- **AGS Theorem 4.0.9, (4.0.26)** (energy-drop form, no lower bound on `φ` required), for
`λ < 0`, `1 + λ |τ| > 0`, `U 0 = u₀ ∈ D(φ)`, and arbitrary `0 ≤ T ≤ P.t N`:
`d²_τ(T; u(T)) ≤ (1 + √(4/3 |λ| |τ|))² |τ| (φ(u₀) − φ(U^N)) e^{-2 λ T}`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_drop_of_neg [CompleteSpace X]
    {lam : ℝ} (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀)
    {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * P.mesh *
        ((φ u₀).toReal - (φ (U N)).toReal) * Real.exp (-2 * lam * T) := by
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hP : ∀ n, 0 < 1 + lam * P.step n := one_add_mul_step_pos hmesh
  have hcomp := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM_of_nonpos hlam.le
    le_rfl hlsc hnb hconv hu₀ hu hu0 hP hU hU0d hT
  rw [hU0, dist_self, sq, mul_zero, zero_add] at hcomp
  obtain ⟨hb1, hb2, hb3⟩ := hU.residual_integral_bounds hnb hU0d hlam.le
    (fun n => (hP n).le) hT hTN
  set Δ := (φ u₀).toReal - (φ (U N)).toReal
  have hΔ_eq : (φ (U 0)).toReal - (φ (U N)).toReal = Δ := by rw [hU0]
  rw [hΔ_eq] at hb1 hb3
  have hΔ_nn : 0 ≤ Δ := by
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) *
        (max (residual P φ U t) 0 + |lam| * interpStepDist P U t ^ 2) :=
      intervalIntegral.integral_nonneg_of_forall hT fun t =>
        mul_nonneg (Real.exp_pos _).le (add_nonneg (le_max_right _ _)
          (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    have := h1.trans hb1
    exact nonneg_of_mul_nonneg_right this P.mesh_pos
  have hmax : max (-lam) 0 = |lam| := by
    rw [abs_of_neg hlam]; exact max_eq_left (by linarith)
  have hterm1 : residualSup P φ U lam T +
      ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) * max (-lam) 0 * interpStepDist P U t ^ 2 ≤
      P.mesh * Δ := by
    have hR := residualSup_le_integral_posPart P φ U lam hT
    have hi1 : IntervalIntegrable
        (fun t => Real.exp (2 * lam * t) * max (residual P φ U t) 0) volume 0 T := by
      have hpos : IntervalIntegrable (fun t => max (residual P φ U t) 0) volume 0 T := by
        have hi := intervalIntegrable_residual P φ U hT
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hi ⊢
        exact hi.sup integrableOn_zero
      exact hpos.continuousOn_mul (by fun_prop)
    have hi2 : IntervalIntegrable
        (fun t => Real.exp (2 * lam * t) * max (-lam) 0 * interpStepDist P U t ^ 2) volume 0 T :=
      ((intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lam) hT).const_mul _).congr
        fun _ _ => by ring
    have hsum_eq : (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) * max (residual P φ U t) 0) +
        (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) * max (-lam) 0 * interpStepDist P U t ^ 2) =
        ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) *
          (max (residual P φ U t) 0 + |lam| * interpStepDist P U t ^ 2) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hmax]; ring
    linarith
  have hterm2 : 2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t ≤
      Real.sqrt (4 / 3 * |lam| * P.mesh) * Real.sqrt (P.mesh * Δ) := by
    have hI_sq : (∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t) ^ 2 ≤
        |lam| * P.mesh ^ 2 / 3 * Δ := hb2.trans hb3
    have hI_nn : 0 ≤ ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t :=
      intervalIntegral.integral_nonneg_of_forall hT fun t =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (interpStepDist_nonneg P U t)
    have hmesh_nn : 0 ≤ P.mesh := P.mesh_pos.le
    have h2I_sq : (2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t) ^ 2 ≤
        (Real.sqrt (4 / 3 * |lam| * P.mesh) * Real.sqrt (P.mesh * Δ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hmesh_nn hΔ_nn)]
      nlinarith
    have hr_nn : 0 ≤ Real.sqrt (4 / 3 * |lam| * P.mesh) * Real.sqrt (P.mesh * Δ) := by positivity
    nlinarith [sq_nonneg (2 * (∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t) -
      Real.sqrt (4 / 3 * |lam| * P.mesh) * Real.sqrt (P.mesh * Δ))]
  have hcomb : Real.exp (lam * T) * Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) * Real.sqrt (P.mesh * Δ) := by
    have hs1 := Real.sqrt_le_sqrt hterm1
    linarith
  have hsq : (Real.exp (lam * T) * Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T)) ^ 2 ≤
      ((1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) * Real.sqrt (P.mesh * Δ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hcomb 2
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    Real.sq_sqrt (P.affineInterp_nonneg (fun _ => sq_nonneg _) T),
    Real.sq_sqrt (mul_nonneg P.mesh_pos.le hΔ_nn)] at hsq
  have hexp_mul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * lam * T)).le
  have hcancel : Real.exp (2 * (lam * T)) * P.affineInterp (fun k => dist (U k) (u T) ^ 2) T *
      Real.exp (-2 * lam * T) = P.affineInterp (fun k => dist (U k) (u T) ^ 2) T := by
    rw [mul_right_comm, ← Real.exp_add]
    have : 2 * (lam * T) + -2 * lam * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel] at hexp_mul
  calc _ ≤ (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * (P.mesh * Δ) *
        Real.exp (-2 * lam * T) := hexp_mul
    _ = (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * P.mesh * Δ *
        Real.exp (-2 * lam * T) := by ring

/-- **AGS Theorem 4.0.9, (4.0.26)** (exact printed form, in interpolated-distance form for every
`T ≥ 0`): if `⊥ < ⨅ v, φ v`,
`d²_τ(T; u(T)) ≤ (1 + √(4/3 |λ| |τ|))² |τ| (φ(u₀) − inf φ) e^{-2 λ T}`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_of_neg [CompleteSpace X]
    {lam : ℝ} (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) {T : ℝ} (hT : 0 ≤ T) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * P.mesh *
        ((φ u₀).toReal - (⨅ v : X, φ v).toReal) * Real.exp (-2 * lam * T) := by
  have h1 := IsDiscreteSolution.affineInterp_dist_sq_le_drop_of_neg hlam hmesh hlsc hnb hconv
    hu₀ hu hu0 hU hU0 hT (P.le_t_index T)
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hUNd : U (P.index T) ∈ dom φ := hU.mem_dom hnb hU0d (P.index T)
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u₀).trans_lt hu₀
  have hle : (⨅ v : X, φ v).toReal ≤ (φ (U (P.index T))).toReal := by
    have := iInf_le φ (U (P.index T))
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne',
      ← EReal.coe_toReal hUNd.ne (hnb _), EReal.coe_le_coe_iff] at this
    exact this
  refine h1.trans ?_
  have hmesh_nn : 0 ≤ P.mesh := P.mesh_pos.le
  have hc : 0 ≤ (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * P.mesh := by positivity
  have he : 0 ≤ Real.exp (-2 * lam * T) := (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) he

/-- **AGS Theorem 4.0.9, (4.0.26)**, at every node `T = P.t N`:
`d²(U^N, u(T)) ≤ (1 + √(4/3 |λ| |τ|))² |τ| (φ(u₀) − inf φ) e^{-2 λ T}`. -/
theorem IsDiscreteSolution.dist_sq_le_of_neg [CompleteSpace X]
    {lam : ℝ} (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤
      (1 + Real.sqrt (4 / 3 * |lam| * P.mesh)) ^ 2 * P.mesh *
        ((φ u₀).toReal - (⨅ v : X, φ v).toReal) * Real.exp (-2 * lam * P.t N) := by
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_of_neg hlam hmesh hlsc hnb hconv
    hu₀ hinf_bot hu hu0 hU hU0 (P.t_nonneg N)
  rwa [P.affineInterp_t] at h

/-- **AGS Theorem 4.0.9, (4.0.27)**, for `λ < 0`, `1 + λ |τ| > 0`, `U 0 = u₀ ∈ D(|∂φ|)`, and
arbitrary `0 ≤ T ≤ P.t N` (with exact printed constant `(1 + 2 |λ| P.t N) / (1 + λ |τ|)`):
`d_τ(T; u(T)) ≤ ((1 + 2 |λ| P.t N) / (1 + λ |τ|)) * (|τ| / √2) * |∂φ|(u₀) * e^{-λ_τ T}`. -/
theorem IsDiscreteSolution.sqrt_affineInterp_dist_sq_le_slope_of_neg [CompleteSpace X]
    {lam : ℝ} (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀)
    {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      (1 + 2 * |lam| * P.t N) / (1 + lam * P.mesh) * (P.mesh / Real.sqrt 2) *
        (metricSlope φ u₀).toReal * Real.exp (-lamTau lam P * T) := by
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hfin0 : metricSlope φ (U 0) ≠ ⊤ := by rw [hU0]; exact hfin
  have hP : ∀ n, 0 < 1 + lam * P.step n := one_add_mul_step_pos hmesh
  have hmu : lamTau lam P ≤ lam := lamTau_le hmesh
  have hcomp := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM_of_nonpos hlam.le
    hmu hlsc hnb hconv hu₀ hu hu0 hP hU hU0d hT
  rw [hU0, dist_self, sq, mul_zero, zero_add] at hcomp
  have hR := IsDiscreteSolution.residualSup_le_of_neg hlam hmesh hlsc hnb hconv hU hU0d hfin0 hT
  have hD2 := IsDiscreteSolution.integral_exp_interpStepDist_sq_le_of_neg hlam hmesh hlsc hnb hconv
    hU hU0d hfin0 hT hTN
  have hD1 := IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_neg hlam hmesh hlsc hnb
    hconv hU hU0d hfin0 hT hTN
  rw [hU0] at hR hD2 hD1
  have hmax : max (-lam) 0 = |lam| := by
    rw [abs_of_neg hlam]; exact max_eq_left (by linarith)
  have hD2_eq : (∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * max (-lam) 0 *
        interpStepDist P U t ^ 2) =
      |lam| * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by rw [hmax]; ring
  have hD1_eq : (2 * ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lamTau lam P * t) *
        interpStepDist P U t) =
      2 * |lam| * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t := by
    have h1 : (∫ t in (0 : ℝ)..T, |lam| * Real.exp (lamTau lam P * t) * interpStepDist P U t) =
        |lam| * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h1]; ring
  rw [hD2_eq, hD1_eq] at hcomp
  set s := (metricSlope φ u₀).toReal
  have hs_nn : 0 ≤ s := EReal.toReal_nonneg (metricSlope_nonneg φ u₀)
  have hmesh_pos : 0 < P.mesh := P.mesh_pos
  set c := 1 + lam * P.mesh
  have hc_pos : 0 < c := hmesh
  have hc_le_one : c ≤ 1 := by
    have : lam * P.mesh ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam.le P.mesh_pos.le
    linarith
  set x := |lam| * P.t N
  have hx_nn : 0 ≤ x := mul_nonneg (abs_nonneg _) (P.t_nonneg N)
  -- Bound inside sqrt: `τ²/(2c) s² + τ² x/(3 c²) s² ≤ ((1 + x/2)² / (2 c²)) τ² s²`
  have hrad : residualSup P φ U (lamTau lam P) T +
      |lam| * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2 ≤
      ((1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s) ^ 2 := by
    have h1 : P.mesh ^ 2 / (2 * c) ≤ P.mesh ^ 2 / (2 * c ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : c ^ 2 ≤ c := by nlinarith
      nlinarith [sq_nonneg P.mesh]
    have h2 : P.mesh ^ 2 * (x / (3 * c ^ 2)) ≤ P.mesh ^ 2 * (x / (2 * c ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : (P.mesh ^ 2 / (2 * c ^ 2) + P.mesh ^ 2 * (x / (2 * c ^ 2))) * s ^ 2 ≤
        ((1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrhs : ((1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s) ^ 2 =
          (1 + x + x ^ 2 / 4) * P.mesh ^ 2 / (2 * c ^ 2) * s ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, div_pow, hsq2]; field_simp [hc_pos.ne']; ring
      rw [hrhs]
      have hle_num : P.mesh ^ 2 / (2 * c ^ 2) + P.mesh ^ 2 * (x / (2 * c ^ 2)) ≤
          (1 + x + x ^ 2 / 4) * P.mesh ^ 2 / (2 * c ^ 2) := by
        have hdiff : (1 + x + x ^ 2 / 4) * P.mesh ^ 2 / (2 * c ^ 2) -
            (P.mesh ^ 2 / (2 * c ^ 2) + P.mesh ^ 2 * (x / (2 * c ^ 2))) =
            (x ^ 2 / 4) * P.mesh ^ 2 / (2 * c ^ 2) := by ring
        have : 0 ≤ (x ^ 2 / 4) * P.mesh ^ 2 / (2 * c ^ 2) := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hle_num (sq_nonneg s)
    calc _ ≤ P.mesh ^ 2 / (2 * c) * s ^ 2 + P.mesh ^ 2 * (x / (3 * c ^ 2)) * s ^ 2 := by
            linarith
      _ = (P.mesh ^ 2 / (2 * c) + P.mesh ^ 2 * (x / (3 * c ^ 2))) * s ^ 2 := by ring
      _ ≤ (P.mesh ^ 2 / (2 * c ^ 2) + P.mesh ^ 2 * (x / (2 * c ^ 2))) * s ^ 2 :=
            mul_le_mul_of_nonneg_right (add_le_add h1 h2) (sq_nonneg s)
      _ ≤ _ := h3
  have hsqrt_le : Real.sqrt (residualSup P φ U (lamTau lam P) T +
      |lam| * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * interpStepDist P U t ^ 2) ≤
      (1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s := by
    calc _ ≤ Real.sqrt (((1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s) ^ 2) :=
          Real.sqrt_le_sqrt hrad
      _ = _ := Real.sqrt_sq (by positivity)
  -- Compare `(1 + x / 2) / √2 + x ≤ (1 + 2 x) / √2`, i.e. `x * √2 ≤ (3/2) * x` since `√2 ≤ 3/2`.
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hcoeff : (1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s + P.mesh * (x / c) * s ≤
      (1 + 2 * x) / c * (P.mesh / Real.sqrt 2) * s := by
    have hdiff : (1 + 2 * x) / c * (P.mesh / Real.sqrt 2) * s -
        ((1 + x / 2) / c * (P.mesh / Real.sqrt 2) * s + P.mesh * (x / c) * s) =
        x * (3 / 2 - Real.sqrt 2) * (P.mesh / (c * Real.sqrt 2)) * s := by
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp [hc_pos.ne', hsq2_ne]; ring
    have hnn : 0 ≤ x * (3 / 2 - Real.sqrt 2) * (P.mesh / (c * Real.sqrt 2)) * s := by
      have h1 : 0 ≤ 3 / 2 - Real.sqrt 2 := by linarith
      have h2 : 0 ≤ P.mesh / (c * Real.sqrt 2) := by positivity
      positivity
    linarith
  have hexp_le : Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      (1 + 2 * x) / c * (P.mesh / Real.sqrt 2) * s := by
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-lamTau lam P * T)).le
  have hcancel : Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) *
      Real.exp (-lamTau lam P * T) =
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) := by
    rw [mul_right_comm, ← Real.exp_add]
    have : lamTau lam P * T + -lamTau lam P * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  convert hmul using 1
  dsimp only [x]; ring

/-- **AGS Theorem 4.0.9, (4.0.27)**, at every node `T = P.t N`:
`d(U^N, u(T)) ≤ ((1 + 2 |λ| T) / (1 + λ |τ|)) * (|τ| / √2) * |∂φ|(u₀) * e^{-λ_τ T}`. -/
theorem IsDiscreteSolution.dist_le_slope_of_neg [CompleteSpace X]
    {lam : ℝ} (hlam : lam < 0) {P : Partition} (hmesh : 0 < 1 + lam * P.mesh)
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ≤
      (1 + 2 * |lam| * P.t N) / (1 + lam * P.mesh) * (P.mesh / Real.sqrt 2) *
        (metricSlope φ u₀).toReal * Real.exp (-lamTau lam P * P.t N) := by
  have h := IsDiscreteSolution.sqrt_affineInterp_dist_sq_le_slope_of_neg hlam hmesh hlsc hnb hconv
    hu₀ hfin hu hu0 hU hU0 (P.t_nonneg N) le_rfl
  rwa [P.affineInterp_t, Real.sqrt_sq dist_nonneg] at h

end LambdaNeg

/-! ### Section 4: `λ > 0` — Theorem 4.0.10 -/

section LambdaPos

variable {φ : X → EReal}

/-- For `λ > 0`, any functional admitting a discrete solution from `U 0 ∈ D(φ)` under Assumption
4.0.1 is automatically bounded from below (`⊥ < ⨅ v, φ v`). -/
theorem IsDiscreteSolution.bot_lt_iInf_of_pos {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) :
    ⊥ < ⨅ v : X, φ v := by
  set τ := P.step 0
  have hτ : 0 < τ := P.step_pos 0
  have hU1d : U 1 ∈ dom φ := hU.mem_dom hnb hU0 1
  set c : ℝ := (φ (U 1)).toReal - dist (U 0) (U 1) ^ 2 / (2 * lam * τ ^ 2)
  have hle : (c : EReal) ≤ ⨅ v : X, φ v := by
    refine le_iInf fun v => ?_
    by_cases hv : v ∈ dom φ
    · have hvi0 := resolvent_variational_ineq_of_mem_dom hlsc hnb hconv hτ
        (by positivity : 0 < 1 + lam * τ) hU0 (hU 0) hv
      have hM : (moreauYosidaP φ 2 τ (U 0)).toReal =
          (φ (U 1)).toReal + dist (U 0) (U 1) ^ 2 / (2 * τ) := by
        rw [← mmFunctionalP_eq_moreauYosidaP (hU 0), mmFunctionalP_two_eq_coe hnb hU1d,
          EReal.toReal_coe]
      rw [hM] at hvi0
      have h1 : (1 + lam * τ) * dist (U 1) v ^ 2 - dist (U 0) v ^ 2 ≤
          2 * τ * ((φ v).toReal - (φ (U 1)).toReal) - dist (U 0) (U 1) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hvi0 (by positivity : (0 : ℝ) ≤ 2 * τ)
        have hne : (2 * τ) ≠ 0 := by positivity
        have hl : 2 * τ * (dist (U 1) v ^ 2 / (2 * τ) - dist (U 0) v ^ 2 / (2 * τ) +
            lam / 2 * dist (U 1) v ^ 2) =
            (1 + lam * τ) * dist (U 1) v ^ 2 - dist (U 0) v ^ 2 := by field_simp [hne]; ring
        have hr : 2 * τ * ((φ v).toReal - ((φ (U 1)).toReal + dist (U 0) (U 1) ^ 2 / (2 * τ))) =
            2 * τ * ((φ v).toReal - (φ (U 1)).toReal) - dist (U 0) (U 1) ^ 2 := by
          field_simp [hne]; ring
        linarith
      -- Young's inequality: `d(U 0, v)² ≤ (1 + λ τ) d(U 1, v)² + (1 + 1/(λ τ)) d(U 0, U 1)²`
      have htri : dist (U 0) v ≤ dist (U 0) (U 1) + dist (U 1) v := dist_triangle _ _ _
      have hyoung : dist (U 0) v ^ 2 ≤ (1 + lam * τ) * dist (U 1) v ^ 2 +
          (1 + 1 / (lam * τ)) * dist (U 0) (U 1) ^ 2 := by
        have hsq : dist (U 0) v ^ 2 ≤ (dist (U 0) (U 1) + dist (U 1) v) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg htri 2
        have hpos : 0 < lam * τ := mul_pos hlam hτ
        have haux : 0 ≤ (Real.sqrt (lam * τ) * dist (U 1) v -
            dist (U 0) (U 1) / Real.sqrt (lam * τ)) ^ 2 := sq_nonneg _
        have hsq_lt : (Real.sqrt (lam * τ)) ^ 2 = lam * τ := Real.sq_sqrt hpos.le
        have hne_s : Real.sqrt (lam * τ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
        have hexp : (Real.sqrt (lam * τ) * dist (U 1) v -
            dist (U 0) (U 1) / Real.sqrt (lam * τ)) ^ 2 =
            lam * τ * dist (U 1) v ^ 2 - 2 * dist (U 0) (U 1) * dist (U 1) v +
            1 / (lam * τ) * dist (U 0) (U 1) ^ 2 := by
          rw [sub_sq, mul_pow, div_pow, hsq_lt]
          field_simp [hne_s, hpos.ne']
        nlinarith
      have hc_le : c ≤ (φ v).toReal := by
        have h2 : -(1 / (lam * τ)) * dist (U 0) (U 1) ^ 2 ≤
            2 * τ * ((φ v).toReal - (φ (U 1)).toReal) - dist (U 0) (U 1) ^ 2 +
            dist (U 0) (U 1) ^ 2 := by linarith
        have h3 : -(dist (U 0) (U 1) ^ 2 / (lam * τ)) ≤
            2 * τ * ((φ v).toReal - (φ (U 1)).toReal) := by
          have : -(1 / (lam * τ)) * dist (U 0) (U 1) ^ 2 = -(dist (U 0) (U 1) ^ 2 / (lam * τ)) := by
            ring
          linarith
        have h4 : -(dist (U 0) (U 1) ^ 2 / (2 * lam * τ ^ 2)) ≤
            (φ v).toReal - (φ (U 1)).toReal := by
          rw [le_sub_iff_add_le]
          have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).2 (by linarith :
            -(dist (U 0) (U 1) ^ 2 / (lam * τ)) ≤ ((φ v).toReal - (φ (U 1)).toReal) * (2 * τ))
          have heq : -(dist (U 0) (U 1) ^ 2 / (lam * τ)) / (2 * τ) =
              -(dist (U 0) (U 1) ^ 2 / (2 * lam * τ ^ 2)) := by
            field_simp [hlam.ne', hτ.ne']
          linarith
        dsimp only [c]; linarith
      rw [← EReal.coe_toReal hv.ne (hnb v)]
      exact EReal.coe_le_coe_iff.2 hc_le
    · have htop : φ v = ⊤ := by
        by_contra hne
        exact hv (lt_top_iff_ne_top.2 hne)
      rw [htop]
      exact le_top
  exact (EReal.bot_lt_coe c).trans_le hle

/-- Sharp `λ |τ| P.t N` variant of `integral_exp_one_sub_ell_dist_sq_le_of_pos`, using
`P.step k ≤ P.t N` for every cell `k < N`:
`λ ∫_0^T e^{2 λ_τ t} (1 − ℓ_τ) d²(Ū_τ, U̲_τ) ≤ λ |τ| P.t N (1 + λ P.t N) (φ(U 0) − inf φ)`. -/
theorem IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_mesh_mul_t_of_pos {lam : ℝ}
    (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam)
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hinf_bot : ⊥ < ⨅ v : X, φ v) {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    lam * ∫ t in (0 : ℝ)..T,
        Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      lam * P.mesh * P.t N * (1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by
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
      P.mesh * P.t N * ∑ k ∈ Finset.range N,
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
    have hcell : ∀ k ∈ Finset.range N, ∫ t in P.t k..P.t (k + 1), Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
        P.mesh * P.t N * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
          discreteDerivSq P U k / 2) := by
      intro k hk
      have hkN : k + 1 ≤ N := Finset.mem_range.1 hk
      have hstep_le_tN : P.step k ≤ P.t N := by
        have h1' : P.t (k + 1) ≤ P.t N := P.t_strictMono.monotone hkN
        have h2' : P.t k + P.step k = P.t (k + 1) := (P.t_succ k).symm
        linarith [P.t_nonneg k]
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
      have hstep_sq : P.step k ^ 2 ≤ P.mesh * P.t N := by
        rw [sq]; exact mul_le_mul (P.step_le_mesh k) hstep_le_tN hτ.le P.mesh_pos.le
      calc _ ≤ P.step k ^ 2 * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              discreteDerivSq P U k / 2) := by linarith
        _ ≤ P.mesh * P.t N * (P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) *
              discreteDerivSq P U k / 2) :=
            mul_le_mul_of_nonneg_right hstep_sq (by positivity)
    rw [Finset.mul_sum]
    exact h1.trans (Finset.sum_le_sum hcell)
  have hsum_D := IsDiscreteSolution.sum_step_exp_discreteDerivSq_le_of_pos hlam hlsc hnb hconv
    hU hU0 hinf_bot N
  calc lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)
      ≤ lam * (P.mesh * P.t N * ∑ k ∈ Finset.range N,
          P.step k * Real.exp (2 * lamTau lam P * P.t (k + 1)) * discreteDerivSq P U k / 2) :=
        mul_le_mul_of_nonneg_left hle_sum hlam.le
    _ ≤ lam * (P.mesh * P.t N * ((1 + lam * P.t N) * ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_D
          (mul_nonneg P.mesh_pos.le (P.t_nonneg N))) hlam.le
    _ = lam * P.mesh * P.t N * (1 + lam * P.t N) *
          ((φ (U 0)).toReal - (⨅ v : X, φ v).toReal) := by ring

/-- Algebraic inequality underlying **AGS (4.0.28)**: for all `a ≥ 0` and `x ≥ 0`,
`√((1 + a + x)(1 + x)) + √(2 a x (1 + x)) ≤ √(1 + a) (1 + √(2 x))²`. -/
private theorem sqrt_add_le_pos_err_const {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    Real.sqrt ((1 + a + x) * (1 + x)) + Real.sqrt (2 * a * x * (1 + x)) ≤
      Real.sqrt (1 + a) * (1 + Real.sqrt (2 * x)) ^ 2 := by
  have h1 : Real.sqrt (1 + a + x) ≤ Real.sqrt (1 + a) + Real.sqrt x := by
    have hsq : 1 + a + x ≤ (Real.sqrt (1 + a) + Real.sqrt x) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hx]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + a)) (Real.sqrt_nonneg x)]
    calc Real.sqrt (1 + a + x)
        ≤ Real.sqrt ((Real.sqrt (1 + a) + Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 + a) + Real.sqrt x :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h2 : 1 + Real.sqrt (2 * a) ≤ Real.sqrt 3 * Real.sqrt (1 + a) := by
    have hsq : (1 + Real.sqrt (2 * a)) ^ 2 ≤ (Real.sqrt 3 * Real.sqrt (1 + a)) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by linarith)]
      have hsq_aux : 0 ≤ (Real.sqrt a - Real.sqrt 2) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (2 * a) = Real.sqrt 2 * Real.sqrt a := Real.sqrt_mul (by norm_num) a
      have ha2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
      have h2_2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hnn1 : 0 ≤ 1 + Real.sqrt (2 * a) := by positivity
    have hnn2 : 0 ≤ Real.sqrt 3 * Real.sqrt (1 + a) := by positivity
    nlinarith [sq_nonneg (Real.sqrt 3 * Real.sqrt (1 + a) - (1 + Real.sqrt (2 * a)))]
  have h3 : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    have hsq : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hx]; nlinarith [Real.sqrt_nonneg x]
    calc Real.sqrt (1 + x) ≤ Real.sqrt ((1 + Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 + Real.sqrt x := Real.sqrt_sq (by positivity)
  have h4 : (1 + Real.sqrt 3 * Real.sqrt x) * (1 + Real.sqrt x) ≤ (1 + Real.sqrt (2 * x)) ^ 2 := by
    have hrt3_le_2 : Real.sqrt 3 ≤ 2 := by
      have : (Real.sqrt 3) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have h13 : 1 + Real.sqrt 3 ≤ 2 * Real.sqrt 2 := by
      have : (1 + Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
        rw [add_sq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        nlinarith
      nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num) x]
    have hx_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have hmul_x : Real.sqrt 3 * Real.sqrt x * Real.sqrt x = Real.sqrt 3 * x := by
      rw [mul_assoc, hx_sq]
    nlinarith [Real.sqrt_nonneg x, hmul_x]
  have hfac1 : Real.sqrt ((1 + a + x) * (1 + x)) = Real.sqrt (1 + a + x) * Real.sqrt (1 + x) :=
    Real.sqrt_mul (by linarith) (1 + x)
  have hfac2 : Real.sqrt (2 * a * x * (1 + x)) =
      Real.sqrt (2 * a) * Real.sqrt x * Real.sqrt (1 + x) := by
    rw [Real.sqrt_mul (by positivity) (1 + x), Real.sqrt_mul (by positivity) x]
  rw [hfac1, hfac2]
  have hstep1 : (Real.sqrt (1 + a + x) + Real.sqrt (2 * a) * Real.sqrt x) ≤
      Real.sqrt (1 + a) * (1 + Real.sqrt 3 * Real.sqrt x) := by
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
    nlinarith [h1, hmul]
  calc Real.sqrt (1 + a + x) * Real.sqrt (1 + x) +
        Real.sqrt (2 * a) * Real.sqrt x * Real.sqrt (1 + x)
      = (Real.sqrt (1 + a + x) + Real.sqrt (2 * a) * Real.sqrt x) * Real.sqrt (1 + x) := by ring
    _ ≤ Real.sqrt (1 + a) * (1 + Real.sqrt 3 * Real.sqrt x) * Real.sqrt (1 + x) :=
        mul_le_mul_of_nonneg_right hstep1 (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + a) * ((1 + Real.sqrt 3 * Real.sqrt x) * Real.sqrt (1 + x)) := by ring
    _ ≤ Real.sqrt (1 + a) * ((1 + Real.sqrt 3 * Real.sqrt x) * (1 + Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
          (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (1 + a) * (1 + Real.sqrt (2 * x)) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)

/-- **AGS Theorem 4.0.10, (4.0.28)** (exact printed constant, in interpolated-distance form for
arbitrary `0 ≤ T ≤ P.t N`), for `λ > 0` and `U 0 = u₀ ∈ D(φ)`:
`d²_τ(T; u(T)) ≤ (1 + λ |τ|) (1 + √(2 λ P.t N))⁴ |τ| (φ(u₀) − inf φ) e^{-2 λ_τ T}`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_of_pos [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀)
    {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      (1 + lam * P.mesh) * (1 + Real.sqrt (2 * lam * P.t N)) ^ 4 * P.mesh *
        ((φ u₀).toReal - (⨅ v : X, φ v).toReal) * Real.exp (-2 * lamTau lam P * T) := by
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hinf_bot : ⊥ < ⨅ v : X, φ v := hU.bot_lt_iInf_of_pos hlam hlsc hnb hconv hU0d
  have hinf_lt : ⨅ v : X, φ v < ⊤ := (iInf_le φ u₀).trans_lt hu₀
  have hmesh_pos : 0 < P.mesh := P.mesh_pos
  have hmesh : 0 < 1 + lam * P.mesh := by positivity
  have hP : ∀ n, 0 < 1 + lam * P.step n := one_add_mul_step_pos hmesh
  have hmu : lamTau lam P ≤ lam := lamTau_le hmesh
  have hcomp := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM hmu hlsc hnb hconv
    hu₀ hu hu0 hP hU hU0d hT
  have hneg : max (-lam) 0 = 0 := max_eq_right (by linarith)
  have hpos : max lam 0 = lam := max_eq_left hlam.le
  have habs : |lam| = lam := abs_of_pos hlam
  rw [hU0, dist_self, sq, mul_zero, zero_add, hneg, hpos, habs] at hcomp
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero] at hcomp
  have hq_eq : (∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * lam *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) =
      lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hb_eq : (2 * ∫ t in (0 : ℝ)..T, lam * Real.exp (lamTau lam P * t) * interpStepDist P U t) =
      lam * (2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t) := by
    have h1 : (∫ t in (0 : ℝ)..T, lam * Real.exp (lamTau lam P * t) * interpStepDist P U t) =
        lam * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h1]; ring
  rw [hq_eq, hb_eq] at hcomp
  have hR := IsDiscreteSolution.residualSup_le_of_pos hlam hlsc hnb hconv hU hU0d hinf_bot hT hTN
  have hQ := IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_mesh_mul_t_of_pos hlam hlsc hnb
    hconv hU hU0d hinf_bot hT hTN
  have hD := IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_pos hlam hlsc hnb hconv
    hU hU0d hinf_bot hT hTN
  rw [hU0] at hR hQ hD
  set Δ := (φ u₀).toReal - (⨅ v : X, φ v).toReal
  have hΔ_nn : 0 ≤ Δ := by
    have hle := iInf_le φ u₀
    rw [← EReal.coe_toReal hinf_lt.ne hinf_bot.ne',
      ← EReal.coe_toReal hu₀.ne (hnb u₀), EReal.coe_le_coe_iff] at hle
    linarith
  set a := lam * P.mesh
  set x := lam * P.t N
  have ha_nn : 0 ≤ a := by positivity
  have htN_nn : 0 ≤ P.t N := P.t_nonneg N
  have hx_nn : 0 ≤ x := mul_nonneg hlam.le htN_nn
  have hterm1 : residualSup P φ U (lamTau lam P) T +
      lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      P.mesh * Δ * ((1 + a + x) * (1 + x)) := by
    have : P.mesh * (1 + a) * (1 + x) * Δ + lam * P.mesh * P.t N * (1 + x) * Δ =
        P.mesh * Δ * ((1 + a + x) * (1 + x)) := by
      dsimp only [a, x]; ring
    linarith
  have hterm2 : lam * (2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t) ≤
      Real.sqrt (P.mesh * Δ) * Real.sqrt (2 * a * x * (1 + x)) := by
    have h1 := mul_le_mul_of_nonneg_left hD hlam.le
    have h2 : lam * (P.mesh * Real.sqrt (2 * P.t N * (1 + x) * Δ)) =
        Real.sqrt (P.mesh * Δ) * Real.sqrt (2 * a * x * (1 + x)) := by
      have hsq : (lam * (P.mesh * Real.sqrt (2 * P.t N * (1 + x) * Δ))) ^ 2 =
          (Real.sqrt (P.mesh * Δ) * Real.sqrt (2 * a * x * (1 + x))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity),
          Real.sq_sqrt (mul_nonneg hmesh_pos.le hΔ_nn),
          Real.sq_sqrt (by positivity)]
        dsimp only [a, x]; ring
      have hnn1 : 0 ≤ lam * (P.mesh * Real.sqrt (2 * P.t N * (1 + x) * Δ)) := by positivity
      have hr : 0 ≤ Real.sqrt (P.mesh * Δ) * Real.sqrt (2 * a * x * (1 + x)) := by positivity
      nlinarith [sq_nonneg (lam * (P.mesh * Real.sqrt (2 * P.t N * (1 + x) * Δ)) -
        Real.sqrt (P.mesh * Δ) * Real.sqrt (2 * a * x * (1 + x)))]
    linarith
  have hcomb : Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      Real.sqrt (P.mesh * Δ) * (Real.sqrt (1 + a) * (1 + Real.sqrt (2 * x)) ^ 2) := by
    have hs1 : Real.sqrt (residualSup P φ U (lamTau lam P) T +
        lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
          ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) ≤
        Real.sqrt (P.mesh * Δ) * Real.sqrt ((1 + a + x) * (1 + x)) := by
      rw [← Real.sqrt_mul (mul_nonneg hmesh_pos.le hΔ_nn)]
      exact Real.sqrt_le_sqrt hterm1
    have halg := mul_le_mul_of_nonneg_left (sqrt_add_le_pos_err_const ha_nn hx_nn)
      (Real.sqrt_nonneg (P.mesh * Δ))
    linarith
  have hsq : (Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T)) ^ 2 ≤
      (Real.sqrt (P.mesh * Δ) * (Real.sqrt (1 + a) * (1 + Real.sqrt (2 * x)) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hcomb 2
  rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    Real.sq_sqrt (P.affineInterp_nonneg (fun _ => sq_nonneg _) T),
    Real.sq_sqrt (mul_nonneg hmesh_pos.le hΔ_nn),
    Real.sq_sqrt (by linarith)] at hsq
  have hexp_mul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * lamTau lam P * T)).le
  have hcancel : Real.exp (2 * (lamTau lam P * T)) *
      P.affineInterp (fun k => dist (U k) (u T) ^ 2) T *
      Real.exp (-2 * lamTau lam P * T) =
      P.affineInterp (fun k => dist (U k) (u T) ^ 2) T := by
    rw [mul_right_comm, ← Real.exp_add]
    have : 2 * (lamTau lam P * T) + -2 * lamTau lam P * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel] at hexp_mul
  have h4 : ((1 + Real.sqrt (2 * x)) ^ 2) ^ 2 = (1 + Real.sqrt (2 * lam * P.t N)) ^ 4 := by
    have : 2 * x = 2 * lam * P.t N := by dsimp only [x]; ring
    rw [this]; ring
  rw [h4] at hexp_mul
  calc _ ≤ P.mesh * Δ * ((1 + a) * (1 + Real.sqrt (2 * lam * P.t N)) ^ 4) *
        Real.exp (-2 * lamTau lam P * T) := hexp_mul
    _ = (1 + lam * P.mesh) * (1 + Real.sqrt (2 * lam * P.t N)) ^ 4 * P.mesh * Δ *
        Real.exp (-2 * lamTau lam P * T) := by dsimp only [a]; ring

/-- **AGS Theorem 4.0.10, (4.0.28)** (exact printed constant), at every node `T = P.t N`:
`d²(U^N, u(T)) ≤ (1 + λ |τ|) (1 + √(2 λ T))⁴ |τ| (φ(u₀) − inf φ) e^{-2 λ_τ T}`. -/
theorem IsDiscreteSolution.dist_sq_le_of_pos [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤
      (1 + lam * P.mesh) * (1 + Real.sqrt (2 * lam * P.t N)) ^ 4 * P.mesh *
        ((φ u₀).toReal - (⨅ v : X, φ v).toReal) * Real.exp (-2 * lamTau lam P * P.t N) := by
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_of_pos hlam hlsc hnb hconv
    hu₀ hu hu0 hU hU0 (P.t_nonneg N) le_rfl
  rwa [P.affineInterp_t] at h

/-- **AGS Theorem 4.0.10, (4.0.29)** (corrected constant, in interpolated-distance form for
arbitrary `0 ≤ T ≤ P.t N`), for `λ > 0` and `U 0 = u₀ ∈ D(|∂φ|)`:
`d²_τ(T; u(T)) ≤ (√(1 + 2 λ P.t N) + √2 λ P.t N)² (|τ|² / 2) |∂φ|²(u₀) e^{-2 λ_τ T}`. -/
theorem IsDiscreteSolution.affineInterp_dist_sq_le_slope_of_pos [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀)
    {T : ℝ} {N : ℕ} (hT : 0 ≤ T) (hTN : T ≤ P.t N) :
    P.affineInterp (fun k => dist (U k) (u T) ^ 2) T ≤
      (Real.sqrt (1 + 2 * lam * P.t N) + Real.sqrt 2 * lam * P.t N) ^ 2 *
        (P.mesh ^ 2 / 2) * (metricSlope φ u₀).toReal ^ 2 * Real.exp (-2 * lamTau lam P * T) := by
  have hU0d : U 0 ∈ dom φ := by rw [hU0]; exact hu₀
  have hfin0 : metricSlope φ (U 0) ≠ ⊤ := by rw [hU0]; exact hfin
  have hmesh_pos : 0 < P.mesh := P.mesh_pos
  have hmesh : 0 < 1 + lam * P.mesh := by positivity
  have hP : ∀ n, 0 < 1 + lam * P.step n := one_add_mul_step_pos hmesh
  have hmu : lamTau lam P ≤ lam := lamTau_le hmesh
  have hcomp := IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM hmu hlsc hnb hconv
    hu₀ hu hu0 hP hU hU0d hT
  have hneg : max (-lam) 0 = 0 := max_eq_right (by linarith)
  have hpos : max lam 0 = lam := max_eq_left hlam.le
  have habs : |lam| = lam := abs_of_pos hlam
  rw [hU0, dist_self, sq, mul_zero, zero_add, hneg, hpos, habs] at hcomp
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero] at hcomp
  have hq_eq : (∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) * lam *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) =
      lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hb_eq : (2 * ∫ t in (0 : ℝ)..T, lam * Real.exp (lamTau lam P * t) * interpStepDist P U t) =
      lam * (2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t) := by
    have h1 : (∫ t in (0 : ℝ)..T, lam * Real.exp (lamTau lam P * t) * interpStepDist P U t) =
        lam * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [h1]; ring
  rw [hq_eq, hb_eq] at hcomp
  have hR := IsDiscreteSolution.residualSup_le_slope_of_pos hlam hlsc hnb hconv hU hU0d hfin0 hT hTN
  have hQ := IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_slope_of_pos hlam hlsc hnb hconv
    hU hU0d hfin0 hT hTN
  have hD := IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_slope_of_pos hlam hlsc hnb
    hconv hU hU0d hfin0 hT hTN
  rw [hU0] at hR hQ hD
  set s := (metricSlope φ u₀).toReal
  have hs_nn : 0 ≤ s := EReal.toReal_nonneg (metricSlope_nonneg φ u₀)
  set x := lam * P.t N
  have hx_nn : 0 ≤ x := mul_nonneg hlam.le (P.t_nonneg N)
  have hterm1 : residualSup P φ U (lamTau lam P) T +
      lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2) ≤
      (Real.sqrt (1 + 2 * x) * (P.mesh / Real.sqrt 2) * s) ^ 2 := by
    have hsq_eq : (Real.sqrt (1 + 2 * x) * (P.mesh / Real.sqrt 2) * s) ^ 2 =
        P.mesh ^ 2 / 2 * (1 + x) * s ^ 2 + lam / 2 * P.mesh ^ 2 * P.t N * s ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by norm_num)]
      dsimp only [x]; ring
    linarith
  have hsqrt1 : Real.sqrt (residualSup P φ U (lamTau lam P) T +
      lam * ∫ t in (0 : ℝ)..T, Real.exp (2 * lamTau lam P * t) *
        ((1 - P.ell t) * dist (P.interp U t) (P.delayed U t) ^ 2)) ≤
      Real.sqrt (1 + 2 * x) * (P.mesh / Real.sqrt 2) * s := by
    calc _ ≤ Real.sqrt ((Real.sqrt (1 + 2 * x) * (P.mesh / Real.sqrt 2) * s) ^ 2) :=
          Real.sqrt_le_sqrt hterm1
      _ = _ := Real.sqrt_sq (by positivity)
  have hterm2 : lam * (2 * ∫ t in (0 : ℝ)..T, Real.exp (lamTau lam P * t) * interpStepDist P U t) ≤
      (Real.sqrt 2 * x) * (P.mesh / Real.sqrt 2) * s := by
    have h1 := mul_le_mul_of_nonneg_left hD hlam.le
    have h2 : (Real.sqrt 2 * x) * (P.mesh / Real.sqrt 2) * s = lam * (P.t N * P.mesh * s) := by
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      dsimp only [x]; field_simp [hne]
    linarith
  have hcomb : Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T) ≤
      (Real.sqrt (1 + 2 * x) + Real.sqrt 2 * x) * (P.mesh / Real.sqrt 2) * s := by
    linarith
  have hsq : (Real.exp (lamTau lam P * T) *
      Real.sqrt (P.affineInterp (fun k => dist (U k) (u T) ^ 2) T)) ^ 2 ≤
      ((Real.sqrt (1 + 2 * x) + Real.sqrt 2 * x) * (P.mesh / Real.sqrt 2) * s) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hcomb 2
  rw [mul_pow, mul_pow, mul_pow, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    Real.sq_sqrt (P.affineInterp_nonneg (fun _ => sq_nonneg _) T),
    Real.sq_sqrt (by norm_num)] at hsq
  have hexp_mul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * lamTau lam P * T)).le
  have hcancel : Real.exp (2 * (lamTau lam P * T)) *
      P.affineInterp (fun k => dist (U k) (u T) ^ 2) T *
      Real.exp (-2 * lamTau lam P * T) =
      P.affineInterp (fun k => dist (U k) (u T) ^ 2) T := by
    rw [mul_right_comm, ← Real.exp_add]
    have : 2 * (lamTau lam P * T) + -2 * lamTau lam P * T = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hcancel] at hexp_mul
  calc _ ≤ (Real.sqrt (1 + 2 * x) + Real.sqrt 2 * x) ^ 2 * (P.mesh ^ 2 / 2) * s ^ 2 *
        Real.exp (-2 * lamTau lam P * T) := hexp_mul
    _ = (Real.sqrt (1 + 2 * lam * P.t N) + Real.sqrt 2 * lam * P.t N) ^ 2 *
        (P.mesh ^ 2 / 2) * s ^ 2 * Real.exp (-2 * lamTau lam P * T) := by
        rw [show 1 + 2 * x = 1 + 2 * lam * P.t N by dsimp only [x]; ring]
        dsimp only [x]; ring

/-- **AGS Theorem 4.0.10, (4.0.29)** (corrected constant), at every node `T = P.t N`:
`d²(U^N, u(T)) ≤ (√(1 + 2 λ T) + √2 λ T)² (|τ|² / 2) |∂φ|²(u₀) e^{-2 λ_τ T}`. -/
theorem IsDiscreteSolution.dist_sq_le_slope_of_pos [CompleteSpace X]
    {lam : ℝ} (hlam : 0 < lam) {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hfin : metricSlope φ u₀ ≠ ⊤) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 = u₀) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤
      (Real.sqrt (1 + 2 * lam * P.t N) + Real.sqrt 2 * lam * P.t N) ^ 2 *
        (P.mesh ^ 2 / 2) * (metricSlope φ u₀).toReal ^ 2 *
        Real.exp (-2 * lamTau lam P * P.t N) := by
  have h := IsDiscreteSolution.affineInterp_dist_sq_le_slope_of_pos hlam hlsc hnb hconv
    hu₀ hfin hu hu0 hU hU0 (P.t_nonneg N) le_rfl
  rwa [P.affineInterp_t] at h

end LambdaPos

end GradientFlows
