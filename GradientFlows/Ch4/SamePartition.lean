module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 4.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch4.Interpolation
public import GradientFlows.Ch2.SlopeDuality

/-!
# AGS Lemma 4.2.4: two discrete solutions on the same partition

Formalises `AGS-4.2.4` (pp. 92–93, (4.2.12)).

* `IsDiscreteSolution.dist_sq_step_le` : the one-step estimate
  `(1 + λτ) d²(Vⁿ⁺¹, Uⁿ⁺¹) − d²(Uⁿ, Vⁿ)/(1 + λτ) ≤ 2τ (φ(Vⁿ) − φ(Vⁿ⁺¹))` for `λτ ∈ (−1, 0]`.
* `IsDiscreteSolution.exp_dist_sq_le` : **(4.2.12), second inequality**:
  `e^{2λ_τ t_N} d²(U^N, V^N) ≤ d²(U⁰, V⁰) + 2|τ| (φ(V⁰) − φ(V^N))`.
* `IsDiscreteSolution.exp_dist_sq_interp_le` : **(4.2.12)** at a time `T ∈ (t_{N−1}, t_N]`.
-/

@[expose] public section

namespace GradientFlows

open Set Filter Topology EVIPaper.Sec2

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal} {lam : ℝ}

/-- An elementary inequality: for `ε < 1`, `ε (a + b)² ≤ a² + ε/(1 − ε) b²`. -/
theorem eps_mul_add_sq_le {ε a b : ℝ} (hε1 : ε < 1) :
    ε * (a + b) ^ 2 ≤ a ^ 2 + ε / (1 - ε) * b ^ 2 := by
  have h1 : 0 < 1 - ε := by linarith
  have key : ε * (1 - ε) * (a + b) ^ 2 ≤ (1 - ε) * a ^ 2 + ε * b ^ 2 := by
    nlinarith [sq_nonneg ((1 - ε) * a - ε * b)]
  have : ε * (a + b) ^ 2 * (1 - ε) ≤ (a ^ 2 + ε / (1 - ε) * b ^ 2) * (1 - ε) := by
    have : (a ^ 2 + ε / (1 - ε) * b ^ 2) * (1 - ε) = (1 - ε) * a ^ 2 + ε * b ^ 2 := by
      field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_right this h1

/-- **The one-step estimate in the proof of AGS Lemma 4.2.4.** Let `U, V` be discrete solutions on
the same partition, with `U⁰ ∈ cl D(φ)`, `V⁰ ∈ D(φ)`, and let `λ ≤ 0`, `1 + λτ_k > 0` for all `k`.
Then with `τ = τ_{n+1}`:
`(1 + λτ) d²(Uⁿ⁺¹, Vⁿ⁺¹) ≤ d²(Uⁿ, Vⁿ)/(1 + λτ) + 2τ (φ(Vⁿ) − φ(Vⁿ⁺¹))`. -/
theorem IsDiscreteSolution.dist_sq_step_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hlam : lam ≤ 0) (hP : ∀ n, 0 < 1 + lam * P.step n) {U V : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hV : IsDiscreteSolution φ 2 P V)
    (hU0 : U 0 ∈ closure (dom φ)) (hV0 : V 0 ∈ dom φ) (n : ℕ) :
    (1 + lam * P.step n) * dist (U (n + 1)) (V (n + 1)) ^ 2 ≤
      dist (U n) (V n) ^ 2 / (1 + lam * P.step n) +
        2 * P.step n * ((φ (V n)).toReal - (φ (V (n + 1))).toReal) := by
  have hτ := P.step_pos n
  have hc := hP n
  have hVn : V n ∈ dom φ := by
    rcases n with _ | m
    · exact hV0
    · exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hV (subset_closure hV0) m).2
  have hUn1 : U (n + 1) ∈ dom φ :=
    (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hU hU0 n).2
  -- (4.1.3) for `U` with the test point `Vⁿ`, and for `V` with the test point `Uⁿ⁺¹`
  have h1 := IsDiscreteSolution.variational_ineq hlsc hnb hconv hP hU hU0 n hVn
  have h2 := IsDiscreteSolution.variational_ineq hlsc hnb hconv hP hV (subset_closure hV0) n hUn1
  set τ := P.step n
  set a := dist (U (n + 1)) (V (n + 1)) ^ 2
  set a0 := dist (U n) (V n) ^ 2
  set x := dist (U (n + 1)) (V n) ^ 2
  have h1' : x - a0 + lam * τ * x ≤
      2 * τ * ((φ (V n)).toReal - (φ (U (n + 1))).toReal) - dist (U (n + 1)) (U n) ^ 2 := by
    have key := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * τ)
    have l : 2 * τ * ((dist (U (n + 1)) (V n) ^ 2 - dist (U n) (V n) ^ 2) / (2 * τ) +
        lam / 2 * dist (U (n + 1)) (V n) ^ 2) = x - a0 + lam * τ * x := by
      simp only [x, a0]; field_simp
    have r : 2 * τ * ((φ (V n)).toReal - (φ (U (n + 1))).toReal -
        dist (U (n + 1)) (U n) ^ 2 / (2 * τ)) =
        2 * τ * ((φ (V n)).toReal - (φ (U (n + 1))).toReal) - dist (U (n + 1)) (U n) ^ 2 := by
      field_simp
    linarith
  have h2' : a - dist (V n) (U (n + 1)) ^ 2 + lam * τ * a ≤
      2 * τ * ((φ (U (n + 1))).toReal - (φ (V (n + 1))).toReal) -
        dist (V (n + 1)) (V n) ^ 2 := by
    have key := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * τ)
    have l : 2 * τ * ((dist (V (n + 1)) (U (n + 1)) ^ 2 - dist (V n) (U (n + 1)) ^ 2) / (2 * τ) +
        lam / 2 * dist (V (n + 1)) (U (n + 1)) ^ 2) =
        a - dist (V n) (U (n + 1)) ^ 2 + lam * τ * a := by
      simp only [a]; rw [dist_comm (V (n + 1)) (U (n + 1))]; field_simp
    have r : 2 * τ * ((φ (U (n + 1))).toReal - (φ (V (n + 1))).toReal -
        dist (V (n + 1)) (V n) ^ 2 / (2 * τ)) =
        2 * τ * ((φ (U (n + 1))).toReal - (φ (V (n + 1))).toReal) -
          dist (V (n + 1)) (V n) ^ 2 := by
      field_simp
    linarith
  rw [dist_comm (V n) (U (n + 1))] at h2'
  -- the splitting `−λτ d²(Uⁿ⁺¹, Vⁿ) ≤ d²(Uⁿ⁺¹, Uⁿ) − λτ/(1 + λτ) d²(Uⁿ, Vⁿ)`
  set ε := -(lam * τ)
  have hε0 : 0 ≤ ε := by have := mul_nonpos_of_nonpos_of_nonneg hlam hτ.le; linarith
  have hε1 : ε < 1 := by linarith
  have htri : dist (U (n + 1)) (V n) ≤ dist (U (n + 1)) (U n) + dist (U n) (V n) :=
    dist_triangle _ _ _
  have hsplit : ε * x ≤ dist (U (n + 1)) (U n) ^ 2 + ε / (1 - ε) * a0 := by
    have hsq : x ≤ (dist (U (n + 1)) (U n) + dist (U n) (V n)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    exact (mul_le_mul_of_nonneg_left hsq hε0).trans (eps_mul_add_sq_le hε1)
  have hdV := sq_nonneg (dist (V (n + 1)) (V n))
  have h1ε : 1 - ε = 1 + lam * τ := by simp [ε]
  rw [h1ε] at hsplit
  -- combine
  have hsum : (1 + lam * τ) * a ≤ a0 + ε / (1 + lam * τ) * a0 +
      2 * τ * ((φ (V n)).toReal - (φ (V (n + 1))).toReal) := by
    simp only [ε] at hsplit ⊢; nlinarith
  have hfrac : a0 + ε / (1 + lam * τ) * a0 = a0 / (1 + lam * τ) := by
    simp only [ε]; field_simp; ring
  linarith

/-- **AGS (4.2.12), second inequality.** Under the assumptions of
`IsDiscreteSolution.dist_sq_step_le` with `1 + λ|τ| > 0`, for every `N`:
`e^{2λ_τ t_N} d²(U^N, V^N) ≤ d²(U⁰, V⁰) + 2|τ| (φ(V⁰) − φ(V^N))`. -/
theorem IsDiscreteSolution.exp_dist_sq_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hlam : lam ≤ 0) (hmesh : 0 < 1 + lam * P.mesh) {U V : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hV : IsDiscreteSolution φ 2 P V)
    (hU0 : U 0 ∈ closure (dom φ)) (hV0 : V 0 ∈ dom φ) (N : ℕ) :
    Real.exp (2 * lamTau lam P * P.t N) * dist (U N) (V N) ^ 2 ≤
      dist (U 0) (V 0) ^ 2 + 2 * P.mesh * ((φ (V 0)).toReal - (φ (V N)).toReal) := by
  have hP : ∀ n, 0 < 1 + lam * P.step n := fun n => by
    have := P.step_le_mesh n
    nlinarith
  have hlt : lamTau lam P ≤ 0 :=
    ((lamTau_le_log_div_step hmesh 0).1.trans (lamTau_le_log_div_step hmesh 0).2).trans hlam
  -- the energies of `V` decrease
  have hVdom : ∀ n, V n ∈ dom φ := fun n => by
    rcases n with _ | m
    · exact hV0
    · exact (IsDiscreteSolution.mem_closure_dom hlsc hnb hconv hP hV (subset_closure hV0) m).2
  have hdec : ∀ n, (φ (V (n + 1))).toReal ≤ (φ (V n)).toReal := fun n => by
    have h := hV n (V n)
    rw [mmFunctionalP_self φ two_pos, mmFunctionalP_two_eq_coe hnb (hVdom (n + 1))] at h
    have hφ : φ (V n) = ((φ (V n)).toReal : EReal) :=
      (EReal.coe_toReal (EVIPaper.Sec2.mem_dom.1 (hVdom n)).ne (hnb _)).symm
    rw [hφ] at h
    have := EReal.coe_le_coe_iff.1 h
    nlinarith [sq_nonneg (dist (V n) (V (n + 1))), P.step_pos n,
      div_nonneg (sq_nonneg (dist (V n) (V (n + 1)))) (by linarith [P.step_pos n] :
        (0 : ℝ) ≤ 2 * P.step n)]
  induction N with
  | zero => simp
  | succ n ih =>
    have hτ := P.step_pos n
    have hc := hP n
    have hstep := IsDiscreteSolution.dist_sq_step_le hlsc hnb hconv hlam hP hU hV hU0 hV0 n
    set L := lamTau lam P
    have hinv := inv_one_add_le_exp_neg_lamTau hmesh n
    -- `1/(1 + λτ) ≤ e^{−Lτ}`, so `(1 + λτ) ≥ e^{Lτ}`
    have hE : Real.exp (L * P.step n) ≤ 1 + lam * P.step n := by
      have h' : Real.exp (L * P.step n) * (1 + lam * P.step n)⁻¹ ≤ 1 := by
        calc _ ≤ Real.exp (L * P.step n) * Real.exp (-(L * P.step n)) :=
              mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      rwa [mul_inv_le_iff₀ hc, one_mul] at h'
    have hEpos := Real.exp_pos (L * P.step n)
    set a := dist (U (n + 1)) (V (n + 1)) ^ 2
    set a0 := dist (U n) (V n) ^ 2
    set Δ := (φ (V n)).toReal - (φ (V (n + 1))).toReal
    have hΔ : 0 ≤ Δ := by linarith [hdec n]
    have ha0 : 0 ≤ a0 := sq_nonneg _
    have ha : 0 ≤ a := sq_nonneg _
    -- `e^{2L t_{n+1}} a ≤ e^{2L t_n} a0 + 2 τ Δ e^{L(2 t_n + τ)}`
    have hstep' : Real.exp (L * P.step n) * a ≤
        a0 * Real.exp (-(L * P.step n)) + 2 * P.step n * Δ := by
      have h1 : Real.exp (L * P.step n) * a ≤ (1 + lam * P.step n) * a :=
        mul_le_mul_of_nonneg_right hE ha
      have h2 : a0 / (1 + lam * P.step n) ≤ a0 * Real.exp (-(L * P.step n)) := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv ha0
      linarith
    have htn : P.t (n + 1) = P.t n + P.step n := P.t_succ n
    have hexp1 : Real.exp (2 * L * P.t (n + 1)) =
        Real.exp (2 * L * P.t n + L * P.step n) * Real.exp (L * P.step n) := by
      rw [← Real.exp_add, htn]; ring_nf
    have hexp2 : Real.exp (2 * L * P.t n + L * P.step n) * Real.exp (-(L * P.step n)) =
        Real.exp (2 * L * P.t n) := by rw [← Real.exp_add]; ring_nf
    have hexp3 : Real.exp (2 * L * P.t n + L * P.step n) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := P.t_nonneg n
      nlinarith
    have hmain : Real.exp (2 * L * P.t (n + 1)) * a ≤
        Real.exp (2 * L * P.t n) * a0 + 2 * P.step n * Δ := by
      have hpos := Real.exp_pos (2 * L * P.t n + L * P.step n)
      have := mul_le_mul_of_nonneg_left hstep' hpos.le
      rw [hexp1]
      calc _ = Real.exp (2 * L * P.t n + L * P.step n) * (Real.exp (L * P.step n) * a) := by ring
        _ ≤ Real.exp (2 * L * P.t n + L * P.step n) *
            (a0 * Real.exp (-(L * P.step n)) + 2 * P.step n * Δ) := this
        _ = Real.exp (2 * L * P.t n) * a0 +
            Real.exp (2 * L * P.t n + L * P.step n) * (2 * P.step n * Δ) := by
          rw [mul_add, ← hexp2]; ring
        _ ≤ _ := by
          have : 0 ≤ 2 * P.step n * Δ := by positivity
          nlinarith
    have hmesh_step : 2 * P.step n * Δ ≤ 2 * P.mesh * Δ :=
      mul_le_mul_of_nonneg_right (by linarith [P.step_le_mesh n]) hΔ
    have : Real.exp (2 * L * P.t n) * a0 ≤
        dist (U 0) (V 0) ^ 2 + 2 * P.mesh * ((φ (V 0)).toReal - (φ (V n)).toReal) := ih
    simp only [Δ] at hmesh_step
    nlinarith

/-- **AGS (4.2.12).** For `T ∈ (t_{N−1}, t_N]` (`N ≥ 1`):
`e^{2λ_τ(T + |τ|)} d²(U_τ(T), V_τ(T)) ≤ e^{2λ_τ t_N} d²(U^N, V^N) ≤ d²(U⁰, V⁰) + 2|τ| (φ(V⁰) − φ(V^N))`. -/
theorem IsDiscreteSolution.exp_dist_sq_interp_le {P : Partition}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctionalAllBases φ lam)
    (hlam : lam ≤ 0) (hmesh : 0 < 1 + lam * P.mesh) {U V : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hV : IsDiscreteSolution φ 2 P V)
    (hU0 : U 0 ∈ closure (dom φ)) (hV0 : V 0 ∈ dom φ) {N : ℕ} {T : ℝ}
    (hT : T ∈ Ioc (P.t N) (P.t (N + 1))) :
    Real.exp (2 * lamTau lam P * (T + P.mesh)) * dist (P.interp U T) (P.interp V T) ^ 2 ≤
        Real.exp (2 * lamTau lam P * P.t (N + 1)) * dist (U (N + 1)) (V (N + 1)) ^ 2 ∧
      Real.exp (2 * lamTau lam P * P.t (N + 1)) * dist (U (N + 1)) (V (N + 1)) ^ 2 ≤
        dist (U 0) (V 0) ^ 2 + 2 * P.mesh * ((φ (V 0)).toReal - (φ (V (N + 1))).toReal) := by
  refine ⟨?_, IsDiscreteSolution.exp_dist_sq_le hlsc hnb hconv hlam hmesh hU hV hU0 hV0 (N + 1)⟩
  rw [Partition.interp_of_mem_Ioc U hT, Partition.interp_of_mem_Ioc V hT]
  have hlt : lamTau lam P ≤ 0 :=
    ((lamTau_le_log_div_step hmesh 0).1.trans (lamTau_le_log_div_step hmesh 0).2).trans hlam
  have hle : P.t (N + 1) ≤ T + P.mesh := by
    rw [P.t_succ]; linarith [hT.1, P.step_le_mesh N]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  nlinarith

end GradientFlows
