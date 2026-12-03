module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch4.Comparison
public import GradientFlows.Ch4.ResidualIntegrals
public import GradientFlows.Ch2.APrioriBounds
public import GradientFlows.Ch4.SamePartition

/-!
# Convergence of the discrete solutions for initial data of finite energy

AGS §4.2.1, Theorem 4.2.2 and Corollary 4.2.3 (pp. 91–92), for `p = 2` and the metric topology.
Families of partitions are sequences `Pₖ` with mesh `→ 0`.

* `dist_interp_le_sqrt_bilinearDistSq`, `dist_node_le_sqrt_bilinearDistSq` : the piecewise
  constant interpolants are within the step lengths of `d_{τη}(t, t)`.
* `IsDiscreteSolution.comparison_terms_le` : Lemma 4.2.1 bounds the terms of (4.1.26).
* `IsDiscreteSolution.drop_le_apriori` : (4.2.8), energy part, from Lemma 3.2.2.
* `IsDiscreteSolution.dist_interp_le` : the explicit Cauchy estimate behind (4.2.9), `λ ≤ 0`.
* `exists_dist_interp_le_of_families` : two families with the same initial limit.
* **Theorem 4.2.2**, for every `λ` (through `λ ∧ 0`): `tendstoUniformlyOn_interp` (uniform
  convergence on bounded intervals), `eq_of_tendsto_interp` (independence of the data),
  `exists_isMM` (the limit is a minimizing movement with `u(0) = u₀`, and every family satisfying
  (4.2.7) converges to it), `IsMM.eq_of_isMM` (uniqueness among minimizing movements starting from
  `u₀`). `exists_isDiscreteSolution_of_convex` builds the discrete solutions (Theorem 4.1.2 (i)).
* **Corollary 4.2.3**, at the nodes `T = t_N`: `IsDiscreteSolution.dist_sq_le_of_isMM` ((4.2.10),
  `λ = 0`) and `IsDiscreteSolution.exp_dist_le_of_isMM` ((4.2.11), `λ ≤ 0`).
* **Corollary 4.2.5** (`u₀ ∈ cl D(φ)`, data in `cl D(φ)`, any `λ`):
  `tendstoUniformlyOn_interp_of_closure`, `eq_of_tendsto_interp_of_closure`,
  `exists_isMM_of_closure`; the comparison with data of finite energy is `exists_family_near`
  (Lemma 4.2.4 with `λ_τ ≥ 2λ`, `two_mul_le_lamTau`), the core estimate
  `exists_dist_interp_lt_of_closure`.

* **Proposition 4.3.1**, `λ ≤ 0`: `dist_le_exp_of_tendsto_interp` (limits of families with data
  in `cl D(φ)`), `IsMM.dist_le_exp` (minimizing movements from `D(φ)`); supporting
  `exp_dist_le_of_tendsto_interp_dom` ((4.2.12) in the limit) and `tendsto_lamTau`.

Uniqueness uses `u(0) = u₀`, which Definition 2.0.6 does not impose by itself: there the initial
data need only satisfy `φ(U_τ⁰) → φ(u₀)` with `d(U_τ⁰, u₀)` bounded.
-/
@[expose] public section

namespace GradientFlows

open Set Filter Topology MeasureTheory EVIPaper.Sec2

section Corner

variable {X : Type*} [MetricSpace X]

private theorem le_affine {x y a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ x + a * (y - x) := by nlinarith

/-- A positive time lies in a cell `(t_n, t_{n+1}]` with `n < N` whenever `t ≤ t_N`. -/
theorem Partition.exists_cell (P : Partition) {t : ℝ} (ht : 0 < t) {N : ℕ} (htN : t ≤ P.t N) :
    ∃ n, n < N ∧ t ∈ Ioc (P.t n) (P.t (n + 1)) := by
  have hpos : 0 < P.index t := Nat.pos_of_ne_zero fun h =>
    not_le.2 ht (P.index_eq_zero_iff.1 h)
  obtain ⟨k, hk⟩ : ∃ k, P.index t = k + 1 := ⟨P.index t - 1, by omega⟩
  have hmem := Partition.mem_Ioc_index_of_pos P ht
  rw [hk, Nat.add_sub_cancel] at hmem
  have hle := P.index_le_of_le_t htN
  exact ⟨k, by omega, hmem⟩

/-- On `(t_n, t_{n+1}] ∩ (s_m, s_{m+1}]`,
`d(Ū_τ(t), V̄_η(t)) ≤ d_{τη}(t, t) + d(Uⁿ, Uⁿ⁺¹) + d(Vᵐ, Vᵐ⁺¹)`. -/
theorem dist_interp_le_sqrt_bilinearDistSq (P Q : Partition) (U V : ℕ → X) {n m : ℕ} {t : ℝ}
    (htP : t ∈ Ioc (P.t n) (P.t (n + 1))) (htQ : t ∈ Ioc (Q.t m) (Q.t (m + 1))) :
    dist (P.interp U t) (Q.interp V t) ≤
      Real.sqrt (bilinearDistSq P Q U V t t) + dist (U n) (U (n + 1)) +
        dist (V m) (V (m + 1)) := by
  rw [P.interp_of_mem_Ioc U htP, Q.interp_of_mem_Ioc V htQ]
  set δP := dist (U n) (U (n + 1))
  set δQ := dist (V m) (V (m + 1))
  set e := dist (U (n + 1)) (V (m + 1)) - δP - δQ with he_def
  rcases le_or_gt e 0 with he | he
  · have := Real.sqrt_nonneg (bilinearDistSq P Q U V t t); linarith
  have hδP : dist (U (n + 1)) (U n) = δP := dist_comm _ _
  have hδQ : dist (V m) (V (m + 1)) = δQ := rfl
  have hcorner : ∀ i j, dist (U (n + 1)) (U i) ≤ δP → dist (V j) (V (m + 1)) ≤ δQ →
      e ^ 2 ≤ dist (U i) (V j) ^ 2 := fun i j hi hj => by
    have h4 := dist_triangle4 (U (n + 1)) (U i) (V j) (V (m + 1))
    have : e ≤ dist (U i) (V j) := by linarith
    nlinarith
  have hP0 : dist (U (n + 1)) (U n) ≤ δP := hδP.le
  have hP1 : dist (U (n + 1)) (U (n + 1)) ≤ δP := by rw [dist_self]; exact dist_nonneg
  have hQ0 : dist (V m) (V (m + 1)) ≤ δQ := le_rfl
  have hQ1 : dist (V (m + 1)) (V (m + 1)) ≤ δQ := by rw [dist_self]; exact dist_nonneg
  have ha := P.ell_mem_Icc htP
  have hb := Q.ell_mem_Icc htQ
  rw [P.ell_of_mem_Ioc htP] at ha
  rw [Q.ell_of_mem_Ioc htQ] at hb
  have hbil : e ^ 2 ≤ bilinearDistSq P Q U V t t := by
    simp only [bilinearDistSq, Q.affineInterp_of_mem_Ioc _ htQ, P.affineInterp_of_mem_Ioc _ htP]
    exact le_affine hb.1 hb.2
      (le_affine ha.1 ha.2 (hcorner _ _ hP0 hQ0) (hcorner _ _ hP1 hQ0))
      (le_affine ha.1 ha.2 (hcorner _ _ hP0 hQ1) (hcorner _ _ hP1 hQ1))
  have := (Real.abs_le_sqrt hbil)
  rw [abs_of_pos he] at this
  linarith

end Corner

section Terms

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- **The terms of (4.1.26) under Lemma 4.2.1** (the step to (4.2.9)), for `λ ≤ 0` and
`0 ≤ t ≤ t_N`, with `drop = φ(U⁰) − φ(U^N)`:
`R̄_τ(t) + ∫_0^t |λ| e^{2λr} 𝒟_τ² ≤ |τ| drop`, `∫_0^t |λ| e^{λr} 𝒟_τ ≤ |τ| √(|λ| drop / 3)`, and
`d(Uⁿ, Uⁿ⁺¹)² ≤ 2 |τ| drop` for `n < N`. -/
theorem IsDiscreteSolution.comparison_terms_le (hnb : NeverBot φ) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {lam : ℝ} (hlam : lam ≤ 0)
    (hadm : ∀ n, 0 ≤ 1 + lam * P.step n) {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ P.t N) :
    residualSup P φ U lam t +
        ∫ r in (0 : ℝ)..t, |lam| * (Real.exp (2 * lam * r) * interpStepDist P U r ^ 2) ≤
      P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal) ∧
    ∫ r in (0 : ℝ)..t, |lam| * (Real.exp (lam * r) * interpStepDist P U r) ≤
      P.mesh * Real.sqrt (|lam| / 3 * ((φ (U 0)).toReal - (φ (U N)).toReal)) ∧
    ∀ n < N, dist (U n) (U (n + 1)) ^ 2 ≤ 2 * P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal) := by
  obtain ⟨h1, h2, h3⟩ := hU.residual_integral_bounds hnb h0 hlam hadm ht htN
  set drop := (φ (U 0)).toReal - (φ (U N)).toReal with hdrop
  -- the energy sum
  have hsum := discrete_energy_sum hnb (p := 2) two_pos hU h0 N
  have hterm : ∀ k, 0 ≤ coeffP 2 (P.step k) * dist (U k) (U (k + 1)) ^ (2 : ℝ) := fun k =>
    mul_nonneg (div_nonneg (Real.rpow_nonneg (P.step_pos k).le _) two_pos.le)
      (Real.rpow_nonneg dist_nonneg _)
  have hdrop0 : 0 ≤ drop := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range N) => hterm k
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- residual part
    have hR := residualSup_le_integral_posPart P φ U lam ht
    have hiR : IntervalIntegrable (fun r => Real.exp (2 * lam * r) * max (residual P φ U r) 0)
        volume 0 t := by
      have hi := intervalIntegrable_exp_mul_residual P φ U (2 * lam) ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi ⊢
      refine IntegrableOn.congr_fun (hi.sup integrableOn_zero) (fun r _ => ?_) measurableSet_Ioc
      simp only [Pi.sup_apply]
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
    have hiD : IntervalIntegrable
        (fun r => |lam| * (Real.exp (2 * lam * r) * interpStepDist P U r ^ 2)) volume 0 t :=
      (intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lam) ht).const_mul _
    have hadd := intervalIntegral.integral_add hiR hiD
    have hcongr : ∫ r in (0 : ℝ)..t, (Real.exp (2 * lam * r) * max (residual P φ U r) 0 +
          |lam| * (Real.exp (2 * lam * r) * interpStepDist P U r ^ 2)) =
        ∫ r in (0 : ℝ)..t, Real.exp (2 * lam * r) *
          (max (residual P φ U r) 0 + |lam| * interpStepDist P U r ^ 2) :=
      intervalIntegral.integral_congr fun r _ => by ring
    rw [hcongr] at hadd
    linarith
  · -- defect part
    have hcongr : ∫ r in (0 : ℝ)..t, |lam| * (Real.exp (lam * r) * interpStepDist P U r) =
        ∫ r in (0 : ℝ)..t, |lam| * Real.exp (lam * r) * interpStepDist P U r :=
      intervalIntegral.integral_congr fun r _ => by ring
    rw [hcongr]
    have hsq := h2.trans h3
    have hm := P.mesh_pos
    have : |lam| * P.mesh ^ 2 / 3 * drop = P.mesh ^ 2 * (|lam| / 3 * drop) := by ring
    rw [this] at hsq
    have habs := Real.abs_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm.le] at habs
    exact (le_abs_self _).trans habs
  · intro n hn
    have hsingle : coeffP 2 (P.step n) * dist (U n) (U (n + 1)) ^ (2 : ℝ) ≤
        ∑ k ∈ Finset.range N, coeffP 2 (P.step k) * dist (U k) (U (k + 1)) ^ (2 : ℝ) :=
      Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_range.2 hn)
    have hτ := P.step_pos n
    have hc : coeffP 2 (P.step n) * dist (U n) (U (n + 1)) ^ (2 : ℝ) =
        dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) := by
      rw [coeffP, Real.rpow_two]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    have hle : dist (U n) (U (n + 1)) ^ 2 / (2 * P.step n) ≤ drop := by linarith
    rw [div_le_iff₀ (by positivity)] at hle
    nlinarith [P.step_le_mesh n]

end Terms

section Cauchy

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

/-- **The Cauchy estimate behind Theorem 4.2.2** ((4.2.9) and the inequality before it), for
`λ ≤ 0`: if `0 < t ≤ t_N` and `t ≤ s_M`, then with `K_τ = φ(U⁰) − φ(U^N)`, `K_η = φ(V⁰) − φ(V^M)`,
`d(Ū_τ(t), V̄_η(t)) ≤ e^{−λt} (√(d²(U⁰, V⁰) + |τ| K_τ + |η| K_η)
  + 2 (|τ| √(|λ| K_τ / 3) + |η| √(|λ| K_η / 3))) + √(2 |τ| K_τ) + √(2 |η| K_η)`. -/
theorem IsDiscreteSolution.dist_interp_le (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {P Q : Partition}
    (hP : ∀ n, 0 < 1 + lam * P.step n) (hQ : ∀ m, 0 < 1 + lam * Q.step m)
    {U V : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ)
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ) {N M : ℕ} {t : ℝ} (ht : 0 < t)
    (htN : t ≤ P.t N) (htM : t ≤ Q.t M) :
    dist (P.interp U t) (Q.interp V t) ≤
      Real.exp (-lam * t) *
          (Real.sqrt (dist (U 0) (V 0) ^ 2 + P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal) +
              Q.mesh * ((φ (V 0)).toReal - (φ (V M)).toReal)) +
            2 * (P.mesh * Real.sqrt (|lam| / 3 * ((φ (U 0)).toReal - (φ (U N)).toReal)) +
              Q.mesh * Real.sqrt (|lam| / 3 * ((φ (V 0)).toReal - (φ (V M)).toReal)))) +
        Real.sqrt (2 * P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal)) +
        Real.sqrt (2 * Q.mesh * ((φ (V 0)).toReal - (φ (V M)).toReal)) := by
  set KP := (φ (U 0)).toReal - (φ (U N)).toReal
  set KQ := (φ (V 0)).toReal - (φ (V M)).toReal
  obtain ⟨n, hnN, htP⟩ := P.exists_cell ht htN
  obtain ⟨m, hmM, htQ⟩ := Q.exists_cell ht htM
  obtain ⟨hP1, hP2, hP3⟩ := hU.comparison_terms_le hnb hU0 hlam (fun n => (hP n).le) ht.le htN
  obtain ⟨hQ1, hQ2, hQ3⟩ := hV.comparison_terms_le hnb hV0 hlam (fun m => (hQ m).le) ht.le htM
  have hcorner := dist_interp_le_sqrt_bilinearDistSq P Q U V htP htQ
  have hδP : dist (U n) (U (n + 1)) ≤ Real.sqrt (2 * P.mesh * KP) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (hP3 n hnN))
  have hδQ : dist (V m) (V (m + 1)) ≤ Real.sqrt (2 * Q.mesh * KQ) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (hQ3 m hmM))
  have hcomp := IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le hlam hlsc hnb hconv hP hQ
    hU hU0 hV hV0 ht.le
  have hmax : max (-lam) 0 = |lam| := by
    rw [abs_of_nonpos hlam]; exact max_eq_left (by linarith)
  have hiP2 := (intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lam) ht.le).const_mul |lam|
  have hiQ2 := (intervalIntegrable_exp_mul_interpStepDist_sq Q V (2 * lam) ht.le).const_mul |lam|
  have hiP1 := (intervalIntegrable_exp_mul_interpStepDist P U lam ht.le).const_mul |lam|
  have hiQ1 := (intervalIntegrable_exp_mul_interpStepDist Q V lam ht.le).const_mul |lam|
  have hJ2 : ∫ r in (0 : ℝ)..t, Real.exp (2 * lam * r) * max (-lam) 0 *
        (interpStepDist P U r ^ 2 + interpStepDist Q V r ^ 2) =
      (∫ r in (0 : ℝ)..t, |lam| * (Real.exp (2 * lam * r) * interpStepDist P U r ^ 2)) +
        ∫ r in (0 : ℝ)..t, |lam| * (Real.exp (2 * lam * r) * interpStepDist Q V r ^ 2) := by
    rw [← intervalIntegral.integral_add hiP2 hiQ2]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hmax]; ring
  have hJ1 : ∫ r in (0 : ℝ)..t, |lam| * Real.exp (lam * r) *
        (interpStepDist P U r + interpStepDist Q V r) =
      (∫ r in (0 : ℝ)..t, |lam| * (Real.exp (lam * r) * interpStepDist P U r)) +
        ∫ r in (0 : ℝ)..t, |lam| * (Real.exp (lam * r) * interpStepDist Q V r) := by
    rw [← intervalIntegral.integral_add hiP1 hiQ1]
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  rw [hJ2, hJ1] at hcomp
  have hbound : Real.exp (lam * t) * Real.sqrt (bilinearDistSq P Q U V t t) ≤
      Real.sqrt (dist (U 0) (V 0) ^ 2 + P.mesh * KP + Q.mesh * KQ) +
        2 * (P.mesh * Real.sqrt (|lam| / 3 * KP) + Q.mesh * Real.sqrt (|lam| / 3 * KQ)) := by
    refine hcomp.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_) <;> linarith
  have hexp : Real.sqrt (bilinearDistSq P Q U V t t) ≤ Real.exp (-lam * t) *
      (Real.sqrt (dist (U 0) (V 0) ^ 2 + P.mesh * KP + Q.mesh * KQ) +
        2 * (P.mesh * Real.sqrt (|lam| / 3 * KP) + Q.mesh * Real.sqrt (|lam| / 3 * KQ))) := by
    have h := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-lam * t)).le
    rwa [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
      one_mul] at h
  linarith

end Cauchy

section Uniform

variable {X : Type*} [MetricSpace X] {φ : X → EReal}

/-- **(4.2.8), energy part**, from the a priori estimates of Lemma 3.2.2: if `φ(U⁰) ≤ S`,
`d(U⁰, u*) ≤ R`, `|τ| ≤ 1` and `α |τ| ≤ 1/2`, the energy drop up to the first node `≥ T` is
bounded independently of the partition. -/
theorem IsDiscreteSolution.drop_le_apriori (hnb : NeverBot φ) {τs m : ℝ} (hτs : 0 < τs) {us : X}
    (hm : (m : EReal) ≤ moreauYosidaP φ 2 τs us) {P : Partition}
    (hmesh : aprioriRate 2 τs * P.mesh ≤ 1 / 2) (hmesh1 : P.mesh ≤ 1) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {S R : ℝ} (hS : (φ (U 0)).toReal ≤ S)
    (hR : dist (U 0) us ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    (φ (U 0)).toReal - (φ (U (P.index T))).toReal ≤
      S - m + 1 / (2 * τs) * (2 * (2 * R ^ 2 + 2 * τs * (S - m)) *
        Real.exp (2 * aprioriRate 2 τs * (T + 1))) := by
  set N := P.index T
  have h2 := (discrete_energy_le hnb two_pos hτs hm hU h0 N).2
  have h1 := dist_rpow_le_apriori hnb one_lt_two hτs hm hmesh hU h0 N
  have e1 : ((2 : ℝ) - 1) = 1 := by norm_num
  rw [e1, Real.rpow_one, Real.rpow_two, Real.rpow_two] at h1
  have hc : coeffP 2 τs = 1 / (2 * τs) := by
    rw [coeffP, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; field_simp
  rw [hc, Real.rpow_two] at h2
  have htN : P.t N ≤ T + 1 := (P.t_index_le_add_mesh hT).trans (by linarith)
  set α := aprioriRate 2 τs
  have hα : 0 ≤ α := by
    simp only [α, aprioriRate]; norm_num; positivity
  have hexp : Real.exp (2 * α * P.t N) ≤ Real.exp (2 * α * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htN (by positivity))
  set A := 2 * dist (U 0) us ^ 2 + 2 * τs * ((φ (U 0)).toReal - m)
  set A' := 2 * R ^ 2 + 2 * τs * (S - m)
  have hAA : A ≤ A' := by
    have : dist (U 0) us ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hR 2
    have : τs * ((φ (U 0)).toReal - m) ≤ τs * (S - m) :=
      mul_le_mul_of_nonneg_left (by linarith) hτs.le
    linarith
  have hA0 : 0 ≤ A := by
    have he := Real.exp_pos (2 * α * P.t N)
    by_contra hneg
    have : 2 * A * Real.exp (2 * α * P.t N) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) he
    nlinarith [sq_nonneg (dist (U N) us)]
  have hd : dist (U N) us ^ 2 ≤ 2 * A' * Real.exp (2 * α * (T + 1)) :=
    h1.trans (mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith))
  have hτ' : 0 ≤ 1 / (2 * τs) := by positivity
  have := mul_le_mul_of_nonneg_left hd hτ'
  linarith

/-- The uniform bound of (4.2.8) on the energy drop, made nonnegative. -/
noncomputable def dropBound (S m τs R T : ℝ) : ℝ :=
  max (S - m + 1 / (2 * τs) * (2 * (2 * R ^ 2 + 2 * τs * (S - m)) *
    Real.exp (2 * aprioriRate 2 τs * (T + 1)))) 0

theorem dropBound_nonneg (S m τs R T : ℝ) : 0 ≤ dropBound S m τs R T := le_max_right _ _

private theorem sqrt_add_le' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have hle : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  have := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at this

/-- Along a family with mesh `→ 0`, `U⁰ → u₀` and `φ(U⁰) ≤ S`, eventually: the step is
admissible, `U⁰ ∈ D(φ)`, `d(U⁰, u₀) < 1`, and the energy drop up to time `T` is at most
`dropBound`. -/
theorem eventually_good (hnb : NeverBot φ) {lam : ℝ} (hlam : lam ≤ 0) {τs m : ℝ} (hτs : 0 < τs)
    {us : X} (hm : (m : EReal) ≤ moreauYosidaP φ 2 τs us) {u₀ : X} {S : ℝ}
    {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ dom φ ∧
      (∀ n, 0 < 1 + lam * (Ps k).step n) ∧
      (φ (Us k 0)).toReal - (φ (Us k ((Ps k).index T))).toReal ≤
        dropBound S m τs (1 + dist u₀ us) T := by
  set α := aprioriRate 2 τs
  have hα : 0 < α := by simp only [α, aprioriRate]; norm_num; positivity
  have ev1 := hPs.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * α)))
  have ev2 := hPs.eventually (eventually_lt_nhds (one_pos : (0 : ℝ) < 1))
  have ev3 := hPs.eventually
    (eventually_lt_nhds (by apply div_pos one_pos; linarith : (0 : ℝ) < 1 / (1 - lam)))
  have ev4 := (Metric.tendsto_nhds.1 hU0) 1 one_pos
  filter_upwards [ev1, ev2, ev3, ev4, hUs] with k h1 h2 h3 h4 hk
  obtain ⟨hU, hSk⟩ := hk
  have hm0 := (Ps k).mesh_pos
  have hdom : Us k 0 ∈ dom φ := lt_of_le_of_lt hSk (EReal.coe_lt_top S)
  have hSr : (φ (Us k 0)).toReal ≤ S := by
    have := EReal.toReal_le_toReal hSk (hnb _) (EReal.coe_ne_top S)
    rwa [EReal.toReal_coe] at this
  refine ⟨hU, hdom, fun n => ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)] at h3
    have hs := (Ps k).step_le_mesh n
    nlinarith [(Ps k).step_pos n]
  · rw [lt_div_iff₀ (by positivity)] at h1
    have hmesh : α * (Ps k).mesh ≤ 1 / 2 := by linarith
    have hR : dist (Us k 0) us ≤ 1 + dist u₀ us := by
      have := dist_triangle (Us k 0) u₀ us
      linarith
    exact (IsDiscreteSolution.drop_le_apriori hnb hτs hm hmesh h2.le hU hdom hSr hR hT).trans
      (le_max_left _ _)

end Uniform

section Main

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- The coercivity in (4.0.1) follows from Assumption 4.0.1: some `φ_{τ*}(u*)` is finite. -/
theorem exists_real_le_moreauYosidaP_two (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) (hD : (dom φ).Nonempty) :
    ∃ τs, 0 < τs ∧ ∃ us : X, ∃ m : ℝ, (m : EReal) ≤ moreauYosidaP φ 2 τs us := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right _ _
  have hpos : (0 : ℝ) < 1 - l := by linarith
  have hτ0 : (0 : ℝ) < 1 / (1 - l) := one_div_pos.2 hpos
  have hτl : 0 < 1 + l * (1 / (1 - l)) := by
    have : 1 + l * (1 / (1 - l)) = 1 / (1 - l) := by field_simp [hpos.ne']; ring
    rw [this]; exact hτ0
  obtain ⟨τs, hτs, us, hus⟩ := exists_bot_lt_moreauYosidaP_two hlsc hnb
    (hconv.mono (min_le_left lam 0)).hasConvexMMFunctional hD hτ0 hτl
  obtain ⟨m, -, hm⟩ := EReal.lt_iff_exists_real_btwn.1 hus
  exact ⟨τs, hτ0.trans hτs, us, m, hm.le⟩

/-- **Two families with the same initial limit** (the core of Theorem 4.2.2), for `λ ≤ 0`.
If `Ū_k`, `V̄_j` are discrete solutions on partitions with mesh `→ 0`, with initial data converging
to the same `u₀` and with energy at most `S`, then on `[0, T]` the distance of their piecewise
constant interpolants is at most `f k + g j` for large `k, j`, with `f, g → 0`. -/
theorem exists_dist_interp_le_of_families (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {S : ℝ}
    {Ps Qs : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    (hQs : Tendsto (fun k => (Qs k).mesh) atTop (𝓝 0)) {Us Vs : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hVs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Qs k) (Vs k) ∧ φ (Vs k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) (hV0 : Tendsto (fun k => Vs k 0) atTop (𝓝 u₀))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ f g : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ Tendsto g atTop (𝓝 0) ∧ ∃ K0 : ℕ, ∀ k ≥ K0, ∀ j ≥ K0,
      ∀ t ∈ Icc 0 T, dist ((Ps k).interp (Us k) t) ((Qs j).interp (Vs j) t) ≤ f k + g j := by
  obtain ⟨k1, hk1⟩ := hUs.exists
  have hD : (dom φ).Nonempty := ⟨Us k1 0, lt_of_le_of_lt hk1.2 (EReal.coe_lt_top S)⟩
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv hD
  set K := dropBound S m τs (1 + dist u₀ us) T
  have hK : 0 ≤ K := dropBound_nonneg _ _ _ _ _
  set c := Real.exp (-lam * T)
  have hc1 : 1 ≤ c := Real.one_le_exp (by nlinarith)
  set F : ℝ → ℝ → ℝ := fun a h =>
    c * (a + Real.sqrt (h * K) + 2 * h * Real.sqrt (|lam| / 3 * K)) + Real.sqrt (2 * h * K)
    with hFdef
  have hF : ∀ {a h : ℕ → ℝ}, Tendsto a atTop (𝓝 0) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun k => F (a k) (h k)) atTop (𝓝 0) := by
    intro a h ha hh
    have := (((ha.add (hh.mul_const K).sqrt).add
      ((hh.const_mul 2).mul_const (Real.sqrt (|lam| / 3 * K)))).const_mul c).add
        ((hh.const_mul 2).mul_const K).sqrt
    simpa [F] using this
  have hFa : ∀ a h, 0 ≤ a → 0 ≤ h → a ≤ F a h := fun a h ha hh => by
    have h1 : 0 ≤ Real.sqrt (h * K) + 2 * h * Real.sqrt (|lam| / 3 * K) := by positivity
    have h2 : a + Real.sqrt (h * K) + 2 * h * Real.sqrt (|lam| / 3 * K) ≤
        c * (a + Real.sqrt (h * K) + 2 * h * Real.sqrt (|lam| / 3 * K)) :=
      le_mul_of_one_le_left (by positivity) hc1
    have h3 := Real.sqrt_nonneg (2 * h * K)
    simp only [F]; linarith
  refine ⟨fun k => F (dist (Us k 0) u₀) (Ps k).mesh, fun j => F (dist (Vs j 0) u₀) (Qs j).mesh,
    hF (tendsto_iff_dist_tendsto_zero.1 hU0) hPs, hF (tendsto_iff_dist_tendsto_zero.1 hV0) hQs, ?_⟩
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 (eventually_good hnb hlam hτs hm hPs hUs hU0 hT)
  obtain ⟨K2, hK2⟩ := eventually_atTop.1 (eventually_good hnb hlam hτs hm hQs hVs hV0 hT)
  refine ⟨max K1 K2, fun k hk j hj t ht => ?_⟩
  obtain ⟨hU, hUd, hPa, hdP⟩ := hK1 k (le_of_max_le_left hk)
  obtain ⟨hV, hVd, hQa, hdQ⟩ := hK2 j (le_of_max_le_right hj)
  set a := dist (Us k 0) u₀
  set b := dist (Vs j 0) u₀
  have hP0 := (Ps k).mesh_pos
  have hQ0 := (Qs j).mesh_pos
  have hab : dist (Us k 0) (Vs j 0) ≤ a + b := dist_triangle_right _ _ _
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    have e1 := (Ps k).interp_t (Us k) 0
    have e2 := (Qs j).interp_t (Vs j) 0
    rw [(Ps k).t_zero] at e1
    rw [(Qs j).t_zero] at e2
    rw [e1, e2]
    have := hFa a _ dist_nonneg hP0.le
    have := hFa b _ dist_nonneg hQ0.le
    linarith
  -- positive times
  set hP := (Ps k).mesh
  set hQ := (Qs j).mesh
  have htN : t ≤ (Ps k).t ((Ps k).index T) := ht.2.trans ((Ps k).le_t_index T)
  have htM : t ≤ (Qs j).t ((Qs j).index T) := ht.2.trans ((Qs j).le_t_index T)
  have hmain := IsDiscreteSolution.dist_interp_le hlsc hnb hlam hconv hPa hQa hU hUd hV hVd
    htpos htN htM
  set dP := (φ (Us k 0)).toReal - (φ (Us k ((Ps k).index T))).toReal
  set dQ := (φ (Vs j 0)).toReal - (φ (Vs j ((Qs j).index T))).toReal
  set d0 := dist (Us k 0) (Vs j 0)
  have hs1 : Real.sqrt (d0 ^ 2 + hP * dP + hQ * dQ) ≤
      a + b + Real.sqrt (hP * K) + Real.sqrt (hQ * K) := by
    have h1 : Real.sqrt (d0 ^ 2 + hP * dP + hQ * dQ) ≤ Real.sqrt (d0 ^ 2 + hP * K + hQ * K) :=
      Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_left hdP hP0.le
        have := mul_le_mul_of_nonneg_left hdQ hQ0.le
        linarith)
    have h2 := sqrt_add_le' (by positivity : 0 ≤ d0 ^ 2 + hP * K) (by positivity : 0 ≤ hQ * K)
    have h3 := sqrt_add_le' (by positivity : 0 ≤ d0 ^ 2) (by positivity : 0 ≤ hP * K)
    rw [Real.sqrt_sq dist_nonneg] at h3
    linarith
  have hlk : 0 ≤ |lam| / 3 := by positivity
  have hs2 : Real.sqrt (|lam| / 3 * dP) ≤ Real.sqrt (|lam| / 3 * K) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdP hlk)
  have hs3 : Real.sqrt (|lam| / 3 * dQ) ≤ Real.sqrt (|lam| / 3 * K) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdQ hlk)
  have hs4 : Real.sqrt (2 * hP * dP) ≤ Real.sqrt (2 * hP * K) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdP (by positivity))
  have hs5 : Real.sqrt (2 * hQ * dQ) ≤ Real.sqrt (2 * hQ * K) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdQ (by positivity))
  set Xb := Real.sqrt (d0 ^ 2 + hP * dP + hQ * dQ) +
    2 * (hP * Real.sqrt (|lam| / 3 * dP) + hQ * Real.sqrt (|lam| / 3 * dQ))
  set YP := a + Real.sqrt (hP * K) + 2 * hP * Real.sqrt (|lam| / 3 * K)
  set YQ := b + Real.sqrt (hQ * K) + 2 * hQ * Real.sqrt (|lam| / 3 * K)
  have hX0 : 0 ≤ Xb := by positivity
  have hXY : Xb ≤ YP + YQ := by
    have := mul_le_mul_of_nonneg_left hs2 hP0.le
    have := mul_le_mul_of_nonneg_left hs3 hQ0.le
    simp only [Xb, YP, YQ]; nlinarith
  have hexp : Real.exp (-lam * t) ≤ c := Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hprod : Real.exp (-lam * t) * Xb ≤ c * YP + c * YQ := by
    rw [← mul_add]; exact mul_le_mul hexp hXY hX0 (by positivity)
  simp only [F]
  linarith

/-- **AGS Theorem 4.2.2.** Under Assumption 4.0.1 (any `λ`), let `Pₖ` be partitions with mesh
`→ 0` and `Uₖ` discrete solutions with `Uₖ⁰ → u₀` and `sup φ(Uₖ⁰) ≤ S < ∞` ((4.2.7)). Then the
piecewise constant interpolants converge uniformly on every `[0, T]`. -/
theorem tendstoUniformlyOn_interp (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {S : ℝ} {Ps : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) :
    ∃ u : ℝ → X, ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
  have hconv0 := hconv.mono (min_le_left lam 0)
  have hl : min lam 0 ≤ 0 := min_le_right _ _
  have hcauchy : ∀ T, UniformCauchySeqOn (fun k => (Ps k).interp (Us k)) atTop (Icc 0 T) := by
    intro T
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    rcases lt_or_ge T 0 with hT | hT
    · exact ⟨0, fun _ _ _ _ x hx => absurd (hx.1.trans hx.2) (by linarith)⟩
    obtain ⟨f, g, hf, hg, K0, hK0⟩ := exists_dist_interp_le_of_families hlsc hnb hl hconv0
      hPs hPs hUs hUs hU0 hU0 hT
    have ef := hf.eventually (eventually_lt_nhds (half_pos hε))
    have eg := hg.eventually (eventually_lt_nhds (half_pos hε))
    obtain ⟨K1, hK1⟩ := eventually_atTop.1 (ef.and eg)
    refine ⟨max K0 K1, fun k hk j hj t ht => ?_⟩
    have := hK0 k (le_of_max_le_left hk) j (le_of_max_le_left hj) t ht
    have h1 := (hK1 k (le_of_max_le_right hk)).1
    have h2 := (hK1 j (le_of_max_le_right hj)).2
    linarith
  have : Nonempty X := ⟨u₀⟩
  refine ⟨fun t => limUnder atTop (fun k => (Ps k).interp (Us k) t), fun T => ?_⟩
  refine (hcauchy T).tendstoUniformlyOn_of_tendsto fun t ht => ?_
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hcauchy T).cauchySeq ht))

/-- **AGS Theorem 4.2.2, independence of the approximating data.** Two families as in
`tendstoUniformlyOn_interp` with the same `u₀` (and possibly different partitions) have the same
limit on `[0, ∞)`. -/
theorem eq_of_tendsto_interp (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {S : ℝ} {Ps Qs : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    (hQs : Tendsto (fun k => (Qs k).mesh) atTop (𝓝 0)) {Us Vs : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S)
    (hVs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Qs k) (Vs k) ∧ φ (Vs k 0) ≤ S)
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) (hV0 : Tendsto (fun k => Vs k 0) atTop (𝓝 u₀))
    {u v : ℝ → X} (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t)))
    (hv : ∀ t, 0 ≤ t → Tendsto (fun k => (Qs k).interp (Vs k) t) atTop (𝓝 (v t)))
    {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  obtain ⟨f, g, hf, hg, K0, hK0⟩ := exists_dist_interp_le_of_families hlsc hnb
    (min_le_right lam 0) (hconv.mono (min_le_left lam 0)) hPs hQs hUs hVs hU0 hV0 ht
  have hlim := (hu t ht).dist (hv t ht)
  have hfg : Tendsto (fun k => f k + g k) atTop (𝓝 0) := by simpa using hf.add hg
  have hle : dist (u t) (v t) ≤ 0 := le_of_tendsto_of_tendsto hlim hfg
    (eventually_atTop.2 ⟨K0, fun k hk => hK0 k hk k hk t ⟨ht, le_rfl⟩⟩)
  exact dist_le_zero.1 hle

end Main

section MinimizingMovement

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

theorem Partition.interp_zero (P : Partition) {Y : Type*} (U : ℕ → Y) : P.interp U 0 = U 0 := by
  simpa using P.interp_t U 0

/-- A partition with `|τ| < 1/(1 − λ)`, `λ ≤ 0`, is admissible: `1 + λ τ_n > 0` for all `n`. -/
theorem Partition.admissible_of_mesh_lt (P : Partition) {lam : ℝ} (hlam : lam ≤ 0)
    (h : P.mesh < 1 / (1 - lam)) (n : ℕ) : 0 < 1 + lam * P.step n := by
  rw [lt_div_iff₀ (by linarith)] at h
  have hs := P.step_le_mesh n
  nlinarith [P.step_pos n, P.mesh_pos]

omit [CompleteSpace X] in
/-- The uniform partitions with step `1/(k+1)`. -/
theorem tendsto_mesh_uniform :
    Tendsto (fun k : ℕ => (Partition.uniform (1 / ((k : ℝ) + 1)) (by positivity)).mesh) atTop
      (𝓝 0) := by
  simpa only [Partition.uniform_mesh] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Theorem 4.1.2 (i), iterated**: from `u₀ ∈ cl D(φ)` every admissible partition carries a
discrete solution (unique, by Theorem 4.1.2 (i)). -/
theorem exists_isDiscreteSolution_of_convex (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {P : Partition}
    (hP : ∀ n, 0 < 1 + lam * P.step n) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ)) :
    ∃ U : ℕ → X, U 0 = u₀ ∧ IsDiscreteSolution φ 2 P U := by
  have hD : (dom φ).Nonempty := closure_nonempty_iff.1 ⟨u₀, hu₀⟩
  have hstep : ∀ n, ∀ x ∈ closure (dom φ),
      ∃ w, w ∈ resolvent φ 2 (P.step n) x ∧ w ∈ closure (dom φ) := fun n x hx => by
    obtain ⟨w, hw⟩ := exists_resolvent_eq_singleton hlsc hnb hconv (P.step_pos n) (hP n) hx
    have hwm : w ∈ resolvent φ 2 (P.step n) x := by rw [hw]; exact Set.mem_singleton w
    exact ⟨w, hwm, subset_closure (mem_dom_of_mem_resolvent hnb hD hwm)⟩
  choose! f hf using hstep
  let U : ℕ → X := fun n => Nat.rec u₀ (fun k y => f k y) n
  have hcl : ∀ n, U n ∈ closure (dom φ) := by
    intro n
    induction n with
    | zero => exact hu₀
    | succ n ih => exact (hf n (U n) ih).2
  exact ⟨U, rfl, fun n => (hf n (U n) (hcl n)).1⟩

/-- **AGS Theorem 4.2.2, the minimizing movement.** For `u₀ ∈ D(φ)` there is a curve `u` with
`u(0) = u₀` such that `u ∈ MM(Φ; u₀)` (Definition 2.0.6, `σ` the metric topology), and every family
of discrete solutions satisfying (4.2.7) converges to `u` uniformly on every `[0, T]`. -/
theorem exists_isMM (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsMM inferInstance φ 2 u₀ u ∧
      ∀ (S : ℝ) (Ps : ℕ → Partition), Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
        ∀ Us : ℕ → ℕ → X,
          (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S) →
          Tendsto (fun k => Us k 0) atTop (𝓝 u₀) →
          ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right _ _
  have hconv0 : HasConvexMMFunctionalAllBases φ l := hconv.mono (min_le_left _ _)
  set δ := 1 / (1 - l)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hex : ∀ P : Partition, P.mesh < δ → ∃ U : ℕ → X, U 0 = u₀ ∧ IsDiscreteSolution φ 2 P U :=
    fun P h => exists_isDiscreteSolution_of_convex hlsc hnb hconv0
      (P.admissible_of_mesh_lt hl h) (subset_closure hu₀)
  let U : Partition → ℕ → X := fun P => if h : P.mesh < δ then (hex P h).choose else fun _ => u₀
  have hU : ∀ P : Partition, P.mesh < δ → U P 0 = u₀ ∧ IsDiscreteSolution φ 2 P (U P) :=
    fun P h => by simp only [U, h, ↓reduceDIte]; exact (hex P h).choose_spec
  set S := (φ u₀).toReal
  have hS : φ u₀ ≤ (S : EReal) := EReal.le_coe_toReal hu₀.ne
  have hfam : ∀ Ps : ℕ → Partition, Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
      (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (U (Ps k)) ∧ φ (U (Ps k) 0) ≤ S) ∧
        Tendsto (fun k => U (Ps k) 0) atTop (𝓝 u₀) := fun Ps hPs => by
    have hev := hPs.eventually (eventually_lt_nhds hδ)
    refine ⟨hev.mono fun k hk => ⟨(hU _ hk).2, by rw [(hU _ hk).1]; exact hS⟩, ?_⟩
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => (hU _ hk).1.symm)
  set Ps0 : ℕ → Partition := fun k => Partition.uniform (1 / ((k : ℝ) + 1)) (by positivity)
  have hPs0 : Tendsto (fun k => (Ps0 k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨u, hu⟩ := tendstoUniformlyOn_interp hlsc hnb hconv hPs0 (hfam Ps0 hPs0).1
    (hfam Ps0 hPs0).2
  have hu_pt : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps0 k).interp (U (Ps0 k)) t) atTop (𝓝 (u t)) :=
    fun t ht => (hu t).tendsto_at ⟨ht, le_rfl⟩
  have key : ∀ (S' : ℝ) (Ps : ℕ → Partition), Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
      ∀ Us : ℕ → ℕ → X,
        (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ φ (Us k 0) ≤ S') →
        Tendsto (fun k => Us k 0) atTop (𝓝 u₀) →
        ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
    intro S' Ps hPs Us hUs hU0 T
    obtain ⟨u', hu'⟩ := tendstoUniformlyOn_interp hlsc hnb hconv hPs hUs hU0
    have hmax : ∀ x : EReal, x ≤ S' → x ≤ ((max S S' : ℝ) : EReal) := fun x hx =>
      hx.trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))
    have hmax' : ∀ x : EReal, x ≤ S → x ≤ ((max S S' : ℝ) : EReal) := fun x hx =>
      hx.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
    have heq : ∀ t, 0 ≤ t → u' t = u t := fun t ht =>
      eq_of_tendsto_interp hlsc hnb hconv hPs hPs0
        (hUs.mono fun k hk => ⟨hk.1, hmax _ hk.2⟩)
        ((hfam Ps0 hPs0).1.mono fun k hk => ⟨hk.1, hmax' _ hk.2⟩) hU0 (hfam Ps0 hPs0).2
        (fun t ht => (hu' t).tendsto_at ⟨ht, le_rfl⟩) hu_pt ht
    exact (hu' T).congr_right fun t ht => heq t ht.1
  refine ⟨u, ?_, ⟨δ, hδ, U, fun P h => (hU P h).2, ⟨0, fun P h => by rw [(hU P h).1, dist_self]⟩,
    fun Ps hPs => ⟨?_, fun t ht => (key S Ps hPs _ (hfam Ps hPs).1 (hfam Ps hPs).2 t).tendsto_at
      ⟨ht, le_rfl⟩⟩⟩, key⟩
  · have h0 := hu_pt 0 le_rfl
    simp only [Partition.interp_zero] at h0
    exact tendsto_nhds_unique h0 (hfam Ps0 hPs0).2
  · have hev := hPs.eventually (eventually_lt_nhds hδ)
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => by
      show φ u₀ = φ (U (Ps k) 0); rw [(hU _ hk).1])

/-- **AGS Theorem 4.2.2, uniqueness.** For `u₀ ∈ D(φ)`, two minimizing movements starting from
`u₀` (`u(0) = v(0) = u₀`, `σ` the metric topology) coincide on `[0, ∞)`. The condition `u(0) = u₀`
is part of "starting from `u₀`": Definition 2.0.6 alone does not force it. -/
theorem IsMM.eq_of_isMM (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u v : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hv : IsMM inferInstance φ 2 u₀ v) (hu0 : u 0 = u₀)
    (hv0 : v 0 = u₀) {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  obtain ⟨δ1, hδ1, U1, hU1, -, hL1⟩ := hu
  obtain ⟨δ2, hδ2, U2, hU2, -, hL2⟩ := hv
  set Ps0 : ℕ → Partition := fun k => Partition.uniform (1 / ((k : ℝ) + 1)) (by positivity)
  have hPs0 : Tendsto (fun k => (Ps0 k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨hE1, hT1⟩ := hL1 Ps0 hPs0
  obtain ⟨hE2, hT2⟩ := hL2 Ps0 hPs0
  set S := (φ u₀).toReal + 1
  have hlt : φ u₀ < (S : EReal) := by
    rw [← EReal.coe_toReal hu₀.ne (hnb u₀), EReal.coe_lt_coe_iff]; linarith
  have hfam : ∀ (δ : ℝ), 0 < δ → ∀ U : Partition → ℕ → X,
      (∀ P : Partition, P.mesh < δ → IsDiscreteSolution φ 2 P (U P)) →
      Tendsto (fun k => φ (U (Ps0 k) 0)) atTop (𝓝 (φ u₀)) →
      ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps0 k) (U (Ps0 k)) ∧ φ (U (Ps0 k) 0) ≤ S :=
    fun δ hδ U hU hE => by
      filter_upwards [hPs0.eventually (eventually_lt_nhds hδ), hE.eventually
        (eventually_lt_nhds hlt)] with k hk hk'
      exact ⟨hU _ hk, hk'.le⟩
  have h01 : Tendsto (fun k => U1 (Ps0 k) 0) atTop (𝓝 u₀) := by
    have := hT1 0 le_rfl
    simpa only [Partition.interp_zero, hu0] using this
  have h02 : Tendsto (fun k => U2 (Ps0 k) 0) atTop (𝓝 u₀) := by
    have := hT2 0 le_rfl
    simpa only [Partition.interp_zero, hv0] using this
  exact eq_of_tendsto_interp hlsc hnb hconv hPs0 hPs0 (hfam δ1 hδ1 U1 hU1 hE1)
    (hfam δ2 hδ2 U2 hU2 hE2) h01 h02 hT1 hT2 ht

end MinimizingMovement

section ErrorBounds

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- At a node `t_N` of `P` lying in the cell `(s_m, s_{m+1}]` of `Q`,
`d(U^N, V̄_η(t_N)) ≤ d_{τη}(t_N, t_N) + d(Vᵐ, Vᵐ⁺¹)`. -/
theorem dist_node_le_sqrt_bilinearDistSq (P Q : Partition) (U V : ℕ → X) (N : ℕ) {m : ℕ}
    (htQ : P.t N ∈ Ioc (Q.t m) (Q.t (m + 1))) :
    dist (U N) (Q.interp V (P.t N)) ≤
      Real.sqrt (bilinearDistSq P Q U V (P.t N) (P.t N)) + dist (V m) (V (m + 1)) := by
  rw [Q.interp_of_mem_Ioc V htQ]
  set δQ := dist (V m) (V (m + 1))
  set e := dist (U N) (V (m + 1)) - δQ
  rcases le_or_gt e 0 with he | he
  · have := Real.sqrt_nonneg (bilinearDistSq P Q U V (P.t N) (P.t N)); linarith
  have h0 : e ^ 2 ≤ dist (U N) (V m) ^ 2 := by
    have := dist_triangle (U N) (V m) (V (m + 1))
    have : e ≤ dist (U N) (V m) := by simp only [e, δQ]; linarith
    nlinarith
  have h1 : e ^ 2 ≤ dist (U N) (V (m + 1)) ^ 2 := by
    have : e ≤ dist (U N) (V (m + 1)) := by simp only [e]; linarith [dist_nonneg (x := V m) (y := V (m + 1))]
    nlinarith
  have hb := Q.ell_mem_Icc htQ
  rw [Q.ell_of_mem_Ioc htQ] at hb
  have hbil : e ^ 2 ≤ bilinearDistSq P Q U V (P.t N) (P.t N) := by
    simp only [bilinearDistSq, Partition.affineInterp_t, Q.affineInterp_of_mem_Ioc _ htQ]
    exact le_affine hb.1 hb.2 h0 h1
  have := Real.abs_le_sqrt hbil
  rw [abs_of_pos he] at this
  linarith

omit [CompleteSpace X] in
/-- For `λ = 0` (any discrete solution from `D(φ)`): `∫_0^t R_τ ≤ |τ| (φ(U⁰) − φ(U^N))` for
`0 ≤ t ≤ t_N` (from (4.2.1)). -/
theorem IsDiscreteSolution.integral_residual_le_mesh (hnb : NeverBot φ) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {N : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (htN : t ≤ P.t N) :
    ∫ r in (0 : ℝ)..t, residual P φ U r ≤ P.mesh * ((φ (U 0)).toReal - (φ (U N)).toReal) := by
  obtain ⟨h1, -, -⟩ := hU.residual_integral_bounds hnb h0 (lam := 0) le_rfl
    (fun n => by simp) ht htN
  have hR := intervalIntegrable_residual P φ U ht
  have hiR : IntervalIntegrable (fun r => max (residual P φ U r) 0) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hR ⊢
    exact hR.sup integrableOn_zero
  calc ∫ r in (0 : ℝ)..t, residual P φ U r ≤ ∫ r in (0 : ℝ)..t, max (residual P φ U r) 0 :=
        intervalIntegral.integral_mono_on ht hR hiR fun r _ => le_max_left _ _
    _ = ∫ r in (0 : ℝ)..t, Real.exp (2 * 0 * r) *
          (max (residual P φ U r) 0 + |(0 : ℝ)| * interpStepDist P U r ^ 2) :=
        intervalIntegral.integral_congr fun r _ => by simp
    _ ≤ _ := h1

omit [CompleteSpace X] in
/-- The step of a discrete solution at the cell of `T` is at most `√(2 |η| K)` when the energy
drop up to the first node `≥ T` is at most `K` (from (3.2.8)). -/
theorem IsDiscreteSolution.dist_step_le_of_drop (hnb : NeverBot φ) {Q : Partition} {V : ℕ → X}
    (hV : IsDiscreteSolution φ 2 Q V) (hV0 : V 0 ∈ dom φ) {T : ℝ} {m : ℕ}
    (htQ : T ∈ Ioc (Q.t m) (Q.t (m + 1))) {K : ℝ}
    (hdQ : (φ (V 0)).toReal - (φ (V (Q.index T))).toReal ≤ K) :
    dist (V m) (V (m + 1)) ≤ Real.sqrt (2 * Q.mesh * K) := by
  obtain ⟨-, -, h3⟩ := hV.comparison_terms_le hnb hV0 (lam := 0) le_rfl (fun n => by simp)
    (Q.t_nonneg (m + 1)) le_rfl
  rw [Q.index_of_mem_Ioc htQ] at hdQ
  have h2 : dist (V m) (V (m + 1)) ^ 2 ≤ 2 * Q.mesh * K := by
    have := mul_le_mul_of_nonneg_left hdQ (by positivity [Q.mesh_pos] : (0 : ℝ) ≤ 2 * Q.mesh)
    linarith [h3 m (Nat.lt_succ_self m)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- The uniform partitions with step `1/(k+1)`. -/
noncomputable def uniformSeq (k : ℕ) : Partition :=
  Partition.uniform (1 / ((k : ℝ) + 1)) (by positivity)

/-- The family generated by `u₀` on `uniformSeq` converges to the minimizing movement and has
eventually admissible steps and uniformly bounded energy drops up to time `T`. -/
theorem exists_family_tendsto (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    {u : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (Vs : ℕ → ℕ → X) (K : ℝ), 0 ≤ K ∧
      Tendsto (fun k => (uniformSeq k).interp (Vs k) T) atTop (𝓝 (u T)) ∧
      ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (Vs k) ∧ Vs k 0 = u₀ ∧
        (∀ n, 0 < 1 + lam * (uniformSeq k).step n) ∧
        (φ (Vs k 0)).toReal - (φ (Vs k ((uniformSeq k).index T))).toReal ≤ K := by
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  have hD : (dom φ).Nonempty := ⟨u₀, hu₀⟩
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv hD
  set S := (φ u₀).toReal
  have hS : φ u₀ ≤ (S : EReal) := EReal.le_coe_toReal hu₀.ne
  set δ := 1 / (1 - lam)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hex : ∀ k, (uniformSeq k).mesh < δ →
      ∃ V : ℕ → X, V 0 = u₀ ∧ IsDiscreteSolution φ 2 (uniformSeq k) V := fun k h =>
    exists_isDiscreteSolution_of_convex hlsc hnb hconv
      ((uniformSeq k).admissible_of_mesh_lt hlam h) (subset_closure hu₀)
  let Vs : ℕ → ℕ → X := fun k => if h : (uniformSeq k).mesh < δ then (hex k h).choose
    else fun _ => u₀
  have hVs : ∀ k, (uniformSeq k).mesh < δ → Vs k 0 = u₀ ∧
      IsDiscreteSolution φ 2 (uniformSeq k) (Vs k) :=
    fun k h => by simp only [Vs, h, ↓reduceDIte]; exact (hex k h).choose_spec
  have hev := hPs.eventually (eventually_lt_nhds hδ)
  have hVs' : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (Vs k) ∧ φ (Vs k 0) ≤ S :=
    hev.mono fun k hk => ⟨(hVs k hk).2, by rw [(hVs k hk).1]; exact hS⟩
  have hV0 : Tendsto (fun k => Vs k 0) atTop (𝓝 u₀) :=
    tendsto_const_nhds.congr' (hev.mono fun k hk => (hVs k hk).1.symm)
  obtain ⟨u', hu'0, hu'MM, key⟩ := exists_isMM hlsc hnb hconv hu₀
  have hlim := (key S uniformSeq hPs Vs hVs' hV0 T).tendsto_at ⟨hT, le_rfl⟩
  rw [IsMM.eq_of_isMM hlsc hnb hconv hu₀ hu'MM hu hu'0 hu0 hT] at hlim
  refine ⟨Vs, _, dropBound_nonneg S m τs (1 + dist u₀ us) T, hlim, ?_⟩
  filter_upwards [eventually_good hnb hlam hτs hm hPs hVs' hV0 hT, hev] with k hk hk'
  exact ⟨hk.1, (hVs k hk').1, hk.2.2.1, hk.2.2.2⟩

/-- **AGS Corollary 4.2.3, (4.2.11)**, for `λ ≤ 0`, at the nodes `T = t_N`: with `u` the
minimizing movement from `u₀ ∈ D(φ)` and `U` a discrete solution from `U⁰ ∈ D(φ)`,
`e^{λT} d(U^N, u(T)) ≤ √(d²(U⁰, u₀) + R̄_τ(T) + ∫_0^T e^{2λt} λ⁻ 𝒟_τ²) + 2 ∫_0^T |λ| e^{λt} 𝒟_τ`. -/
theorem IsDiscreteSolution.exp_dist_le_of_isMM (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X}
    (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀)
    {P : Partition} (hP : ∀ n, 0 < 1 + lam * P.step n) {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) (N : ℕ) :
    Real.exp (lam * P.t N) * dist (U N) (u (P.t N)) ≤
      Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U lam (P.t N) +
          ∫ t in (0 : ℝ)..P.t N, Real.exp (2 * lam * t) * max (-lam) 0 * interpStepDist P U t ^ 2) +
        2 * ∫ t in (0 : ℝ)..P.t N, |lam| * Real.exp (lam * t) * interpStepDist P U t := by
  set T := P.t N with hTdef
  have hT : 0 ≤ T := P.t_nonneg N
  set A := dist (U 0) u₀ ^ 2 + residualSup P φ U lam T +
    ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * t) * max (-lam) 0 * interpStepDist P U t ^ 2
  set B := ∫ t in (0 : ℝ)..T, |lam| * Real.exp (lam * t) * interpStepDist P U t
  have hmax : max (-lam) 0 = |lam| := by
    rw [abs_of_nonpos hlam]; exact max_eq_left (by linarith)
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hT0 : T = 0 := P.t_zero
    have hA : dist (U 0) u₀ ^ 2 ≤ A := by
      have := residualSup_nonneg P φ U lam (le_refl (0 : ℝ))
      simp only [A, hT0, intervalIntegral.integral_same]; linarith
    have hB : B = 0 := by simp only [B, hT0, intervalIntegral.integral_same]
    rw [hT0, hu0, hB, mul_zero, Real.exp_zero, one_mul, mul_zero, add_zero]
    calc dist (U 0) u₀ = Real.sqrt (dist (U 0) u₀ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
  have hTpos : 0 < T := by
    have := P.t_strictMono hN; rwa [P.t_zero] at this
  obtain ⟨Vs, K, hK, hlim, hgood⟩ := exists_family_tendsto hlsc hnb hlam hconv hu₀ hu hu0 hT
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  set G : ℝ → ℝ := fun h => Real.sqrt (A + h * K) + 2 * (B + h * Real.sqrt (|lam| / 3 * K)) +
    Real.exp (lam * T) * Real.sqrt (2 * h * K)
  have hG : Tendsto (fun k => G (uniformSeq k).mesh) atTop (𝓝 (Real.sqrt A + 2 * B)) := by
    have := (((hPs.mul_const K).const_add A).sqrt.add
      (((hPs.mul_const (Real.sqrt (|lam| / 3 * K))).const_add B).const_mul 2)).add
        (((hPs.const_mul 2).mul_const K).sqrt.const_mul (Real.exp (lam * T)))
    simpa [G] using this
  have hbound : ∀ᶠ k in atTop, Real.exp (lam * T) * dist (U N) ((uniformSeq k).interp (Vs k) T) ≤
      G (uniformSeq k).mesh := by
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, hQa, hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    have hV0d : V 0 ∈ dom φ := by rw [hV0]; exact hu₀
    obtain ⟨mm, -, htQ⟩ := Q.exists_cell hTpos (Q.le_t_index T)
    have hnode := dist_node_le_sqrt_bilinearDistSq P Q U V N htQ
    have hcomp := IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le hlam hlsc hnb hconv hP hQa
      hU hU0 hV hV0d hT
    obtain ⟨hQ1, hQ2, hQ3⟩ := hV.comparison_terms_le hnb hV0d hlam (fun n => (hQa n).le) hT
      (Q.le_t_index T)
    have hh := Q.mesh_pos
    have hδ := hV.dist_step_le_of_drop hnb hV0d htQ hdQ
    -- split the integrals of the comparison
    have hiP2 := (intervalIntegrable_exp_mul_interpStepDist_sq P U (2 * lam) hT).const_mul
      (max (-lam) 0)
    have hiQ2 := (intervalIntegrable_exp_mul_interpStepDist_sq Q V (2 * lam) hT).const_mul |lam|
    have hiP1 := (intervalIntegrable_exp_mul_interpStepDist P U lam hT).const_mul |lam|
    have hiQ1 := (intervalIntegrable_exp_mul_interpStepDist Q V lam hT).const_mul |lam|
    have hJ : ∫ r in (0 : ℝ)..T, Real.exp (2 * lam * r) * max (-lam) 0 *
          (interpStepDist P U r ^ 2 + interpStepDist Q V r ^ 2) =
        (∫ r in (0 : ℝ)..T, Real.exp (2 * lam * r) * max (-lam) 0 * interpStepDist P U r ^ 2) +
          ∫ r in (0 : ℝ)..T, |lam| * (Real.exp (2 * lam * r) * interpStepDist Q V r ^ 2) := by
      have e1 : ∫ r in (0 : ℝ)..T, Real.exp (2 * lam * r) * max (-lam) 0 * interpStepDist P U r ^ 2 =
          ∫ r in (0 : ℝ)..T, max (-lam) 0 * (Real.exp (2 * lam * r) * interpStepDist P U r ^ 2) :=
        intervalIntegral.integral_congr fun r _ => by ring
      rw [e1, ← intervalIntegral.integral_add hiP2 hiQ2]
      refine intervalIntegral.integral_congr fun r _ => ?_
      simp only [hmax]; ring
    have hI : ∫ r in (0 : ℝ)..T, |lam| * Real.exp (lam * r) *
          (interpStepDist P U r + interpStepDist Q V r) =
        B + ∫ r in (0 : ℝ)..T, |lam| * (Real.exp (lam * r) * interpStepDist Q V r) := by
      have e1 : B = ∫ r in (0 : ℝ)..T, |lam| * (Real.exp (lam * r) * interpStepDist P U r) :=
        intervalIntegral.integral_congr fun r _ => by ring
      rw [e1, ← intervalIntegral.integral_add hiP1 hiQ1]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [hJ, hI, hV0] at hcomp
    have hsq : Real.sqrt (dist (U 0) u₀ ^ 2 + residualSup P φ U lam T + residualSup Q φ V lam T +
        ((∫ r in (0 : ℝ)..T, Real.exp (2 * lam * r) * max (-lam) 0 * interpStepDist P U r ^ 2) +
          ∫ r in (0 : ℝ)..T, |lam| * (Real.exp (2 * lam * r) * interpStepDist Q V r ^ 2))) ≤
        Real.sqrt (A + Q.mesh * K) := by
      apply Real.sqrt_le_sqrt
      have := mul_le_mul_of_nonneg_left hdQ hh.le
      simp only [A]; linarith
    have hIQ : ∫ r in (0 : ℝ)..T, |lam| * (Real.exp (lam * r) * interpStepDist Q V r) ≤
        Q.mesh * Real.sqrt (|lam| / 3 * K) := by
      have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdQ (by positivity : (0 : ℝ) ≤ |lam| / 3))
      exact hQ2.trans (mul_le_mul_of_nonneg_left this hh.le)
    have hE := Real.exp_pos (lam * T)
    have h1 := mul_le_mul_of_nonneg_left hnode hE.le
    have h2 := mul_le_mul_of_nonneg_left hδ hE.le
    simp only [G]
    nlinarith
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (tendsto_const_nhds.dist hlim)) hG hbound

/-- **AGS Corollary 4.2.3, (4.2.10)**, for `λ = 0`, at the nodes `T = t_N`: with `u` the
minimizing movement from `u₀ ∈ D(φ)` and `U` a discrete solution from `U⁰ ∈ D(φ)`,
`d²(U^N, u(T)) ≤ d²(U⁰, u₀) + ∫_0^T R_τ`. Between nodes the inequality fails for `Ū_τ`. -/
theorem IsDiscreteSolution.dist_sq_le_of_isMM (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctionalAllBases φ 0) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) {P : Partition} {U : ℕ → X}
    (hU : IsDiscreteSolution φ 2 P U) (hU0 : U 0 ∈ dom φ) (N : ℕ) :
    dist (U N) (u (P.t N)) ^ 2 ≤ dist (U 0) u₀ ^ 2 + ∫ t in (0 : ℝ)..P.t N, residual P φ U t := by
  set T := P.t N with hTdef
  have hT : 0 ≤ T := P.t_nonneg N
  set C := dist (U 0) u₀ ^ 2 + ∫ t in (0 : ℝ)..T, residual P φ U t
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hT0 : T = 0 := P.t_zero
    simp only [C, hT0, hu0, intervalIntegral.integral_same, add_zero, le_refl]
  have hTpos : 0 < T := by
    have := P.t_strictMono hN; rwa [P.t_zero] at this
  obtain ⟨Vs, K, hK, hlim, hgood⟩ := exists_family_tendsto hlsc hnb le_rfl hconv hu₀ hu hu0 hT
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  have hbound : ∀ᶠ k in atTop, dist (U N) ((uniformSeq k).interp (Vs k) T) ≤
      Real.sqrt (C + (uniformSeq k).mesh * K) + Real.sqrt (2 * (uniformSeq k).mesh * K) ∧
      0 ≤ C + (uniformSeq k).mesh * K := by
    filter_upwards [hgood] with k hk
    obtain ⟨hV, hV0, -, hdQ⟩ := hk
    set Q := uniformSeq k
    set V := Vs k
    have hV0d : V 0 ∈ dom φ := by rw [hV0]; exact hu₀
    obtain ⟨mm, -, htQ⟩ := Q.exists_cell hTpos (Q.le_t_index T)
    have hnode := dist_node_le_sqrt_bilinearDistSq P Q U V N htQ
    have hδ := hV.dist_step_le_of_drop hnb hV0d htQ hdQ
    have hbil := IsDiscreteSolution.bilinearDistSq_diag_le_zero hlsc hnb hconv hU hU0 hV hV0d hT
    rw [intervalIntegral.integral_add (intervalIntegrable_residual P φ U hT)
      (intervalIntegrable_residual Q φ V hT), hV0] at hbil
    have hRQ := hV.integral_residual_le_mesh hnb hV0d hT (Q.le_t_index T)
    have hRQ' := mul_le_mul_of_nonneg_left hdQ Q.mesh_pos.le
    have hle : bilinearDistSq P Q U V T T ≤ C + Q.mesh * K := by simp only [C]; linarith
    refine ⟨?_, (bilinearDistSq_nonneg P Q U V T T).trans hle⟩
    have := Real.sqrt_le_sqrt hle
    linarith
  have hC : 0 ≤ C := by
    have h := ge_of_tendsto ((hPs.mul_const K).const_add C) (hbound.mono fun k hk => hk.2)
    simpa using h
  have hG : Tendsto (fun k => Real.sqrt (C + (uniformSeq k).mesh * K) +
      Real.sqrt (2 * (uniformSeq k).mesh * K)) atTop (𝓝 (Real.sqrt C)) := by
    have := ((hPs.mul_const K).const_add C).sqrt.add ((hPs.const_mul 2).mul_const K).sqrt
    simpa using this
  have hd : dist (U N) (u T) ≤ Real.sqrt C :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hlim) hG (hbound.mono fun k hk => hk.1)
  calc dist (U N) (u T) ^ 2 ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = C := Real.sq_sqrt hC

end ErrorBounds

section Closure

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- For `λ ≤ 0` and `|λ| |τ| ≤ 1/2`, `λ_τ ≥ 2λ` (from `log x ≥ 1 − 1/x`). -/
theorem two_mul_le_lamTau {lam : ℝ} (hlam : lam ≤ 0) {P : Partition}
    (h : -lam * P.mesh ≤ 1 / 2) : 2 * lam ≤ lamTau lam P := by
  have hm := P.mesh_pos
  set x := 1 + lam * P.mesh
  have hx : 0 < x := by simp only [x]; linarith
  rw [lamTau, le_div_iff₀ hm]
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hinv : x⁻¹ ≤ 1 - 2 * (lam * P.mesh) := by
    rw [← one_div, div_le_iff₀ hx]
    simp only [x]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hlam hm.le]
  linarith

omit [CompleteSpace X] in
/-- The energy along a discrete solution decreases. -/
theorem IsDiscreteSolution.toReal_energy_antitone (hnb : NeverBot φ) {P : Partition}
    {U : ℕ → X} (hU : IsDiscreteSolution φ 2 P U) (h0 : U 0 ∈ dom φ) {m n : ℕ} (hmn : m ≤ n) :
    (φ (U n)).toReal ≤ (φ (U m)).toReal := by
  have hanti : Antitone (φ ∘ U) :=
    antitone_nat_of_succ_le fun k => le_of_mem_resolvent (φ := φ) two_pos (P.step_pos k) (hU k)
  exact EReal.toReal_le_toReal (hanti hmn) (hnb _) (hU.mem_dom hnb h0 m).ne

/-- **Comparison with data of finite energy** (the step in the proof of Corollary 4.2.5), for
`λ ≤ 0`: given a family with initial data in `cl D(φ)` converging to `u₀` and `v₀ ∈ D(φ)`, the
discrete solutions `Vₖ` from `v₀` on the same partitions satisfy, on `[0, T]`,
`d(Ū_k, V̄_k) ≤ aₖ` with `aₖ → √(e^{−4λ(T+1)} d²(u₀, v₀))` (Lemma 4.2.4). -/
theorem exists_family_near (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ v₀ : X}
    (hv₀ : v₀ ∈ dom φ) {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ Vs : ℕ → ℕ → X,
      (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Vs k) ∧ φ (Vs k 0) ≤ ((φ v₀).toReal : ℝ)) ∧
      Tendsto (fun k => Vs k 0) atTop (𝓝 v₀) ∧
      ∃ a : ℕ → ℝ, Tendsto a atTop
          (𝓝 (Real.sqrt (Real.exp (-4 * lam * (T + 1)) * dist u₀ v₀ ^ 2))) ∧
        ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, dist ((Ps k).interp (Us k) t) ((Ps k).interp (Vs k) t) ≤ a k := by
  set δ := 1 / (2 * (1 - lam))
  have h1l : (0 : ℝ) < 1 - lam := by linarith
  have hδmul : (1 - lam) * δ = 1 / 2 := by simp only [δ]; field_simp [h1l.ne']
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hδ' : δ ≤ 1 / (1 - lam) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hex : ∀ k, (Ps k).mesh < δ → ∃ V : ℕ → X, V 0 = v₀ ∧ IsDiscreteSolution φ 2 (Ps k) V :=
    fun k h => exists_isDiscreteSolution_of_convex hlsc hnb hconv
      ((Ps k).admissible_of_mesh_lt hlam (h.trans_le hδ')) (subset_closure hv₀)
  let Vs : ℕ → ℕ → X := fun k => if h : (Ps k).mesh < δ then (hex k h).choose else fun _ => v₀
  have hVs : ∀ k, (Ps k).mesh < δ → Vs k 0 = v₀ ∧ IsDiscreteSolution φ 2 (Ps k) (Vs k) :=
    fun k h => by simp only [Vs, h, ↓reduceDIte]; exact (hex k h).choose_spec
  set Sv := (φ v₀).toReal
  have hSv : φ v₀ ≤ (Sv : EReal) := EReal.le_coe_toReal hv₀.ne
  have hev := hPs.eventually (eventually_lt_nhds hδ)
  have hVs' : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Vs k) ∧ φ (Vs k 0) ≤ Sv :=
    hev.mono fun k hk => ⟨(hVs k hk).2, by rw [(hVs k hk).1]; exact hSv⟩
  have hV0 : Tendsto (fun k => Vs k 0) atTop (𝓝 v₀) :=
    tendsto_const_nhds.congr' (hev.mono fun k hk => (hVs k hk).1.symm)
  refine ⟨Vs, hVs', hV0, ?_⟩
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv ⟨v₀, hv₀⟩
  set K := dropBound Sv m τs (1 + dist v₀ us) T
  have hK : 0 ≤ K := dropBound_nonneg _ _ _ _ _
  set C := Real.exp (-4 * lam * (T + 1))
  have hC1 : 1 ≤ C := Real.one_le_exp (by nlinarith)
  refine ⟨fun k => Real.sqrt (C * (dist (Us k 0) v₀ ^ 2 + 2 * (Ps k).mesh * K)), ?_, ?_⟩
  · have := (((((hU0.dist (tendsto_const_nhds (x := v₀))).pow 2).add
      ((hPs.const_mul 2).mul_const K)).const_mul C).sqrt)
    simpa using this
  filter_upwards [eventually_good hnb hlam hτs hm hPs hVs' hV0 hT, hev, hUs] with k hk hk' hkU
  obtain ⟨hV, hVd, -, hdrop⟩ := hk
  obtain ⟨hU, hUcl⟩ := hkU
  set P := Ps k
  set U := Us k
  set V := Vs k
  have hVv : V 0 = v₀ := (hVs k hk').1
  have hm0 := P.mesh_pos
  have hmesh1 : 0 < 1 + lam * P.mesh := by
    have : (1 - lam) * P.mesh < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hk' h1l
      rwa [hδmul] at this
    nlinarith
  have hY0 : 0 ≤ dist (U 0) v₀ ^ 2 + 2 * P.mesh * K := by positivity
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | htpos
  · subst h0
    rw [P.interp_zero, P.interp_zero, hVv]
    calc dist (U 0) v₀ = Real.sqrt (dist (U 0) v₀ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (C * (dist (U 0) v₀ ^ 2 + 2 * P.mesh * K)) := by
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (dist (U 0) v₀)]
  obtain ⟨n, hnN, htn⟩ := P.exists_cell htpos ((ht.2).trans (P.le_t_index T))
  obtain ⟨-, h2⟩ := IsDiscreteSolution.exp_dist_sq_interp_le hlsc hnb hconv hlam hmesh1 hU hV
    hUcl hVd htn
  rw [P.interp_of_mem_Ioc U htn, P.interp_of_mem_Ioc V htn]
  rw [hVv] at h2
  -- the drop up to `n + 1` is at most `K`
  have hdn : (φ v₀).toReal - (φ (V (n + 1))).toReal ≤ K := by
    have := hV.toReal_energy_antitone hnb hVd (show n + 1 ≤ P.index T by omega)
    rw [hVv] at hdrop
    linarith
  -- the exponential weight
  have hlt := two_mul_le_lamTau hlam (P := P) (by
    have : (1 - lam) * P.mesh < 1 / 2 := by
      have := mul_lt_mul_of_pos_left hk' h1l
      rwa [hδmul] at this
    nlinarith)
  have htn1 : P.t (n + 1) ≤ T + 1 := by
    have h1 : P.t (n + 1) ≤ P.t (P.index T) := P.t_strictMono.monotone (by omega)
    have h2 := P.t_index_le_add_mesh hT
    have h3 : P.mesh ≤ 1 := by
      have : δ ≤ 1 := by
        simp only [δ]; rw [div_le_one (by linarith)]; linarith
      linarith
    linarith
  have hexp : Real.exp (-(2 * lamTau lam P * P.t (n + 1))) ≤ C := by
    apply Real.exp_le_exp.2
    have hl0 : lamTau lam P ≤ 0 :=
      ((lamTau_le_log_div_step hmesh1 0).1.trans (lamTau_le_log_div_step hmesh1 0).2).trans hlam
    have ht0 := P.t_nonneg (n + 1)
    nlinarith
  have hsq : dist (U (n + 1)) (V (n + 1)) ^ 2 ≤ C * (dist (U 0) v₀ ^ 2 + 2 * P.mesh * K) := by
    have hE := Real.exp_pos (2 * lamTau lam P * P.t (n + 1))
    have hX : dist (U 0) v₀ ^ 2 + 2 * P.mesh * ((φ v₀).toReal - (φ (V (n + 1))).toReal) ≤
        dist (U 0) v₀ ^ 2 + 2 * P.mesh * K := by
      have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ 2 * P.mesh)
      linarith
    have h3 : dist (U (n + 1)) (V (n + 1)) ^ 2 ≤
        Real.exp (-(2 * lamTau lam P * P.t (n + 1))) * (dist (U 0) v₀ ^ 2 + 2 * P.mesh * K) := by
      rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hE]
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_right hexp hY0)
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- **Two families with data in `cl D(φ)`** (the core of Corollary 4.2.5), for `λ ≤ 0`: for every
`ε > 0` the piecewise constant interpolants are eventually `ε`-close on `[0, T]`. -/
theorem exists_dist_interp_lt_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X}
    {Ps Qs : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    (hQs : Tendsto (fun k => (Qs k).mesh) atTop (𝓝 0)) {Us Ws : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hWs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Qs k) (Ws k) ∧ Ws k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) (hW0 : Tendsto (fun k => Ws k 0) atTop (𝓝 u₀))
    {T : ℝ} (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ K0 : ℕ, ∀ k ≥ K0, ∀ j ≥ K0, ∀ t ∈ Icc 0 T,
      dist ((Ps k).interp (Us k) t) ((Qs j).interp (Ws j) t) < ε := by
  have hu₀ : u₀ ∈ closure (dom φ) :=
    isClosed_closure.mem_of_tendsto hU0 (hUs.mono fun k hk => hk.2)
  set C := Real.exp (-4 * lam * (T + 1))
  have hC : 0 < Real.sqrt C := Real.sqrt_pos.2 (Real.exp_pos _)
  obtain ⟨v₀, hv₀, hdv⟩ := Metric.mem_closure_iff.1 hu₀ (ε / (8 * Real.sqrt C)) (by positivity)
  have hL : Real.sqrt (C * dist u₀ v₀ ^ 2) < ε / 8 := by
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq dist_nonneg]
    rw [lt_div_iff₀ (by positivity)] at hdv
    nlinarith
  obtain ⟨Vs, hVs, hV0, a, ha, hna⟩ := exists_family_near hlsc hnb hlam hconv hv₀ hPs hUs hU0 hT
  obtain ⟨Vs', hVs', hV0', b, hb, hnb'⟩ := exists_family_near hlsc hnb hlam hconv hv₀ hQs hWs hW0 hT
  obtain ⟨f, g, hf, hg, K1, hK1⟩ := exists_dist_interp_le_of_families hlsc hnb hlam hconv hPs hQs
    hVs hVs' hV0 hV0' hT
  have e4 : ε / 8 < ε / 4 := by linarith
  have ea := ha.eventually (eventually_lt_nhds (hL.trans e4))
  have eb := hb.eventually (eventually_lt_nhds (hL.trans e4))
  have ef := hf.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4))
  have eg := hg.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨K2, hK2⟩ := eventually_atTop.1 (((ea.and hna).and ef))
  obtain ⟨K3, hK3⟩ := eventually_atTop.1 (((eb.and hnb').and eg))
  refine ⟨max K1 (max K2 K3), fun k hk j hj t ht => ?_⟩
  have hk1 : K1 ≤ k := le_of_max_le_left hk
  have hk2 : K2 ≤ k := le_of_max_le_left (le_of_max_le_right hk)
  have hj1 : K1 ≤ j := le_of_max_le_left hj
  have hj3 : K3 ≤ j := le_of_max_le_right (le_of_max_le_right hj)
  obtain ⟨⟨hak, hnak⟩, hfk⟩ := hK2 k hk2
  obtain ⟨⟨hbj, hnbj⟩, hgj⟩ := hK3 j hj3
  have h1 := hnak t ht
  have h2 := hK1 k hk1 j hj1 t ht
  have h3 := hnbj t ht
  have htri := dist_triangle4 ((Ps k).interp (Us k) t) ((Ps k).interp (Vs k) t)
    ((Qs j).interp (Vs' j) t) ((Qs j).interp (Ws j) t)
  rw [dist_comm ((Qs j).interp (Vs' j) t)] at htri
  linarith

/-- **AGS Corollary 4.2.5, convergence.** Under Assumption 4.0.1 (any `λ`), if `Pₖ` has mesh
`→ 0` and the discrete solutions `Uₖ` start in `cl D(φ)` with `Uₖ⁰ → u₀` ((4.2.13)), the piecewise
constant interpolants converge uniformly on every `[0, T]`. -/
theorem tendstoUniformlyOn_interp_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {Ps : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) :
    ∃ u : ℝ → X, ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
  have hcauchy : ∀ T, UniformCauchySeqOn (fun k => (Ps k).interp (Us k)) atTop (Icc 0 T) := by
    intro T
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    rcases lt_or_ge T 0 with hT | hT
    · exact ⟨0, fun _ _ _ _ x hx => absurd (hx.1.trans hx.2) (by linarith)⟩
    exact exists_dist_interp_lt_of_closure hlsc hnb (min_le_right lam 0)
      (hconv.mono (min_le_left lam 0)) hPs hPs hUs hUs hU0 hU0 hT hε
  have : Nonempty X := ⟨u₀⟩
  refine ⟨fun t => limUnder atTop (fun k => (Ps k).interp (Us k) t), fun T => ?_⟩
  refine (hcauchy T).tendstoUniformlyOn_of_tendsto fun t ht => ?_
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hcauchy T).cauchySeq ht))

/-- **AGS Corollary 4.2.5, independence of the approximating data.** -/
theorem eq_of_tendsto_interp_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} {Ps Qs : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    (hQs : Tendsto (fun k => (Qs k).mesh) atTop (𝓝 0)) {Us Ws : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hWs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Qs k) (Ws k) ∧ Ws k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) (hW0 : Tendsto (fun k => Ws k 0) atTop (𝓝 u₀))
    {u w : ℝ → X} (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t)))
    (hw : ∀ t, 0 ≤ t → Tendsto (fun k => (Qs k).interp (Ws k) t) atTop (𝓝 (w t)))
    {t : ℝ} (ht : 0 ≤ t) : u t = w t := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨K0, hK0⟩ := exists_dist_interp_lt_of_closure hlsc hnb (min_le_right lam 0)
    (hconv.mono (min_le_left lam 0)) hPs hQs hUs hWs hU0 hW0 ht hε
  exact le_of_tendsto (hu t ht |>.dist (hw t ht))
    (eventually_atTop.2 ⟨K0, fun k hk => (hK0 k hk k hk t ⟨ht, le_rfl⟩).le⟩)

/-- **AGS Corollary 4.2.5, the limit.** For `u₀ ∈ cl D(φ)` there is a curve `u` with `u(0) = u₀`,
`u ∈ MM(Φ; u₀)` (Definition 2.0.6, `σ` the metric topology), such that every family of discrete
solutions satisfying (4.2.13) converges to `u` uniformly on every `[0, T]`. -/
theorem exists_isMM_of_closure (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ : X} (hu₀ : u₀ ∈ closure (dom φ)) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsMM inferInstance φ 2 u₀ u ∧
      ∀ (Ps : ℕ → Partition), Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
        ∀ Us : ℕ → ℕ → X,
          (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ)) →
          Tendsto (fun k => Us k 0) atTop (𝓝 u₀) →
          ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
  set l := min lam 0
  have hl : l ≤ 0 := min_le_right _ _
  have hconv0 : HasConvexMMFunctionalAllBases φ l := hconv.mono (min_le_left _ _)
  set δ := 1 / (1 - l)
  have hδ : 0 < δ := one_div_pos.2 (by linarith)
  have hex : ∀ P : Partition, P.mesh < δ → ∃ U : ℕ → X, U 0 = u₀ ∧ IsDiscreteSolution φ 2 P U :=
    fun P h => exists_isDiscreteSolution_of_convex hlsc hnb hconv0
      (P.admissible_of_mesh_lt hl h) hu₀
  let U : Partition → ℕ → X := fun P => if h : P.mesh < δ then (hex P h).choose else fun _ => u₀
  have hU : ∀ P : Partition, P.mesh < δ → U P 0 = u₀ ∧ IsDiscreteSolution φ 2 P (U P) :=
    fun P h => by simp only [U, h, ↓reduceDIte]; exact (hex P h).choose_spec
  have hfam : ∀ Ps : ℕ → Partition, Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
      (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (U (Ps k)) ∧ U (Ps k) 0 ∈ closure (dom φ)) ∧
        Tendsto (fun k => U (Ps k) 0) atTop (𝓝 u₀) := fun Ps hPs => by
    have hev := hPs.eventually (eventually_lt_nhds hδ)
    refine ⟨hev.mono fun k hk => ⟨(hU _ hk).2, by rw [(hU _ hk).1]; exact hu₀⟩, ?_⟩
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => (hU _ hk).1.symm)
  have hPs0 : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨u, hu⟩ := tendstoUniformlyOn_interp_of_closure hlsc hnb hconv hPs0
    (hfam uniformSeq hPs0).1 (hfam uniformSeq hPs0).2
  have hu_pt : ∀ t, 0 ≤ t →
      Tendsto (fun k => (uniformSeq k).interp (U (uniformSeq k)) t) atTop (𝓝 (u t)) :=
    fun t ht => (hu t).tendsto_at ⟨ht, le_rfl⟩
  have key : ∀ (Ps : ℕ → Partition), Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0) →
      ∀ Us : ℕ → ℕ → X,
        (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ)) →
        Tendsto (fun k => Us k 0) atTop (𝓝 u₀) →
        ∀ T, TendstoUniformlyOn (fun k => (Ps k).interp (Us k)) u atTop (Icc 0 T) := by
    intro Ps hPs Us hUs hU0 T
    obtain ⟨u', hu'⟩ := tendstoUniformlyOn_interp_of_closure hlsc hnb hconv hPs hUs hU0
    have heq : ∀ t, 0 ≤ t → u' t = u t := fun t ht =>
      eq_of_tendsto_interp_of_closure hlsc hnb hconv hPs hPs0 hUs (hfam uniformSeq hPs0).1 hU0
        (hfam uniformSeq hPs0).2 (fun t ht => (hu' t).tendsto_at ⟨ht, le_rfl⟩) hu_pt ht
    exact (hu' T).congr_right fun t ht => heq t ht.1
  refine ⟨u, ?_, ⟨δ, hδ, U, fun P h => (hU P h).2, ⟨0, fun P h => by rw [(hU P h).1, dist_self]⟩,
    fun Ps hPs => ⟨?_, fun t ht => (key Ps hPs _ (hfam Ps hPs).1 (hfam Ps hPs).2 t).tendsto_at
      ⟨ht, le_rfl⟩⟩⟩, key⟩
  · have h0 := hu_pt 0 le_rfl
    simp only [Partition.interp_zero] at h0
    exact tendsto_nhds_unique h0 (hfam uniformSeq hPs0).2
  · have hev := hPs.eventually (eventually_lt_nhds hδ)
    exact tendsto_const_nhds.congr' (hev.mono fun k hk => by
      show φ u₀ = φ (U (Ps k) 0); rw [(hU _ hk).1])

end Closure

section Contraction

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {φ : X → EReal}

omit [CompleteSpace X] in
/-- `λ_τ → λ` as `|τ| → 0`: `λ / (1 + λ|τ|) ≤ λ_τ ≤ λ`. -/
theorem tendsto_lamTau {lam : ℝ} {Ps : ℕ → Partition}
    (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) :
    Tendsto (fun k => lamTau lam (Ps k)) atTop (𝓝 lam) := by
  have hden := (hPs.const_mul lam).const_add 1
  simp only [mul_zero, add_zero] at hden
  have hlow : Tendsto (fun k => lam / (1 + lam * (Ps k).mesh)) atTop (𝓝 lam) := by
    have h := (tendsto_const_nhds (x := lam)).div hden one_ne_zero
    rw [div_one] at h
    exact h
  have hev := hden.eventually (eventually_gt_nhds one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hev] with k hk
    have hm := (Ps k).mesh_pos
    set x := 1 + lam * (Ps k).mesh with hxdef
    have hx : 0 < x := hk
    rw [lamTau, le_div_iff₀ hm]
    have hlog := Real.one_sub_inv_le_log_of_pos hx
    have e : 1 - x⁻¹ = lam * (Ps k).mesh / x := by
      rw [eq_div_iff hx.ne', sub_mul, inv_mul_cancel₀ hx.ne', hxdef]; ring
    rw [div_mul_eq_mul_div]
    linarith
  · filter_upwards [hev] with k hk
    have hk' : 0 < 1 + lam * (Ps k).mesh := hk
    exact (lamTau_le_log_div_step hk' 0).1.trans (lamTau_le_log_div_step hk' 0).2

/-- **(4.2.12) in the limit**, for `λ ≤ 0`: let a family with data in `cl D(φ)`, `Uₖ⁰ → u₀`,
converge pointwise to `u`, and let `w` be the limit of every family satisfying (4.2.7) with
initial limit `w₀ ∈ D(φ)`. Then `e^{λt} d(u(t), w(t)) ≤ d(u₀, w₀)`. -/
theorem exp_dist_le_of_tendsto_interp_dom (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ w₀ : X}
    (hw₀ : w₀ ∈ dom φ) {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0))
    {Us : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) {u w : ℝ → X}
    (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t)))
    (hw0 : w 0 = w₀)
    (keyw : ∀ (S : ℝ) (Qs : ℕ → Partition), Tendsto (fun k => (Qs k).mesh) atTop (𝓝 0) →
      ∀ Ws : ℕ → ℕ → X,
        (∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Qs k) (Ws k) ∧ φ (Ws k 0) ≤ S) →
        Tendsto (fun k => Ws k 0) atTop (𝓝 w₀) →
        ∀ T, TendstoUniformlyOn (fun k => (Qs k).interp (Ws k)) w atTop (Icc 0 T))
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (lam * t) * dist (u t) (w t) ≤ dist u₀ w₀ := by
  have hu0 : u 0 = u₀ := by
    have h0 := hu 0 le_rfl
    simp only [Partition.interp_zero] at h0
    exact tendsto_nhds_unique h0 hU0
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0; rw [hu0, hw0, mul_zero, Real.exp_zero, one_mul]
  obtain ⟨Ws, hWs, hW0, -⟩ := exists_family_near hlsc hnb hlam hconv hw₀ hPs hUs hU0 ht
  have hwt := (keyw _ Ps hPs Ws hWs hW0 t).tendsto_at ⟨ht, le_rfl⟩
  obtain ⟨τs, hτs, us, m, hm⟩ := exists_real_le_moreauYosidaP_two hlsc hnb hconv ⟨w₀, hw₀⟩
  set K := dropBound (φ w₀).toReal m τs (1 + dist w₀ us) t
  have hgood := eventually_good hnb hlam hτs hm hPs hWs hW0 ht
  have hev := hPs.eventually (eventually_lt_nhds (one_div_pos.2 (by linarith : (0 : ℝ) < 1 - lam)))
  have hbound : ∀ᶠ k in atTop,
      Real.exp (2 * lamTau lam (Ps k) * (t + (Ps k).mesh)) *
          dist ((Ps k).interp (Us k) t) ((Ps k).interp (Ws k) t) ^ 2 ≤
        dist (Us k 0) (Ws k 0) ^ 2 + 2 * (Ps k).mesh * K := by
    filter_upwards [hgood, hev, hUs] with k hk hk' hkU
    obtain ⟨hW, hWd, -, hdrop⟩ := hk
    obtain ⟨hU, hUcl⟩ := hkU
    set P := Ps k
    have hmesh1 : 0 < 1 + lam * P.mesh := by
      rw [lt_div_iff₀ (by linarith)] at hk'
      nlinarith [P.mesh_pos]
    obtain ⟨n, hnN, htn⟩ := P.exists_cell htpos (P.le_t_index t)
    obtain ⟨h1, h2⟩ := IsDiscreteSolution.exp_dist_sq_interp_le hlsc hnb hconv hlam hmesh1 hU hW
      hUcl hWd htn
    have hdn : (φ (Ws k 0)).toReal - (φ (Ws k (n + 1))).toReal ≤ K := by
      have := hW.toReal_energy_antitone hnb hWd (show n + 1 ≤ P.index t by omega)
      linarith
    have := mul_le_mul_of_nonneg_left hdn (by positivity [P.mesh_pos] : (0 : ℝ) ≤ 2 * P.mesh)
    linarith
  have hL : Tendsto (fun k => Real.exp (2 * lamTau lam (Ps k) * (t + (Ps k).mesh)) *
      dist ((Ps k).interp (Us k) t) ((Ps k).interp (Ws k) t) ^ 2) atTop
      (𝓝 (Real.exp (2 * lam * (t + 0)) * dist (u t) (w t) ^ 2)) :=
    ((Real.continuous_exp.tendsto _).comp (((tendsto_lamTau hPs).const_mul 2).mul
      (tendsto_const_nhds.add hPs))).mul (((hu t ht).dist hwt).pow 2)
  have hR : Tendsto (fun k => dist (Us k 0) (Ws k 0) ^ 2 + 2 * (Ps k).mesh * K) atTop
      (𝓝 (dist u₀ w₀ ^ 2 + 2 * 0 * K)) :=
    ((hU0.dist hW0).pow 2).add ((hPs.const_mul 2).mul_const K)
  have hle := le_of_tendsto_of_tendsto hL hR hbound
  simp only [add_zero, mul_zero, zero_mul] at hle
  have hsq : (Real.exp (lam * t) * dist (u t) (w t)) ^ 2 ≤ dist u₀ w₀ ^ 2 := by
    have e : (Real.exp (lam * t) * dist (u t) (w t)) ^ 2 =
        Real.exp (2 * lam * t) * dist (u t) (w t) ^ 2 := by
      rw [show 2 * lam * t = lam * t + lam * t by ring, Real.exp_add]; ring
    rw [e]; exact hle
  exact (sq_le_sq₀ (by positivity) dist_nonneg).1 hsq

/-- **AGS Proposition 4.3.1** ((4.3.1)), for `λ ≤ 0`: if two families on the same partitions,
with data in `cl D(φ)` converging to `u₀` and `v₀`, converge pointwise to `u` and `v`, then
`d(u(t), v(t)) ≤ e^{−λt} d(u₀, v₀)`. -/
theorem dist_le_exp_of_tendsto_interp (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ)
    {lam : ℝ} (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ v₀ : X}
    {Ps : ℕ → Partition} (hPs : Tendsto (fun k => (Ps k).mesh) atTop (𝓝 0)) {Us Vs : ℕ → ℕ → X}
    (hUs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Us k) ∧ Us k 0 ∈ closure (dom φ))
    (hVs : ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (Ps k) (Vs k) ∧ Vs k 0 ∈ closure (dom φ))
    (hU0 : Tendsto (fun k => Us k 0) atTop (𝓝 u₀)) (hV0 : Tendsto (fun k => Vs k 0) atTop (𝓝 v₀))
    {u v : ℝ → X} (hu : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Us k) t) atTop (𝓝 (u t)))
    (hv : ∀ t, 0 ≤ t → Tendsto (fun k => (Ps k).interp (Vs k) t) atTop (𝓝 (v t)))
    {t : ℝ} (ht : 0 ≤ t) : dist (u t) (v t) ≤ Real.exp (-lam * t) * dist u₀ v₀ := by
  have hv₀ : v₀ ∈ closure (dom φ) :=
    isClosed_closure.mem_of_tendsto hV0 (hVs.mono fun k hk => hk.2)
  have hE := Real.exp_pos (-lam * t)
  have hEE : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w₀, hw₀, hdw⟩ := Metric.mem_closure_iff.1 hv₀ (ε / (2 * Real.exp (-lam * t)))
    (by positivity)
  obtain ⟨w, hw0, -, keyw⟩ := exists_isMM hlsc hnb hconv hw₀
  have h1 := exp_dist_le_of_tendsto_interp_dom hlsc hnb hlam hconv hw₀ hPs hUs hU0 hu hw0 keyw ht
  have h2 := exp_dist_le_of_tendsto_interp_dom hlsc hnb hlam hconv hw₀ hPs hVs hV0 hv hw0 keyw ht
  have h1' : dist (u t) (w t) ≤ Real.exp (-lam * t) * dist u₀ w₀ := by
    have := mul_le_mul_of_nonneg_left h1 hE.le
    rwa [← mul_assoc, hEE, one_mul] at this
  have h2' : dist (v t) (w t) ≤ Real.exp (-lam * t) * dist v₀ w₀ := by
    have := mul_le_mul_of_nonneg_left h2 hE.le
    rwa [← mul_assoc, hEE, one_mul] at this
  have htri := dist_triangle_right (u t) (v t) (w t)
  have hu₀w₀ : dist u₀ w₀ ≤ dist u₀ v₀ + dist v₀ w₀ := dist_triangle _ _ _
  rw [lt_div_iff₀ (by positivity)] at hdw
  have := mul_le_mul_of_nonneg_left hu₀w₀ hE.le
  nlinarith

/-- **AGS Proposition 4.3.1 for minimizing movements**, `λ ≤ 0`: if `u ∈ MM(Φ; u₀)`,
`v ∈ MM(Φ; v₀)` with `u(0) = u₀`, `v(0) = v₀` and `u₀, v₀ ∈ D(φ)`, then
`d(u(t), v(t)) ≤ e^{−λt} d(u₀, v₀)`. -/
theorem IsMM.dist_le_exp (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hlam : lam ≤ 0) (hconv : HasConvexMMFunctionalAllBases φ lam) {u₀ v₀ : X}
    (hu₀ : u₀ ∈ dom φ) (hv₀ : v₀ ∈ dom φ) {u v : ℝ → X} (hu : IsMM inferInstance φ 2 u₀ u)
    (hv : IsMM inferInstance φ 2 v₀ v) (hu0 : u 0 = u₀) (hv0 : v 0 = v₀) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (v t) ≤ Real.exp (-lam * t) * dist u₀ v₀ := by
  obtain ⟨δ1, hδ1, U1, hU1, -, hL1⟩ := hu
  obtain ⟨δ2, hδ2, U2, hU2, -, hL2⟩ := hv
  have hPs : Tendsto (fun k => (uniformSeq k).mesh) atTop (𝓝 0) := tendsto_mesh_uniform
  obtain ⟨hE1, hT1⟩ := hL1 uniformSeq hPs
  obtain ⟨hE2, hT2⟩ := hL2 uniformSeq hPs
  have hfam : ∀ (δ : ℝ), 0 < δ → ∀ (U : Partition → ℕ → X) (w₀ : X), w₀ ∈ dom φ →
      (∀ P : Partition, P.mesh < δ → IsDiscreteSolution φ 2 P (U P)) →
      Tendsto (fun k => φ (U (uniformSeq k) 0)) atTop (𝓝 (φ w₀)) →
      ∀ᶠ k in atTop, IsDiscreteSolution φ 2 (uniformSeq k) (U (uniformSeq k)) ∧
        U (uniformSeq k) 0 ∈ closure (dom φ) := fun δ hδ U w₀ hw₀ hU hE => by
    filter_upwards [hPs.eventually (eventually_lt_nhds hδ),
      hE.eventually (eventually_lt_nhds hw₀)] with k hk hk'
    exact ⟨hU _ hk, subset_closure hk'⟩
  have h01 : Tendsto (fun k => U1 (uniformSeq k) 0) atTop (𝓝 u₀) := by
    simpa only [Partition.interp_zero, hu0] using hT1 0 le_rfl
  have h02 : Tendsto (fun k => U2 (uniformSeq k) 0) atTop (𝓝 v₀) := by
    simpa only [Partition.interp_zero, hv0] using hT2 0 le_rfl
  exact dist_le_exp_of_tendsto_interp hlsc hnb hlam hconv hPs (hfam δ1 hδ1 U1 u₀ hu₀ hU1 hE1)
    (hfam δ2 hδ2 U2 v₀ hv₀ hU2 hE2) h01 h02 hT1 hT2 ht

end Contraction

end GradientFlows
