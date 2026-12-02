module

/- Part of the formalisation of the CurvatureSign project:
   From the curve-adapted node comparison `(GS)+(GM)` and Lemma `l:descent`
   to the discrete EVI with errors (Steps 1–2 of Theorem `t:G`).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Curve.Comparison
public import CurvatureSign.Metric.NodeSum

/-!
# From the curve-adapted comparison to the discrete EVI

Paper: proof of Theorem `t:G`, Steps 1 and 2.

Let `U 0, …, U N` be an exact minimizing movement (`EStanding ψ ℓ τ N U`) with endpoint-admissible
forward geodesics `fwd n` from `U n` to `U (n + 1)` staying in a bounded set `K` of diameter at
most `D`, and suppose `CurveComparison K L Fam r₀ C C₀ Λ ω` and `WeaklyConvexAlong K r₀ Fam ψ lam`
hold with `-ℓ ≤ lam`.

At every node `1 ≤ n < N` and every observer `v ∈ dom ψ ∩ K`:
* `curveWeight_bound` — the signed weight estimate
  `-(lam / 2) c² ≤ -(lam / 2) d²(x, v) + ℓ C₀ D d_n + (ℓ C₀² / 2) d_n²`.
* `curveNodeError` — the observer-independent node error
  `nodeError C ω U fwd n + τ (ℓ C₀ D d_n + (ℓ C₀² / 2) d_n²)`.
* `curve_node_ineq_signed` — the signed node inequality keeping `-(lam / 2) d²(U n, v)`.
* `curve_node_ineq` — the unsigned (`ℓ / 2`) node inequality.
* `curve_sum_ineq` — the summed inequality over `1 ≤ j ≤ k < N` telescoping `L`.
* `discreteEVI_of_curve` — `DiscreteEVI ψ ℓ τ (N - 1) U (curveNodeError …) (2 Λ M τ)`,
  ready to enter `MetricFlows.TwoGrid` and `MetricFlows.Limit`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open MetricFlows (Fsq DiscreteEVI EStanding IsEAdmInterp)

variable {X : Type*} [MetricSpace X]

/-- Signed weight estimate of Theorem `t:G`: if `d ≤ c ≤ d + C₀ a`, `0 ≤ d ≤ D`, `0 ≤ a`,
`0 ≤ C₀`, `0 ≤ ℓ` and `-ℓ ≤ lam`, then
`-(lam / 2) c² ≤ -(lam / 2) d² + ℓ C₀ D a + (ℓ C₀² / 2) a²`. -/
theorem curveWeight_bound {lam ℓ d c a C₀ D : ℝ}
    (hℓ : 0 ≤ ℓ) (hlam : -ℓ ≤ lam) (hd0 : 0 ≤ d) (hdD : d ≤ D)
    (ha0 : 0 ≤ a) (hC₀ : 0 ≤ C₀) (hlo : d ≤ c) (hhi : c ≤ d + C₀ * a) :
    -(lam / 2) * c ^ 2 ≤ -(lam / 2) * d ^ 2 + ℓ * C₀ * D * a + ℓ * C₀ ^ 2 / 2 * a ^ 2 := by
  have hc0 : 0 ≤ c := hd0.trans hlo
  have hsq_lo : d ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hd0 hlo 2
  have hsq_hi : c ^ 2 ≤ (d + C₀ * a) ^ 2 := pow_le_pow_left₀ hc0 hhi 2
  have hdiff_nn : 0 ≤ c ^ 2 - d ^ 2 := sub_nonneg.2 hsq_lo
  have hdiff_le : c ^ 2 - d ^ 2 ≤ 2 * C₀ * D * a + C₀ ^ 2 * a ^ 2 := by
    have hmul : d * (C₀ * a) ≤ D * (C₀ * a) := mul_le_mul_of_nonneg_right hdD (mul_nonneg hC₀ ha0)
    nlinarith
  have hstep1 : -(lam / 2) * (c ^ 2 - d ^ 2) ≤ (ℓ / 2) * (c ^ 2 - d ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
  have hstep2 : (ℓ / 2) * (c ^ 2 - d ^ 2) ≤ (ℓ / 2) * (2 * C₀ * D * a + C₀ ^ 2 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  linarith

/-- The observer-independent node error for Theorem `t:G` at node `n ≥ 1`, adding the
weight-slack contribution `τ (ℓ C₀ D d_n + (ℓ C₀² / 2) d_n²)` to `nodeError`. -/
noncomputable def curveNodeError (C C₀ D ℓ τ : ℝ) (ω : ℝ → ℝ) (U : ℕ → X)
    (fwd : ℕ → ℝ → X) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    nodeError C ω U fwd n + τ * (ℓ * C₀ * D * dseq U n + ℓ * C₀ ^ 2 / 2 * dseq U n ^ 2)

theorem curveNodeError_nonneg {K : Set X} {L : (ℝ → X) → X → ℝ}
    {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D ℓ τ : ℝ} {ω : ℝ → ℝ}
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ) (hτ : 0 ≤ τ)
    (U : ℕ → X) (fwd : ℕ → ℝ → X) (n : ℕ) :
    0 ≤ curveNodeError C C₀ D ℓ τ ω U fwd n := by
  unfold curveNodeError
  split_ifs with hn
  · exact le_rfl
  · unfold nodeError
    simp only [hn, ite_false]
    have h1 : 0 ≤ dseq U n := dist_nonneg
    have h2 := mul_modulus_nonneg hc.ω_mono hc.ω_lim h1
    have h3 : 0 ≤ Real.sqrt (DeltaSq (backGeod fwd n) (fwd n)) + dseq U n ^ 2 +
        dseq U (n + 1) ^ 2 := by positivity
    have h4 := mul_nonneg hc.C_nonneg h3
    have hC₀ := hc.C₀_nonneg
    have h5 : 0 ≤ τ * (ℓ * C₀ * D * dseq U n + ℓ * C₀ ^ 2 / 2 * dseq U n ^ 2) := by positivity
    linarith

section CurveNode

variable {ψ : X → EReal} {K : Set X} {L : (ℝ → X) → X → ℝ}
  {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D lam ℓ τ M : ℝ} {ω : ℝ → ℝ}
  {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {u : ℝ → X}

/-- **Step 1 of Theorem `t:G` (signed form)**: at node `1 ≤ n < N` and observer `v ∈ dom ψ ∩ K`,
`F_v(U n) - F_v(U (n-1)) + L(fwd n; v) - L(fwd (n-1); v) ≤ τ [ψ(v) - ψ(U n) - (lam/2) d²(U n, v)] + curveNodeError`. -/
theorem curve_node_ineq_signed (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hlam : -ℓ ≤ lam) (hI_lam : ∀ n < N, EndpointInequality ψ lam (fwd n))
    (hgeodK : ∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀)
    {v : X} (hv : v ∈ dom ψ) (hvK : v ∈ K) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    Fsq v (U n) - Fsq v (U (n - 1)) + L (fwd n) v - L (fwd (n - 1)) v ≤
      τ * ((ψ v).toReal - (ψ (U n)).toReal - lam / 2 * dist (U n) v ^ 2) +
        curveNodeError C C₀ D ℓ τ ω U fwd n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hτ := hS.tau_pos
  have hm : m < N := by omega
  have hUa : U m ∈ dom ψ := hS.mem_dom hm.le
  have hUx : U (m + 1) ∈ dom ψ := hS.mem_dom hm
  have hprev_btw := hI.between m hm
  have hcurr_btw := hI.between (m + 1) hnN
  have hprev_in : GeodIn K r₀ (fwd m) :=
    ⟨hprev_btw.1, hgeodK m hm, by rw [hprev_btw.2.1, hprev_btw.2.2]; exact (hM m hm).trans hMr⟩
  have hcurr_in : GeodIn K r₀ (fwd (m + 1)) :=
    ⟨hcurr_btw.1, hgeodK (m + 1) hnN,
      by rw [hcurr_btw.2.1, hcurr_btw.2.2]; exact (hM (m + 1) hnN).trans hMr⟩
  have hjoin : fwd m 1 = fwd (m + 1) 0 := by rw [hprev_btw.2.2, hcurr_btw.2.1]
  -- Convexity along `fwd m` gives a weighted comparison curve `(σ, c) ∈ Fam (fwd m) v`.
  have hprev_conv : ∀ s ∈ Icc (0 : ℝ) 1,
      ψ (fwd m s) ≤ (((1 - s) * (ψ (fwd m 0)).toReal + s * (ψ (fwd m 1)).toReal -
        lam / 2 * s * (1 - s) * dist (fwd m 0) (fwd m 1) ^ 2 : ℝ) : EReal) :=
    hI_lam m hm (by rw [hprev_btw.2.1]; exact hUa) (by rw [hprev_btw.2.2]; exact hUx)
  obtain ⟨σ, c, hmem, hσ_conv⟩ := hconv (fwd m) v hprev_in
    (by rw [hprev_btw.2.1]; exact hUa) (by rw [hprev_btw.2.2]; exact hUx) hprev_conv hv hvK
  have hσ0 : σ 0 = U (m + 1) := by
    rw [(hc.fam_curve (fwd m) v σ c hprev_in hvK hmem).2.1, hprev_btw.2.2]
  have hσ_conv' : ∀ s ∈ Icc (0 : ℝ) 1,
      ψ (σ s) ≤ (((1 - s) * (ψ (U (m + 1))).toReal + s * (ψ v).toReal -
        lam / 2 * s * (1 - s) * c ^ 2 : ℝ) : EReal) := by
    simpa [hprev_btw.2.2] using hσ_conv
  -- Apply Lemma `l:descent` at node `U (m + 1)`.
  have hdesc : metricInitialDescent (U m) σ ≤
      ((τ * ((ψ v).toReal - (ψ (U (m + 1))).toReal - lam / 2 * c ^ 2) : ℝ) : EReal) :=
    l_descent hS.neverBot hτ hUx hσ0 (fun _ _ => mem_univ _)
      (fun y _ => hS.scheme.step m hm y) hσ_conv'
  -- Apply `(GS)` to `fwd m` and `fwd (m + 1)`.
  have hGS := hc.GS (fwd m) (fwd (m + 1)) v σ c hprev_in hcurr_in hjoin hvK hmem
  have hcomb : ((Ftilde L (fwd (m + 1)) v - Ftilde L (fwd m) v : ℝ) : EReal) ≤
      ((τ * ((ψ v).toReal - (ψ (U (m + 1))).toReal - lam / 2 * c ^ 2) +
        (C * (Real.sqrt (DeltaSq (fun t => fwd m (1 - t)) (fwd (m + 1))) +
            dist (fwd m 0) (fwd m 1) ^ 2 + dist (fwd (m + 1) 0) (fwd (m + 1) 1) ^ 2) +
          dist (fwd m 0) (fwd m 1) * ω (dist (fwd m 0) (fwd m 1))) : ℝ) : EReal) := by
    rw [EReal.coe_add]
    exact hGS.trans (add_le_add (by rwa [hprev_btw.2.1]) le_rfl)
  have hreal := EReal.coe_le_coe_iff.1 hcomb
  -- Bound `-(lam/2) c²` via `curveWeight_bound`.
  have hw := hc.weight_bound (fwd m) v σ c hprev_in hvK hmem
  rw [hprev_btw.2.1, hprev_btw.2.2] at hw
  have hUxK : U (m + 1) ∈ K := by
    rw [← hprev_btw.2.2]; exact hgeodK m hm 1 ⟨zero_le_one, le_rfl⟩
  have hwb := curveWeight_bound hS.ell_nonneg hlam dist_nonneg (hD (U (m + 1)) hUxK v hvK)
    dist_nonneg hc.C₀_nonneg hw.1 hw.2
  have hwb_mul := mul_le_mul_of_nonneg_left hwb hτ.le
  -- Unpack `Ftilde`, `backGeod`, `dseq`, and `curveNodeError`.
  have hFt : Ftilde L (fwd (m + 1)) v - Ftilde L (fwd m) v =
      Fsq v (U (m + 1)) - Fsq v (U m) + L (fwd (m + 1)) v - L (fwd m) v := by
    unfold Ftilde
    rw [hcurr_btw.2.1, hprev_btw.2.1]
    ring
  have hback : (fun t => fwd m (1 - t)) = backGeod fwd (m + 1) := rfl
  have hd1 : dseq U (m + 1) = dist (U m) (U (m + 1)) := dseq_succ U m
  have hd2 : dseq U (m + 1 + 1) = dist (U (m + 1)) (U (m + 1 + 1)) := dseq_succ U (m + 1)
  rw [hFt, hback, hprev_btw.2.1, hprev_btw.2.2, hcurr_btw.2.1, hcurr_btw.2.2] at hreal
  unfold curveNodeError nodeError
  simp only [Nat.add_one_ne_zero, ite_false]
  rw [hd1, hd2]
  linarith

/-- **Step 1 of Theorem `t:G` (unsigned `ℓ / 2` form)** for the two-grid comparison. -/
theorem curve_node_ineq (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hlam : -ℓ ≤ lam) (hI_lam : ∀ n < N, EndpointInequality ψ lam (fwd n))
    (hgeodK : ∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀)
    {v : X} (hv : v ∈ dom ψ) (hvK : v ∈ K) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    Fsq v (U n) - Fsq v (U (n - 1)) + L (fwd n) v - L (fwd (n - 1)) v ≤
      τ * ((ψ v).toReal - (ψ (U n)).toReal + ℓ / 2 * dist (U n) v ^ 2) +
        curveNodeError C C₀ D ℓ τ ω U fwd n := by
  have h1 := curve_node_ineq_signed hS hI hlam hI_lam hgeodK hD hc hconv hM hMr hv hvK hn1 hnN
  have h2 : -(lam / 2) * dist (U n) v ^ 2 ≤ ℓ / 2 * dist (U n) v ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 hS.tau_pos.le
  linarith

/-- **Step 2 of Theorem `t:G`**: the summed inequality telescoping `L(fwd n; v)`. -/
theorem curve_sum_ineq (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hlam : -ℓ ≤ lam) (hI_lam : ∀ n < N, EndpointInequality ψ lam (fwd n))
    (hgeodK : ∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀)
    {v : X} (hv : v ∈ dom ψ) (hvK : v ∈ K) {j : ℕ} (hj : 1 ≤ j) :
    ∀ k : ℕ, j ≤ k → k < N →
      Fsq v (U k) - Fsq v (U (j - 1)) + L (fwd k) v - L (fwd (j - 1)) v ≤
        ∑ n ∈ Finset.Icc j k,
          (τ * ((ψ v).toReal - (ψ (U n)).toReal + ℓ / 2 * dist (U n) v ^ 2) +
            curveNodeError C C₀ D ℓ τ ω U fwd n) := by
  intro k hjk hkN
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact curve_node_ineq hS hI hlam hI_lam hgeodK hD hc hconv hM hMr hv hvK hj hkN
  | succ k hjk ih =>
    have ih' := ih (by omega)
    have hnode := curve_node_ineq hS hI hlam hI_lam hgeodK hD hc hconv hM hMr hv hvK
      (by omega : 1 ≤ k + 1) hkN
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel] at hnode
    linarith

/-- **Steps 1–2 of Theorem `t:G`**: an exact scheme with `dom ψ ⊆ K`, forward geodesics in `K`,
and steps at most `M τ ≤ r₀` satisfies `DiscreteEVI` with `curveNodeError` and boundary constant
`2 Λ M τ` up to index `N - 1`. -/
theorem discreteEVI_of_curve (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hlam : -ℓ ≤ lam) (hI_lam : ∀ n < N, EndpointInequality ψ lam (fwd n))
    (hK : dom ψ ⊆ K) (hgeodK : ∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K)
    (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam) (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀) :
    DiscreteEVI ψ ℓ τ (N - 1) U (curveNodeError C C₀ D ℓ τ ω U fwd) (2 * Λ * (M * τ)) := by
  have hτ := hS.tau_pos
  have hΛ := hc.Λ_nonneg
  refine ⟨hτ, hS.ell_nonneg, fun n hn => hS.mem_dom (by omega),
    fun n hn => (hS.scheme.step n (by omega)).energy_le hτ,
    curveNodeError_nonneg hc hD0 hS.ell_nonneg hτ.le U fwd, by positivity, ?_⟩
  intro v hv j k hj hjk hkN
  have hvK : v ∈ K := hK hv
  have hsum := curve_sum_ineq hS hI hlam hI_lam hgeodK hD hc hconv hM hMr hv hvK hj k hjk (by omega)
  have hL : ∀ n : ℕ, n < N → |L (fwd n) v| ≤ Λ * (M * τ) := by
    intro n hn
    have hbtw := hI.between n hn
    have hin : GeodIn K r₀ (fwd n) :=
      ⟨hbtw.1, hgeodK n hn, by rw [hbtw.2.1, hbtw.2.2]; exact (hM n hn).trans hMr⟩
    have hb := hc.L_bound (fwd n) v hin hvK
    rw [hbtw.2.1, hbtw.2.2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (hM n hn) hΛ)
  have h1 := hL k (by omega)
  have h2 := hL (j - 1) (by omega)
  have a1 := neg_abs_le (L (fwd k) v)
  have a2 := le_abs_self (L (fwd (j - 1)) v)
  linarith

end CurveNode

end CurvatureSign
