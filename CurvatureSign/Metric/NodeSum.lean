module

/- Part of the formalisation of the CurvatureSign project: the split comparison gives the discrete
   EVI with errors along a minimizing movement.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.Split
public import CurvatureSign.Flows.Endpoint

/-!
# From the split comparison to the discrete EVI

Paper: proof of Theorem `t:patch`, Steps 1 and 2.

Let `U 0, …, U N` be an exact scheme for a functional `ψ` that is `(-ℓ)`-convex in the sense of
`MSConvex` (`EStanding ψ ℓ τ N U`), with forward geodesics `fwd n` from `U n` to `U (n+1)` along
which the endpoint inequality holds (`IsEAdmInterp`). Suppose `dom ψ ⊆ K`, (S)+(M) hold on `K`, and
every step is at most `Mτ ≤ r₀`. At a node `1 ≤ n ≤ N-1`:

* the incoming direction is the reversed geodesic `fwd (n-1)`;
* the outgoing direction is `fwd n`;
* the direction to the observer `v` is a geodesic along which the endpoint inequality holds.

The Euler–Lagrange inequality `cp_euler_dir_endpoint`, (S), Lemma `l:identity` and (M) give the node
inequality. Summing over `n = j, …, k` telescopes the forward parts.

* `nodeError C ω U fwd n`: the error `C (Δ_n + d_n² + d_{n+1}²) + d_n ω(d_n)` at node `n ≥ 1`.
* `node_ineq`: the inequality at one node.
* `sum_ineq`: its sum over `n = j, …, k`.
* `discreteEVI_of_split`: the scheme satisfies `DiscreteEVI ψ ℓ τ (N-1) U (nodeError …) (2ΛMτ)`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

/-- The reversed forward geodesic of the previous step: the incoming direction at node `n`. -/
def backGeod (fwd : ℕ → ℝ → X) (n : ℕ) : ℝ → X := fun t => fwd (n - 1) (1 - t)

/-- The node error `e_n = C (Δ_n + d_n² + d_{n+1}²) + d_n ω(d_n)` for `n ≥ 1`, and `e_0 = 0`.
Here `d_n = d(U (n-1), U n)` and `Δ_n = √Δ²(back, fwd)`. -/
noncomputable def nodeError (C : ℝ) (ω : ℝ → ℝ) (U : ℕ → X) (fwd : ℕ → ℝ → X) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    C * (Real.sqrt (DeltaSq (backGeod fwd n) (fwd n)) + dseq U n ^ 2 + dseq U (n + 1) ^ 2)
      + dseq U n * ω (dseq U n)

/-- A nondecreasing modulus with `ω(0+) = 0` is nonnegative on `(0, ∞)`. -/
theorem modulus_nonneg {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hlim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {d : ℝ} (hd : 0 < d) : 0 ≤ ω d := by
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hd] with s hs
  exact hmono (mem_Ici.2 hs.1.le) (mem_Ici.2 hd.le) hs.2.le

theorem mul_modulus_nonneg {ω : ℝ → ℝ} (hmono : MonotoneOn ω (Ici 0))
    (hlim : Tendsto ω (𝓝[>] 0) (𝓝 0)) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ d * ω d := by
  rcases hd.eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonneg h.le (modulus_nonneg hmono hlim h)

theorem nodeError_nonneg {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ : ℝ} {ω : ℝ → ℝ}
    (hs : SplitComparison K A r₀ C Λ ω) (U : ℕ → X) (fwd : ℕ → ℝ → X) (n : ℕ) :
    0 ≤ nodeError C ω U fwd n := by
  unfold nodeError
  split_ifs
  · exact le_rfl
  · have h1 : 0 ≤ dseq U n := dist_nonneg
    have h2 := mul_modulus_nonneg hs.ω_mono hs.ω_lim h1
    have h3 : 0 ≤ Real.sqrt (DeltaSq (backGeod fwd n) (fwd n)) + dseq U n ^ 2
        + dseq U (n + 1) ^ 2 := by positivity
    have h4 := mul_nonneg hs.C_nonneg h3
    linarith

/-- The telescoped forward part `L_n = A_{U n}(U (n+1), v) - A_{U n}(U n, v)`. -/
def Lpart (A : X → X → X → ℝ) (U : ℕ → X) (v : X) (n : ℕ) : ℝ :=
  A (U n) (U (n + 1)) v - A (U n) (U n) v

section Node

variable {ψ : X → EReal} {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ : ℝ} {ω : ℝ → ℝ}
  {ℓ τ M : ℝ} {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {u : ℝ → X}

/-- **Step 1 of Theorem `t:patch`**: the inequality at one node `1 ≤ n < N`,
`F_v(U n) - F_v(U (n-1)) + L_n - L_{n-1} ≤ τ [ψ(v) - ψ(U n) + (ℓ/2) d²(U n, v)] + e_n`. -/
theorem node_ineq (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hK : dom ψ ⊆ K) (hs : SplitComparison K A r₀ C Λ ω)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀)
    {v : X} (hv : v ∈ dom ψ) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    Fsq v (U n) - Fsq v (U (n - 1)) + Lpart A U v n - Lpart A U v (n - 1)
      ≤ τ * ((ψ v).toReal - (ψ (U n)).toReal + ℓ / 2 * dist (U n) v ^ 2)
        + nodeError C ω U fwd n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hτ := hS.tau_pos
  have hm : m < N := by omega
  -- the three nodes and the three directions
  have hUa : U m ∈ dom ψ := hS.mem_dom hm.le
  have hUx : U (m + 1) ∈ dom ψ := hS.mem_dom hm
  have hUb : U (m + 1 + 1) ∈ dom ψ := hS.mem_dom hnN
  have hξ : IsGeodesicBetween (backGeod fwd (m + 1)) (U (m + 1)) (U m) := by
    have h := (hI.between m hm).reverse
    have e : backGeod fwd (m + 1) = fun t => fwd m (1 - t) := rfl
    rw [e]
    simpa using h
  have hζ : IsGeodesicBetween (fwd (m + 1)) (U (m + 1)) (U (m + 1 + 1)) := hI.between (m + 1) hnN
  obtain ⟨η, hη, hc⟩ := hS.weak (U (m + 1)) hUx v hv
  have hadm : IsEAdmissible ψ ℓ η :=
    ⟨hη.1, by rw [hη.2.1]; exact hUx, by rw [hη.2.2]; exact hv, hc⟩
  -- the Euler–Lagrange inequality
  have heul := cp_euler_dir_endpoint hS.neverBot hS.ell_nonneg hτ (hS.scheme.step m hm) hUa hξ hη
    hadm
  have heul' : upProd (backGeod fwd (m + 1)) η
      ≤ τ * ((ψ v).toReal - (ψ (U (m + 1))).toReal + ℓ / 2 * dist (U (m + 1)) v ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left heul hτ.le
    have e : τ * (1 / τ * upProd (backGeod fwd (m + 1)) η)
        = upProd (backGeod fwd (m + 1)) η := by
      field_simp
    nlinarith
  -- the split comparison
  have hda : dist (U (m + 1)) (U m) ≤ r₀ := by
    rw [dist_comm]; exact (hM m hm).trans hMr
  have hdb : dist (U (m + 1)) (U (m + 1 + 1)) ≤ r₀ := (hM (m + 1) hnN).trans hMr
  have hS' := hs.S (U m) (U (m + 1)) (U (m + 1 + 1)) v (hK hUa) (hK hUx) (hK hUb) (hK hv) hda hdb
    _ _ _ hξ hζ hη
  rw [l_identity] at hS'
  have hH := hs.M_H (U m) (U (m + 1)) v (hK hUa) (hK hUx) (hK hv) ((hM m hm).trans hMr)
  have hHle := le_abs_self (Hterm A (U m) (U (m + 1)) v)
  -- assemble
  have hd1 : dseq U (m + 1) = dist (U m) (U (m + 1)) := dseq_succ U m
  have hd2 : dseq U (m + 1 + 1) = dist (U (m + 1)) (U (m + 1 + 1)) := dseq_succ U (m + 1)
  unfold nodeError Lpart
  simp only [Nat.add_one_ne_zero, ite_false]
  rw [hd1, hd2, dist_comm (U (m + 1)) (U m)] at *
  linarith

/-- **Step 2 of Theorem `t:patch`**: the summed inequality. For an observer `v ∈ dom ψ` and
`1 ≤ j ≤ k < N`,
`F_v(U k) - F_v(U (j-1)) + L_k - L_{j-1}
  ≤ ∑_{n=j}^{k} (τ [ψ(v) - ψ(U n) + (ℓ/2) d²(U n, v)] + e_n)`. -/
theorem sum_ineq (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hK : dom ψ ⊆ K) (hs : SplitComparison K A r₀ C Λ ω)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀)
    {v : X} (hv : v ∈ dom ψ) {j : ℕ} (hj : 1 ≤ j) :
    ∀ k : ℕ, j ≤ k → k < N →
      Fsq v (U k) - Fsq v (U (j - 1)) + Lpart A U v k - Lpart A U v (j - 1)
        ≤ ∑ n ∈ Finset.Icc j k,
            (τ * ((ψ v).toReal - (ψ (U n)).toReal + ℓ / 2 * dist (U n) v ^ 2)
              + nodeError C ω U fwd n) := by
  intro k hjk hkN
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact node_ineq hS hI hK hs hM hMr hv hj hkN
  | succ k hjk ih =>
    have ih' := ih (by omega)
    have hnode := node_ineq hS hI hK hs hM hMr hv (by omega : 1 ≤ k + 1) hkN
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel] at hnode
    linarith

/-- **Steps 1–2 of Theorem `t:patch`**: an exact scheme whose steps are at most `Mτ ≤ r₀`
satisfies the discrete EVI with the node errors `nodeError C ω U fwd` and the boundary
constant `2ΛMτ`, up to the index `N - 1`. -/
theorem discreteEVI_of_split (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hK : dom ψ ⊆ K) (hs : SplitComparison K A r₀ C Λ ω) (hM0 : 0 ≤ M)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) (hMr : M * τ ≤ r₀) :
    DiscreteEVI ψ ℓ τ (N - 1) U (nodeError C ω U fwd) (2 * Λ * (M * τ)) := by
  have hτ := hS.tau_pos
  have hΛ := hs.Λ_nonneg
  refine ⟨hτ, hS.ell_nonneg, fun n hn => hS.mem_dom (by omega),
    fun n hn => (hS.scheme.step n (by omega)).energy_le hτ, nodeError_nonneg hs U fwd,
    by positivity, ?_⟩
  intro v hv j k hj hjk hkN
  have hsum := sum_ineq hS hI hK hs hM hMr hv hj k hjk (by omega)
  -- the two boundary terms of the telescoped forward parts
  have hL : ∀ n : ℕ, n < N → |Lpart A U v n| ≤ Λ * (M * τ) := by
    intro n hn
    have h := hs.M_lip (U n) (U (n + 1)) v (hK (hS.mem_dom hn.le)) (hK (hS.mem_dom hn))
      (hK hv) ((hM n hn).trans hMr)
    exact h.trans (mul_le_mul_of_nonneg_left (hM n hn) hΛ)
  have h1 := hL k (by omega)
  have h2 := hL (j - 1) (by omega)
  have a1 := neg_abs_le (Lpart A U v k)
  have a2 := le_abs_self (Lpart A U v (j - 1))
  linarith

end Node

end CurvatureSign
