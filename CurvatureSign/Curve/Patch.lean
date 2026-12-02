module

/- Part of the formalisation of the CurvatureSign project:
   Theorem `t:G`(a) (curve-adapted node comparison: patch generation, locality,
   and global scheme rate).
   Written by antigravity (Google) under the direction of Vaios Laschos. -/

public import CurvatureSign.Curve.NodeSum
public import CurvatureSign.Metric.Main
public import CurvatureSign.Metric.SchemeRate

/-!
# Curve-adapted node comparison: patch generation and Theorem `t:G`(a)

Paper: Theorem `t:G`, part (a) (Section `s:curve`).

Let `X` be complete and geodesic, and `φ : X → (-∞, +∞]` lower semicontinuous with nonempty domain
and `λ`-convex in the sense of `MSConvex` (the endpoint inequality along one geodesic between any
two points of `dom φ`). If every point of `dom φ` lies in the interior of a closed, bounded,
strongly convex set `K` carrying a curve-adapted comparison system `CurveComparison` whose curves
stay in `K`, along which `φ` is weakly `λ`-convex (`WeaklyConvexAlong`), and on which `φ|_K` has
small-step solvability, then `φ` generates a unique `EVI_λ` flow on `closure (dom φ)` (`t_G_a`).
Under global small-step solvability, exact schemes from finite-slope points converge to it with
distance error `O_T(√τ)` (`t_G_a_scheme_rate`).

## Contents

* `curvePatchErr` — horizon bound on the summed `curveNodeError` of a scheme.
* `sum_curveNodeError_le` — total node error bound over `1 ≤ n < N`.
* `curve_scheme_discreteEVI` — horizon `DiscreteEVI` for exact schemes under `CurveComparison`.
* `curve_pair_bound` — two-grid estimate `d²(ū^τ(t), ū^σ(t)) ≤ K₁ h + K₂ ω(M_T h²)`.
* `curve_uniformCauchySeqOn_pcInterp`, `curve_limit_on_horizon`,
  `curve_exists_solution_of_schemes`, `curve_exists_solution_of_slope_lt_top` — limit flow on one
  patch.
* `t_G_patch` — generation and uniqueness on one strongly convex patch carrying `(GS)+(GM)`.
* `weaklyConvexAlong_restrictTop` — passage of `WeaklyConvexAlong` to `restrictTop φ K` when
  every curve of `Fam` stays in `K`.
* `t_G_a` — Theorem `t:G`(a).
* `t_G_a_scheme_rate` — global `O_T(√τ)` scheme rate for Theorem `t:G`(a).
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

/-! ### Total node error and horizon error bound for `curveNodeError` -/

/-- Horizon bound on the total `curveNodeError` of a scheme with step `τ` on `[0, T]`:
`patchErr C ω ℓ M T τ + (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ`. -/
noncomputable def curvePatchErr (C C₀ D : ℝ) (ω : ℝ → ℝ) (ℓ M T τ : ℝ) : ℝ :=
  patchErr C ω ℓ M T τ + (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ

/-- `curvePatchErr` tends to `0` as `τ ↓ 0`. -/
theorem curvePatchErr_tendsto {K : Set X} {L : (ℝ → X) → X → ℝ}
    {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D : ℝ} {ω : ℝ → ℝ}
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) {ℓ M T : ℝ} (hM : 0 < M) :
    Tendsto (fun τ => curvePatchErr C C₀ D ω ℓ M T τ) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hMτ : Tendsto (fun τ => M * τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => mul_pos hM hτ⟩
    simpa using hid.const_mul M
  have hω := hc.ω_lim.comp hMτ
  have hpatch : Tendsto (fun τ => patchErr C ω ℓ M T τ) (𝓝[>] 0) (𝓝 0) := by
    have key := (((((hsq.const_mul M).mul_const (Real.sqrt (T + 4))).mul_const
        (Real.sqrt (1 + 2 * ℓ * (T + 4)))).add
        ((hid.const_mul (2 * M ^ 2)).mul_const (T + 4))).const_mul C).add
        (hω.const_mul (M * (T + 4)))
    simp only [mul_zero, zero_mul, add_zero] at key
    exact key
  have hextra : Tendsto (fun τ => (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul ((T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2))
  simpa [curvePatchErr] using hpatch.add hextra

/-- `curvePatchErr` at step `τ ≤ h²` (`0 < h ≤ 1`) is bounded by `Q h + R ω(M h²)`. -/
theorem curvePatchErr_le {K : Set X} {L : (ℝ → X) → X → ℝ}
    {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D : ℝ} {ω : ℝ → ℝ}
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) {ℓ M T τ h : ℝ}
    (hD0 : 0 ≤ D) (hℓ : 0 ≤ ℓ) (hM : 0 < M) (hT : 0 ≤ T) (hτ : 0 < τ)
    (hτh : τ ≤ h ^ 2) (hh : 0 < h) (hh1 : h ≤ 1) :
    curvePatchErr C C₀ D ω ℓ M T τ ≤
      (C * (M * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) + 2 * M ^ 2 * (T + 4)) +
        (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2)) * h +
        M * (T + 4) * ω (M * h ^ 2) := by
  have hC := hc.C_nonneg
  have hC₀ := hc.C₀_nonneg
  have hsq : Real.sqrt τ ≤ h := by
    have := Real.sqrt_le_sqrt hτh
    rwa [Real.sqrt_sq hh.le] at this
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hτh' : τ ≤ h := hτh.trans hh2
  have hMτ : 0 < M * τ := mul_pos hM hτ
  have hω0 : 0 ≤ ω (M * τ) := modulus_nonneg hc.ω_mono hc.ω_lim hMτ
  have hωle : ω (M * τ) ≤ ω (M * h ^ 2) :=
    hc.ω_mono (Set.mem_Ici.2 hMτ.le) (Set.mem_Ici.2 (by positivity))
      (mul_le_mul_of_nonneg_left hτh hM.le)
  unfold curvePatchErr patchErr
  have i1 : M * Real.sqrt τ * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4))
      ≤ M * h * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) := by gcongr
  have i2 : 2 * M ^ 2 * τ * (T + 4) ≤ 2 * M ^ 2 * h * (T + 4) := by gcongr
  have i3 : M * (T + 4) * ω (M * τ) ≤ M * (T + 4) * ω (M * h ^ 2) := by gcongr
  have i4 := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
  have i5 : (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ ≤
      (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * h :=
    mul_le_mul_of_nonneg_left hτh' (by positivity)
  calc _ ≤ C * (M * h * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4))
          + 2 * M ^ 2 * h * (T + 4)) + M * (T + 4) * ω (M * h ^ 2)
          + (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * h := by linarith
    _ = _ := by ring

/-- **Total node error for `curveNodeError`**: sums `nodeError` via `sum_DeltaSq_le` and
Cauchy–Schwarz plus the weight-slack terms `τ (ℓ C₀ D d_n + (ℓ C₀² / 2) d_n²)`. -/
theorem sum_curveNodeError_le {ψ : X → EReal} {K : Set X} {L : (ℝ → X) → X → ℝ}
    {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D ℓ τ M : ℝ} {ω : ℝ → ℝ}
    {N : ℕ} {U : ℕ → X} {fwd : ℕ → ℝ → X} {u : ℝ → X}
    (hS : EStanding ψ ℓ τ N U) (hI : IsEAdmInterp ψ ℓ τ N U fwd u)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hD0 : 0 ≤ D)
    (hM : ∀ n : ℕ, n < N → dist (U n) (U (n + 1)) ≤ M * τ) :
    ∑ n ∈ Finset.Icc 1 (N - 1), curveNodeError C C₀ D ℓ τ ω U fwd n ≤
      C * (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ)) + 2 * N * (M * τ) ^ 2)
        + N * (M * τ) * ω (M * τ)
        + N * τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) := by
  have hτ := hS.tau_pos
  have hℓ := hS.ell_nonneg
  have hC := hc.C_nonneg
  have hC₀ := hc.C₀_nonneg
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have hMτ : 0 ≤ M * τ := le_trans dist_nonneg (hM 0 hpos)
  have hω : 0 ≤ M * τ * ω (M * τ) := mul_modulus_nonneg hc.ω_mono hc.ω_lim hMτ
  set s := Finset.Icc 1 (N - 1)
  set Δ : ℕ → ℝ := fun n => DeltaSq (backGeod fwd n) (fwd n)
  have hnode : ∀ n ∈ s, curveNodeError C C₀ D ℓ τ ω U fwd n ≤
      C * Real.sqrt (Δ n) +
        (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ) +
          τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnN : n < N := by have := (Finset.mem_Icc.1 hn).2; omega
    have hd1 : dseq U n ≤ M * τ := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [dseq_succ]; exact hM m (by omega)
    have hd2 : dseq U (n + 1) ≤ M * τ := by rw [dseq_succ]; exact hM n hnN
    have hd0 : 0 ≤ dseq U n := dist_nonneg
    have hd0' : 0 ≤ dseq U (n + 1) := dist_nonneg
    have hsq1 : dseq U n ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
    have hsq2 : dseq U (n + 1) ^ 2 ≤ (M * τ) ^ 2 := pow_le_pow_left₀ hd0' hd2 2
    have hdω : dseq U n * ω (dseq U n) ≤ M * τ * ω (M * τ) := by
      rcases hd0.eq_or_lt with h | h
      · rw [← h, zero_mul]; exact hω
      · have hωd := modulus_nonneg hc.ω_mono hc.ω_lim h
        have hmono : ω (dseq U n) ≤ ω (M * τ) :=
          hc.ω_mono (Set.mem_Ici.2 hd0) (Set.mem_Ici.2 hMτ) hd1
        calc dseq U n * ω (dseq U n) ≤ dseq U n * ω (M * τ) :=
              mul_le_mul_of_nonneg_left hmono hd0
          _ ≤ M * τ * ω (M * τ) :=
              mul_le_mul_of_nonneg_right hd1 (hωd.trans hmono)
    have hslack : τ * (ℓ * C₀ * D * dseq U n + ℓ * C₀ ^ 2 / 2 * dseq U n ^ 2) ≤
        τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hτ.le
      · exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      · exact mul_le_mul_of_nonneg_left hsq1 (by positivity)
    have hn0 : n ≠ 0 := by omega
    unfold curveNodeError nodeError
    simp only [hn0, ite_false]
    have hCsq := mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hC
    dsimp [Δ]; linarith
  have hcard : ((s.card : ℕ) : ℝ) ≤ N := by
    simp only [s, Nat.card_Icc]; exact_mod_cast (by omega : N - 1 + 1 - 1 ≤ N)
  have hΔnn : ∀ n ∈ s, 0 ≤ Δ n := fun n hn =>
    DeltaSq_backGeod_nonneg hI (Finset.mem_Icc.1 hn).1 (by have := (Finset.mem_Icc.1 hn).2; omega)
  have hΔsum : ∑ n ∈ s, Δ n ≤ (M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ)) := sum_DeltaSq_le hS hI hM
  have hCS : ∑ n ∈ s, Real.sqrt (Δ n)
      ≤ M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun n => Real.sqrt (Δ n))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h1
    have h2 : ∑ n ∈ s, Real.sqrt (Δ n) ^ 2 = ∑ n ∈ s, Δ n :=
      Finset.sum_congr rfl fun n hn => Real.sq_sqrt (hΔnn n hn)
    rw [h2] at h1
    have h3 : (∑ n ∈ s, Real.sqrt (Δ n)) ^ 2
        ≤ (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ))) ^ 2 := by
      have e : (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ))) ^ 2
          = N * ((M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ))) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
          Real.sq_sqrt (by positivity)]
        ring
      rw [e]
      calc _ ≤ (s.card : ℝ) * ∑ n ∈ s, Δ n := h1
        _ ≤ N * ((M * τ) ^ 2 * (1 + 2 * ℓ * (N * τ))) :=
            mul_le_mul hcard hΔsum (Finset.sum_nonneg hΔnn) (Nat.cast_nonneg N)
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun n _ => Real.sqrt_nonneg _)
      (by positivity) two_ne_zero).1 h3
  have hconst_nn : 0 ≤ 2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ) +
      τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) := by
    have : 0 ≤ τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) := by positivity
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) (sq_nonneg (M * τ))]
  calc ∑ n ∈ s, curveNodeError C C₀ D ℓ τ ω U fwd n
      ≤ ∑ n ∈ s, (C * Real.sqrt (Δ n) +
          (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ) +
            τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2))) := Finset.sum_le_sum hnode
    _ = C * ∑ n ∈ s, Real.sqrt (Δ n) + s.card *
          (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ) +
            τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * (M * τ * Real.sqrt N * Real.sqrt (1 + 2 * ℓ * (N * τ))) +
          N * (2 * C * (M * τ) ^ 2 + M * τ * ω (M * τ) +
            τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hCS hC
        have h2 := mul_le_mul_of_nonneg_right hcard hconst_nn
        linarith
    _ = _ := by ring

/-! ### Horizon discrete EVI and two-grid estimate under `CurveComparison` -/

section CurvePatch

variable {ψ : X → EReal} {lam : ℝ} {K : Set X} {L : (ℝ → X) → X → ℝ}
  {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)} {r₀ C C₀ Λ D : ℝ} {ω : ℝ → ℝ}

/-- Choose forward step geodesics with `EndpointInequality ψ lam` staying inside a strongly convex
set `K ⊇ dom ψ`, together with the resulting `IsEAdmInterp` at `-ell lam`. -/
private theorem exists_admInterp_lam_in {τ : ℝ} {N : ℕ} {U : ℕ → X}
    (hS : EStanding ψ (ell lam) τ N U) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X),
      IsEAdmInterp ψ (ell lam) τ N U fwd u ∧
      (∀ n < N, EndpointInequality ψ lam (fwd n)) ∧
      (∀ n < N, ∀ t ∈ Icc (0 : ℝ) 1, fwd n t ∈ K) := by
  classical
  have hex : ∀ n : ℕ, ∃ γ : ℝ → X, γ 0 = U n ∧
      (n < N → IsGeodesicBetween γ (U n) (U (n + 1)) ∧ EndpointInequality ψ lam γ) := by
    intro n
    by_cases hn : n < N
    · obtain ⟨γ, hγ, hconv⟩ := hw (U n) (hS.mem_dom hn.le) (U (n + 1)) (hS.mem_dom hn)
      exact ⟨γ, hγ.2.1, fun _ => ⟨hγ, hconv⟩⟩
    · exact ⟨fun _ => U n, rfl, fun hn' => absurd hn' hn⟩
  choose fwd hfwd0 hfwd using hex
  refine ⟨fwd, fun t => fwd ⌊t / τ⌋₊ (t / τ - ⌊t / τ⌋₊), ?_,
    fun n hn => (hfwd n hn).2, fun n hn t ht => ?_⟩
  · refine ⟨fun n hn => (hfwd n hn).1,
      fun n hn => endpointInequality_mono (hfwd n hn).2 (neg_ell_le lam), ?_⟩
    intro n hn θ hθ
    have hτ := hS.tau_pos
    have e : ((n : ℝ) + θ) * τ / τ = n + θ := by field_simp
    show fwd ⌊((n : ℝ) + θ) * τ / τ⌋₊ (((n : ℝ) + θ) * τ / τ - ⌊((n : ℝ) + θ) * τ / τ⌋₊)
        = fwd n θ
    rw [e]
    rcases hθ.2.eq_or_lt with rfl | hlt
    · have hf : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
        rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      rw [hf, show (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 by push_cast; ring, hfwd0, (hfwd n hn).1.2.2]
    · have hf : ⌊(n : ℝ) + θ⌋₊ = n := by
        rw [Nat.floor_eq_iff (by linarith [hθ.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
        exact ⟨by linarith [hθ.1], by linarith⟩
      rw [hf, show (n : ℝ) + θ - (n : ℝ) = θ by ring]
  · have hbtw := (hfwd n hn).1
    exact hKs (fwd n) hbtw.1 (by rw [hbtw.2.1]; exact hK (hS.mem_dom hn.le))
      (by rw [hbtw.2.2]; exact hK (hS.mem_dom hn)) t ht

/-- **Discrete EVI on the horizon `T` under `CurveComparison`.** -/
theorem curve_scheme_discreteEVI (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K) (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam) {x₀ : X} (hfin : metricSlope ψ x₀ < ⊤)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : ell lam * τ ≤ 1 / 2)
    (hr : stepConst (ell lam) (slopeR ψ x₀) T * τ ≤ r₀)
    {U : ℕ → X} (hU : IsMMScheme ψ τ U) (hU0 : U 0 = x₀) :
    ∃ e : ℕ → ℝ, DiscreteEVI ψ (ell lam) τ ⌈(T + 2) / τ⌉₊ U e
        (2 * Λ * (stepConst (ell lam) (slopeR ψ x₀) T * τ)) ∧
      ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ⌉₊, e n
        ≤ curvePatchErr C C₀ D ω (ell lam) (stepConst (ell lam) (slopeR ψ x₀) T) T τ := by
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  set ℓ := ell lam with hℓdef
  set N := ⌈(T + 2) / τ⌉₊ + 1 with hNdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hS : EStanding ψ ℓ τ N U :=
    EStanding.of_ms hbot hw hτ hτ1 hsmall (isMMSchemeUpTo_of_scheme hU _) (hU0 ▸ hfin)
  have hstep := scheme_step_le hbot hw hfin hT hτ hτ1 hsmall hU hU0
  obtain ⟨fwd, u', hI, hI_lam, hgeodK⟩ := exists_admInterp_lam_in hS hw hK hKs
  have hd := discreteEVI_of_curve hS hI (neg_ell_le lam) hI_lam hK hgeodK hD0 hD hc hconv hM.le
    hstep hr
  have hsum := sum_curveNodeError_le hS hI hc hD0 hstep
  have e1 : N - 1 = ⌈(T + 2) / τ⌉₊ := by omega
  rw [e1] at hd hsum
  refine ⟨_, hd, hsum.trans ?_⟩
  set P : ℝ := (N : ℝ) * τ with hPdef
  have hP : P ≤ T + 4 := ceil_succ_mul_le hT hτ hτ1
  have hP0 : 0 ≤ P := by positivity
  have hMτ : 0 < M * τ := mul_pos hM hτ
  have hω : 0 ≤ ω (M * τ) := modulus_nonneg hc.ω_mono hc.ω_lim hMτ
  have hC := hc.C_nonneg
  have hC₀ := hc.C₀_nonneg
  have e2 : M * τ * Real.sqrt N = M * Real.sqrt τ * Real.sqrt P := by
    calc M * τ * Real.sqrt N = M * (Real.sqrt τ * Real.sqrt τ) * Real.sqrt N := by
          rw [Real.mul_self_sqrt hτ.le]
      _ = M * Real.sqrt τ * (Real.sqrt N * Real.sqrt τ) := by ring
      _ = M * Real.sqrt τ * Real.sqrt P := by rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have e3 : 2 * (N : ℝ) * (M * τ) ^ 2 = 2 * M ^ 2 * τ * P := by rw [hPdef]; ring
  have e4 : (N : ℝ) * (M * τ) * ω (M * τ) = M * P * ω (M * τ) := by rw [hPdef]; ring
  have e5 : (N : ℝ) * τ * (ℓ * C₀ * D * (M * τ) + ℓ * C₀ ^ 2 / 2 * (M * τ) ^ 2) =
      P * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ) * τ := by rw [hPdef]; ring
  rw [e2, e3, e4, e5]
  unfold curvePatchErr patchErr
  have i1 : M * Real.sqrt τ * Real.sqrt P * Real.sqrt (1 + 2 * ℓ * P)
      ≤ M * Real.sqrt τ * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) := by gcongr
  have i2 : 2 * M ^ 2 * τ * P ≤ 2 * M ^ 2 * τ * (T + 4) := by gcongr
  have i3 : M * P * ω (M * τ) ≤ M * (T + 4) * ω (M * τ) := by gcongr
  have i4 : P * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ) * τ ≤
      (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) * τ := by
    have hinner : ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ ≤
        ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 := by
      have : ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ ≤ ℓ * C₀ ^ 2 / 2 * M ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hτ1 (by positivity)
      linarith
    have hmul : P * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2 * τ) ≤
        (T + 4) * (ℓ * C₀ * D * M + ℓ * C₀ ^ 2 / 2 * M ^ 2) :=
      mul_le_mul hP hinner (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hmul hτ.le
  have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
  linarith

/-- **Two-grid estimate on the horizon `T` under `CurveComparison`.** -/
theorem curve_pair_bound (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K₁ K₂ : ℝ, ∀ h τ σ : ℝ, 0 < τ → 0 < σ → τ ≤ h ^ 2 → σ ≤ h ^ 2 → 0 < h → h ≤ 1 →
      4 * ell lam * h ≤ 1 / 2 → stepConst (ell lam) (slopeR ψ x₀) T * h ^ 2 ≤ r₀ →
      ∀ U V : ℕ → X, IsMMScheme ψ τ U → U 0 = x₀ → IsMMScheme ψ σ V → V 0 = x₀ →
      ∀ t ∈ Icc (0 : ℝ) T, dist (pcInterp τ U t) (pcInterp σ V t) ^ 2
        ≤ K₁ * h + K₂ * ω (stepConst (ell lam) (slopeR ψ x₀) T * h ^ 2) := by
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hD x₀ (hK hx₀) x₀ (hK hx₀))
  have hM : 0 < stepConst (ell lam) (slopeR ψ x₀) T := stepConst_pos (slopeR_nonneg ψ x₀) T
  have hℓ : 0 ≤ ell lam := ell_nonneg lam
  have ha : 0 ≤ (ψ x₀).toReal - ((ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2) := by
    have := patch_lower_bound_toReal hbot hw hK hD hx₀ hfin hx₀
    linarith
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  set a := (ψ x₀).toReal - ((ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2) with hadef
  set E := Real.exp (16 * ell lam * (T + 1)) with hEdef
  set Q := C * (M * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ell lam * (T + 4))
    + 2 * M ^ 2 * (T + 4)) + (T + 4) * (ell lam * C₀ * D * M + ell lam * C₀ ^ 2 / 2 * M ^ 2)
  refine ⟨32 * M ^ 2 + 8 * E * ((T + 1) * (2 * a + 16 * ell lam * M ^ 2 + 4 * Λ * M)
    + 2 * a + 2 * Q), 8 * E * (2 * (M * (T + 4))),
    fun h τ σ hτ hσ hτh hσh hh hh1 hch hr U V hU hU0 hV hV0 t ht => ?_⟩
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hτ1 : τ ≤ 1 := (hτh.trans hh2).trans hh1
  have hσ1 : σ ≤ 1 := (hσh.trans hh2).trans hh1
  have hsτ : ell lam * τ ≤ 1 / 2 := by nlinarith
  have hsσ : ell lam * σ ≤ 1 / 2 := by nlinarith
  have hrτ := (mul_le_mul_of_nonneg_left hτh hM.le).trans hr
  have hrσ := (mul_le_mul_of_nonneg_left hσh hM.le).trans hr
  obtain ⟨e, hdU, heU⟩ :=
    curve_scheme_discreteEVI hbot hw hK hKs hD0 hD hc hconv hfin hT hτ hτ1 hsτ hrτ hU hU0
  obtain ⟨e', hdV, heV⟩ :=
    curve_scheme_discreteEVI hbot hw hK hKs hD0 hD hc hconv hfin hT hσ hσ1 hsσ hrσ hV hV0
  have stU := scheme_step_le hbot hw hfin hT hτ hτ1 hsτ hU hU0
  have stV := scheme_step_le hbot hw hfin hT hσ hσ1 hsσ hV hV0
  have hNU := le_ceil_div_mul hτ (T + 2)
  have hNV := le_ceil_div_mul hσ (T + 2)
  have hg := two_grid hdU hdV hbot (hU0.trans hV0.symm)
    (fun n hn => stU n (by omega)) (fun n hn => stV n (by omega)) hM.le
    (fun n hn => patch_lower_bound_toReal hbot hw hK hD hx₀ hfin (hdU.mem_dom n hn))
    (fun n hn => patch_lower_bound_toReal hbot hw hK hD hx₀ hfin (hdV.mem_dom n hn))
    (hτh.trans hh2) (hσh.trans hh2) hh1 hch hT (by linarith) (by linarith) ht
  rw [hU0] at hg
  have eU : Finset.Ioc 0 ⌈(T + 2) / τ⌉₊ = Finset.Icc 1 ⌈(T + 2) / τ⌉₊ :=
    (Icc_succ_eq_Ioc 0 _).symm
  have eV : Finset.Ioc 0 ⌈(T + 2) / σ⌉₊ = Finset.Icc 1 ⌈(T + 2) / σ⌉₊ :=
    (Icc_succ_eq_Ioc 0 _).symm
  rw [eU, eV] at hg
  have pU := heU.trans (curvePatchErr_le hc hD0 hℓ hM hT hτ hτh hh hh1)
  have pV := heV.trans (curvePatchErr_le hc hD0 hℓ hM hT hσ hσh hh hh1)
  exact pair_arith hM.le (Real.exp_pos _).le hT hℓ hc.Λ_nonneg ha hτh hσh hh hh1 hg pU pV

/-! ### Uniform Cauchy, limit flow, and generation on one patch -/

/-- Exact schemes from a finite-slope point under `CurveComparison` have uniformly Cauchy
piecewise-constant interpolants on every `[0, T]`. -/
theorem curve_uniformCauchySeqOn_pcInterp (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτ0 : Tendsto τ atTop (𝓝 0)) {U : ℕ → ℕ → X}
    (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) {T : ℝ} (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun i => pcInterp (τ i) (U i)) atTop (Icc 0 T) := by
  obtain ⟨K₁, K₂, hpair⟩ := curve_pair_bound hbot hw hK hKs hD hc hconv hx₀ hfin hT
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  clear_value M
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hMh : Tendsto (fun h : ℝ => M * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun h hh =>
      mul_pos hM (pow_pos (mem_Ioi.1 hh) 2)⟩
    simpa using (hid.pow 2).const_mul M
  have hg : Tendsto (fun h => K₁ * h + K₂ * ω (M * h ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (hid.const_mul K₁).add ((hc.ω_lim.comp hMh).const_mul K₂)
    simpa using this
  have hδ : Tendsto (fun p : ℕ × ℕ => Real.sqrt (max (τ p.1) (τ p.2))) (atTop ×ˢ atTop)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p =>
      Real.sqrt_pos.2 (lt_max_of_lt_left (hτpos p.1))⟩
    have h1 : Tendsto (fun p : ℕ × ℕ => max (τ p.1) (τ p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using (hτ0.comp tendsto_fst).max (hτ0.comp tendsto_snd)
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 ∧ 4 * ell lam * h ≤ 1 / 2 ∧
      M * h ^ 2 ≤ r₀ ∧ K₁ * h + K₂ * ω (M * h ^ 2) < ε ^ 2 := by
    have c1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    have c2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ 1 := hid.eventually (ge_mem_nhds one_pos)
    have c3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 4 * ell lam * h ≤ 1 / 2 :=
      (hid.const_mul (4 * ell lam)).eventually (ge_mem_nhds (by norm_num))
    have c4 : ∀ᶠ h in 𝓝[>] (0 : ℝ), M * h ^ 2 ≤ r₀ :=
      (tendsto_nhdsWithin_iff.1 hMh).1.eventually (ge_mem_nhds hc.r₀_pos)
    have c5 := hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))
    filter_upwards [c1, c2, c3, c4, c5] with h a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5⟩
  filter_upwards [hδ.eventually hev] with p hp
  intro t ht
  apply hεV
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  have hsq : Real.sqrt (max (τ p.1) (τ p.2)) ^ 2 = max (τ p.1) (τ p.2) :=
    Real.sq_sqrt (le_max_of_le_left (hτpos p.1).le)
  have hb := hpair _ (τ p.1) (τ p.2) (hτpos _) (hτpos _) (by rw [hsq]; exact le_max_left _ _)
    (by rw [hsq]; exact le_max_right _ _) h0 h1 h2 (hMdef ▸ h3) (U p.1) (U p.2) (hU _) (hU0 _)
    (hU _) (hU0 _) t ht
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (hb.trans_lt h4)

/-- The uniform limit of exact schemes under `CurveComparison` satisfies the integrated `EVI_{-ℓ}`
on `[0, T]`. -/
theorem curve_limit_on_horizon (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ)
    (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv_fam : WeaklyConvexAlong K r₀ Fam ψ lam) {x₀ : X} (hx₀ : x₀ ∈ dom ψ)
    (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ} (hτpos : ∀ i, 0 < τ i) (hτ1 : ∀ i, τ i ≤ 1)
    (hτs : ∀ i, ell lam * τ i ≤ 1 / 2) (hτ0 : Tendsto τ atTop (𝓝 0)) {U : ℕ → ℕ → X}
    (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → X} (hcont : ContinuousOn u (Icc 0 T))
    (hconv : TendstoUniformlyOn (fun i => pcInterp (τ i) (U i)) u atTop (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, u t ∈ dom ψ ∧ ψ (u t) ≤ ψ x₀) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      IntervalIntegrable (fun r => (ψ (u r)).toReal) MeasureTheory.volume s t) ∧
    ∀ w ∈ dom ψ, ∀ s t, 0 < s → s < t → t ≤ T → EVIInequality ψ (-ell lam) u w s t := by
  have hD0 : 0 ≤ D := le_trans dist_nonneg (hD x₀ (hK hx₀) x₀ (hK hx₀))
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  obtain ⟨k, hk⟩ : ∃ k, ∀ i ≥ k, M * τ i ≤ r₀ := by
    have := (hτ0.const_mul M).eventually (ge_mem_nhds (by simpa using hc.r₀_pos : M * 0 < r₀))
    exact eventually_atTop.1 this
  have hdata : ∀ i, ∃ e : ℕ → ℝ, DiscreteEVI ψ (ell lam) (τ (i + k)) ⌈(T + 2) / τ (i + k)⌉₊
      (U (i + k)) e (2 * Λ * (M * τ (i + k))) ∧
      ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ (i + k)⌉₊, e n ≤
        curvePatchErr C C₀ D ω (ell lam) M T (τ (i + k)) :=
    fun i => curve_scheme_discreteEVI hbot hw hK hKs hD0 hD hc hconv_fam hfin hT
      (hτpos _) (hτ1 _) (hτs _) (hk _ (by omega)) (hU _) (hU0 _)
  choose e he hesum using hdata
  have hτk : Tendsto (fun i => τ (i + k)) atTop (𝓝 0) := hτ0.comp (tendsto_add_atTop_nat k)
  have hτk' : Tendsto (fun i => τ (i + k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτk, Eventually.of_forall fun i => hτpos _⟩
  have herr : Tendsto (fun i => ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ (i + k)⌉₊, e i n
      + 2 * Λ * (M * τ (i + k))) atTop (𝓝 0) := by
    have hb : Tendsto (fun i => curvePatchErr C C₀ D ω (ell lam) M T (τ (i + k))
        + 2 * Λ * (M * τ (i + k))) atTop (𝓝 0) := by
      have := ((curvePatchErr_tendsto (D := D) (ℓ := ell lam) (T := T) hc hM).comp hτk').add
        ((hτk.const_mul M).const_mul (2 * Λ))
      simpa using this
    refine squeeze_zero (fun i => ?_) (fun i => ?_) hb
    · exact add_nonneg (Finset.sum_nonneg fun n _ => (he i).e_nonneg n) (he i).beta_nonneg
    · have := hesum i
      linarith
  have hconv' : TendstoUniformlyOn (fun i => pcInterp (τ (i + k)) (U (i + k))) u atTop
      (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat k).eventually (hconv ε hε)
  exact limit_evi (N := fun i => ⌈(T + 2) / τ (i + k)⌉₊) hlsc
    (patch_lower_bound hbot hw hK hD hx₀ hfin) hτk
    (fun i => by have := le_ceil_div_mul (hτpos (i + k)) (T + 2); linarith) he
    (fun i => hU0 _) herr hcont hconv'

/-- Exact schemes from a finite-slope point under `CurveComparison` converge locally uniformly to
an `EVI_{-ℓ}` solution starting at `x₀`. -/
theorem curve_exists_solution_of_schemes [CompleteSpace X] (hbot : NeverBot ψ)
    (hlsc : LowerSemicontinuous ψ) (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K)
    (hKs : StronglyConvexSet K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv_fam : WeaklyConvexAlong K r₀ Fam ψ lam)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτ1 : ∀ i, τ i ≤ 1) (hτs : ∀ i, ell lam * τ i ≤ 1 / 2)
    (hτ0 : Tendsto τ atTop (𝓝 0)) {U : ℕ → ℕ → X}
    (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) :
    ∃ u : ℝ → X, IsEVISolution ψ (-ell lam) u ∧ StartsAt u x₀ := by
  have : Nonempty X := ⟨x₀⟩
  set F : ℕ → ℝ → X := fun i => pcInterp (τ i) (U i) with hF
  have hUC : ∀ T, 0 ≤ T → UniformCauchySeqOn F atTop (Icc 0 T) := fun T hT =>
    curve_uniformCauchySeqOn_pcInterp hbot hw hK hKs hD hc hconv_fam hx₀ hfin hτpos hτ0 hU hU0 hT
  have hneg : ∀ i, ∀ t ≤ 0, F i t = x₀ := fun i t ht =>
    (pcInterp_of_nonpos (hτpos i) (U i) ht).trans (hU0 i)
  have hex : ∀ t, ∃ y, Tendsto (fun i => F i t) atTop (𝓝 y) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · refine ⟨x₀, ?_⟩
      simp only [hneg _ t ht]
      exact tendsto_const_nhds
    · exact cauchySeq_tendsto_of_complete ((hUC t ht.le).cauchySeq ⟨ht.le, le_rfl⟩)
  set u : ℝ → X := fun t => limUnder atTop (fun i => F i t) with hu
  have hlim : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (u t)) := fun t =>
    tendsto_nhds_limUnder (hex t)
  have hu0 : u 0 = x₀ := by
    refine tendsto_nhds_unique (hlim 0) ?_
    simp only [hneg _ 0 le_rfl]
    exact tendsto_const_nhds
  have hconv : ∀ T, 0 ≤ T → TendstoUniformlyOn F u atTop (Icc 0 T) := fun T hT =>
    (hUC T hT).tendstoUniformlyOn_of_tendsto fun t _ => hlim t
  have hlip : ∀ T, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      dist (u s) (u t) ≤ stepConst (ell lam) (slopeR ψ x₀) T * (t - s) := by
    intro T hT s hs t ht hst
    have hM := stepConst_pos (ℓ := ell lam) (slopeR_nonneg ψ x₀) T
    have hb : ∀ i, dist (F i s) (F i t)
        ≤ stepConst (ell lam) (slopeR ψ x₀) T * (t - s + τ i) := fun i =>
      pcInterp_dist_le (hτpos i) hM.le
        (scheme_step_le hbot hw hfin hT (hτpos i) (hτ1 i) (hτs i) (hU i) (hU0 i)) hs.1 hst
        ((Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) (hτpos i).le)).trans
          (Nat.le_succ _))
    have hr : Tendsto (fun i => stepConst (ell lam) (slopeR ψ x₀) T * (t - s + τ i)) atTop
        (𝓝 (stepConst (ell lam) (slopeR ψ x₀) T * (t - s))) := by
      simpa using (hτ0.const_add (t - s)).const_mul (stepConst (ell lam) (slopeR ψ x₀) T)
    exact le_of_tendsto_of_tendsto' ((hlim s).dist (hlim t)) hr hb
  have hcont : ∀ T, 0 ≤ T → ContinuousOn u (Icc 0 T) := by
    intro T hT
    have hM := stepConst_pos (ℓ := ell lam) (slopeR_nonneg ψ x₀) T
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / stepConst (ell lam) (slopeR ψ x₀) T, div_pos hε hM, fun a ha hab => ?_⟩
    have hd : dist (u a) (u b) ≤ stepConst (ell lam) (slopeR ψ x₀) T * dist a b := by
      rcases le_total a b with h | h
      · have := hlip T hT a ha b hb h
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      · have := hlip T hT b hb a ha h
        rw [dist_comm (u a), Real.dist_eq, abs_of_nonneg (by linarith)]
        exact this
    calc dist (u a) (u b) ≤ stepConst (ell lam) (slopeR ψ x₀) T * dist a b := hd
      _ < stepConst (ell lam) (slopeR ψ x₀) T * (ε / stepConst (ell lam) (slopeR ψ x₀) T) :=
          mul_lt_mul_of_pos_left hab hM
      _ = ε := by field_simp
  have hL := fun T (hT : 0 ≤ T) =>
    curve_limit_on_horizon hbot hlsc hw hK hKs hD hc hconv_fam hx₀ hfin hτpos hτ1 hτs hτ0 hU hU0
      hT (hcont T hT) (hconv T hT)
  refine ⟨u, ⟨fun t ht => ((hL t ht.le).1 t ⟨ht.le, le_rfl⟩).1, ?_,
    fun s t hs hst => (hL t (by linarith)).2.1 s t hs.le hst le_rfl,
    fun w hw s t hs hst => (hL t (by linarith)).2.2 w hw s t hs hst le_rfl, subset_rfl⟩, ?_⟩
  · intro t ht
    have ht : 0 < t := ht
    exact ((hcont (t + 1) (by linarith)).continuousAt
      (Icc_mem_nhds ht (by linarith))).continuousWithinAt
  · have h1 := hcont 1 zero_le_one 0 ⟨le_rfl, zero_le_one⟩
    have h2 : ContinuousWithinAt u (Ioi 0) 0 :=
      h1.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)
    unfold StartsAt
    rw [← hu0]
    exact h2

/-- Under `CurveComparison` + `WeaklyConvexAlong` on a strongly convex patch `K ⊇ dom ψ`, an
`EVI_λ` solution starts from every point of `dom ψ` of finite slope. -/
theorem curve_exists_solution_of_slope_lt_top [CompleteSpace X] (hbot : NeverBot ψ)
    (hlsc : LowerSemicontinuous ψ) (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K)
    (hKs : StronglyConvexSet K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hc : CurveComparison K L Fam r₀ C C₀ Λ ω) (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ x ∈ dom ψ, ∃ y : X, IsMMStep ψ τ x y)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) :
    ∃ u : ℝ → X, IsEVISolution ψ lam u ∧ StartsAt u x₀ := by
  obtain ⟨τ₀, hτ₀, hstep⟩ := hsolv
  have hℓ := ell_nonneg lam
  set c := min τ₀ (min 1 (1 / (2 * ell lam + 1))) with hcdef
  have hcpos : 0 < c := lt_min hτ₀ (lt_min one_pos (by positivity))
  set τ : ℕ → ℝ := fun i => c * (1 / ((i : ℝ) + 1)) with hτdef
  have hτpos : ∀ i, 0 < τ i := fun i => by positivity
  have hτc : ∀ i, τ i ≤ c := fun i =>
    mul_le_of_le_one_right hcpos.le ((div_le_one (by positivity)).2 (by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith))
  have hτ₀' : ∀ i, τ i ≤ τ₀ := fun i => (hτc i).trans (min_le_left _ _)
  have hτ1 : ∀ i, τ i ≤ 1 := fun i => (hτc i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτs : ∀ i, ell lam * τ i ≤ 1 / 2 := fun i => by
    have h1 : τ i ≤ 1 / (2 * ell lam + 1) :=
      (hτc i).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hτpos i]
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    rw [mul_zero] at this
    exact this
  have hsch : ∀ i, ∃ V : ℕ → X, V 0 = x₀ ∧ IsMMScheme ψ (τ i) V := fun i =>
    exists_scheme_of_invariant (K := dom ψ) subset_rfl
      (fun y hy y' hy' => hy'.mem_dom (hτpos i) hy)
      (fun y hy => hstep (τ i) (hτpos i) (hτ₀' i) y hy) hx₀
  choose U hU0 hU using hsch
  obtain ⟨u, hu, hst⟩ :=
    curve_exists_solution_of_schemes hbot hlsc hw hK hKs hD hc hconv hx₀ hfin hτpos hτ1 hτs hτ0
      hU hU0
  refine ⟨u, ?_, hst⟩
  rcases (neg_ell_le lam).lt_or_eq with hlt | heq
  · exact msCor312 ψ hbot hlsc _ _ hlt hw u hu
  · rw [← heq]
    exact hu

/-- **Generation on one strongly convex patch under `CurveComparison` (Steps 1–4 of `t:G`(a)).** -/
theorem t_G_patch [CompleteSpace X] (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ)
    (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K) (hKs : StronglyConvexSet K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hc : CurveComparison K L Fam r₀ C C₀ Λ ω)
    (hconv : WeaklyConvexAlong K r₀ Fam ψ lam)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ x ∈ dom ψ, ∃ y : X, IsMMStep ψ τ x y) :
    ∃ S : ℝ → X → X, IsEVIFlow ψ lam (closure (dom ψ)) S ∧
      ∀ x ∈ closure (dom ψ), ∀ u : ℝ → X, IsEVISolution ψ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  set D₀ : Set X := {x | x ∈ dom ψ ∧ metricSlope ψ x < ⊤}
  have hsol : ∀ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution ψ lam u ∧ StartsAt u x := fun x hx =>
    curve_exists_solution_of_slope_lt_top hbot hlsc hw hK hKs hD hc hconv hsolv hx.1 hx.2
  have hsub : D₀ ⊆ closure (dom ψ) := fun x hx => subset_closure hx.1
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel ψ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨S, hS⟩ := msCor38 ψ lam hbot D₀ hsub hcomplete hsol
  have hclos : closure (trajSet ψ lam D₀) = closure (dom ψ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (hy | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · exact hy.1
      · exact hu.mem_dom t ht
    · apply closure_minimal _ isClosed_closure
      exact (dom_subset_closure_slope_lt_top hbot hw hK hD hsolv).trans
        (closure_mono subset_union_left)
  rw [hclos] at hS
  refine ⟨S, hS, ?_⟩
  intro x hx u hu hst t ht
  exact msUnique ψ lam u (fun t => S t x) x hu (hS.solution x hx) hst (hS.startsAt x hx) t ht

end CurvePatch

/-! ### Restriction to a patch and Theorem `t:G`(a) -/

/-- If every curve in `Fam` stays in `K`, then `WeaklyConvexAlong K r₀ Fam φ lam` passes to the
restricted energy `restrictTop φ K`. -/
theorem weaklyConvexAlong_restrictTop {φ : X → EReal} {lam r₀ : ℝ} {K : Set X}
    {Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ)}
    (hconv : WeaklyConvexAlong K r₀ Fam φ lam)
    (hcurves : ∀ ζ v σ c, GeodIn K r₀ ζ → v ∈ K → (σ, c) ∈ Fam ζ v →
      ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ K) :
    WeaklyConvexAlong K r₀ Fam (restrictTop φ K) lam := by
  intro ζ v hζ h0 h1 hζ_conv hv hvK
  rw [dom_restrictTop] at h0 h1 hv
  have hζ_conv_φ : ∀ s ∈ Icc (0 : ℝ) 1,
      φ (ζ s) ≤ (((1 - s) * (φ (ζ 0)).toReal + s * (φ (ζ 1)).toReal -
        lam / 2 * s * (1 - s) * dist (ζ 0) (ζ 1) ^ 2 : ℝ) : EReal) := by
    intro s hs
    have h := hζ_conv s hs
    rw [restrictTop_of_mem (hζ.2.1 s hs), restrictTop_of_mem (hζ.2.1 0 zero_mem_unit),
      restrictTop_of_mem (hζ.2.1 1 one_mem_unit)] at h
    exact h
  obtain ⟨σ, c, hmem, hσ_conv⟩ := hconv ζ v hζ h0.1 h1.1 hζ_conv_φ hv.1 hvK
  refine ⟨σ, c, hmem, fun s hs => ?_⟩
  rw [restrictTop_of_mem (hcurves ζ v σ c hζ hvK hmem s hs),
    restrictTop_of_mem (hζ.2.1 1 one_mem_unit), restrictTop_of_mem hvK]
  exact hσ_conv s hs

/-- **Theorem `t:G`(a)** (curve-adapted node comparison, patch-contained curves). Let `X` be
complete and geodesic, and `φ : X → (-∞, +∞]` lower semicontinuous with nonempty domain and
`λ`-convex in the sense of `MSConvex`. If every point of `dom φ` lies in the interior of a closed,
bounded, strongly convex set `K` carrying a curve-adapted comparison `(GS)+(GM)` whose curves all
stay in `K`, on which `φ` is weakly `λ`-convex along `Fam` and `φ|_K` has small-step solvability,
then `φ` generates a unique `EVI_λ` flow on `closure (dom φ)`. -/
theorem t_G_a [CompleteSpace X] [GeodesicSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hdom : (dom φ).Nonempty)
    (hw : MSConvex φ lam)
    (hpatch : ∀ x ∈ dom φ, ∃ K : Set X, IsClosed K ∧ x ∈ interior K ∧ StronglyConvexSet K ∧
      (∃ D : ℝ, ∀ y ∈ K, ∀ z ∈ K, dist y z ≤ D) ∧
      (∃ (L : (ℝ → X) → X → ℝ) (Fam : (ℝ → X) → X → Set ((ℝ → X) × ℝ))
          (r₀ C C₀ Λ : ℝ) (ω : ℝ → ℝ),
        CurveComparison K L Fam r₀ C C₀ Λ ω ∧
        (∀ ζ v σ c, GeodIn K r₀ ζ → v ∈ K → (σ, c) ∈ Fam ζ v → ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ K) ∧
        WeaklyConvexAlong K r₀ Fam φ lam) ∧
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ y ∈ dom (restrictTop φ K),
        ∃ z : X, IsMMStep (restrictTop φ K) τ y z) :
    ∃ S : ℝ → X → X, IsEVIFlow φ lam (closure (dom φ)) S ∧
      ∀ x ∈ closure (dom φ), ∀ u : ℝ → X, IsEVISolution φ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  apply p_local hbot hlsc hdom hw
  intro x hx
  obtain ⟨K, hKc, hxK, hKs, ⟨D, hD⟩, ⟨L, Fam, r₀, C, C₀, Λ, ω, hc, hcurves, hconv⟩, hsolv⟩ :=
    hpatch x hx
  refine ⟨K, hKc, hxK, ?_⟩
  have hdomK : dom (restrictTop φ K) ⊆ K := by
    rw [dom_restrictTop]; exact inter_subset_right
  obtain ⟨S, hS, -⟩ := t_G_patch (neverBot_restrictTop hbot K)
    (lowerSemicontinuous_restrictTop hlsc hKc) (msConvex_restrictTop hw hKs) hdomK hKs hD hc
    (weaklyConvexAlong_restrictTop hconv hcurves) hsolv
  intro y hy
  have hy' : y ∈ closure (dom (restrictTop φ K)) := by
    rw [dom_restrictTop]; exact subset_closure hy
  exact ⟨fun t => S t y, hS.solution y hy', hS.startsAt y hy'⟩

/-- **Last sentence of Theorem `t:G` (case (a))**: once `t_G_a` yields the `EVI_λ` flow `S`,
any exact global scheme from a finite-slope point converges to `S` with distance error
`O_T(√τ)`. -/
theorem t_G_a_scheme_rate {φ : X → EReal} {lam : ℝ} {S : ℝ → X → X}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    (hflow : IsEVIFlow φ lam (closure (dom φ)) S)
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    {T τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 12 * ell lam * τ ≤ 1)
    {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x₀) :
    ∀ t ∈ Icc (0 : ℝ) T,
      dist (pcInterp τ U t) (S t x₀)
        ≤ ((Real.sqrt (T + 1) + 1) * Real.exp (3 * ell lam * (T + 1)) * slopeR φ x₀) *
            Real.sqrt τ :=
  fun _ ht => t_main_scheme_rate hbot hlsc hw hflow hx₀ hfin hτ hτ1 hsmall hU hU0 ht

end CurvatureSign
