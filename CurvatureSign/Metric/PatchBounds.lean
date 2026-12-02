module

/- Part of the formalisation of the CurvatureSign project: the estimates on a horizon for exact
   schemes on one patch.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.PatchErrors
public import CurvatureSign.Flows.TwoGrid
public import CurvatureSign.Flows.Limit

/-!
# Generation on one patch: the estimates

Paper: proof of Theorem `t:patch`, Steps 1–3 on a horizon `T`.

Let `ψ : X → (-∞, ∞]` be `λ`-convex in the sense of `MSConvex` (the endpoint inequality along one
geodesic between any two points of `dom ψ`), with `dom ψ` inside a set `K` of diameter at most `D`
on which the split comparison (S)+(M) holds. Write `ℓ = -min{λ, 0}` and fix a point `x₀ ∈ dom ψ`
of finite slope.

* `patch_lower_bound`: `ψ ≥ ψ(x₀) - |∂ψ|(x₀) D - (ℓ/2) D²` on all of `X`.
* `scheme_step_le`: on a horizon `T`, an exact scheme from `x₀` with `τ ≤ 1` and `ℓτ ≤ ½` has
  steps at most `M_T τ`, `M_T = e^{2ℓ(T+4)} |∂ψ|(x₀) + 1` (`stepConst`).
* `scheme_discreteEVI`: if also `M_T τ ≤ r₀`, the scheme satisfies the discrete EVI up to the
  index `⌈(T+2)/τ⌉` with total error at most `patchErr`, which tends to `0` with `τ`.
* `pair_bound`: the two-grid estimate for two such schemes with steps `τ, σ ≤ h²`:
  `d²(ū^τ(t), ū^σ(t)) ≤ K₁ h + K₂ ω(M_T h²)` on `[0,T]`.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

/-- The step constant on the horizon `T`: `M_T = e^{2ℓ(T+4)} ς + 1`, with `ς` the slope at the
initial point. -/
noncomputable def stepConst (ℓ ς T : ℝ) : ℝ := Real.exp (2 * ℓ * (T + 4)) * ς + 1

theorem stepConst_pos {ℓ ς : ℝ} (hς : 0 ≤ ς) (T : ℝ) : 0 < stepConst ℓ ς T := by
  unfold stepConst
  have := Real.exp_pos (2 * ℓ * (T + 4))
  positivity

/-- The bound on the total node error of a scheme with step `τ` on the horizon `T`:
`C (M √τ √(T+4) √(1 + 2ℓ(T+4)) + 2M²τ(T+4)) + M(T+4) ω(Mτ)`. -/
noncomputable def patchErr (C : ℝ) (ω : ℝ → ℝ) (ℓ M T τ : ℝ) : ℝ :=
  C * (M * Real.sqrt τ * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4))
      + 2 * M ^ 2 * τ * (T + 4)) + M * (T + 4) * ω (M * τ)

section Patch

variable {ψ : X → EReal} {lam : ℝ} {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ D : ℝ}
  {ω : ℝ → ℝ}

/-- **The lower bound.** A point `x₀ ∈ dom ψ` of finite slope gives
`ψ ≥ ψ(x₀) - |∂ψ|(x₀) D - (ℓ/2) D²` everywhere. -/
theorem patch_lower_bound (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) {x₀ : X} (hx₀ : x₀ ∈ dom ψ)
    (hfin : metricSlope ψ x₀ < ⊤) (y : X) :
    (((ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2 : ℝ) : EReal) ≤ ψ y := by
  by_cases hy : y ∈ dom ψ
  · have h := cp_euler_slope_endpoint hbot (ell_nonneg lam) (msConvex_mono hw (neg_ell_le lam))
      hx₀ hfin hy
    have hd := hD x₀ (hK hx₀) y (hK hy)
    have hd0 : 0 ≤ dist x₀ y := dist_nonneg
    have hς := slopeR_nonneg ψ x₀
    have hℓ := ell_nonneg lam
    have h1 : slopeR ψ x₀ * dist x₀ y ≤ slopeR ψ x₀ * D := mul_le_mul_of_nonneg_left hd hς
    have h2 : ell lam / 2 * dist x₀ y ^ 2 ≤ ell lam / 2 * D ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hd 2) (by positivity)
    rw [← EReal.coe_toReal (ne_of_lt hy) (hbot y), EReal.coe_le_coe_iff]
    linarith
  · have : ψ y = ⊤ := by
      simp only [dom, mem_ofPred_eq, not_lt, top_le_iff] at hy
      exact hy
    rw [this]
    exact le_top

/-- The lower bound in real numbers, at points of `dom ψ`. -/
theorem patch_lower_bound_toReal (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) {x₀ : X} (hx₀ : x₀ ∈ dom ψ)
    (hfin : metricSlope ψ x₀ < ⊤) {y : X} (hy : y ∈ dom ψ) :
    (ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2 ≤ (ψ y).toReal := by
  have h := patch_lower_bound hbot hw hK hD hx₀ hfin y
  rw [← EReal.coe_toReal (ne_of_lt hy) (hbot y), EReal.coe_le_coe_iff] at h
  exact h

/-- **Steps on the horizon `T`.** An exact scheme from a point `x₀` of finite slope, with
`τ ≤ 1` and `ℓτ ≤ ½`, has steps at most `M_T τ` up to the index `⌈(T+2)/τ⌉ + 1`. -/
theorem scheme_step_le (hbot : NeverBot ψ) (hw : MSConvex ψ lam) {x₀ : X}
    (hfin : metricSlope ψ x₀ < ⊤) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : ell lam * τ ≤ 1 / 2) {U : ℕ → X} (hU : IsMMScheme ψ τ U) (hU0 : U 0 = x₀) :
    ∀ n : ℕ, n < ⌈(T + 2) / τ⌉₊ + 1 →
      dist (U n) (U (n + 1)) ≤ stepConst (ell lam) (slopeR ψ x₀) T * τ := by
  intro n hn
  have hS : EStanding ψ (ell lam) τ (⌈(T + 2) / τ⌉₊ + 1) U :=
    EStanding.of_ms hbot hw hτ hτ1 hsmall (isMMSchemeUpTo_of_scheme hU _) (hU0 ▸ hfin)
  have hc := ceil_div_mul_lt hτ (by linarith : (0 : ℝ) ≤ T + 2)
  have hnT : ((n + 1 : ℕ) : ℝ) * τ ≤ T + 3 + 1 := by
    have : ((n + 1 : ℕ) : ℝ) ≤ (⌈(T + 2) / τ⌉₊ : ℝ) + 1 := by exact_mod_cast hn
    nlinarith
  have h := hS.dist_le_M hn hnT
  rw [hU0, show T + 3 + 1 = T + 4 by ring] at h
  unfold stepConst
  nlinarith

/-- `N τ ≤ T + 4` for `N = ⌈(T+2)/τ⌉ + 1` and `τ ≤ 1`. -/
theorem ceil_succ_mul_le {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ((⌈(T + 2) / τ⌉₊ + 1 : ℕ) : ℝ) * τ ≤ T + 4 := by
  have hc := ceil_div_mul_lt hτ (by linarith : (0 : ℝ) ≤ T + 2)
  push_cast
  nlinarith

/-- **The discrete EVI on the horizon `T`.** An exact scheme from a point `x₀` of finite slope,
with `τ ≤ 1`, `ℓτ ≤ ½` and `M_T τ ≤ r₀`, satisfies the discrete EVI up to the index
`⌈(T+2)/τ⌉` with boundary constant `2ΛM_Tτ` and total error at most `patchErr`. -/
theorem scheme_discreteEVI (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hs : SplitComparison K A r₀ C Λ ω) {x₀ : X}
    (hfin : metricSlope ψ x₀ < ⊤) {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : ell lam * τ ≤ 1 / 2) (hr : stepConst (ell lam) (slopeR ψ x₀) T * τ ≤ r₀)
    {U : ℕ → X} (hU : IsMMScheme ψ τ U) (hU0 : U 0 = x₀) :
    ∃ e : ℕ → ℝ, DiscreteEVI ψ (ell lam) τ ⌈(T + 2) / τ⌉₊ U e
        (2 * Λ * (stepConst (ell lam) (slopeR ψ x₀) T * τ)) ∧
      ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ⌉₊, e n
        ≤ patchErr C ω (ell lam) (stepConst (ell lam) (slopeR ψ x₀) T) T τ := by
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  set ℓ := ell lam with hℓdef
  set N := ⌈(T + 2) / τ⌉₊ + 1 with hNdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hS : EStanding ψ ℓ τ N U :=
    EStanding.of_ms hbot hw hτ hτ1 hsmall (isMMSchemeUpTo_of_scheme hU _) (hU0 ▸ hfin)
  have hstep := scheme_step_le hbot hw hfin hT hτ hτ1 hsmall hU hU0
  obtain ⟨fwd, u', hI⟩ := hS.exists_admInterp
  have hd := discreteEVI_of_split hS hI hK hs hM.le hstep hr
  have hsum := sum_nodeError_le hS hI hs hstep
  have e1 : N - 1 = ⌈(T + 2) / τ⌉₊ := by omega
  rw [e1] at hd hsum
  refine ⟨_, hd, hsum.trans ?_⟩
  -- the bound in terms of the horizon
  set P : ℝ := (N : ℝ) * τ with hPdef
  have hP : P ≤ T + 4 := ceil_succ_mul_le hT hτ hτ1
  have hP0 : 0 ≤ P := by positivity
  have hMτ : 0 < M * τ := mul_pos hM hτ
  have hω : 0 ≤ ω (M * τ) := modulus_nonneg hs.ω_mono hs.ω_lim hMτ
  have hC := hs.C_nonneg
  have e2 : M * τ * Real.sqrt N = M * Real.sqrt τ * Real.sqrt P := by
    calc M * τ * Real.sqrt N = M * (Real.sqrt τ * Real.sqrt τ) * Real.sqrt N := by
          rw [Real.mul_self_sqrt hτ.le]
      _ = M * Real.sqrt τ * (Real.sqrt N * Real.sqrt τ) := by ring
      _ = M * Real.sqrt τ * Real.sqrt P := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  have e3 : 2 * (N : ℝ) * (M * τ) ^ 2 = 2 * M ^ 2 * τ * P := by rw [hPdef]; ring
  have e4 : (N : ℝ) * (M * τ) * ω (M * τ) = M * P * ω (M * τ) := by rw [hPdef]; ring
  rw [e2, e3, e4]
  unfold patchErr
  have i1 : M * Real.sqrt τ * Real.sqrt P * Real.sqrt (1 + 2 * ℓ * P)
      ≤ M * Real.sqrt τ * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) := by
    gcongr
  have i2 : 2 * M ^ 2 * τ * P ≤ 2 * M ^ 2 * τ * (T + 4) := by gcongr
  have i3 : M * P * ω (M * τ) ≤ M * (T + 4) * ω (M * τ) := by gcongr
  have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
  linarith

/-- `patchErr` at a step `τ ≤ h²` is at most `Q h + R ω(M h²)`, with
`Q = C (M √(T+4) √(1 + 2ℓ(T+4)) + 2M²(T+4))` and `R = M(T+4)`. -/
theorem patchErr_le (hs : SplitComparison K A r₀ C Λ ω) {ℓ M T τ h : ℝ} (hℓ : 0 ≤ ℓ)
    (hM : 0 < M) (hT : 0 ≤ T) (hτ : 0 < τ) (hτh : τ ≤ h ^ 2) (hh : 0 < h) (hh1 : h ≤ 1) :
    patchErr C ω ℓ M T τ
      ≤ C * (M * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) + 2 * M ^ 2 * (T + 4)) * h
        + M * (T + 4) * ω (M * h ^ 2) := by
  have hC := hs.C_nonneg
  have hsq : Real.sqrt τ ≤ h := by
    have := Real.sqrt_le_sqrt hτh
    rwa [Real.sqrt_sq hh.le] at this
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hτh' : τ ≤ h := hτh.trans hh2
  have hMτ : 0 < M * τ := mul_pos hM hτ
  have hω0 : 0 ≤ ω (M * τ) := modulus_nonneg hs.ω_mono hs.ω_lim hMτ
  have hωle : ω (M * τ) ≤ ω (M * h ^ 2) :=
    hs.ω_mono (Set.mem_Ici.2 hMτ.le) (Set.mem_Ici.2 (by positivity))
      (mul_le_mul_of_nonneg_left hτh hM.le)
  unfold patchErr
  have i1 : M * Real.sqrt τ * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4))
      ≤ M * h * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4)) := by gcongr
  have i2 : 2 * M ^ 2 * τ * (T + 4) ≤ 2 * M ^ 2 * h * (T + 4) := by gcongr
  have i3 : M * (T + 4) * ω (M * τ) ≤ M * (T + 4) * ω (M * h ^ 2) := by gcongr
  have i4 := mul_le_mul_of_nonneg_left (add_le_add i1 i2) hC
  calc _ ≤ C * (M * h * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ℓ * (T + 4))
          + 2 * M ^ 2 * h * (T + 4)) + M * (T + 4) * ω (M * h ^ 2) := by linarith
    _ = _ := by ring

/-- The arithmetic of the two-grid estimate on the horizon `T`. -/
theorem pair_arith {d2 M E T ℓ Λ τ σ h a Q R w S S' : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hT : 0 ≤ T)
    (hℓ : 0 ≤ ℓ) (hΛ : 0 ≤ Λ) (ha : 0 ≤ a) (hτh : τ ≤ h ^ 2) (hσh : σ ≤ h ^ 2) (hh : 0 < h)
    (hh1 : h ≤ 1)
    (hg : d2 ≤ 32 * M ^ 2 * h ^ 2 + 8 * E * ((⌈T / h⌉₊ : ℝ) * ((τ + σ) * a
      + 16 * ℓ * M ^ 2 * h ^ 3 + 2 * Λ * (M * τ) + 2 * Λ * (M * σ)) + 2 * h * a + S + S'))
    (hS : S ≤ Q * h + R * w) (hS' : S' ≤ Q * h + R * w) :
    d2 ≤ (32 * M ^ 2 + 8 * E * ((T + 1) * (2 * a + 16 * ℓ * M ^ 2 + 4 * Λ * M) + 2 * a + 2 * Q))
        * h + 8 * E * (2 * R) * w := by
  set P : ℝ := (⌈T / h⌉₊ : ℝ) with hPdef
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  have hPh : P * h ≤ T + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hT hh.le)
    have h2 : P * h < (T / h + 1) * h := mul_lt_mul_of_pos_right h1 hh
    have h3 : (T / h + 1) * h = T + h := by field_simp
    linarith
  clear_value P
  set B₁ := 2 * a + 16 * ℓ * M ^ 2 + 4 * Λ * M with hB₁def
  have hB₁ : 0 ≤ B₁ := by positivity
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hbr : (τ + σ) * a + 16 * ℓ * M ^ 2 * h ^ 3 + 2 * Λ * (M * τ) + 2 * Λ * (M * σ)
      ≤ h ^ 2 * B₁ := by
    have b1 : (τ + σ) * a ≤ (2 * h ^ 2) * a := mul_le_mul_of_nonneg_right (by linarith) ha
    have b2 : h ^ 3 ≤ h ^ 2 := by
      have : h ^ 3 = h ^ 2 * h := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hh1
    have b3 : 16 * ℓ * M ^ 2 * h ^ 3 ≤ 16 * ℓ * M ^ 2 * h ^ 2 :=
      mul_le_mul_of_nonneg_left b2 (by positivity)
    have b4 : 2 * Λ * (M * τ) ≤ 2 * Λ * (M * h ^ 2) := by gcongr
    have b5 : 2 * Λ * (M * σ) ≤ 2 * Λ * (M * h ^ 2) := by gcongr
    rw [hB₁def]
    linarith
  have hPbr : P * ((τ + σ) * a + 16 * ℓ * M ^ 2 * h ^ 3 + 2 * Λ * (M * τ) + 2 * Λ * (M * σ))
      ≤ (T + 1) * (h * B₁) := by
    calc _ ≤ P * (h ^ 2 * B₁) := mul_le_mul_of_nonneg_left hbr hP0
      _ = (P * h) * (h * B₁) := by ring
      _ ≤ (T + 1) * (h * B₁) := mul_le_mul_of_nonneg_right hPh (by positivity)
  have hinner : P * ((τ + σ) * a + 16 * ℓ * M ^ 2 * h ^ 3 + 2 * Λ * (M * τ) + 2 * Λ * (M * σ))
      + 2 * h * a + S + S' ≤ ((T + 1) * B₁ + 2 * a + 2 * Q) * h + 2 * R * w := by
    linarith
  calc d2 ≤ _ := hg
    _ ≤ 32 * M ^ 2 * h + 8 * E * (((T + 1) * B₁ + 2 * a + 2 * Q) * h + 2 * R * w) := by
        gcongr
    _ = _ := by ring

/-- **The two-grid estimate on the horizon `T`.** There are constants `K₁, K₂` such that any two
exact schemes from a point `x₀` of finite slope, with steps `τ, σ ≤ h²`, `0 < h ≤ 1`,
`4ℓh ≤ ½` and `M_T h² ≤ r₀`, satisfy `d²(ū^τ(t), ū^σ(t)) ≤ K₁ h + K₂ ω(M_T h²)` on `[0,T]`. -/
theorem pair_bound (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hs : SplitComparison K A r₀ C Λ ω)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K₁ K₂ : ℝ, ∀ h τ σ : ℝ, 0 < τ → 0 < σ → τ ≤ h ^ 2 → σ ≤ h ^ 2 → 0 < h → h ≤ 1 →
      4 * ell lam * h ≤ 1 / 2 → stepConst (ell lam) (slopeR ψ x₀) T * h ^ 2 ≤ r₀ →
      ∀ U V : ℕ → X, IsMMScheme ψ τ U → U 0 = x₀ → IsMMScheme ψ σ V → V 0 = x₀ →
      ∀ t ∈ Icc (0 : ℝ) T, dist (pcInterp τ U t) (pcInterp σ V t) ^ 2
        ≤ K₁ * h + K₂ * ω (stepConst (ell lam) (slopeR ψ x₀) T * h ^ 2) := by
  have hM : 0 < stepConst (ell lam) (slopeR ψ x₀) T := stepConst_pos (slopeR_nonneg ψ x₀) T
  have hℓ : 0 ≤ ell lam := ell_nonneg lam
  have ha : 0 ≤ (ψ x₀).toReal - ((ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2) := by
    have := patch_lower_bound_toReal hbot hw hK hD hx₀ hfin hx₀
    linarith
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  set a := (ψ x₀).toReal - ((ψ x₀).toReal - slopeR ψ x₀ * D - ell lam / 2 * D ^ 2) with hadef
  set E := Real.exp (16 * ell lam * (T + 1)) with hEdef
  set Q := C * (M * Real.sqrt (T + 4) * Real.sqrt (1 + 2 * ell lam * (T + 4))
    + 2 * M ^ 2 * (T + 4)) with hQdef
  refine ⟨32 * M ^ 2 + 8 * E * ((T + 1) * (2 * a + 16 * ell lam * M ^ 2 + 4 * Λ * M)
    + 2 * a + 2 * Q), 8 * E * (2 * (M * (T + 4))),
    fun h τ σ hτ hσ hτh hσh hh hh1 hc hr U V hU hU0 hV hV0 t ht => ?_⟩
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hτ1 : τ ≤ 1 := (hτh.trans hh2).trans hh1
  have hσ1 : σ ≤ 1 := (hσh.trans hh2).trans hh1
  have hsτ : ell lam * τ ≤ 1 / 2 := by nlinarith
  have hsσ : ell lam * σ ≤ 1 / 2 := by nlinarith
  have hrτ := (mul_le_mul_of_nonneg_left hτh hM.le).trans hr
  have hrσ := (mul_le_mul_of_nonneg_left hσh hM.le).trans hr
  obtain ⟨e, hdU, heU⟩ := scheme_discreteEVI hbot hw hK hs hfin hT hτ hτ1 hsτ hrτ hU hU0
  obtain ⟨e', hdV, heV⟩ := scheme_discreteEVI hbot hw hK hs hfin hT hσ hσ1 hsσ hrσ hV hV0
  have stU := scheme_step_le hbot hw hfin hT hτ hτ1 hsτ hU hU0
  have stV := scheme_step_le hbot hw hfin hT hσ hσ1 hsσ hV hV0
  have hNU := le_ceil_div_mul hτ (T + 2)
  have hNV := le_ceil_div_mul hσ (T + 2)
  have hg := two_grid hdU hdV hbot (hU0.trans hV0.symm)
    (fun n hn => stU n (by omega)) (fun n hn => stV n (by omega)) hM.le
    (fun n hn => patch_lower_bound_toReal hbot hw hK hD hx₀ hfin (hdU.mem_dom n hn))
    (fun n hn => patch_lower_bound_toReal hbot hw hK hD hx₀ hfin (hdV.mem_dom n hn))
    (hτh.trans hh2) (hσh.trans hh2) hh1 hc hT (by linarith) (by linarith) ht
  rw [hU0] at hg
  have eU : Finset.Ioc 0 ⌈(T + 2) / τ⌉₊ = Finset.Icc 1 ⌈(T + 2) / τ⌉₊ :=
    (Icc_succ_eq_Ioc 0 _).symm
  have eV : Finset.Ioc 0 ⌈(T + 2) / σ⌉₊ = Finset.Icc 1 ⌈(T + 2) / σ⌉₊ :=
    (Icc_succ_eq_Ioc 0 _).symm
  rw [eU, eV] at hg
  have pU := heU.trans (patchErr_le hs hℓ hM hT hτ hτh hh hh1)
  have pV := heV.trans (patchErr_le hs hℓ hM hT hσ hσh hh hh1)
  exact pair_arith hM.le (Real.exp_pos _).le hT hℓ hs.Λ_nonneg ha hτh hσh hh hh1 hg pU pV

end Patch

end CurvatureSign
