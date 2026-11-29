module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec6.Comparison
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec6.Exhaustion
public import EVIPaper.Sec6.Growth
public import EVIPaper.Sec6.Minimiser
public import EVIPaper.Sec7.Growth
public import EVIPaper.Sec7.FarCut

/-!
# Sections 7.2 and 7.4: the spherical flow on unbounded domains, and its scheme

Paper: `sec-shk-unbdd.tex`, Section `shk:ss-tight` (Propositions `shk:tight`, `shk:cauchy`,
Theorem `shk:main`) and Section `shk:ss-mm` (Theorem `shk:mm`).

The proofs are instances of the abstract skeleton of `Sec6/Exhaustion.lean`, with the
substitutions the paper lists: `(δ, K, D) = (π/2, ω, ω)`, `ω = E'_∞ - e₀`, and the normalised
truncation `P̃_R` in place of `P_R`.

* `SHKExhaustion S 𝓔 λ e₀ E'_∞` — the measure-level input on a sphere `P` over an `HKSpace`
  (fields with paper labels in the project's working notes (not part of this repository)): the flows on `𝓟(Ω_R)`, the cut `P_R ν ∈ 𝓜`
  with `prelim:eq-truncHK`, its normalisation `P̃_R ν` with `prelim:eq-truncEs`, the energy
  bounds `e₀ ≤ 𝓔 ≤ E'_∞` on probabilities, closedness of `𝓟(Ω_R)`, and Proposition `shk:tight`.
* `SHKExhaustion.toExhaustion` — the abstract setting.  **Proved here**: the distance
  estimate `prelim:eq-truncSHK` with `δ = π/2` (from Sec2 `prelim_eq_truncSHK`), the
  energy interval `D = ω`.
* `shk_cauchy` — Proposition `shk:cauchy`.
* `shk_main` — Theorem `shk:main`: flow on the whole of `𝓟(Ω)`, uniqueness, contraction,
  convergence of the flows on the balls from normalised restrictions, and the rate.
* `shk_growth_pow_le`, `shk_eq_action`, `shk_eq_mt`, `shk_eq_tight_scalar` — the scalar core
  of Proposition `shk:tight` (`k^{2n} ≤ e^{7ωT}`, the action bound, `shk:eq-mt`, the tail).
* `shk_envelope_bounds`, `shk_envelope_tendsto`, `shk_mm`, `shk_exists_scheme` — Theorem
  `shk:mm` relative to `MSErrorEstimate`: `0 ≤ 𝓔 - 𝓔_σ ≤ ω`, `𝓔_σ → 𝓔`, and
  `d(S_t ν₀, Ū_τ(t)) ≤ 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √ω τ^{1/4}` on `[0,T]`.
  (`MSErrorEstimate` is a theorem, `EVIPaper.Sec5.msErrorEstimate`; `shk_mm'` in
  `Sec7/MSDischarge.lean` is `shk_mm` without that hypothesis.)
-/

@[expose] public section

namespace EVIPaper.Sec7

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.Sec6

/-- **The measure-level input of Theorem `shk:main`**, on a sphere `P` (the probabilities)
over an `HKSpace M`. -/
structure SHKExhaustion {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    (S : H.Sphere P) (𝓔 : P → EReal) (lam e0 Einf : ℝ) where
  /-- `XR R = 𝓟(Ω_R)`. -/
  XR : ℝ → Set P
  /-- The flows `S^R` on `𝓟(Ω_R)` (Corollary `tr:global`, Theorem `cp:main`). -/
  flowS : ℝ → ℝ → P → P
  /-- The normalised restriction `P̃_R ν = ν|_{B̄_R}/ν(B̄_R)`; any element of `XR R` if
  `ν(B̄_R) = 0`. -/
  trunc : ℝ → P → P
  /-- The restriction `P_R ν = ν|_{B̄_R}`, a measure. -/
  cutM : ℝ → P → M
  /-- `tail R ν = ν(Ω ∖ B̄_R)`. -/
  tail : ℝ → P → ℝ
  Rmin : ℝ
  /-- `ω = E'_∞ - e₀ ≥ 0` (`shk:eq-bdd`). -/
  slopes : e0 ≤ Einf
  /-- `𝓔 ≥ e₀` on probabilities (`prelim:eq-energybounds`). -/
  energy_ge : ∀ ν : P, ((e0 : ℝ) : EReal) ≤ 𝓔 ν
  /-- `𝓔 ≤ E'_∞` on probabilities (`prelim:eq-energybounds`). -/
  energy_le : ∀ ν : P, 𝓔 ν ≤ ((Einf : ℝ) : EReal)
  mono : ∀ R R' : ℝ, R ≤ R' → XR R ⊆ XR R'
  /-- `𝓟(Ω_R)` is closed in `(𝓟(Ω), SHK)`. -/
  closed : ∀ R : ℝ, IsClosed (XR R)
  /-- Theorem `cp:main` on `Ω_R` with Corollary `tr:global` and Lemma `prelim:normalise`. -/
  flow : ∀ R : ℝ, Rmin ≤ R → IsEVIFlow (restrictTo 𝓔 (XR R)) lam (XR R) (flowS R)
  trunc_mem : ∀ R : ℝ, Rmin ≤ R → ∀ ν : P, trunc R ν ∈ XR R
  tail_nonneg : ∀ (R : ℝ) (ν : P), 0 ≤ tail R ν
  tail_le_one : ∀ (R : ℝ) (ν : P), tail R ν ≤ 1
  tail_tendsto : ∀ ν : P, Tendsto (fun R : ℝ => tail R ν) atTop (𝓝 0)
  /-- `(P_R ν)(Ω) = 1 - ν(Ω ∖ B̄_R)`. -/
  cut_mass : ∀ (R : ℝ) (ν : P), H.mass (cutM R ν) = 1 - tail R ν
  /-- `prelim:eq-truncHK`: `HK²(ν, P_R ν) ≤ ν(Ω ∖ B̄_R)`. -/
  cut_dist : ∀ R : ℝ, Rmin ≤ R → ∀ ν : P, dist (S.toM ν) (cutM R ν) ^ 2 ≤ tail R ν
  /-- `P̃_R ν = P_R ν/(1 - ε)` when `ε < 1`. -/
  trunc_eq : ∀ R : ℝ, Rmin ≤ R → ∀ ν : P, tail R ν < 1 →
    S.toM (trunc R ν) = H.normalise (cutM R ν)
  /-- `prelim:eq-truncEs` (Lemma `shk:energy`, `shk:eq-cutE`). -/
  trunc_energy : ∀ R : ℝ, Rmin ≤ R → ∀ ν : P, tail R ν < 1 →
    𝓔 (trunc R ν) ≤ 𝓔 ν + (((Einf - e0) * tail R ν : ℝ) : EReal)
  /-- Proposition `shk:tight`. -/
  tight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ ν₀ ∈ XR R₀, ∀ T : ℝ, 0 < T →
    ∃ C₁ R₁ : ℝ, 0 ≤ C₁ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
      ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc (0 : ℝ) T, tail R (flowS R' t ν₀) ≤ C₁ / R

namespace SHKExhaustion

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} {S : H.Sphere P}
  {𝓔 : P → EReal} {lam e0 Einf : ℝ}

theorem neverBot (I : SHKExhaustion S 𝓔 lam e0 Einf) : NeverBot 𝓔 := fun ν hν => by
  have h := I.energy_ge ν
  rw [hν] at h
  exact (not_le.2 (EReal.bot_lt_coe _)) h

/-- Every probability measure has finite energy. -/
theorem dom_eq (I : SHKExhaustion S 𝓔 lam e0 Einf) : dom 𝓔 = univ :=
  eq_univ_of_forall fun ν => lt_of_le_of_lt (I.energy_le ν) (EReal.coe_lt_top _)

theorem toReal_mem (I : SHKExhaustion S 𝓔 lam e0 Einf) (ν : P) :
    e0 ≤ (𝓔 ν).toReal ∧ (𝓔 ν).toReal ≤ Einf :=
  ⟨coe_le_toReal (I.energy_ge ν) (by rw [I.dom_eq]; exact mem_univ _),
    toReal_le_of_le_coe I.neverBot (I.energy_le ν)⟩

/-- **`prelim:eq-truncSHK` in the form used by the comparison lemma**:
`SHK²(P̃_R ν, ν) ≤ (π/2)² ν(Ω ∖ B̄_R)`, for every `ν` (if all the mass is outside `B̄_R` the
bound is `SHK ≤ π/2`). -/
theorem trunc_dist (I : SHKExhaustion S 𝓔 lam e0 Einf) {R : ℝ} (hR : I.Rmin ≤ R) (ν : P) :
    dist (I.trunc R ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 * I.tail R ν := by
  have hπ := Real.pi_pos
  rcases lt_or_ge (I.tail R ν) 1 with hlt | hge
  · have h1 := S.prelim_eq_truncSHK ν (I.trunc R ν) hlt (I.cut_mass R ν) (I.cut_dist R hR ν)
      (I.trunc_eq R hR ν hlt)
    have h2 : dist (I.trunc R ν) ν ≤ Real.pi / 2 * √(I.tail R ν) := by
      rw [dist_comm]
      exact h1.1.trans h1.2
    have h3 := pow_le_pow_left₀ dist_nonneg h2 2
    rwa [mul_pow, Real.sq_sqrt (I.tail_nonneg R ν)] at h3
  · have h1 := S.dist_le_pi_div_two (I.trunc R ν) ν
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    have h3 : (Real.pi / 2) ^ 2 * 1 ≤ (Real.pi / 2) ^ 2 * I.tail R ν :=
      mul_le_mul_of_nonneg_left hge (by positivity)
    linarith

/-- **The abstract setting of Theorem `shk:main`**: `(δ, K, D) = (π/2, ω, ω)`. -/
noncomputable def toExhaustion (I : SHKExhaustion S 𝓔 lam e0 Einf) : Exhaustion 𝓔 lam where
  XR := I.XR
  S := I.flowS
  P := I.trunc
  tail := I.tail
  Rmin := I.Rmin
  δ := Real.pi / 2
  K := Einf - e0
  K_nonneg := by linarith [I.slopes]
  neverBot := I.neverBot
  closed := I.closed
  mono := I.mono
  flow := I.flow
  P_mem := I.trunc_mem
  tail_nonneg := I.tail_nonneg
  tail_tendsto := I.tail_tendsto
  trunc_dist := fun _ hR ν => I.trunc_dist hR ν
  trunc_energy := by
    intro R hR ν _
    rcases lt_or_ge (I.tail R ν) 1 with hlt | hge
    · exact I.trunc_energy R hR ν hlt
    · have h1 : ((Einf : ℝ) : EReal) ≤ ((e0 : ℝ) : EReal)
          + (((Einf - e0) * I.tail R ν : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]
        have := mul_le_mul_of_nonneg_left hge (by linarith [I.slopes] : (0 : ℝ) ≤ Einf - e0)
        linarith
      exact (I.energy_le _).trans (h1.trans (add_le_add (I.energy_ge ν) le_rfl))
  tight := by
    intro R₀ hR₀ ν₀ hν₀ T hT
    obtain ⟨C₁, R₁, hC₁, hR₁, hR₁1, htail⟩ := I.tight R₀ hR₀ ν₀ hν₀.1 T hT
    refine ⟨C₁, Einf - e0, R₁, hC₁, by linarith [I.slopes], hR₁, hR₁1, htail, ?_⟩
    intro R _ t _
    have h1 := I.toReal_mem ν₀
    have h2 := I.toReal_mem (I.flowS R t ν₀)
    linarith [h1.2, h2.1]

end SHKExhaustion

/-- **Proposition `shk:cauchy`**, relative to `SHKExhaustion`: for `ν₀ ∈ 𝓟(Ω_{R₀})` and `T > 0` there are `C₂` and `R₁ ≥ R₀` with
`sup_{t ≤ T} SHK(S^R_t ν₀, S^{R'}_t ν₀) ≤ C₂ R^{-1/6}` for all `R' ≥ R ≥ R₁`. -/
theorem shk_cauchy {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    {S : H.Sphere P} {𝓔 : P → EReal} {lam e0 Einf : ℝ} (I : SHKExhaustion S 𝓔 lam e0 Einf)
    (hlsc : LowerSemicontinuous 𝓔) {R₀ : ℝ} (hR₀ : I.Rmin ≤ R₀) {ν₀ : P} (hν₀ : ν₀ ∈ I.XR R₀) {T : ℝ} (hT : 0 < T) :
    ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' →
      ∀ t ∈ Icc (0 : ℝ) T,
        dist (I.flowS R t ν₀) (I.flowS R' t ν₀) ≤ C₂ * R ^ (-(1 / 6) : ℝ) :=
  I.toExhaustion.cauchy hlsc hR₀ ⟨hν₀, by rw [I.dom_eq]; exact mem_univ _⟩ hT

/-- **Theorem `shk:main`** (spherical flow on unbounded domains), relative to
`SHKExhaustion` (no hypothesis from \cite{MuS20}).  There is a map `Sf` such that

1. `Sf` is an `EVI_λ` flow of `𝓔` on the whole of `𝓟(Ω)`;
2. every `EVI_λ` solution starting at `ν₀` is `t ↦ Sf t ν₀`;
3. `Sf` is `λ`-contractive;
4. the solutions on `𝓟(Ω_R)` starting at the normalised restrictions `P̃_R ν₀` converge to
   `t ↦ Sf t ν₀` uniformly on `[0,T]` as `R → ∞`;
5. for `ν₀ ∈ 𝓟(Ω_{R₀})` the convergence `S^R_t ν₀ → Sf t ν₀` has the rate `C₂ R^{-1/6}`. -/
theorem shk_main {M P : Type*} [MetricSpace M] [MetricSpace P] [CompleteSpace P]
    {H : HKSpace M} {S : H.Sphere P} {𝓔 : P → EReal} {lam e0 Einf : ℝ}
    (I : SHKExhaustion S 𝓔 lam e0 Einf) (hlsc : LowerSemicontinuous 𝓔) :
    ∃ Sf : ℝ → P → P, IsEVIFlow 𝓔 lam univ Sf ∧
      (∀ (ν₀ : P) (u : ℝ → P), IsEVISolution 𝓔 lam u → StartsAt u ν₀ →
        ∀ t : ℝ, 0 < t → u t = Sf t ν₀) ∧
      (∀ (ν₀ ν₁ : P) (t : ℝ), 0 ≤ t →
        dist (Sf t ν₀) (Sf t ν₁) ≤ Real.exp (-lam * t) * dist ν₀ ν₁) ∧
      (∀ (ν₀ : P) (T : ℝ), 0 < T → ∀ η : ℝ, 0 < η → ∃ Rs : ℝ, ∀ R : ℝ, Rs ≤ R →
        ∀ t ∈ Icc (0 : ℝ) T, dist (I.flowS R t (I.trunc R ν₀)) (Sf t ν₀) ≤ η) ∧
      ∀ R₀ : ℝ, I.Rmin ≤ R₀ → ∀ ν₀ ∈ I.XR R₀, ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
          dist (I.flowS R t ν₀) (Sf t ν₀) ≤ C₂ * R ^ (-(1 / 6) : ℝ) := by
  obtain ⟨Sf, h1, h2, h3, h4, h5⟩ := I.toExhaustion.main hlsc
  have hcl : closure (dom 𝓔) = univ := by rw [I.dom_eq, closure_univ]
  rw [hcl] at h1
  have hmem : ∀ ν : P, ν ∈ closure (dom 𝓔) := fun ν => by
    rw [hcl]
    exact mem_univ ν
  refine ⟨Sf, h1, fun ν₀ u hu hst t ht => h2 ν₀ (hmem ν₀) u hu hst t ht,
    fun ν₀ ν₁ t ht => h3 ν₀ (hmem ν₀) ν₁ (hmem ν₁) t ht,
    fun ν₀ T hT η hη => h4 ν₀ (hmem ν₀) T hT η hη, ?_⟩
  intro R₀ hR₀ ν₀ hν₀ T hT
  exact h5 R₀ hR₀ ν₀ ⟨hν₀, by rw [I.dom_eq]; exact mem_univ _⟩ T hT

/-! ### Proposition `shk:tight`: scalar core -/

/-- **`k^{2n} ≤ e^{7ωT}`** (proof of Proposition `shk:tight`): for `21τω ≤ 1`,
`k = (1 - 3τω)⁻¹` and `nτ ≤ T`. -/
theorem shk_growth_pow_le {τ ω T : ℝ} {n : ℕ} (hτ : 0 < τ) (hω : 0 ≤ ω)
    (hsmall : 21 * τ * ω ≤ 1) (hn : (n : ℝ) * τ ≤ T) :
    ((1 - 3 * τ * ω)⁻¹) ^ (2 * n) ≤ Real.exp (7 * ω * T) ∧ 0 < 1 - 3 * τ * ω := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = τ * ω := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hx1 : 21 * x ≤ 1 := by
    rw [hx]
    linarith
  have hpos : 0 < 1 - 3 * τ * ω := by
    have : 1 - 3 * τ * ω = 1 - 3 * x := by
      rw [hx]
      ring
    linarith
  refine ⟨?_, hpos⟩
  have hk : (1 - 3 * τ * ω)⁻¹ ≤ Real.exp (7 / 2 * x) := by
    have h1 : (1 - 3 * τ * ω)⁻¹ ≤ 1 + 7 / 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      have : 1 - 3 * τ * ω = 1 - 3 * x := by
        rw [hx]
        ring
      rw [this]
      nlinarith
    linarith [Real.add_one_le_exp (7 / 2 * x)]
  have h2 := pow_le_pow_left₀ (inv_nonneg.2 hpos.le) hk (2 * n)
  have h3 : Real.exp (7 / 2 * x) ^ (2 * n) = Real.exp (7 * ω * ((n : ℝ) * τ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hx]
    push_cast
    ring
  have h4 : Real.exp (7 * ω * ((n : ℝ) * τ)) ≤ Real.exp (7 * ω * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hn (by positivity))
  linarith

/-- **The action bound on the sphere**: for an exact scheme of an energy with values in
`[e₀, E'_∞]`, `∑_{j<n} SHK²(μ_j, μ_{j+1}) ≤ 2τω`. -/
theorem shk_eq_action {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ e0 Einf : ℝ}
    {U : ℕ → X} (hU : IsMMScheme φ τ U) (hτ : 0 < τ) (hbot : NeverBot φ)
    (hge : ∀ x : X, e0 ≤ (φ x).toReal) (hle : ∀ x : X, (φ x).toReal ≤ Einf) (n : ℕ) :
    ∑ j ∈ Finset.range n, dist (U j) (U (j + 1)) ^ 2 ≤ 2 * τ * (Einf - e0) := by
  have h1 := hk_eq_action hU hτ hbot (n := n) (c := -e0) (by linarith [hge (U n)])
  have h2 : 2 * τ * ((φ (U 0)).toReal + -e0) ≤ 2 * τ * (Einf - e0) :=
    mul_le_mul_of_nonneg_left (by linarith [hle (U 0)]) (by linarith)
  linarith

/-- **`shk:eq-mt`**: the iteration of the one-step cutoff inequality `hk:eq-onestep` on the
sphere (all masses equal `1`, action at most `2τω`):
`∫φ dμ_n ≤ K ∫φ dμ_0 + (π/2) L K² √(Tω)`, `K = K_{T,ω}`. -/
theorem shk_eq_mt {m h : ℕ → ℝ} {k Kc L τ T ω : ℝ} {n : ℕ} (hk0 : 0 ≤ k) (hL : 0 ≤ L)
    (hKc : 1 ≤ Kc) (hω : 0 ≤ ω)
    (hstep : ∀ j : ℕ, j < n →
      m (j + 1) ≤ k ^ 2 * m j + Real.pi / (2 * √2) * L * (k * √k) * √(1 : ℝ) * h j)
    (hm0 : 0 ≤ m 0) (hh : ∀ j : ℕ, j < n → 0 ≤ h j) (hpow : k ^ (2 * n) ≤ Kc)
    (hk32 : k * √k ≤ Kc) (haction : ∑ j ∈ Finset.range n, h j ^ 2 ≤ 2 * τ * ω)
    (hnτ : (n : ℝ) * τ ≤ T) :
    m n ≤ Kc * m 0 + Real.pi / 2 * L * Kc ^ 2 * √(T * ω) := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have key := hk_eq_cutoff_scalar (Mm := fun _ => (1 : ℝ)) (Mb := 1) hk0 hL
    (c := Real.pi / (2 * √2)) (by have := Real.pi_pos; positivity) hKc zero_le_one hω hstep
    hm0 hh (fun _ _ => le_rfl) hpow hk32 haction hnτ
  have e : Real.pi / (2 * √2) * √2 = Real.pi / 2 := by
    field_simp
  rw [e, one_mul] at key
  exact key

/-- **The tail bound of Proposition `shk:tight`**: with a cutoff vanishing on `B_{ρ/2}`,
equal to `1` outside `B_ρ`, of Lipschitz constant `2/ρ`, `shk:eq-mt` gives
`μ_n(Ω ∖ B_ρ) ≤ π K² √(Tω)/ρ`. -/
theorem shk_eq_tight_scalar {tailn mn m0 Kc T ω ρ : ℝ} (hρ : 0 < ρ) (htail : tailn ≤ mn)
    (hm0 : m0 = 0) (hcut : mn ≤ Kc * m0 + Real.pi / 2 * (2 / ρ) * Kc ^ 2 * √(T * ω)) :
    tailn ≤ Real.pi * Kc ^ 2 * √(T * ω) / ρ := by
  rw [hm0, mul_zero, zero_add] at hcut
  have e : Real.pi / 2 * (2 / ρ) * Kc ^ 2 * √(T * ω) = Real.pi * Kc ^ 2 * √(T * ω) / ρ := by
    field_simp
  linarith

/-! ### Theorem `shk:mm` -/

section MM

variable {Y : Type*} [MetricSpace Y] {𝓔 : Y → EReal} {e0 Einf : ℝ}

/-- **Theorem `shk:mm`, "`0 ≤ 𝓔(ν₀) - 𝓔_σ(ν₀) ≤ ω`"**: if `e₀ ≤ 𝓔 ≤ E'_∞` everywhere, then
`e₀ ≤ 𝓔_σ(ν₀) ≤ 𝓔(ν₀) ≤ E'_∞` for every `σ > 0`. -/
theorem shk_envelope_bounds (hge : ∀ ν : Y, ((e0 : ℝ) : EReal) ≤ 𝓔 ν)
    (hle : ∀ ν : Y, 𝓔 ν ≤ ((Einf : ℝ) : EReal)) {σ : ℝ} (hσ : 0 < σ) (ν₀ : Y) :
    0 ≤ (𝓔 ν₀).toReal - (moreauYosida 𝓔 σ ν₀).toReal ∧
      (𝓔 ν₀).toReal - (moreauYosida 𝓔 σ ν₀).toReal ≤ Einf - e0 := by
  have hlow : ((e0 : ℝ) : EReal) ≤ moreauYosida 𝓔 σ ν₀ := by
    rw [moreauYosida_of_ne_zero 𝓔 hσ.ne']
    refine le_iInf fun y => ?_
    unfold mmFunctional
    have h0 : (0 : EReal) ≤ ((dist ν₀ y ^ 2 / (2 * σ) : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (by positivity)
    calc ((e0 : ℝ) : EReal) = (e0 : EReal) + 0 := (add_zero _).symm
      _ ≤ 𝓔 y + ((dist ν₀ y ^ 2 / (2 * σ) : ℝ) : EReal) := add_le_add (hge y) h0
  have hup : moreauYosida 𝓔 σ ν₀ ≤ 𝓔 ν₀ := moreauYosida_le 𝓔 σ ν₀
  have htop : 𝓔 ν₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hle ν₀) (EReal.coe_lt_top _))
  have hbot : 𝓔 ν₀ ≠ ⊥ := fun hb => by
    have h := hge ν₀
    rw [hb] at h
    exact (not_le.2 (EReal.bot_lt_coe _)) h
  have htop' : moreauYosida 𝓔 σ ν₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hup (lt_top_iff_ne_top.2 htop))
  have hbot' : moreauYosida 𝓔 σ ν₀ ≠ ⊥ := fun hb => by
    rw [hb] at hlow
    exact (not_le.2 (EReal.bot_lt_coe _)) hlow
  have h1 : (moreauYosida 𝓔 σ ν₀).toReal ≤ (𝓔 ν₀).toReal :=
    EReal.toReal_le_toReal hup hbot' htop
  have h2 : e0 ≤ (moreauYosida 𝓔 σ ν₀).toReal := by
    rw [← EReal.coe_toReal htop' hbot', EReal.coe_le_coe_iff] at hlow
    exact hlow
  have h3 : (𝓔 ν₀).toReal ≤ Einf := by
    have h := hle ν₀
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h
    exact h
  exact ⟨by linarith, by linarith⟩

/-- **Theorem `shk:mm`, "the difference tends to zero as `σ ↓ 0`"**: Lemma `prelim:envelope`
with `b = 0`. -/
theorem shk_envelope_tendsto (hlsc : LowerSemicontinuous 𝓔)
    (hge : ∀ ν : Y, ((e0 : ℝ) : EReal) ≤ 𝓔 ν) (ν₀ : Y) :
    Tendsto (fun σ : ℝ => moreauYosida 𝓔 σ ν₀) (𝓝[>] (0 : ℝ)) (𝓝 (𝓔 ν₀)) := by
  refine prelim_envelope_tendsto hlsc (a := -e0) (b := 0) le_rfl (fun y => ?_)
  have e : -(-e0) - 0 * dist ν₀ y ^ 2 = e0 := by ring
  rw [e]
  exact hge y

/-- **Theorem `shk:mm`, existence of exact schemes**, given that the step functional attains
its minimum from every point. For bounded-slope energies on actual probability measures,
`Sec7.shk_minimiser_measure` supplies this hypothesis (codex, 4cm). -/
theorem shk_exists_scheme {τ : ℝ}
    (hmin : ∀ ν : Y, ∃ ν' : Y, IsMMStep 𝓔 τ ν ν') (hdom : ∀ ν : Y, ν ∈ dom 𝓔) (ν₀ : Y) :
    ∃ U : ℕ → Y, U 0 = ν₀ ∧ IsMMScheme 𝓔 τ U :=
  ⟨schemeRec 𝓔 τ ν₀, rfl, hdom ν₀, fun _ => schemeRec_step (hmin _)⟩

/-- **Theorem `shk:mm`**, relative to `MSErrorEstimate`.  Let `e₀ ≤ 𝓔 ≤ E'_∞` on the geodesic
space `(𝓟(Ω), SHK)`, let `𝓔` be lower semicontinuous (Lemma `prelim:lsc`) and strongly
geodesically `λ`-convex (Corollary `tr:global` on
`Ω`) and let `Sf` be its `EVI_λ` flow (Theorem `shk:main`).  Then every exact scheme `U` with
step `0 < τ < 1`, `-12λ₀τ ≤ 1`, `λ₀ = min{λ,0}`, satisfies, for every `T ≥ 0` and
`t ∈ [0,T]`,
`SHK(Sf t U⁰, Ū_τ(t)) ≤ 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √ω · τ^{1/4}`, `ω = E'_∞ - e₀`. -/
theorem shk_mm [GeodesicSpace Y] {lam : ℝ} (hge : ∀ ν : Y, ((e0 : ℝ) : EReal) ≤ 𝓔 ν)
    (hle : ∀ ν : Y, 𝓔 ν ≤ ((Einf : ℝ) : EReal)) (hlsc : LowerSemicontinuous 𝓔)
    (hconv : StronglyGeodesicallyConvex 𝓔 lam)
    {Sf : ℝ → Y → Y} (hS : IsEVIFlow 𝓔 lam univ Sf) (hMS : MSErrorEstimate 𝓔 (min lam 0))
    {τ : ℝ} {U : ℕ → Y} (hτ : 0 < τ) (hτ1 : τ < 1) (hsmall : -12 * min lam 0 * τ ≤ 1)
    (hU : IsMMScheme 𝓔 τ U) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T, dist (Sf t (U 0)) (piecewiseConstant τ U t)
      ≤ 10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * min lam 0 * (T + 1)) * √(Einf - e0)
        * τ ^ (1 / 4 : ℝ) := by
  have hdom : dom 𝓔 = univ :=
    eq_univ_of_forall fun ν => lt_of_le_of_lt (hle ν) (EReal.coe_lt_top _)
  have hcl : closure (dom 𝓔) = univ := by rw [hdom, closure_univ]
  have hw : WeaklyGeodesicallyConvex 𝓔 (min lam 0) :=
    (prelim_rem_convexity_i_strong_weak hconv).mono (min_le_left _ _)
  have hS0 : IsEVIFlow 𝓔 (min lam 0) (closure (dom 𝓔)) Sf := by
    rw [hcl]
    exact isEVIFlow_mono_lam hS (min_le_left _ _)
  have hbot : NeverBot 𝓔 := fun ν hν => by
    have h1 := hge ν
    rw [hν] at h1
    exact (not_le.2 (EReal.bot_lt_coe _)) h1
  exact mm_rate_of_envelope_bound hbot hlsc (min_le_right _ _) hw hS0 hMS hτ hτ1 hsmall hU hT
    (fun σ hσ _ => (shk_envelope_bounds hge hle hσ (U 0)).2)

end MM

end EVIPaper.Sec7
