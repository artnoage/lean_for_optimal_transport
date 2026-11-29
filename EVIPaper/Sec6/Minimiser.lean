module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec5.ErrorIntegral
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec6.EVILimits

/-!
# Section 6.5: the minimizing movement scheme on the unbounded domain

Paper: `sec-hk-unbdd.tex`, Section `hk:ss-mm`: Lemma `hk:minimiser`, Theorem `hk:mm`.

## Lemma `hk:minimiser`

* `hk_minimiser_coercive`, `coercive_lower`, `hk_minimiser_mass_bound` — coercivity in the
  mass: `J(μ) ≥ [k⁻¹M - 2√(M M₀) + M₀]/(2τ) ≥ M₀(1 - k)/(2τ)`, and a bound of the mass by
  the value of `J` (real variables; the two inputs are `𝓔 ≥ e₀ μ(Ω)` and the lower mass bound
  of `prelim:eq-massbound`).
* `hk_eq_cutJ` — `hk:eq-cutJ` from the far-cut inequality `prelim:eq-farcut` and
  `𝓔(μ) - 𝓔(μ|_{F^c}) ≥ e₀ a`.
* `far_mass_bound`, `hk_minimiser_far` — `a ≤ 4k²(ε + τ k⁻¹ δ)` for a `δ`-minimiser.
* `far_limsup` — `limsup_j a_j ≤ max{1,4k²} ε`.
* `TightInterface H 𝓔 e₀` — the measure-level input: far mass `far ρ μ = μ(Ω ∖ B_ρ)`, the
  cut `cut ρ μ = μ|_{B_ρ}`, `prelim:eq-farcut`, the energy of the cut, lower
  semicontinuity (`prelim:lsc`), `𝓔 ≥ e₀ μ(Ω)`, and compactness of bounded tight sequences
  (Prokhorov's theorem, with "`HK` metrises narrow convergence", `prelim:HKfacts`).
* `hk_minimiser` — **Lemma `hk:minimiser`** relative to `TightInterface`: the step functional
  attains its infimum, from every `μ₀`.  `hk_exists_scheme`: exact schemes exist.

## Theorem `hk:mm`

* `sigma_scale_pos` — `1 + 2σe₀ ≥ e^{λ₀ s} > 0` for `σ = ∫_0^s e^{λ₀ r} dr`, `λ₀ ≤ 0`,
  `λ₀ ≤ 2e₀` (the computation with `λ ≤ 2e₀`).
* `hk_moreauYosida_ge` — `𝓔_σ(μ) ≥ e₀ μ(Ω)/(1 + 2σe₀)` (uses the lower mass bound).
* `hk_envelope_tendsto` — `𝓔_σ(μ) → 𝓔(μ)` as `σ ↓ 0` (Sec2 `prelim_envelope_tendsto`
  with `𝓔(ν) ≥ -2e₀⁻ μ(Ω) - 2e₀⁻ HK²(μ,ν)`).
* `mm_rate_of_envelope_bound` — in any geodesic metric space: the estimate
  `prelim:eq-MSerror` (interface `MSErrorEstimate`) and a bound `φ(U⁰) - φ_σ(U⁰) ≤ B` at
  the scales `σ` that occur give `d(S_t U⁰, Ū_τ(t)) ≤ C τ^{1/4}` uniformly on `[0,T]`.
* `hk_mm` — **Theorem `hk:mm`**, first three sentences, relative to `MSErrorEstimate`: every
  exact scheme from a finite-energy datum converges to the flow uniformly on `[0,T]`, with
  the rate `τ^{1/4}`.

`MSErrorEstimate` is a theorem (`EVIPaper.Sec5.msErrorEstimate`); the forms of
`mm_rate_of_envelope_bound` and `hk_mm` without that hypothesis are in
`Sec6/MSDischarge.lean`.  Since the `Prop` was restated with `NeverBot φ` and
`LowerSemicontinuous φ`, both theorems assume that the functional is lower semicontinuous.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

/-! ### Lemma `hk:minimiser`: real-variable parts -/

/-- **Coercivity in the mass**: with `M = μ(Ω)`, `M₀ = μ₀(Ω)`, from `HK² ≥ (√M - √M₀)²` and
`𝓔(μ) ≥ e₀ M`: `J(μ) ≥ [(1 + 2τe₀) M - 2√(M M₀) + M₀]/(2τ)`. -/
theorem hk_minimiser_coercive {τ e0 M M0 dsq E : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hM0 : 0 ≤ M0)
    (hd : (√M - √M0) ^ 2 ≤ dsq) (hE : e0 * M ≤ E) :
    ((1 + 2 * τ * e0) * M - 2 * √(M * M0) + M0) / (2 * τ) ≤ dsq / (2 * τ) + E := by
  have h1 : (√M - √M0) ^ 2 = M - 2 * √(M * M0) + M0 := by
    rw [Real.sqrt_mul hM]
    nlinarith [Real.sq_sqrt hM, Real.sq_sqrt hM0]
  have h2 : ((1 + 2 * τ * e0) * M - 2 * √(M * M0) + M0) / (2 * τ)
      = (M - 2 * √(M * M0) + M0) / (2 * τ) + e0 * M := by
    field_simp
    ring
  have h3 := div_le_div_of_nonneg_right hd (by linarith : (0 : ℝ) ≤ 2 * τ)
  rw [h1] at h3
  linarith

/-- `κ M - 2√(M M₀) + M₀ ≥ M₀ (1 - κ⁻¹)` for `κ > 0`: the step functional is bounded
below. -/
theorem coercive_lower {κ M M0 : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (hM0 : 0 ≤ M0) :
    M0 * (1 - κ⁻¹) ≤ κ * M - 2 * √(M * M0) + M0 := by
  rw [Real.sqrt_mul hM]
  have hx := Real.sq_sqrt hM
  have hy := Real.sq_sqrt hM0
  have hk : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
  have key : 0 ≤ κ * (√M - κ⁻¹ * √M0) ^ 2 := by positivity
  have e : κ * (√M - κ⁻¹ * √M0) ^ 2
      = κ * √M ^ 2 - 2 * (κ * κ⁻¹) * (√M * √M0) + (κ * κ⁻¹) * κ⁻¹ * √M0 ^ 2 := by ring
  rw [e, hk, hx, hy] at key
  linarith

/-- **Minimising sequences have bounded mass**: `κ M - 2√(M M₀) + M₀ ≤ C` implies
`M ≤ 2C/κ + 4M₀/κ²`. -/
theorem hk_minimiser_mass_bound {κ M M0 C : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M) (hM0 : 0 ≤ M0)
    (h : κ * M - 2 * √(M * M0) + M0 ≤ C) : M ≤ 2 * C / κ + 4 * M0 / κ ^ 2 := by
  rw [Real.sqrt_mul hM] at h
  have hx := Real.sq_sqrt hM
  have hy := Real.sq_sqrt hM0
  have key : 0 ≤ (κ * √M - 2 * √M0) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left h hκ.le
  have h2 : κ ^ 2 * M ≤ 2 * C * κ + 4 * M0 := by nlinarith
  have e : 2 * C / κ + 4 * M0 / κ ^ 2 = (2 * C * κ + 4 * M0) / κ ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

/-- **`hk:eq-cutJ`**: from the far-cut inequality `prelim:eq-farcut` (`dcut ≤ d - a + 2√(aε)`
for the squared distances) and `𝓔(μ|_{F^c}) ≤ 𝓔(μ) - e₀ a`,
`J(μ|_{F^c}) - J(μ) ≤ [2√(aε) - (1 + 2τe₀) a]/(2τ)`. -/
theorem hk_eq_cutJ {τ e0 a ε d dcut E Ecut : ℝ} (hτ : 0 < τ)
    (hfar : dcut ≤ d - a + 2 * √(a * ε)) (hE : Ecut ≤ E - e0 * a) :
    (dcut / (2 * τ) + Ecut) - (d / (2 * τ) + E)
      ≤ (2 * √(a * ε) - (1 + 2 * τ * e0) * a) / (2 * τ) := by
  have h1 := div_le_div_of_nonneg_right hfar (by linarith : (0 : ℝ) ≤ 2 * τ)
  have e : (2 * √(a * ε) - (1 + 2 * τ * e0) * a) / (2 * τ)
      = (d - a + 2 * √(a * ε)) / (2 * τ) - d / (2 * τ) - e0 * a := by
    field_simp
    ring
  rw [e]
  linarith

/-- **Solving the quadratic** in the proof of Lemma `hk:minimiser`: if
`κ a - 2√(aε) ≤ 2τδ` with `κ > 0`, then `a ≤ 4 (ε + τκδ)/κ²`. -/
theorem far_mass_bound {κ τ a ε δ : ℝ} (hκ : 0 < κ) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (h : κ * a - 2 * √(a * ε) ≤ 2 * τ * δ) : a ≤ 4 * (ε + τ * κ * δ) / κ ^ 2 := by
  rw [Real.sqrt_mul ha] at h
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hε
  have key : 0 ≤ (κ * √a - 2 * √ε) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left h hκ.le
  have h2 : κ ^ 2 * a ≤ 4 * (ε + τ * κ * δ) := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The bound on the far mass of a `δ`-minimiser** (Lemma `hk:minimiser`):
`a ≤ 4k²(ε + τ k⁻¹ δ)`, `k = (1 + 2τe₀)⁻¹`, from the far-cut inequality, the energy of the
cut, and `J(μ) ≤ J(μ|_{F^c}) + δ`. -/
theorem hk_minimiser_far {τ e0 a ε δ d dcut E Ecut : ℝ} (hτ : 0 < τ)
    (hκ : 0 < 1 + 2 * τ * e0) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hfar : dcut ≤ d - a + 2 * √(a * ε)) (hE : Ecut ≤ E - e0 * a)
    (hmin : d / (2 * τ) + E ≤ dcut / (2 * τ) + Ecut + δ) :
    a ≤ 4 * ((1 + 2 * τ * e0)⁻¹) ^ 2 * (ε + τ * ((1 + 2 * τ * e0)⁻¹)⁻¹ * δ) := by
  have h1 := hk_eq_cutJ hτ hfar hE
  have h2 : -δ ≤ (2 * √(a * ε) - (1 + 2 * τ * e0) * a) / (2 * τ) := by linarith
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * τ)] at h2
  have h3 := far_mass_bound hκ ha hε (τ := τ) (δ := δ) (by linarith)
  rw [inv_inv, inv_pow]
  have e : 4 * ((1 + 2 * τ * e0) ^ 2)⁻¹ * (ε + τ * (1 + 2 * τ * e0) * δ)
      = 4 * (ε + τ * (1 + 2 * τ * e0) * δ) / (1 + 2 * τ * e0) ^ 2 := by
    field_simp
  rw [e]
  exact h3

/-- **`limsup_j μʲ(F) ≤ max{1, 4k²} ε`**: if `δ_j → 0` and for every `j` either `a_j ≤ ε` or
`a_j ≤ 4k²(ε + cδ_j)`, then for every `η > 0` eventually `a_j ≤ max{1,4k²} ε + η`. -/
theorem far_limsup {a δ : ℕ → ℝ} {ε k c : ℝ} (hε : 0 ≤ ε) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ j : ℕ, a j ≤ ε ∨ a j ≤ 4 * k ^ 2 * (ε + c * δ j)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, a j ≤ max 1 (4 * k ^ 2) * ε + η := by
  have h1 : Tendsto (fun j => 4 * k ^ 2 * (c * δ j)) atTop (𝓝 0) := by
    have := (hδ.const_mul c).const_mul (4 * k ^ 2)
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds hη)] with j hj
  rcases h j with h2 | h2
  · have h3 : ε ≤ max 1 (4 * k ^ 2) * ε := by
      have := mul_le_mul_of_nonneg_right (le_max_left 1 (4 * k ^ 2)) hε
      linarith
    linarith
  · have h3 : 4 * k ^ 2 * ε ≤ max 1 (4 * k ^ 2) * ε :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (4 * k ^ 2)) hε
    have h4 : 4 * k ^ 2 * (ε + c * δ j) = 4 * k ^ 2 * ε + 4 * k ^ 2 * (c * δ j) := by ring
    linarith

/-! ### Lemma `hk:minimiser`: existence relative to a measure-level interface -/

/-- **The measure-level input of Lemma `hk:minimiser`**, for an energy `𝓔` on an `HKSpace`. -/
structure TightInterface {M : Type*} [MetricSpace M] (H : HKSpace M) (𝓔 : M → EReal)
    (e0 : ℝ) where
  /-- `far ρ μ = μ(Ω ∖ B_ρ)`. -/
  far : ℝ → M → ℝ
  /-- `cut ρ μ = μ|_{B_ρ}`. -/
  cut : ℝ → M → M
  far_nonneg : ∀ (ρ : ℝ) (μ : M), 0 ≤ far ρ μ
  /-- The far mass of a fixed measure tends to zero. -/
  far_tendsto : ∀ μ : M, Tendsto (fun ρ : ℝ => far ρ μ) atTop (𝓝 0)
  /-- `𝓔(μ) ≥ e₀ μ(Ω)` (`prelim:eq-energybounds`). -/
  energy_ge : ∀ μ : M, ((e0 * H.mass μ : ℝ) : EReal) ≤ 𝓔 μ
  /-- Lemma `prelim:lsc`. -/
  lsc : LowerSemicontinuous 𝓔
  /-- **The far-cut inequality `prelim:eq-farcut`** (Lemma `prelim:split`), with
  `F = Ω ∖ B_{ρ+π/2}`, `ε = μ₀(Ω ∖ B_ρ)`, `a = μ(F)`; it is asked only for `a ≥ ε`. -/
  farcut : ∀ (μ₀ μ : M) (ρ : ℝ), far ρ μ₀ ≤ far (ρ + Real.pi / 2) μ →
    dist μ₀ (cut (ρ + Real.pi / 2) μ) ^ 2 ≤ dist μ₀ μ ^ 2 - far (ρ + Real.pi / 2) μ
      + 2 * √(far (ρ + Real.pi / 2) μ * far ρ μ₀)
  /-- `𝓔(μ) - 𝓔(μ|_{F^c}) ≥ e₀ μ(F)` (proof of Lemma `hk:minimiser`; as in Lemma
  `hk:growth`). -/
  cut_energy : ∀ (ρ : ℝ) (μ : M), μ ∈ dom 𝓔 →
    cut ρ μ ∈ dom 𝓔 ∧ (𝓔 (cut ρ μ)).toReal + e0 * far ρ μ ≤ (𝓔 μ).toReal
  /-- **Prokhorov's theorem**, with "`HK` metrises narrow convergence" (Proposition
  `prelim:HKfacts`): a sequence with bounded mass and uniformly small far mass has an
  `HK`-convergent subsequence. -/
  compact : ∀ μs : ℕ → M, (∃ C : ℝ, ∀ j : ℕ, H.mass (μs j) ≤ C) →
    (∀ η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ᶠ j in atTop, far ρ (μs j) ≤ η) →
    ∃ (μ : M) (ψ : ℕ → ℕ), StrictMono ψ ∧ Tendsto (fun j => μs (ψ j)) atTop (𝓝 μ)

/-- **Lemma `hk:minimiser`** (existence of exact minimisers), relative to `TightInterface`:
for `τ > 0` with `1 + 2τe₀ > 0` and every `μ₀`, the functional
`J(μ) = HK²(μ₀,μ)/(2τ) + 𝓔(μ)` attains its infimum. -/
theorem hk_minimiser {M : Type*} [MetricSpace M] {H : HKSpace M} {𝓔 : M → EReal} {e0 : ℝ}
    (I : TightInterface H 𝓔 e0) {τ : ℝ} (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e0) (μ₀ : M) :
    ∃ μ : M, IsMMStep 𝓔 τ μ₀ μ := by
  have hbot : NeverBot 𝓔 := fun μ hμ => by
    have h := I.energy_ge μ
    rw [hμ] at h
    exact (not_le.2 (EReal.bot_lt_coe _)) h
  -- the real-valued step functional on `dom 𝓔`
  obtain ⟨Jr, hJr⟩ : ∃ Jr : M → ℝ, Jr = fun ν => dist μ₀ ν ^ 2 / (2 * τ) + (𝓔 ν).toReal :=
    ⟨_, rfl⟩
  have hJdom : ∀ ν ∈ dom 𝓔, mmFunctional 𝓔 τ μ₀ ν = ((Jr ν : ℝ) : EReal) := by
    intro ν hν
    unfold mmFunctional
    rw [← coe_toReal_of_mem_dom hbot hν, ← EReal.coe_add, hJr]
    congr 1
    ring
  have hJtop : ∀ ν : M, ν ∉ dom 𝓔 → mmFunctional 𝓔 τ μ₀ ν = ⊤ := by
    intro ν hν
    have h1 : 𝓔 ν = ⊤ := not_lt_top_iff.1 hν
    unfold mmFunctional
    rw [h1]
    exact EReal.top_add_coe _
  by_cases hne : (dom 𝓔).Nonempty
  swap
  · refine ⟨μ₀, fun W => ?_⟩
    rw [hJtop W (fun hW => hne ⟨W, hW⟩)]
    exact le_top
  obtain ⟨ν₁, hν₁⟩ := hne
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 + 2 * τ * e0 := ⟨_, rfl⟩
  rw [← hκdef] at hκ
  have hM0 := H.mass_nonneg μ₀
  -- coercivity
  have hcoer : ∀ ν ∈ dom 𝓔,
      (κ * H.mass ν - 2 * √(H.mass ν * H.mass μ₀) + H.mass μ₀) / (2 * τ) ≤ Jr ν := by
    intro ν hν
    have h1 := H.sqrt_mass_sub_sq_le ν μ₀
    rw [dist_comm] at h1
    have h2 := coe_le_toReal (I.energy_ge ν) hν
    rw [hJr, hκdef]
    exact hk_minimiser_coercive hτ (H.mass_nonneg ν) hM0 h1 h2
  have hlowJ : ∀ ν ∈ dom 𝓔, H.mass μ₀ * (1 - κ⁻¹) / (2 * τ) ≤ Jr ν := by
    intro ν hν
    refine le_trans ?_ (hcoer ν hν)
    exact div_le_div_of_nonneg_right (coercive_lower hκ (H.mass_nonneg ν) hM0)
      (by linarith)
  -- the infimum
  have hbdd : BddBelow (Jr '' dom 𝓔) :=
    ⟨H.mass μ₀ * (1 - κ⁻¹) / (2 * τ), fun y ⟨ν, hν, hy⟩ => hy ▸ hlowJ ν hν⟩
  have hne' : (Jr '' dom 𝓔).Nonempty := ⟨Jr ν₁, ν₁, hν₁, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = sInf (Jr '' dom 𝓔) := ⟨_, rfl⟩
  have hmle : ∀ ν ∈ dom 𝓔, m ≤ Jr ν := fun ν hν => by
    rw [hm]
    exact csInf_le hbdd ⟨ν, hν, rfl⟩
  have hex : ∀ j : ℕ, ∃ ν ∈ dom 𝓔, Jr ν < m + 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨ν, hν, hy⟩, hlt⟩ := exists_lt_of_csInf_lt hne'
      (by rw [← hm]; linarith : sInf (Jr '' dom 𝓔) < m + 1 / ((j : ℝ) + 1))
    exact ⟨ν, hν, hy ▸ hlt⟩
  choose μs hμsdom hμsJ using hex
  have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ1 : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- bounded mass
  have hmass : ∃ C : ℝ, ∀ j : ℕ, H.mass (μs j) ≤ C := by
    refine ⟨2 * (2 * τ * (m + 1)) / κ + 4 * H.mass μ₀ / κ ^ 2, fun j => ?_⟩
    refine hk_minimiser_mass_bound hκ (H.mass_nonneg _) hM0 ?_
    have h1 := hcoer (μs j) (hμsdom j)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * τ)] at h1
    have h2 : Jr (μs j) * (2 * τ) ≤ (m + 1) * (2 * τ) :=
      mul_le_mul_of_nonneg_right (by linarith [hμsJ j, hδ1 j]) (by linarith)
    linarith
  -- tightness
  have htight : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, ∀ᶠ j in atTop, I.far ρ (μs j) ≤ η := by
    intro η hη
    obtain ⟨K4, hK4⟩ : ∃ K4 : ℝ, K4 = max 1 (4 * (κ⁻¹) ^ 2) := ⟨_, rfl⟩
    have hK4pos : 0 < K4 := by
      rw [hK4]
      exact lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨ρ, hρ⟩ := ((I.far_tendsto μ₀).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < η / (2 * K4)))).exists
    refine ⟨ρ + Real.pi / 2, ?_⟩
    have hε := I.far_nonneg ρ μ₀
    have hK4ε : K4 * I.far ρ μ₀ < η / 2 := by
      have := mul_lt_mul_of_pos_left hρ hK4pos
      have e : K4 * (η / (2 * K4)) = η / 2 := by
        field_simp
      linarith
    have hall : ∀ j : ℕ, I.far (ρ + Real.pi / 2) (μs j) ≤ I.far ρ μ₀ ∨
        I.far (ρ + Real.pi / 2) (μs j)
          ≤ 4 * (κ⁻¹) ^ 2 * (I.far ρ μ₀ + τ * (κ⁻¹)⁻¹ * (1 / ((j : ℝ) + 1))) := by
      intro j
      rcases le_total (I.far (ρ + Real.pi / 2) (μs j)) (I.far ρ μ₀) with hle | hge
      · exact Or.inl hle
      · right
        have hcutE := I.cut_energy (ρ + Real.pi / 2) (μs j) (hμsdom j)
        have hfar := I.farcut μ₀ (μs j) ρ hge
        have hmin : dist μ₀ (μs j) ^ 2 / (2 * τ) + (𝓔 (μs j)).toReal
            ≤ dist μ₀ (I.cut (ρ + Real.pi / 2) (μs j)) ^ 2 / (2 * τ)
              + (𝓔 (I.cut (ρ + Real.pi / 2) (μs j))).toReal + 1 / ((j : ℝ) + 1) := by
          have h1 := hmle _ hcutE.1
          have h2 := hμsJ j
          rw [hJr] at h1 h2
          linarith
        rw [hκdef]
        exact hk_minimiser_far hτ (by rw [← hκdef]; exact hκ)
          (I.far_nonneg _ _) hε hfar (by linarith [hcutE.2]) hmin
    have hlim := far_limsup hε hδ hall (by positivity : (0 : ℝ) < η / 2)
    filter_upwards [hlim] with j hj
    rw [← hK4] at hj
    linarith
  -- compactness and lower semicontinuity
  obtain ⟨μ, ψ, hψ, hlim⟩ := I.compact μs hmass htight
  have hψtop : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hd : Tendsto (fun j => dist μ₀ (μs (ψ j)) ^ 2 / (2 * τ)) atTop
      (𝓝 (dist μ₀ μ ^ 2 / (2 * τ))) :=
    ((tendsto_const_nhds.dist hlim).pow 2).div_const _
  have hJlim : Tendsto (fun j => Jr (μs (ψ j))) atTop (𝓝 m) := by
    have h1 : Tendsto (fun j => m + 1 / (((ψ j : ℕ) : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
      (hδ.comp hψtop).const_add m
    rw [add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun j => hmle _ (hμsdom _)) (fun j => (hμsJ _).le)
  have hElim : Tendsto (fun j => (𝓔 (μs (ψ j))).toReal) atTop
      (𝓝 (m - dist μ₀ μ ^ 2 / (2 * τ))) := by
    have h1 := hJlim.sub hd
    refine h1.congr (fun j => ?_)
    rw [hJr]
    ring
  have hEμ : ∀ c : ℝ, m - dist μ₀ μ ^ 2 / (2 * τ) < c → 𝓔 μ ≤ (c : EReal) := by
    intro c hc
    refine le_coe_of_tendsto hbot I.lsc hlim ?_
    filter_upwards [hElim.eventually (gt_mem_nhds hc)] with j hj
    exact ⟨hμsdom _, hj.le⟩
  have hμdom : μ ∈ dom 𝓔 :=
    lt_of_le_of_lt (hEμ (m - dist μ₀ μ ^ 2 / (2 * τ) + 1) (by linarith)) (EReal.coe_lt_top _)
  have hEμ' : (𝓔 μ).toReal ≤ m - dist μ₀ μ ^ 2 / (2 * τ) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    exact toReal_le_of_le_coe hbot (hEμ c hc)
  have hJμ : Jr μ ≤ m := by
    rw [hJr]
    linarith
  refine ⟨μ, fun W => ?_⟩
  by_cases hW : W ∈ dom 𝓔
  · rw [hJdom μ hμdom, hJdom W hW, EReal.coe_le_coe_iff]
    exact hJμ.trans (hmle W hW)
  · rw [hJtop W hW]
    exact le_top

/-- **Theorem `hk:mm`, "every finite-energy initial value admits exact steps"**: relative to
`TightInterface`, an exact scheme (all indices) exists from every `μ₀ ∈ dom 𝓔`. -/
theorem hk_exists_scheme {M : Type*} [MetricSpace M] {H : HKSpace M} {𝓔 : M → EReal} {e0 : ℝ}
    (I : TightInterface H 𝓔 e0) {τ : ℝ} (hτ : 0 < τ) (hκ : 0 < 1 + 2 * τ * e0) {μ₀ : M}
    (hμ₀ : μ₀ ∈ dom 𝓔) : ∃ U : ℕ → M, U 0 = μ₀ ∧ IsMMScheme 𝓔 τ U :=
  ⟨schemeRec 𝓔 τ μ₀, rfl, hμ₀, fun _ => schemeRec_step (hk_minimiser I hτ hκ _)⟩

/-! ### Theorem `hk:mm` -/

/-- `∫_0^s e^{λ₀ r} dr = M_{-λ₀}(s)`. -/
theorem sigma_eq_expWeight (lam0 s : ℝ) :
    ∫ r in (0 : ℝ)..s, Real.exp (lam0 * r) = expWeight (-lam0) s := by
  unfold expWeight
  simp

/-- **The computation with `λ ≤ 2e₀` in the proof of Theorem `hk:mm`**: for `λ₀ ≤ 0`,
`λ₀ ≤ 2e₀` and `0 ≤ σ ≤ ∫_0^s e^{λ₀ r} dr`, `1 + 2σe₀ ≥ e^{λ₀ s} > 0`. -/
theorem sigma_scale_pos {lam0 e0 s σ : ℝ} (hlam0 : lam0 ≤ 0) (hle : lam0 ≤ 2 * e0)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ ∫ r in (0 : ℝ)..s, Real.exp (lam0 * r)) :
    Real.exp (lam0 * s) ≤ 1 + 2 * σ * e0 := by
  rw [sigma_eq_expWeight] at hσ
  have hid := exp_eq_one_sub_mul_expWeight (-lam0) s
  rw [neg_neg] at hid
  have h1 : lam0 * expWeight (-lam0) s ≤ lam0 * σ := mul_le_mul_of_nonpos_left hσ hlam0
  have h2 : lam0 * σ ≤ 2 * e0 * σ := mul_le_mul_of_nonneg_right hle hσ0
  linarith

section Envelope

variable {M : Type*} [MetricSpace M] (H : HKSpace M)

/-- **`𝓔_σ(μ) ≥ e₀ μ(Ω)/(1 + 2σe₀)`** (proof of Theorem `hk:mm`), from `𝓔 ≥ e₀ μ(Ω)`, the
lower mass bound of `prelim:eq-massbound` and minimisation over the mass. -/
theorem hk_moreauYosida_ge {𝓔 : M → EReal} {e0 σ : ℝ}
    (hE : ∀ ν : M, ((e0 * H.mass ν : ℝ) : EReal) ≤ 𝓔 ν) (hσ : 0 < σ)
    (hpos : 0 < 1 + 2 * σ * e0) (μ : M) :
    ((e0 * H.mass μ / (1 + 2 * σ * e0) : ℝ) : EReal) ≤ moreauYosida 𝓔 σ μ := by
  rw [moreauYosida_of_ne_zero 𝓔 hσ.ne']
  refine le_iInf fun ν => ?_
  unfold mmFunctional
  refine le_trans ?_ (add_le_add (hE ν) le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hx := Real.sq_sqrt (H.mass_nonneg μ)
  have hy := Real.sq_sqrt (H.mass_nonneg ν)
  have hd := H.sqrt_mass_sub_sq_le μ ν
  have h1 : (√(H.mass μ) - √(H.mass ν)) ^ 2 / (2 * σ) ≤ dist μ ν ^ 2 / (2 * σ) :=
    div_le_div_of_nonneg_right hd (by linarith)
  have h2 : e0 * √(H.mass μ) ^ 2
      ≤ (e0 * √(H.mass ν) ^ 2 + (√(H.mass μ) - √(H.mass ν)) ^ 2 / (2 * σ))
        * (1 + 2 * σ * e0) := by
    rw [← sub_nonneg]
    have e : (e0 * √(H.mass ν) ^ 2 + (√(H.mass μ) - √(H.mass ν)) ^ 2 / (2 * σ))
        * (1 + 2 * σ * e0) - e0 * √(H.mass μ) ^ 2
        = ((1 + 2 * σ * e0) * √(H.mass ν) - √(H.mass μ)) ^ 2 / (2 * σ) := by
      field_simp
      ring
    rw [e]
    positivity
  rw [hx, hy] at h2
  rw [div_le_iff₀ hpos]
  have h3 := mul_le_mul_of_nonneg_right h1 hpos.le
  nlinarith

/-- **`𝓔_σ(μ) ↑ 𝓔(μ)` as `σ ↓ 0`** (proof of Theorem `hk:mm`): Lemma `prelim:envelope` with
the quadratic lower bound `𝓔(ν) ≥ -2e₀⁻ μ(Ω) - 2e₀⁻ HK²(μ,ν)`. -/
theorem hk_envelope_tendsto {𝓔 : M → EReal} {e0 : ℝ} (hlsc : LowerSemicontinuous 𝓔)
    (hE : ∀ ν : M, ((e0 * H.mass ν : ℝ) : EReal) ≤ 𝓔 ν) (μ : M) :
    Tendsto (fun σ : ℝ => moreauYosida 𝓔 σ μ) (𝓝[>] (0 : ℝ)) (𝓝 (𝓔 μ)) := by
  have hem0 : 0 ≤ max (-e0) 0 := le_max_right _ _
  refine prelim_envelope_tendsto hlsc (a := 2 * max (-e0) 0 * H.mass μ)
    (b := 2 * max (-e0) 0) (by positivity) (fun ν => ?_)
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hE ν)
  have hd := H.sqrt_mass_sub_sq_le ν μ
  rw [dist_comm] at hd
  have h2 := (abs_le_of_sq_le_sq' hd dist_nonneg).2
  have hx := Real.sq_sqrt (H.mass_nonneg μ)
  have hy := Real.sq_sqrt (H.mass_nonneg ν)
  have h3 : H.mass ν ≤ 2 * H.mass μ + 2 * dist μ ν ^ 2 := by
    have h4 : √(H.mass ν) ≤ √(H.mass μ) + dist μ ν := by linarith
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    nlinarith [sq_nonneg (√(H.mass μ) - dist μ ν)]
  have hm := H.mass_nonneg ν
  have he : -max (-e0) 0 ≤ e0 := by linarith [le_max_left (-e0) 0]
  have h6 : -max (-e0) 0 * H.mass ν ≤ e0 * H.mass ν := mul_le_mul_of_nonneg_right he hm
  have h7 := mul_le_mul_of_nonneg_left h3 hem0
  linarith

end Envelope

/-- **From the estimate `prelim:eq-MSerror` to a rate.**  In a geodesic metric space, let
`λ₀ ≤ 0`, `φ : Y → (-∞, +∞]` lower semicontinuous and weakly geodesically `λ₀`-convex with an
`EVI_{λ₀}` flow `S` on
`closure (dom φ)`, and let `U` be an exact scheme with step `0 < τ < 1`, `-12λ₀τ ≤ 1`.  If
`φ(U⁰) - φ_σ(U⁰) ≤ B` for all `0 < σ ≤ ∫_0^{3√(T+1)} e^{λ₀ r} dr`, then, relative to
`MSErrorEstimate`,
`d(S_t U⁰, Ū_τ(t)) ≤ 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √B · τ^{1/4}` for `t ∈ [0,T]`. -/
theorem mm_rate_of_envelope_bound {Y : Type*} [MetricSpace Y] [GeodesicSpace Y]
    {φ : Y → EReal} {lam0 : ℝ} (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam0 : lam0 ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam0)
    {S : ℝ → Y → Y} (hS : IsEVIFlow φ lam0 (closure (dom φ)) S)
    (hMS : MSErrorEstimate φ lam0) {τ : ℝ} {U : ℕ → Y} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hsmall : -12 * lam0 * τ ≤ 1) (hU : IsMMScheme φ τ U) {T B : ℝ} (hT : 0 ≤ T)
    (henv : ∀ σ : ℝ, 0 < σ → σ ≤ ∫ r in (0 : ℝ)..3 * √(T + 1), Real.exp (lam0 * r) →
      (φ (U 0)).toReal - (moreauYosida φ σ (U 0)).toReal ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) T, dist (S t (U 0)) (piecewiseConstant τ U t)
      ≤ 10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * lam0 * (T + 1)) * √B
        * τ ^ (1 / 4 : ℝ) := by
  intro t ht
  have h := hMS hbot hlsc inferInstance hlam0 hw S hS τ U hτ hτ1 hsmall hU (U 0)
    (subset_closure hU.init_mem_dom) t ht.1
  rw [dist_self, mul_zero, zero_add] at h
  have hT1 : (0 : ℝ) ≤ T + 1 := by linarith
  have hC0 : 0 ≤ 10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * lam0 * (T + 1)) * √B
      * τ ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_nonneg hT1 (1 / 4 : ℝ)
    have h2 := Real.rpow_nonneg hτ.le (1 / 4 : ℝ)
    have h3 := Real.sqrt_nonneg B
    have h4 := (Real.exp_pos (-6 * lam0 * (T + 1))).le
    positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈t / τ⌉₊ := ⟨_, rfl⟩
  rw [← hn] at h
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero] at h
    rw [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h
    simp only [mul_zero, zero_mul] at h
    exact h.trans hC0
  have hntau : (n : ℝ) * τ ≤ T + 1 := by
    rw [hn]
    have := ceil_mul_le hτ hτ1.le ht.1
    linarith [ht.2]
  have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hP0 : 0 < τ * ((n : ℝ) * τ) := by positivity
  have hP1 : τ * ((n : ℝ) * τ) ≤ τ * (T + 1) := mul_le_mul_of_nonneg_left hntau hτ.le
  have hP2 : τ * ((n : ℝ) * τ) ≤ T + 1 := by nlinarith
  -- the three factors
  have f1 : (τ * ((n : ℝ) * τ)) ^ (1 / 4 : ℝ) ≤ τ ^ (1 / 4 : ℝ) * (T + 1) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hτ.le hT1]
    exact Real.rpow_le_rpow hP0.le hP1 (by norm_num)
  have f2 : Real.exp (-6 * lam0 * ((n : ℝ) * τ)) ≤ Real.exp (-6 * lam0 * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hntau (by linarith))
  have hc : Continuous fun r : ℝ => Real.exp (lam0 * r) := by fun_prop
  have hs0 : 0 < 3 * √(τ * ((n : ℝ) * τ)) := by
    have := Real.sqrt_pos.2 hP0
    positivity
  have hs1 : 3 * √(τ * ((n : ℝ) * τ)) ≤ 3 * √(T + 1) := by
    have := Real.sqrt_le_sqrt hP2
    linarith
  have hσpos : 0 < ∫ r in (0 : ℝ)..3 * √(τ * ((n : ℝ) * τ)), Real.exp (lam0 * r) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hc.intervalIntegrable _ _)
      (fun _ => Real.exp_pos _) hs0
  have hσle : ∫ r in (0 : ℝ)..3 * √(τ * ((n : ℝ) * τ)), Real.exp (lam0 * r)
      ≤ ∫ r in (0 : ℝ)..3 * √(T + 1), Real.exp (lam0 * r) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (0 : ℝ) (3 * √(τ * ((n : ℝ) * τ))))
      (hc.intervalIntegrable (μ := volume) (3 * √(τ * ((n : ℝ) * τ))) (3 * √(T + 1)))
    have h2 : 0 ≤ ∫ r in (3 * √(τ * ((n : ℝ) * τ)))..(3 * √(T + 1)), Real.exp (lam0 * r) :=
      intervalIntegral.integral_nonneg hs1 fun _ _ => (Real.exp_pos _).le
    linarith
  have f3 := Real.sqrt_le_sqrt (henv _ hσpos hσle)
  refine h.trans ?_
  have g1 : 10 * (τ * ((n : ℝ) * τ)) ^ (1 / 4 : ℝ)
      ≤ 10 * (τ ^ (1 / 4 : ℝ) * (T + 1) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left f1 (by norm_num)
  have g2 := mul_le_mul g1 f2 (Real.exp_pos _).le
    (by have := Real.rpow_nonneg hτ.le (1 / 4 : ℝ); have := Real.rpow_nonneg hT1 (1 / 4 : ℝ)
        positivity)
  have g3 := mul_le_mul g2 f3 (Real.sqrt_nonneg _)
    (by have := Real.rpow_nonneg hτ.le (1 / 4 : ℝ); have := Real.rpow_nonneg hT1 (1 / 4 : ℝ)
        have := (Real.exp_pos (-6 * lam0 * (T + 1))).le
        positivity)
  refine g3.trans (le_of_eq ?_)
  ring

/-- **Theorem `hk:mm`** (exact minimizing movements on `(𝓜(Ω), HK)`), relative to
`MSErrorEstimate`.  Let `𝓔 ≥ e₀ μ(Ω)` be lower semicontinuous (Lemma `prelim:lsc`) and
strongly geodesically `λ`-convex with `λ ≤ 2e₀`,
and let `S` be its `EVI_λ` flow on `closure (dom 𝓔)` (Theorem `hk:main`).  For every
`μ₀ ∈ dom 𝓔` and `T ≥ 0` there is a constant `C` such that every exact scheme `U` started at
`μ₀`, with step `0 < τ < 1`, `-12λ₀τ ≤ 1`, `λ₀ = min{λ,0}`, satisfies
`d(S_t μ₀, Ū_τ(t)) ≤ C τ^{1/4}` on `[0,T]`.  The constant is
`C = 10 (T+1)^{1/4} e^{-6λ₀(T+1)} √B`, `B = 𝓔(μ₀) + e₀⁻ μ₀(Ω) e^{-3λ₀√(T+1)}`. -/
theorem hk_mm {M : Type*} [MetricSpace M] [GeodesicSpace M] {H : HKSpace M} {𝓔 : M → EReal}
    {lam e0 : ℝ} (hE : ∀ ν : M, ((e0 * H.mass ν : ℝ) : EReal) ≤ 𝓔 ν)
    (hlsc : LowerSemicontinuous 𝓔)
    (hconv : StronglyGeodesicallyConvex 𝓔 lam) (hlam : lam ≤ 2 * e0) {S : ℝ → M → M}
    (hS : IsEVIFlow 𝓔 lam (closure (dom 𝓔)) S) (hMS : MSErrorEstimate 𝓔 (min lam 0)) {μ₀ : M}
    (hμ₀ : μ₀ ∈ dom 𝓔) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ (τ : ℝ) (U : ℕ → M), 0 < τ → τ < 1 → -12 * min lam 0 * τ ≤ 1 →
      IsMMScheme 𝓔 τ U → U 0 = μ₀ → ∀ t ∈ Icc (0 : ℝ) T,
        dist (S t μ₀) (piecewiseConstant τ U t) ≤ C * τ ^ (1 / 4 : ℝ) := by
  obtain ⟨lam0, hlam0def⟩ : ∃ lam0 : ℝ, lam0 = min lam 0 := ⟨_, rfl⟩
  rw [← hlam0def] at hMS ⊢
  have hlam0 : lam0 ≤ 0 := by
    rw [hlam0def]
    exact min_le_right _ _
  have hlam0' : lam0 ≤ lam := by
    rw [hlam0def]
    exact min_le_left _ _
  have hw : WeaklyGeodesicallyConvex 𝓔 lam0 :=
    (prelim_rem_convexity_i_strong_weak hconv).mono hlam0'
  have hS0 : IsEVIFlow 𝓔 lam0 (closure (dom 𝓔)) S := isEVIFlow_mono_lam hS hlam0'
  obtain ⟨cs, hcs⟩ : ∃ cs : ℝ, cs = Real.exp (lam0 * (3 * √(T + 1))) := ⟨_, rfl⟩
  have hcs0 : 0 < cs := by
    rw [hcs]
    exact Real.exp_pos _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (𝓔 μ₀).toReal + max (-e0) 0 * H.mass μ₀ / cs := ⟨_, rfl⟩
  refine ⟨10 * (T + 1) ^ (1 / 4 : ℝ) * Real.exp (-6 * lam0 * (T + 1)) * √B, ?_⟩
  intro τ U hτ hτ1 hsmall hU hU0 t ht
  have hbot : NeverBot 𝓔 := fun ν hν => by
    have h1 := hE ν
    rw [hν] at h1
    exact (not_le.2 (EReal.bot_lt_coe _)) h1
  have key := mm_rate_of_envelope_bound hbot hlsc hlam0 hw hS0 hMS hτ hτ1 hsmall hU hT (B := B)
    ?_ t ht
  · rw [hU0] at key
    exact key
  intro σ hσ hσle
  rw [hU0]
  have hpos : cs ≤ 1 + 2 * σ * e0 := by
    rw [hcs]
    exact sigma_scale_pos hlam0 (hlam0'.trans hlam) hσ.le hσle
  have hpos' : 0 < 1 + 2 * σ * e0 := lt_of_lt_of_le hcs0 hpos
  have h1 := hk_moreauYosida_ge H hE hσ hpos' μ₀
  have h2 : moreauYosida 𝓔 σ μ₀ ≤ 𝓔 μ₀ := moreauYosida_le 𝓔 σ μ₀
  have hne_top : moreauYosida 𝓔 σ μ₀ ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h2 hμ₀)
  have hne_bot : moreauYosida 𝓔 σ μ₀ ≠ ⊥ := fun hb => by
    rw [hb] at h1
    exact (not_le.2 (EReal.bot_lt_coe _)) h1
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at h1
  have hem0 : 0 ≤ max (-e0) 0 := le_max_right _ _
  have hm := H.mass_nonneg μ₀
  have h3 : -(max (-e0) 0 * H.mass μ₀ / cs) ≤ e0 * H.mass μ₀ / (1 + 2 * σ * e0) := by
    have he : -max (-e0) 0 ≤ e0 := by linarith [le_max_left (-e0) 0]
    have h4 : -(max (-e0) 0 * H.mass μ₀) / (1 + 2 * σ * e0) ≤ e0 * H.mass μ₀ / (1 + 2 * σ * e0) :=
      div_le_div_of_nonneg_right (by nlinarith) hpos'.le
    have h5 : max (-e0) 0 * H.mass μ₀ / (1 + 2 * σ * e0) ≤ max (-e0) 0 * H.mass μ₀ / cs :=
      div_le_div_of_nonneg_left (by positivity) hcs0 hpos
    rw [neg_div] at h4
    linarith
  rw [hB]
  linarith

end EVIPaper.Sec6
