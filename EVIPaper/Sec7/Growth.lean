module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec3.Recession
public import EVIPaper.Sec6.Growth

/-!
# Section 7.1: energy comparison and the growth bound for one `SHK` step

Paper: `sec-shk-unbdd.tex`, Section `shk:ss-elem`: Lemma `shk:energy`, the inequality
`shk:eq-G`, Lemma `shk:growth`.

Nothing about optimal transport–growth pairs is proved.  As in `Sec6/Growth.lean`, the
competitor `ν_A^t` enters through real functions of `(A, t)`, and the three measure-level
facts of the proof are hypotheses.

## Lemma `shk:energy`

* `energy_superadd` — a convex `E` with `E(0) = 0` is superadditive on `[0,∞)`.
* `shk_energy_pointwise` — `E(b) - E(a) ≤ E'_∞ (b-a)⁺ - e₀ (b-a)⁻` (the integrand of the
  proof), for Sec2 `IsEnergyDensity`, `slopeZero`, `slopeInf`.
* `shk_eq_energy` — the integrated form on an abstract measure space, for two densities with
  respect to one reference measure (absolutely continuous parts only): if the positive and
  the negative variation both have mass `m`, the energies differ by at most `ω m`.

## The inequality `shk:eq-G`

* `half_sq_add_cos_mono` — `θ ↦ θ²/2 + cos θ` is nondecreasing on `[0,∞)`.
* `shk_eq_G` — `G(y) - G(x) ≤ -(y - x)` for `0 ≤ x ≤ y ≤ 1`, `G(z) = ½ arccos² z`;
  `shk_G_antitone`; `half_sq_eq_G` (`½ d² = G(cos d)` for `0 ≤ d ≤ π`).

## Lemma `shk:growth`

* `shk_step_short` — Step 1: from (G1), `θ₁² ≤ 2τω`, `cos θ₁ ≥ 1 - τω`,
  `cos θ₁ - 2τω ≥ 1 - 3τω > 0`, for an exact step in a metric space.
* `Gam`, `hasDerivAt_Gam`, `Gam_first_order` — the function `Γ(t)` of `shk:eq-Gamma`,
  `Γ(1) = I`, `Γ'(1) = J_A - I n`.
* `shk_eq_Gamma` — `shk:eq-Gamma` on a sphere over an `HKSpace`, from the transport–growth
  bound for `HK²(μ₀, μᵗ)` (hypothesis) and the formula `prelim:eq-normalise` (Sec2).
* `shk_growth_first_order` — Step 3 in real variables: `I n - J_A ≤ 2τω n`.
* `shk_growth` — the conclusion `q ≤ χ/(I - 2τω)` `μ₀`-a.e. on an abstract measure space;
  `shk_growth_bound` — `≤ (1 - 3τω)⁻¹`.
* `shk_G1`, `shk_G2_scalar` — Step 4: (G1) and (G2) for bounded `E'`, given the estimate
  `𝓔(νᵗ) - 𝓔(μ₁) ≤ ω (1-t²) n / M_t` of Lemma `shk:energy`.
-/

@[expose] public section

namespace EVIPaper.Sec7

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec6

/-! ### Lemma `shk:energy` -/

/-- A convex density with `E(0) = 0` is superadditive on `[0,∞)`. -/
theorem energy_superadd {E : ℝ → ℝ} (hE : IsEnergyDensity E) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : E x + E y ≤ E (x + y) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [hE.map_zero]
  rcases hy.eq_or_lt with rfl | hy'
  · simp [hE.map_zero]
  have hxy : 0 < x + y := by linarith
  have h1 := hE.quotient_mono hx' (by linarith : x ≤ x + y)
  have h2 := hE.quotient_mono hy' (by linarith : y ≤ x + y)
  rw [div_le_iff₀ hx'] at h1
  rw [div_le_iff₀ hy'] at h2
  have e : E (x + y) / (x + y) * x + E (x + y) / (x + y) * y = E (x + y) := by
    field_simp
  linarith

/-- **The pointwise inequality in the proof of Lemma `shk:energy`**: for `a, b ≥ 0`,
`E(b) - E(a) ≤ E'_∞ (b-a)⁺ - e₀ (b-a)⁻`, with real bounds `e₀ ≤ E'(0⁺)`, `E'_∞ ≤ L`. -/
theorem shk_energy_pointwise {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e0 L : ℝ}
    (he0 : (e0 : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal)) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : E b - E a ≤ L * max (b - a) 0 - e0 * max (a - b) 0 := by
  rcases le_total a b with hab | hba
  · have h1 := increment_le_slopeInf hE hL ha (sub_nonneg.2 hab)
    rw [add_sub_cancel] at h1
    rw [max_eq_left (sub_nonneg.2 hab), max_eq_right (by linarith)]
    linarith
  · have h1 := energy_superadd hE hb (sub_nonneg.2 hba)
    rw [add_sub_cancel] at h1
    have h2 := mul_le_of_le_slopeZero hE.map_zero he0 (sub_nonneg.2 hba)
    rw [max_eq_right (by linarith), max_eq_left (sub_nonneg.2 hba)]
    linarith

/-- **Lemma `shk:energy`, `shk:eq-energy`, for densities with respect to one reference
measure.**  If `ρ_ν, ρ_μ ≥ 0` and the positive and negative variations of `ρ_ν - ρ_μ` both
have mass `m`, then `∫ E(ρ_ν) - ∫ E(ρ_μ) ≤ (L - e₀) m`.  (Singular parts are not
represented.) -/
theorem shk_eq_energy {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℝ → ℝ}
    (hE : IsEnergyDensity E) {e0 L : ℝ} (he0 : (e0 : EReal) ≤ slopeZero E)
    (hL : slopeInf E ≤ (L : EReal)) {ρν ρμ : α → ℝ} (hν0 : ∀ x, 0 ≤ ρν x)
    (hμ0 : ∀ x, 0 ≤ ρμ x) (hν : Integrable ρν μ) (hμ : Integrable ρμ μ)
    (hEν : Integrable (fun x => E (ρν x)) μ) (hEμ : Integrable (fun x => E (ρμ x)) μ) {m : ℝ}
    (hpos : ∫ x, max (ρν x - ρμ x) 0 ∂μ = m) (hneg : ∫ x, max (ρμ x - ρν x) 0 ∂μ = m) :
    ∫ x, E (ρν x) ∂μ - ∫ x, E (ρμ x) ∂μ ≤ (L - e0) * m := by
  have hp : Integrable (fun x => max (ρν x - ρμ x) 0) μ := (hν.sub hμ).pos_part
  have hn : Integrable (fun x => max (ρμ x - ρν x) 0) μ := (hμ.sub hν).pos_part
  have h1 : ∫ x, (E (ρν x) - E (ρμ x)) ∂μ
      ≤ ∫ x, (L * max (ρν x - ρμ x) 0 - e0 * max (ρμ x - ρν x) 0) ∂μ :=
    integral_mono (hEν.sub hEμ) ((hp.const_mul L).sub (hn.const_mul e0))
      (fun x => shk_energy_pointwise hE he0 hL (hμ0 x) (hν0 x))
  rw [integral_sub hEν hEμ, integral_sub (hp.const_mul L) (hn.const_mul e0),
    integral_const_mul, integral_const_mul, hpos, hneg] at h1
  linarith

/-! ### The inequality `shk:eq-G` -/

/-- `θ ↦ θ²/2 + cos θ` is nondecreasing on `[0,∞)` (its derivative is `θ - sin θ ≥ 0`). -/
theorem half_sq_add_cos_mono {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    b ^ 2 / 2 + Real.cos b ≤ a ^ 2 / 2 + Real.cos a := by
  have hd : ∀ x : ℝ, HasDerivAt (fun θ : ℝ => θ ^ 2 / 2 + Real.cos θ)
      ((2 : ℕ) * x ^ (2 - 1) / 2 + -Real.sin x) x := fun x =>
    ((hasDerivAt_pow 2 x).div_const 2).add (Real.hasDerivAt_cos x)
  have hmono : MonotoneOn (fun θ : ℝ => θ ^ 2 / 2 + Real.cos θ) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h1 := Real.sin_le (le_of_lt hx)
    norm_num
    linarith
  exact hmono (mem_Ici.2 hb) (mem_Ici.2 (hb.trans hab)) hab

/-- **The inequality `shk:eq-G`**: with `G(z) = ½ arccos² z`,
`G(y) - G(x) ≤ -(y - x)` for `0 ≤ x ≤ y ≤ 1`. -/
theorem shk_eq_G {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    1 / 2 * Real.arccos y ^ 2 - 1 / 2 * Real.arccos x ^ 2 ≤ -(y - x) := by
  have h1 := half_sq_add_cos_mono (Real.arccos_nonneg y) (Real.arccos_le_arccos hxy)
  rw [Real.cos_arccos (by linarith) hy, Real.cos_arccos (by linarith) (hxy.trans hy)] at h1
  linarith

/-- `G` is non-increasing on `[0,1]`. -/
theorem shk_G_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    1 / 2 * Real.arccos y ^ 2 ≤ 1 / 2 * Real.arccos x ^ 2 := by
  have := shk_eq_G hx hxy hy
  linarith

/-- `½ d² = G(cos d)` for `0 ≤ d ≤ π` ("note that `½ SHK² = G(cos SHK)`"). -/
theorem half_sq_eq_G {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ Real.pi) :
    1 / 2 * d ^ 2 = 1 / 2 * Real.arccos (Real.cos d) ^ 2 := by
  rw [Real.arccos_cos hd0 hd]

/-! ### Lemma `shk:growth` -/

/-- **Lemma `shk:growth`, Step 1 ("the step is short")**, for an exact step in a metric
space: if `φ(μ₀) - φ(μ₁) ≤ ω` (hypothesis (G1)) then `θ₁² ≤ 2τω`,
`cos θ₁ ≥ 1 - τω` and `cos θ₁ - 2τω ≥ 1 - 3τω`, with `θ₁ = d(μ₀, μ₁)`. -/
theorem shk_step_short {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {τ ω : ℝ}
    {μ₀ μ₁ : X} (hstep : IsMMStep φ τ μ₀ μ₁) (hτ : 0 < τ) (hμ₀ : μ₀ ∈ dom φ)
    (hbot : φ μ₁ ≠ ⊥) (hG1 : (φ μ₀).toReal - (φ μ₁).toReal ≤ ω) :
    dist μ₀ μ₁ ^ 2 ≤ 2 * τ * ω ∧ 1 - τ * ω ≤ Real.cos (dist μ₀ μ₁) ∧
      1 - 3 * τ * ω ≤ Real.cos (dist μ₀ μ₁) - 2 * τ * ω := by
  have h1 := hstep.dist_sq_le hτ hμ₀ hbot
  have h2 : dist μ₀ μ₁ ^ 2 ≤ 2 * τ * ω :=
    h1.trans (mul_le_mul_of_nonneg_left hG1 (by linarith))
  have h3 := Real.one_sub_sq_div_two_le_cos (x := dist μ₀ μ₁)
  refine ⟨h2, by linarith, by linarith⟩

/-- **The function `Γ(t)` of `shk:eq-Gamma`**: `Γ(t) = (I - (1-t) J_A)/√M_t`,
`M_t = 1 - (1 - t²) n_A`. -/
noncomputable def Gam (I J n t : ℝ) : ℝ := (I - (1 - t) * J) / √(1 - (1 - t ^ 2) * n)

theorem Gam_one (I J n : ℝ) : Gam I J n 1 = I := by
  simp [Gam]

/-- **`Γ'(1) = J_A - I n_A`** (Step 3 of the proof of Lemma `shk:growth`). -/
theorem hasDerivAt_Gam (I J n : ℝ) : HasDerivAt (Gam I J n) (J - I * n) 1 := by
  have hN : HasDerivAt (fun t : ℝ => I - (1 - t) * J) J 1 := by
    have h := (((hasDerivAt_id' (1 : ℝ)).const_sub 1).mul_const J).const_sub I
    simpa using h
  have hM : HasDerivAt (fun t : ℝ => 1 - (1 - t ^ 2) * n) (2 * n) 1 := by
    have h := (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).mul_const n).const_sub 1
    simpa using h
  have hM1 : (fun t : ℝ => 1 - (1 - t ^ 2) * n) 1 ≠ 0 := by
    simp
  have hs := hM.sqrt hM1
  have hs1 : (fun t : ℝ => √(1 - (1 - t ^ 2) * n)) 1 ≠ 0 := by
    simp
  have hdiv := hN.div hs hs1
  have e : (J * √((fun t : ℝ => 1 - (1 - t ^ 2) * n) 1)
      - (I - (1 - 1) * J) * (2 * n / (2 * √((fun t : ℝ => 1 - (1 - t ^ 2) * n) 1))))
      / √((fun t : ℝ => 1 - (1 - t ^ 2) * n) 1) ^ 2 = J - I * n := by
    simp
  rw [e] at hdiv
  exact hdiv

/-- First-order expansion of `Γ` at `t = 1`: for every `ε > 0`, for `t < 1` close to `1`,
`Γ(t) - I ≥ (I n - J - ε)(1 - t)`. -/
theorem Gam_first_order (I J n : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), (I * n - J - ε) * (1 - t) ≤ Gam I J n t - I := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_Gam I J n)).mono_left
    (nhdsWithin_mono (1 : ℝ) (fun y (hy : y < 1) => ne_of_lt hy))
  have h2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), slope (Gam I J n) 1 t < J - I * n + ε :=
    h1.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h2, self_mem_nhdsWithin] with t ht hlt
  have hlt' : t < 1 := hlt
  rw [slope_def_field, Gam_one, div_lt_iff_of_neg (by linarith)] at ht
  linarith

/-- **`shk:eq-Gamma` on a sphere over an `HKSpace`**: if the reduced pair gives
`HK²(μ₀, μᵗ) ≤ 1 + M_t - 2 (I - (1-t) J_A)` (the transport–growth bound
`prelim:eq-tg-upper`, a hypothesis), `μᵗ` has mass `M_t > 0` and `νᵗ = μᵗ/M_t`, then
`cos SHK(μ₀, νᵗ) ≥ Γ(t)`, by `prelim:eq-normalise`. -/
theorem shk_eq_Gamma {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M}
    (S : H.Sphere P) (ν₀ νt : P) {μt : M} {I J n t : ℝ}
    (hM : H.mass μt = 1 - (1 - t ^ 2) * n) (hMpos : 0 < 1 - (1 - t ^ 2) * n)
    (htg : dist (S.toM ν₀) μt ^ 2 ≤ 1 + (1 - (1 - t ^ 2) * n) - 2 * (I - (1 - t) * J))
    (hν : S.toM νt = H.normalise μt) : Gam I J n t ≤ Real.cos (dist ν₀ νt) := by
  have hμ : 0 < H.mass μt := by
    rw [hM]
    exact hMpos
  rw [S.prelim_normalise ν₀ νt hμ hν, hM]
  unfold Gam
  have hs : 0 < √(1 - (1 - t ^ 2) * n) := Real.sqrt_pos.2 hMpos
  rw [div_le_div_iff₀ hs (by positivity)]
  nlinarith

/-- **Lemma `shk:growth`, Step 3 (first-order comparison), in real variables.**
`I = cos θ₁ ∈ [0,1]`, `n = n_A > 0`, `J = J_A`; `cs t = cos SHK(μ₀, ν_A^t)` and
`es t = 𝓔(ν_A^t) - 𝓔(μ₁)`.  From `shk:eq-Gamma` (`Γ(t) ≤ cs t ≤ 1`), minimality of `μ₁`
(`½θ₁² ≤ ½ SHK²(μ₀, ν_A^t) + τ es t`, written with `G = ½ arccos²`) and (G2):
`I n - J ≤ 2τω n`. -/
theorem shk_growth_first_order {I J n τ ω : ℝ} {cs es : ℝ → ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω)
    (hI0 : 0 ≤ I) (hn : 0 ≤ n)
    (hΓ : ∀ᶠ t in 𝓝[<] (1 : ℝ), Gam I J n t ≤ cs t ∧ cs t ≤ 1)
    (hmin : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      1 / 2 * Real.arccos I ^ 2 ≤ 1 / 2 * Real.arccos (cs t) ^ 2 + τ * es t)
    (hG2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ (2 * ω * n + ε) * (1 - t)) :
    I * n - J ≤ 2 * τ * ω * n := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨gap, hgap⟩ : ∃ gap : ℝ, gap = I * n - J - 2 * τ * ω * n := ⟨_, rfl⟩
  have hgap0 : 0 < gap := by
    rw [hgap]
    linarith
  have ev1 := Gam_first_order I J n (by positivity : (0 : ℝ) < gap / 4)
  have ev2 := hG2 (gap / (4 * τ)) (by positivity)
  obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hlt⟩ :=
    ((((ev1.and hΓ).and hmin).and ev2).and self_mem_nhdsWithin).exists
  have ht : t < 1 := hlt
  have h1t : 0 < 1 - t := by linarith
  have hτωn : 0 ≤ 2 * τ * ω * n := by positivity
  -- `Γ(t) > I`
  have hpos : 0 < (I * n - J - gap / 4) * (1 - t) := mul_pos (by linarith) h1t
  have hΓI : I ≤ Gam I J n t := by linarith
  -- `G(cs t) ≤ G(Γ t) ≤ G(I) - (Γ t - I)`
  have g1 := shk_G_antitone (hI0.trans hΓI) h2.1 h2.2
  have g2 := shk_eq_G hI0 hΓI (h2.1.trans h2.2)
  have h5 : Gam I J n t - I ≤ τ * es t := by linarith
  have h6 : τ * es t ≤ τ * ((2 * ω * n + gap / (4 * τ)) * (1 - t)) :=
    mul_le_mul_of_nonneg_left h4 hτ.le
  have e : τ * ((2 * ω * n + gap / (4 * τ)) * (1 - t))
      = (2 * τ * ω * n + gap / 4) * (1 - t) := by
    field_simp
  rw [e] at h6
  have h7 : (I * n - J - gap / 4) * (1 - t) ≤ (2 * τ * ω * n + gap / 4) * (1 - t) := by
    linarith
  have h8 := le_of_mul_le_mul_right h7 h1t
  linarith

/-- **Lemma `shk:growth`, first inequality of `shk:eq-growth`**, on an abstract measure
space `(α, μ₀)`: `q ≥ 0` the growth factor, `χ ≥ 0` the transport cosine, `I = cos θ₁`.  For
every measurable `A` with `n_A = ∫_A q² dμ₀ > 0`, `cs A t = cos SHK(μ₀, ν_A^t)` and
`es A t = 𝓔(ν_A^t) - 𝓔(μ₁)` satisfy `shk:eq-Gamma`, minimality, and (G2).  Then
`q ≤ χ/(I - 2τω)` `μ₀`-almost everywhere. -/
theorem shk_growth {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} {q χ : α → ℝ}
    {τ ω I : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω) (hI0 : 0 ≤ I) (hκ : 0 < I - 2 * τ * ω)
    (hq0 : ∀ x, 0 ≤ q x) (hχ0 : ∀ x, 0 ≤ χ x) (hq2 : Integrable (fun x => q x ^ 2) μ₀)
    (hqχ : Integrable (fun x => q x * χ x) μ₀) (cs es : Set α → ℝ → ℝ)
    (hΓ : ∀ A : Set α, MeasurableSet A → 0 < ∫ x in A, q x ^ 2 ∂μ₀ →
      ∀ᶠ t in 𝓝[<] (1 : ℝ),
        Gam I (∫ x in A, q x * χ x ∂μ₀) (∫ x in A, q x ^ 2 ∂μ₀) t ≤ cs A t ∧ cs A t ≤ 1)
    (hmin : ∀ A : Set α, MeasurableSet A → 0 < ∫ x in A, q x ^ 2 ∂μ₀ →
      ∀ᶠ t in 𝓝[<] (1 : ℝ),
        1 / 2 * Real.arccos I ^ 2 ≤ 1 / 2 * Real.arccos (cs A t) ^ 2 + τ * es A t)
    (hG2 : ∀ A : Set α, MeasurableSet A → 0 < ∫ x in A, q x ^ 2 ∂μ₀ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (1 : ℝ),
        es A t ≤ (2 * ω * ∫ x in A, q x ^ 2 ∂μ₀ + ε) * (1 - t)) :
    ∀ᵐ x ∂μ₀, q x ≤ (I - 2 * τ * ω)⁻¹ * χ x := by
  refine ae_le_of_forall_setIntegral hκ hq0 hχ0 hq2 hqχ (fun A hA _ => ?_)
  have hn0 : 0 ≤ ∫ x in A, q x ^ 2 ∂μ₀ := integral_nonneg fun x => sq_nonneg _
  have hJ0 : 0 ≤ ∫ x in A, q x * χ x ∂μ₀ :=
    integral_nonneg fun x => mul_nonneg (hq0 x) (hχ0 x)
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hJ0
  · have key := shk_growth_first_order hτ hω hI0 hn0 (hΓ A hA hpos) (hmin A hA hpos)
      (hG2 A hA hpos)
    linarith

/-- **Lemma `shk:growth`, second inequality of `shk:eq-growth`**: with `I ≥ 1 - τω` (Step 1)
and `χ ≤ 1`, `q ≤ χ/(I - 2τω)` implies `q ≤ (1 - 3τω)⁻¹`; and `q > 0` forces `χ > 0`. -/
theorem shk_growth_bound {q χ τ ω I : ℝ} (h3 : 3 * τ * ω < 1) (hI : 1 - τ * ω ≤ I)
    (hχ1 : χ ≤ 1) (hq : q ≤ (I - 2 * τ * ω)⁻¹ * χ) :
    q ≤ (1 - 3 * τ * ω)⁻¹ ∧ (0 < q → 0 < χ) := by
  have hκ : 0 < 1 - 3 * τ * ω := by linarith
  have hκ' : 0 < I - 2 * τ * ω := by linarith
  have hinv : (I - 2 * τ * ω)⁻¹ ≤ (1 - 3 * τ * ω)⁻¹ := inv_anti₀ hκ (by linarith)
  have hinv0 : 0 < (I - 2 * τ * ω)⁻¹ := inv_pos.2 hκ'
  refine ⟨?_, fun hq0 => transport_cos_pos hinv0 hq0 hq⟩
  have h1 : (I - 2 * τ * ω)⁻¹ * χ ≤ (I - 2 * τ * ω)⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left hχ1 hinv0.le
  linarith

/-- **Step 4, (G1) for bounded `E'`**: energies of probability measures lie in
`[e₀, E'_∞]`, so `𝓔(μ₀) - 𝓔(μ₁) ≤ ω = E'_∞ - e₀`. -/
theorem shk_G1 {e0 Einf E0 E1 : ℝ} (h0 : E0 ≤ Einf) (h1 : e0 ≤ E1) : E0 - E1 ≤ Einf - e0 := by
  linarith

/-- **(G2), real-variable form with a varying constant**: if
`es t ≤ ω_t (1-t²) n / M_t` for `t < 1` close to `1`, `M_t = 1 - (1-t²)n`, and `ω_t → ω` as
`t ↑ 1`, then for every `ε > 0`, `es t ≤ (2ωn + ε)(1 - t)` for `t < 1` close to `1`.  (The
case of a constant `ω_t` is `shk_G2_scalar`; the varying constant is used by Lemma
`sub:growth` of Section 8.) -/
theorem shk_G2_scalar_of_tendsto {ω n : ℝ} {es ωt : ℝ → ℝ} (hωt : Tendsto ωt (𝓝[<] 1) (𝓝 ω))
    (hes : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ ωt t * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ (2 * ω * n + ε) * (1 - t) := by
  have hden : Tendsto (fun t : ℝ => 1 - (1 - t ^ 2) * n) (𝓝[<] 1)
      (𝓝 (1 - (1 - (1 : ℝ) ^ 2) * n)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1)
  have h1t : Tendsto (fun t : ℝ => 1 + t) (𝓝[<] 1) (𝓝 (1 + 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 1)
  have hh : Tendsto (fun t : ℝ => ωt t * (1 + t) * n / (1 - (1 - t ^ 2) * n)) (𝓝[<] 1)
      (𝓝 (ω * (1 + 1) * n / (1 - (1 - (1 : ℝ) ^ 2) * n))) :=
    ((hωt.mul h1t).mul_const n).div hden (by norm_num)
  have e : ω * (1 + 1) * n / (1 - (1 - (1 : ℝ) ^ 2) * n) = 2 * ω * n := by
    have e0 : (1 : ℝ) - (1 - (1 : ℝ) ^ 2) * n = 1 := by ring
    rw [e0, div_one]
    ring
  rw [e] at hh
  have hev := (tendsto_order.1 hh).2 (2 * ω * n + ε) (by linarith)
  have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < 1 - (1 - t ^ 2) * n :=
    (tendsto_order.1 hden).1 0 (by norm_num)
  filter_upwards [hev, hes, self_mem_nhdsWithin, hpos] with t h1 h2 h3 h4
  have h3' : t < 1 := h3
  have hne := h4.ne'
  have e2 : ωt t * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n)
      = ωt t * (1 + t) * n / (1 - (1 - t ^ 2) * n) * (1 - t) := by
    field_simp
    ring
  rw [e2] at h2
  have h5 := mul_le_mul_of_nonneg_right h1.le (by linarith : (0 : ℝ) ≤ 1 - t)
  linarith

/-- **Step 4, (G2) for bounded `E'`**: if `𝓔(νᵗ) - 𝓔(μ₁) ≤ ω (1-t²) n / M_t` for `t < 1`
(Lemma `shk:energy`), then `limsup_{t↑1} (𝓔(νᵗ) - 𝓔(μ₁))/(1-t) ≤ 2ωn`, in the form: for
every `ε > 0`, `es t ≤ (2ωn + ε)(1 - t)` for `t < 1` close to `1`. -/
theorem shk_G2_scalar {ω n : ℝ} {es : ℝ → ℝ}
    (hes : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ ω * (1 - t ^ 2) * n / (1 - (1 - t ^ 2) * n)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] (1 : ℝ), es t ≤ (2 * ω * n + ε) * (1 - t) :=
  shk_G2_scalar_of_tendsto (ωt := fun _ => ω) tendsto_const_nhds hes hε

end EVIPaper.Sec7
