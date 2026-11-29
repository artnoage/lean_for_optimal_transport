module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy

/-!
# Section 2.4: EVI solutions starting at a point of finite slope

Source: Muratori–Savaré, arXiv:1810.03939v1, Theorem 3.5: "Regularizing effects" at `t = 0`
for `u₀ ∈ dom |∂φ|`, and "Asymptotic expansions as `t ↓ 0`", the estimate with the TeX label `eq:3`
(referred to below as "the expansion").  These are the inputs of the error estimate for regular data
(Theorem 5.5 of the source, Theorem `prelim:MS-error`(b) of the paper), which is proved in
`Sec2/MS/Regular.lean`.

`X` is a metric space, `φ : X → EReal` is lower semicontinuous with `φ > -∞`, `λ ≤ 0`, and `u`
is an `EVI_λ` solution (integral form) with `u(t) → u 0` as `t ↓ 0`, `u 0 ∈ dom φ` and
`|∂φ|(u 0) ≤ ς < ∞` (Sec2 `metricSlope`).

* `eventually_le_of_metricSlope_lt`: what a bound on the metric slope means:
  `φ(x) - φ(z) ≤ c d(x,z)` for `z` near `x`.
* `IsEVISolutionOn.dist_le_small_time`: `d(u h, u 0) ≤ (ς + ε) h` for small `h`
  (`δ₊(0) ≤ |∂φ|(u₀)` in the notation of the source).
* `IsEVISolutionOn.dist_le_of_slope`: `d(u t, u s) ≤ (t - s) e^{-λt} ς` for `0 ≤ s ≤ t`.
* `IsEVISolutionOn.energy_sub_le_of_slope`: for `s > 0`, `h₁ > 0` and `v ∈ dom φ`,
  `φ(u s) - φ(v) ≤ e^{-λ(s+h₁)} ς d(u s, v) - (λ/2) d²(u s, v)`
  (the global `λ`-slope of `φ` at `u s` is at most `e^{-λs} ς`).
* `IsEVISolutionOn.energy_drop_le`:
  `φ(u 0) - φ(u r) ≤ r ς² e^{-λr} - (λ/2) r² ς² e^{-2λr}`.
* `ms_expansion`: **the asymptotic expansion `eq:3`**, for `-λ t ≤ 1`:
  `½e^{2λt} d²(u t, v) - ½d²(u 0, v) ≤ E_{2λ}(t) (φ(v) - φ(u 0)) + (t²/2) ς²`,
  `E_{2λ}(t) = ∫_0^t e^{2λr} dr`.

## How the proofs differ from the source

The source obtains the expansion from the energy identity
`d/dt φ(u_t) = -|∂φ|²(u_t)` and the monotonicity of `t ↦ e^{λt} |∂φ|(u_t)`; these need the
metric derivative of the (locally Lipschitz) curve and the identification of the right metric
derivative with the slope, almost everywhere.  None of this is used here.  The energy drop
`φ(u 0) - φ(u r)` is estimated directly in two steps, `0 → h → r` with `h ↓ 0`: on `[0,h]` by
the definition of the slope at `u 0`, on `[h,r]` by the bound on the global slope at `u h`,
which follows from the integral inequality and the Lipschitz estimate.  The price is the
restriction `-λ t ≤ 1` in the expansion, which is satisfied where the expansion is used
(`t = τ`, `-12 λ τ ≤ 1`).
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- **What a bound on the metric slope means.**  If `|∂φ|(x) < c`, then
`φ(x) - φ(z) ≤ c d(x,z)` for all `z ∈ dom φ` near `x`. -/
theorem eventually_le_of_metricSlope_lt (hbot : NeverBot φ) {x : X} (hx : x ∈ dom φ) {c : ℝ}
    (hc : metricSlope φ x < (c : EReal)) :
    ∀ᶠ z in 𝓝 x, z ∈ dom φ → (φ x).toReal - (φ z).toReal ≤ c * dist x z := by
  rw [metricSlope_eq_of_mem_dom hx] at hc
  have hlim := (max_lt_iff.1 hc).2
  have hev := Filter.eventually_lt_of_limsup_lt hlim
  filter_upwards [eventually_nhdsWithin_iff.1 hev] with z hz hzdom
  by_cases hzx : z = x
  · rw [hzx, dist_self]
    simp
  · have h1 := hz hzx
    have hdpos : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    have e1 : φ x - φ z = (((φ x).toReal - (φ z).toReal : ℝ) : EReal) := by
      rw [EReal.coe_sub, EReal.coe_toReal (ne_of_lt hx) (hbot x),
        EReal.coe_toReal (ne_of_lt hzdom) (hbot _)]
    have h2 : (φ x - φ z) / ((dist x z : ℝ) : EReal) < (c : EReal) :=
      lt_of_le_of_lt (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 hdpos.le)
        (le_max_left _ _)) h1
    rw [e1, ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ hdpos] at h2
    exact h2.le

namespace IsEVISolutionOn

variable {W : Set X} {u : ℝ → X}

/-- A solution that starts at `u 0` is continuous on `[0,∞)`. -/
theorem continuousOn_Ici (hu : IsEVISolutionOn φ lam W u) (h0 : StartsAt u (u 0)) :
    ContinuousOn u (Ici (0 : ℝ)) := by
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with h | h
  · rw [← h]
    have h1 : ContinuousWithinAt u (Ioi (0 : ℝ)) 0 := h0
    exact continuousWithinAt_Ioi_iff_Ici.1 h1
  · exact (hu.continuousOn.continuousAt (Ioi_mem_nhds h)).continuousWithinAt

/-- **`δ₊(0) ≤ |∂φ|(u₀)`** (\cite[Thm. 3.5, regularizing effects at `t = 0`]{MuS20}): for a
solution starting at a point of slope at most `ς`, `d(u h, u 0) ≤ (ς + ε) h` for small `h`. -/
theorem dist_le_small_time (hbot : NeverBot φ) (hu : IsEVISolution φ lam u)
    (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ) {ς : ℝ}
    (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → dist (u h) (u 0) ≤ (ς + ε) * h := by
  have hς0 : 0 ≤ ς := EReal.coe_nonneg.1 ((metricSlope_nonneg φ _).trans hς)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ς + ε / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    linarith
  obtain ⟨ε2, hε2, hlamε2⟩ : ∃ ε2 : ℝ, 0 < ε2 ∧ |lam| / 2 * ε2 ≤ ε / 4 := by
    have hpos : 0 < 2 * (|lam| + 1) := by linarith [abs_nonneg lam]
    refine ⟨ε / (2 * (|lam| + 1)), div_pos hε hpos, ?_⟩
    have e : |lam| / 2 * (ε / (2 * (|lam| + 1))) = ε / 4 * (|lam| / (|lam| + 1)) := by
      field_simp
      ring
    rw [e]
    have h1 : |lam| / (|lam| + 1) ≤ 1 := by
      rw [div_le_one (by linarith [abs_nonneg lam])]
      linarith
    exact mul_le_of_le_one_right (by linarith) h1
  have hsl := eventually_le_of_metricSlope_lt hbot hu0 (c := ς + ε / 4)
    (lt_of_le_of_lt hς (EReal.coe_lt_coe_iff.2 (by linarith)))
  have h0t : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := h0
  have hev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), u r ∈ dom φ →
      (φ (u 0)).toReal - (φ (u r)).toReal ≤ (ς + ε / 4) * dist (u 0) (u r) := h0t.eventually hsl
  have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), dist (u r) (u 0) < ε2 := Metric.tendsto_nhds.1 h0t ε2 hε2
  obtain ⟨h₀, hh₀, Hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hev1.and hev2)
  have hh₀' : 0 < h₀ := hh₀
  have Hf : ∀ r : ℝ, 0 < r → r < h₀ →
      (φ (u 0)).toReal - (φ (u r)).toReal ≤ (ς + ε / 4) * dist (u r) (u 0) := by
    intro r hr hrh
    have h1 := (Hsub ⟨hr, hrh⟩).1 (hu.mem_dom r hr)
    rw [dist_comm] at h1
    exact h1
  have Hg : ∀ r : ℝ, 0 < r → r < h₀ → dist (u r) (u 0) ≤ ε2 :=
    fun r hr hrh => (Hsub ⟨hr, hrh⟩).2.le
  -- the basic inequality on `[s,h]`
  have key : ∀ b : ℝ → ℝ, Continuous b → ∀ s h : ℝ, 0 < s → s < h → h < h₀ →
      (∀ r ∈ Icc s h, dist (u r) (u 0) ≤ b r) →
      1 / 2 * dist (u h) (u 0) ^ 2 ≤ 1 / 2 * dist (u s) (u 0) ^ 2 + c * ∫ r in s..h, b r := by
    intro b hb s h hs hsh hhh hgb
    have e1 := hu.evi (u 0) hu0 s h hs hsh
    unfold EVIInequality at e1
    have hsub : uIcc s h ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le hsh.le]
      exact fun x hx => lt_of_lt_of_le hs hx.1
    have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u 0) ^ 2) (uIcc s h) :=
      (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
    have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) (u 0) ^ 2) volume s h :=
      c1.intervalIntegrable.const_mul _
    have ifu := hu.intervalIntegrable s h hs hsh.le
    rw [intervalIntegral.integral_add ifu j1, intervalIntegral.integral_const_mul] at e1
    have ib : IntervalIntegrable b volume s h := hb.intervalIntegrable _ _
    have hf : ∫ r in s..h, ((φ (u 0)).toReal - (ς + ε / 4) * b r)
        ≤ ∫ r in s..h, (φ (u r)).toReal := by
      refine intervalIntegral.integral_mono_on hsh.le
        (intervalIntegrable_const.sub (ib.const_mul _)) ifu (fun r hr => ?_)
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hrh : r < h₀ := lt_of_le_of_lt hr.2 hhh
      have h1 := Hf r hr0 hrh
      have h2 := mul_le_mul_of_nonneg_left (hgb r hr) (by linarith : (0 : ℝ) ≤ ς + ε / 4)
      linarith
    have hg2 : ∫ r in s..h, dist (u r) (u 0) ^ 2 ≤ ∫ r in s..h, ε2 * b r := by
      refine intervalIntegral.integral_mono_on hsh.le c1.intervalIntegrable (ib.const_mul _)
        (fun r hr => ?_)
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hrh : r < h₀ := lt_of_le_of_lt hr.2 hhh
      have h1 := Hg r hr0 hrh
      have h2 := hgb r hr
      have h3 : (0 : ℝ) ≤ dist (u r) (u 0) := dist_nonneg
      rw [sq]
      exact mul_le_mul h1 h2 h3 hε2.le
    have hb0 : 0 ≤ ∫ r in s..h, b r :=
      intervalIntegral.integral_nonneg hsh.le fun r hr => dist_nonneg.trans (hgb r hr)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (ib.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hf
    rw [intervalIntegral.integral_const_mul] at hg2
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in s..h, dist (u r) (u 0) ^ 2 := ⟨_, rfl⟩
    obtain ⟨Ib, hIb⟩ : ∃ Ib : ℝ, Ib = ∫ r in s..h, b r := ⟨_, rfl⟩
    rw [← hJ] at e1 hg2
    rw [← hIb] at hf hg2 hb0 ⊢
    have hJ0 : 0 ≤ J := by
      rw [hJ]
      exact intervalIntegral.integral_nonneg hsh.le fun r _ => sq_nonneg _
    have h1 : -lam * J ≤ |lam| * J := mul_le_mul_of_nonneg_right (neg_le_abs lam) hJ0
    have h2 : |lam| * J ≤ |lam| * (ε2 * Ib) := mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
    have h3 : |lam| / 2 * ε2 * Ib ≤ ε / 4 * Ib := mul_le_mul_of_nonneg_right hlamε2 hb0
    rw [hc]
    linarith
  have hgt : Tendsto (fun s : ℝ => dist (u s) (u 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := h0t.dist (tendsto_const_nhds (x := u 0))
    rwa [dist_self] at h1
  -- linear hypothesis
  have keyA : ∀ a : ℝ, 0 ≤ a → (∀ r : ℝ, 0 < r → r < h₀ → dist (u r) (u 0) ≤ a * r) →
      ∀ h : ℝ, 0 < h → h < h₀ → dist (u h) (u 0) ^ 2 ≤ c * a * h ^ 2 := by
    intro a ha Ha h hh hhh
    have hlim : Tendsto (fun s : ℝ => 1 / 2 * dist (u s) (u 0) ^ 2 + c * a * h ^ 2 / 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 * (0 : ℝ) ^ 2 + c * a * h ^ 2 / 2)) :=
      ((hgt.pow 2).const_mul (1 / 2)).add tendsto_const_nhds
    have h1 : 1 / 2 * dist (u h) (u 0) ^ 2 ≤ 1 / 2 * (0 : ℝ) ^ 2 + c * a * h ^ 2 / 2 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hh] with s hs
      have h2 := key (fun r => a * r) (by fun_prop) s h hs.1 hs.2 hhh
        (fun r hr => Ha r (lt_of_lt_of_le hs.1 hr.1) (lt_of_le_of_lt hr.2 hhh))
      have e : ∫ r in s..h, a * r = a * ((h ^ 2 - s ^ 2) / 2) := by
        rw [intervalIntegral.integral_const_mul, integral_id]
      rw [e] at h2
      have h3 : c * (a * ((h ^ 2 - s ^ 2) / 2)) ≤ c * a * h ^ 2 / 2 := by
        have h4 : 0 ≤ c * a * (s ^ 2 / 2) := by positivity
        linarith
      linarith
    linarith
  -- constant hypothesis
  have keyB : ∀ M : ℝ, 0 ≤ M → ∀ h : ℝ, 0 < h → h < h₀ →
      (∀ r : ℝ, 0 < r → r ≤ h → dist (u r) (u 0) ≤ M) →
      dist (u h) (u 0) ^ 2 ≤ 2 * c * M * h := by
    intro M hM h hh hhh HM
    have hlim : Tendsto (fun s : ℝ => 1 / 2 * dist (u s) (u 0) ^ 2 + c * M * h)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 * (0 : ℝ) ^ 2 + c * M * h)) :=
      ((hgt.pow 2).const_mul (1 / 2)).add tendsto_const_nhds
    have h1 : 1 / 2 * dist (u h) (u 0) ^ 2 ≤ 1 / 2 * (0 : ℝ) ^ 2 + c * M * h := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hh] with s hs
      have h2 := key (fun _ => M) continuous_const s h hs.1 hs.2 hhh
        (fun r hr => HM r (lt_of_lt_of_le hs.1 hr.1) hr.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have h3 : c * ((h - s) * M) ≤ c * M * h := by
        have h4 : 0 ≤ c * M * s := by
          have := hs.1.le
          positivity
        linarith
      linarith
    linarith
  -- the first linear bound
  have hcont : ContinuousOn (fun r : ℝ => dist (u r) (u 0)) (Ici (0 : ℝ)) :=
    continuousOn_dist (hu.continuousOn_Ici h0) continuousOn_const
  have hB : ∀ h : ℝ, 0 < h → h < h₀ → dist (u h) (u 0) ≤ 2 * c * h := by
    intro h hh hhh
    obtain ⟨rs, hrs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hh.le)
      (hcont.mono (fun r hr => mem_Ici.2 hr.1) : ContinuousOn (fun r : ℝ => dist (u r) (u 0))
        (Icc 0 h))
    have hmax' : ∀ r ∈ Icc (0 : ℝ) h, dist (u r) (u 0) ≤ dist (u rs) (u 0) :=
      fun r hr => isMaxOn_iff.1 hmax r hr
    have hM0 : (0 : ℝ) ≤ dist (u rs) (u 0) := dist_nonneg
    have hle := hmax' h ⟨hh.le, le_rfl⟩
    rcases eq_or_lt_of_le hrs.1 with h0' | hpos
    · rw [← h0', dist_self] at hle
      have : 0 ≤ 2 * c * h := by positivity
      linarith
    · have h1 := keyB (dist (u rs) (u 0)) hM0 rs hpos (lt_of_le_of_lt hrs.2 hhh)
        (fun r hr hrrs => hmax' r ⟨hr.le, hrrs.trans hrs.2⟩)
      have h2 : dist (u rs) (u 0) ≤ 2 * c * rs := by
        by_contra hcon
        have hlt : 2 * c * rs < dist (u rs) (u 0) := not_le.1 hcon
        have hMpos : 0 < dist (u rs) (u 0) := lt_of_le_of_lt (by positivity) hlt
        nlinarith
      have h3 : 2 * c * rs ≤ 2 * c * h := mul_le_mul_of_nonneg_left hrs.2 (by positivity)
      linarith
  -- iteration
  have hiter : ∀ k : ℕ, ∀ r : ℝ, 0 < r → r < h₀ →
      dist (u r) (u 0) ≤ (c + c * (1 / 2 : ℝ) ^ k) * r := by
    intro k
    induction k with
    | zero =>
      intro r hr hrh
      have h1 := hB r hr hrh
      have e : (c + c * (1 / 2 : ℝ) ^ 0) * r = 2 * c * r := by
        rw [pow_zero]
        ring
      rw [e]
      exact h1
    | succ k ih =>
      intro r hr hrh
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c + c * (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
      have ha0 : 0 ≤ a := by
        rw [ha]
        positivity
      rw [← ha] at ih
      have h1 := keyA a ha0 ih r hr hrh
      have e : c + c * (1 / 2 : ℝ) ^ (k + 1) = (c + a) / 2 := by
        rw [ha, pow_succ]
        ring
      rw [e]
      have h2 : dist (u r) (u 0) ^ 2 ≤ ((c + a) / 2 * r) ^ 2 := by
        have h3 : c * a ≤ ((c + a) / 2) ^ 2 := by nlinarith [sq_nonneg (c - a)]
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg r)
        rw [mul_pow]
        linarith
      exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hc0)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ hc0] at hk
  refine ⟨h₀, hh₀', fun h hh hhh => (hiter k h hh hhh).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  rw [hc] at hk ⊢
  linarith

/-- **Lipschitz estimate** (\cite[Thm. 3.5]{MuS20}): for `λ ≤ 0` and a solution starting at a
point of slope at most `ς`, `d(u t, u s) ≤ (t - s) e^{-λt} ς` for `0 ≤ s ≤ t`. -/
theorem dist_le_of_slope (hbot : NeverBot φ) (hlam : lam ≤ 0) (hu : IsEVISolution φ lam u)
    (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ) {ς : ℝ}
    (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (u t) (u s) ≤ (t - s) * Real.exp (-lam * t) * ς := by
  have hς0 : 0 ≤ ς := EReal.coe_nonneg.1 ((metricSlope_nonneg φ _).trans hς)
  rcases eq_or_lt_of_le hst with hEq | hlt
  · rw [hEq, dist_self, sub_self, zero_mul, zero_mul]
  have hE : 0 < Real.exp (-lam * t) := Real.exp_pos _
  have main : ∀ ε : ℝ, 0 < ε → dist (u t) (u s) ≤ (t - s) * Real.exp (-lam * t) * (ς + ε) := by
    intro ε hε
    obtain ⟨h₀, hh₀, H⟩ := hu.dist_le_small_time hbot h0 hu0 hς hε
    have hstep : ∀ r : ℝ, 0 ≤ r → ∀ h : ℝ, 0 < h → h < h₀ →
        dist (u (r + h)) (u r) ≤ Real.exp (-lam * r) * ((ς + ε) * h) := by
      intro r hr h hh hhh
      rcases eq_or_lt_of_le hr with hr0 | hrpos
      · rw [← hr0, zero_add, mul_zero, Real.exp_zero, one_mul]
        exact H h hh hhh
      · have h1 : dist (u (r + h)) (u r) ≤ Real.exp (-lam * r) * dist (u h) (u 0) :=
          evi_contraction_of_startsAt (hu.shift hh.le) hu (hu.startsAt_shift hh) h0 hrpos
        exact h1.trans (mul_le_mul_of_nonneg_left (H h hh hhh) (Real.exp_pos _).le)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (t - s) / h₀ < n := exists_nat_gt _
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hh₀.le) hn
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (t - s) / n := ⟨_, rfl⟩
    have hk0 : 0 < k := by
      rw [hk]
      exact div_pos (by linarith) hn0
    have hkh : k < h₀ := by
      rw [hk, div_lt_iff₀ hn0]
      rw [div_lt_iff₀ hh₀] at hn
      linarith
    have hnk : (n : ℝ) * k = t - s := by
      rw [hk]
      field_simp
    have hind : ∀ i : ℕ, i ≤ n →
        dist (u (s + i * k)) (u s) ≤ i * k * Real.exp (-lam * t) * (ς + ε) := by
      intro i
      induction i with
      | zero =>
        intro _
        simp
      | succ i ih =>
        intro hi
        have hi' : i ≤ n := Nat.le_of_succ_le hi
        have hilt : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have h1 := ih hi'
        have hsi : 0 ≤ s + i * k := by positivity
        have h2 := hstep (s + i * k) hsi k hk0 hkh
        have hle : s + i * k ≤ t := by
          have h3 : (i : ℝ) * k ≤ n * k := mul_le_mul_of_nonneg_right (by linarith) hk0.le
          linarith
        have hexp : Real.exp (-lam * (s + i * k)) ≤ Real.exp (-lam * t) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (by linarith))
        have h4 : Real.exp (-lam * (s + i * k)) * ((ς + ε) * k)
            ≤ Real.exp (-lam * t) * ((ς + ε) * k) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
        have e : s + ((i + 1 : ℕ) : ℝ) * k = s + i * k + k := by
          push_cast
          ring
        rw [e]
        have h5 := dist_triangle (u (s + i * k + k)) (u (s + i * k)) (u s)
        have e2 : ((i + 1 : ℕ) : ℝ) * k * Real.exp (-lam * t) * (ς + ε)
            = i * k * Real.exp (-lam * t) * (ς + ε) + Real.exp (-lam * t) * ((ς + ε) * k) := by
          push_cast
          ring
        rw [e2]
        linarith
    have h6 := hind n le_rfl
    have e3 : s + (n : ℝ) * k = t := by
      rw [hnk]
      ring
    rw [e3, hnk] at h6
    exact h6
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hCpos : 0 < (t - s) * Real.exp (-lam * t) := mul_pos (by linarith) hE
  have h1 := main (η / ((t - s) * Real.exp (-lam * t))) (div_pos hη hCpos)
  have e : (t - s) * Real.exp (-lam * t) * (ς + η / ((t - s) * Real.exp (-lam * t)))
      = (t - s) * Real.exp (-lam * t) * ς + η := by
    field_simp
  rw [e] at h1
  exact h1

/-- **The global slope along the solution.**  For `s > 0`, `h₁ > 0` and `v ∈ dom φ`,
`φ(u s) - φ(v) ≤ e^{-λ(s+h₁)} ς d(u s, v) - (λ/2) d²(u s, v)`. -/
theorem energy_sub_le_of_slope (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hu : IsEVISolution φ lam u) (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ)
    {ς : ℝ} (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {s h₁ : ℝ} (hs : 0 < s) (hh₁ : 0 < h₁)
    {v : X} (hv : v ∈ dom φ) :
    (φ (u s)).toReal - (φ v).toReal
      ≤ Real.exp (-lam * (s + h₁)) * ς * dist (u s) v - lam / 2 * dist (u s) v ^ 2 := by
  have hς0 : 0 ≤ ς := EReal.coe_nonneg.1 ((metricSlope_nonneg φ _).trans hς)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (1 + |lam| / 2) = η := by
    have hpos : 0 < 1 + |lam| / 2 := by positivity
    exact ⟨η / (1 + |lam| / 2), div_pos hη hpos, div_mul_cancel₀ η hpos.ne'⟩
  obtain ⟨δ1, hδ1, H1⟩ := hu.exists_delta_right hbot hlsc hs hε
  have hsubT : Icc s (s + 1) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hs hx.1
  have hgc : ContinuousOn (fun r : ℝ => dist (u r) v ^ 2) (Icc s (s + 1)) :=
    (continuousOn_dist (hu.continuousOn.mono hsubT) continuousOn_const).pow 2
  obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hgc hε
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min h₁ (min δ1 (min δ2 1)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min hh₁ (lt_min hδ1 (lt_min hδ2 one_pos))
  have hmh₁ : m ≤ h₁ := by
    rw [hm]
    exact min_le_left _ _
  have hmδ1 : m ≤ δ1 := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmδ2 : m ≤ δ2 := by
    rw [hm]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm1 : m ≤ 1 := by
    rw [hm]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h, hh, hhh₁, hhδ1, hhδ2, hh1⟩ :
      ∃ h : ℝ, 0 < h ∧ h < h₁ ∧ h < δ1 ∧ h < δ2 ∧ h < 1 :=
    ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hsh : s < s + h := by linarith
  have a1 := (H1 h hh hhδ1).1
  have a2 := abs_le.1 (H2 s ⟨le_rfl, by linarith⟩ h hh hhδ2 (by linarith))
  have e1 := hu.evi v hv s (s + h) hs hsh
  unfold EVIInequality at e1
  have hsubI : uIcc s (s + h) ⊆ Icc s (s + 1) := by
    rw [uIcc_of_le hsh.le]
    exact Icc_subset_Icc le_rfl (by linarith)
  have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) v ^ 2) volume s (s + h) :=
    (hgc.mono hsubI).intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_add (hu.intervalIntegrable s (s + h) hs hsh.le) j1,
    intervalIntegral.integral_const_mul, add_sub_cancel_left] at e1
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in s..s + h, dist (u r) v ^ 2 := ⟨_, rfl⟩
  rw [← hJ] at e1 a2
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist (u (s + h)) v := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = dist (u s) v := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = dist (u (s + h)) (u s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-lam * (s + h₁)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  rw [← ha, ← hb] at e1
  rw [← hb] at a2 ⊢
  rw [← hE]
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact dist_nonneg
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact dist_nonneg
  have hk0 : 0 ≤ k := by
    rw [hk]
    exact dist_nonneg
  have hkle : k ≤ h * (E * ς) := by
    have h1 := hu.dist_le_of_slope hbot hlam h0 hu0 hς hs.le hsh.le
    rw [add_sub_cancel_left, ← hk] at h1
    have hexp : Real.exp (-lam * (s + h)) ≤ E := by
      rw [hE]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 : h * Real.exp (-lam * (s + h)) * ς ≤ h * E * ς :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hh.le) hς0
    linarith
  have hbak : b ≤ a + k := by
    rw [hb, ha, hk, add_comm, dist_comm (u (s + h)) (u s)]
    exact dist_triangle _ _ _
  have hsq : b ^ 2 - 2 * b * k ≤ a ^ 2 := by
    by_cases hcase : k ≤ b
    · have h1 : (b - k) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg k]
    · have hlt : b < k := not_le.1 hcase
      have h1 : b ^ 2 - 2 * b * k ≤ 0 := by nlinarith
      nlinarith [sq_nonneg a]
  have h3 : |lam / 2 * (J - h * b ^ 2)| ≤ |lam| / 2 * (ε * h) := by
    rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 a2) (by positivity)
  have h4 := neg_abs_le (lam / 2 * (J - h * b ^ 2))
  have h5 : b * k ≤ b * (h * (E * ς)) := mul_le_mul_of_nonneg_left hkle hb0
  have h6 : h * ((φ (u s)).toReal - (φ v).toReal)
      ≤ h * (E * ς * b - lam / 2 * b ^ 2 + ε * (1 + |lam| / 2)) := by
    linarith
  have h7 := le_of_mul_le_mul_left h6 hh
  rw [hεη] at h7
  exact h7

/-- **The energy drop from the initial point.**  For `r > 0`,
`φ(u 0) - φ(u r) ≤ r ς² e^{-λr} - (λ/2) r² ς² e^{-2λr}`. -/
theorem energy_drop_le (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hu : IsEVISolution φ lam u) (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ) {ς : ℝ}
    (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {r : ℝ} (hr : 0 < r) :
    (φ (u 0)).toReal - (φ (u r)).toReal
      ≤ r * ς ^ 2 * Real.exp (-lam * r) - lam / 2 * r ^ 2 * ς ^ 2 * Real.exp (-2 * lam * r) := by
  have hς0 : 0 ≤ ς := EReal.coe_nonneg.1 ((metricSlope_nonneg φ _).trans hς)
  obtain ⟨Rhs, hRhs⟩ : ∃ Rhs : ℝ → ℝ, Rhs = fun h =>
      (ς + 1) * (h * Real.exp (-lam * h) * ς)
        + Real.exp (-lam * (h + h)) * ς * ((r - h) * Real.exp (-lam * r) * ς)
        - lam / 2 * ((r - h) * Real.exp (-lam * r) * ς) ^ 2 := ⟨_, rfl⟩
  have hRhsv : ∀ h : ℝ, Rhs h = (ς + 1) * (h * Real.exp (-lam * h) * ς)
        + Real.exp (-lam * (h + h)) * ς * ((r - h) * Real.exp (-lam * r) * ς)
        - lam / 2 * ((r - h) * Real.exp (-lam * r) * ς) ^ 2 := fun h => by rw [hRhs]
  have hcontR : Continuous Rhs := by
    rw [hRhs]
    fun_prop
  have hlim : Tendsto Rhs (𝓝[>] (0 : ℝ)) (𝓝 (Rhs 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (hcontR.tendsto 0)
  have e0 : Rhs 0
      = r * ς ^ 2 * Real.exp (-lam * r) - lam / 2 * r ^ 2 * ς ^ 2 * Real.exp (-2 * lam * r) := by
    have e1 : Real.exp (-2 * lam * r) = Real.exp (-lam * r) * Real.exp (-lam * r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hRhsv 0, e1]
    simp only [add_zero, mul_zero, Real.exp_zero, zero_mul, sub_zero]
    ring
  rw [← e0]
  refine ge_of_tendsto hlim ?_
  have hsl := eventually_le_of_metricSlope_lt hbot hu0 (c := ς + 1)
    (lt_of_le_of_lt hς (EReal.coe_lt_coe_iff.2 (by linarith)))
  have h0t : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := h0
  filter_upwards [h0t.eventually hsl, Ioo_mem_nhdsGT hr] with h hh1 hh2
  have hh0 : 0 < h := hh2.1
  have hhr : h < r := hh2.2
  rw [hRhsv h]
  -- from `0` to `h`
  have s1 := hh1 (hu.mem_dom h hh0)
  have d1 := hu.dist_le_of_slope hbot hlam h0 hu0 hς le_rfl hh0.le
  rw [sub_zero] at d1
  rw [dist_comm] at s1
  have s1' : (φ (u 0)).toReal - (φ (u h)).toReal ≤ (ς + 1) * (h * Real.exp (-lam * h) * ς) :=
    s1.trans (mul_le_mul_of_nonneg_left d1 (by linarith))
  -- from `h` to `r`
  have s2 := hu.energy_sub_le_of_slope hbot hlsc hlam h0 hu0 hς hh0 hh0 (hu.mem_dom r hr)
  have d2 := hu.dist_le_of_slope hbot hlam h0 hu0 hς hh0.le hhr.le
  rw [dist_comm] at d2
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = dist (u h) (u r) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (r - h) * Real.exp (-lam * r) * ς := ⟨_, rfl⟩
  rw [← hd] at s2 d2
  rw [← hD] at d2 ⊢
  have hd0 : 0 ≤ d := by
    rw [hd]
    exact dist_nonneg
  have hE : 0 ≤ Real.exp (-lam * (h + h)) * ς := mul_nonneg (Real.exp_pos _).le hς0
  have h3 : Real.exp (-lam * (h + h)) * ς * d ≤ Real.exp (-lam * (h + h)) * ς * D :=
    mul_le_mul_of_nonneg_left d2 hE
  have h4 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 d2 2
  have h5 : -lam / 2 * d ^ 2 ≤ -lam / 2 * D ^ 2 :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  linarith

end IsEVISolutionOn

variable {u : ℝ → X}

/-- `E_{2λ}(h) = ∫_0^h e^{2λr} dr` is `expWeight (-2λ) h`. -/
theorem expWeight_neg_two_mul (lam h : ℝ) :
    expWeight (-2 * lam) h = ∫ r in (0 : ℝ)..h, Real.exp (2 * lam * r) := by
  unfold expWeight
  refine intervalIntegral.integral_congr fun r _ => ?_
  show Real.exp (-(-2 * lam) * r) = Real.exp (2 * lam * r)
  congr 1
  ring

/-- **The asymptotic expansion** \cite[Thm. 3.5, label `eq:3`]{MuS20}.  Let `λ ≤ 0`, let `u` be an `EVI_λ`
solution starting at `u 0 ∈ dom φ` with `|∂φ|(u 0) ≤ ς`, let `v ∈ dom φ` and `0 < t`,
`-λ t ≤ 1`.  Then
`½e^{2λt} d²(u t, v) - ½d²(u 0, v) ≤ E_{2λ}(t) (φ(v) - φ(u 0)) + (t²/2) ς²`. -/
theorem ms_expansion (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    (hu : IsEVISolution φ lam u) (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ) {ς : ℝ}
    (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {v : X} (hv : v ∈ dom φ) {t : ℝ} (ht : 0 < t)
    (hlt : -lam * t ≤ 1) :
    1 / 2 * Real.exp (2 * lam * t) * dist (u t) v ^ 2 - 1 / 2 * dist (u 0) v ^ 2
      ≤ expWeight (-2 * lam) t * ((φ v).toReal - (φ (u 0)).toReal) + t ^ 2 / 2 * ς ^ 2 := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ, G = fun x => 1 / 2 * dist (u x) v ^ 2 := ⟨_, rfl⟩
  have hGv : ∀ x : ℝ, G x = 1 / 2 * dist (u x) v ^ 2 := fun x => by rw [hGdef]
  have hG0 : ∀ x : ℝ, 0 ≤ G x := fun x => by
    rw [hGv x]
    positivity
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (φ v).toReal - (φ (u 0)).toReal := ⟨_, rfl⟩
  have hW : ∀ a b : ℝ, ∫ r in a..b, Real.exp (2 * lam * r)
      = expWeight (-2 * lam) b - expWeight (-2 * lam) a := by
    intro a b
    rw [expWeight_neg_two_mul, expWeight_neg_two_mul]
    have hc : Continuous fun r : ℝ => Real.exp (2 * lam * r) := by fun_prop
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 b)
      (hc.intervalIntegrable 0 a)).symm
  -- the estimate on `[s,t]`
  have main : ∀ s : ℝ, 0 < s → s < t →
      Real.exp (2 * lam * t) * G t ≤ Real.exp (2 * lam * s) * G s
        + Δ * (expWeight (-2 * lam) t - expWeight (-2 * lam) s) + ς ^ 2 * (t ^ 2 / 2) := by
    intro s hs hst
    have hsub : Icc s t ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hs hx.1
    have hgc : ContinuousOn (fun x : ℝ => dist (u x) v ^ 2) (Icc s t) :=
      (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
    have hGc : ContinuousOn G (Icc s t) := by
      rw [hGdef]
      exact continuousOn_const.mul hgc
    have hk : IntervalIntegrable (fun x : ℝ => (φ v).toReal - (φ (u x)).toReal) volume s t :=
      intervalIntegrable_const.sub (hu.intervalIntegrable s t hs hst.le)
    have hkrc : ∀ x ∈ Ico s t, ContinuousWithinAt
        (fun x : ℝ => (φ v).toReal - (φ (u x)).toReal) (Ioi x) x :=
      fun x hx => continuousWithinAt_const.sub
        (hu.continuousWithinAt_energy hbot hlsc (lt_of_lt_of_le hs hx.1))
    have hu' : IsEVISolutionOn φ lam (dom φ) u := hu
    have H : ∀ a b : ℝ, s ≤ a → a < b → b ≤ t →
        G b - G a ≤ ∫ r in a..b, ((φ v).toReal - (φ (u r)).toReal - lam * G r) := by
      intro a b ha hab hb
      have ha0 : 0 < a := lt_of_lt_of_le hs ha
      have key := hu.evi v hv a b ha0 hab
      unfold EVIInequality at key
      have e1 : (fun r : ℝ => (φ v).toReal - (φ (u r)).toReal - lam * G r)
          = fun r : ℝ => (φ v).toReal - ((φ (u r)).toReal + lam / 2 * dist (u r) v ^ 2) := by
        funext r
        rw [hGv r]
        ring
      rw [e1, intervalIntegral.integral_sub intervalIntegrable_const
        (hu'.intervalIntegrable_integrand lam v ha0 hab.le), intervalIntegral.integral_const,
        smul_eq_mul, hGv b, hGv a]
      linarith
    have key := exp_mul_sub_le_integral (c := lam) (c' := 2 * lam) hst.le hGc hk hkrc H
    -- pointwise bound of the integrand
    have hGi : IntervalIntegrable G volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hst.le]
      exact hGc
    have hi1 : IntervalIntegrable
        (fun r : ℝ => Real.exp (2 * lam * r) * ((φ v).toReal - (φ (u r)).toReal
          + (2 * lam - lam) * G r)) volume s t :=
      (hk.add (hGi.const_mul _)).continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have hi2 : IntervalIntegrable (fun r : ℝ => Δ * Real.exp (2 * lam * r)) volume s t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi3 : IntervalIntegrable (fun r : ℝ => ς ^ 2 * r) volume s t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hpt : ∀ r ∈ Icc s t,
        Real.exp (2 * lam * r) * ((φ v).toReal - (φ (u r)).toReal + (2 * lam - lam) * G r)
          ≤ Δ * Real.exp (2 * lam * r) + ς ^ 2 * r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs hr.1
      have hdrop := hu.energy_drop_le hbot hlsc hlam h0 hu0 hς hr0
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp (lam * r) := ⟨_, rfl⟩
      have ha0 : 0 < a := by
        rw [ha]
        exact Real.exp_pos _
      have h2a : Real.exp (2 * lam * r) = a * a := by
        rw [ha, ← Real.exp_add]
        congr 1
        ring
      have p1 : a * a * Real.exp (-lam * r) = a := by
        rw [ha, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have p2 : a * a * Real.exp (-2 * lam * r) = 1 := by
        rw [ha, ← Real.exp_add, ← Real.exp_add]
        have : lam * r + lam * r + -2 * lam * r = 0 := by ring
        rw [this, Real.exp_zero]
      have hale : a ≤ 1 + lam * r / 2 := by
        rw [ha]
        have hlr : lam * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hr0.le
        have hlr1 : -1 ≤ lam * r := by
          have : -lam * r ≤ -lam * t := mul_le_mul_of_nonneg_left hr.2 (by linarith)
          linarith
        exact exp_le_one_add_half hlr1 hlr
      rw [h2a]
      have hGr := hG0 r
      have hq : 0 ≤ a * a := by positivity
      -- `a² (φ v - φ(u r)) ≤ a² Δ + a² (drop)`
      have h1 : a * a * ((φ v).toReal - (φ (u r)).toReal)
          ≤ a * a * (Δ + (r * ς ^ 2 * Real.exp (-lam * r)
            - lam / 2 * r ^ 2 * ς ^ 2 * Real.exp (-2 * lam * r))) := by
        refine mul_le_mul_of_nonneg_left ?_ hq
        rw [hΔ]
        linarith
      have h2 : a * a * (r * ς ^ 2 * Real.exp (-lam * r)
            - lam / 2 * r ^ 2 * ς ^ 2 * Real.exp (-2 * lam * r))
          = r * ς ^ 2 * a - lam / 2 * r ^ 2 * ς ^ 2 := by
        linear_combination (r * ς ^ 2) * p1 - (lam / 2 * r ^ 2 * ς ^ 2) * p2
      have h3 : r * ς ^ 2 * a ≤ r * ς ^ 2 * (1 + lam * r / 2) :=
        mul_le_mul_of_nonneg_left hale (by positivity)
      have h4 : a * a * ((2 * lam - lam) * G r) ≤ 0 := by
        have : (2 * lam - lam) * G r ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hGr
        exact mul_nonpos_of_nonneg_of_nonpos hq this
      nlinarith
    have hmono := intervalIntegral.integral_mono_on hst.le hi1 (hi2.add hi3) hpt
    rw [intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, hW s t] at hmono
    have h5 : ς ^ 2 * ((t ^ 2 - s ^ 2) / 2) ≤ ς ^ 2 * (t ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) (sq_nonneg _)
    linarith
  -- `s ↓ 0`
  have h0t : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := h0
  have hlim : Tendsto (fun s : ℝ => Real.exp (2 * lam * s) * G s
      + Δ * (expWeight (-2 * lam) t - expWeight (-2 * lam) s) + ς ^ 2 * (t ^ 2 / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (2 * lam * 0) * G 0
      + Δ * (expWeight (-2 * lam) t - expWeight (-2 * lam) 0) + ς ^ 2 * (t ^ 2 / 2))) := by
    have h1 : Tendsto (fun s : ℝ => Real.exp (2 * lam * s)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (2 * lam * 0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun s : ℝ => Real.exp (2 * lam * s)).tendsto 0)
    have h2 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := by
      rw [hGdef]
      exact ((h0t.dist tendsto_const_nhds).pow 2).const_mul (1 / 2)
    have h3 : Tendsto (fun s : ℝ => expWeight (-2 * lam) s) (𝓝[>] (0 : ℝ))
        (𝓝 (expWeight (-2 * lam) 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_expWeight (-2 * lam)).tendsto 0)
    exact ((h1.mul h2).add ((tendsto_const_nhds.sub h3).const_mul Δ)).add tendsto_const_nhds
  have fin := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact main s hs.1 hs.2)
  rw [mul_zero, Real.exp_zero, one_mul, expWeight_zero, sub_zero, hGv t, hGv 0] at fin
  rw [← hΔ]
  linarith

end EVIPaper.Sec2
