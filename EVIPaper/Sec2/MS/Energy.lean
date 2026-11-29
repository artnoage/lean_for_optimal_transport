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

/-!
# Section 2.4: the energy along an EVI solution

Paper: `sec-prelim.tex`, Proposition `prelim:EVIprop`: "Solutions have non-increasing
energy, satisfy `φ(u(t)) ≤ φ(u₀)` if they start at `u₀`", the exponential estimate
`prelim:eq-expEVI` (for `0 < s < t` and for `s = 0`), and the implication from the integral
form `prelim:eq-intEVI` to the differential form `prelim:eq-EVI`.
Source: Muratori–Savaré, arXiv:1810.03939v1, Theorem 3.3 (integral characterisations; "the
map `t ↦ φ(u_t)` is nonincreasing (in particular it is right continuous)") and Theorem 3.5.

Throughout, `φ : X → EReal` is lower semicontinuous with `φ > -∞` (`NeverBot φ`), and `u` is
an `EVI_λ` solution in the integral form (Sec2 `IsEVISolution`).  Both hypotheses on `φ` are
needed: see the project's working notes (not part of this repository), chapter "Muratori–Savaré", for the two counterexamples.

## Results

* `IsEVISolutionOn.energy_antitone` : `φ(u b) ≤ φ(u a)` for `0 < a ≤ b`.
* `IsEVISolutionOn.continuousWithinAt_energy` : `t ↦ φ(u t)` is right continuous.
* `prelim_eq_expEVI` : the exponential estimate for `0 < s ≤ t`;
  `prelim_eq_expEVI_start` : the same for `s = 0`, for a solution starting at `x`.
* `IsEVISolutionOn.energy_le_of_startsAt` : the regularising estimate
  `φ(u t) ≤ φ(w) + e^{-λt} d²(x,w) / (2 M_λ(t))` (\cite[Thm. 3.5, a priori estimate `eq:2`]{MuS20} without the slope term).
* `IsEVISolutionOn.energy_le_initial` : `φ(u t) ≤ φ(x)` if the solution starts at `x ∈ dom φ`.
* `IsEVISolutionOn.isEVISolutionDini` : the differential form with the upper right Dini
  derivative holds at every `t > 0` (Theorem 3.3, `(EVI_λ') ⇒ (EVI_λ)`).

## Proof of the monotonicity of the energy

The source integrates the inequality with observer `u_s` twice, applies Gronwall's lemma to
`x(h) = ∫ d²(u_{s+h}, u_s) ds`, uses Lebesgue points of `s ↦ φ(u_s)` and a Sobolev embedding.
The proof here uses the contraction estimate instead (which is proved in
`Contraction.lean` without lower semicontinuity):

1. (`exists_delta_right`) by lower semicontinuity and the inequality with observer `u s`,
   the right averages `h⁻¹ ∫_s^{s+h} φ(u r) dr` converge to `φ(u s)`, and
   `d²(u(s+h), u s) = o(h)` as `h ↓ 0`, for each `s > 0`;
2. (`exists_delta_uniform`) the contraction estimate applied to `u` and `u(· + h)` makes the
   second statement uniform on `[s, T]`, whence
   `∫_t^{t+k} φ(u r) dr ≤ k φ(u t) + ε k²` for `t ∈ [s,T]` and small `k`;
3. (`window_antitone`) integrating over `t ∈ [x, x+h]` shows that
   `m(x) = ∫_x^{x+h} φ(u r) dr` satisfies the hypothesis of `antitoneOn_of_average_le`, so
   `m` is non-increasing;
4. `h ↓ 0` with step 1.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

/-- For `φ > -∞` and `x ∈ dom φ`, the value `φ x` is the real number `(φ x).toReal`. -/
theorem coe_toReal_of_mem_dom {Z : Type*} {φ : Z → EReal} (hbot : NeverBot φ) {x : Z}
    (hx : x ∈ dom φ) : (((φ x).toReal : ℝ) : EReal) = φ x :=
  EReal.coe_toReal (ne_of_lt hx) (hbot x)

variable {X : Type*} [PseudoMetricSpace X]

namespace IsEVISolutionOn

variable {φ : X → EReal} {lam : ℝ} {W : Set X} {u : ℝ → X}

/-- The primitive of the energy along a solution is continuous. -/
theorem continuousOn_primitive (hu : IsEVISolutionOn φ lam W u) {a T : ℝ} (ha : 0 < a)
    (haT : a ≤ T) :
    ContinuousOn (fun x => ∫ ρ in a..x, (φ (u ρ)).toReal) (Icc a T) := by
  have hi := hu.intervalIntegrable a T ha haT
  have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (f := fun ρ => (φ (u ρ)).toReal) (a := a) (b := T) (by
      rw [uIcc_of_le haT]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le haT).1 hi)
  rwa [uIcc_of_le haT] at h1

/-- Increments of the primitive of the energy. -/
theorem primitive_sub (hu : IsEVISolutionOn φ lam W u) {a x y : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hxy : x ≤ y) :
    (∫ ρ in a..y, (φ (u ρ)).toReal) - (∫ ρ in a..x, (φ (u ρ)).toReal)
      = ∫ ρ in x..y, (φ (u ρ)).toReal :=
  intervalIntegral.integral_interval_sub_left
    (hu.intervalIntegrable a y ha (hax.trans hxy)) (hu.intervalIntegrable a x ha hax)

/-- The integral inequality with the observer `u s` on `[s, s+h]`:
`∫_s^{s+h} φ(u r) dr ≤ h φ(u s) - ½d²(u(s+h), u s) - (λ/2) ∫_s^{s+h} d²(u r, u s) dr`. -/
theorem integral_energy_le (hu : IsEVISolution φ lam u) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    (∫ r in s..s + h, (φ (u r)).toReal)
      ≤ h * (φ (u s)).toReal - 1 / 2 * dist (u (s + h)) (u s) ^ 2
        - lam / 2 * ∫ r in s..s + h, dist (u r) (u s) ^ 2 := by
  have hsh : s < s + h := by linarith
  have e1 := hu.evi (u s) (hu.mem_dom s hs) s (s + h) hs hsh
  unfold EVIInequality at e1
  have hsub : uIcc s (s + h) ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hsh.le]
    exact fun x hx => lt_of_lt_of_le hs hx.1
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u s) ^ 2) (uIcc s (s + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) (u s) ^ 2) volume s (s + h) :=
    c1.intervalIntegrable.const_mul _
  rw [intervalIntegral.integral_add (hu.intervalIntegrable s (s + h) hs hsh.le) j1,
    intervalIntegral.integral_const_mul, dist_self] at e1
  have e0 : s + h - s = h := by ring
  have z : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [e0, z] at e1
  linarith

/-- Lower semicontinuity of the energy along the curve, in real form. -/
theorem eventually_energy_gt (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolutionOn φ lam W u) {s : ℝ} (hs : 0 < s) {c : ℝ}
    (hc : c < (φ (u s)).toReal) : ∀ᶠ r in 𝓝 s, c < (φ (u r)).toReal := by
  have hcont : ContinuousAt u s := hu.continuousOn.continuousAt (Ioi_mem_nhds hs)
  have h1 : ((c : ℝ) : EReal) < φ (u s) := by
    rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom s hs)]
    exact EReal.coe_lt_coe_iff.2 hc
  have h2 : ∀ᶠ x in 𝓝 (u s), ((c : ℝ) : EReal) < φ x := hlsc (u s) _ h1
  filter_upwards [hcont.tendsto.eventually h2, Ioi_mem_nhds hs] with r hr hr0
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom r hr0)] at hr
  exact EReal.coe_lt_coe_iff.1 hr

/-- **Right averages of the energy and the `o(√h)` estimate at a point.**  For `s > 0` and
`ε > 0` there is `δ > 0` such that for `0 < h < δ`:
`h (φ(u s) - ε) ≤ ∫_s^{s+h} φ(u r) dr ≤ h (φ(u s) + ε)` and `d²(u(s+h), u s) ≤ 3 ε h`. -/
theorem exists_delta_right (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      h * ((φ (u s)).toReal - ε) ≤ (∫ r in s..s + h, (φ (u r)).toReal) ∧
      (∫ r in s..s + h, (φ (u r)).toReal) ≤ h * ((φ (u s)).toReal + ε) ∧
      dist (u (s + h)) (u s) ^ 2 ≤ 3 * ε * h := by
  have hev := hu.eventually_energy_gt hbot hlsc hs (c := (φ (u s)).toReal - ε) (by linarith)
  obtain ⟨δ1, hδ1, H1⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ε', hε', hlamε⟩ : ∃ ε' : ℝ, 0 < ε' ∧ |lam| * ε' ≤ ε := by
    have hpos : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
    refine ⟨ε / (|lam| + 1), div_pos hε hpos, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [abs_nonneg lam]
  have hcont : ContinuousAt u s := hu.continuousOn.continuousAt (Ioi_mem_nhds hs)
  have hd : Tendsto (fun r => dist (u r) (u s) ^ 2) (𝓝 s) (𝓝 0) := by
    have h1 : Tendsto (fun r => dist (u r) (u s)) (𝓝 s) (𝓝 (dist (u s) (u s))) :=
      hcont.tendsto.dist tendsto_const_nhds
    have h2 := h1.pow 2
    rw [dist_self] at h2
    simpa using h2
  have hev2 : ∀ᶠ r in 𝓝 s, dist (u r) (u s) ^ 2 < ε' := hd.eventually (gt_mem_nhds hε')
  obtain ⟨δ2, hδ2, H2⟩ := Metric.eventually_nhds_iff.1 hev2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun h hh hhδ => ?_⟩
  have hsh : s ≤ s + h := by linarith
  have hhδ1 : h < δ1 := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hhδ2 : h < δ2 := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hint := hu.intervalIntegrable s (s + h) hs hsh
  have hsub : uIcc s (s + h) ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hsh]
    exact fun x hx => lt_of_lt_of_le hs hx.1
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u s) ^ 2) (uIcc s (s + h)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hnear : ∀ r ∈ Icc s (s + h), dist r s < min δ1 δ2 := by
    intro r hr
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  -- lower bound
  have low : h * ((φ (u s)).toReal - ε) ≤ ∫ r in s..s + h, (φ (u r)).toReal := by
    have h1 : ∫ _r in s..s + h, ((φ (u s)).toReal - ε) ≤ ∫ r in s..s + h, (φ (u r)).toReal :=
      intervalIntegral.integral_mono_on hsh intervalIntegrable_const hint
        (fun r hr => (H1 (lt_of_lt_of_le (hnear r hr) (min_le_left _ _))).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    exact h1
  -- the integral of the squared distance
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in s..s + h, dist (u r) (u s) ^ 2 := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact intervalIntegral.integral_nonneg hsh fun r _ => sq_nonneg _
  have hJle : J ≤ h * ε' := by
    have h1 : ∫ r in s..s + h, dist (u r) (u s) ^ 2 ≤ ∫ _r in s..s + h, ε' :=
      intervalIntegral.integral_mono_on hsh c1.intervalIntegrable intervalIntegrable_const
        (fun r hr => (H2 (lt_of_lt_of_le (hnear r hr) (min_le_right _ _))).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    rw [hJ]
    exact h1
  have e1 := hu.integral_energy_le hs hh
  rw [← hJ] at e1
  have hlamJ : -(lam / 2 * J) ≤ ε * h / 2 := by
    have h1 : -lam * J ≤ |lam| * J := mul_le_mul_of_nonneg_right (neg_le_abs lam) hJ0
    have h2 : |lam| * J ≤ |lam| * (h * ε') := mul_le_mul_of_nonneg_left hJle (abs_nonneg _)
    have h3 : |lam| * ε' * h ≤ ε * h := mul_le_mul_of_nonneg_right hlamε hh.le
    linarith
  have hd0 : 0 ≤ dist (u (s + h)) (u s) ^ 2 := sq_nonneg _
  have hεh : 0 < ε * h := mul_pos hε hh
  refine ⟨low, by linarith, by linarith⟩

/-- **The uniform estimate.**  For `0 < s`, `T` and `ε > 0` there is `δ > 0` such that
`∫_t^{t+k} φ(u r) dr ≤ k φ(u t) + ε k²` for all `t ∈ [s,T]` and `0 < k < δ`. -/
theorem exists_delta_uniform (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {s T : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc s T, ∀ k : ℝ, 0 < k → k < δ →
      (∫ r in t..t + k, (φ (u r)).toReal) ≤ k * (φ (u t)).toReal + ε * k ^ 2 := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.exp (|lam| * (T - s)) ^ 2 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]
    positivity
  obtain ⟨ε0, hε0, hε0C⟩ : ∃ ε0 : ℝ, 0 < ε0 ∧ |lam| / 2 * (C * (3 * ε0)) ≤ ε := by
    have hpos : 0 < 3 * C * (|lam| + 1) := by
      have := abs_nonneg lam
      positivity
    refine ⟨ε / (3 * C * (|lam| + 1)), div_pos hε hpos, ?_⟩
    have e : |lam| / 2 * (C * (3 * (ε / (3 * C * (|lam| + 1)))))
        = ε * (|lam| / (2 * (|lam| + 1))) := by
      field_simp
    rw [e]
    have h1 : |lam| / (2 * (|lam| + 1)) ≤ 1 := by
      rw [div_le_one (by linarith [abs_nonneg lam])]
      linarith [abs_nonneg lam]
    exact mul_le_of_le_one_right hε.le h1
  obtain ⟨δ, hδ, H⟩ := hu.exists_delta_right hbot hlsc hs hε0
  refine ⟨δ, hδ, fun t ht k hk hkδ => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hs ht.1
  have htk : t ≤ t + k := by linarith
  have hold : ∀ h : ℝ, 0 ≤ h → h < δ → dist (u (t + h)) (u t) ^ 2 ≤ C * (3 * ε0 * h) := by
    intro h hh0 hhδ
    rcases eq_or_lt_of_le hh0 with h0 | hpos
    · rw [← h0, add_zero, dist_self]
      norm_num
    · have hc : dist (u (t + h)) (u t)
          ≤ Real.exp (-lam * (t - s)) * dist (u (s + h)) (u s) :=
        evi_contraction (hu.shift hpos.le) hu hs ht.1
      have hexp : Real.exp (-lam * (t - s)) ≤ Real.exp (|lam| * (T - s)) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : -lam * (t - s) ≤ |lam| * (t - s) :=
          mul_le_mul_of_nonneg_right (neg_le_abs lam) (by linarith [ht.1])
        have h2 : |lam| * (t - s) ≤ |lam| * (T - s) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) (abs_nonneg _)
        linarith
      have h3 := (H h hpos hhδ).2.2
      calc dist (u (t + h)) (u t) ^ 2
          ≤ (Real.exp (-lam * (t - s)) * dist (u (s + h)) (u s)) ^ 2 :=
            pow_le_pow_left₀ dist_nonneg hc 2
        _ = Real.exp (-lam * (t - s)) ^ 2 * dist (u (s + h)) (u s) ^ 2 := mul_pow _ _ _
        _ ≤ C * (3 * ε0 * h) := by
            rw [hC]
            exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hexp 2) h3 (sq_nonneg _)
              (sq_nonneg _)
  have e1 := hu.integral_energy_le ht0 hk
  have hsub : uIcc t (t + k) ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le htk]
    exact fun x hx => lt_of_lt_of_le ht0 hx.1
  have c1 : ContinuousOn (fun ρ : ℝ => dist (u ρ) (u t) ^ 2) (uIcc t (t + k)) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in t..t + k, dist (u r) (u t) ^ 2 := ⟨_, rfl⟩
  have hJ0 : 0 ≤ J := by
    rw [hJ]
    exact intervalIntegral.integral_nonneg htk fun r _ => sq_nonneg _
  have hJle : J ≤ k * (C * (3 * ε0 * k)) := by
    have h1 : ∫ r in t..t + k, dist (u r) (u t) ^ 2 ≤ ∫ _r in t..t + k, C * (3 * ε0 * k) := by
      refine intervalIntegral.integral_mono_on htk c1.intervalIntegrable
        intervalIntegrable_const (fun r hr => ?_)
      have h2 := hold (r - t) (by linarith [hr.1]) (by linarith [hr.2])
      rw [add_sub_cancel] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hCpos.le)
      exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
    rw [hJ]
    exact h1
  rw [← hJ] at e1
  have h1 : -lam * J ≤ |lam| * J := mul_le_mul_of_nonneg_right (neg_le_abs lam) hJ0
  have h2 : |lam| * J ≤ |lam| * (k * (C * (3 * ε0 * k))) :=
    mul_le_mul_of_nonneg_left hJle (abs_nonneg _)
  have h3 : |lam| / 2 * (C * (3 * ε0)) * k ^ 2 ≤ ε * k ^ 2 :=
    mul_le_mul_of_nonneg_right hε0C (sq_nonneg _)
  have hd0 : 0 ≤ dist (u (t + k)) (u t) ^ 2 := sq_nonneg _
  nlinarith

/-- **The windowed integrals of the energy are non-increasing.**  For `0 < a ≤ b` and
`0 < h ≤ 1`, `∫_b^{b+h} φ(u r) dr ≤ ∫_a^{a+h} φ(u r) dr`. -/
theorem window_antitone (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {a b h : ℝ} (ha : 0 < a) (hab : a ≤ b) (hh : 0 < h)
    (hh1 : h ≤ 1) :
    (∫ r in b..b + h, (φ (u r)).toReal) ≤ ∫ r in a..a + h, (φ (u r)).toReal := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ∫ ρ in a..x, (φ (u ρ)).toReal := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = b + 3 := ⟨_, rfl⟩
  have haT : a ≤ T := by linarith
  have hFc : ContinuousOn F (Icc a T) := by
    rw [hF]
    exact hu.continuousOn_primitive ha haT
  have hFincr : ∀ x y : ℝ, a ≤ x → x ≤ y → F y - F x = ∫ ρ in x..y, (φ (u ρ)).toReal := by
    intro x y hx hxy
    rw [hF]
    exact hu.primitive_sub ha hx hxy
  have iF : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ T → IntervalIntegrable F volume c d := by
    intro c d hc hcd hd
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hFc.mono (Icc_subset_Icc hc hd)
  have hmc : ContinuousOn (fun x => F (x + h) - F x) (Icc a b) := by
    refine ContinuousOn.sub ?_ (hFc.mono (Icc_subset_Icc le_rfl (by linarith)))
    exact hFc.comp (by fun_prop : Continuous fun r : ℝ => r + h).continuousOn
      (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hanti : AntitoneOn (fun x => F (x + h) - F x) (Icc a b) := by
    refine antitoneOn_of_average_le hmc (fun ε hε => ?_)
    obtain ⟨δ, hδ, H⟩ := hu.exists_delta_uniform hbot hlsc (T := b + 1) ha hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun x hx k hk hkδ hxk => ?_⟩
    have hk1 : k < 1 := lt_of_lt_of_le hkδ (min_le_right _ _)
    have hkδ' : k < δ := lt_of_lt_of_le hkδ (min_le_left _ _)
    have hxh : x ≤ x + h := by linarith
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have hpt : ∀ t ∈ Icc x (x + h),
        F (t + k) - F t ≤ k * (φ (u t)).toReal + ε * k ^ 2 := by
      intro t ht
      rw [hFincr t (t + k) (by linarith [hx.1, ht.1]) (by linarith)]
      exact H t ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩ k hk hkδ'
    have iFk : IntervalIntegrable (fun t => F (t + k)) volume x (x + h) := by
      have h1 := (iF (x + k) (x + h + k) (by linarith [hx.1]) (by linarith)
        (by linarith [hx.2])).comp_add_right k
      simpa using h1
    have iFx : IntervalIntegrable (fun t => F t) volume x (x + h) :=
      iF x (x + h) hx.1 hxh (by linarith [hx.2])
    have iL : IntervalIntegrable (fun t => F (t + k) - F t) volume x (x + h) := iFk.sub iFx
    have ifx : IntervalIntegrable (fun t => (φ (u t)).toReal) volume x (x + h) :=
      hu.intervalIntegrable x (x + h) hx0 hxh
    have ifk : IntervalIntegrable (fun t => k * (φ (u t)).toReal) volume x (x + h) :=
      ifx.const_mul k
    have iR : IntervalIntegrable (fun t => k * (φ (u t)).toReal + ε * k ^ 2) volume x
        (x + h) := ifk.add intervalIntegrable_const
    have hint := intervalIntegral.integral_mono_on hxh iL iR hpt
    rw [intervalIntegral.integral_sub iFk iFx,
      intervalIntegral.integral_add ifk intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left] at hint
    have iFh : IntervalIntegrable (fun y => F (y + h)) volume x (x + k) := by
      have h1 := (iF (x + h) (x + k + h) (by linarith [hx.1]) (by linarith)
        (by linarith [hx.2])).comp_add_right h
      simpa using h1
    have iFxk : IntervalIntegrable (fun y => F y) volume x (x + k) :=
      iF x (x + k) hx.1 (by linarith) (by linarith [hx.2])
    show ∫ y in x..x + k, (F (y + h) - F y) ≤ k * (F (x + h) - F x) + ε * k ^ 2
    rw [intervalIntegral.integral_sub iFh iFxk]
    have s1 := integral_shift_sub (K := F) (a := x) (b := x + h) (h := k) hxh hk.le
      (iF x (x + h + k) hx.1 (by linarith) (by linarith [hx.2]))
    have s2 := integral_shift_sub (K := F) (a := x) (b := x + k) (h := h) (by linarith) hh.le
      (iF x (x + k + h) hx.1 (by linarith) (by linarith [hx.2]))
    have e3 : x + k + h = x + h + k := by ring
    rw [e3] at s2
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (iF x (x + h) hx.1 hxh (by linarith [hx.2]))
      (iF (x + h) (x + h + k) (by linarith [hx.1]) (by linarith) (by linarith [hx.2]))
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (iF x (x + k) hx.1 (by linarith) (by linarith [hx.2]))
      (iF (x + k) (x + h + k) (by linarith [hx.1]) (by linarith) (by linarith [hx.2]))
    have e4 := hFincr x (x + h) hx.1 hxh
    have h5 : h * (ε * k ^ 2) ≤ ε * k ^ 2 := mul_le_of_le_one_left (by positivity) hh1
    rw [e4]
    linarith
  have key := hanti (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have ea := hFincr a (a + h) le_rfl (by linarith)
  have eb := hFincr b (b + h) hab (by linarith)
  have key' : F (b + h) - F b ≤ F (a + h) - F a := key
  linarith

/-- **Proposition `prelim:EVIprop`, "solutions have non-increasing energy"**
(\cite[Thm. 3.3]{MuS20}): for `0 < a ≤ b`, `φ(u b) ≤ φ(u a)` (real form). -/
theorem energy_antitone (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (φ (u b)).toReal ≤ (φ (u a)).toReal := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δa, hδa, Ha⟩ := hu.exists_delta_right hbot hlsc ha (ε := η / 2) (by positivity)
  obtain ⟨δb, hδb, Hb⟩ := hu.exists_delta_right hbot hlsc (lt_of_lt_of_le ha hab)
    (ε := η / 2) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min 1 (min δa δb) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (lt_min hδa hδb)
  have hm1 : m ≤ 1 := by
    rw [hm]
    exact min_le_left _ _
  have hma : m ≤ δa := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m ≤ δb := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hh : 0 < m / 2 := by linarith
  have h1 := (Hb (m / 2) hh (by linarith)).1
  have h2 := (Ha (m / 2) hh (by linarith)).2.1
  have h3 := hu.window_antitone hbot hlsc ha hab hh (by linarith)
  have h4 : m / 2 * ((φ (u b)).toReal - η / 2) ≤ m / 2 * ((φ (u a)).toReal + η / 2) := by
    linarith
  have h5 := le_of_mul_le_mul_left h4 hh
  linarith

/-- Non-increasing energy, in `EReal`. -/
theorem energy_antitone' (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    φ (u b) ≤ φ (u a) := by
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom a ha),
    ← coe_toReal_of_mem_dom hbot (hu.mem_dom b (lt_of_lt_of_le ha hab))]
  exact EReal.coe_le_coe_iff.2 (hu.energy_antitone hbot hlsc ha hab)

/-- **The energy along a solution is right continuous** (\cite[Thm. 3.3]{MuS20}). -/
theorem continuousWithinAt_energy (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt (fun r => (φ (u r)).toReal) (Ioi t) t := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · exact nhdsWithin_le_nhds (hu.eventually_energy_gt hbot hlsc ht hc)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lt_of_le_of_lt (hu.energy_antitone hbot hlsc ht (le_of_lt hr)) hc

end IsEVISolutionOn

variable {φ : X → EReal} {lam : ℝ} {u : ℝ → X}

/-- **The exponential estimate `prelim:eq-expEVI`** of Proposition `prelim:EVIprop`
(\cite[Thm. 3.3, `(EVI_λ'')`]{MuS20}), for `0 < s ≤ t`. -/
theorem prelim_eq_expEVI (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {w : X} (hw : w ∈ dom φ) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) : ExpEVIInequality φ lam u w s t :=
  hu.expEVI (fun _ _ ha hab => hu.energy_antitone hbot hlsc ha hab) hw hs hst

/-- **The exponential estimate `prelim:eq-expEVI` for `s = 0`**, for a solution starting at
`x`:  `½d²(u t, w) ≤ ½e^{-λt} d²(x, w) + M_λ(t) [φ(w) - φ(u t)]`. -/
theorem prelim_eq_expEVI_start (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) {w : X} (hw : w ∈ dom φ) {t : ℝ}
    (ht : 0 < t) :
    1 / 2 * dist (u t) w ^ 2 ≤ 1 / 2 * Real.exp (-lam * t) * dist x w ^ 2
      + expWeight lam t * ((φ w).toReal - (φ (u t)).toReal) := by
  have hlim : Tendsto (fun s : ℝ => 1 / 2 * Real.exp (-lam * (t - s)) * dist (u s) w ^ 2
      + expWeight lam (t - s) * ((φ w).toReal - (φ (u t)).toReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / 2 * Real.exp (-lam * (t - 0)) * dist x w ^ 2
      + expWeight lam (t - 0) * ((φ w).toReal - (φ (u t)).toReal))) := by
    have h1 : Tendsto (fun s : ℝ => 1 / 2 * Real.exp (-lam * (t - s))) (𝓝[>] (0 : ℝ))
        (𝓝 (1 / 2 * Real.exp (-lam * (t - 0)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ =>
          1 / 2 * Real.exp (-lam * (t - s))) 0)
    have h2 : Tendsto (fun s : ℝ => dist (u s) w ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (dist x w ^ 2)) :=
      (hx.dist tendsto_const_nhds).pow 2
    have h3 : Tendsto (fun s : ℝ => expWeight lam (t - s)) (𝓝[>] (0 : ℝ))
        (𝓝 (expWeight lam (t - 0))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto ((continuous_expWeight lam).comp (by fun_prop)) 0)
    exact (h1.mul h2).add (h3.mul_const _)
  rw [sub_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact prelim_eq_expEVI hbot hlsc hu hw hs.1 hs.2.le

namespace IsEVISolutionOn

/-- **The regularising estimate** (\cite[Thm. 3.5, a priori estimate `eq:2`]{MuS20} without the slope term): for a
solution starting at `x` and an observer `w ∈ dom φ`,
`φ(u t) ≤ φ(w) + e^{-λt} d²(x, w) / (2 M_λ(t))`. -/
theorem energy_le_of_startsAt (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) {w : X} (hw : w ∈ dom φ) {t : ℝ}
    (ht : 0 < t) :
    (φ (u t)).toReal ≤ (φ w).toReal
      + Real.exp (-lam * t) * dist x w ^ 2 / (2 * expWeight lam t) := by
  have h := prelim_eq_expEVI_start hbot hlsc hu hx hw ht
  have hM : 0 < expWeight lam t := expWeight_pos lam ht
  have h0 : 0 ≤ 1 / 2 * dist (u t) w ^ 2 := by positivity
  have e : Real.exp (-lam * t) * dist x w ^ 2 / (2 * expWeight lam t) * expWeight lam t
      = 1 / 2 * Real.exp (-lam * t) * dist x w ^ 2 := by
    field_simp
  have h2 : (φ (u t)).toReal * expWeight lam t
      ≤ ((φ w).toReal + Real.exp (-lam * t) * dist x w ^ 2 / (2 * expWeight lam t))
        * expWeight lam t := by
    rw [add_mul, e]
    nlinarith
  exact le_of_mul_le_mul_right h2 hM

/-- **Proposition `prelim:EVIprop`, "`φ(u(t)) ≤ φ(u₀)` if the solution starts at `u₀`"**, for
`u₀ ∈ dom φ` (real form). -/
theorem energy_le_initial (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) (hxd : x ∈ dom φ) {t : ℝ}
    (ht : 0 < t) : (φ (u t)).toReal ≤ (φ x).toReal := by
  have h1 := hu.energy_le_of_startsAt hbot hlsc hx hxd ht
  rw [dist_self] at h1
  simpa using h1

/-- `φ(u(t)) ≤ φ(u₀)` in `EReal`. -/
theorem energy_le_initial' (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) (hxd : x ∈ dom φ) {t : ℝ}
    (ht : 0 < t) : φ (u t) ≤ φ x := by
  rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom t ht), ← coe_toReal_of_mem_dom hbot hxd]
  exact EReal.coe_le_coe_iff.2 (hu.energy_le_initial hbot hlsc hx hxd ht)

/-- **Proposition `prelim:EVIprop`, from the integral form to the differential form**
(\cite[Thm. 3.3, `(EVI_λ') ⇒ (EVI_λ)`]{MuS20}): a solution in the integral form
`prelim:eq-intEVI` satisfies `prelim:eq-EVI` with the upper right Dini derivative at every
`t > 0`. -/
theorem isEVISolutionDini (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ lam u) : IsEVISolutionDini φ lam u := by
  refine ⟨hu.mem_dom, hu.continuousOn, fun w hw t ht => ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      R = (φ w).toReal - (φ (u t)).toReal - lam / 2 * dist (u t) w ^ 2 := ⟨_, rfl⟩
  have key : upperRightDini (fun r : ℝ => dist (u r) w ^ 2) t ≤ ((2 * R : ℝ) : EReal) := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨m, hm1, hm2⟩ := exists_between hc
    lift m to ℝ using ⟨ne_top_of_lt hm2, (lt_of_le_of_lt bot_le hm1).ne'⟩
    have hm1' : 2 * R < m := EReal.coe_lt_coe_iff.1 hm1
    refine le_trans ?_ hm2.le
    unfold upperRightDini
    refine Filter.limsup_le_of_le (h := ?_)
    obtain ⟨ε, hε, hεm⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * R + ε * (2 + |lam|) = m := by
      have hpos : 0 < 2 + |lam| := by linarith [abs_nonneg lam]
      refine ⟨(m - 2 * R) / (2 + |lam|), div_pos (by linarith) hpos, ?_⟩
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    obtain ⟨δ1, hδ1, H1⟩ := hu.exists_delta_right hbot hlsc ht hε
    have hsubT : Icc t (t + 1) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le ht hx.1
    have hgc : ContinuousOn (fun r : ℝ => dist (u r) w ^ 2) (Icc t (t + 1)) :=
      (continuousOn_dist (hu.continuousOn.mono hsubT) continuousOn_const).pow 2
    obtain ⟨δ2, hδ2, H2⟩ := exists_delta_average hgc hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ1 (lt_min hδ2 one_pos))] with h hh
    have hh0 : 0 < h := hh.1
    have hhδ1 : h < δ1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hhδ2 : h < δ2 := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hh1 : h < 1 := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hth : t < t + h := by linarith
    have a1 := (H1 h hh0 hhδ1).1
    have a2 := abs_le.1 (H2 t ⟨le_rfl, by linarith⟩ h hh0 hhδ2 (by linarith))
    have e1 := hu.evi w hw t (t + h) ht hth
    unfold EVIInequality at e1
    have hsub : uIcc t (t + h) ⊆ Icc t (t + 1) := by
      rw [uIcc_of_le hth.le]
      exact Icc_subset_Icc le_rfl (by linarith)
    have j1 : IntervalIntegrable (fun ρ : ℝ => lam / 2 * dist (u ρ) w ^ 2) volume t (t + h) :=
      (hgc.mono hsub).intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_add (hu.intervalIntegrable t (t + h) ht hth.le) j1,
      intervalIntegral.integral_const_mul, add_sub_cancel_left] at e1
    obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ r in t..t + h, dist (u r) w ^ 2 := ⟨_, rfl⟩
    rw [← hJ] at e1 a2
    have h3 : |lam / 2 * (J - h * dist (u t) w ^ 2)| ≤ |lam| / 2 * (ε * h) := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 a2) (by positivity)
    have h4 := neg_abs_le (lam / 2 * (J - h * dist (u t) w ^ 2))
    have h5 : dist (u (t + h)) w ^ 2 - dist (u t) w ^ 2 ≤ h * m := by
      rw [← hεm, hR]
      nlinarith
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hh0]
    linarith
  have h1 : ((1 / 2 : ℝ) : EReal) * upperRightDini (fun r : ℝ => dist (u r) w ^ 2) t
      ≤ ((1 / 2 : ℝ) : EReal) * ((2 * R : ℝ) : EReal) :=
    mul_le_mul_of_nonneg_left key (EReal.coe_nonneg.2 (by norm_num))
  calc ((1 / 2 : ℝ) : EReal) * upperRightDini (fun r : ℝ => dist (u r) w ^ 2) t
        + ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal)
      ≤ ((1 / 2 : ℝ) : EReal) * ((2 * R : ℝ) : EReal)
        + ((lam / 2 * dist (u t) w ^ 2 : ℝ) : EReal) := add_le_add h1 le_rfl
    _ = (((φ w).toReal - (φ (u t)).toReal : ℝ) : EReal) := by
        rw [← EReal.coe_mul, ← EReal.coe_add, hR]
        congr 1
        ring

end IsEVISolutionOn

end EVIPaper.Sec2
