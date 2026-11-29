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
public import EVIPaper.Sec2.MS.Slope

/-!
# Section 2.4: the error estimate for regular data

Paper: `sec-prelim.tex`, Theorem `prelim:MS-error`(b) (label `prelim:MS-regular`), estimate
`prelim:eq-MSslope` under the two inequalities `prelim:eq-MSreg`.
Source: Muratori–Savaré, arXiv:1810.03939v1, Lemma 5.4 (`le:local-estimate`, local error
estimate) and Theorem 5.5 (`lem:Error-est-approx`, uniform error estimate for regular data),
with the parameters `η = 0`, `ε = 0` there (no Ekeland relaxation), so that `β = -λ` and
`γ = -3λ`.

* `ms_local_estimate` (**Lemma 5.4**): for an `EVI_λ` solution `u` (`λ ≤ 0`) starting at a
  point of slope at most `ς`, a step `τ > 0` with `-12 λ τ ≤ 1`, and a point `V ∈ dom φ` with
  `τ ς_V² ≤ d²(u 0, V)/τ` and `(1 + λτ/2) d²(u 0, V)/τ ≤ φ(u 0) - φ(V)`,
  `e^{2λτ} d²(V, u τ) ≤ τ² (ς² - (1 + 3λτ) ς_V²)`.
* `prelim_MS_regular` (**Theorem 5.5**, Theorem `prelim:MS-error`(b)): let `S` be an `EVI_λ`
  flow in `D`, `λ ≤ 0`, `τ > 0`, `-12 λ τ ≤ 1`, and let `(Uⁿ)` be a sequence in `D` of points
  of finite slope with `prelim:eq-MSreg`.  Then for `u₀ ∈ D`, `t ≥ 0`,
  `d(S_t u₀, Ū_τ(t)) ≤ e^{-λt} d(u₀, U⁰) + (√(τ t_τ) + t_τ - t) e^{-3λ t_τ} |∂φ|(U⁰)`,
  `t_τ = ⌈t/τ⌉ τ`.

The proofs follow the source ("Lady Windermere's fan"): the local estimate is the
asymptotic expansion `ms_expansion` with the observer `V`, combined with the two
inequalities; the global estimate adds the local errors, transported by the
`λ`-contraction of the flow, with the weights `(1 + 3λτ)^{n/2}`, and uses the
Cauchy–Schwarz inequality and a telescoping sum.  Neither geodesics nor convexity are used,
and the sequence need not be a minimizing movement.  The hypothesis
`D ⊆ closure (dom φ)` of the source is not used.
-/

@[expose] public section

namespace EVIPaper.Sec2

open Set Filter Topology MeasureTheory

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- **\cite[Lemma 5.4]{MuS20}** (local error estimate, `η = ε = 0`, `β = -λ`). -/
theorem ms_local_estimate (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    {u : ℝ → X} (hu : IsEVISolution φ lam u) (h0 : StartsAt u (u 0)) (hu0 : u 0 ∈ dom φ)
    {ς : ℝ} (hς : metricSlope φ (u 0) ≤ (ς : EReal)) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {V : X} (hV : V ∈ dom φ) {ςV : ℝ}
    (h1 : τ * ςV ^ 2 ≤ dist (u 0) V ^ 2 / τ)
    (h2 : (1 + lam * τ / 2) * (dist (u 0) V ^ 2 / τ)
      ≤ (φ (u 0)).toReal - (φ V).toReal) :
    Real.exp (2 * lam * τ) * dist V (u τ) ^ 2
      ≤ τ ^ 2 * (ς ^ 2 - (1 + 3 * lam * τ) * ςV ^ 2) := by
  have hx : -1 / 12 ≤ lam * τ := by linarith
  have hx0 : lam * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hτ.le
  have hexp := ms_expansion hbot hlsc hlam hu h0 hu0 hς hV hτ (by linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = expWeight (-2 * lam) τ := ⟨_, rfl⟩
  have hElow : τ * (1 + lam * τ) ≤ E := by
    rw [hE, expWeight_neg_two_mul]
    have h3 : ∫ r in (0 : ℝ)..τ, (1 - (-2 * lam) * r)
        ≤ ∫ r in (0 : ℝ)..τ, Real.exp (2 * lam * r) := by
      refine intervalIntegral.integral_mono_on hτ.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun r _ => ?_)
      have := Real.add_one_le_exp (2 * lam * r)
      linarith
    rw [integral_affine] at h3
    have e : (1 : ℝ) * (τ - 0) - (-2 * lam) * ((τ ^ 2 - 0 ^ 2) / 2) = τ * (1 + lam * τ) := by
      ring
    rw [e] at h3
    exact h3
  rw [← hE] at hexp
  obtain ⟨d2, hd2⟩ : ∃ d2 : ℝ, d2 = dist (u 0) V ^ 2 := ⟨_, rfl⟩
  rw [← hd2] at h1 h2 hexp
  have hd20 : 0 ≤ d2 := by
    rw [hd2]
    exact sq_nonneg _
  have h1' : τ ^ 2 * ςV ^ 2 ≤ d2 := by
    have h3 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_div_cancel₀ _ hτ.ne'] at h3
    linarith
  have h2' : (1 + lam * τ / 2) * d2 ≤ τ * ((φ (u 0)).toReal - (φ V).toReal) := by
    have h3 := mul_le_mul_of_nonneg_left h2 hτ.le
    have e : τ * ((1 + lam * τ / 2) * (d2 / τ)) = (1 + lam * τ / 2) * d2 := by
      field_simp
    rw [e] at h3
    exact h3
  have hpos : 0 ≤ (φ (u 0)).toReal - (φ V).toReal := by
    have h3 : 0 ≤ (1 + lam * τ / 2) * d2 := mul_nonneg (by linarith) hd20
    have h4 : τ * 0 ≤ τ * ((φ (u 0)).toReal - (φ V).toReal) := by linarith
    exact le_of_mul_le_mul_left h4 hτ
  have h3 : (1 + lam * τ) * ((1 + lam * τ / 2) * d2)
      ≤ E * ((φ (u 0)).toReal - (φ V).toReal) := by
    calc (1 + lam * τ) * ((1 + lam * τ / 2) * d2)
        ≤ (1 + lam * τ) * (τ * ((φ (u 0)).toReal - (φ V).toReal)) :=
          mul_le_mul_of_nonneg_left h2' (by linarith)
      _ = τ * (1 + lam * τ) * ((φ (u 0)).toReal - (φ V).toReal) := by ring
      _ ≤ E * ((φ (u 0)).toReal - (φ V).toReal) := mul_le_mul_of_nonneg_right hElow hpos
  have h4 : (1 + 3 * lam * τ) * d2 ≤ 2 * ((1 + lam * τ) * ((1 + lam * τ / 2) * d2)) - d2 := by
    have h5 : 0 ≤ (lam * τ) ^ 2 * d2 := mul_nonneg (sq_nonneg _) hd20
    nlinarith
  have h5 : (1 + 3 * lam * τ) * (τ ^ 2 * ςV ^ 2) ≤ (1 + 3 * lam * τ) * d2 :=
    mul_le_mul_of_nonneg_left h1' (by linarith)
  rw [dist_comm V (u τ)]
  linarith

/-- **Theorem `prelim:MS-error`(b)** (label `prelim:MS-regular`; \cite[Thm. 5.5]{MuS20} with
`η = ε = 0`): the error estimate `prelim:eq-MSslope` for a sequence of points of finite slope
satisfying `prelim:eq-MSreg`. -/
theorem prelim_MS_regular (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    {D : Set X} {S : ℝ → X → X} (hS : IsEVIFlow φ lam D S) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : -12 * lam * τ ≤ 1) {U : ℕ → X} (hUD : ∀ n, U n ∈ D) (hUdom : ∀ n, U n ∈ dom φ)
    (hUfin : ∀ n, metricSlope φ (U n) < ⊤)
    (h1 : ∀ n, τ * (metricSlope φ (U (n + 1))).toReal ^ 2 ≤ dist (U n) (U (n + 1)) ^ 2 / τ)
    (h2 : ∀ n, (1 + lam * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ)
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal)
    {u₀ : X} (hu₀ : u₀ ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t u₀) (piecewiseConstant τ U t)
      ≤ Real.exp (-lam * t) * dist u₀ (U 0)
        + (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t))
          * Real.exp (-3 * lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * (metricSlope φ (U 0)).toReal := by
  obtain ⟨ς, hςdef⟩ : ∃ ς : ℕ → ℝ, ς = fun n => (metricSlope φ (U n)).toReal := ⟨_, rfl⟩
  have hςv : ∀ n, ς n = (metricSlope φ (U n)).toReal := fun n => by rw [hςdef]
  have hς0 : ∀ n, 0 ≤ ς n := fun n => by
    rw [hςv n]
    exact EReal.toReal_nonneg (metricSlope_nonneg φ _)
  have hςle : ∀ n, metricSlope φ (U n) ≤ ((ς n : ℝ) : EReal) := fun n => by
    rw [hςv n, EReal.coe_toReal (hUfin n).ne
      (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ _)).ne']
  have hx : -1 / 12 ≤ lam * τ := by linarith
  have hx0 : lam * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hτ.le
  -- the flow
  have hmap0 : ∀ x ∈ D, S 0 x = x := hS.map_zero
  have hflow : ∀ x ∈ D, ∀ y ∈ D, ∀ r : ℝ, 0 ≤ r →
      dist (S r x) (S r y) ≤ Real.exp (-lam * r) * dist x y := by
    intro x hx' y hy r hr
    exact evi_flow_contraction hS hx' hy hr
  have hlip : ∀ h : ℝ, 0 ≤ h → dist (S h (U 0)) (U 0) ≤ h * Real.exp (-lam * h) * ς 0 := by
    intro h hh
    have e0 : S 0 (U 0) = U 0 := hmap0 _ (hUD 0)
    have hst : StartsAt (fun r => S r (U 0)) (S 0 (U 0)) := by
      rw [e0]
      exact hS.startsAt _ (hUD 0)
    have hdom : S 0 (U 0) ∈ dom φ := by
      rw [e0]
      exact hUdom 0
    have hsl : metricSlope φ (S 0 (U 0)) ≤ ((ς 0 : ℝ) : EReal) := by
      rw [e0]
      exact hςle 0
    have h3 := IsEVISolutionOn.dist_le_of_slope hbot hlam (hS.solution _ (hUD 0)) hst hdom hsl
      le_rfl hh
    rw [sub_zero] at h3
    have h4 : dist (S h (U 0)) (S 0 (U 0)) ≤ h * Real.exp (-lam * h) * ς 0 := h3
    rw [e0] at h4
    exact h4
  -- constants
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + 3 * lam * τ := ⟨_, rfl⟩
  have hq34 : 3 / 4 ≤ q := by
    rw [hq]
    linarith
  have hq1 : q ≤ 1 := by
    rw [hq]
    linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Real.sqrt q := ⟨_, rfl⟩
  have hp2 : p ^ 2 = q := by
    rw [hp]
    exact Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := by
    rw [hp]
    exact Real.sqrt_pos.2 (by linarith)
  have hqexp : q ≤ Real.exp (2 * lam * τ) := by
    have := Real.add_one_le_exp (2 * lam * τ)
    rw [hq]
    linarith
  have hpw : p * Real.exp (-lam * τ) ≤ 1 := by
    have h3 : p ≤ Real.exp (lam * τ) := by
      have h4 : p ^ 2 ≤ Real.exp (lam * τ) ^ 2 := by
        rw [hp2, sq, ← Real.exp_add]
        have : lam * τ + lam * τ = 2 * lam * τ := by ring
        rw [this]
        exact hqexp
      exact (pow_le_pow_iff_left₀ hp0.le (Real.exp_pos _).le two_ne_zero).1 h4
    have h5 : Real.exp (lam * τ) * Real.exp (-lam * τ) = 1 := by
      rw [← Real.exp_add]
      have : lam * τ + -lam * τ = 0 := by ring
      rw [this, Real.exp_zero]
    have h6 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-lam * τ)).le
    linarith
  have hpexp : Real.exp (3 * lam * τ) ≤ p := by
    rw [hp, Real.le_sqrt' (Real.exp_pos _), sq, ← Real.exp_add]
    have e : 3 * lam * τ + 3 * lam * τ = -2 * (-3 * lam * τ) := by ring
    rw [e]
    have h3 := exp_neg_two_mul_le (x := -3 * lam * τ) (by linarith) (by linarith)
    rw [hq]
    linarith
  -- the local errors
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun n => dist (U (n + 1)) (S τ (U n)) := ⟨_, rfl⟩
  have hδv : ∀ n, δ n = dist (U (n + 1)) (S τ (U n)) := fun n => by rw [hδ]
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by
    rw [hδv n]
    exact dist_nonneg
  have hlocal : ∀ n, Real.exp (2 * lam * τ) * δ n ^ 2
      ≤ τ ^ 2 * (ς n ^ 2 - q * ς (n + 1) ^ 2) := by
    intro n
    have e0 : S 0 (U n) = U n := hmap0 _ (hUD n)
    have hst : StartsAt (fun r => S r (U n)) (S 0 (U n)) := by
      rw [e0]
      exact hS.startsAt _ (hUD n)
    have hdom : S 0 (U n) ∈ dom φ := by
      rw [e0]
      exact hUdom n
    have hsl : metricSlope φ (S 0 (U n)) ≤ ((ς n : ℝ) : EReal) := by
      rw [e0]
      exact hςle n
    have H1 : τ * ς (n + 1) ^ 2 ≤ dist (S 0 (U n)) (U (n + 1)) ^ 2 / τ := by
      rw [e0, hςv (n + 1)]
      exact h1 n
    have H2 : (1 + lam * τ / 2) * (dist (S 0 (U n)) (U (n + 1)) ^ 2 / τ)
        ≤ (φ (S 0 (U n))).toReal - (φ (U (n + 1))).toReal := by
      rw [e0]
      exact h2 n
    have h3 := ms_local_estimate hbot hlsc hlam (hS.solution _ (hUD n)) hst hdom hsl hτ hsmall
      (hUdom (n + 1)) H1 H2
    rw [hδv n, hq]
    exact h3
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun n => ς n ^ 2 - q * ς (n + 1) ^ 2 := ⟨_, rfl⟩
  have hAv : ∀ n, A n = ς n ^ 2 - q * ς (n + 1) ^ 2 := fun n => by rw [hA]
  have hqδ : ∀ n, q * δ n ^ 2 ≤ τ ^ 2 * A n := by
    intro n
    have h3 := hlocal n
    have h4 := mul_le_mul_of_nonneg_right hqexp (sq_nonneg (δ n))
    rw [hAv n]
    linarith
  have hA0 : ∀ n, 0 ≤ A n := by
    intro n
    have h3 : 0 ≤ q * δ n ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ τ ^ 2 * A n := h3.trans (hqδ n)
    have h5 : 0 < τ ^ 2 := by positivity
    by_contra hcon
    have : τ ^ 2 * A n < 0 := mul_neg_of_pos_of_neg h5 (not_le.1 hcon)
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun n => Real.sqrt (q ^ n * A n) := ⟨_, rfl⟩
  have hbv : ∀ n, b n = Real.sqrt (q ^ n * A n) := fun n => by rw [hb]
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    rw [hbv n]
    exact Real.sqrt_nonneg _
  have hqn : ∀ n : ℕ, 0 ≤ q ^ n := fun n => pow_nonneg (by linarith) n
  have hb2 : ∀ n, b n ^ 2 = q ^ n * A n := fun n => by
    rw [hbv n]
    exact Real.sq_sqrt (mul_nonneg (hqn n) (hA0 n))
  have hpδ : ∀ n, p ^ (n + 1) * δ n ≤ τ * b n := by
    intro n
    have h3 : (p ^ (n + 1) * δ n) ^ 2 ≤ (τ * b n) ^ 2 := by
      have e1 : (p ^ (n + 1) * δ n) ^ 2 = q ^ n * (q * δ n ^ 2) := by
        rw [← hp2]
        ring
      have e2 : (τ * b n) ^ 2 = q ^ n * (τ ^ 2 * A n) := by
        rw [mul_pow, hb2 n]
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (hqδ n) (hqn n)
    exact (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hp0.le _) (hδ0 n))
      (mul_nonneg hτ.le (hb0 n)) two_ne_zero).1 h3
  -- the global error at the nodes
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun n => dist (U n) (S (n * τ) (U 0)) := ⟨_, rfl⟩
  have hev : ∀ n : ℕ, e n = dist (U n) (S (n * τ) (U 0)) := fun n => by rw [he]
  have he0 : ∀ n, 0 ≤ e n := fun n => by
    rw [hev n]
    exact dist_nonneg
  have hSD : ∀ r : ℝ, 0 ≤ r → S r (U 0) ∈ D := fun r hr => hS.mapsTo r hr (hUD 0)
  have hrec : ∀ n, e (n + 1) ≤ δ n + Real.exp (-lam * τ) * e n := by
    intro n
    have hnτ : (0 : ℝ) ≤ n * τ := by positivity
    have e1 : ((n + 1 : ℕ) : ℝ) * τ = τ + n * τ := by
      push_cast
      ring
    rw [hev (n + 1), hev n, hδv n, e1, hS.semigroup τ (n * τ) hτ.le hnτ (U 0) (hUD 0)]
    have h3 := dist_triangle (U (n + 1)) (S τ (U n)) (S τ (S (n * τ) (U 0)))
    have h4 := hflow (U n) (hUD n) (S (n * τ) (U 0)) (hSD _ hnτ) τ hτ.le
    linarith
  have hind : ∀ n, p ^ n * e n ≤ τ * ∑ i ∈ Finset.range n, b i := by
    intro n
    induction n with
    | zero =>
      rw [hev 0]
      simp [hmap0 _ (hUD 0)]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h3 := mul_le_mul_of_nonneg_left (hrec n) (pow_nonneg hp0.le (n + 1))
      have h4 : p ^ (n + 1) * (Real.exp (-lam * τ) * e n)
          = p * Real.exp (-lam * τ) * (p ^ n * e n) := by
        rw [pow_succ]
        ring
      have h5 : p * Real.exp (-lam * τ) * (p ^ n * e n) ≤ 1 * (p ^ n * e n) :=
        mul_le_mul_of_nonneg_right hpw (mul_nonneg (pow_nonneg hp0.le _) (he0 n))
      have h6 := hpδ n
      linarith
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, b i ≤ Real.sqrt m * ς 0 := by
    intro m
    have h3 : (∑ i ∈ Finset.range m, b i) ^ 2
        ≤ (Finset.range m).card * ∑ i ∈ Finset.range m, b i ^ 2 := sq_sum_le_card_mul_sum_sq
    rw [Finset.card_range] at h3
    have h4 : ∑ i ∈ Finset.range m, b i ^ 2 = ς 0 ^ 2 - q ^ m * ς m ^ 2 := by
      have h5 : ∀ i ∈ Finset.range m, b i ^ 2
          = q ^ i * ς i ^ 2 - q ^ (i + 1) * ς (i + 1) ^ 2 := by
        intro i _
        rw [hb2 i, hAv i, pow_succ]
        ring
      rw [Finset.sum_congr rfl h5,
        Finset.sum_range_sub' (fun i => q ^ i * ς i ^ 2) m]
      simp
    have h6 : 0 ≤ q ^ m * ς m ^ 2 := mul_nonneg (hqn m) (sq_nonneg _)
    have h7 : (∑ i ∈ Finset.range m, b i) ^ 2 ≤ (Real.sqrt m * ς 0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [h4] at h3
      have h8 : (m : ℝ) * (ς 0 ^ 2 - q ^ m * ς m ^ 2) ≤ m * ς 0 ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      linarith
    exact (abs_le_of_sq_le_sq' h7 (mul_nonneg (Real.sqrt_nonneg _) (hς0 0))).2
  -- the node estimate
  have hnode : ∀ m : ℕ, e m
      ≤ τ * Real.sqrt m * ς 0 * Real.exp (-3 * lam * ((m : ℝ) * τ)) := by
    intro m
    have h3 : p ^ m * e m ≤ τ * (Real.sqrt m * ς 0) :=
      (hind m).trans (mul_le_mul_of_nonneg_left (hsum m) hτ.le)
    have h4 : Real.exp (-3 * lam * ((m : ℝ) * τ)) = Real.exp (-3 * lam * τ) ^ m := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h5 : 1 ≤ p ^ m * Real.exp (-3 * lam * τ) ^ m := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have h6 : Real.exp (3 * lam * τ) * Real.exp (-3 * lam * τ) = 1 := by
        rw [← Real.exp_add]
        have : 3 * lam * τ + -3 * lam * τ = 0 := by ring
        rw [this, Real.exp_zero]
      have h7 := mul_le_mul_of_nonneg_right hpexp (Real.exp_pos (-3 * lam * τ)).le
      linarith
    have hEm : 0 ≤ Real.exp (-3 * lam * τ) ^ m := pow_nonneg (Real.exp_pos _).le _
    rw [h4]
    calc e m = e m * 1 := (mul_one _).symm
      _ ≤ e m * (p ^ m * Real.exp (-3 * lam * τ) ^ m) := mul_le_mul_of_nonneg_left h5 (he0 m)
      _ = p ^ m * e m * Real.exp (-3 * lam * τ) ^ m := by ring
      _ ≤ τ * (Real.sqrt m * ς 0) * Real.exp (-3 * lam * τ) ^ m :=
          mul_le_mul_of_nonneg_right h3 hEm
      _ = τ * Real.sqrt m * ς 0 * Real.exp (-3 * lam * τ) ^ m := by ring
  -- conclusion
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈t / τ⌉₊ := ⟨_, rfl⟩
  have hpc : piecewiseConstant τ U t = U m := by
    rw [hm]
    rfl
  rw [hpc, ← hm, ← hςv 0]
  have htm : t ≤ (m : ℝ) * τ := by
    have h3 : t / τ ≤ (m : ℝ) := by
      rw [hm]
      exact Nat.le_ceil _
    rwa [div_le_iff₀ hτ] at h3
  have hmτ : (0 : ℝ) ≤ m * τ := by positivity
  have hsqrt : Real.sqrt (τ * ((m : ℝ) * τ)) = τ * Real.sqrt m := by
    have e1 : τ * ((m : ℝ) * τ) = τ ^ 2 * m := by ring
    rw [e1, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ.le]
  rw [hsqrt]
  have T1 := hflow u₀ hu₀ (U 0) (hUD 0) t ht
  have hgap : (0 : ℝ) ≤ m * τ - t := by linarith
  have e2 : S ((m : ℝ) * τ) (U 0) = S t (S (m * τ - t) (U 0)) := by
    have e3 : (m : ℝ) * τ = t + (m * τ - t) := by ring
    rw [e3, hS.semigroup t (m * τ - t) ht hgap (U 0) (hUD 0)]
    congr 2
    ring
  have T2a := hflow (U 0) (hUD 0) (S (m * τ - t) (U 0)) (hSD _ hgap) t ht
  have T2b := hlip (m * τ - t) hgap
  have T3 := hnode m
  rw [hev m] at T3
  have htri := dist_triangle4 (S t u₀) (S t (U 0)) (S ((m : ℝ) * τ) (U 0)) (U m)
  rw [dist_comm (S ((m : ℝ) * τ) (U 0)) (U m)] at htri
  rw [e2] at htri T3
  -- the middle term
  have hE1 : Real.exp (-lam * t) * Real.exp (-lam * (m * τ - t)) = Real.exp (-lam * (m * τ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE2 : Real.exp (-lam * ((m : ℝ) * τ)) ≤ Real.exp (-3 * lam * ((m : ℝ) * τ)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ -lam * ((m : ℝ) * τ) := mul_nonneg (by linarith) hmτ
    linarith
  have hmid : dist (S t (U 0)) (S t (S (m * τ - t) (U 0)))
      ≤ (m * τ - t) * Real.exp (-3 * lam * ((m : ℝ) * τ)) * ς 0 := by
    rw [dist_comm (U 0)] at T2a
    have h3 : Real.exp (-lam * t) * dist (S (m * τ - t) (U 0)) (U 0)
        ≤ Real.exp (-lam * t) * ((m * τ - t) * Real.exp (-lam * (m * τ - t)) * ς 0) :=
      mul_le_mul_of_nonneg_left T2b (Real.exp_pos _).le
    have h4 : Real.exp (-lam * t) * ((m * τ - t) * Real.exp (-lam * (m * τ - t)) * ς 0)
        = (m * τ - t) * ς 0 * Real.exp (-lam * ((m : ℝ) * τ)) := by
      rw [← hE1]
      ring
    have h5 : (m * τ - t) * ς 0 * Real.exp (-lam * ((m : ℝ) * τ))
        ≤ (m * τ - t) * ς 0 * Real.exp (-3 * lam * ((m : ℝ) * τ)) :=
      mul_le_mul_of_nonneg_left hE2 (mul_nonneg hgap (hς0 0))
    linarith
  linarith

end EVIPaper.Sec2
