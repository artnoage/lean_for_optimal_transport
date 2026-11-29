module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec4.ConfinedPowerCoercivity
public import EVIPaper.Found.R.ConeHessianPotential
public import EVIPaper.Found.R.ThreeBallMidpointLimit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Tactic
public import EVIPaper.Inst.Sec6.InfiniteVolumeObstruction

/-! Negative-power estimates and scalar bounds for confinement and sublevel flows.
The abstract E6 extension theorem is in EVIPaper.Sec8.LinearSublevelExtension.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

noncomputable section

namespace EVIPaper.Sec8.WeightedPower

open MeasureTheory Set Filter Topology Real EVIPaper EVIPaper.Sec2

/-! ## Part 1: Universal No-Go Theorem & `m_ε` Blow-Up / Mass Escape on Canonical EVI -/

open EVIPaper.Sec6.InfiniteVolume (no_evi_of_unbounded_below_on_balls)

/-- Compactly supported uniform probability measure on `[0, n + 1] ⊂ ℝ`. -/
def uniformIntervalMeasure (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((n : ℝ) + 1)⁻¹ • volume.restrict (Icc (0 : ℝ) ((n : ℝ) + 1))

private lemma uniformIntervalMeasure_univ (n : ℕ) :
    uniformIntervalMeasure n univ = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [uniformIntervalMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

lemma uniformIntervalMeasure_isProb (n : ℕ) :
    IsProbabilityMeasure (uniformIntervalMeasure n) :=
  ⟨uniformIntervalMeasure_univ n⟩

/-- Actual `SHKMeasure ℝ` given by the uniform probability on `[0, n + 1]`. -/
def uniformIntervalSHK (n : ℕ) : SHKMeasure ℝ :=
  ⟨⟨uniformIntervalMeasure n, uniformIntervalMeasure_isProb n⟩⟩

/-- Actual `HKMeasure ℝ` given by the uniform probability on `[0, n + 1]`. -/
def uniformIntervalHK (n : ℕ) : HKMeasure ℝ :=
  (uniformIntervalSHK n).toHKMeasure

/-- Every compactly supported uniform ball measure has finite `m`-th moment for ALL `m ≥ 0`
(so it lies in every polynomial moment space `𝓜_m(ℝ)`!). -/
theorem uniform_ball_finite_moment (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    Integrable (fun x : ℝ => |x| ^ m) (uniformIntervalMeasure n) := by
  have hcont : ContinuousOn (fun x : ℝ => |x| ^ m) (Icc (0 : ℝ) ((n : ℝ) + 1)) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hm)).continuousOn
  have hint : IntegrableOn (fun x : ℝ => |x| ^ m) (Icc (0 : ℝ) ((n : ℝ) + 1)) volume :=
    hcont.integrableOn_Icc
  exact hint.smul_measure ENNReal.ofReal_ne_top

private lemma hk_dist_le_sqrt_mass_add_one (μ : HKMeasure ℝ) (n : ℕ) :
    dist μ (uniformIntervalHK n) ≤ Real.sqrt ((μ.toFiniteMeasure : Measure ℝ) univ).toReal + 1 := by
  let z0 : HKMeasure ℝ := HKMeasure.hkSpace.zero
  have h0 : dist μ z0 = Real.sqrt ((μ.toFiniteMeasure : Measure ℝ) univ).toReal := by
    have hsq : dist μ z0 ^ 2 = ((μ.toFiniteMeasure : Measure ℝ) univ).toReal :=
      HKMeasure.hkSpace.dist_sq_zero μ
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  have h1 : dist (uniformIntervalHK n) z0 = 1 := by
    have hsq : dist (uniformIntervalHK n) z0 ^ 2 =
        (((uniformIntervalHK n).toFiniteMeasure : Measure ℝ) univ).toReal :=
      HKMeasure.hkSpace.dist_sq_zero (uniformIntervalHK n)
    have hmass : (((uniformIntervalHK n).toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
      change (uniformIntervalMeasure n univ).toReal = 1
      rw [uniformIntervalMeasure_univ, ENNReal.toReal_one]
    rw [hmass] at hsq
    have hnn : 0 ≤ dist (uniformIntervalHK n) z0 := dist_nonneg
    nlinarith [sq_nonneg (dist (uniformIntervalHK n) z0 - 1)]
  calc dist μ (uniformIntervalHK n)
      ≤ dist μ z0 + dist z0 (uniformIntervalHK n) := dist_triangle μ z0 (uniformIntervalHK n)
    _ = dist μ z0 + dist (uniformIntervalHK n) z0 := by rw [dist_comm z0]
    _ = Real.sqrt ((μ.toFiniteMeasure : Measure ℝ) univ).toReal + 1 := by rw [h0, h1]

/-- **Theorem 1.1(2a) (One-dimensional HK no-go on `HKMeasure ℝ`).**
Assuming the full limit `E(c)/c → -∞` as `c ↓ 0` (e.g. `E(c) = -c^q`, `0 < q < 1`), an
observer set `W : Set (HKMeasure ℝ)` containing the compactly supported uniform probability
measures `uniformIntervalHK n` (which lie in every polynomial moment space), and the
uniform-interval test energy hypothesis `(φ (uniformIntervalHK n)).toReal = (n + 1) * E ((n + 1)⁻¹)`,
NO `EVI_λ` solution exists on `(HKMeasure ℝ, φ)` for ANY `lam : ℝ`. -/
theorem hk_no_evi_of_e0_neg_inf {E : ℝ → ℝ}
    (hE0 : Tendsto (fun c : ℝ => E c / c) (𝓝[>] 0) atBot)
    {φ : HKMeasure ℝ → EReal} {W : Set (HKMeasure ℝ)}
    (hW : ∀ n : ℕ, uniformIntervalHK n ∈ W)
    (hφ : ∀ n : ℕ, (φ (uniformIntervalHK n)).toReal = ((n : ℝ) + 1) * E (((n : ℝ) + 1)⁻¹))
    {lam : ℝ} {u : ℝ → HKMeasure ℝ} :
    ¬ IsEVISolutionOn φ lam W u := by
  apply no_evi_of_unbounded_below_on_balls
  intro μ
  refine ⟨Real.sqrt ((μ.toFiniteMeasure : Measure ℝ) univ).toReal + 1, by positivity, ?_⟩
  intro B
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.congr (fun n => by rw [one_div]),
      Eventually.of_forall (fun n => by show (0 : ℝ) < ((n : ℝ) + 1)⁻¹; positivity)⟩
  have hlim : Tendsto (fun n : ℕ => E (((n : ℝ) + 1)⁻¹) / ((n : ℝ) + 1)⁻¹) atTop atBot :=
    hE0.comp hseq
  obtain ⟨n, hn⟩ := (tendsto_atBot.mp hlim (B - 1)).exists
  refine ⟨uniformIntervalHK n, hW n, hk_dist_le_sqrt_mass_add_one μ n, ?_⟩
  rw [hφ n]
  have heq : ((n : ℝ) + 1) * E (((n : ℝ) + 1)⁻¹) = E (((n : ℝ) + 1)⁻¹) / ((n : ℝ) + 1)⁻¹ := by
    rw [div_inv_eq_mul, mul_comm]
  rw [heq]
  linarith

/-- **Theorem 1.1(2b) (One-dimensional SHK no-go on `SHKMeasure ℝ`).**
Same no-go on actual probability measures `(SHKMeasure ℝ, SHK)` for ANY `lam : ℝ`, assuming
the full limit `E(c)/c → -∞` as `c ↓ 0` and the uniform-interval test energy hypothesis. -/
theorem shk_no_evi_of_e0_neg_inf {E : ℝ → ℝ}
    (hE0 : Tendsto (fun c : ℝ => E c / c) (𝓝[>] 0) atBot)
    {φ : SHKMeasure ℝ → EReal} {W : Set (SHKMeasure ℝ)}
    (hW : ∀ n : ℕ, uniformIntervalSHK n ∈ W)
    (hφ : ∀ n : ℕ, (φ (uniformIntervalSHK n)).toReal = ((n : ℝ) + 1) * E (((n : ℝ) + 1)⁻¹))
    {lam : ℝ} {u : ℝ → SHKMeasure ℝ} :
    ¬ IsEVISolutionOn φ lam W u := by
  apply no_evi_of_unbounded_below_on_balls
  intro ν
  refine ⟨Real.pi, Real.pi_pos.le, ?_⟩
  intro B
  have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.congr (fun n => by rw [one_div]),
      Eventually.of_forall (fun n => by show (0 : ℝ) < ((n : ℝ) + 1)⁻¹; positivity)⟩
  have hlim : Tendsto (fun n : ℕ => E (((n : ℝ) + 1)⁻¹) / ((n : ℝ) + 1)⁻¹) atTop atBot :=
    hE0.comp hseq
  obtain ⟨n, hn⟩ := (tendsto_atBot.mp hlim (B - 1)).exists
  refine ⟨uniformIntervalSHK n, hW n, ?_, ?_⟩
  · rw [SHKMeasure.dist_eq_arccos]
    exact Real.arccos_le_pi _
  · rw [hφ n]
    have heq : ((n : ℝ) + 1) * E (((n : ℝ) + 1)⁻¹) = E (((n : ℝ) + 1)⁻¹) / ((n : ℝ) + 1)⁻¹ := by
      rw [div_inv_eq_mul, mul_comm]
    rw [heq]
    linarith

/-- **Theorem 1.3 (Pointwise weight bounds for `m_ε(x) = exp(-ε √(1 + x²))`).**
Since `|x| ≤ √(1 + x²) ≤ 1 + |x|`, we have `exp(-ε(1 + |x|)) ≤ m_ε(x) ≤ exp(-ε|x|)`,
whose integral gives `2 exp(-ε) / ε ≤ G_ε ≤ 2 / ε`. -/
theorem exp_weight_pointwise_bounds {ε x : ℝ} (hε : 0 < ε) :
    Real.exp (-(ε * (1 + |x|))) ≤ Real.exp (-(ε * Real.sqrt (1 + x ^ 2))) ∧
      Real.exp (-(ε * Real.sqrt (1 + x ^ 2))) ≤ Real.exp (-(ε * |x|)) := by
  have h1 : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩

/-- **Theorem 1.3(1a) (Quantitative pure-`EVI_0` HK total-mass blow-up implication, all `q ∈ (0, 1)`).**
On an arbitrary `[PseudoMetricSpace X]` from canonical `EVIPaper.Sec2.IsEVISolutionOn.energy_le_of_startsAt`
at `lam = 0`, taking the comparison-distance, observer-energy, and Hölder bounds as hypotheses:
`(1 - q)(2q)^{q/(1-q)} t^{q/(1-q)} G^q - M0 / (2 t G^{1-q}) ≤ m^q`. -/
theorem hk_m_eps_mass_blowup {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {u : ℝ → X} {x w : X} {q G M0 m t : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) (hx : StartsAt u x) (hw : w ∈ dom φ)
    (hq0 : 0 < q) (hq1 : q < 1) (hG : 0 < G) (ht : 0 < t)
    (hdist : dist x w ^ 2 ≤ M0 + (2 * q * t) ^ (1 / (1 - q)) * G)
    (hφw : (φ w).toReal = -(((2 * q * t) ^ (1 / (1 - q))) ^ q) * G)
    (hholder : -(G ^ (1 - q) * m ^ q) ≤ (φ (u t)).toReal) :
    (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) * G ^ q
        - M0 / (2 * t * G ^ (1 - q))
      ≤ m ^ q := by
  have hreg := hu.energy_le_of_startsAt hbot hlsc hx hw ht
  have hexp0 : expWeight (0 : ℝ) t = t := by simp [expWeight]
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hexp0] at hreg
  have h1q : 0 < 1 - q := by linarith
  have h2qt : 0 < 2 * q * t := by positivity
  let c : ℝ := (2 * q * t) ^ (1 / (1 - q))
  have hc_pow : c ^ q = (2 * q * t) ^ (q / (1 - q)) := by
    dsimp only [c]
    rw [← Real.rpow_mul h2qt.le]
    congr 1; ring
  have hc_div : c / (2 * t) = q * (2 * q * t) ^ (q / (1 - q)) := by
    have hsplit : (2 * q * t) ^ (1 / (1 - q)) = (2 * q * t) * (2 * q * t) ^ (q / (1 - q)) := by
      rw [← Real.rpow_one_add' h2qt.le (by positivity)]
      congr 1; field_simp [h1q.ne']; ring
    dsimp only [c]
    rw [hsplit]
    field_simp [ht.ne']
  have hval : c ^ q - c / (2 * t) = (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) := by
    rw [hc_pow, hc_div, Real.mul_rpow (by positivity) ht.le]
    ring
  have hG1q : 0 < G ^ (1 - q) := Real.rpow_pos_of_pos hG _
  have hGq : G / G ^ (1 - q) = G ^ q := by
    calc G / G ^ (1 - q) = G ^ (1 : ℝ) / G ^ (1 - q) := by rw [Real.rpow_one]
      _ = G ^ (1 - (1 - q)) := (Real.rpow_sub hG 1 (1 - q)).symm
      _ = G ^ q := by congr 1; ring
  have hcomb : -(G ^ (1 - q) * m ^ q) ≤ -(c ^ q) * G + (M0 + c * G) / (2 * t) := by
    have hd : dist x w ^ 2 / (2 * t) ≤ (M0 + c * G) / (2 * t) :=
      div_le_div_of_nonneg_right hdist (by positivity)
    dsimp only [c] at hd ⊢
    linarith
  have hmain : (c ^ q - c / (2 * t)) * G - M0 / (2 * t) ≤ G ^ (1 - q) * m ^ q := by
    have hrew : (M0 + c * G) / (2 * t) = M0 / (2 * t) + (c / (2 * t)) * G := by ring
    linarith
  rw [hval] at hmain
  have hdiv := div_le_div_of_nonneg_right hmain hG1q.le
  have hRHS : G ^ (1 - q) * m ^ q / G ^ (1 - q) = m ^ q := mul_div_cancel_left₀ _ hG1q.ne'
  have hLHS : ((1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) * G - M0 / (2 * t)) / G ^ (1 - q)
      = (1 - q) * (2 * q) ^ (q / (1 - q)) * t ^ (q / (1 - q)) * G ^ q - M0 / (2 * t * G ^ (1 - q)) := by
    rw [sub_div, mul_div_assoc, hGq, div_div]
  linarith

/-- **Theorem 1.3(1b) (Quantitative pure-`EVI_0` `q = 1/2` HK mass blow-up implication on an
arbitrary `[PseudoMetricSpace X]` taking distance, observer-energy, and Hölder bounds as hypotheses).** -/
theorem hk_m_eps_mass_blowup_half {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {u : ℝ → X} {x w : X} {G M0 m t : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) (hx : StartsAt u x) (hw : w ∈ dom φ)
    (hG : 0 < G) (ht : 0 < t) (hm : 0 ≤ m)
    (hdist : dist x w ^ 2 ≤ M0 + t ^ 2 * G)
    (hφw : (φ w).toReal = -(t * G))
    (hholder : -(Real.sqrt G * Real.sqrt m) ≤ (φ (u t)).toReal) :
    t ^ 2 * G / 4 - M0 / 2 ≤ m := by
  have hreg := hu.energy_le_of_startsAt hbot hlsc hx hw ht
  have hexp0 : expWeight (0 : ℝ) t = t := by simp [expWeight]
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hexp0] at hreg
  have hsqG : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  have hbound : t * G / 2 - M0 / (2 * t) ≤ Real.sqrt G * Real.sqrt m := by
    have hd : dist x w ^ 2 / (2 * t) ≤ (M0 + t ^ 2 * G) / (2 * t) :=
      div_le_div_of_nonneg_right hdist (by positivity)
    have hrew : (M0 + t ^ 2 * G) / (2 * t) = M0 / (2 * t) + t * G / 2 := by
      field_simp [ht.ne']
    linarith
  by_cases hneg : t * G / 2 - M0 / (2 * t) ≤ 0
  · have hle : t ^ 2 * G / 4 - M0 / 2 ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hneg (by positivity : 0 ≤ t / 2)
      have h1 : (t * G / 2 - M0 / (2 * t)) * (t / 2) = t ^ 2 * G / 4 - M0 / 4 := by
        field_simp [ht.ne']; ring
      -- Actually `(t*G/2 - M0/(2*t)) * t = t²G/2 - M0/2 ≤ 0`, so `t²G/4 - M0/2 ≤ t²G/2 - M0/2 ≤ 0`!
      have h2 := mul_nonpos_of_nonpos_of_nonneg hneg ht.le
      have h3 : (t * G / 2 - M0 / (2 * t)) * t = t ^ 2 * G / 2 - M0 / 2 := by
        field_simp [ht.ne']
      nlinarith [sq_nonneg t]
    linarith
  · push Not at hneg
    have hsq := pow_le_pow_left₀ hneg.le hbound 2
    rw [mul_pow, Real.sq_sqrt hG.le, Real.sq_sqrt hm] at hsq
    have hid : (t * G / 2 - M0 / (2 * t)) ^ 2 =
        G * (t ^ 2 * G / 4 - M0 / 2) + (M0 / (2 * t)) ^ 2 := by
      field_simp [ht.ne']; ring
    have hM2 : 0 ≤ (M0 / (2 * t)) ^ 2 := sq_nonneg _
    nlinarith

/-- **Theorem 1.3(2) (Quantitative pure-`EVI_0` SHK mass escape implication).**
On an arbitrary `[PseudoMetricSpace X]` from canonical `IsEVISolutionOn.energy_le_of_startsAt`
at `lam = 0`, taking the comparison-distance, observer-energy, and split Hölder bounds as
hypotheses: `p ≤ ((2 R)^{1 - q} + π² / (8 t)) / (q G^{1 - q})`. -/
theorem shk_m_eps_mass_escape {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {u : ℝ → X} {x w : X} {q G R p t : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) (hx : StartsAt u x) (hw : w ∈ dom φ)
    (hq0 : 0 < q) (hq1 : q < 1) (hG : 0 < G) (ht : 0 < t)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdist : dist x w ≤ Real.pi / 2)
    (hφw : (φ w).toReal = -(G ^ (1 - q)))
    (hholder : -((2 * R) ^ (1 - q) + G ^ (1 - q) * (1 - p) ^ q) ≤ (φ (u t)).toReal) :
    p ≤ ((2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t)) / (q * G ^ (1 - q)) := by
  have hreg := hu.energy_le_of_startsAt hbot hlsc hx hw ht
  have hexp0 : expWeight (0 : ℝ) t = t := by simp [expWeight]
  rw [neg_zero, zero_mul, Real.exp_zero, one_mul, hexp0] at hreg
  have hdsq : dist x w ^ 2 / (2 * t) ≤ Real.pi ^ 2 / (8 * t) := by
    have h1 : dist x w ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
    have h2 : (Real.pi / 2) ^ 2 / (2 * t) = Real.pi ^ 2 / (8 * t) := by ring
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
  -- Concavity inequality `(1 - p)^q ≤ 1 - q p` for `p ∈ [0, 1]`, `q ∈ (0, 1)`:
  have hconc : (1 - p) ^ q ≤ 1 - q * p := by
    rcases eq_or_lt_of_le hp1 with rfl | hplt
    · rw [sub_self, Real.zero_rpow hq0.ne']; linarith
    rcases eq_or_lt_of_le hp0 with rfl | hppos
    · simp
    let F : ℝ → ℝ := fun s => (1 - s) ^ q + q * s - 1
    have hcont : ContinuousOn F (Icc 0 p) := by
      refine ((continuousOn_const.sub continuousOn_id).rpow_const
        (fun s hs => Or.inr hq0.le)).add (continuousOn_const.mul continuousOn_id) |>.sub continuousOn_const
    have hderiv : ∀ s ∈ Ioo 0 p, HasDerivAt F (q * (1 - (1 - s) ^ (q - 1))) s := by
      intro s hs
      have h1s : 0 < 1 - s := by linarith [hs.2, hplt]
      have hsub : HasDerivAt (fun r => 1 - r) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      have hrp := hsub.rpow_const (p := q) (Or.inl h1s.ne')
      have hlin : HasDerivAt (fun r => q * r) q s := by
        simpa using (hasDerivAt_id s).const_mul q
      have hall := (hrp.add hlin).sub (hasDerivAt_const s (1 : ℝ))
      exact hall.congr_deriv (by ring)
    have hnonpos : ∀ s ∈ Ioo 0 p, q * (1 - (1 - s) ^ (q - 1)) ≤ 0 := by
      intro s hs
      have h1s0 : 0 < 1 - s := by linarith [hs.2, hplt]
      have h1s1 : 1 - s ≤ 1 := by linarith [hs.1]
      have hge1 : 1 ≤ (1 - s) ^ (q - 1) := by
        calc (1 : ℝ) = 1 ^ (q - 1) := (Real.one_rpow (q - 1)).symm
          _ ≤ (1 - s) ^ (q - 1) := Real.rpow_le_rpow_of_nonpos h1s0 h1s1 (by linarith)
      nlinarith
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 p) hcont
      (fun s hs => (hderiv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
      (fun s hs => hnonpos s (by simpa only [interior_Icc] using hs))
    have hFp : F p ≤ F 0 := hanti (left_mem_Icc.mpr hp0) (right_mem_Icc.mpr hp0) hp0
    dsimp only [F] at hFp
    simp only [sub_zero, Real.one_rpow, mul_zero, add_zero, sub_self] at hFp
    linarith
  have hG1q : 0 < G ^ (1 - q) := Real.rpow_pos_of_pos hG _
  have hqG : 0 < q * G ^ (1 - q) := mul_pos hq0 hG1q
  have hstep : q * G ^ (1 - q) * p ≤ (2 * R) ^ (1 - q) + Real.pi ^ 2 / (8 * t) := by
    have h1 : G ^ (1 - q) * (1 - p) ^ q ≤ G ^ (1 - q) * (1 - q * p) :=
      mul_le_mul_of_nonneg_left hconc hG1q.le
    linarith
  exact (le_div_iff₀ hqG).mpr (by linarith)

/-! ## Part 2: Multiplicative Weight / Finite Locally Doubling Reference (`d = 1, q ∈ (1/3, 1/2]`) -/

/-- Weighted 1D quadratic form `Q_0` for `E(u) = -u^q` (`e₀ = -u^q`, `e₁ = -q u^q`,
`e₂ = q(1-q) u^q`, `P = (1-q) u^q`) in jet variables `(T, A, g)` with `W' = α`, `W'' = κ`. -/
def weightedQ1DNegPower (q u Wp Wpp T A g : ℝ) : ℝ :=
  let e0 := -(u ^ q)
  let e1 := -q * u ^ q
  let e2 := q * (1 - q) * u ^ q
  let P := (1 - q) * u ^ q
  let B := T - Wp * g
  let D0 := 6 * e1 - 4 * e0
  (e2 - P) * B ^ 2 + 2 * (e2 - P / 2) * B * (-2 * A)
    + (e2 + e1 / 2) * (-2 * A) ^ 2 + P * T ^ 2 + (D0 + P * Wpp) * g ^ 2

/-- **Theorem 2.1(1a) (Exact 1D weighted PSD equivalence for `-u^q`, `q ∈ (1/3, 1/2)`).**
For `d = 1`, `q ∈ (1/3, 1/2)`, and `u > 0`, the weighted quadratic form `Q_0 ≥ 0` for all
`(T, A, g)` iff `(1 - q)² W'² ≤ (4 - 6q + (1 - q) W'')(3q - 1)`. -/
theorem weighted_negPower_1d_iff {q u Wp Wpp : ℝ}
    (hq0 : 1 / 3 < q) (hq1 : q < 1 / 2) (hu : 0 < u) :
    (∀ T A g : ℝ, 0 ≤ weightedQ1DNegPower q u Wp Wpp T A g) ↔
      (1 - q) ^ 2 * Wp ^ 2 ≤ (4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) := by
  have huq : 0 < u ^ q := Real.rpow_pos_of_pos hu q
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have h3q1 : 0 < 3 * q - 1 := by linarith
  have hqpos : 0 < q := by linarith
  have hdecomp : ∀ T A g : ℝ,
      weightedQ1DNegPower q u Wp Wpp T A g =
        u ^ q * (q * (1 - q) *
            ((T - Wp * g) + (2 * q - 1) / (2 * q) * (-2 * A) + Wp / q * g) ^ 2
          + ((1 - 2 * q) * (3 * q - 1) / (4 * q)) *
            ((-2 * A) + (2 * (1 - q) * Wp / (3 * q - 1)) * g) ^ 2
          + (((4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) - (1 - q) ^ 2 * Wp ^ 2) / (3 * q - 1)) * g ^ 2) := by
    intro T A g
    unfold weightedQ1DNegPower
    set D : ℝ := 3 * q - 1 with hD_def
    have hDne : D ≠ 0 := h3q1.ne'
    have hqne : q ≠ 0 := hqpos.ne'
    have h1 :
        u ^ q * (q * (1 - q) *
            ((T - Wp * g) + (2 * q - 1) / (2 * q) * (-2 * A) + Wp / q * g) ^ 2
          + ((1 - 2 * q) * D / (4 * q)) *
            ((-2 * A) + (2 * (1 - q) * Wp / D) * g) ^ 2
          + (((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) / D) * g ^ 2)
        = u ^ q * (
            (1 - q) * (2 * q * (T - Wp * g) + (2 * q - 1) * (-2 * A) + 2 * Wp * g) ^ 2 / (4 * q)
          + (1 - 2 * q) * (D * (-2 * A) + 2 * (1 - q) * Wp * g) ^ 2 / (4 * q * D)
          + ((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) * g ^ 2 / D) := by
      congr 1
      have ha : q * (1 - q) * ((T - Wp * g) + (2 * q - 1) / (2 * q) * (-2 * A) + Wp / q * g) ^ 2 =
          (1 - q) * (2 * q * (T - Wp * g) + (2 * q - 1) * (-2 * A) + 2 * Wp * g) ^ 2 / (4 * q) := by
        field_simp; ring
      have hb : ((1 - 2 * q) * D / (4 * q)) * ((-2 * A) + (2 * (1 - q) * Wp / D) * g) ^ 2 =
          (1 - 2 * q) * (D * (-2 * A) + 2 * (1 - q) * Wp * g) ^ 2 / (4 * q * D) := by
        field_simp
      have hc : (((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) / D) * g ^ 2 =
          ((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) * g ^ 2 / D := by ring
      rw [ha, hb, hc]
    rw [h1]
    have h4qD : 4 * q * D ≠ 0 := by positivity
    apply mul_left_cancel₀ h4qD
    have h2 :
        4 * q * D * (u ^ q * (
            (1 - q) * (2 * q * (T - Wp * g) + (2 * q - 1) * (-2 * A) + 2 * Wp * g) ^ 2 / (4 * q)
          + (1 - 2 * q) * (D * (-2 * A) + 2 * (1 - q) * Wp * g) ^ 2 / (4 * q * D)
          + ((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) * g ^ 2 / D))
        = u ^ q * (
            D * (1 - q) * (2 * q * (T - Wp * g) + (2 * q - 1) * (-2 * A) + 2 * Wp * g) ^ 2
          + (1 - 2 * q) * (D * (-2 * A) + 2 * (1 - q) * Wp * g) ^ 2
          + 4 * q * ((4 - 6 * q + (1 - q) * Wpp) * D - (1 - q) ^ 2 * Wp ^ 2) * g ^ 2) := by
      field_simp
    rw [h2, hD_def]
    ring
  constructor
  · intro hnn
    let g0 : ℝ := 1
    let x2 : ℝ := -(2 * (1 - q) * Wp / (3 * q - 1))
    let A0 : ℝ := -x2 / 2
    let T0 : ℝ := Wp - (2 * q - 1) / (2 * q) * x2 - Wp / q
    have h := hnn T0 A0 g0
    rw [hdecomp T0 A0 g0] at h
    have h1 : (T0 - Wp * g0) + (2 * q - 1) / (2 * q) * (-2 * A0) + Wp / q * g0 = 0 := by
      dsimp only [T0, A0, g0]; ring
    have h2 : (-2 * A0) + 2 * (1 - q) * Wp / (3 * q - 1) * g0 = 0 := by
      dsimp only [A0, g0, x2]; ring
    rw [h1, h2] at h
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, one_pow, mul_one, g0] at h
    have hdiv : 0 ≤ ((4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) - (1 - q) ^ 2 * Wp ^ 2) / (3 * q - 1) := by
      nlinarith
    have hnum : 0 ≤ (4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) - (1 - q) ^ 2 * Wp ^ 2 :=
      (div_nonneg_iff.mp hdiv).elim (fun ⟨hp, _⟩ => hp) (fun ⟨_, hn⟩ => by linarith)
    linarith
  · intro hcond T A g
    rw [hdecomp T A g]
    have ht1 : 0 ≤ q * (1 - q) *
        ((T - Wp * g) + (2 * q - 1) / (2 * q) * (-2 * A) + Wp / q * g) ^ 2 := by positivity
    have ht2 : 0 ≤ ((1 - 2 * q) * (3 * q - 1) / (4 * q)) *
        ((-2 * A) + (2 * (1 - q) * Wp / (3 * q - 1)) * g) ^ 2 := by positivity
    have hnum : 0 ≤ (4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) - (1 - q) ^ 2 * Wp ^ 2 := by linarith
    have ht3 : 0 ≤ (((4 - 6 * q + (1 - q) * Wpp) * (3 * q - 1) - (1 - q) ^ 2 * Wp ^ 2) / (3 * q - 1)) * g ^ 2 := by
      positivity
    exact mul_nonneg huq.le (by linarith)

/-- **Proposition 4.1 of `E5.md` (`claude`'s linear reformulation & mollification algebra).**
For `q ∈ (1/3, 1/2]`, `β = (1 - q)/(3q - 1)`, `κ = (4 - 6q)/(3q - 1)`, and `h = m^β > 0`
(`V = -β⁻¹ log h`, so `V' = -h'/(β h)` and `V'' = (h'² - h h'')/(β h²)`), the linear
inequality `h'' ≤ κ h` is identically equivalent to
`(1 - q)² V'² ≤ (4 - 6q + (1 - q) V'')(3q - 1)`. -/
theorem linear_h_ineq_iff_V_ineq {q h hp hpp : ℝ}
    (hq0 : 1 / 3 < q) (hq1 : q ≤ 1 / 2) (hh : 0 < h) :
    let β := (1 - q) / (3 * q - 1)
    let κ := (4 - 6 * q) / (3 * q - 1)
    let Vp := -hp / (β * h)
    let Vpp := (hp ^ 2 - h * hpp) / (β * h ^ 2)
    hpp ≤ κ * h ↔ (1 - q) ^ 2 * Vp ^ 2 ≤ (4 - 6 * q + (1 - q) * Vpp) * (3 * q - 1) := by
  intro β κ Vp Vpp
  have h1q : 0 < 1 - q := by linarith
  have h3q : 0 < 3 * q - 1 := by linarith
  have hβ : 0 < β := div_pos h1q h3q
  have hid :
      (4 - 6 * q + (1 - q) * Vpp) * (3 * q - 1) - (1 - q) ^ 2 * Vp ^ 2 =
        (3 * q - 1) ^ 2 * (κ * h - hpp) / h := by
    set D : ℝ := 3 * q - 1 with hD_def
    set Q : ℝ := 1 - q with hQ_def
    have hDne : D ≠ 0 := h3q.ne'
    have hQne : Q ≠ 0 := h1q.ne'
    have hhne : h ≠ 0 := hh.ne'
    have hVp_eq : Vp = -(D * hp) / (Q * h) := by
      dsimp only [Vp, β]; rw [← hD_def, ← hQ_def]; field_simp
    have hVpp_eq : Vpp = D * (hp ^ 2 - h * hpp) / (Q * h ^ 2) := by
      dsimp only [Vpp, β]; rw [← hD_def, ← hQ_def]; field_simp
    have hκ_eq : κ = (4 - 6 * q) / D := by dsimp only [κ]
    rw [hVp_eq, hVpp_eq, hκ_eq]
    field_simp
    ring
  have h3q2 : 0 < (3 * q - 1) ^ 2 := sq_pos_of_pos h3q
  constructor
  · intro hle
    have hnn : 0 ≤ (3 * q - 1) ^ 2 * (κ * h - hpp) / h := by
      exact div_nonneg (mul_nonneg h3q2.le (sub_nonneg.mpr hle)) hh.le
    linarith
  · intro hle
    have hnn : 0 ≤ (3 * q - 1) ^ 2 * (κ * h - hpp) / h := by linarith
    have hmul : 0 ≤ (3 * q - 1) ^ 2 * (κ * h - hpp) :=
      (div_nonneg_iff.mp hnn).elim (fun ⟨a, _⟩ => a) (fun ⟨_, b⟩ => by linarith)
    nlinarith

/-- **Theorem 2.1(1b) (Admissibility of the exponential weight `W(x) = a √(1 + x²)` for ALL `q ∈ (1/3, 1/2)`).** -/
theorem exp_weight_1d_admissible {q a x u : ℝ}
    (hq0 : 1 / 3 < q) (hq1 : q < 1 / 2) (ha0 : 0 ≤ a)
    (ha : a ^ 2 * (1 - q) ^ 2 ≤ (4 - 6 * q) * (3 * q - 1)) (hu : 0 < u) :
    let Wp := a * x / Real.sqrt (1 + x ^ 2)
    let Wpp := a / (1 + x ^ 2) ^ ((3 : ℝ) / 2)
    (Wp ^ 2 ≤ a ^ 2 ∧ 0 ≤ Wpp) ∧
      ∀ T A g : ℝ, 0 ≤ weightedQ1DNegPower q u Wp Wpp T A g := by
  intro Wp Wpp
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hWp2 : Wp ^ 2 ≤ a ^ 2 := by
    dsimp only [Wp]
    rw [div_pow, mul_pow, Real.sq_sqrt h1x.le, div_le_iff₀ h1x]
    nlinarith [sq_nonneg a]
  have hWpp : 0 ≤ Wpp := by dsimp only [Wpp]; positivity
  refine ⟨⟨hWp2, hWpp⟩, ?_⟩
  rw [weighted_negPower_1d_iff hq0 hq1 hu]
  have h1q : 0 < 1 - q := by linarith
  have h3q : 0 < 3 * q - 1 := by linarith
  have h1 : (1 - q) ^ 2 * Wp ^ 2 ≤ a ^ 2 * (1 - q) ^ 2 := by nlinarith [sq_nonneg (1 - q)]
  have h2 : 0 ≤ (1 - q) * Wpp * (3 * q - 1) := by positivity
  linarith

/-- **Theorem 2.1(1c) (Lipschitz / local doubling property of `W(x) = a √(1 + x²)`).**
`|W(y) - W(x)| ≤ a |y - x|`, whence `exp(-W(y)) ≤ exp(a M) exp(-W(x))` on `|y - x| ≤ M`. -/
theorem exp_weight_locally_doubling {a x y M : ℝ} (ha : 0 ≤ a) (hM : |y - x| ≤ M) :
    Real.exp (-(a * Real.sqrt (1 + y ^ 2))) ≤
      Real.exp (a * M) * Real.exp (-(a * Real.sqrt (1 + x ^ 2))) := by
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have h1y : 0 < 1 + y ^ 2 := by positivity
  have hlip : Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2) ≤ |y - x| := by
    have hdiff : Real.sqrt (1 + x ^ 2) - Real.sqrt (1 + y ^ 2) =
        (x ^ 2 - y ^ 2) / (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) := by
      have hpos : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by positivity
      rw [eq_div_iff hpos.ne']
      nlinarith [Real.sq_sqrt h1x.le, Real.sq_sqrt h1y.le]
    rw [hdiff]
    have hpos : 0 < Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by positivity
    rw [div_le_iff₀ hpos]
    have hxy : x ^ 2 - y ^ 2 ≤ |x + y| * |y - x| := by
      have h1 : x ^ 2 - y ^ 2 ≤ |x ^ 2 - y ^ 2| := le_abs_self _
      have h2 : |x ^ 2 - y ^ 2| = |x + y| * |y - x| := by
        rw [show x ^ 2 - y ^ 2 = -(x + y) * (y - x) by ring, abs_mul, abs_neg]
      linarith
    have hsum : |x + y| ≤ Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2) := by
      have hx : |x| ≤ Real.sqrt (1 + x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      have hy : |y| ≤ Real.sqrt (1 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      exact (abs_add_le x y).trans (add_le_add hx hy)
    calc x ^ 2 - y ^ 2
        ≤ |x + y| * |y - x| := hxy
      _ ≤ (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) * |y - x| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = |y - x| * (Real.sqrt (1 + x ^ 2) + Real.sqrt (1 + y ^ 2)) := mul_comm _ _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **Theorem 2.1(2a) (HK tail-tightness inequality for `-u^q` under finite `γ`).** -/
theorem hk_tail_tightness_ineq {τ a eps b M q δ : ℝ}
    (hτ : 0 < τ) (ha0 : 0 ≤ a) (haM : a ≤ M) (heps : 0 ≤ eps) (hb : 0 ≤ b)
    (hq0 : 0 < q)
    (hineq : (a - 2 * Real.sqrt (eps * a)) / (2 * τ) ≤ b ^ (1 - q) * a ^ q + δ) :
    a ≤ 2 * Real.sqrt (eps * M) + 2 * τ * b ^ (1 - q) * M ^ q + 2 * τ * δ := by
  have h1 : a - 2 * Real.sqrt (eps * a) ≤ (b ^ (1 - q) * a ^ q + δ) * (2 * τ) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp hineq
  have hsq : Real.sqrt (eps * a) ≤ Real.sqrt (eps * M) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left haM heps)
  have hpow : a ^ q ≤ M ^ q := Real.rpow_le_rpow ha0 haM hq0.le
  have hbpow : 0 ≤ b ^ (1 - q) := Real.rpow_nonneg hb _
  have hba : b ^ (1 - q) * a ^ q ≤ b ^ (1 - q) * M ^ q :=
    mul_le_mul_of_nonneg_left hpow hbpow
  nlinarith

/-- **Theorem 2.1(2b) (SHK tail-tightness elementary inequalities).**
Verifies `(1 - a)^(-1/2) - 1 ≥ a/2` on `[0, 1)` and `arccos(x)²/2 - arccos(y)²/2 ≥ y - x`
on `[0, 1]`, yielding the normalized far-cut SHK tail bound. -/
theorem shk_tail_tightness_ineq {a x y : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    a / 2 ≤ (1 - a) ^ (-(1 / 2 : ℝ)) - 1 ∧
      y - x ≤ Real.arccos x ^ 2 / 2 - Real.arccos y ^ 2 / 2 := by
  constructor
  · have h1a : 0 < 1 - a := by linarith
    have hsq : (1 - a) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - a))⁻¹ := by
      rw [Real.rpow_neg h1a.le, ← Real.sqrt_eq_rpow]
    rw [hsq]
    have hs : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr h1a
    have hle : Real.sqrt (1 - a) ≤ 1 - a / 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith⟩
    have hmul : (1 + a / 2) * Real.sqrt (1 - a) ≤ 1 := by
      calc (1 + a / 2) * Real.sqrt (1 - a)
          ≤ (1 + a / 2) * (1 - a / 2) := mul_le_mul_of_nonneg_left hle (by linarith)
        _ = 1 - a ^ 2 / 4 := by ring
        _ ≤ 1 := by nlinarith
    have hinv : 1 + a / 2 ≤ (Real.sqrt (1 - a))⁻¹ :=
      (le_inv_mul_iff₀ hs).mpr (by linarith) |>.trans_eq (mul_one _)
    linarith
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    let G : ℝ → ℝ := fun t => Real.arccos t ^ 2 / 2 + t
    have hcont : ContinuousOn G (Icc x y) :=
      ((Real.continuous_arccos.pow 2).div_const 2 |>.add continuous_id).continuousOn
    have hderiv : ∀ t ∈ Ioo x y, HasDerivAt G (-Real.arccos t / Real.sqrt (1 - t ^ 2) + 1) t := by
      intro t ht
      have ht1 : t ≠ 1 := (ht.2.trans_le hy1).ne
      have htm1 : t ≠ -1 := by linarith [ht.1, hx0]
      have ha := Real.hasDerivAt_arccos htm1 ht1
      have hsq : HasDerivAt (fun s => Real.arccos s ^ 2 / 2)
          (Real.arccos t * (-(Real.sqrt (1 - t ^ 2))⁻¹)) t := by
        exact ((ha.pow 2).div_const 2).congr_deriv (by ring)
      exact (hsq.add (hasDerivAt_id t)).congr_deriv (by ring)
    have hnonpos : ∀ t ∈ Ioo x y, -Real.arccos t / Real.sqrt (1 - t ^ 2) + 1 ≤ 0 := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx0, hy1]
      have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
      have hsin : Real.sin (Real.arccos t) = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
      have hle : Real.sqrt (1 - t ^ 2) ≤ Real.arccos t := by
        rw [← hsin]
        exact Real.sin_le (Real.arccos_nonneg t)
      rw [neg_div, neg_add_le_iff_le_add, add_zero, one_le_div hsq]
      exact hle
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y) hcont
      (fun t ht => (hderiv t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
      (fun t ht => hnonpos t (by simpa only [interior_Icc] using ht))
    have hGyx : G y ≤ G x := hanti (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
    dsimp only [G] at hGyx
    linarith

/-! ## Part 3: Additive Confining Potential `𝓔_{q, V}` — Young Coercivity, Cone Hessian & PDE Bounds -/

/-- **Lemma 3.1(1a) (Pointwise Young coercivity for `-c^q + W c`).** -/
theorem young_negPower_lower_bound {q W c : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW : 0 < W) (hc : 0 ≤ c) :
    -((1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) ≤ -(c ^ q) + W * c :=
  EVIPaper.E6.young_negPower_lower_bound hq0 hq1 hW hc

/-- **Lemma 3.1(1b) (Exact equality at the global equilibrium `ρ_∞ = (q / W)^{1/(1-q)}`).** -/
theorem young_negPower_eq_at_equilib {q W : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hW : 0 < W) :
    let cstar := (q / W) ^ (1 / (1 - q));
    -(cstar ^ q) + W * cstar = -((1 - q) * q ^ (q / (1 - q)) * W ^ (-(q / (1 - q)))) :=
  EVIPaper.E6.young_negPower_eq_at_equilib hq0 hq1 hW

/-- **Lemma 3.1(2a) (Exact cone-geodesic second variation for `r² V(x)`).**
Along `ẋ = v`, `ṙ = a r`, `ẍ = -2 a v`, `r̈ = r |v|²`, the excess
`(r² V)'' - λ_V (ṙ² + r² |v|²)` equals `r² ((D²V + (2V - λ_V)I)[v,v] + 2 a ⟨∇V, v⟩ + (2V - λ_V) a²)`. -/
theorem cone_potential_second_deriv (r V lam gV d2V v2 a : ℝ) :
    let dr := a * r
    let ddr := r * v2
    let d2_r2V := 2 * (dr ^ 2 + r * ddr) * V + 4 * r * dr * gV + r ^ 2 * d2V + r ^ 2 * (-2 * a * gV)
    d2_r2V - lam * (dr ^ 2 + r ^ 2 * v2) =
      r ^ 2 * ((d2V + (2 * V - lam) * v2) + 2 * a * gV + (2 * V - lam) * a ^ 2) :=
  EVIPaper.E6.cone_potential_second_deriv r V lam gV d2V v2 a

/-- **Lemma 3.1(2b) (Exact global cone `2α`-convexity of `V(x) = α + β(1 + |x|²)^{m/2}` for ALL `m ≥ 0`!).**
Verifies nonnegativity of the tangential eigenvalue AND of the full radial 2×2 quadratic form
of `𝓗_V(x) - 2α I` for EVERY `r ≥ 0`, `m ≥ 0`, `β ≥ 0`, `α ∈ ℝ`. -/
theorem smooth_power_potential_cone_convex {r m α β : ℝ}
    (_hr : 0 ≤ r) (hm : 0 ≤ m) (hβ : 0 ≤ β) :
    let S := 1 + r ^ 2
    let V := α + β * S ^ (m / 2)
    let Vp := β * m * r * S ^ (m / 2 - 1)
    let Vpp := β * m * S ^ (m / 2 - 2) * ((m - 1) * r ^ 2 + 1)
    let tang := β * m * S ^ (m / 2 - 1) + (2 * V - 2 * α)
    0 ≤ tang ∧
      ∀ v_rad a : ℝ,
        0 ≤ (Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2 :=
  EVIPaper.E6.smooth_power_potential_cone_convex_scalar _hr hm hβ

/-- **Lemma 3.1(2c) (Exact global cone `2α`-convexity of `V(x) = α + β |x|^m` for all `m ≥ 2`).** -/
theorem power_potential_cone_convex {r m α β : ℝ}
    (hr : 0 < r) (hm : 2 ≤ m) (hβ : 0 ≤ β) :
    let V := α + β * r ^ m
    let Vp := β * m * r ^ (m - 1)
    let Vpp := β * m * (m - 1) * r ^ (m - 2)
    0 ≤ β * m * r ^ (m - 2) + (2 * V - 2 * α) ∧
      ∀ v_rad a : ℝ,
        0 ≤ (Vpp + 2 * V - 2 * α) * v_rad ^ 2 + 2 * Vp * v_rad * a + (2 * V - 2 * α) * a ^ 2 :=
  EVIPaper.E6.power_potential_cone_convex_scalar hr hm hβ

/-- **Theorem 3.1 (Step 1a — Exact PDE cancellation miracle in `z = ρ^{q-1} - V/q`).**
At any point where `∇h = (1/q) ∇V` and `Δh ≤ (1/q) ΔV`, ALL gradient and Laplacian terms
cancel identically, leaving `∂_t z ≤ -4 q (1 - q) h z`! -/
theorem pde_z_cancellation {q h V lapV gradV2 lap_h : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hh : 0 < h) (hlap : lap_h ≤ lapV / q) :
    let dt_h := q * (1 - q) * h * lap_h - q * (gradV2 / q ^ 2) + (gradV2 / q)
      + (1 - q) * (4 * V - lapV) * h - 4 * q * (1 - q) * h ^ 2
    dt_h ≤ -4 * q * (1 - q) * h * (h - V / q) := by
  intro dt_h
  have h1q : 0 < 1 - q := by linarith
  have hexact :
      dt_h - (-4 * q * (1 - q) * h * (h - V / q)) = q * (1 - q) * h * (lap_h - lapV / q) := by
    dsimp only [dt_h]
    field_simp [hq0.ne']
    ring
  have hneg : q * (1 - q) * h * (lap_h - lapV / q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlap)
  linarith

/-- **Theorem 3.1 (Step 1b — Universal Riccati ODE instant-creation bound).**
If `z : ℝ → ℝ` is continuous on `[0, T]` and differentiable on `(0, T)` with
`z'(t) ≤ -c * z(t)^2` (`c > 0`) whenever `z(t) > 0`, then `z(t) ≤ 1 / (c * t)` for all
`t ∈ (0, T]`. Applied to `z = (z_max - A₀⁺/q)₊` with `c = 4q(1-q)`, this yields the
`R`-independent lower bound `ρ(t, x) ≥ ((V(x) + A₀⁺)/q + 1/(4q(1-q)t))^{-1/(1-q)}`. -/
theorem pde_instant_creation_lower_bound {z z' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c) (_hT : 0 < T)
    (hcont : ContinuousOn z (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hode : ∀ t ∈ Ioo 0 T, 0 < z t → z' t ≤ -c * (z t) ^ 2) :
    ∀ t ∈ Ioc 0 T, z t ≤ 1 / (c * t) := by
  intro t ht
  by_contra hgt
  push Not at hgt
  have hzt_pos : 0 < z t := lt_trans (by positivity [ht.1]) hgt
  let S : Set ℝ := {s ∈ Icc 0 t | z s ≤ 0} ∪ {0}
  have hS_ne : S.Nonempty := ⟨0, Or.inr rfl⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.elim (fun h => h.1.2) (fun h => by rw [h]; exact ht.1.le)⟩
  let s0 : ℝ := sSup S
  have hs0_ge : 0 ≤ s0 := le_csSup hS_bdd (Or.inr rfl)
  have hs0_le : s0 ≤ t := csSup_le hS_ne (fun s hs => hs.elim (fun h => h.1.2) (fun h => by rw [h]; exact ht.1.le))
  have hpos_on : ∀ s ∈ Ioc s0 t, 0 < z s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := Or.inl ⟨⟨hs0_ge.trans hs.1.le, hs.2⟩, hle⟩
    exact not_le_of_gt hs.1 (le_csSup hS_bdd hsS)
  have hs0_lt : s0 < t := by
    by_contra heq
    have hs0_eq : s0 = t := le_antisymm hs0_le (not_lt.mp heq)
    have hcont_t : ContinuousWithinAt z (Icc 0 T) t := hcont t ⟨ht.1.le, ht.2⟩
    have hnhds : {s | 0 < z s} ∈ 𝓝[Icc 0 T] t := hcont_t.eventually (Ioi_mem_nhds hzt_pos)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let δ' : ℝ := min (δ / 2) (t / 2)
    have hδ'pos : 0 < δ' := lt_min (by positivity) (by linarith [ht.1])
    have hbd : ∀ s ∈ S, s ≤ t - δ' := by
      intro s hs
      rcases hs with ⟨⟨hs0', hst⟩, hzs⟩ | rfl
      · by_contra hgt'
        push Not at hgt'
        have hdist : s ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
          have : δ' ≤ δ / 2 := min_le_left _ _
          linarith
        exact not_lt_of_ge hzs (hδ ⟨hdist, ⟨hs0', hst.trans ht.2⟩⟩)
      · have : δ' ≤ t / 2 := min_le_right _ _
        linarith [ht.1]
    have := csSup_le hS_ne hbd
    linarith
  let g : ℝ → ℝ := fun s => (c * z s)⁻¹ - s
  have hg_mono : ∀ a ∈ Ioo s0 t, g a ≤ g t := by
    intro a ha
    have hsub : Icc a t ⊆ Icc 0 T := fun s hs =>
      ⟨hs0_ge.trans (ha.1.le.trans hs.1), hs.2.trans ht.2⟩
    have hg_cont : ContinuousOn g (Icc a t) := by
      refine ContinuousOn.sub ?_ continuousOn_id
      refine (continuousOn_const.mul (hcont.mono hsub)).inv₀ ?_
      intro s hs
      exact (mul_pos hc (hpos_on s ⟨ha.1.trans_le hs.1, hs.2⟩)).ne'
    have hg_deriv : ∀ s ∈ Ioo a t, HasDerivAt g (-(z' s) / (c * z s ^ 2) - 1) s := by
      intro s hs
      have hs0T : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs0_ge (ha.1.trans hs.1), hs.2.trans_le ht.2⟩
      have hzs : 0 < z s := hpos_on s ⟨ha.1.trans hs.1, hs.2.le⟩
      have h1 : HasDerivAt (fun r => c * z r) (c * z' s) s := (hderiv s hs0T).const_mul c
      have h2 : HasDerivAt (fun r => (c * z r)⁻¹) (-(c * z' s) / (c * z s) ^ 2) s :=
        h1.inv (mul_pos hc hzs).ne'
      exact (h2.sub (hasDerivAt_id s)).congr_deriv (by field_simp [hc.ne', hzs.ne'])
    have hnonneg : ∀ s ∈ Ioo a t, 0 ≤ -(z' s) / (c * z s ^ 2) - 1 := by
      intro s hs
      have hs0T : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt hs0_ge (ha.1.trans hs.1), hs.2.trans_le ht.2⟩
      have hzs : 0 < z s := hpos_on s ⟨ha.1.trans hs.1, hs.2.le⟩
      have hde := hode s hs0T hzs
      have hden : 0 < c * z s ^ 2 := by positivity
      rw [sub_nonneg, one_le_div hden]
      linarith
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hg_cont
      (fun s hs => (hg_deriv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
      (fun s hs => hnonneg s (by simpa only [interior_Icc] using hs))
    exact hmono (left_mem_Icc.mpr ha.2.le) (right_mem_Icc.mpr ha.2.le) ha.2.le
  have hgt_neg : g t < 0 := by
    dsimp only [g]
    rw [← one_div]
    have h1 : 1 / (c * z t) < t := by
      rw [div_lt_iff₀ (mul_pos hc hzt_pos)]
      have h2 := (div_lt_iff₀ (mul_pos hc ht.1)).mp hgt
      nlinarith
    linarith
  rcases eq_or_lt_of_le hs0_ge with hs0_zero | hs0_pos
  · have hs0_eq0 : s0 = 0 := hs0_zero.symm
    let a : ℝ := min (t / 2) (-g t / 2)
    have ha_pos : 0 < a := lt_min (by linarith [ht.1]) (by linarith)
    have ha_lt : a < t := (min_le_left _ _).trans_lt (by linarith [ht.1])
    have hle := hg_mono a ⟨by rw [hs0_eq0]; exact ha_pos, ha_lt⟩
    have hza : 0 < z a := hpos_on a ⟨by rw [hs0_eq0]; exact ha_pos, ha_lt.le⟩
    have hga : -a < g a := by
      dsimp only [g]
      have : 0 < (c * z a)⁻¹ := by positivity
      linarith
    have ha_le : a ≤ -g t / 2 := min_le_right _ _
    linarith
  · have hzs0_le : z s0 ≤ 0 := by
      by_contra hpos0
      push Not at hpos0
      have hcont_s0 : ContinuousWithinAt z (Icc 0 T) s0 :=
        hcont s0 ⟨hs0_ge, hs0_le.trans ht.2⟩
      have hnhds : {s | 0 < z s} ∈ 𝓝[Icc 0 T] s0 := hcont_s0.eventually (Ioi_mem_nhds hpos0)
      obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      let δ' : ℝ := min (δ / 2) (s0 / 2)
      have hδ'pos : 0 < δ' := lt_min (by positivity) (by linarith)
      have hbd : ∀ s ∈ S, s ≤ s0 - δ' := by
        intro s hs
        rcases hs with ⟨⟨hs0', hst⟩, hzs⟩ | rfl
        · by_contra hgt'
          push Not at hgt'
          have hle_s0 : s ≤ s0 := le_csSup hS_bdd (Or.inl ⟨⟨hs0', hst⟩, hzs⟩)
          have hdist : s ∈ Metric.ball s0 δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_s0)]
            have : δ' ≤ δ / 2 := min_le_left _ _
            linarith
          exact not_lt_of_ge hzs (hδ ⟨hdist, ⟨hs0', hst.trans ht.2⟩⟩)
        · have : δ' ≤ s0 / 2 := min_le_right _ _
          linarith
      have := csSup_le hS_ne hbd
      linarith
    have hcont_s0 : ContinuousWithinAt z (Icc 0 T) s0 := hcont s0 ⟨hs0_ge, hs0_le.trans ht.2⟩
    have hsmall : {a | z a < 1 / (c * t)} ∈ 𝓝[Icc 0 T] s0 :=
      hcont_s0.eventually (Iio_mem_nhds (hzs0_le.trans_lt (by positivity [ht.1])))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hsmall
    let a : ℝ := s0 + min (δ / 2) ((t - s0) / 2)
    have ha_gt : s0 < a := by
      dsimp only [a]; linarith [lt_min (by positivity : 0 < δ / 2) (by linarith : 0 < (t - s0) / 2)]
    have ha_lt : a < t := by
      dsimp only [a]; linarith [min_le_right (δ / 2) ((t - s0) / 2)]
    have ha_mem : a ∈ Icc 0 T := ⟨hs0_ge.trans ha_gt.le, ha_lt.le.trans ht.2⟩
    have ha_dist : a ∈ Metric.ball s0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha_gt.le)]
      dsimp only [a]; linarith [min_le_left (δ / 2) ((t - s0) / 2)]
    have hza_lt : z a < 1 / (c * t) := hδ ⟨ha_dist, ha_mem⟩
    have hza_pos : 0 < z a := hpos_on a ⟨ha_gt, ha_lt.le⟩
    have hga_pos : 0 < g a := by
      dsimp only [g]
      rw [← one_div]
      have h1 : t < 1 / (c * z a) := by
        rw [lt_div_iff₀ (mul_pos hc hza_pos)]
        have h2 := (lt_div_iff₀ (mul_pos hc ht.1)).mp hza_lt
        nlinarith
      linarith
    have hle := hg_mono a ⟨ha_gt, ha_lt⟩
    linarith

/-- **Theorem 3.1 (Step 3a — Gronwall mass bound along ball exhaustion).** -/
theorem gronwall_mass_bound {m : ℝ → ℝ} {lam C0 K0 T : ℝ}
    (hC0 : 0 ≤ C0) (hK0 : 0 ≤ K0) (hT : 0 ≤ T)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hm_nn : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (hgron : ∀ t ∈ Icc 0 T,
      Real.exp (lam * t) * m t ≤
        m 0 + 2 * K0 * T * Real.exp (|lam| * T)
          + 2 * C0 * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * m s) :
    ∀ t ∈ Icc 0 T,
      m t ≤ Real.exp ((2 * C0 - lam) * t) * (m 0 + 2 * K0 * T * Real.exp (|lam| * T)) := by
  intro t ht
  let A : ℝ := m 0 + 2 * K0 * T * Real.exp (|lam| * T)
  let y : ℝ → ℝ := fun s => Real.exp (lam * s) * m s
  have hA : 0 ≤ A := add_nonneg (hm_nn 0 ⟨le_rfl, hT⟩) (by positivity)
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hm_cont
  let F : ℝ → ℝ := fun s => A + 2 * C0 * ∫ r in (0 : ℝ)..s, y r
  have hF_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt F (2 * C0 * y s) s := by
    intro s hs
    have hcont_at : ContinuousAt y s := hy_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hsm : StronglyMeasurableAtFilter y (𝓝 s) volume :=
      (hy_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint : IntervalIntegrable y volume 0 s :=
      (hy_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hI := intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
    exact (hI.const_mul (2 * C0)).const_add A
  let G : ℝ → ℝ := fun s => Real.exp (-(2 * C0) * s) * F s
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have hint : IntervalIntegrable y volume 0 T := hy_cont.intervalIntegrable_of_Icc hT
    have hcont_int := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    rwa [uIcc_of_le hT] at hcont_int
  have hG_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt G (Real.exp (-(2 * C0) * s) * (2 * C0 * (y s - F s))) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (-(2 * C0) * r))
        (-(2 * C0) * Real.exp (-(2 * C0) * s)) s := by
      have h1 : HasDerivAt (fun r => -(2 * C0) * r) (-(2 * C0)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(2 * C0))
      exact h1.exp.congr_deriv (by ring)
    exact (he.mul (hF_deriv s hs)).congr_deriv (by ring)
  have hG_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
    (fun s hs => (hG_deriv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self (by simpa only [interior_Icc] using hs)
      have hyF : y s ≤ F s := hgron s hs'
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith))
  have hGt : G t ≤ G 0 := hG_anti (left_mem_Icc.mpr hT) ht ht.1
  have hG0 : G 0 = A := by simp [G, F]
  rw [hG0] at hGt
  have hyt : y t ≤ F t := hgron t ht
  have hFt : F t ≤ Real.exp (2 * C0 * t) * A := by
    have h1 := mul_le_mul_of_nonneg_left hGt (Real.exp_pos (2 * C0 * t)).le
    dsimp only [G] at h1
    rw [← mul_assoc, ← Real.exp_add, show 2 * C0 * t + -(2 * C0) * t = 0 by ring,
      Real.exp_zero, one_mul] at h1
    exact h1
  have hmt : Real.exp (lam * t) * m t ≤ Real.exp (2 * C0 * t) * A := hyt.trans hFt
  have hmul := mul_le_mul_of_nonneg_left hmt (Real.exp_pos (-(lam * t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
    ← mul_assoc, ← Real.exp_add] at hmul
  convert hmul using 2
  ring

/-- **Theorem 3.1 (Step 3b — Tail-energy Young bound for truncation `P_R`).** -/
theorem tail_energy_young_bound {q V rho : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hV : 0 < V) (hrho : 0 ≤ rho) :
    rho ^ q - V * rho ≤ (1 - q) * q ^ (q / (1 - q)) * V ^ (-(q / (1 - q))) :=
  EVIPaper.E6.tail_energy_young_bound hq0 hq1 hV hrho

/-! ## Part 4: SHK Confining-Potential Impossibility & Sublevel Radial Derivative Bound -/

/-- The scalar three-ball midpoint estimate of E6 (4.1) with constant potential averages. -/
theorem shk_confining_potential_impossible {E : ℝ → ℝ} {c0 E'c0 V1 V2 V3 lam : ℝ}
    (hc0 : 0 < c0)
    (hEdiff : HasDerivAt E E'c0 c0)
    (hEcont : ContinuousAt E (1 / 4))
    (hweak : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      let M := 1 - Real.sin eps ^ 2 / 2
      let pot_exc := Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2 + V3) / 2
        - (Real.cos eps ^ 2 * V1 + Real.sin eps ^ 2 * (V2 + V3) / 4) / M
      let int_exc := c0⁻¹ * (E (c0 * Real.cos eps ^ 2) - E (c0 * Real.cos eps ^ 2 / M))
        + Real.sin eps ^ 2 * (E 1 - 2 * E (1 / (4 * M)))
      lam / 8 * Real.arccos (Real.cos eps ^ 2) ^ 2 ≤ pot_exc + int_exc) :
    V1 ≤ (V2 + V3) / 2 - lam / 2 + 2 * (E 1 - 2 * E (1 / 4) - E'c0 / 2) := by
  exact EVIPaper.E6.shk_three_ball_midpoint_limit
    (V2_eps := fun _ ↦ V2) (V3_eps := fun _ ↦ V3) hc0 hEdiff hEcont
    tendsto_const_nhds tendsto_const_nhds hweak

/-- **Proposition 4.1 (Chord-to-arc sublevel radial derivative bound for `𝓔_{q, V}` on `𝓢_C`).**
On the planar sector, the chord measure `μ = r² ν` has `r² ∈ [1/2, 1]` (`a = r⁻² ∈ [1, 2]`),
chord energy `E_chord ≤ C + λ_V⁻ / 4`, and Young coercivity `I_V_chord / 2 ≤ E_chord + C0 + K0`.
Thus `I_V_arc = a * I_V_chord ≤ 4 (C + λ_V⁻ / 4 + C0 + K0)` and
`D_r 𝓔_{q,V}(ν) = -2 q I_q + 2 I_V_arc ≤ 8 (C + λ_V⁻ / 4 + C0 + K0)`. -/
theorem sublevel_radial_deriv_bound {q I_q I_V_chord a E_chord C lamV_neg C0 K0 : ℝ}
    (hq0 : 0 < q) (hIq : 0 ≤ I_q) (hIV : 0 ≤ I_V_chord)
    (_ha0 : 0 ≤ a) (ha2 : a ≤ 2)
    (hcoerc : (1 / 2 : ℝ) * I_V_chord ≤ E_chord + C0 + K0)
    (hchord : E_chord ≤ C + lamV_neg / 4) :
    -2 * q * I_q + 2 * (a * I_V_chord) ≤ 8 * (C + lamV_neg / 4 + C0 + K0) := by
  have h1 : I_V_chord ≤ 2 * (C + lamV_neg / 4 + C0 + K0) := by linarith
  have h2 : a * I_V_chord ≤ 2 * I_V_chord := by nlinarith
  nlinarith

/-- **Theorem 3.1 (Step 3a, sharpened uniform Gronwall mass bound; `codex`'s fix).**
If `exp(lam * t) * m(t) ≤ m(0) + 2 K0 ∫_0^t exp(lam * s) ds + 2 C0 ∫_0^t exp(lam * s) m(s) ds`
on `[0, T]` with `C0 ≥ 0`, `K0 ≥ 0`, `m ≥ 0` continuous, then for all `t ∈ [0, T]`,
`m(t) ≤ exp(max (2*C0 - lam) 0 * T) * (m(0) + 2*K0*T)`. -/
theorem gronwall_mass_bound_uniform {m : ℝ → ℝ} {lam C0 K0 T : ℝ}
    (hC0 : 0 ≤ C0) (hK0 : 0 ≤ K0) (hT : 0 ≤ T)
    (hm_cont : ContinuousOn m (Icc 0 T)) (hm_nn : ∀ t ∈ Icc 0 T, 0 ≤ m t)
    (hgron : ∀ t ∈ Icc 0 T,
      Real.exp (lam * t) * m t ≤
        m 0 + 2 * K0 * (∫ s in (0 : ℝ)..t, Real.exp (lam * s))
          + 2 * C0 * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * m s) :
    ∀ t ∈ Icc 0 T,
      m t ≤ Real.exp (max (2 * C0 - lam) 0 * T) * (m 0 + 2 * K0 * T) := by
  intro t ht
  let y : ℝ → ℝ := fun s => Real.exp (lam * s) * m s
  have hy_cont : ContinuousOn y (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hm_cont
  have hexp_cont : ContinuousOn (fun s => Real.exp (lam * s)) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  let F : ℝ → ℝ := fun s => m 0 + 2 * K0 * (∫ r in (0 : ℝ)..s, Real.exp (lam * r))
    + 2 * C0 * ∫ r in (0 : ℝ)..s, y r
  have hF_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt F (2 * K0 * Real.exp (lam * s) + 2 * C0 * y s) s := by
    intro s hs
    have h1_int : IntervalIntegrable (fun r => Real.exp (lam * r)) volume 0 s :=
      (hexp_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have h1 : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, Real.exp (lam * r)) (Real.exp (lam * s)) s :=
      intervalIntegral.integral_hasDerivAt_right h1_int
        ((hexp_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hexp_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have h2_int : IntervalIntegrable y volume 0 s :=
      (hy_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have h2 : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, y r) (y s) s :=
      intervalIntegral.integral_hasDerivAt_right h2_int
        ((hy_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hy_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    exact (((h1.const_mul (2 * K0)).const_add (m 0)).add (h2.const_mul (2 * C0))).congr_deriv (by ring)
  let G : ℝ → ℝ := fun s =>
    Real.exp (-(2 * C0) * s) * F s - 2 * K0 * ∫ r in (0 : ℝ)..s, Real.exp ((lam - 2 * C0) * r)
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hF_cont : ContinuousOn F (Icc 0 T) := by
      have hi1 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hexp_cont.intervalIntegrable_of_Icc hT)
        (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
      have hi2 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (hy_cont.intervalIntegrable_of_Icc hT)
        (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
      rw [uIcc_of_le hT] at hi1 hi2
      exact (continuousOn_const.add (continuousOn_const.mul hi1)).add (continuousOn_const.mul hi2)
    have h3_cont : ContinuousOn (fun r => Real.exp ((lam - 2 * C0) * r)) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hi3 := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
      (h3_cont.intervalIntegrable_of_Icc hT)
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    rw [uIcc_of_le hT] at hi3
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hF_cont).sub
      (continuousOn_const.mul hi3)
  have hG_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt G (Real.exp (-(2 * C0) * s) * (2 * C0 * (y s - F s))) s := by
    intro s hs
    have he : HasDerivAt (fun r => Real.exp (-(2 * C0) * r))
        (-(2 * C0) * Real.exp (-(2 * C0) * s)) s := by
      have h1 : HasDerivAt (fun r => -(2 * C0) * r) (-(2 * C0)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(2 * C0))
      exact h1.exp.congr_deriv (by ring)
    have h3_cont : ContinuousOn (fun r => Real.exp ((lam - 2 * C0) * r)) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have h3_int : IntervalIntegrable (fun r => Real.exp ((lam - 2 * C0) * r)) volume 0 s :=
      (h3_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have h3 : HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, Real.exp ((lam - 2 * C0) * r))
        (Real.exp ((lam - 2 * C0) * s)) s :=
      intervalIntegral.integral_hasDerivAt_right h3_int
        ((h3_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (h3_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hexp_mul : Real.exp (-(2 * C0) * s) * Real.exp (lam * s) = Real.exp ((lam - 2 * C0) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    exact ((he.mul (hF_deriv s hs)).sub (h3.const_mul (2 * K0))).congr_deriv (by
      linear_combination (2 * K0) * hexp_mul)
  have hG_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
    (fun s hs => (hG_deriv s (by simpa only [interior_Icc] using hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self (by simpa only [interior_Icc] using hs)
      have hyF : y s ≤ F s := hgron s hs'
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith))
  have hGt : G t ≤ G 0 := hG_anti (left_mem_Icc.mpr hT) ht ht.1
  have hG0 : G 0 = m 0 := by simp [G, F]
  rw [hG0] at hGt
  have hFt : Real.exp (-(2 * C0) * t) * F t ≤
      m 0 + 2 * K0 * ∫ r in (0 : ℝ)..t, Real.exp ((lam - 2 * C0) * r) := by
    dsimp only [G] at hGt; linarith
  have hmt : Real.exp ((lam - 2 * C0) * t) * m t ≤
      m 0 + 2 * K0 * ∫ r in (0 : ℝ)..t, Real.exp ((lam - 2 * C0) * r) := by
    have h1 := mul_le_mul_of_nonneg_left (hgron t ht) (Real.exp_pos (-(2 * C0) * t)).le
    have h2 : Real.exp (-(2 * C0) * t) * (Real.exp (lam * t) * m t) =
        Real.exp ((lam - 2 * C0) * t) * m t := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (h2 ▸ h1).trans hFt
  have hmul := mul_le_mul_of_nonneg_left hmt (Real.exp_pos ((2 * C0 - lam) * t)).le
  have hL : Real.exp ((2 * C0 - lam) * t) * (Real.exp ((lam - 2 * C0) * t) * m t) = m t := by
    rw [← mul_assoc, ← Real.exp_add, show (2 * C0 - lam) * t + (lam - 2 * C0) * t = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hL] at hmul
  have hint_bound : Real.exp ((2 * C0 - lam) * t) * ∫ r in (0 : ℝ)..t, Real.exp ((lam - 2 * C0) * r)
      ≤ Real.exp (max (2 * C0 - lam) 0 * T) * T := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∀ r ∈ Icc (0 : ℝ) t,
        Real.exp ((2 * C0 - lam) * t) * Real.exp ((lam - 2 * C0) * r)
          ≤ Real.exp (max (2 * C0 - lam) 0 * T) := by
      intro r hr
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heq : (2 * C0 - lam) * t + (lam - 2 * C0) * r = (2 * C0 - lam) * (t - r) := by ring
      rw [heq]
      have htr : 0 ≤ t - r := sub_nonneg.mpr hr.2
      have htrT : t - r ≤ T := by linarith [hr.1, ht.2]
      calc (2 * C0 - lam) * (t - r) ≤ max (2 * C0 - lam) 0 * (t - r) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) htr
        _ ≤ max (2 * C0 - lam) 0 * T := mul_le_mul_of_nonneg_left htrT (le_max_right _ _)
    have hi_lhs : IntervalIntegrable
        (fun r => Real.exp ((2 * C0 - lam) * t) * Real.exp ((lam - 2 * C0) * r)) volume 0 t :=
      (continuousOn_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc ht.1
    have hle := intervalIntegral.integral_mono_on ht.1 hi_lhs intervalIntegrable_const hcongr
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    calc ∫ r in (0 : ℝ)..t, Real.exp ((2 * C0 - lam) * t) * Real.exp ((lam - 2 * C0) * r)
        ≤ t * Real.exp (max (2 * C0 - lam) 0 * T) := hle
      _ ≤ T * Real.exp (max (2 * C0 - lam) 0 * T) :=
          mul_le_mul_of_nonneg_right ht.2 (Real.exp_pos _).le
      _ = Real.exp (max (2 * C0 - lam) 0 * T) * T := by ring
  have hm0_bound : Real.exp ((2 * C0 - lam) * t) * m 0 ≤
      Real.exp (max (2 * C0 - lam) 0 * T) * m 0 := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hm_nn 0 ⟨le_rfl, hT⟩)
    calc (2 * C0 - lam) * t ≤ max (2 * C0 - lam) 0 * t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1
      _ ≤ max (2 * C0 - lam) 0 * T := mul_le_mul_of_nonneg_left ht.2 (le_max_right _ _)
  calc m t ≤ Real.exp ((2 * C0 - lam) * t) * m 0
        + 2 * K0 * (Real.exp ((2 * C0 - lam) * t) * ∫ r in (0 : ℝ)..t, Real.exp ((lam - 2 * C0) * r)) := by
        linarith only [hmul]
    _ ≤ Real.exp (max (2 * C0 - lam) 0 * T) * m 0
        + 2 * K0 * (Real.exp (max (2 * C0 - lam) 0 * T) * T) := by
        gcongr
    _ = Real.exp (max (2 * C0 - lam) 0 * T) * (m 0 + 2 * K0 * T) := by ring

/-! ## Part 6: Scalar & Algebraic Cores of the Sublevel SHK Theory for `𝓔_{q, V}` -/

/-- **Proposition 4.1(2) (General-`V` sublevel `(SL)` linear growth bound).**
For any `V` bounded below by `-A0`, `W = V + C0 > 0` (`C0 > A0`), `m := -C0 - K0`, and
`lamc c := min 0 (lamV - 8 * (c + lamV_neg / 4 + C0 + K0) + 2 * C0)`:
1. `lamc` is antitone and `≤ 0`;
2. `0 ≤ -lamc c ≤ 8 * (c - m) + max 0 (-lamV + 2 * lamV_neg - 2 * C0)` for all `c ≥ m`. -/
theorem shk_linear_sublevel_constant {lamV lamV_neg C0 K0 : ℝ} :
    let m : ℝ := -C0 - K0
    let lamc : ℝ → ℝ := fun c => min 0 (lamV - 8 * (c + lamV_neg / 4 + C0 + K0) + 2 * C0)
    let K1 : ℝ := max 0 (-lamV + 2 * lamV_neg - 2 * C0)
    Antitone lamc ∧ (∀ c, lamc c ≤ 0) ∧ (0 ≤ K1) ∧
    (∀ c ≥ m, -lamc c ≤ 8 * (c - m) + K1) := by
  intro m lamc K1
  refine ⟨fun c₁ c₂ hle => min_le_min le_rfl (by linarith), fun c => min_le_left _ _,
    le_max_left _ _, fun c hc => ?_⟩
  dsimp only [lamc, K1, m]
  rcases le_total 0 (lamV - 8 * (c + lamV_neg / 4 + C0 + K0) + 2 * C0) with h | h
  · rw [min_eq_left h, neg_zero]
    have : 0 ≤ max 0 (-lamV + 2 * lamV_neg - 2 * C0) := le_max_left _ _
    linarith
  · rw [min_eq_right h]
    have : -lamV + 2 * lamV_neg - 2 * C0 ≤ max 0 (-lamV + 2 * lamV_neg - 2 * C0) := le_max_right _ _
    linarith

/-- **Theorem 4.4 (Step 1a — Uniform `R`-independent bounds on the nonlocal chemical mean `Φ̄`).**
For any probability density on `B_R` with energy `E = -I_q + I_V ∈ [-C0 - K0, C]` (`0 < q < 1`,
`I_q ≥ 0`) and Young moment bound `(1/2)(I_V + C0) ≤ C + C0 + K0`, the nonlocal mean
`Phi_bar := -q * I_q + I_V` obeys `-C0 - K0 ≤ Phi_bar ≤ 2*(C + C0 + K0) - C0`. -/
theorem shk_nonlocal_phi_bar_bounds {q I_q I_V C C0 K0 : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hIq : 0 ≤ I_q)
    (hE_lo : -C0 - K0 ≤ -I_q + I_V)
    (hW_hi : (1 / 2 : ℝ) * (I_V + C0) ≤ C + C0 + K0) :
    -C0 - K0 ≤ -q * I_q + I_V ∧ -q * I_q + I_V ≤ 2 * (C + C0 + K0) - C0 := by
  constructor <;> nlinarith

/-- **Theorem 4.4 (Step 1b — Universal `R`-independent SHK instant-creation Riccati bound).**
For `0 < q < 1`, if `y(t) := (-(C0 + K0) - Φ_min(t))_+` obeys `y'(t) ≤ -4(1-q) y(t)²` on `(0, T]`,
then `y(t) ≤ 1/(4(1-q)t)` on `(0, T]`, so wherever `Φ(t, x) = -q ρ^{q-1} + V ≥ -(C0 + K0) - y(t)`
with `V + C0 + K0 > 0` and `ρ > 0`, one has
`ρ ≥ (q / (V + C0 + K0 + 1 / (4*(1-q)*t))) ^ (1/(1-q))`. -/
theorem shk_instant_creation_lower_bound {q C0 K0 V rho t T : ℝ} {y y' : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T) (ht : t ∈ Ioc (0 : ℝ) T)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt y (y' s) s)
    (hy_ode : ∀ s ∈ Ioo 0 T, 0 < y s → y' s ≤ -(4 * (1 - q)) * y s ^ 2)
    (hW : 0 < V + C0 + K0) (hrho : 0 < rho)
    (hPhi : -(C0 + K0) - y t ≤ -q * rho ^ (q - 1) + V) :
    (q / (V + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤ rho := by
  have hc : 0 < 4 * (1 - q) := by linarith
  have hyt : y t ≤ 1 / (4 * (1 - q) * t) :=
    pde_instant_creation_lower_bound hc hT hy_cont hy_deriv hy_ode t ht
  have hden_pos : 0 < V + C0 + K0 + 1 / (4 * (1 - q) * t) := by
    have : 0 < 1 / (4 * (1 - q) * t) := div_pos one_pos (mul_pos hc ht.1)
    linarith
  have hq_le : q * rho ^ (q - 1) ≤ V + C0 + K0 + 1 / (4 * (1 - q) * t) := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrpow_inv : rho ^ (q - 1) = (rho ^ (1 - q))⁻¹ := by
    rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg hrho.le]
  have h1 : q / (V + C0 + K0 + 1 / (4 * (1 - q) * t)) ≤ rho ^ (1 - q) := by
    rw [div_le_iff₀ hden_pos]
    rw [hrpow_inv] at hq_le
    have hmul := mul_le_mul_of_nonneg_right hq_le (Real.rpow_pos_of_pos hrho (1 - q)).le
    rw [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hrho (1 - q)).ne', mul_one] at hmul
    linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / (1 - q))
  rw [← Real.rpow_mul hrho.le, mul_one_div_cancel h1q.ne', Real.rpow_one] at h2
  exact h2

/-- **Theorem 4.4 (Step 3 — Normalized truncation energy comparison for `𝓔_{q, V}` on `SHK`).**
If `a ∈ [0, 1/2]` is the tail mass outside `B_R`, `I_q_in ≥ 0`, `I_V_in ≤ 2 D` (`D ≥ 0`), then
`(-(1-a)^{-q} I_q_in + (1-a)^{-1} I_V_in) - (-I_q_in - I_q_out + I_V_in + I_V_out) ≤ 4 D a + (I_q_out - I_V_out)`. -/
theorem shk_truncation_energy_bound {q a I_q_in I_q_out I_V_in I_V_out D : ℝ}
    (hq0 : 0 < q) (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2)
    (hIq_in : 0 ≤ I_q_in) (hIV_in : I_V_in ≤ 2 * D) (hD : 0 ≤ D) :
    (-(1 - a) ^ (-q) * I_q_in + (1 - a)⁻¹ * I_V_in) - (-I_q_in - I_q_out + I_V_in + I_V_out)
      ≤ 4 * D * a + (I_q_out - I_V_out) := by
  have h1ma_pos : 0 < 1 - a := by linarith
  have h1ma_le : 1 - a ≤ 1 := by linarith
  have hpow_ge : 1 ≤ (1 - a) ^ (-q) := by
    rw [Real.rpow_neg h1ma_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos h1ma_pos q)]
    exact Real.rpow_le_one h1ma_pos.le h1ma_le hq0.le
  have hIq_drop : -((1 - a) ^ (-q) - 1) * I_q_in ≤ 0 := by nlinarith
  have hfrac : (1 - a)⁻¹ - 1 = a / (1 - a) := by
    field_simp [h1ma_pos.ne']; ring
  have hfrac_le : a / (1 - a) ≤ 2 * a := by
    rw [div_le_iff₀ h1ma_pos]; nlinarith
  have hIV_bound : ((1 - a)⁻¹ - 1) * I_V_in ≤ 4 * D * a := by
    rw [hfrac]
    have hnn : 0 ≤ a / (1 - a) := div_nonneg ha0 h1ma_pos.le
    calc (a / (1 - a)) * I_V_in ≤ (a / (1 - a)) * (2 * D) := mul_le_mul_of_nonneg_left hIV_in hnn
      _ ≤ (2 * a) * (2 * D) := mul_le_mul_of_nonneg_right hfrac_le (by linarith)
      _ = 4 * D * a := by ring
  linarith

/-- **Section 4.3 `(A3)` core — Elementary transport-growth slope bound for `C¹` positive densities.**
For any growth factor `q̃ ≥ 0`, transport distance `r ≥ 0`, and `M ≥ 0`, `L ≥ 0`, setting
`c := 1 + q̃² - 2 q̃ cos(min r (π/2)) ≥ 0`:
`q̃² * min (2 M) (L r) ≤ (√2 * π * L) * √c + (8 M) * c` (for `q̃ ≤ 2` and `r < π/2` using
`r ≤ π sin(r/2)`, and for `q̃ > 2` or `r ≥ π/2` using `q̃² ≤ 4 c`). -/
theorem shk_c1_slope_algebraic_bound {qt r M L : ℝ}
    (hqt : 0 ≤ qt) (hr : 0 ≤ r) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    let c : ℝ := 1 + qt ^ 2 - 2 * qt * Real.cos (min r (Real.pi / 2))
    0 ≤ c ∧ qt ^ 2 * min (2 * M) (L * r) ≤ (Real.sqrt 2 * Real.pi * L) * Real.sqrt c + (8 * M) * c := by
  intro c
  have hcos_le : Real.cos (min r (Real.pi / 2)) ≤ 1 := Real.cos_le_one _
  have hc_nn : 0 ≤ c := by
    dsimp only [c]
    have : (1 - qt) ^ 2 ≤ 1 + qt ^ 2 - 2 * qt * Real.cos (min r (Real.pi / 2)) := by nlinarith
    linarith [sq_nonneg (1 - qt)]
  refine ⟨hc_nn, ?_⟩
  by_cases hbig : 2 < qt
  · have hq2_le : qt ^ 2 ≤ 4 * c := by
      have h1 : (qt - 1) ^ 2 ≤ c := by dsimp only [c]; nlinarith
      nlinarith
    have hmin_le : min (2 * M) (L * r) ≤ 2 * M := min_le_left _ _
    have h1 : qt ^ 2 * min (2 * M) (L * r) ≤ (8 * M) * c := by
      calc qt ^ 2 * min (2 * M) (L * r) ≤ qt ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg qt)
        _ ≤ (4 * c) * (2 * M) := mul_le_mul_of_nonneg_right hq2_le (by linarith)
        _ = (8 * M) * c := by ring
    have hterm_nn : 0 ≤ (Real.sqrt 2 * Real.pi * L) * Real.sqrt c := by positivity
    linarith
  · push Not at hbig
    by_cases hfar : Real.pi / 2 ≤ r
    · have hcos0 : Real.cos (min r (Real.pi / 2)) = 0 := by
        rw [min_eq_right hfar, Real.cos_pi_div_two]
      have hq2_le : qt ^ 2 ≤ c := by dsimp only [c]; rw [hcos0]; linarith
      have hmin_le : min (2 * M) (L * r) ≤ 2 * M := min_le_left _ _
      have h1 : qt ^ 2 * min (2 * M) (L * r) ≤ (8 * M) * c := by
        calc qt ^ 2 * min (2 * M) (L * r) ≤ qt ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left hmin_le (sq_nonneg qt)
          _ ≤ c * (2 * M) := mul_le_mul_of_nonneg_right hq2_le (by linarith)
          _ ≤ (8 * M) * c := by nlinarith
      have hterm_nn : 0 ≤ (Real.sqrt 2 * Real.pi * L) * Real.sqrt c := by positivity
      linarith
    · push Not at hfar
      have hmin_r : min r (Real.pi / 2) = r := min_eq_left hfar.le
      have hc_id : c = (1 - qt) ^ 2 + 4 * qt * Real.sin (r / 2) ^ 2 := by
        dsimp only [c]; rw [hmin_r]
        have hcos2 := Real.cos_two_mul (r / 2)
        rw [show 2 * (r / 2) = r by ring] at hcos2
        have hsc := Real.sin_sq_add_cos_sq (r / 2)
        nlinarith
      have hsin_ge : r / Real.pi ≤ Real.sin (r / 2) := by
        have h := Real.mul_le_sin (show (0 : ℝ) ≤ r / 2 by linarith) (by linarith [Real.pi_pos])
        have heq : 2 / Real.pi * (r / 2) = r / Real.pi := by ring
        linarith
      have hsin_nn : 0 ≤ Real.sin (r / 2) := le_trans (div_nonneg hr Real.pi_pos.le) hsin_ge
      have h4qs : 4 * qt * Real.sin (r / 2) ^ 2 ≤ c := by
        rw [hc_id]; linarith [sq_nonneg (1 - qt)]
      have hsqrt_le : 2 * Real.sqrt qt * Real.sin (r / 2) ≤ Real.sqrt c := by
        have hsq : (2 * Real.sqrt qt * Real.sin (r / 2)) ^ 2 ≤ c := by
          calc (2 * Real.sqrt qt * Real.sin (r / 2)) ^ 2
              = 4 * (Real.sqrt qt) ^ 2 * Real.sin (r / 2) ^ 2 := by ring
            _ = 4 * qt * Real.sin (r / 2) ^ 2 := by rw [Real.sq_sqrt hqt]
            _ ≤ c := h4qs
        calc 2 * Real.sqrt qt * Real.sin (r / 2)
            = Real.sqrt ((2 * Real.sqrt qt * Real.sin (r / 2)) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt c := Real.sqrt_le_sqrt hsq
      have hqt_pow : qt ^ 2 ≤ 2 * Real.sqrt 2 * Real.sqrt qt := by
        have h1 : (qt ^ 2) ^ 2 ≤ (2 * Real.sqrt 2 * Real.sqrt qt) ^ 2 := by
          have hsq : (2 * Real.sqrt 2 * Real.sqrt qt) ^ 2 = 8 * qt := by
            calc (2 * Real.sqrt 2 * Real.sqrt qt) ^ 2
                = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt qt) ^ 2 := by ring
              _ = 4 * 2 * qt := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hqt]
              _ = 8 * qt := by ring
          rw [hsq]
          have : qt ^ 3 ≤ 8 := by nlinarith [sq_nonneg qt]
          nlinarith
        have hnn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt qt := by positivity
        nlinarith [sq_nonneg qt, hnn]
      have hr_le : r ≤ Real.pi * Real.sin (r / 2) := by
        have h := mul_le_mul_of_nonneg_left hsin_ge Real.pi_pos.le
        rwa [mul_div_cancel₀ r Real.pi_pos.ne'] at h
      have h1 : qt ^ 2 * min (2 * M) (L * r) ≤ (Real.sqrt 2 * Real.pi * L) * Real.sqrt c := by
        calc qt ^ 2 * min (2 * M) (L * r)
            ≤ qt ^ 2 * (L * r) := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg qt)
          _ ≤ (2 * Real.sqrt 2 * Real.sqrt qt) * (L * (Real.pi * Real.sin (r / 2))) := by
              exact mul_le_mul hqt_pow (mul_le_mul_of_nonneg_left hr_le hL) (mul_nonneg hL hr) (by positivity)
          _ = (Real.sqrt 2 * Real.pi * L) * (2 * Real.sqrt qt * Real.sin (r / 2)) := by ring
          _ ≤ (Real.sqrt 2 * Real.pi * L) * Real.sqrt c :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have hterm_nn : 0 ≤ (8 * M) * c := by positivity
      linarith

/-- **Theorem 4.4 (Step 2 — Exact HK-to-SHK geodesic tangent and chain-rule derivatives at `s = 0`).**
For `θ ∈ (0, π/2)`, the chord mass `M(s) = (1 - s)² + s² + 2s(1 - s) cos θ` and spherical parameter
`u(s) = arctan(s sin θ / (1 - s + s cos θ)) / θ` satisfy:
1. `M'(0) = 2(cos θ - 1)`;
2. `u'(0) = sin θ / θ`;
3. for any `g(t) = 1 - cos(ϑ(t))` and `h(t) = ϑ(t)² / 2` with `ϑ'(t) = d`, `h'(t) = (ϑ(t) / sin ϑ(t)) * g'(t)`. -/
theorem shk_tangent_chain_rule {θ d : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi / 2) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * Real.cos θ)
      (2 * (Real.cos θ - 1)) 0 ∧
    HasDerivAt (fun s : ℝ => Real.arctan (s * Real.sin θ / (1 - s + s * Real.cos θ)) / θ)
      (Real.sin θ / θ) 0 ∧
    θ * d = (θ / Real.sin θ) * (Real.sin θ * d) := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).pow 2
      exact h.congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).pow 2
      exact h.congr_deriv (by simp)
    have h3 : HasDerivAt (fun s : ℝ => 2 * s * (1 - s) * Real.cos θ) (2 * Real.cos θ) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)))).mul_const (Real.cos θ)
      exact h.congr_deriv (by simp)
    exact ((h1.add h2).add h3).congr_deriv (by ring)
  · have hnum : HasDerivAt (fun s : ℝ => s * Real.sin θ) (Real.sin θ) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const (Real.sin θ)
      exact h.congr_deriv (by simp)
    have hden : HasDerivAt (fun s : ℝ => 1 - s + s * Real.cos θ) (-1 + Real.cos θ) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (Real.cos θ))
      exact h.congr_deriv (by simp)
    have hq : HasDerivAt (fun s : ℝ => s * Real.sin θ / (1 - s + s * Real.cos θ)) (Real.sin θ) 0 := by
      have h := hnum.div hden (by norm_num : (1 - (0 : ℝ) + 0 * Real.cos θ) ≠ 0)
      exact h.congr_deriv (by simp)
    have hatan : HasDerivAt Real.arctan 1 (0 * Real.sin θ / (1 - 0 + 0 * Real.cos θ)) := by
      simpa using Real.hasDerivAt_arctan 0
    have hcomp := (hatan.comp 0 hq).div_const θ
    exact hcomp.congr_deriv (by ring)
  · field_simp [hsin_pos.ne']

end EVIPaper.Sec8.WeightedPower
