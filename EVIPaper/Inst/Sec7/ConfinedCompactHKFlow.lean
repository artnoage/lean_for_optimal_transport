module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Inst.Sec5.ConfinedEnergyTopology
public import EVIPaper.Inst.Sec5.ConfinedSubdomain
public import EVIPaper.Inst.Sec6.ConfinedResolvent
public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.LETFromCone
public import EVIPaper.Found.E.LETTargetVariation
public import EVIPaper.Found.E.ProfileMarginalComparison
public import EVIPaper.Found.E.LETOptimalDensities
public import EVIPaper.Found.E.TargetRadiusCompetitor
public import EVIPaper.Found.M.HomogeneousRestriction
public import EVIPaper.Found.M.ConvexSupport
public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Found.R.CellPreparation
public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureMinimisers
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.FiniteEnergyError
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.HKDensityIteration
public import EVIPaper.Sec5.HKSourceInsertion
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec5.RecoveryDensityClass
public import EVIPaper.Sec5.RegularSetInvariance
public import EVIPaper.Sec5.ResolventRecovery
public import EVIPaper.Inst.Sec5.AffineHKStep
public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Inst.Sec5.ActualCompactFlow
public import EVIPaper.Found.E.ClosedBallAuxiliaryUpperCap
import Mathlib.Tactic

/-!
# Compact-ball HK steps and flows for the confined negative-power energy

On compact spaces, the energy is finite on every measure. The minimizing
steps, recovery sequences, and time-dependent mass and moment estimates
apply to actual measures. On closed balls the general flow construction
uses a density horizon. An outward normal derivative on the ball boundary
gives the one-step upper bound for varying potentials. The ambient
weight integral controls the moment uniformly in the radius.

Proofs by antigravity. Canonical integration, constant-potential density bounds,
the source and target factors, profile comparisons and iteration of the one-step upper cap by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ## Part 1: Scalar One-Step Rational-to-Exponential Bounds (`[scalar]`) -/

/-- `[scalar]` Converts a rational lower density decay factor `a / (1 + L * τ) ^ k` (`k : ℕ`)
into the exponential lower bound `a * exp (-k * L * τ)`. -/
theorem oneStep_exp_of_rational_lower {a L τ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hτ : 0 ≤ τ) (k : ℕ) :
    a * Real.exp (-(k : ℝ) * L * τ) ≤ a / (1 + L * τ) ^ k := by
  have hx : 0 ≤ L * τ := mul_nonneg hL hτ
  have hbase : 1 + L * τ ≤ Real.exp (L * τ) := by
    simpa only [add_comm] using Real.add_one_le_exp (L * τ)
  have hpow : (1 + L * τ) ^ k ≤ Real.exp (L * τ) ^ k :=
    pow_le_pow_left₀ (by linarith) hbase k
  have hexp : Real.exp (-(k : ℝ) * L * τ) = (Real.exp (L * τ) ^ k)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [hexp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left ha (pow_pos (by linarith) k) hpow

/-- `[scalar]` Converts a rational upper density growth factor `b / (1 - U * τ) ^ k` (`k : ℕ`,
valid for `U * τ ≤ 1 / 2`) into the exponential upper bound `b * exp (2 * k * U * τ)`.
Covers both `k = 1` (auxiliary entropy-transport plan) and `k = 2` (Proposition 5.5). -/
theorem oneStep_exp_of_rational_upper {b U τ : ℝ} (hb : 0 ≤ b) (hU : 0 ≤ U) (hτ : 0 ≤ τ)
    (hsmall : U * τ ≤ 1 / 2) (k : ℕ) :
    b / (1 - U * τ) ^ k ≤ b * Real.exp (2 * (k : ℝ) * U * τ) := by
  have hx : 0 ≤ U * τ := mul_nonneg hU hτ
  have h := Sec2.one_le_one_sub_pow_mul_exp_pow hx hsmall k
  have hexp : Real.exp (2 * (U * τ)) ^ k = Real.exp (2 * (k : ℝ) * U * τ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at h
  have hden : 0 < (1 - U * τ) ^ k := pow_pos (by linarith) k
  apply (div_le_iff₀ hden).mpr
  have hmul := mul_le_mul_of_nonneg_left h hb
  nlinarith

/-! ## Part 2: Compact-Base Energy Decomposition, Domain, and Coercivity (`[on actual measures]`) -/

section CompactBase

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- `[on actual measures]` On a compact metric space `X` with finite reference `m`, `0 < q < 1`,
and continuous `V`, every admissible shift `C0` (`∀ x, 0 < V x + C0`) yields
`Integrable ((V + C0)^{-(q/(1-q))}) m`. -/
theorem confinedNegPowerEnergy_compact_shift_integrable
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hV : Continuous V) (hW_pos : ∀ x : X, 0 < V x + C0) :
    Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m := by
  have hcont : Continuous (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) :=
    (hV.add continuous_const).rpow_const fun x ↦ Or.inl (hW_pos x).ne'
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `[on actual measures]` Exact compact-base decomposition: on compact `X` with finite `m`,
`0 < q < 1`, and continuous `V`, EVERY `μ : HKMeasure X` integrates `V` and `ρ^q`, lies in
`dom (confinedNegPowerEnergy m q V)`, and satisfies
`confinedNegPowerEnergy m q V μ = relaxedEnergy (negPow q) hE m μ _ + potentialEnergy V μ`. -/
theorem confinedNegPowerEnergy_compact_eq_relaxed_add_potential
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (μ : HKMeasure X) :
    let hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
    Integrable V (μ.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ m x ^ q) m ∧
      μ ∈ dom (confinedNegPowerEnergy m q V) ∧
      confinedNegPowerEnergy m q V μ =
        relaxedEnergy (negPow q) hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) +
          potentialEnergy V μ := by
  intro hE
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : X, 0 < V x + C0 := fun x ↦ by
    have hbx : b ≤ V x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]
    linarith
  have hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    confinedNegPowerEnergy_compact_shift_integrable m hV hW_pos
  have hV_int : Integrable V (μ.toFiniteMeasure : Measure X) :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hρ_int, _, hdom, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := μ) hV_int
  refine ⟨hV_int, hρ_int, hdom, ?_⟩
  have hrel := relaxedEnergy_negPow_of_integrable m hq0 hq1 μ hρ_int
    (energyNegative_ne_top_of_finite_reference hE m μ)
  have hpot : potentialEnergy V μ = ((∫ x, V x ∂(μ.toFiniteMeasure : Measure X) : ℝ) : EReal) := by
    unfold potentialEnergy
    exact ite_eq_left hV_int
  rw [confinedNegPowerEnergy_of_dom m q V μ ⟨hV_int, hρ_int⟩, hrel, hpot, ← EReal.coe_add]
  congr 1
  ring

/-- `[on actual measures]` On compact `X` with finite `m`, `0 < q < 1`, and continuous `V`,
the effective domain of `confinedNegPowerEnergy m q V` is all of `HKMeasure X`. -/
theorem confinedNegPowerEnergy_compact_dom_eq_univ
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) :
    dom (confinedNegPowerEnergy m q V) = Set.univ := by
  ext μ
  simp only [mem_univ, iff_true]
  exact (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ).2.2.1

section SourceFactor
open EVIPaper.LogEntropyTransport

/-- Adding nonnegative mass on a compact base increases the confined negative-power
energy by at most the integral of the potential against the added measure. -/
theorem confinedNegPowerEnergy_compact_add_le (m : Measure X) [IsFiniteMeasure m]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (ν a : FiniteMeasure X) :
    (confinedNegPowerEnergy m q V ⟨ν + a⟩).toReal ≤
      (confinedNegPowerEnergy m q V ⟨ν⟩).toReal + ∫ x, V x ∂a.toMeasure := by
  obtain ⟨hVz, hρz, _⟩ := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ⟨ν + a⟩
  obtain ⟨hVν, hρν, _⟩ := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ⟨ν⟩
  have hVa : Integrable V a.toMeasure := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd := measureDensity_mono_ae (ν := ⟨ν⟩) (μ := ⟨ν + a⟩) m
    (show ν.toMeasure ≤ (ν + a).toMeasure from fun s ↦ le_self_add)
  have hi := integral_mono_ae hρν hρz
    (hd.mono fun x hx ↦ Real.rpow_le_rpow (measureDensity_nonneg ⟨ν⟩ m x) hx hq0.le)
  rw [confinedNegPowerEnergy_of_dom m q V ⟨ν + a⟩ ⟨hVz, hρz⟩,
    confinedNegPowerEnergy_of_dom m q V ⟨ν⟩ ⟨hVν, hρν⟩, EReal.toReal_coe, EReal.toReal_coe]
  change (∫ x, V x ∂(ν.toMeasure + a.toMeasure)) - _ ≤ _
  rw [integral_add_measure hVν hVa]
  linarith only [hi]

/-- The source and the first marginal of every optimal ordinary plan for an exact
confined HK minimizing step have the same null sets. In particular the source
factor is finite and strictly positive source-almost everywhere, including on singular mass. -/
theorem confinedNegPowerEnergy_compact_hk_source_factor_pos
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2)) :
    μ.toFiniteMeasure.toMeasure ≪ γ.toMeasure.fst ∧ γ.toMeasure.fst ≪ μ.toFiniteMeasure.toMeasure ∧
      ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, γ.toMeasure.fst.rnDeriv μ.toFiniteMeasure.toMeasure x ∈ Set.Ioo 0 ⊤ := by
  have hν := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν).2.2.1
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hV.continuousOn
  have hVm : ∀ x, V x ≤ C := fun x ↦ hC ⟨x, mem_univ x, rfl⟩
  have hsrc : μ.toFiniteMeasure.toMeasure ≪ γ.toMeasure.fst := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hzero
    apply null_unused_source_of_linear_insertion hτ hstep (confinedNegPowerEnergy_ne_bot m q V)
      hν hopt hA hzero
    refine ⟨C, fun r _ _ ↦ ?_⟩
    let a := μ.toFiniteMeasure.restrict A
    let z : HKMeasure X := ⟨ν.toFiniteMeasure + r ^ 2 • a⟩
    refine ⟨(confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV z).2.2.1, ?_⟩
    have h := confinedNegPowerEnergy_compact_add_le m hq0 hq1 hV ν.toFiniteMeasure (r ^ 2 • a)
    have hi := integral_mono (μ := a.toMeasure)
      (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const C) hVm
    rw [integral_const, smul_eq_mul] at hi
    change ∫ x, V x ∂a.toMeasure ≤ (a.mass : ℝ) * C at hi
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul, NNReal.coe_pow] at h
    have hscaled := mul_le_mul_of_nonneg_left hi (sq_nonneg (r : ℝ))
    linarith only [h, hscaled]
  have hf := (marginals_ac_of_objective_ne_top (hopt.trans_ne ENNReal.ofReal_ne_top)).1
  refine ⟨hsrc, hf, ?_⟩
  filter_upwards [Measure.rnDeriv_pos' hsrc,
    Measure.rnDeriv_lt_top γ.toMeasure.fst μ.toFiniteMeasure.toMeasure] with x hx hfin
  exact ⟨hx, hfin⟩

end SourceFactor

/-- `[on actual measures]` Compact-base global mass-linear lower bound and weighted `W`-moment
coercivity for `confinedNegPowerEnergy m q V` with any admissible shift `C0` (`∀ x, 0 < V x + C0`). -/
theorem confinedNegPowerEnergy_compact_lower_bound
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0) (μ : HKMeasure X) :
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    ((-C0 * (μ.toFiniteMeasure.mass : ℝ) - K0 : ℝ) : EReal) ≤ confinedNegPowerEnergy m q V μ ∧
      (1 / 2) * ∫ x, (V x + C0) ∂(μ.toFiniteMeasure : Measure X) ≤
        (confinedNegPowerEnergy m q V μ).toReal + C0 * (μ.toFiniteMeasure.mass : ℝ) + K0 := by
  intro K0
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hV_int : Integrable V (μ.toFiniteMeasure : Measure X) :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨_, _, hdom, hcoerc⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := μ) hV_int
  have hmass_eq : (μ.toFiniteMeasure : Measure X).real Set.univ = (μ.toFiniteMeasure.mass : ℝ) := by
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [hmass_eq] at hcoerc
  have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂(μ.toFiniteMeasure : Measure X) :=
    integral_nonneg fun x ↦ (hW_pos x).le
  have hcoe : ((confinedNegPowerEnergy m q V μ).toReal : EReal) = confinedNegPowerEnergy m q V μ :=
    EReal.coe_toReal hdom.ne (confinedNegPowerEnergy_ne_bot m q V μ)
  refine ⟨?_, by dsimp only [K0]; linarith⟩
  rw [← hcoe, EReal.coe_le_coe_iff]
  dsimp only [K0]
  linarith

/-! ## Part 3: Actual Compact Minimizing Steps, Schemes, and Step-Level Bounds (`[on actual measures]`) -/

/-- `[on actual measures]` Exact compact-base `HK` minimizing-step attainment for every `y : HKMeasure X`
and every `τ > 0` with `2 * C0 * τ < 1` (for any admissible shift `C0` with `∀ x, 0 < V x + C0`). -/
theorem confinedNegPowerEnergy_compact_exists_mmStep
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ) (hsmall : 2 * C0 * τ < 1) (y : HKMeasure X) :
    ∃ z : HKMeasure X, IsMMStep (confinedNegPowerEnergy m q V) τ y z := by
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hconf : Tendsto V (cocompact X) atTop := by
    rw [cocompact_eq_bot]
    exact tendsto_bot
  exact ⟨(confinedNegPowerEnergy_exists_mmStep m hq0 hq1 hV hW_pos hW_int hconf hτ hsmall y).choose,
    (confinedNegPowerEnergy_exists_mmStep m hq0 hq1 hV hW_pos hW_int hconf hτ hsmall y).choose_spec.1⟩

/-- `[on actual measures]` Uniform positive step cutoff `τe = 1 / (4 * max C0 0 + 1)` supplying
exact `HK` minimizing steps from every `y : HKMeasure X` on compact `X`. -/
theorem confinedNegPowerEnergy_compact_exists_uniform_mmStep
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0) :
    let τe : ℝ := 1 / (4 * max C0 0 + 1)
    0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure X,
      ∃ z : HKMeasure X, IsMMStep (confinedNegPowerEnergy m q V) τ y z := by
  intro τe
  have ha : 0 ≤ max C0 0 := le_max_right _ _
  have hden : 0 < 4 * max C0 0 + 1 := by linarith
  refine ⟨one_div_pos.mpr hden, fun {τ} hτ hle y ↦ ?_⟩
  have h1 : τ * (4 * max C0 0 + 1) ≤ 1 := (le_div_iff₀ hden).mp hle
  have hC0_le : C0 ≤ max C0 0 := le_max_left _ _
  have hsmall : 2 * C0 * τ < 1 := by
    have h2 : 2 * C0 * τ ≤ 2 * max C0 0 * τ := by nlinarith
    nlinarith
  exact confinedNegPowerEnergy_compact_exists_mmStep m hq0 hq1 hV hW_pos hτ hsmall y

/-- `[on actual measures]` **Core step-level bounds for every actual `HK` minimizing step
`IsMMStep (confinedNegPowerEnergy m q V) τ y z` on compact `X`.**
Proves energy descent, Euler metric-slope bound (`metricSlope φ z ≤ dist y z / τ < ⊤`),
zero-comparison mass bound (for the full range `2 * C0 * τ < 1`), weighted `W`-moment bound, and
the quadratic displacement estimates (analogue of `cp_recovery_displacement_hk` for `max C0 0 * τ ≤ 1 / 8`). -/
theorem confinedNegPowerEnergy_compact_mmStep_bounds
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ) (hsmall : 2 * C0 * τ < 1)
    {y z : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ y z) :
    let φ := confinedNegPowerEnergy m q V
    let a : ℝ := max C0 0
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let My : ℝ := y.toFiniteMeasure.mass
    let Mz : ℝ := z.toFiniteMeasure.mass
    (φ z ≤ φ y ∧ (φ z).toReal + dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal) ∧
      (metricSlope φ z ≤ ((dist y z / τ : ℝ) : EReal) ∧ metricSlope φ z < ⊤) ∧
      Mz ≤ (4 * My + 4 * (1 - 2 * C0 * τ) * τ * K0) / (1 - 2 * C0 * τ) ^ 2 ∧
      (1 / 2) * ∫ x, (V x + C0) ∂(z.toFiniteMeasure : Measure X) ≤ (φ y).toReal + C0 * Mz + K0 ∧
      (a * τ ≤ 1 / 8 →
        dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (Real.sqrt My + dist y z) ^ 2 + K0 ∧
        dist y z ^ 2 ≤ 4 * τ * ((φ y).toReal + 2 * a * My + K0)) := by
  intro φ a K0 My Mz
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hy_dom : y ∈ dom φ := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV y).2.2.1
  have hz_dom : z ∈ dom φ := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV z).2.2.1
  have hdesc : φ z ≤ φ y := hstep.energy_le hτ
  have hmin : (φ z).toReal + dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal := by
    simpa only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using
      hstep.toReal_le hbot hz_dom hy_dom
  have hslope : metricSlope φ z ≤ ((dist y z / τ : ℝ) : EReal) :=
    cp_euler_slope_step hbot hτ hstep hy_dom
  obtain ⟨hz_low, hz_W⟩ := confinedNegPowerEnergy_compact_lower_bound m hq0 hq1 hV hW_pos z
  have hz_low_real : -C0 * Mz - K0 ≤ (φ z).toReal := by
    have h := EReal.toReal_le_toReal hz_low (EReal.coe_ne_bot _) hz_dom.ne
    simpa only [EReal.toReal_coe] using h
  -- Zero-comparison mass bound via `hk_mass_bound_of_step_inequality`
  have hmass_z : Mz ≤ (4 * My + 4 * (1 - 2 * C0 * τ) * τ * K0) / (1 - 2 * C0 * τ) ^ 2 := by
    have h0_dom : (⟨0⟩ : HKMeasure X) ∈ dom φ :=
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ⟨0⟩).2.2.1
    have hzero_cmp := hstep.toReal_le hbot hz_dom h0_dom
    have hφ0 : (φ (⟨0⟩ : HKMeasure X)).toReal = 0 := by
      change (confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X)).toReal = 0
      rw [confinedNegPowerEnergy_zero m hq0 V]
      rfl
    have hd0 : dist y (⟨0⟩ : HKMeasure X) ^ 2 = My := by
      rw [HKMeasure.dist_eq_hkDistance, hkDistance_zero_right_sq, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal]
    rw [hφ0, zero_add, hd0] at hzero_cmp
    have hdist_mass : (Real.sqrt My - Real.sqrt Mz) ^ 2 ≤ dist y z ^ 2 := by
      simpa only [My, Mz, HKMeasure.dist_eq_hkDistance, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal] using sqrt_mass_sub_sq_le_hkDistance_sq y z
    have hdiv := div_le_div_of_nonneg_right hdist_mass (by positivity : (0 : ℝ) ≤ 2 * τ)
    exact hk_mass_bound_of_step_inequality y.toFiniteMeasure.mass.coe_nonneg
      z.toFiniteMeasure.mass.coe_nonneg hτ hsmall (by linarith)
  -- Weighted `W`-moment bound
  have hW_step : (1 / 2) * ∫ x, (V x + C0) ∂(z.toFiniteMeasure : Measure X) ≤
      (φ y).toReal + C0 * Mz + K0 := by
    have hnn : 0 ≤ dist y z ^ 2 / (2 * τ) := by positivity
    linarith
  refine ⟨⟨hdesc, hmin⟩, ⟨hslope, hslope.trans_lt (EReal.coe_lt_top _)⟩, hmass_z, hW_step, ?_⟩
  -- Displacement bounds for `a * τ ≤ 1 / 8`
  intro ha_small
  have ha_nn : 0 ≤ a := le_max_right _ _
  have hMy_nn : 0 ≤ My := y.toFiniteMeasure.mass.coe_nonneg
  have hMz_nn : 0 ≤ Mz := z.toFiniteMeasure.mass.coe_nonneg
  have hr_nn : 0 ≤ dist y z := dist_nonneg
  have hC0_a : -a * Mz - K0 ≤ (φ z).toReal := by
    have hle : C0 ≤ a := le_max_left _ _
    have hmul : -a * Mz ≤ -C0 * Mz := by nlinarith
    linarith
  have hroot : |Real.sqrt My - Real.sqrt Mz| ≤ dist y z := by
    simpa only [My, Mz, HKMeasure.dist_eq_hkDistance, ← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal] using abs_sqrt_mass_sub_le_hkDistance y z
  have hsize : Real.sqrt Mz ≤ Real.sqrt My + dist y z := by linarith [(abs_le.mp hroot).1]
  have hMz_le : Mz ≤ (Real.sqrt My + dist y z) ^ 2 := by
    simpa only [Real.sq_sqrt hMz_nn] using pow_le_pow_left₀ (Real.sqrt_nonneg Mz) hsize 2
  have hfirst : dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (Real.sqrt My + dist y z) ^ 2 + K0 := by
    linarith [mul_le_mul_of_nonneg_left hMz_le ha_nn]
  refine ⟨hfirst, ?_⟩
  have htwo : (Real.sqrt My + dist y z) ^ 2 ≤ 2 * My + 2 * dist y z ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt My - dist y z), Real.sq_sqrt hMy_nn]
  have hshort : dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal + a * (2 * My + 2 * dist y z ^ 2) + K0 := by
    linarith [mul_le_mul_of_nonneg_left htwo ha_nn]
  have hmul_tau := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp hshort
  have hcut := mul_le_mul_of_nonneg_right ha_small (sq_nonneg (dist y z))
  nlinarith

/-- `[on actual measures]` Existence of an infinite exact `HK` minimizing-movement scheme
`IsMMScheme (confinedNegPowerEnergy m q V) τ U` from every `y : HKMeasure X` on compact `X`, for
every `τ > 0` with `2 * C0 * τ < 1`. -/
theorem confinedNegPowerEnergy_compact_exists_scheme
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ) (hsmall : 2 * C0 * τ < 1) (y : HKMeasure X) :
    ∃ U : ℕ → HKMeasure X, U 0 = y ∧ IsMMScheme (confinedNegPowerEnergy m q V) τ U := by
  let φ := confinedNegPowerEnergy m q V
  have hy : y ∈ dom φ := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV y).2.2.1
  exact exists_scheme_of_invariant (K := dom φ) Subset.rfl
    (fun _ hx _ hs ↦ hs.mem_dom hτ hx)
    (fun z _ ↦ confinedNegPowerEnergy_compact_exists_mmStep m hq0 hq1 hV hW_pos hτ hsmall z) hy

/-- `[on actual measures]` **Multi-step bounds on any partial exact minimizing-movement scheme
`IsMMSchemeUpTo (confinedNegPowerEnergy m q V) τ N U` on compact `X`.**
Proves monotone energy, telescoping quadratic dissipation sum, Cauchy-Schwarz square-root mass
variation bound, and short-horizon uniform discrete mass bound. -/
theorem confinedNegPowerEnergy_compact_scheme_bounds
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {U : ℕ → HKMeasure X}
    (hU : IsMMSchemeUpTo (confinedNegPowerEnergy m q V) τ N U) :
    let φ := confinedNegPowerEnergy m q V
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    (∀ n ≤ N, φ (U n) ≤ φ (U 0)) ∧
      (∀ n ≤ N, ∑ k ∈ Finset.range n, dist (U k) (U (k + 1)) ^ 2 / (2 * τ) ≤
        (φ (U 0)).toReal - (φ (U n)).toReal) ∧
      (∀ n ≤ N,
        (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)) ^ 2 ≤
          2 * ((n : ℝ) * τ) * ((φ (U 0)).toReal - (φ (U n)).toReal)) ∧
      (∀ n ≤ N, 4 * max C0 0 * ((n : ℝ) * τ) ≤ 1 / 2 →
        ((U n).toFiniteMeasure.mass : ℝ) ≤
          4 * ((U 0).toFiniteMeasure.mass : ℝ) + 8 * ((n : ℝ) * τ) * ((φ (U 0)).toReal + K0)) := by
  intro φ K0
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hdom : ∀ k : ℕ, U k ∈ dom φ := fun k ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV (U k)).2.2.1
  have hmono : ∀ n ≤ N, φ (U n) ≤ φ (U 0) := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      have hlt : n < N := hn
      exact ((hU.step n hlt).energy_le hτ).trans (ih hlt.le)
  have hstep_drop : ∀ k < N,
      dist (U k) (U (k + 1)) ^ 2 / (2 * τ) ≤ (φ (U k)).toReal - (φ (U (k + 1))).toReal := by
    intro k hk
    have h := (hU.step k hk).toReal_le hbot (hdom (k + 1)) (hdom k)
    simp only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at h
    linarith
  have hsum : ∀ n ≤ N, ∑ k ∈ Finset.range n, dist (U k) (U (k + 1)) ^ 2 / (2 * τ) ≤
      (φ (U 0)).toReal - (φ (U n)).toReal := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < N := hn
      rw [Finset.sum_range_succ]
      linarith [ih hlt.le, hstep_drop n hlt]
  have hsqrt_diff : ∀ n ≤ N,
      (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)) ^ 2 ≤
        2 * ((n : ℝ) * τ) * ((φ (U 0)).toReal - (φ (U n)).toReal) := by
    intro n hn
    have htri : ∀ j : ℕ,
        |Real.sqrt ((U j).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)| ≤
          ∑ k ∈ Finset.range j, dist (U k) (U (k + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hstep_m :
            |Real.sqrt ((U j).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U (j + 1)).toFiniteMeasure.mass : ℝ)| ≤
              dist (U j) (U (j + 1)) := by
          simpa only [HKMeasure.dist_eq_hkDistance, ← FiniteMeasure.ennreal_mass,
            ENNReal.coe_toReal] using abs_sqrt_mass_sub_le_hkDistance (U j) (U (j + 1))
        have h1 :
            |Real.sqrt ((U (j + 1)).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)| ≤
              |Real.sqrt ((U (j + 1)).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U j).toFiniteMeasure.mass : ℝ)| +
                |Real.sqrt ((U j).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)| :=
          abs_sub_le _ _ _
        rw [abs_sub_comm] at hstep_m
        linarith
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun k : ℕ ↦ dist (U k) (U (k + 1)))
    rw [Finset.card_range] at hcs
    have hsum_sq : ∑ k ∈ Finset.range n, dist (U k) (U (k + 1)) ^ 2 ≤
        2 * τ * ((φ (U 0)).toReal - (φ (U n)).toReal) := by
      have h1 := hsum n hn
      rw [← Finset.sum_div] at h1
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp h1
      linarith
    have hsq_le :
        (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)) ^ 2 ≤
          (∑ k ∈ Finset.range n, dist (U k) (U (k + 1))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (htri n) 2
    calc
      (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)) ^ 2
          ≤ (n : ℝ) * ∑ k ∈ Finset.range n, dist (U k) (U (k + 1)) ^ 2 := hsq_le.trans hcs
      _ ≤ (n : ℝ) * (2 * τ * ((φ (U 0)).toReal - (φ (U n)).toReal)) :=
            mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg n)
      _ = 2 * ((n : ℝ) * τ) * ((φ (U 0)).toReal - (φ (U n)).toReal) := by ring
  refine ⟨hmono, hsum, hsqrt_diff, ?_⟩
  intro n hn hsmall
  let a : ℝ := max C0 0
  have hM0_nn : 0 ≤ ((U 0).toFiniteMeasure.mass : ℝ) := (U 0).toFiniteMeasure.mass.coe_nonneg
  have hMn_nn : 0 ≤ ((U n).toFiniteMeasure.mass : ℝ) := (U n).toFiniteMeasure.mass.coe_nonneg
  have hlow_n : -a * ((U n).toFiniteMeasure.mass : ℝ) - K0 ≤ (φ (U n)).toReal := by
    obtain ⟨hl, _⟩ := confinedNegPowerEnergy_compact_lower_bound m hq0 hq1 hV hW_pos (U n)
    have hr := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) (hdom n).ne
    simp only [EReal.toReal_coe] at hr
    have hC0_a : C0 ≤ a := le_max_left _ _
    nlinarith
  have hM_quad : ((U n).toFiniteMeasure.mass : ℝ) ≤
      2 * ((U 0).toFiniteMeasure.mass : ℝ) +
        2 * (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) - Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ)) ^ 2 := by
    have hsq0 : Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ) ^ 2 = ((U 0).toFiniteMeasure.mass : ℝ) :=
      Real.sq_sqrt hM0_nn
    have hsqn : Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) ^ 2 = ((U n).toFiniteMeasure.mass : ℝ) :=
      Real.sq_sqrt hMn_nn
    nlinarith [sq_nonneg (Real.sqrt ((U n).toFiniteMeasure.mass : ℝ) -
      2 * Real.sqrt ((U 0).toFiniteMeasure.mass : ℝ))]
  have hsd := hsqrt_diff n hn
  have hnt_nn : 0 ≤ (n : ℝ) * τ := by positivity
  have hcomb : ((U n).toFiniteMeasure.mass : ℝ) ≤
      2 * ((U 0).toFiniteMeasure.mass : ℝ) +
        4 * ((n : ℝ) * τ) * ((φ (U 0)).toReal + a * ((U n).toFiniteMeasure.mass : ℝ) + K0) := by
    have h1 : (φ (U 0)).toReal - (φ (U n)).toReal ≤
        (φ (U 0)).toReal + a * ((U n).toFiniteMeasure.mass : ℝ) + K0 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) * τ))
    linarith
  have hcut : 4 * a * ((n : ℝ) * τ) * ((U n).toFiniteMeasure.mass : ℝ) ≤
      (1 / 2) * ((U n).toFiniteMeasure.mass : ℝ) :=
    mul_le_mul_of_nonneg_right hsmall hMn_nn
  linarith

/-! ## Part 4: Unconditional Cell-Preparation Recovery & Lipschitz-Density Metric-Slope Bound (`[on actual measures]`) -/

/-- `[on actual measures]` **Unconditional recovery of every `μ : HKMeasure X` in `HK` distance
AND in `confinedNegPowerEnergy m q V` by positive bounded densities on compact `X`.**
Combines canonical `cellPreparation_spec` with narrow continuity of `∫ V dμ` on compact `X`. -/
theorem confinedNegPowerEnergy_compact_cellPreparation_recovery
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (μ : HKMeasure X) :
    ∃ (y : ℕ → HKMeasure X) (ℓ u : ℕ → ℝ),
      (∀ n, 0 < ℓ n ∧ ℓ n ≤ u n ∧ (y n).toFiniteMeasure.toMeasure ≪ m ∧
        ∀ᵐ x ∂m, ℓ n ≤ measureDensity (y n) m x ∧ measureDensity (y n) m x ≤ u n) ∧
      Tendsto y atTop (𝓝 μ) ∧
      Tendsto (fun n ↦ confinedNegPowerEnergy m q V (y n)) atTop
        (𝓝 (confinedNegPowerEnergy m q V μ)) := by
  let hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ ↦ μ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨zero_lt_one, le_rfl, ?_, ae_of_all _ fun x ↦ isEmptyElim x⟩,
      tendsto_const_nhds, tendsto_const_nhds⟩
    rw [Subsingleton.elim (μ.toFiniteMeasure : Measure X) m]
  · obtain ⟨p, hp⟩ := exists_recovery_partitions m
    let u0 (n : ℕ) : ℝ := cellWeightBound (p n) μ.toFiniteMeasure
    obtain ⟨hprep, hlim_nar, hlim_rel⟩ := cellPreparation_spec m hE μ.toFiniteMeasure p hp 1 u0
      (fun n i ↦ weight_le_cellWeightBound (p n) μ.toFiniteMeasure i)
    let y : ℕ → HKMeasure X := fun n ↦ ⟨cellPreparation m μ.toFiniteMeasure p 1 n⟩
    have hy_hk : Tendsto y atTop (𝓝 μ) :=
      ((HKMeasure.narrowHomeomorph (X := X)).symm.continuous.tendsto μ.toFiniteMeasure).comp hlim_nar
    -- Narrow continuity of `ν ↦ ∫ V dν` on compact `X`
    let V_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨V, hV⟩
    have hV_lim : Tendsto (fun n ↦ ∫ x, V x ∂((y n).toFiniteMeasure : Measure X)) atTop
        (𝓝 (∫ x, V x ∂(μ.toFiniteMeasure : Measure X))) := by
      have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim_nar) V_bcf
      simpa [y, V_bcf] using h
    have hpot_lim : Tendsto (fun n ↦ potentialEnergy V (y n)) atTop (𝓝 (potentialEnergy V μ)) := by
      have hpot_eq (ν : HKMeasure X) :
          potentialEnergy V ν = ((∫ x, V x ∂(ν.toFiniteMeasure : Measure X) : ℝ) : EReal) := by
        unfold potentialEnergy
        exact ite_eq_left (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      simp_rw [hpot_eq]
      exact (continuous_coe_real_ereal.tendsto _).comp hV_lim
    have hrel_ne_bot :
        relaxedEnergy (negPow q) hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) ≠ ⊥ :=
      relaxedEnergy_ne_bot _ hE m μ _
    have hpot_ne_bot : potentialEnergy V μ ≠ ⊥ := potentialEnergy_ne_bot V μ
    have hpot_ne_top : potentialEnergy V μ ≠ ⊤ := by
      have hV_int := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ).1
      exact ((mem_dom_potentialEnergy_iff V μ).mpr hV_int).ne
    have hsum_lim :
        Tendsto (fun n ↦
          relaxedEnergy (negPow q) hE m (y n) (energyNegative_ne_top_of_finite_reference hE m (y n)) +
            potentialEnergy V (y n)) atTop
          (𝓝 (relaxedEnergy (negPow q) hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) +
            potentialEnergy V μ)) :=
      (EReal.continuousAt_add (Or.inr hpot_ne_bot) (Or.inr hpot_ne_top)).tendsto.comp
        (hlim_rel.prodMk_nhds hpot_lim)
    have hconf_eq (ν : HKMeasure X) :
        confinedNegPowerEnergy m q V ν =
          relaxedEnergy (negPow q) hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) +
            potentialEnergy V ν :=
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν).2.2.2
    refine ⟨y, fun n ↦ (recoveryMixWeight n : ℝ), fun n ↦ max (u0 n) 1, fun n ↦ ?_, hy_hk, ?_⟩
    · have hpos : (0 : ℝ) < (recoveryMixWeight n : ℝ) := by exact_mod_cast recoveryMixWeight_pos n
      have hle1 : (recoveryMixWeight n : ℝ) ≤ 1 := by exact_mod_cast recoveryMixWeight_le_one n
      exact ⟨hpos, hle1.trans (le_max_right _ _), (hprep n).1,
        by simpa only [NNReal.coe_one, mul_one] using (hprep n).2⟩
    · simp_rw [hconf_eq]
      exact hsum_lim

private theorem rpow_sub_le_tangent {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (hb : 0 ≤ b) : b ^ q - a ^ q ≤ q * a ^ (q - 1) * (b - a) := by
  have hba : 0 ≤ b / a := div_nonneg hb ha.le
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le (sub_nonneg.mpr hq1.le) hba zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hb ha.le] at hgm
  have haq_pos : 0 < a ^ q := Real.rpow_pos_of_pos ha q
  have hmul := mul_le_mul_of_nonneg_right hgm haq_pos.le
  rw [div_mul_cancel₀ _ haq_pos.ne'] at hmul
  have ha_pow : a ^ (q - 1) * a = a ^ q := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have ha_div : (b / a) * a ^ q = b * a ^ (q - 1) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one ha.ne']
  have h1 : (q * (b / a) + (1 - q)) * a ^ q = q * (b * a ^ (q - 1)) + (1 - q) * a ^ q := by
    rw [add_mul, mul_assoc, ha_div]
  rw [h1] at hmul
  have h2 : q * a ^ (q - 1) * (b - a) = q * (b * a ^ (q - 1)) - q * a ^ q := by
    calc
      q * a ^ (q - 1) * (b - a) = q * (b * a ^ (q - 1)) - q * (a ^ (q - 1) * a) := by ring
      _ = q * (b * a ^ (q - 1)) - q * a ^ q := by rw [ha_pow]
  linarith

/-- Every positive continuous majorant of the shifted potential gives a local lower
bound for the density after an exact compact HK step. The source is arbitrary. -/
theorem confinedNegPowerEnergy_compact_hk_step_density_floor_of_majorant
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V B : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    (hB : Continuous B) (hBpos : ∀ x, 0 < B x) (hmajor : ∀ x, V x + 1 / (2 * τ) ≤ B x)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    ∀ᵐ x ∂m, (q / B x) ^ (1 / (1 - q)) ≤ measureDensity ν m x := by
  let b : X → ℝ := fun x ↦ (q / B x) ^ (1 / (1 - q))
  have hb : Continuous b :=
    (continuous_const.div hB (fun x ↦ (hBpos x).ne')).rpow_const
      fun x ↦ Or.inl (div_pos hq0 (hBpos x)).ne'
  have hbpos (x : X) : 0 < b x := Real.rpow_pos_of_pos (div_pos hq0 (hBpos x)) _
  let w : X → ℝ := fun x ↦ max (b x - measureDensity ν m x) 0
  have hw : Measurable w := (hb.measurable.sub (measureDensity_measurable ν m)).max measurable_const
  have hwn (x : X) : 0 ≤ w x := le_max_right _ _
  have hwb (x : X) : w x ≤ b x :=
    max_le (sub_le_self _ (measureDensity_nonneg ν m x)) (hbpos x).le
  have hwi : Integrable w m :=
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
      hw.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hwn x)] using hwb x)
  let a : FiniteMeasure X := ⟨m.withDensity (fun x ↦ ENNReal.ofReal (w x)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hwn)).mp hwi.hasFiniteIntegral⟩⟩
  let z : HKMeasure X := ⟨ν.toFiniteMeasure + a⟩
  have hzρ : ∀ᵐ x ∂m, measureDensity z m x = measureDensity ν m x + w x := by
    have hadd := toReal_rnDeriv_add_smul m ν.toFiniteMeasure.toMeasure a.toMeasure 1
    simp only [one_smul, NNReal.coe_one, one_mul] at hadd
    filter_upwards [hadd, Measure.rnDeriv_withDensity m hw.ennreal_ofReal] with x hx ha
    change ((ν.toFiniteMeasure.toMeasure + a.toMeasure).rnDeriv m x).toReal = _
    rw [hx]
    change _ + ((m.withDensity (fun t ↦ ENNReal.ofReal (w t))).rnDeriv m x).toReal = _
    rw [ha, ENNReal.toReal_ofReal (hwn x)]
    rfl
  -- Filling a deficit strictly decreases the scalar energy with potential B.
  have hgain : ∀ᵐ x ∂m,
      w x * B x ≤ measureDensity z m x ^ q - measureDensity ν m x ^ q ∧
      (measureDensity ν m x < b x →
        w x * B x < measureDensity z m x ^ q - measureDensity ν m x ^ q) := by
    filter_upwards [hzρ] with x hx
    by_cases hd : measureDensity ν m x < b x
    · have hwx : w x = b x - measureDensity ν m x := max_eq_left (sub_nonneg.mpr hd.le)
      have hx' : measureDensity z m x = b x := by rw [hx, hwx]; ring
      have heq := young_negPower_eq_at_equilib hq0 hq1 (hBpos x)
      change -(b x ^ q) + B x * b x = _ at heq
      have hs := young_negPower_strict_of_ne hq0 hq1 (hBpos x) (measureDensity_nonneg ν m x) hd.ne
      have hlt : w x * B x < measureDensity z m x ^ q - measureDensity ν m x ^ q := by
        rw [hwx, hx']
        linarith only [hs, heq]
      exact ⟨hlt.le, fun _ ↦ hlt⟩
    · have hwx : w x = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hd))
      simp [hx, hwx, hd]
  have hVa : Integrable V a.toMeasure :=
    hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBa : Integrable B a.toMeasure :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBw : Integrable (fun x ↦ w x * B x) m :=
    ((hb.mul hB).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mono'
      (hw.mul hB.measurable).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwn x) (hBpos x).le)] using
          mul_le_mul_of_nonneg_right (hwb x) (hBpos x).le)
  have hpot := integral_mono (hVa.add (integrable_const (1 / (2 * τ)))) hBa hmajor
  change (∫ x, V x + 1 / (2 * τ) ∂a.toMeasure) ≤ ∫ x, B x ∂a.toMeasure at hpot
  rw [integral_add hVa (integrable_const _), integral_const, smul_eq_mul] at hpot
  change (∫ x, V x ∂a.toMeasure) + (a.mass : ℝ) * (1 / (2 * τ)) ≤
    ∫ x, B x ∂m.withDensity (fun x ↦ ENNReal.ofReal (w x)) at hpot
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hpot
  simp only [ENNReal.toReal_ofReal (hwn _), smul_eq_mul] at hpot
  obtain ⟨hVν, hρν, hdomν, _⟩ :=
    confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν
  obtain ⟨hVz, hρz, hdomz, _⟩ :=
    confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV z
  rw [mul_one_div] at hpot
  have hmin := hstep.toReal_le (confinedNegPowerEnergy_ne_bot m q V) hdomν hdomz
  rw [confinedNegPowerEnergy_of_dom m q V ν ⟨hVν, hρν⟩,
    confinedNegPowerEnergy_of_dom m q V z ⟨hVz, hρz⟩, EReal.toReal_coe, EReal.toReal_coe,
    HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance] at hmin
  have hplus : (∫ x, V x ∂z.toFiniteMeasure.toMeasure) =
      (∫ x, V x ∂ν.toFiniteMeasure.toMeasure) + ∫ x, V x ∂a.toMeasure := integral_add_measure hVν hVa
  rw [hplus] at hmin
  have hc := hkDistance_sq_add_le μ ν ⟨0⟩ ⟨a⟩
  change hkDistance ⟨μ.toFiniteMeasure + 0⟩ z ^ 2 ≤ _ at hc
  rw [add_zero, hkDistance_zero_left_sq] at hc
  change hkDistance μ z ^ 2 ≤ hkDistance μ ν ^ 2 + (a.mass : ℝ) at hc
  have hkin := div_le_div_of_nonneg_right hc (show 0 ≤ 2 * τ by positivity)
  rw [add_div] at hkin
  have hle := hgain.mono fun _ h ↦ h.1
  have heq := (integral_eq_iff_of_ae_le hBw (hρz.sub hρν) hle).mp (le_antisymm
    (integral_mono_ae hBw (hρz.sub hρν) hle) (by
      simp only [Pi.sub_apply]
      rw [integral_sub hρz hρν]
      linarith only [hmin, hpot, hkin]))
  filter_upwards [heq, hgain] with x hx hg
  exact le_of_not_gt fun hd ↦ (hg.2 hd).ne hx

/-- A single exact compact HK step already has a source-independent positive
density floor. For any positive level `b` the result applies as soon as its
marginal energy gain exceeds the cost of creating unit mass. -/
theorem confinedNegPowerEnergy_compact_hk_step_density_floor
    (m : Measure X) [IsFiniteMeasure m] {q τ b M : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hM : ∀ x, V x ≤ M)
    (hτ : 0 < τ) (hb : 0 < b) (hmargin : M + 1 / (2 * τ) < q * b ^ (q - 1))
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    ∀ᵐ x ∂m, b ≤ measureDensity ν m x := by
  let B := q * b ^ (q - 1)
  have hB : 0 < B := mul_pos hq0 (Real.rpow_pos_of_pos hb _)
  have hid : (q / B) ^ (1 / (1 - q)) = b := by
    have hratio : q / B = b ^ (1 - q) := by
      rw [show 1 - q = -(q - 1) by ring, Real.rpow_neg hb.le]
      dsimp only [B]
      field_simp [hq0.ne', (Real.rpow_pos_of_pos hb (q - 1)).ne']
    rw [hratio, ← Real.rpow_mul hb.le, mul_one_div_cancel (sub_ne_zero.mpr hq1.ne'), Real.rpow_one]
  simpa only [hid] using confinedNegPowerEnergy_compact_hk_step_density_floor_of_majorant m
    hq0 hq1 hV hτ (B := fun _ ↦ B) continuous_const (fun _ ↦ hB)
    (fun x ↦ (add_le_add_left (hM x) _).trans hmargin.le) hstep

/-- A source-independent floor for one exact step. For any positive
`B ≥ M + 1/(2τ)`, where `V ≤ M`, the target density is at least
`(q / B) ^ (1 / (1-q))` almost everywhere, including at the limiting shift. -/
theorem confinedNegPowerEnergy_compact_hk_step_density_floor_of_shift
    (m : Measure X) [IsFiniteMeasure m] {q τ M B : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hM : ∀ x, V x ≤ M)
    (hτ : 0 < τ) (hB : 0 < B) (hmargin : M + 1 / (2 * τ) ≤ B)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    ∀ᵐ x ∂m, (q / B) ^ (1 / (1 - q)) ≤ measureDensity ν m x := by
  exact confinedNegPowerEnergy_compact_hk_step_density_floor_of_majorant m hq0 hq1 hV hτ
    (B := fun _ ↦ B) continuous_const (fun _ ↦ hB)
    (fun x ↦ (add_le_add_left (hM x) _).trans hmargin) hstep

/-- An existing exact step forces the shifted potential to be positive reference-almost
everywhere. Its target has the corresponding local density floor, and its chemical
potential is bounded below by the negative unit cost of creation. -/
theorem confinedNegPowerEnergy_compact_hk_step_local_density_floor
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    ∀ᵐ x ∂m, 0 < V x + 1 / (2 * τ) ∧
      (q / (V x + 1 / (2 * τ))) ^ (1 / (1 - q)) ≤ measureDensity ν m x ∧
      q * measureDensity ν m x ^ (q - 1) ≤ V x + 1 / (2 * τ) := by
  let W : X → ℝ := fun x ↦ V x + 1 / (2 * τ)
  let B (n : ℕ) (x : X) := max (W x) (1 / ((n : ℝ) + 1))
  have hB (n : ℕ) (x : X) : 0 < B n x :=
    lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) (le_max_right _ _)
  have hfloor (n : ℕ) := confinedNegPowerEnergy_compact_hk_step_density_floor_of_majorant m
    hq0 hq1 hV hτ (B := B n) ((hV.add continuous_const).max continuous_const) (hB n)
    (fun x ↦ le_max_left (W x) _) hstep
  filter_upwards [ae_all_iff.mpr hfloor] with x hx
  have hρ : 0 < measureDensity ν m x :=
    (Real.rpow_pos_of_pos (div_pos hq0 (hB 0 x)) _).trans_le (hx 0)
  have hcost : 0 < q * measureDensity ν m x ^ (q - 1) :=
    mul_pos hq0 (Real.rpow_pos_of_pos hρ _)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hcost
  have hs := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (div_pos hq0 (hB n x)) _)
      (hx n) (sub_nonpos.mpr hq1.le)) hq0.le
  have hid : q * ((q / B n x) ^ (1 / (1 - q))) ^ (q - 1) = B n x := by
    rw [← Real.rpow_mul (div_pos hq0 (hB n x)).le,
      show 1 / (1 - q) * (q - 1) = -1 by field_simp [sub_ne_zero.mpr hq1.ne']; ring,
      Real.rpow_neg_one]
    field_simp
  rw [hid] at hs
  have hWx : q * measureDensity ν m x ^ (q - 1) ≤ W x :=
    (le_max_iff.mp hs).resolve_right hn.not_ge
  have hBx : B n x = W x := max_eq_left (hn.le.trans hWx)
  exact ⟨hcost.trans_le hWx, by simpa only [hBx] using hx n, hWx⟩

section TargetEuler

open EVIPaper.LogEntropyTransport

/-! Target variation and the local Euler identity for arbitrary finite sources and targets.
Author: codex. -/

/-- The confined energy variation on a measurable set retains the potential of the
entire target, including its singular part. The diffuse term depends on its density alone. -/
theorem confinedNegPowerEnergy_scaleTargetOn (m : Measure X) [IsFiniteMeasure m]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A) (c : ℝ≥0) :
    (confinedNegPowerEnergy m q V ⟨scaleTargetOn ν.toFiniteMeasure A c⟩).toReal =
      (confinedNegPowerEnergy m q V ν).toReal +
      (c - 1) * (∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure) -
        ((c : ℝ) ^ q - 1) * ∫ x in A, measureDensity ν m x ^ q ∂m := by
  classical
  let u : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
  have I := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν
  have Iu := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV u
  have hρ : ∀ᵐ x ∂m, measureDensity u m x =
      if x ∈ A then (c : ℝ) * measureDensity ν m x else measureDensity ν m x := by
    filter_upwards [toReal_rnDeriv_add_smul m (ν.toFiniteMeasure.toMeasure.restrict Aᶜ)
      (ν.toFiniteMeasure.toMeasure.restrict A) c,
      measureDensity_restrict_ae ν m hA.compl, measureDensity_restrict_ae ν m hA]
      with x hadd hoff hon
    change measureDensity u m x = measureDensity ⟨ν.toFiniteMeasure.restrict Aᶜ⟩ m x +
      (c : ℝ) * measureDensity ⟨ν.toFiniteMeasure.restrict A⟩ m x at hadd
    rw [hadd, hoff, hon]
    by_cases hx : x ∈ A <;> simp [hx]
  have onA : (∫ x in A, measureDensity u m x ^ q ∂m) =
      (c : ℝ) ^ q * ∫ x in A, measureDensity ν m x ^ q ∂m := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem hA] with x hr hx
    rw [hr, ite_eq_left hx, Real.mul_rpow c.coe_nonneg (measureDensity_nonneg _ _ _)]
  have offA : (∫ x in Aᶜ, measureDensity u m x ^ q ∂m) =
      ∫ x in Aᶜ, measureDensity ν m x ^ q ∂m := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem hA.compl] with x hr hx
    rw [hr, ite_eq_right hx]
  have pot : (∫ x, V x ∂u.toFiniteMeasure.toMeasure) =
      (∫ x in Aᶜ, V x ∂ν.toFiniteMeasure.toMeasure) +
        (c : ℝ) * ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure := by
    change (∫ x, V x ∂(ν.toFiniteMeasure.toMeasure.restrict Aᶜ +
        c • ν.toFiniteMeasure.toMeasure.restrict A)) = _
    rw [integral_add_measure I.1.integrableOn (I.1.integrableOn.smul_measure_nnreal),
      integral_smul_nnreal_measure]
    rfl
  change (confinedNegPowerEnergy m q V u).toReal = _
  rw [confinedNegPowerEnergy_of_dom m q V u ⟨Iu.1, Iu.2.1⟩,
    confinedNegPowerEnergy_of_dom m q V ν ⟨I.1, I.2.1⟩, EReal.toReal_coe, EReal.toReal_coe,
    pot, ← integral_add_compl hA Iu.2.1, onA, offA,
    ← integral_add_compl hA I.2.1, ← integral_add_compl hA I.1]
  ring

/-- The target marginal of every optimal ordinary plan for an exact HK minimizing
step satisfies the localized first-variation identity on every measurable set. -/
theorem confinedNegPowerEnergy_hk_targetMarginal (m : Measure X) [IsFiniteMeasure m]
    {q τ : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2))
    {A : Set X} (hA : MeasurableSet A) :
    γ.toMeasure.snd.real A = ν.toFiniteMeasure.toMeasure.real A +
      2 * τ * ((∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure) -
        q * ∫ x in A, measureDensity ν m x ^ q ∂m) := by
  let N := ν.toFiniteMeasure.toMeasure.real A
  let P := ∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure
  let Q := ∫ x in A, measureDensity ν m x ^ q ∂m
  let G := γ.toMeasure.snd.real A
  let f := fun c : ℝ ↦ (c - 1) * (N + 2 * τ * P) - Real.log c * G -
      (c ^ q - 1) * (2 * τ * Q)
  have hfin : objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≠ ⊤ := hopt ▸ ENNReal.ofReal_ne_top
  have hmin : IsLocalMin f 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    let c := r.toNNReal
    have hc : (c : ℝ) = r := Real.coe_toNNReal _ hr.le
    have hc0 : c ≠ 0 := by exact_mod_cast (show (c : ℝ) ≠ 0 by rw [hc]; exact hr.ne')
    let u : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c⟩
    obtain ⟨hfu, ho⟩ := objective_scaleTargetOn hA hc0 hfin
    have he := confinedNegPowerEnergy_scaleTargetOn m hq0 hq1 hV ν hA c
    have hd := hkDistance_sq_le_objective μ.toFiniteMeasure u.toFiniteMeasure γ
    have hd' := ENNReal.toReal_mono hfu hd
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ho, hopt, ENNReal.toReal_ofReal (sq_nonneg _),
      hc] at hd'
    have hm := mmStep_toReal_le hstep (confinedNegPowerEnergy_ne_bot m q V)
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν).2.2.1
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV u).2.2.1
    change _ + hkDistance μ ν ^ 2 / (2 * τ) ≤
      (confinedNegPowerEnergy m q V u).toReal + hkDistance μ u ^ 2 / (2 * τ) at hm
    change (confinedNegPowerEnergy m q V u).toReal = _ at he
    rw [he, hc] at hm
    have hm' := (le_div_iff₀ (by positivity : 0 < 2 * τ)).mp
      (show (confinedNegPowerEnergy m q V ν).toReal -
          ((confinedNegPowerEnergy m q V ν).toReal + (r-1)*P - (r^q-1)*Q) ≤
          (hkDistance μ u ^ 2 - hkDistance μ ν ^ 2) / (2*τ) by
        rw [sub_div]; linarith only [hm])
    change hkDistance μ u ^ 2 ≤ hkDistance μ ν ^ 2 + (r-1)*N - Real.log r*G at hd'
    change f 1 ≤ f r
    simp only [f, sub_self, zero_mul, Real.log_one, Real.one_rpow]
    nlinarith only [hm', hd']
  have hdlog : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)
  have hdpow : HasDerivAt (fun c : ℝ ↦ c ^ q) q 1 := by
    simpa using (Real.hasDerivAt_rpow_const (p := q) (Or.inl (one_ne_zero : (1:ℝ) ≠ 0)))
  have hd : HasDerivAt f (N+2*τ*P - G - q*(2*τ*Q)) 1 := by
    have hFirst := ((hasDerivAt_id (1:ℝ)).sub_const 1).mul_const (N+2*τ*P)
    have hLast := (hdpow.sub_const 1).mul_const (2*τ*Q)
    simpa [f, Pi.sub_def, id_def] using (hFirst.sub (hdlog.mul_const G)).sub hLast
  have h := hmin.hasDerivAt_eq_zero hd
  change G = N+2*τ*(P-q*Q)
  linarith only [h]

/-- Every exact step dominates the reference in the sense of absolute continuity,
even when the source vanishes or the target has a singular component. -/
theorem confinedNegPowerEnergy_hk_reference_ac_target (m : Measure X) [IsFiniteMeasure m]
    {q τ : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    m ≪ ν.toFiniteMeasure.toMeasure := by
  have hpos : ∀ᵐ x ∂m, ν.toFiniteMeasure.toMeasure.rnDeriv m x ≠ 0 := by
    filter_upwards [confinedNegPowerEnergy_compact_hk_step_local_density_floor
      m hq0 hq1 hV hτ hstep] with x hx
    have hp := (Real.rpow_pos_of_pos (div_pos hq0 hx.1) _).trans_le hx.2.1
    exact fun h ↦ hp.ne' (by simp [measureDensity, h])
  exact (withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable hpos).trans
    (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _))

/-- The optimal target label uses the reverse density to give a single finite
formula on diffuse and singular mass. -/
theorem confinedNegPowerEnergy_hk_targetLabel (m : Measure X) [IsFiniteMeasure m]
    {q τ : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2)) :
    ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal =
      1 + 2 * τ * (V x - q * (m.rnDeriv ν.toFiniteMeasure x).toReal ^ (1-q)) := by
  let d := fun x ↦ (m.rnDeriv ν.toFiniteMeasure x).toReal
  let ρ := measureDensity ν m
  have hac := confinedNegPowerEnergy_hk_reference_ac_target m hq0 hq1 hV hτ hstep
  have hA := (marginals_ac_of_objective_ne_top (hopt.trans_ne ENNReal.ofReal_ne_top)).2
  have I := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν
  have hr : ∀ᵐ x ∂m, d x = (ρ x)⁻¹ := by
    filter_upwards [Measure.inv_rnDeriv' hac] with x hx
    exact (congrArg ENNReal.toReal hx).symm.trans (ENNReal.toReal_inv _)
  have heq : ∀ᵐ x ∂ν.toFiniteMeasure.toMeasure, d x * ρ x ^ q = d x ^ (1-q) := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae ν.toFiniteMeasure.toMeasure hr,
      Measure.rnDeriv_lt_top m ν.toFiniteMeasure.toMeasure] with x hinv hfin
    by_cases hz : m.rnDeriv ν.toFiniteMeasure x = 0
    · simp [d, hz, Real.zero_rpow (sub_ne_zero.mpr hq1.ne')]
    · have hd : 0 < d x := ENNReal.toReal_pos hz hfin.ne
      have hx : ρ x = (d x)⁻¹ := by rw [hinv hz, inv_inv]
      rw [hx, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, mul_comm, ← Real.rpow_add_one hd.ne']
      congr 1
      ring
  have hpow : Integrable (fun x ↦ d x ^ (1-q)) ν.toFiniteMeasure.toMeasure :=
    ((integrable_toReal_rnDeriv_mul_iff hac).mpr I.2.1).congr heq
  have hInt := integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv
    γ.toMeasure.snd ν.toFiniteMeasure.toMeasure).aemeasurable (Measure.lintegral_rnDeriv_lt_top _ _).ne
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hInt
    ((integrable_const (1:ℝ)).add ((I.1.sub (hpow.const_mul q)).const_mul (2*τ))) ?_
  intro A hAmeas _
  have hQ : (∫ x in A, d x ^ (1-q) ∂ν.toFiniteMeasure.toMeasure) = ∫ x in A, ρ x ^ q ∂m :=
    (integral_congr_ae (ae_restrict_of_ae (heq.mono fun _ h ↦ h.symm))).trans (setIntegral_toReal_rnDeriv_mul hac hAmeas)
  rw [Measure.setIntegral_toReal_rnDeriv hA A,
    integral_add (f := fun _ : X ↦ (1:ℝ)) (g := fun x ↦ 2*τ*(V x-q*d x^(1-q)))
      (integrable_const _) (((I.1.sub (hpow.const_mul q)).const_mul (2*τ)).integrableOn),
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
    integral_const_mul, integral_sub (f := V) (g := fun x ↦ q*d x^(1-q))
      I.1.integrableOn (hpow.const_mul q).integrableOn,
    integral_const_mul]
  change γ.toMeasure.snd.real A = ν.toFiniteMeasure.toMeasure.real A +
    2*τ*((∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure)-q*∫ x in A, d x ^ (1-q) ∂ν.toFiniteMeasure.toMeasure)
  rw [hQ]
  exact confinedNegPowerEnergy_hk_targetMarginal m hq0 hq1 hV hτ hstep hopt hAmeas

/-- In the Lebesgue decomposition of the target, the diffuse label is the
chemical potential formula and the singular label contains only the potential. -/
theorem confinedNegPowerEnergy_hk_targetLabel_parts (m : Measure X) [IsFiniteMeasure m]
    {q τ : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ ν : HKMeasure X} (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν)
    {γ : FiniteMeasure (X × X)}
    (hopt : objective μ.toFiniteMeasure ν.toFiniteMeasure γ = ENNReal.ofReal (hkDistance μ ν ^ 2)) :
    (∀ᵐ x ∂m, (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal =
      1 + 2 * τ * (V x - q * measureDensity ν m x ^ (q - 1))) ∧
    (∀ᵐ x ∂(ν.toFiniteMeasure.toMeasure.singularPart m),
      (γ.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal = 1 + 2 * τ * V x) := by
  have h := confinedNegPowerEnergy_hk_targetLabel m hq0 hq1 hV hτ hstep hopt
  have hac := confinedNegPowerEnergy_hk_reference_ac_target m hq0 hq1 hV hτ hstep
  constructor
  · filter_upwards [hac.ae_le h, Measure.inv_rnDeriv' hac] with x hv hi
    have hr : (m.rnDeriv ν.toFiniteMeasure x).toReal = (measureDensity ν m x)⁻¹ :=
      (congrArg ENNReal.toReal hi).symm.trans (ENNReal.toReal_inv _)
    rw [hv, hr, ← Real.rpow_neg_eq_inv_rpow, neg_sub]
  · have hs := Measure.absolutelyContinuous_of_le (Measure.singularPart_le ν.toFiniteMeasure.toMeasure m)
    filter_upwards [hs.ae_le h, Measure.rnDeriv_eq_zero_ae_singularPart m ν.toFiniteMeasure.toMeasure]
      with x hv hz
    simpa only [hz, ENNReal.toReal_zero, Real.zero_rpow (sub_ne_zero.mpr hq1.ne'), mul_zero,
      sub_zero] using hv

/-- Comparison with a positive profile of constant chemical potential. Both
inequalities compare full measures and the exact minimizer can have singular mass. -/
theorem confinedNegPowerEnergy_hk_profile_step (m : Measure X) [IsFiniteMeasure m]
    {q τ K : ℝ} {V b : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hb : Continuous b) (hpos : ∀ x, 0 < b x)
    (hprofile : ∀ x, V x - q * (b x)⁻¹ ^ (1 - q) = K)
    (hτ : 0 < τ) (hk : 0 < 1 + 2 * τ * K) {μ ν : HKMeasure X}
    (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
    let k := ENNReal.ofReal (1 + 2 * τ * K)
    (k ^ 2 • β ≤ μ.toFiniteMeasure.toMeasure → β ≤ ν.toFiniteMeasure.toMeasure) ∧
    (μ.toFiniteMeasure.toMeasure ≤ k ^ 2 • β → ν.toFiniteMeasure.toMeasure ≤ β) := by
  intro β k
  let kR := 1 + 2 * τ * K
  let η := ν.toFiniteMeasure.toMeasure
  let D := m.rnDeriv η
  let B : X → ℝ≥0∞ := D * (fun x ↦ ENNReal.ofReal (b x))
  have hD : Measurable D := Measure.measurable_rnDeriv _ _
  have hB : Measurable B := hD.mul hb.measurable.ennreal_ofReal
  have hν := confinedNegPowerEnergy_hk_reference_ac_target m hq0 hq1 hV hτ hstep
  have hβ : η.withDensity B = β := by
    rw [show η.withDensity B = (η.withDensity D).withDensity (fun x ↦ ENNReal.ofReal (b x)) from
      withDensity_mul η hD hb.measurable.ennreal_ofReal, Measure.withDensity_rnDeriv_eq _ _ hν]
  let _ : IsFiniteMeasure β := isFiniteMeasure_withDensity_ofReal
    (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  let _ : IsFiniteMeasure (η.withDensity B) := hβ.symm ▸ inferInstanceAs (IsFiniteMeasure β)
  obtain ⟨γ, hopt, hmin⟩ := exists_ordinaryPlan_minimizes μ.toFiniteMeasure ν.toFiniteMeasure
  let u := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ.toFiniteMeasure x).toReal
  let v₀ := fun x ↦ (γ.1.toMeasure.snd.rnDeriv ν.toFiniteMeasure x).toReal
  have hlocal := confinedNegPowerEnergy_hk_targetLabel m hq0 hq1 hV hτ hstep hopt
  obtain ⟨A, C, hA, hC, hpolar, _⟩ := exists_optimal_density_sets γ (fun plan ↦ hmin plan.1)
  classical
  let v := C.piecewise v₀ (fun x ↦ (u x)⁻¹)
  have hv : Measurable v := Measurable.piecewise hC.measurableSet
    (Measure.measurable_rnDeriv _ _).ennreal_toReal (Measure.measurable_rnDeriv _ _).ennreal_toReal.inv
  have hrep : v =ᵐ[η] v₀ :=
    (show ∀ᵐ x ∂η, x ∈ C from hC.conull).mono fun _ hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
  have hu : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, 0 < u x :=
    (confinedNegPowerEnergy_compact_hk_source_factor_pos m hq0 hq1 hV hτ hstep hopt).2.2.mono
      fun _ hx ↦ ENNReal.toReal_pos hx.1.ne' hx.2.ne
  have hdiag : ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, 1 ≤ u x * v x := by
    filter_upwards [show ∀ᵐ x ∂μ.toFiniteMeasure.toMeasure, x ∈ A from hA.conull, hu] with x hx hp
    by_cases hx' : x ∈ C
    · have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (hA.finite x hx) (hC.finite x hx'))
        (hpolar x hx x hx')
      simpa only [dist_self, hopfLaxCos_zero, one_pow, ENNReal.ofReal_one, ENNReal.toReal_one,
        ENNReal.toReal_mul, v, Set.piecewise_eq_of_mem _ _ _ hx', u, v₀] using ht
    · rw [show v x = (u x)⁻¹ from Set.piecewise_eq_of_notMem _ _ _ hx', mul_inv_cancel₀ hp.ne']
  have hlabel : ∀ᵐ x ∂η, (1 < B x → v x ≤ kR) ∧ (B x < 1 → kR ≤ v x) := by
    filter_upwards [hlocal, Measure.rnDeriv_lt_top m η, hrep] with x hloc hfin hvx
    have hx : (B x).toReal = (D x).toReal * b x := by
      change (D x * ENNReal.ofReal (b x)).toReal = _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos x).le]
    have hBfin : B x ≠ ⊤ := ENNReal.mul_ne_top hfin.ne ENNReal.ofReal_ne_top
    change v₀ x = 1 + 2 * τ * (V x - q * (D x).toReal ^ (1 - q)) at hloc
    rw [hvx, hloc]
    dsimp only [kR]
    rw [← hprofile x]
    constructor
    · intro hlt
      have hnum : 1 < (D x).toReal * b x := by
        simpa only [ENNReal.toReal_one, hx] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hBfin).mpr hlt
      have hd : (b x)⁻¹ ≤ (D x).toReal := by
        rw [← one_div]; exact ((div_lt_iff₀ (hpos x)).mpr hnum).le
      have hpow := Real.rpow_le_rpow (inv_nonneg.mpr (hpos x).le) hd (sub_nonneg.mpr hq1.le)
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hq0.le)
        (by positivity : 0 ≤ 2 * τ)]
    · intro hlt
      have hnum : (D x).toReal * b x < 1 := by
        simpa only [ENNReal.toReal_one, hx] using (ENNReal.toReal_lt_toReal hBfin ENNReal.one_ne_top).mpr hlt
      have hd : (D x).toReal ≤ (b x)⁻¹ := by
        rw [← one_div]; exact ((lt_div_iff₀ (hpos x)).mpr hnum).le
      have hpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hd (sub_nonneg.mpr hq1.le)
      linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hq0.le)
        (by positivity : 0 ≤ 2 * τ)]
  have hcmp := profile_comparison_of_ordinary_minimizer γ (fun plan ↦ hmin plan.1)
    (m := η) (s := 1) (b := B) (withDensity_one.symm) measurable_const hB hv
    hrep (hdiag.mono fun x hx _ ↦ hx) hk hlabel
  rw [hβ] at hcmp
  exact ⟨hcmp.1 (hu.mono fun _ hx _ ↦ hx), hcmp.2⟩

/-- A stationary positive lower profile is preserved by every existing exact
step, at every positive time step. The source can have singular mass. -/
theorem confinedNegPowerEnergy_hk_stationary_floor (m : Measure X) [IsFiniteMeasure m]
    {q τ a : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (ha : 0 ≤ a) (hW : ∀ x, 0 < V x + a) (hτ : 0 < τ) {μ ν : HKMeasure X}
    (hstep : IsMMStep (confinedNegPowerEnergy m q V) τ μ ν) :
    let b := fun x ↦ (q / (V x + a)) ^ (1 / (1 - q))
    m.withDensity (fun x ↦ ENNReal.ofReal (b x)) ≤ μ.toFiniteMeasure.toMeasure →
      m.withDensity (fun x ↦ ENNReal.ofReal (b x)) ≤ ν.toFiniteMeasure.toMeasure := by
  intro b hsource
  have hden : ∀ x, 0 < q / (V x + a) := fun x ↦ div_pos hq0 (hW x)
  have hb : Continuous b := (continuous_const.div (hV.add continuous_const)
    fun x ↦ (hW x).ne').rpow_const fun x ↦ Or.inl (hden x).ne'
  have hbpos : ∀ x, 0 < b x := fun x ↦ Real.rpow_pos_of_pos (hden x) _
  have H : ∀ x, V x - q * (b x)⁻¹ ^ (1 - q) = -a := by
    intro x
    dsimp only [b]
    rw [Real.inv_rpow (hbpos x).le, ← Real.rpow_mul (hden x).le,
      one_div_mul_cancel (sub_ne_zero.mpr hq1.ne'), Real.rpow_one]
    field_simp
    ring
  by_cases hk : 0 < 1 + 2 * τ * (-a)
  · apply (confinedNegPowerEnergy_hk_profile_step m hq0 hq1 hV hb hbpos H hτ hk hstep).1
    apply le_trans _ hsource
    have hscalar : ENNReal.ofReal (1 + 2 * τ * (-a)) ^ 2 ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      exact (ENNReal.ofReal_le_one).mpr (by nlinarith)
    exact fun s ↦ by
      simpa only [Measure.smul_apply, smul_eq_mul, one_mul] using
        mul_le_mul_left hscalar (m.withDensity (fun x ↦ ENNReal.ofReal (b x)) s)
  · apply le_trans _ (Measure.withDensity_rnDeriv_le ν.toFiniteMeasure.toMeasure m)
    apply withDensity_mono
    filter_upwards [confinedNegPowerEnergy_compact_hk_step_local_density_floor
      m hq0 hq1 hV hτ hstep, Measure.rnDeriv_lt_top ν.toFiniteMeasure.toMeasure m] with x hx hfin
    have hshift : 1 / (2 * τ) ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith only [le_of_not_gt hk])
    have hbase := div_le_div_of_nonneg_left hq0.le hx.1 (add_le_add_right hshift (V x))
    have hl : b x ≤ measureDensity ν m x :=
      (Real.rpow_le_rpow (hden x).le hbase (by positivity : 0 ≤ 1 / (1 - q))).trans hx.2.1
    exact (ENNReal.ofReal_le_ofReal hl).trans_eq (ENNReal.ofReal_toReal hfin.ne)

end TargetEuler

/-- The compact HK objective from the zero measure is precisely the confined
energy with the potential shifted by the unit cost of creating mass. -/
theorem confinedNegPowerEnergy_compact_hk_zero_mmFunctional
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (ν : HKMeasure X) :
    mmFunctional (confinedNegPowerEnergy m q V) τ ⟨0⟩ ν =
      confinedNegPowerEnergy m q (fun x ↦ V x + 1 / (2 * τ)) ν := by
  have h := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν
  have hW : Continuous (fun x ↦ V x + 1 / (2 * τ)) := hV.add continuous_const
  have h' := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hW ν
  rw [mmFunctional, HKMeasure.dist_eq_hkDistance, hkDistance_zero_left_sq,
    confinedNegPowerEnergy_of_dom m q V ν ⟨h.1, h.2.1⟩,
    confinedNegPowerEnergy_of_dom m q _ ν ⟨h'.1, h'.2.1⟩, ← EReal.coe_add]
  congr 1
  rw [integral_add h.1 (integrable_const _), integral_const, smul_eq_mul]
  change _ + _ = ((∫ x, V x ∂ν.toFiniteMeasure.toMeasure) +
    (ν.toFiniteMeasure.toMeasure univ).toReal * (1 / (2 * τ))) - _
  ring

/-- For a strictly positive shifted potential the exact step from zero is unique.
Its measure equals the local floor times the reference and is dominated by every
exact step from any source at the same step size. -/
theorem confinedNegPowerEnergy_compact_hk_zero_step_profile
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    (hpos : ∀ x, 0 < V x + 1 / (2 * τ)) :
    ∃ ν : HKMeasure X, ν.toFiniteMeasure.toMeasure =
      m.withDensity (fun x ↦ ENNReal.ofReal ((q / (V x + 1 / (2 * τ))) ^ (1 / (1 - q)))) ∧
      (∀ η : HKMeasure X, IsMMStep (confinedNegPowerEnergy m q V) τ ⟨0⟩ η ↔ η = ν) ∧
      ∀ μ η : HKMeasure X, IsMMStep (confinedNegPowerEnergy m q V) τ μ η →
        ν.toFiniteMeasure.toMeasure ≤ η.toFiniteMeasure.toMeasure := by
  let W : X → ℝ := fun x ↦ V x + 1 / (2 * τ)
  have hW : Continuous W := hV.add continuous_const
  obtain ⟨c, hc, hcW⟩ := isCompact_univ.exists_forall_le' hW.continuousOn (fun x _ ↦ hpos x)
  obtain ⟨ν, hν, _, hmin, huniq⟩ := confinedNegPowerEnergy_unique_global_minimiser m hq0 hq1
    hc hW.measurable (fun x ↦ hcW x (mem_univ x))
    (confinedNegPowerEnergy_compact_shift_integrable m hV hpos)
  have hshift (η : HKMeasure X) := confinedNegPowerEnergy_compact_hk_zero_mmFunctional
    (τ := τ) m hq0 hq1 hV η
  refine ⟨ν, hν, fun η ↦ ⟨fun h ↦ ?_, fun heq ζ ↦ ?_⟩, fun μ η hstep ↦ ?_⟩
  · have hopt : confinedNegPowerEnergy m q W η ≤ confinedNegPowerEnergy m q W ν := by
      simpa only [hshift] using h ν
    exact huniq η (le_antisymm hopt (hmin η))
  · rw [heq, hshift, hshift]
    exact hmin ζ
  · rw [hν]
    refine (withDensity_mono ?_).trans (Measure.withDensity_rnDeriv_le η.toFiniteMeasure.toMeasure m)
    filter_upwards [confinedNegPowerEnergy_compact_hk_step_local_density_floor m hq0 hq1 hV hτ
      hstep] with x hx
    exact (ENNReal.ofReal_le_ofReal hx.2.1).trans ENNReal.ofReal_toReal_le

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
private theorem cone_potential_lipschitz_bound (o : X) {Φ : X → ℝ} {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ x : X, |Φ x| ≤ M) (hΦ_lip : ∀ x y : X, |Φ x - Φ y| ≤ L * dist x y)
    (p₁ p₂ : PhysicalCone X) :
    |PhysicalCone.radius p₁ ^ 2 * Φ (PhysicalCone.baseWithDefault o p₁) -
        PhysicalCone.radius p₂ ^ 2 * Φ (PhysicalCone.baseWithDefault o p₂)| ≤
      (2 * M + Real.pi / 4 * L) * (PhysicalCone.radius p₁ + PhysicalCone.radius p₂) * dist p₁ p₂ := by
  have hC_nn : 0 ≤ 2 * M + Real.pi / 4 * L := by positivity
  rcases p₁ with ⟨u₁ | ⟨x₁, r₁⟩⟩ <;> rcases p₂ with ⟨u₂ | ⟨x₂, r₂⟩⟩
  · cases u₁; cases u₂
    simp [PhysicalCone.radius]
  · cases u₁
    have hr2 : 0 ≤ (r₂ : ℝ) := r₂.2.le
    change |0 ^ 2 * Φ o - (r₂ : ℝ) ^ 2 * Φ x₂| ≤
      (2 * M + Real.pi / 4 * L) * (0 + (r₂ : ℝ)) * dist PhysicalCone.apex (PhysicalCone.positive (x₂, r₂))
    rw [PhysicalCone.dist_apex_left, PhysicalCone.radius_positive, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), zero_add]
    have h1 : (r₂ : ℝ) ^ 2 * |Φ x₂| ≤ (r₂ : ℝ) ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hΦ_bdd x₂) (sq_nonneg _)
    change (r₂ : ℝ) ^ 2 * |Φ x₂| ≤ (2 * M + Real.pi / 4 * L) * (r₂ : ℝ) * (r₂ : ℝ)
    have hL_nn : 0 ≤ Real.pi / 4 * L := by positivity
    nlinarith [sq_nonneg (r₂ : ℝ)]
  · cases u₂
    have hr1 : 0 ≤ (r₁ : ℝ) := r₁.2.le
    change |(r₁ : ℝ) ^ 2 * Φ x₁ - 0 ^ 2 * Φ o| ≤
      (2 * M + Real.pi / 4 * L) * ((r₁ : ℝ) + 0) * dist (PhysicalCone.positive (x₁, r₁)) PhysicalCone.apex
    rw [PhysicalCone.dist_apex_right, PhysicalCone.radius_positive, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg _), add_zero]
    have h1 : (r₁ : ℝ) ^ 2 * |Φ x₁| ≤ (r₁ : ℝ) ^ 2 * M :=
      mul_le_mul_of_nonneg_left (hΦ_bdd x₁) (sq_nonneg _)
    change (r₁ : ℝ) ^ 2 * |Φ x₁| ≤ (2 * M + Real.pi / 4 * L) * (r₁ : ℝ) * (r₁ : ℝ)
    have hL_nn : 0 ≤ Real.pi / 4 * L := by positivity
    nlinarith [sq_nonneg (r₁ : ℝ)]
  · let q₁ := PhysicalCone.positive (x₁, r₁)
    let q₂ := PhysicalCone.positive (x₂, r₂)
    have hr1 : 0 < (r₁ : ℝ) := r₁.2
    have hr2 : 0 < (r₂ : ℝ) := r₂.2
    change |(r₁ : ℝ) ^ 2 * Φ x₁ - (r₂ : ℝ) ^ 2 * Φ x₂| ≤
      (2 * M + Real.pi / 4 * L) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂
    have hid : (r₁ : ℝ) ^ 2 * Φ x₁ - (r₂ : ℝ) ^ 2 * Φ x₂ =
        (r₁ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₁ + (r₂ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₂ +
          (r₁ : ℝ) * (r₂ : ℝ) * (Φ x₁ - Φ x₂) := by ring
    have hrad_lip : |(r₁ : ℝ) - (r₂ : ℝ)| ≤ dist q₁ q₂ := by
      have h1 := abs_dist_sub_le q₁ q₂ PhysicalCone.apex
      simpa only [q₁, q₂, PhysicalCone.dist_apex_right, PhysicalCone.radius_positive] using h1
    have ht1 : |(r₁ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₁| ≤ M * (r₁ : ℝ) * dist q₁ q₂ := by
      rw [abs_mul, abs_mul, abs_of_pos hr1]
      have h1 : (r₁ : ℝ) * |(r₁ : ℝ) - (r₂ : ℝ)| * |Φ x₁| ≤ (r₁ : ℝ) * dist q₁ q₂ * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrad_lip hr1.le) (hΦ_bdd x₁) (abs_nonneg _) (by positivity)
      linarith
    have ht2 : |(r₂ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₂| ≤ M * (r₂ : ℝ) * dist q₁ q₂ := by
      rw [abs_mul, abs_mul, abs_of_pos hr2]
      have h1 : (r₂ : ℝ) * |(r₁ : ℝ) - (r₂ : ℝ)| * |Φ x₂| ≤ (r₂ : ℝ) * dist q₁ q₂ * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrad_lip hr2.le) (hΦ_bdd x₂) (abs_nonneg _) (by positivity)
      linarith
    have ht3 : |(r₁ : ℝ) * (r₂ : ℝ) * (Φ x₁ - Φ x₂)| ≤
        (M + Real.pi / 4 * L) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := by
      rw [abs_mul, abs_of_pos (mul_pos hr1 hr2)]
      rcases le_or_gt Real.pi (dist x₁ x₂) with hpi | hpi
      · have hd_eq : dist q₁ q₂ = (r₁ : ℝ) + (r₂ : ℝ) :=
          PhysicalCone.dist_positive_of_pi_le (x₁, r₁) (x₂, r₂) hpi
        have hdiff : |Φ x₁ - Φ x₂| ≤ 2 * M := by
          calc
            |Φ x₁ - Φ x₂| ≤ |Φ x₁| + |Φ x₂| := abs_sub _ _
            _ ≤ M + M := add_le_add (hΦ_bdd x₁) (hΦ_bdd x₂)
            _ = 2 * M := by ring
        have ham : 2 * ((r₁ : ℝ) * (r₂ : ℝ)) ≤ ((r₁ : ℝ) + (r₂ : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg ((r₁ : ℝ) - (r₂ : ℝ))]
        have h1 : (r₁ : ℝ) * (r₂ : ℝ) * |Φ x₁ - Φ x₂| ≤ M * ((r₁ : ℝ) + (r₂ : ℝ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hdiff (mul_pos hr1 hr2).le
          nlinarith
        rw [hd_eq]
        have hL_nn : 0 ≤ Real.pi / 4 * L := by positivity
        nlinarith [sq_nonneg ((r₁ : ℝ) + (r₂ : ℝ))]
      · let θ : ℝ := dist x₁ x₂ / 2
        have hθ0 : 0 ≤ θ := div_nonneg dist_nonneg zero_le_two
        have hθpi : θ ≤ Real.pi / 2 := by dsimp only [θ]; linarith
        have hjordan : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0 hθpi
        have hdist_sin : dist x₁ x₂ ≤ Real.pi * Real.sin θ := by
          have h1 := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
          have h2 : Real.pi * (2 / Real.pi * θ) = dist x₁ x₂ := by
            dsimp only [θ]
            field_simp [Real.pi_pos.ne']
          linarith
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
        have hcos_eq : Real.cos (dist x₁ x₂) = 1 - 2 * Real.sin θ ^ 2 := by
          have h2θ : dist x₁ x₂ = 2 * θ := by dsimp only [θ]; ring
          rw [h2θ, Real.cos_two_mul']
          have := Real.sin_sq_add_cos_sq θ
          linarith
        have hd_sq : 4 * (r₁ : ℝ) * (r₂ : ℝ) * Real.sin θ ^ 2 ≤ dist q₁ q₂ ^ 2 := by
          have hsq := PhysicalCone.dist_sq q₁ q₂
          have hmin : min (dist x₁ x₂) Real.pi = dist x₁ x₂ := min_eq_left hpi.le
          change dist q₁ q₂ ^ 2 = (r₁ : ℝ) ^ 2 + (r₂ : ℝ) ^ 2 - 2 * (r₁ : ℝ) * (r₂ : ℝ) *
            Real.cos (min (dist x₁ x₂) Real.pi) at hsq
          rw [hmin, hcos_eq] at hsq
          nlinarith [sq_nonneg ((r₁ : ℝ) - (r₂ : ℝ))]
        have hprod_sin : 2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * Real.sin θ ≤ dist q₁ q₂ := by
          have h1 : (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * Real.sin θ) ^ 2 ≤ dist q₁ q₂ ^ 2 := by
            have hsq : (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * Real.sin θ) ^ 2 =
                4 * (r₁ : ℝ) * (r₂ : ℝ) * Real.sin θ ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hr1 hr2).le]
              ring
            linarith
          nlinarith [dist_nonneg (x := q₁) (y := q₂),
            mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ((r₁ : ℝ) * (r₂ : ℝ)))) hsin_nn]
        have ham : Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) ≤ ((r₁ : ℝ) + (r₂ : ℝ)) / 2 := by
          have h1 : Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) ^ 2 ≤ (((r₁ : ℝ) + (r₂ : ℝ)) / 2) ^ 2 := by
            rw [Real.sq_sqrt (mul_pos hr1 hr2).le]
            nlinarith [sq_nonneg ((r₁ : ℝ) - (r₂ : ℝ))]
          nlinarith [Real.sqrt_nonneg ((r₁ : ℝ) * (r₂ : ℝ))]
        have hprod_eq : (r₁ : ℝ) * (r₂ : ℝ) * Real.sin θ =
            (1 / 2) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * (2 * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * Real.sin θ) := by
          have hsq : Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) * Real.sqrt ((r₁ : ℝ) * (r₂ : ℝ)) =
              (r₁ : ℝ) * (r₂ : ℝ) := Real.mul_self_sqrt (mul_pos hr1 hr2).le
          nlinarith
        have hkey : (r₁ : ℝ) * (r₂ : ℝ) * dist x₁ x₂ ≤
            (Real.pi / 4) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := by
          have h1 : (r₁ : ℝ) * (r₂ : ℝ) * dist x₁ x₂ ≤ Real.pi * ((r₁ : ℝ) * (r₂ : ℝ) * Real.sin θ) := by
            have := mul_le_mul_of_nonneg_left hdist_sin (mul_pos hr1 hr2).le
            linarith
          have h2 : (r₁ : ℝ) * (r₂ : ℝ) * Real.sin θ ≤ (1 / 4) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := by
            rw [hprod_eq]
            have h3 := mul_le_mul ham hprod_sin
              (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hsin_nn) (by linarith)
            linarith
          nlinarith [Real.pi_pos]
        have hlip_mul := mul_le_mul_of_nonneg_left (hΦ_lip x₁ x₂) (mul_pos hr1 hr2).le
        have hL_key := mul_le_mul_of_nonneg_left hkey hL
        have hM_nn : 0 ≤ M * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := by positivity
        nlinarith
    rw [hid]
    calc
      |(r₁ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₁ + (r₂ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₂ +
          (r₁ : ℝ) * (r₂ : ℝ) * (Φ x₁ - Φ x₂)|
          ≤ |(r₁ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₁ + (r₂ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₂| +
              |(r₁ : ℝ) * (r₂ : ℝ) * (Φ x₁ - Φ x₂)| := abs_add_le _ _
      _ ≤ |(r₁ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₁| + |(r₂ : ℝ) * ((r₁ : ℝ) - (r₂ : ℝ)) * Φ x₂| +
            |(r₁ : ℝ) * (r₂ : ℝ) * (Φ x₁ - Φ x₂)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ M * (r₁ : ℝ) * dist q₁ q₂ + M * (r₂ : ℝ) * dist q₁ q₂ +
            (M + Real.pi / 4 * L) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := add_le_add (add_le_add ht1 ht2) ht3
      _ = (2 * M + Real.pi / 4 * L) * ((r₁ : ℝ) + (r₂ : ℝ)) * dist q₁ q₂ := by ring

/-- `[on actual measures]` **Unconditional explicit `HK` metric slope bound for any strictly positive
density `μ = ρ m` with bounded Lipschitz chemical potential `Φ = V - q ρ^{q-1}` on compact `X`.**
Supplies explicit concrete initial data in `regularSet φ dens j` without requiring any JKO step
regularization. -/
theorem metricSlope_confinedNegPowerEnergy_le_of_lipschitz
    (m : Measure X) [IsFiniteMeasure m] {q c M_Φ L_Φ : ℝ} {V ρ : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hc : 0 < c) (hM : 0 ≤ M_Φ) (hL : 0 ≤ L_Φ)
    (hρ_meas : Measurable ρ) (hρ_lo : ∀ x : X, c ≤ ρ x)
    (hΦ_bdd : ∀ x : X, |V x - q * ρ x ^ (q - 1)| ≤ M_Φ)
    (hΦ_lip : ∀ x y : X, |(V x - q * ρ x ^ (q - 1)) - (V y - q * ρ y ^ (q - 1))| ≤ L_Φ * dist x y)
    (μ : HKMeasure X)
    (hμ_eq : (μ.toFiniteMeasure : Measure X) = m.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    metricSlope (confinedNegPowerEnergy m q V) μ ≤
      ((2 * (2 * M_Φ + Real.pi / 4 * L_Φ) * Real.sqrt (μ.toFiniteMeasure.mass : ℝ) : ℝ) : EReal) := by
  let φ := confinedNegPowerEnergy m q V
  let Φ : X → ℝ := fun x ↦ V x - q * ρ x ^ (q - 1)
  let C_Φ : ℝ := 2 * M_Φ + Real.pi / 4 * L_Φ
  have hC_nn : 0 ≤ C_Φ := by dsimp only [C_Φ]; positivity
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hμ_dom : μ ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ).2.2.1
  rcases isEmpty_or_nonempty X with hX | hX
  · have hslope0 : metricSlope φ μ = 0 := by
      have heq (ν : HKMeasure X) : ν = μ :=
        HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))
      have hc' : ({μ}ᶜ : Set (HKMeasure X)) = ∅ := by ext ν; simp [heq ν]
      simp only [metricSlope, hμ_dom, ite_true, hc', nhdsWithin_empty, limsup_bot, max_bot_right]
    rw [hslope0]
    exact EReal.coe_nonneg.mpr (by positivity)
  obtain ⟨o⟩ := hX
  have hΦ_cont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L_Φ + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |Φ y - Φ x| ≤ L_Φ * dist y x := hΦ_lip y x
      _ ≤ (L_Φ + 1) * dist y x := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L_Φ + 1) * (ε / (L_Φ + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hρ_pos : ∀ x : X, 0 < ρ x := fun x ↦ hc.trans_le (hρ_lo x)
  have hrn_μ : measureDensity μ m =ᵐ[m] ρ := by
    have h := Measure.rnDeriv_withDensity m hρ_meas.ennreal_ofReal
    filter_upwards [h] with x hx
    change ((μ.toFiniteMeasure : Measure X).rnDeriv m x).toReal = ρ x
    rw [hμ_eq, hx, ENNReal.toReal_ofReal (hρ_pos x).le]
  -- Subdifferential inequality `(φ μ).toReal - (φ ν).toReal ≤ ∫ Φ dμ - ∫ Φ dν` for EVERY `ν : HKMeasure X`
  have hsubdiff : ∀ ν : HKMeasure X,
      (φ μ).toReal - (φ ν).toReal ≤
        ∫ x, Φ x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, Φ x ∂(ν.toFiniteMeasure : Measure X) := by
    intro ν
    obtain ⟨hV_μ, hρ_μ, _, _⟩ := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ
    obtain ⟨hV_ν, hρ_ν, _, _⟩ := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν
    have hΦ_μ : Integrable Φ (μ.toFiniteMeasure : Measure X) :=
      hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΦ_ν : Integrable Φ (ν.toFiniteMeasure : Measure X) :=
      hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    obtain ⟨hV_ν_ac, hV_ν_s, hV_ν_split⟩ := integrable_measureDensity_split m ν hV_ν
    obtain ⟨hΦ_ν_ac, hΦ_ν_s, hΦ_ν_split⟩ := integrable_measureDensity_split m ν hΦ_ν
    obtain ⟨hV_μ_ac, hV_μ_s, hV_μ_split⟩ := integrable_measureDensity_split m μ hV_μ
    obtain ⟨hΦ_μ_ac, hΦ_μ_s, hΦ_μ_split⟩ := integrable_measureDensity_split m μ hΦ_μ
    have hsing_μ : (μ.toFiniteMeasure : Measure X).singularPart m = 0 := by
      rw [hμ_eq]
      exact (Measure.singularPart_eq_zero _ _).mpr (withDensity_absolutelyContinuous _ _)
    rw [hsing_μ, integral_zero_measure, add_zero] at hV_μ_split hΦ_μ_split
    have hsing_le : ∫ x, Φ x ∂((ν.toFiniteMeasure : Measure X).singularPart m) ≤
        ∫ x, V x ∂((ν.toFiniteMeasure : Measure X).singularPart m) := by
      refine integral_mono hΦ_ν_s hV_ν_s fun x ↦ ?_
      have hpos : 0 ≤ q * ρ x ^ (q - 1) := mul_nonneg hq0.le (Real.rpow_nonneg (hρ_pos x).le _)
      dsimp only [Φ]
      linarith
    have hLHS_int : Integrable (fun x ↦ Φ x * measureDensity ν m x - Φ x * measureDensity μ m x) m :=
      hΦ_ν_ac.sub hΦ_μ_ac
    have hRHS_int : Integrable (fun x ↦ (V x * measureDensity ν m x - measureDensity ν m x ^ q) -
        (V x * measureDensity μ m x - measureDensity μ m x ^ q)) m :=
      (hV_ν_ac.sub hρ_ν).sub (hV_μ_ac.sub hρ_μ)
    have hac_le :
        ∫ x, (Φ x * measureDensity ν m x - Φ x * measureDensity μ m x) ∂m ≤
          ∫ x, ((V x * measureDensity ν m x - measureDensity ν m x ^ q) -
            (V x * measureDensity μ m x - measureDensity μ m x ^ q)) ∂m := by
      refine integral_mono_ae hLHS_int hRHS_int ?_
      filter_upwards [hrn_μ] with x hx
      rw [hx]
      have ht := rpow_sub_le_tangent hq0 hq1 (hρ_pos x) (measureDensity_nonneg ν m x)
      dsimp only [Φ]
      linarith
    have hrhs_split :
        ∫ x, ((V x * measureDensity ν m x - measureDensity ν m x ^ q) -
            (V x * measureDensity μ m x - measureDensity μ m x ^ q)) ∂m =
          (∫ x, V x * measureDensity ν m x ∂m - ∫ x, measureDensity ν m x ^ q ∂m) -
            (∫ x, V x * measureDensity μ m x ∂m - ∫ x, measureDensity μ m x ^ q ∂m) := by
      have h1 := integral_sub (hV_ν_ac.sub hρ_ν) (hV_μ_ac.sub hρ_μ)
      simp only [Pi.sub_apply] at h1
      rw [h1, integral_sub hV_ν_ac hρ_ν, integral_sub hV_μ_ac hρ_μ]
    rw [integral_sub hΦ_ν_ac hΦ_μ_ac, hrhs_split] at hac_le
    have hval_μ : (φ μ).toReal =
        ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, measureDensity μ m x ^ q ∂m := by
      dsimp only [φ]
      rw [confinedNegPowerEnergy_of_dom m q V μ ⟨hV_μ, hρ_μ⟩, EReal.toReal_coe]
    have hval_ν : (φ ν).toReal =
        ∫ x, V x ∂(ν.toFiniteMeasure : Measure X) - ∫ x, measureDensity ν m x ^ q ∂m := by
      dsimp only [φ]
      rw [confinedNegPowerEnergy_of_dom m q V ν ⟨hV_ν, hρ_ν⟩, EReal.toReal_coe]
    linarith
  -- Quantitative `HK` bound for `∫ Φ dμ - ∫ Φ dν` via an optimal spherical cone plan
  have hdiff_hk : ∀ ν : HKMeasure X,
      (φ μ).toReal - (φ ν).toReal ≤
        C_Φ * Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ))) * dist μ ν := by
    intro ν
    obtain ⟨β, hβ, hopt⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
    let P : Measure (PhysicalCone X × PhysicalCone X) := β.toMeasure
    have hΦ_nonneg : ∀ x : X, 0 ≤ Φ x + M_Φ := fun x ↦ by linarith [(abs_le.mp (hΦ_bdd x)).1]
    have hΦ_meas : Measurable Φ := hΦ_cont.measurable
    have hrad1_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦ PhysicalCone.radius z.1 ^ 2) P :=
      (integrable_radiusSq_moment β.toFiniteMeasure 0 μ.toFiniteMeasure hβ.1.1).1
    have hrad1_eq : ∫ z, PhysicalCone.radius z.1 ^ 2 ∂P = (μ.toFiniteMeasure.mass : ℝ) :=
      (integrable_radiusSq_moment β.toFiniteMeasure 0 μ.toFiniteMeasure hβ.1.1).2
    have hrad2_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦ PhysicalCone.radius z.2 ^ 2) P :=
      (integrable_radiusSq_moment β.toFiniteMeasure 1 ν.toFiniteMeasure hβ.1.2).1
    have hrad2_eq : ∫ z, PhysicalCone.radius z.2 ^ 2 ∂P = (ν.toFiniteMeasure.mass : ℝ) :=
      (integrable_radiusSq_moment β.toFiniteMeasure 1 ν.toFiniteMeasure hβ.1.2).2
    have hpair_int (i : Fin 2) (η : HKMeasure X) (hmarg : homogeneousMarginalAt i β.toFiniteMeasure = η.toFiniteMeasure.toMeasure) :
        Integrable (fun z : PhysicalCone X × PhysicalCone X ↦
          PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z))) P ∧
        ∫ z, PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) ∂P =
          ∫ x, Φ x ∂(η.toFiniteMeasure : Measure X) := by
      have hcoord_meas : Measurable (ConePair.coord i : PhysicalCone X × PhysicalCone X → PhysicalCone X) :=
        ConePair.measurable_coord i
      have hbase_meas : Measurable (PhysicalCone.baseWithDefault o : PhysicalCone X → X) :=
        LogEntropyTransport.measurable_baseWithDefault o
      have hrad_i_int : Integrable (fun z ↦ PhysicalCone.radius (ConePair.coord i z) ^ 2) P := by
        fin_cases i
        · exact hrad1_int
        · exact hrad2_int
      have hrad_i_eq : ∫ z, PhysicalCone.radius (ConePair.coord i z) ^ 2 ∂P =
          (η.toFiniteMeasure.mass : ℝ) := by
        exact (integrable_radiusSq_moment β.toFiniteMeasure i η.toFiniteMeasure hmarg).2
      have hfn_meas : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
          PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z))) :=
        ((PhysicalCone.measurable_radius.comp hcoord_meas).pow_const 2).mul
          (hΦ_meas.comp (hbase_meas.comp hcoord_meas))
      have hfn_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦
          PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z))) P := by
        refine (hrad_i_int.const_mul M_Φ).mono' hfn_meas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 := mul_le_mul_of_nonneg_left (hΦ_bdd (PhysicalCone.baseWithDefault o (ConePair.coord i z)))
          (sq_nonneg (PhysicalCone.radius (ConePair.coord i z)))
        linarith
      have hshift_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦
          PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ)) P := by
        have heq : (fun z : PhysicalCone X × PhysicalCone X ↦
            PhysicalCone.radius (ConePair.coord i z) ^ 2 *
              (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ)) =
            fun z ↦ PhysicalCone.radius (ConePair.coord i z) ^ 2 *
              Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) +
                M_Φ * PhysicalCone.radius (ConePair.coord i z) ^ 2 := by
          funext z; ring
        rw [heq]
        exact hfn_int.add (hrad_i_int.const_mul M_Φ)
      have hΦshift_int_η : Integrable (fun x ↦ Φ x + M_Φ) (η.toFiniteMeasure : Measure X) :=
        (hΦ_cont.add continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hlint := lintegral_homogeneousMarginalAt i β.toFiniteMeasure
        (f := fun x ↦ ENNReal.ofReal (Φ x + M_Φ)) ((hΦ_meas.add measurable_const).ennreal_ofReal)
      rw [hmarg] at hlint
      have hlift_eq : ∀ z : PhysicalCone X × PhysicalCone X,
          PhysicalCone.liftTest (fun x ↦ ENNReal.ofReal (Φ x + M_Φ)) (ConePair.coord i z) =
            ENNReal.ofReal (PhysicalCone.radius (ConePair.coord i z) ^ 2 *
              (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ)) := by
        intro z
        rcases ConePair.coord i z with ⟨u | ⟨x, r⟩⟩
        · simp [PhysicalCone.liftTest, PhysicalCone.radius]
        · simp only [PhysicalCone.liftTest, PhysicalCone.radius, PhysicalCone.baseWithDefault,
            Sum.elim_inr]
          rw [ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [hlift_eq] at hlint
      have hint_shift : ∫ x, (Φ x + M_Φ) ∂(η.toFiniteMeasure : Measure X) =
          ∫ z, PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ) ∂P := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hΦ_nonneg)
              hΦshift_int_η.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae
              (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (hΦ_nonneg _))
              hshift_int.aestronglyMeasurable,
          hlint]
        rfl
      have hη_add : ∫ x, (Φ x + M_Φ) ∂(η.toFiniteMeasure : Measure X) =
          ∫ x, Φ x ∂(η.toFiniteMeasure : Measure X) + M_Φ * (η.toFiniteMeasure.mass : ℝ) := by
        rw [integral_add (hΦ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const M_Φ), integral_const, smul_eq_mul, Measure.real,
          ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, mul_comm]
      have hP_add : ∫ z, PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ) ∂P =
          (∫ z, PhysicalCone.radius (ConePair.coord i z) ^ 2 *
            Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) ∂P) +
            M_Φ * (η.toFiniteMeasure.mass : ℝ) := by
        have heq : (fun z : PhysicalCone X × PhysicalCone X ↦
            PhysicalCone.radius (ConePair.coord i z) ^ 2 *
              (Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) + M_Φ)) =
            fun z ↦ PhysicalCone.radius (ConePair.coord i z) ^ 2 *
              Φ (PhysicalCone.baseWithDefault o (ConePair.coord i z)) +
                M_Φ * PhysicalCone.radius (ConePair.coord i z) ^ 2 := by
          funext z; ring
        rw [heq, integral_add hfn_int (hrad_i_int.const_mul M_Φ), integral_const_mul, hrad_i_eq]
      exact ⟨hfn_int, by linarith⟩
    obtain ⟨hf1_int, hf1_eq⟩ := hpair_int 0 μ hβ.1.1
    obtain ⟨hf2_int, hf2_eq⟩ := hpair_int 1 ν hβ.1.2
    have hmap_id : β.toFiniteMeasure.map (fun z : PhysicalCone X × PhysicalCone X ↦ (z.1, z.2)) =
        β.toFiniteMeasure := FiniteMeasureOps.map_id β.toFiniteMeasure
    have hdist_sq_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦ dist z.1 z.2 ^ 2) P :=
      integrable_sq_dist_of_admissible_pair β.toFiniteMeasure measurable_fst measurable_snd
        (hmap_id.symm ▸ hβ.1)
    have hdist_sq_eq : ∫ z, dist z.1 z.2 ^ 2 ∂P = dist μ ν ^ 2 := by
      rw [HKMeasure.dist_eq_hkDistance]
      exact integral_sq_dist_eq_hkDistance_sq_of_optimal β.toFiniteMeasure
        measurable_fst measurable_snd (hmap_id.symm ▸ hβ.1) (hmap_id.symm ▸ hopt)
    have hR_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦
        (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2) P := by
      have hmeas : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
          (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2) :=
        ((PhysicalCone.measurable_radius.comp measurable_fst).add
          (PhysicalCone.measurable_radius.comp measurable_snd)).pow_const 2
      refine ((hrad1_int.add hrad2_int).const_mul 2).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (PhysicalCone.radius z.1 - PhysicalCone.radius z.2)]
    have hR_le : ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2 ∂P ≤
        2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ)) := by
      have h1 := integral_mono hR_int ((hrad1_int.add hrad2_int).const_mul 2) fun z ↦ by
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (PhysicalCone.radius z.1 - PhysicalCone.radius z.2)]
      rw [integral_const_mul] at h1
      simp only [Pi.add_apply] at h1
      rw [integral_add hrad1_int hrad2_int, hrad1_eq, hrad2_eq] at h1
      exact h1
    have hprod_int : Integrable (fun z : PhysicalCone X × PhysicalCone X ↦
        (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2) P := by
      have hmeas : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
          (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2) :=
        ((PhysicalCone.measurable_radius.comp measurable_fst).add
          (PhysicalCone.measurable_radius.comp measurable_snd)).mul continuous_dist.measurable
      refine ((hR_int.add hdist_sq_int).const_mul (1 / 2)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (PhysicalCone.radius_nonneg _)
        (PhysicalCone.radius_nonneg _)) dist_nonneg)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg ((PhysicalCone.radius z.1 + PhysicalCone.radius z.2) - dist z.1 z.2)]
    have hI_le : ∫ x, Φ x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, Φ x ∂(ν.toFiniteMeasure : Measure X) ≤
        C_Φ * ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2 ∂P := by
      rw [← hf1_eq, ← hf2_eq, ← integral_sub hf1_int hf2_int, ← integral_const_mul]
      refine integral_mono (hf1_int.sub hf2_int) (hprod_int.const_mul C_Φ) fun z ↦ ?_
      have hpt := cone_potential_lipschitz_bound o hM hL hΦ_bdd hΦ_lip z.1 z.2
      change PhysicalCone.radius z.1 ^ 2 * Φ (PhysicalCone.baseWithDefault o z.1) -
          PhysicalCone.radius z.2 ^ 2 * Φ (PhysicalCone.baseWithDefault o z.2) ≤
        C_Φ * ((PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2)
      dsimp only [C_Φ, Φ] at hpt ⊢
      linarith [le_abs_self (PhysicalCone.radius z.1 ^ 2 * Φ (PhysicalCone.baseWithDefault o z.1) -
        PhysicalCone.radius z.2 ^ 2 * Φ (PhysicalCone.baseWithDefault o z.2))]
    -- Elementary Cauchy-Schwarz via AM-GM for all `t > 0`
    let A : ℝ := ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2 ∂P
    let B : ℝ := ∫ z, dist z.1 z.2 ^ 2 ∂P
    have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hCS : ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2 ∂P ≤
        Real.sqrt A * Real.sqrt B := by
      have hquad : ∀ t : ℝ, 0 < t →
          ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2 ∂P ≤
            (t / 2) * A + (1 / (2 * t)) * B := by
        intro t ht
        have h1 := integral_mono hprod_int ((hR_int.const_mul (t / 2)).add (hdist_sq_int.const_mul (1 / (2 * t))))
          fun z ↦ by
            have h2 := sq_nonneg (t * (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) - dist z.1 z.2)
            have h3 : (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2 * (2 * t) ≤
                t ^ 2 * (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2 + dist z.1 z.2 ^ 2 := by
              nlinarith
            have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)).mpr h3
            dsimp only [Pi.add_apply]
            have h5 : (t ^ 2 * (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2 + dist z.1 z.2 ^ 2) / (2 * t) =
                t / 2 * (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) ^ 2 + 1 / (2 * t) * dist z.1 z.2 ^ 2 := by
              field_simp [ht.ne']
            linarith
        simp only [Pi.add_apply] at h1
        rw [integral_add (hR_int.const_mul _) (hdist_sq_int.const_mul _),
          integral_const_mul, integral_const_mul] at h1
        exact h1
      rcases hB_nn.eq_or_lt with hB0 | hBpos
      · rw [← hB0, Real.sqrt_zero, mul_zero]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h1 := hquad (ε / (A + 1)) (div_pos hε (by linarith))
        rw [← hB0, mul_zero, add_zero] at h1
        have h2 : ε / (A + 1) / 2 * A ≤ ε := by
          have : A / (A + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have h3 : ε / (A + 1) / 2 * A = (ε / 2) * (A / (A + 1)) := by ring
          nlinarith
        linarith
      · rcases hA_nn.eq_or_lt with hA0 | hApos
        · rw [← hA0, Real.sqrt_zero, zero_mul]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          have h1 := hquad ((B + 1) / ε) (div_pos (by linarith) hε)
          rw [← hA0, mul_zero, zero_add] at h1
          have h2 : 1 / (2 * ((B + 1) / ε)) * B ≤ ε := by
            have h3 : 1 / (2 * ((B + 1) / ε)) * B = (ε / 2) * (B / (B + 1)) := by
              field_simp [hε.ne', (show (0 : ℝ) < B + 1 by linarith).ne']
            have : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            nlinarith
          linarith
        · have ht_pos : 0 < Real.sqrt B / Real.sqrt A :=
            div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
          have h1 := hquad (Real.sqrt B / Real.sqrt A) ht_pos
          have heq : Real.sqrt B / Real.sqrt A / 2 * A +
              1 / (2 * (Real.sqrt B / Real.sqrt A)) * B = Real.sqrt A * Real.sqrt B := by
            have hAs := Real.sq_sqrt hA_nn
            have hBs := Real.sq_sqrt hB_nn
            have hAn := (Real.sqrt_pos.mpr hApos).ne'
            have hBn := (Real.sqrt_pos.mpr hBpos).ne'
            field_simp [hAn, hBn]
            nlinarith
          linarith
    have hsqrtA : Real.sqrt A ≤ Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ))) :=
      Real.sqrt_le_sqrt hR_le
    have hsqrtB : Real.sqrt B = dist μ ν := by
      dsimp only [B]
      rw [hdist_sq_eq, Real.sqrt_sq dist_nonneg]
    calc
      (φ μ).toReal - (φ ν).toReal
          ≤ ∫ x, Φ x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, Φ x ∂(ν.toFiniteMeasure : Measure X) := hsubdiff ν
      _ ≤ C_Φ * ∫ z, (PhysicalCone.radius z.1 + PhysicalCone.radius z.2) * dist z.1 z.2 ∂P := hI_le
      _ ≤ C_Φ * (Real.sqrt A * Real.sqrt B) := mul_le_mul_of_nonneg_left hCS hC_nn
      _ ≤ C_Φ * (Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ))) * dist μ ν) := by
            rw [hsqrtB]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrtA dist_nonneg) hC_nn
      _ = C_Φ * Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ))) * dist μ ν := by
            ring
  -- Pass to `metricSlope` via `metricSlope_le_of_eventually`
  let S : ℝ := 2 * C_Φ * Real.sqrt (μ.toFiniteMeasure.mass : ℝ)
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  refine metricSlope_le_of_eventually hbot hμ_dom hS_nn fun ε hε ↦ ?_
  have hcont : Continuous (fun ν : HKMeasure X ↦
      C_Φ * Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ)))) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_const.add (NNReal.continuous_coe.comp
        (FiniteMeasure.continuous_mass.comp HKMeasure.continuous_toFiniteMeasure)))))
  have hval : C_Φ * Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (μ.toFiniteMeasure.mass : ℝ))) = S := by
    have h4 : 2 * ((μ.toFiniteMeasure.mass : ℝ) + (μ.toFiniteMeasure.mass : ℝ)) =
        4 * (μ.toFiniteMeasure.mass : ℝ) := by ring
    rw [h4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    dsimp only [S]
    ring
  have hev : ∀ᶠ ν in 𝓝 μ,
      C_Φ * Real.sqrt (2 * ((μ.toFiniteMeasure.mass : ℝ) + (ν.toFiniteMeasure.mass : ℝ))) < S + ε := by
    have ht := hcont.tendsto μ
    rw [hval] at ht
    exact ht.eventually (gt_mem_nhds (by linarith))
  filter_upwards [nhdsWithin_le_nhds hev] with ν hν _
  exact (hdiff_hk ν).trans (mul_le_mul_of_nonneg_right hν.le dist_nonneg)

/-! ## Part 5: Density-Horizon Assembly, `(A3)` Recovery, and Compact-Ball `HK` `EVI` Flow (`[on actual measures]`) -/

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_stationary_profile_below {q M : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hM : 0 < M) {V : X → ℝ} (hV : Continuous V) :
    ∃ a : ℝ, 0 ≤ a ∧ (∀ x, 0 < V x + a) ∧
      ∀ x, (q / (V x + a)) ^ (1 / (1 - q)) ≤ 1 / M := by
  obtain ⟨L, hL⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let a := max 0 (q * M ^ (1 - q) - L) + 1
  have hlow (x : X) : q * M ^ (1 - q) ≤ V x + a := by
    have h1 := hL (show V x ∈ V '' univ from ⟨x, mem_univ _, rfl⟩)
    have h2 := le_max_right 0 (q * M ^ (1 - q) - L)
    dsimp only [a]
    linarith
  have hp : 0 < q * M ^ (1 - q) := mul_pos hq (Real.rpow_pos_of_pos hM _)
  refine ⟨a, by dsimp [a]; positivity, fun x ↦ hp.trans_le (hlow x), fun x ↦ ?_⟩
  have hratio : q / (V x + a) ≤ (M⁻¹) ^ (1 - q) := by
    rw [Real.inv_rpow hM.le, ← one_div, div_le_div_iff₀ (hp.trans_le (hlow x))
      (Real.rpow_pos_of_pos hM _), one_mul]
    exact hlow x
  have hlo := Real.rpow_le_rpow (div_nonneg hq.le (hp.trans_le (hlow x)).le) hratio
    (by positivity : 0 ≤ 1 / (1 - q))
  rw [← Real.rpow_mul (inv_nonneg.mpr hM.le), mul_one_div_cancel (sub_ne_zero.mpr hq1.ne'),
    Real.rpow_one] at hlo
  simpa only [one_div] using hlo

/-- Fixed positive density profile below every datum in a given density class.
It propagates through arbitrary finite sequences of exact steps of positive,
possibly unequal sizes. -/
theorem confinedNegPowerEnergy_hk_scheme_floor (m : Measure X) [IsFiniteMeasure m]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (j₀ : ℕ) :
    ∃ l : ℝ, 0 < l ∧ ∀ {U : ℕ → HKMeasure X} {τ : ℕ → ℝ} {n : ℕ},
      recoveryDensityClass m j₀ (U 0) → (∀ k < n, 0 < τ k) →
      (∀ k < n, IsMMStep (confinedNegPowerEnergy m q V) (τ k) (U k) (U (k + 1))) →
      ENNReal.ofReal l • m ≤ (U n).toFiniteMeasure.toMeasure := by
  let M : ℝ := (j₀ : ℝ) + 2
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨a, ha, hW, hlo⟩ := exists_stationary_profile_below hq0 hq1 hM hV
  let b := fun x ↦ (q / (V x + a)) ^ (1 / (1 - q))
  have hcont : Continuous b := (continuous_const.div (hV.add continuous_const)
    fun x ↦ (hW x).ne').rpow_const fun x ↦ Or.inl (div_pos hq0 (hW x)).ne'
  have hb : ∀ x, 0 < b x := fun x ↦ Real.rpow_pos_of_pos (div_pos hq0 (hW x)) _
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (hcont.inv₀ (fun x ↦ (hb x).ne')).continuousOn
  let l := 1 / (|C| + 1)
  have hl : 0 < l := by dsimp [l]; positivity
  have hlb (x : X) : l ≤ b x := by
    have hi : (b x)⁻¹ ≤ C := hC ⟨x, mem_univ x, rfl⟩
    have hi' : (b x)⁻¹ ≤ |C| + 1 := by linarith [le_abs_self C]
    calc
      l ≤ 1 / (b x)⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr (hb x)) hi'
      _ = b x := by simp
  let β := m.withDensity (fun x ↦ ENNReal.ofReal (b x))
  refine ⟨l, hl, ?_⟩
  intro U τ n hinit hτ steps
  have hstart : β ≤ (U 0).toFiniteMeasure.toMeasure := by
    apply le_trans _ (Measure.withDensity_rnDeriv_le (U 0).toFiniteMeasure.toMeasure m)
    apply withDensity_mono
    filter_upwards [hinit.2, Measure.rnDeriv_lt_top (U 0).toFiniteMeasure.toMeasure m] with x hx hfin
    exact (ENNReal.ofReal_le_ofReal ((hlo x).trans hx.1)).trans_eq (ENNReal.ofReal_toReal hfin.ne)
  have hi : ∀ k ≤ n, β ≤ (U k).toFiniteMeasure.toMeasure := by
    intro k
    induction k with
    | zero => exact fun _ ↦ hstart
    | succ k ih =>
      intro hk
      have hlt : k < n := hk
      exact confinedNegPowerEnergy_hk_stationary_floor m hq0 hq1 hV ha hW (hτ k hlt)
        (steps k hlt) (ih hlt.le)
  apply le_trans _ (hi n le_rfl)
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hlb x))

private theorem ac_and_density_bounds_of_sandwich (m : Measure X) [IsFiniteMeasure m]
    {μ : HKMeasure X} {l M : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M)
    (hlo : ENNReal.ofReal l • m ≤ μ.toFiniteMeasure.toMeasure)
    (hhi : μ.toFiniteMeasure.toMeasure ≤ ENNReal.ofReal M • m) :
    μ.toFiniteMeasure.toMeasure ≪ m ∧ ∀ᵐ x ∂m, l ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ M := by
  have dens (c : ℝ) (hc : 0 ≤ c) :
      ∀ᵐ x ∂m, ((ENNReal.ofReal c • m).rnDeriv m x).toReal = c := by
    rw [← withDensity_const]
    filter_upwards [Measure.rnDeriv_withDensity m (measurable_const (a := ENNReal.ofReal c))]
      with x hx
    rw [hx, ENNReal.toReal_ofReal hc]
  have fin (c : ℝ) : IsFiniteMeasure (ENNReal.ofReal c • m) := by
    rw [← withDensity_const]
    exact isFiniteMeasure_withDensity_ofReal (integrable_const c).hasFiniteIntegral
  let _ := fin l
  let _ := fin M
  refine ⟨hhi.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _), ?_⟩
  filter_upwards [measureDensity_mono_ae m (ν := ⟨⟨_, fin l⟩⟩) (μ := μ) hlo,
    measureDensity_mono_ae m (ν := μ) (μ := ⟨⟨_, fin M⟩⟩) hhi, dens l hl, dens M hM]
    with x hlo' hhi' hl' hM'
  exact ⟨hl' ▸ hlo', hM' ▸ hhi'⟩

/-- A one-step upper density estimate for all levels at least the threshold.
Only the source must be equivalent to the reference. The conclusion bounds
the entire target measure, including any singular part. -/
def HKStepUpperCap (m : Measure X) (φ : HKMeasure X → EReal) (M₀ : ℝ) : Prop :=
  ∃ C τcap : ℝ, 0 ≤ C ∧ 0 < τcap ∧ ∀ {τ M : ℝ} {μ ν : HKMeasure X},
    0 < τ → τ ≤ τcap → M₀ ≤ M →
    μ.toFiniteMeasure.toMeasure ≪ m → m ≪ μ.toFiniteMeasure.toMeasure →
    μ.toFiniteMeasure.toMeasure ≤ ENNReal.ofReal ((1 - C * τ) * M) • m →
    IsMMStep φ τ μ ν → ν.toFiniteMeasure.toMeasure ≤ ENNReal.ofReal M • m

/-- The compact HK density horizon requires only the one-step geometric upper
comparison. The lower bound, solvability and all iteration constants are derived.
The upper comparison only needs sources equivalent to the reference. -/
theorem confinedNegPowerEnergy_compact_density_horizon_of_upperCap (m : Measure X) [IsFiniteMeasure m]
    {q ℓ T : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hℓ : 0 ≤ ℓ) (hT : 0 < T) (j₀ : ℕ)
    (hcap : HKStepUpperCap m (confinedNegPowerEnergy m q V) ((j₀ : ℝ) + 2)) :
    ∃ j₁ : ℕ, ∃ τstar : ℝ, ∀ x₀ : HKMeasure X, recoveryDensityClass m j₀ x₀ →
      Horizon (confinedNegPowerEnergy m q V) ℓ {z | recoveryDensityClass m j₁ z} x₀ T τstar := by
  obtain ⟨C, τcap, hC, hτcap, upper⟩ := hcap
  let M₀ : ℝ := (j₀ : ℝ) + 2
  have hM₀ : 0 < M₀ := by dsimp [M₀]; positivity
  obtain ⟨l, hl, floor_all⟩ := confinedNegPowerEnergy_hk_scheme_floor m hq0 hq1 hV j₀
  obtain ⟨C₀, _, hW, _⟩ := exists_stationary_profile_below hq0 hq1 hM₀ hV
  obtain ⟨he, solvable⟩ := confinedNegPowerEnergy_compact_exists_uniform_mmStep m hq0 hq1 hV hW
  let τstar := min 1 (min τcap (min (1 / (2 * C + 1)) (min (1 / (4 * max C₀ 0 + 1)) (1 / (2 * ℓ + 1)))))
  have htstar : 0 < τstar := lt_min one_pos (lt_min hτcap
    (lt_min (by positivity) (lt_min he (by positivity))))
  have hcuts : τstar ≤ 1 ∧ τstar ≤ τcap ∧ τstar ≤ 1 / (2 * C + 1) ∧
      τstar ≤ 1 / (4 * max C₀ 0 + 1) ∧ τstar ≤ 1 / (2 * ℓ + 1) := by
    simpa only [τstar, le_min_iff] using le_refl τstar
  let F := M₀ * Real.exp (2 * C * (T + 1))
  obtain ⟨j₁, hj⟩ := exists_nat_ge (max (1 / l) F)
  have hloJ : 1 / ((j₁ : ℝ) + 2) ≤ l := by
    have hbound : 1 / l ≤ (j₁ : ℝ) + 2 := by linarith [(le_max_left (1 / l) F).trans hj]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [(div_le_iff₀ hl).mp hbound])
  have hhiJ : F ≤ (j₁ : ℝ) + 2 := by linarith [(le_max_right (1 / l) F).trans hj]
  refine ⟨j₁, τstar, fun x₀ hinit ↦ ⟨htstar, hcuts.1, ?_, ?_⟩⟩
  · have h := (le_div_iff₀ (by positivity : 0 < 2 * ℓ + 1)).mp hcuts.2.2.2.2
    nlinarith
  intro τ hτ ht U h0 n hn steps
  have hstart : recoveryDensityClass m j₀ (U 0) := h0 ▸ hinit
  have hpartial (k : ℕ) (hk : k ≤ n) : ENNReal.ofReal l • m ≤ (U k).toFiniteMeasure.toMeasure :=
    floor_all (τ := fun _ ↦ τ) hstart (fun _ _ ↦ hτ) (fun i hi ↦ steps i (hi.trans_le hk))
  have small : C * τ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C + 1)).mp (ht.trans hcuts.2.2.1)
    nlinarith
  let M := fun k : ℕ ↦ M₀ * Real.exp (2 * C * ((k : ℝ) * τ))
  have hMpos (k : ℕ) : 0 < M k := mul_pos hM₀ (Real.exp_pos _)
  have ge (k : ℕ) : M₀ ≤ M k := by
    exact le_mul_of_one_le_right hM₀.le (Real.one_le_exp (by positivity))
  have hdom : ∀ k ≤ n, (U k).toFiniteMeasure.toMeasure ≤ ENNReal.ofReal (M k) • m := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdom₀ := (Measure.withDensity_rnDeriv_eq (U 0).toFiniteMeasure.toMeasure m hstart.1).symm
      calc
        (U 0).toFiniteMeasure.toMeasure = _ := hdom₀
        _ ≤ m.withDensity (fun _ ↦ ENNReal.ofReal M₀) := by
          apply withDensity_mono
          filter_upwards [hstart.2, Measure.rnDeriv_lt_top (U 0).toFiniteMeasure.toMeasure m]
            with x hx hfin
          exact (ENNReal.ofReal_toReal hfin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hx.2)
        _ = _ := by simp [M, withDensity_const]
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      have hprev := ih hk'.le
      have hstep := steps k hk'
      have hμm := hprev.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
      have hmμ : m ≪ (U k).toFiniteMeasure.toMeasure := by
        have hne : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
        exact (Measure.absolutelyContinuous_smul hne).trans (hpartial k hk'.le).absolutelyContinuous
      apply upper hτ (ht.trans hcuts.2.1) (ge (k + 1)) hμm hmμ _ hstep
      apply hprev.trans
      have hmstep : M k * Real.exp (2 * C * τ) = M (k + 1) := by
        dsimp only [M]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
      have hx : M k / (1 - C * τ) ≤ M (k + 1) := by
        rw [← hmstep]
        simpa using oneStep_exp_of_rational_upper (hMpos k).le hC hτ.le small 1
      have hfac : M k ≤ (1 - C * τ) * M (k + 1) := by
        linarith only [(div_le_iff₀ (by linarith : 0 < 1 - C * τ)).mp hx]
      exact fun s ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal hfac) (m s)
  have hnτ : (n : ℝ) * τ ≤ T + 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le).trans (ceil_mul_le hτ (ht.trans hcuts.1) hT.le)
  have hmax : M n ≤ F := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnτ (by positivity))) hM₀.le
  obtain ⟨hac, hbounds⟩ := ac_and_density_bounds_of_sandwich m hl.le (hMpos n).le
    (hpartial n le_rfl) (hdom n le_rfl)
  refine ⟨⟨hac, hbounds.mono fun _ hx ↦ ⟨hloJ.trans hx.1, (hx.2.trans hmax).trans hhiJ⟩⟩, ?_⟩
  exact fun _ ↦ solvable hτ (ht.trans hcuts.2.2.2.1) (U n)


/-- `[on actual measures]` **One-step density preservation → `EVIPaper.Sec5.Horizon` on compact `X`.**
Any one-step multiplicative density preservation bound for `IsMMStep (confinedNegPowerEnergy m q V)`
at initial class `j₀` (such as `codex`'s profile comparison lower bound + auxiliary-plan upper cap)
iterates across `⌈T / τ⌉₊` steps to produce `Horizon` on `recoveryDensityClass m j₁` with explicit
cutoff `τstar`. -/
theorem confinedNegPowerEnergy_compact_density_horizon_of_oneStep
    (m : Measure X) [IsFiniteMeasure m] {q C0 ℓ T : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hℓ : 0 ≤ ℓ) (hT : 0 < T) (j₀ : ℕ)
    {τ_step c_lo c_hi : ℝ} (hτ_step : 0 < τ_step) (hlo_nn : 0 ≤ c_lo) (hhi_nn : 0 ≤ c_hi)
    (hstep_dens : ∀ {τ : ℝ} {μ ν : HKMeasure X} {a b : ℝ},
      0 < τ → τ ≤ τ_step →
      0 < a → a ≤ 1 / ((j₀ : ℝ) + 2) → ((j₀ : ℝ) + 2) ≤ b →
      μ.toFiniteMeasure.toMeasure ≪ m →
      (∀ᵐ x ∂m, a ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ b) →
      IsMMStep (confinedNegPowerEnergy m q V) τ μ ν →
      ν.toFiniteMeasure.toMeasure ≪ m ∧
        ∀ᵐ x ∂m, min (1 / ((j₀ : ℝ) + 2)) (a * Real.exp (-c_lo * τ)) ≤ measureDensity ν m x ∧
          measureDensity ν m x ≤ max ((j₀ : ℝ) + 2) (b * Real.exp (c_hi * τ))) :
    let φ := confinedNegPowerEnergy m q V
    let τstar := min 1 (min τ_step (min (1 / (4 * max C0 0 + 1)) (1 / (2 * ℓ + 1))))
    ∃ j₁ : ℕ, ∀ x₀ : HKMeasure X, recoveryDensityClass m j₀ x₀ →
      Horizon φ ℓ {z | recoveryDensityClass m j₁ z} x₀ T τstar := by
  intro φ τstar
  let u0 : ℝ := (j₀ : ℝ) + 2
  let a0 : ℝ := 1 / u0
  have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
  have ha0_pos : 0 < a0 := one_div_pos.mpr hu0_pos
  have ha_nn : 0 ≤ max C0 0 := le_max_right _ _
  have hτstar_pos : 0 < τstar :=
    lt_min one_pos (lt_min hτ_step (lt_min (by positivity) (by positivity)))
  have hcuts : τstar ≤ 1 ∧ τstar ≤ τ_step ∧ τstar ≤ 1 / (4 * max C0 0 + 1) ∧
      τstar ≤ 1 / (2 * ℓ + 1) := by
    simpa only [τstar, le_min_iff] using le_refl τstar
  have hsmall_ell : ℓ * τstar ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ + 1)).mp hcuts.2.2.2
    nlinarith
  let j₁ : ℕ := ⌈u0 * max (Real.exp (c_lo * (T + 1))) (Real.exp (c_hi * (T + 1)))⌉₊
  have hj₁ : u0 * max (Real.exp (c_lo * (T + 1))) (Real.exp (c_hi * (T + 1))) ≤ (j₁ : ℝ) + 2 :=
    (Nat.le_ceil _).trans (by linarith)
  have hjLo : u0 * Real.exp (c_lo * (T + 1)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hu0_pos.le).trans hj₁
  have hjHi : u0 * Real.exp (c_hi * (T + 1)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0_pos.le).trans hj₁
  obtain ⟨_, hunif⟩ := confinedNegPowerEnergy_compact_exists_uniform_mmStep m hq0 hq1 hV hW_pos
  refine ⟨j₁, fun x₀ hx₀ ↦ ⟨hτstar_pos, hcuts.1, hsmall_ell, ?_⟩⟩
  intro τ hτ hτle U hU0 n hn hsteps
  refine ⟨?_, fun _ ↦ hunif hτ (hτle.trans hcuts.2.2.1) (U n)⟩
  have hiter : ∀ k ≤ n, (U k).toFiniteMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ measureDensity (U k) m x ∧
        measureDensity (U k) m x ≤ u0 * Real.exp (c_hi * ((k : ℝ) * τ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hinit : recoveryDensityClass m j₀ (U 0) := hU0 ▸ hx₀
      exact ⟨hinit.1, hinit.2.mono fun _ hx ↦ by
        simpa only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, a0, u0] using hx⟩
    | succ k ih =>
      intro hk
      have hlt : k < n := hk
      obtain ⟨hac_k, hband_k⟩ := ih hlt.le
      have hak_pos : 0 < a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) := by positivity
      have hak_le : a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ a0 := by
        have h1 : Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlo_nn) (by positivity))
        nlinarith
      have hbk_ge : u0 ≤ u0 * Real.exp (c_hi * ((k : ℝ) * τ)) := by
        have h1 : 1 ≤ Real.exp (c_hi * ((k : ℝ) * τ)) := Real.one_le_exp (by positivity)
        nlinarith
      obtain ⟨hac_next, hband_next⟩ := hstep_dens hτ (hτle.trans hcuts.2.1) hak_pos hak_le hbk_ge
        hac_k hband_k (hsteps k hlt)
      refine ⟨hac_next, hband_next.mono fun x hx ↦ ?_⟩
      have hexp_lo : a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) * Real.exp (-c_lo * τ) =
          a0 * Real.exp (-c_lo * (((k + 1 : ℕ) : ℝ) * τ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      have hexp_hi : u0 * Real.exp (c_hi * ((k : ℝ) * τ)) * Real.exp (c_hi * τ) =
          u0 * Real.exp (c_hi * (((k + 1 : ℕ) : ℝ) * τ)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; push_cast; ring
      have hlo_min : min a0 (a0 * Real.exp (-c_lo * (((k + 1 : ℕ) : ℝ) * τ))) =
          a0 * Real.exp (-c_lo * (((k + 1 : ℕ) : ℝ) * τ)) := by
        apply min_eq_right
        have h1 : Real.exp (-c_lo * (((k + 1 : ℕ) : ℝ) * τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlo_nn) (by positivity))
        nlinarith
      have hhi_max : max u0 (u0 * Real.exp (c_hi * (((k + 1 : ℕ) : ℝ) * τ))) =
          u0 * Real.exp (c_hi * (((k + 1 : ℕ) : ℝ) * τ)) := by
        apply max_eq_right
        have h1 : 1 ≤ Real.exp (c_hi * (((k + 1 : ℕ) : ℝ) * τ)) := Real.one_le_exp (by positivity)
        nlinarith
      change min a0 (a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) * Real.exp (-c_lo * τ)) ≤ _ ∧
        _ ≤ max u0 (u0 * Real.exp (c_hi * ((k : ℝ) * τ)) * Real.exp (c_hi * τ)) at hx
      rw [hexp_lo, hexp_hi, hlo_min, hhi_max] at hx
      exact hx
  obtain ⟨hac_n, hband_n⟩ := hiter n le_rfl
  have hnτ : (n : ℝ) * τ ≤ T + 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le).trans
      (ceil_mul_le hτ (hτle.trans hcuts.1) hT.le)
  have hlo : 1 / ((j₁ : ℝ) + 2) ≤ a0 * Real.exp (-c_lo * ((n : ℝ) * τ)) := by
    calc
      1 / ((j₁ : ℝ) + 2) ≤ 1 / (u0 * Real.exp (c_lo * (T + 1))) :=
        one_div_le_one_div_of_le (by positivity) hjLo
      _ = a0 * Real.exp (-(c_lo * (T + 1))) := by
        dsimp only [a0]
        rw [Real.exp_neg, one_div, one_div, mul_inv]
      _ ≤ a0 * Real.exp (-c_lo * ((n : ℝ) * τ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ha0_pos.le
  have hhi : u0 * Real.exp (c_hi * ((n : ℝ) * τ)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hu0_pos.le).trans hjHi
  exact ⟨hac_n, hband_n.mono fun _ hx ↦ ⟨hlo.trans hx.1, hx.2.trans hhi⟩⟩

/-- `[on actual measures]` **Density-horizon → `(A3)` (`RegularSetA3`) on compact `X`.**
Extracts short density-preserving JKO steps from the density-horizon property at `T = 1` and
combines them with `confinedNegPowerEnergy_compact_cellPreparation_recovery` via canonical
`finiteSlope_recovery_of_bounded_steps` and `cp_invariance_A3`. -/
theorem confinedNegPowerEnergy_compact_A3_of_density_horizon
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q ℓ : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hD : ∀ j₀ : ℕ, ∀ x₀ ∈ {z : HKMeasure X | recoveryDensityClass m j₀ z}, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon (confinedNegPowerEnergy m q V) ℓ
        {z : HKMeasure X | recoveryDensityClass m j₁ z} x₀ T τs) :
    RegularSetA3 (confinedNegPowerEnergy m q V)
      (fun j ↦ {z : HKMeasure X | recoveryDensityClass m j z}) := by
  let φ := confinedNegPowerEnergy m q V
  let dens : ℕ → Set (HKMeasure X) := fun j ↦ {z | recoveryDensityClass m j z}
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : X, 0 < V x + C0 := fun x ↦ by
    have hbx : b ≤ V x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  apply cp_invariance_A3 (recoveryDensityClass_mono m)
  intro μ _
  obtain ⟨y, ℓs, us, hy_bnd, hy_lim, hφy_lim⟩ :=
    confinedNegPowerEnergy_compact_cellPreparation_recovery m hq0 hq1 hV μ
  have hy_dom (n : ℕ) : y n ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV (y n)).2.2.1
  let Good (_ : ℕ) (z : HKMeasure X) : Prop := ∃ j : ℕ, recoveryDensityClass m j z
  obtain ⟨z, hz, hz_lim, hφz_lim⟩ := finiteSlope_recovery_of_bounded_steps (φ := φ) (Good := Good)
    hbot hlsc hy_dom hy_lim hφy_lim (by
      intro n
      obtain ⟨j₀, hj₀⟩ := exists_recoveryDensityClass_of_bounds m (hy_bnd n).2.2.1
        ⟨ℓs n, us n, (hy_bnd n).1, (hy_bnd n).2.1, (hy_bnd n).2.2.2⟩
      obtain ⟨j₁, τs, hH⟩ := hD j₀ (y n) hj₀ 1 one_pos
      refine ⟨τs, hH.pos, fun t ht htle ↦ ?_⟩
      have hceil_pos : 0 < ⌈(1 : ℝ) / t⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr ht)
      have hnext := (hH.solvable t ht htle (fun _ ↦ y n) rfl 0 (Nat.zero_le _)
        (fun k hk ↦ (Nat.not_lt_zero k hk).elim)).2 hceil_pos
      obtain ⟨w, hw⟩ := hnext
      let U1 : ℕ → HKMeasure X := fun k ↦ if k = 0 then y n else w
      have hmem := (hH.solvable t ht htle U1 rfl 1 hceil_pos (fun k hk ↦ by
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0
        simpa only [U1, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using hw)).1
      have hmem' : recoveryDensityClass m j₁ w := by
        simpa only [U1, one_ne_zero, ite_false, mem_ofPred_eq] using hmem
      exact ⟨w, hw, j₁, hmem'⟩)
  exact ⟨z, fun n ↦ ⟨(hz n).1, (hz n).2.1⟩, hz_lim, hφz_lim⟩

end CompactBase

section ClosedBallFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Verification of `AbstractHyp` on any closed ball `B = closedBall x₀ R`
(`0 < R`)** for `confinedNegPowerEnergy` from explicit ball, potential, curvature, and density-horizon
hypotheses. Discharges `(A1)` via canonical `cp_semiconc_hk_indexed`, `(A2)` via `cp_invariance_A2`,
and `(A3)` via `confinedNegPowerEnergy_compact_A3_of_density_horizon`. -/
theorem confinedNegPowerEnergy_closedBall_abstractHyp
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    (∀ j₀ : ℕ, ∀ μ₀ ∈ dens j₀, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon φ_B (ell lam) (dens j₁) μ₀ T τs) →
    ∃ κ : ℕ → ℝ, AbstractHyp φ_B (regularSet φ_B dens) κ := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens hD
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas]
    have himg : (Subtype.val : B → E) '' Set.univ = B := by ext y; simp
    rw [himg]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hint_B : (interior B).Nonempty :=
    ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩
  have hopen_B : m_B.IsOpenPosMeasure :=
    EVIPaper.isOpenPosMeasure_comap_convex m hB_meas (convex_closedBall x₀ R) hint_B
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  have hstrong : StronglyGeodesicallyConvex φ_B lam :=
    confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R hU hBU hr hV hH
  let _ : GeodesicSpace (HKMeasure B) :=
    hk_geodesicSpace_closed_convex Metric.isClosed_closedBall (convex_closedBall x₀ R)
  have hweak : WeaklyGeodesicallyConvex φ_B lam := prelim_rem_convexity_i_strong_weak hstrong
  obtain ⟨κ, hκ⟩ := cp_semiconc_hk_indexed m_B
  have hdom : ∀ j, dens j ⊆ dom φ_B := fun _ z _ ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B z).2.2.1
  have hA3 : RegularSetA3 φ_B dens :=
    confinedNegPowerEnergy_compact_A3_of_density_horizon m_B hq0 hq1 hV_B hD
  exact ⟨κ, cp_invariance_mono (recoveryDensityClass_mono m_B),
    cp_invariance_subset_dom hdom,
    fun _ _ hz ↦ cp_invariance_slope_fin hz,
    fun j ↦ ((hκ j).2 φ_B).toDerivGeomHyp,
    cp_invariance_A2 (confinedNegPowerEnergy_ne_bot m_B q _) (recoveryDensityClass_mono m_B)
      hdom hweak hD,
    hA3⟩

/-- `[on actual measures]` **§3.2 Compact-Ball `HK` `EVI` Flow Theorem (from density horizon).**
On any closed ball `B = Metric.closedBall x₀ R` with explicit `0 < R`, open `U ⊇ B`, admissible
`(finrank ℝ E, q) ∈ QRange`, `V` `C²` on `U` with `ConeHessianLowerBound B V lam`, and the density
horizon property `hD`:
1. `HasCompactRegularFlow φ_B lam (regularSet φ_B dens)` (global `IsEVIFlow` on ALL of `HKMeasure B`,
   uniqueness, `e^{-lam t}` contraction, and `O(√τ)` regular-data geodesic-interpolant convergence);
2. `∃ F, FiniteEnergyMMFlow φ_B lam F` (including `FiniteEnergyMSError` `O(τ^{1/4})` and
   `FiniteEnergyMMConvergence` for every `μ₀ : HKMeasure B`);
3. Uniform positive step cutoff `τe > 0` supplying infinite exact schemes `IsMMScheme φ_B τ U` and
   geodesic interpolants `IsGeodesicInterpolant τ U u` for EVERY `y : HKMeasure B`. -/
theorem confinedNegPowerEnergy_closedBall_hk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    (∀ j₀ : ℕ, ∀ μ₀ ∈ dens j₀, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon φ_B (ell lam) (dens j₁) μ₀ T τs) →
    HasCompactRegularFlow φ_B lam (regularSet φ_B dens) ∧
      (∃ F : ℝ → HKMeasure B → HKMeasure B, FiniteEnergyMMFlow φ_B lam F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ_B τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens hD
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas]
    have himg : (Subtype.val : B → E) '' Set.univ = B := by ext y; simp
    rw [himg]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV_B.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := fun x ↦ by
    have hbx : b ≤ (V ∘ (Subtype.val : B → E)) x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m_B hV_B hW_pos
  have hbot : NeverBot φ_B := confinedNegPowerEnergy_ne_bot m_B q _
  have hlsc : LowerSemicontinuous φ_B :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m_B hq0 hq1 hV_B hW_pos hW_int
  have hstrong : StronglyGeodesicallyConvex φ_B lam :=
    confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R hU hBU hr hV hH
  let _ : GeodesicSpace (HKMeasure B) :=
    hk_geodesicSpace_closed_convex Metric.isClosed_closedBall (convex_closedBall x₀ R)
  have hweak : WeaklyGeodesicallyConvex φ_B lam := prelim_rem_convexity_i_strong_weak hstrong
  obtain ⟨κ, hA⟩ := confinedNegPowerEnergy_closedBall_abstractHyp m x₀ hR hU hBU hr hV hH hD
  have hcl : closure (dom φ_B) = Set.univ := by
    rw [confinedNegPowerEnergy_compact_dom_eq_univ m_B hq0 hq1 hV_B, closure_univ]
  obtain ⟨F, hF, huniq, hreg⟩ := cp_abstract' hbot hlsc hweak hA
  rw [hcl] at hF huniq
  have hflow : HasCompactRegularFlow φ_B lam (regularSet φ_B dens) :=
    ⟨F, hF, fun x ↦ huniq x (mem_univ x),
      fun x y t ht ↦ evi_flow_contraction hF (mem_univ x) (mem_univ y) ht, hreg⟩
  have hfe : FiniteEnergyMMFlow φ_B lam F := finiteEnergyMMFlow_of_flow hbot hlsc hweak hF
  refine ⟨hflow, ⟨F, hfe⟩, ?_⟩
  let τe : ℝ := 1 / (4 * max C0 0 + 1)
  have hden : 0 < 4 * max C0 0 + 1 := by linarith [le_max_right C0 0]
  refine ⟨τe, one_div_pos.mpr hden, fun {τ} hτ hle y ↦ ?_⟩
  have h1 : τ * (4 * max C0 0 + 1) ≤ 1 := (le_div_iff₀ hden).mp hle
  have hsmall : 2 * C0 * τ < 1 := by
    have h2 : 2 * C0 * τ ≤ 2 * max C0 0 * τ := by nlinarith [le_max_left C0 0]
    nlinarith
  obtain ⟨U_sch, hU0, hU_sch⟩ :=
    confinedNegPowerEnergy_compact_exists_scheme m_B hq0 hq1 hV_B hW_pos hτ hsmall y
  exact ⟨U_sch, hU0, hU_sch, hU_sch.exists_geodesicInterpolant hτ hweak⟩

/-- `[on actual measures]` **§3.2 Compact-Ball `HK` `EVI` Flow Theorem directly from one-step density
preservation** (plugging `confinedNegPowerEnergy_compact_density_horizon_of_oneStep` into
`confinedNegPowerEnergy_closedBall_hk_flow`). -/
theorem confinedNegPowerEnergy_closedBall_hk_flow_of_oneStep_density
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    (∀ j₀ : ℕ, ∃ (τ_step c_lo c_hi : ℝ), 0 < τ_step ∧ 0 ≤ c_lo ∧ 0 ≤ c_hi ∧
      ∀ {τ : ℝ} {μ ν : HKMeasure B} {a b : ℝ},
        0 < τ → τ ≤ τ_step →
        0 < a → a ≤ 1 / ((j₀ : ℝ) + 2) → ((j₀ : ℝ) + 2) ≤ b →
        μ.toFiniteMeasure.toMeasure ≪ m_B →
        (∀ᵐ x ∂m_B, a ≤ measureDensity μ m_B x ∧ measureDensity μ m_B x ≤ b) →
        IsMMStep φ_B τ μ ν →
        ν.toFiniteMeasure.toMeasure ≪ m_B ∧
          ∀ᵐ x ∂m_B, min (1 / ((j₀ : ℝ) + 2)) (a * Real.exp (-c_lo * τ)) ≤ measureDensity ν m_B x ∧
            measureDensity ν m_B x ≤ max ((j₀ : ℝ) + 2) (b * Real.exp (c_hi * τ))) →
    HasCompactRegularFlow φ_B lam (regularSet φ_B dens) ∧
      (∃ F : ℝ → HKMeasure B → HKMeasure B, FiniteEnergyMMFlow φ_B lam F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ_B τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens hOne
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas]
    have himg : (Subtype.val : B → E) '' Set.univ = B := by ext y; simp
    rw [himg]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV_B.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := fun x ↦ by
    have hbx : b ≤ (V ∘ (Subtype.val : B → E)) x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  refine confinedNegPowerEnergy_closedBall_hk_flow m x₀ hR hU hBU hr hV hH ?_
  intro j₀ μ₀ hμ₀ T hT
  obtain ⟨τ_step, c_lo, c_hi, hτs, hlo, hhi, hstep⟩ := hOne j₀
  obtain ⟨j₁, hH⟩ := confinedNegPowerEnergy_compact_density_horizon_of_oneStep m_B hq0 hq1 hV_B
    hW_pos (ell_nonneg lam) hT j₀ hτs hlo hhi hstep
  exact ⟨j₁, _, hH μ₀ hμ₀⟩

/-- The one-step upper density estimate gives the compact-ball HK flow,
its finite-energy minimizing movements, and exact schemes for all initial data. -/
theorem confinedNegPowerEnergy_closedBall_hk_flow_of_upperCap
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    (∀ j₀ : ℕ, HKStepUpperCap m_B φ_B ((j₀ : ℝ) + 2)) →
    HasCompactRegularFlow φ_B lam (regularSet φ_B dens) ∧
      (∃ F : ℝ → HKMeasure B → HKMeasure B, FiniteEnergyMMFlow φ_B lam F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ_B τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens hcap
  have hfin : IsFiniteMeasure m_B := finiteMeasure_comap_compact m (isCompact_closedBall x₀ R)
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  apply confinedNegPowerEnergy_closedBall_hk_flow m x₀ hR hU hBU hr hV hH
  intro j₀ μ₀ hμ₀ T hT
  obtain ⟨j₁, τstar, hor⟩ := confinedNegPowerEnergy_compact_density_horizon_of_upperCap
    m_B hq0 hq1 hV_B (ell_nonneg lam) hT j₀ (hcap j₀)
  exact ⟨j₁, τstar, hor μ₀ hμ₀⟩

/-- `[on actual measures]` **Concrete §3.2 compact-ball `HK` `EVI` flow for
`V(x) = α + β (1 + ‖x‖²)^{p/2}` on `Metric.closedBall x₀ R` (`0 < R`, `QRange`, `0 ≤ β`, `0 ≤ p`,
curvature constant `2 * α`).** -/
theorem confinedNegPowerEnergy_smoothPower_closedBall_hk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q) (hβ : 0 ≤ β) (hp : 0 ≤ p)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    let B : Set E := Metric.closedBall x₀ R
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    (∀ j₀ : ℕ, ∀ μ₀ ∈ dens j₀, ∀ T : ℝ, 0 < T →
      ∃ j₁ τs, Horizon φ_B (ell (2 * α)) (dens j₁) μ₀ T τs) →
    HasCompactRegularFlow φ_B (2 * α) (regularSet φ_B dens) ∧
      (∃ F : ℝ → HKMeasure B → HKMeasure B, FiniteEnergyMMFlow φ_B (2 * α) F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ_B τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  intro B V
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp hβ
  have hH_B : ConeHessianLowerBound B V (2 * α) := fun x _ v a ↦ hV_H x (mem_univ x) v a
  exact confinedNegPowerEnergy_closedBall_hk_flow m x₀ hR isOpen_univ (subset_univ B)
    hr hV_c2.contDiffOn hH_B

end ClosedBallFlow

/-! ## Part 6: Uniform `$R$-Independent` Gronwall Mass, Energy, and `$W$-Moment` Bounds on `EVI` Flows (`[on actual measures]`) -/

section GronwallBounds

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **Uniform Gronwall mass, energy, and weighted `$W$-moment` bounds for
any `IsEVISolution` of `confinedNegPowerEnergy m q V` starting at `μ₀ ∈ dom`.**
Accepts any upper bound `K ≥ K0` (in particular the `$R$-independent` ambient `K0` over `E` when
applied to a compact ball `B = Metric.closedBall x₀ R`), and holds on `t ∈ Ioc 0 T` for every `T ≥ 0`
and every `lam, C0 ∈ ℝ`. -/
theorem confinedNegPowerEnergy_evi_gronwall_bounds
    (m : Measure X) [SigmaFinite m] {q lam C0 K : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hK : (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m ≤ K)
    {μ₀ : HKMeasure X} (hμ₀ : μ₀ ∈ dom (confinedNegPowerEnergy m q V))
    {u : ℝ → HKMeasure X}
    (hu : IsEVISolution (confinedNegPowerEnergy m q V) lam u) (hstart : StartsAt u μ₀)
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    let φ := confinedNegPowerEnergy m q V
    let M_T : ℝ := Real.exp (max (2 * C0 - lam) 0 * T) * ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K * T)
    (φ (u t)).toReal ≤ (φ μ₀).toReal ∧
      ((u t).toFiniteMeasure.mass : ℝ) ≤ M_T ∧
      -max C0 0 * M_T - K ≤ (φ (u t)).toReal ∧
      (1 / 2) * ∫ x, (V x + C0) ∂((u t).toFiniteMeasure : Measure X) ≤
        (φ μ₀).toReal + max C0 0 * M_T + K := by
  intro φ M_T
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int
  have hK0_nn : 0 ≤ (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  have hK_nn : 0 ≤ K := hK0_nn.trans hK
  have henergy_le : ∀ r : ℝ, 0 < r → (φ (u r)).toReal ≤ (φ μ₀).toReal := fun r hr ↦
    hu.energy_le_initial hbot hlsc hstart hμ₀ hr
  -- Continuous mass profile on `[0, T]` with `g 0 = μ₀.mass` and `g r = (u r).mass` for `r > 0`
  let g : ℝ → ℝ := fun r ↦ if r ≤ 0 then (μ₀.toFiniteMeasure.mass : ℝ) else ((u r).toFiniteMeasure.mass : ℝ)
  have hg_zero : g 0 = (μ₀.toFiniteMeasure.mass : ℝ) := by simp [g]
  have hg_pos : ∀ {r : ℝ}, 0 < r → g r = ((u r).toFiniteMeasure.mass : ℝ) := fun hr ↦
    ite_eq_right (not_le.mpr hr)
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := fun r ↦ by
    unfold g
    split_ifs <;> exact NNReal.coe_nonneg _
  have hmass_cont : Continuous (fun μ : HKMeasure X ↦ (μ.toFiniteMeasure.mass : ℝ)) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp HKMeasure.continuous_toFiniteMeasure)
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · rw [ContinuousWithinAt, hg_zero]
      have hstart_m : Tendsto (fun s : ℝ ↦ ((u s).toFiniteMeasure.mass : ℝ)) (𝓝[>] (0 : ℝ))
          (𝓝 (μ₀.toFiniteMeasure.mass : ℝ)) := (hmass_cont.tendsto μ₀).comp hstart
      rw [Metric.tendsto_nhdsWithin_nhds] at hstart_m ⊢
      intro ε hε
      obtain ⟨δ, hδ, H⟩ := hstart_m ε hε
      refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
      rcases hs.1.eq_or_lt with rfl | hs0
      · simpa only [hg_zero, dist_self] using hε
      · rw [hg_pos hs0]
        exact H hs0 hdist
    · have hcont_u : ContinuousAt u r := hu.continuousOn.continuousAt (Ioi_mem_nhds hr0)
      have hcont_m : ContinuousAt (fun s : ℝ ↦ ((u s).toFiniteMeasure.mass : ℝ)) r :=
        (hmass_cont.continuousAt).comp hcont_u
      have hev : (fun s : ℝ ↦ ((u s).toFiniteMeasure.mass : ℝ)) =ᶠ[𝓝 r] g := by
        filter_upwards [Ioi_mem_nhds hr0] with s hs
        exact (hg_pos hs).symm
      exact (hcont_m.congr hev).continuousWithinAt
  -- Lower bound on `(φ (u r)).toReal` for `r > 0`
  have hlow_r : ∀ {r : ℝ}, 0 < r → -C0 * g r - K ≤ (φ (u r)).toReal := by
    intro r hr
    have hdom_r : u r ∈ dom φ := hu.mem_dom r hr
    have hV_r : Integrable V ((u r).toFiniteMeasure : Measure X) :=
      (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int (u r)).mp hdom_r
    obtain ⟨_, _, _, hcoerc⟩ :=
      confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := u r) hV_r
    have hmass_eq : ((u r).toFiniteMeasure : Measure X).real Set.univ = g r := by
      rw [hg_pos hr, Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [hmass_eq] at hcoerc
    have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂((u r).toFiniteMeasure : Measure X) :=
      integral_nonneg fun x ↦ (hW_pos x).le
    linarith
  -- Testing `IsEVISolution` against `w = ⟨0⟩` on `[s, r]` (`0 < s < r ≤ T`)
  let α : ℝ := max (2 * C0 - lam) 0
  have hα_nn : 0 ≤ α := le_max_right _ _
  have h0_dom : (⟨0⟩ : HKMeasure X) ∈ dom φ := by
    change confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X) < ⊤
    rw [confinedNegPowerEnergy_zero m hq0 V]
    exact EReal.coe_lt_top 0
  have hint_ineq_pos : ∀ {s r : ℝ}, 0 < s → s < r → r ≤ T →
      g r ≤ g s + 2 * K * (r - s) + α * ∫ τ in s..r, g τ := by
    intro s r hs hsr hrT
    have hevi := hu.evi ⟨0⟩ h0_dom s r hs hsr
    unfold EVIInequality at hevi
    have hφ0 : (φ (⟨0⟩ : HKMeasure X)).toReal = 0 := by
      change (confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X)).toReal = 0
      rw [confinedNegPowerEnergy_zero m hq0 V]
      rfl
    have hdist_g : ∀ τ : ℝ, 0 < τ → dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2 = g τ := fun τ hτ ↦ by
      rw [HKMeasure.dist_eq_hkDistance, hkDistance_zero_right_sq, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal, hg_pos hτ]
    rw [hφ0, mul_zero, hdist_g r (hs.trans hsr), hdist_g s hs] at hevi
    have hg_int : IntervalIntegrable g volume s r :=
      (hg_cont.mono (by rw [uIcc_of_le hsr.le]; exact Icc_subset_Icc hs.le hrT)).intervalIntegrable
    have hlow_int : IntervalIntegrable (fun τ ↦ -C0 * g τ - K + lam / 2 * g τ) volume s r :=
      ((hg_int.const_mul (-C0)).sub intervalIntegrable_const).add (hg_int.const_mul (lam / 2))
    have hact_int : IntervalIntegrable
        (fun τ ↦ (φ (u τ)).toReal + lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) volume s r := by
      have h1 := hu.intervalIntegrable s r hs hsr.le
      have hsub : uIcc s r ⊆ Ioi (0 : ℝ) := by
        rw [uIcc_of_le hsr.le]
        exact fun τ hτ ↦ lt_of_lt_of_le hs hτ.1
      have h2 : IntervalIntegrable (fun τ ↦ lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) volume s r :=
        ((continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2).intervalIntegrable.const_mul _
      exact h1.add h2
    have hmono_int : ∫ τ in s..r, (-C0 * g τ - K + lam / 2 * g τ) ≤
        ∫ τ in s..r, ((φ (u τ)).toReal + lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) := by
      refine intervalIntegral.integral_mono_on hsr.le hlow_int hact_int fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
      rw [hdist_g τ hτ0]
      linarith [hlow_r hτ0]
    have hlhs_eval : ∫ τ in s..r, (-C0 * g τ - K + lam / 2 * g τ) =
        (-(2 * C0 - lam) / 2) * (∫ τ in s..r, g τ) - K * (r - s) := by
      have hfn : (fun τ ↦ -C0 * g τ - K + lam / 2 * g τ) =
          fun τ ↦ (-(2 * C0 - lam) / 2) * g τ - K := by
        funext τ; ring
      rw [hfn, intervalIntegral.integral_sub (hg_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hlhs_eval] at hmono_int
    have hIg_nn : 0 ≤ ∫ τ in s..r, g τ :=
      intervalIntegral.integral_nonneg hsr.le fun τ _ ↦ hg_nn τ
    have hα_ge : 2 * C0 - lam ≤ α := le_max_left _ _
    have hα_mul : (2 * C0 - lam) * ∫ τ in s..r, g τ ≤ α * ∫ τ in s..r, g τ :=
      mul_le_mul_of_nonneg_right hα_ge hIg_nn
    linarith
  -- Send `s ↓ 0` to obtain the integral Gronwall inequality on `[0, T]`
  have hgronwall_ineq : ∀ r ∈ Icc (0 : ℝ) T,
      g r ≤ ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K * T) + α * ∫ τ in (0 : ℝ)..r, g τ := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · rw [hg_zero, intervalIntegral.integral_same, mul_zero, add_zero]
      linarith [mul_nonneg (mul_nonneg zero_le_two hK_nn) hT]
    · have hcont_g : ContinuousOn (fun s ↦ g s + 2 * K * (r - s) + α * ∫ τ in s..r, g τ) (Icc 0 r) := by
        have hprim : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (Icc 0 r) := by
          have hi : IntervalIntegrable g volume 0 r :=
            (hg_cont.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)).intervalIntegrable
          have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := r)
            (by rw [uIcc_of_le hr.1]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mp hi)
          rwa [uIcc_of_le hr.1] at h1
        have htail : ContinuousOn (fun s ↦ ∫ τ in s..r, g τ) (Icc 0 r) := by
          have heq : Set.EqOn (fun s ↦ ∫ τ in s..r, g τ)
              (fun s ↦ (∫ τ in (0 : ℝ)..r, g τ) - (∫ τ in (0 : ℝ)..s, g τ)) (Icc 0 r) := by
            intro s hs
            have hi1 : IntervalIntegrable g volume 0 r :=
              (hg_cont.mono (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)).intervalIntegrable
            have hi2 : IntervalIntegrable g volume 0 s :=
              (hg_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl (hs.2.trans hr.2))).intervalIntegrable
            exact (intervalIntegral.integral_interval_sub_left hi1 hi2).symm
          exact (continuousOn_const.sub hprim).congr heq
        exact ((hg_cont.mono (Icc_subset_Icc le_rfl hr.2)).add
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))).add
          (continuousOn_const.mul htail)
      have hlim := (hcont_g 0 ⟨le_rfl, hr.1⟩).tendsto
      have hne_bot : (𝓝[Ioo (0 : ℝ) r] 0).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hr0.ne]; exact ⟨le_rfl, hr0.le⟩)
      have hlim' : Tendsto (fun s ↦ g s + 2 * K * (r - s) + α * ∫ τ in s..r, g τ)
          (𝓝[Ioo (0 : ℝ) r] 0) (𝓝 (g 0 + 2 * K * (r - 0) + α * ∫ τ in (0 : ℝ)..r, g τ)) :=
        hlim.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have hle_lim : g r ≤ g 0 + 2 * K * (r - 0) + α * ∫ τ in (0 : ℝ)..r, g τ :=
        ge_of_tendsto hlim' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hint_ineq_pos hs.1 hs.2 hr.2)
      rw [hg_zero, sub_zero] at hle_lim
      have hKr : 2 * K * r ≤ 2 * K * T := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      linarith
  -- Solve integral Gronwall via `d/dr (exp(-α r) * (A + α ∫_0^r g)) ≤ 0` on `[0, T]`
  let A : ℝ := (μ₀.toFiniteMeasure.mass : ℝ) + 2 * K * T
  have hA_nn : 0 ≤ A := add_nonneg (μ₀.toFiniteMeasure.mass.coe_nonneg) (by positivity)
  have hg_bound : ∀ r ∈ Icc (0 : ℝ) T, g r ≤ Real.exp (α * T) * A := by
    intro r hr
    rcases hα_nn.eq_or_lt with hα0 | hαpos
    · have h1 := hgronwall_ineq r hr
      rw [← hα0, zero_mul, add_zero] at h1
      rw [← hα0, zero_mul, Real.exp_zero, one_mul]
      exact h1
    · let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
      let H : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (A + α * G s)
      have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt G (g s) s := fun s hs ↦ by
        have h1 : IntervalIntegrable g volume 0 s :=
          (hg_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
        have h2 : ContinuousAt g s := hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
        have hsm : StronglyMeasurableAtFilter g (𝓝 s) volume :=
          (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
        exact intervalIntegral.integral_hasDerivAt_right h1 hsm h2
      have hG_cont : ContinuousOn G (Icc 0 T) := by
        have hi : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable_of_Icc hT
        have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
          (by rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hi)
        rwa [uIcc_of_le hT] at h1
      have hH_cont : ContinuousOn H (Icc 0 T) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (continuousOn_const.add (continuousOn_const.mul hG_cont))
      have hH_deriv : ∀ s ∈ Ioo (0 : ℝ) T,
          HasDerivAt H (Real.exp (-α * s) * α * (g s - (A + α * G s))) s := fun s hs ↦ by
        have hd1 : HasDerivAt (fun x ↦ Real.exp (-α * x)) (Real.exp (-α * s) * (-α)) s := by
          have := ((hasDerivAt_id s).const_mul (-α)).exp
          simpa only [Function.comp_def, id_eq, mul_one] using this
        have hd2 : HasDerivAt (fun x ↦ A + α * G x) (α * g s) s :=
          ((hG_deriv s hs).const_mul α).const_add A
        have hmul := hd1.mul hd2
        convert hmul using 1
        ring
      have hH_anti : AntitoneOn H (Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hH_cont ?_ ?_
        · intro s hs
          rw [interior_Icc] at hs
          exact (hH_deriv s hs).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          rw [(hH_deriv s hs).deriv]
          have hgs := hgronwall_ineq s ⟨hs.1.le, hs.2.le⟩
          have hsub : g s - (A + α * G s) ≤ 0 := by dsimp only [A, G]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hαpos.le) hsub
      have hHr : H r ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ hr hr.1
      have hH0 : H 0 = A := by simp [H, G]
      rw [hH0] at hHr
      have hAG : A + α * G r ≤ Real.exp (α * r) * A := by
        have h1 := mul_le_mul_of_nonneg_left hHr (Real.exp_pos (α * r)).le
        have h2 : Real.exp (α * r) * H r = A + α * G r := by
          dsimp only [H]
          rw [← mul_assoc, ← Real.exp_add, show α * r + -α * r = 0 by ring, Real.exp_zero, one_mul]
        linarith
      have hexp_le : Real.exp (α * r) ≤ Real.exp (α * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hαpos.le)
      exact (hgronwall_ineq r hr).trans (hAG.trans (mul_le_mul_of_nonneg_right hexp_le hA_nn))
  have hm_t : ((u t).toFiniteMeasure.mass : ℝ) ≤ M_T := by
    rw [← hg_pos ht.1]
    exact hg_bound t ⟨ht.1.le, ht.2⟩
  have hE_t : (φ (u t)).toReal ≤ (φ μ₀).toReal := henergy_le t ht.1
  have hdom_t : u t ∈ dom φ := hu.mem_dom t ht.1
  have hV_t : Integrable V ((u t).toFiniteMeasure : Measure X) :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int (u t)).mp hdom_t
  obtain ⟨_, _, _, hcoerc_t⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := u t) hV_t
  have hmass_t_eq : ((u t).toFiniteMeasure : Measure X).real Set.univ = ((u t).toFiniteMeasure.mass : ℝ) := by
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [hmass_t_eq] at hcoerc_t
  have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂((u t).toFiniteMeasure : Measure X) :=
    integral_nonneg fun x ↦ (hW_pos x).le
  have hC0_bound : C0 * ((u t).toFiniteMeasure.mass : ℝ) ≤ max C0 0 * M_T :=
    (mul_le_mul_of_nonneg_right (le_max_left C0 0) ((u t).toFiniteMeasure.mass.coe_nonneg)).trans
      (mul_le_mul_of_nonneg_left hm_t (le_max_right C0 0))
  exact ⟨hE_t, hm_t, by linarith, by linarith⟩

end GronwallBounds

section ClosedBallUniformBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Uniform `$R$-independent` Gronwall mass, energy, and `$W$-moment`
bounds on any compact-ball `EVI_lam` flow `F` on `B = Metric.closedBall x₀ R` for ALL `t ∈ Icc 0 T`.**
Uses the global `$R$-independent` ambient constant
`K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m`
ready for §3.2 Step 3 ball exhaustion (`R → ∞`). -/
theorem confinedNegPowerEnergy_closedBall_flow_uniform_bounds
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam C0 : ℝ} {V : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (x₀ : E) (R : ℝ) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    ∀ {F : ℝ → HKMeasure B → HKMeasure B}, IsEVIFlow φ_B lam Set.univ F →
      ∀ (μ₀ : HKMeasure B) {T : ℝ}, 0 ≤ T → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T →
        let M_T : ℝ := Real.exp (max (2 * C0 - lam) 0 * T) * ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T)
        (φ_B (F t μ₀)).toReal ≤ (φ_B μ₀).toReal ∧
          ((F t μ₀).toFiniteMeasure.mass : ℝ) ≤ M_T ∧
          -max C0 0 * M_T - K0 ≤ (φ_B (F t μ₀)).toReal ∧
          (1 / 2) * ∫ x : B, (V x + C0) ∂((F t μ₀).toFiniteMeasure : Measure B) ≤
            (φ_B μ₀).toReal + max C0 0 * M_T + K0 := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B K0 F hF μ₀ T hT t ht M_T
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas]
    have himg : (Subtype.val : B → E) '' Set.univ = B := by ext y; simp
    rw [himg]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) := hV.comp continuous_subtype_val
  have hW_pos_B : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := fun x ↦ hW_pos x.1
  have hW_int_B : Integrable (fun x : B ↦ ((V ∘ (Subtype.val : B → E)) x + C0) ^ (-(q / (1 - q)))) m_B :=
    confinedNegPowerEnergy_compact_shift_integrable (q := q) m_B hV_B hW_pos_B
  have hK0_le : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : B, ((V ∘ (Subtype.val : B → E)) x + C0) ^ (-(q / (1 - q))) ∂m_B ≤ K0 :=
    confinedWeight_subdomain_bound m hB_meas hq0 hq1 hW_pos hW_int
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hF.map_zero μ₀ (mem_univ μ₀)]
    have hK0_nn : 0 ≤ K0 := by
      dsimp only [K0]
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
    have hM0_le : (μ₀.toFiniteMeasure.mass : ℝ) ≤ M_T := by
      have hexp1 : 1 ≤ Real.exp (max (2 * C0 - lam) 0 * T) :=
        Real.one_le_exp (mul_nonneg (le_max_right _ _) hT)
      have hadd : (μ₀.toFiniteMeasure.mass : ℝ) ≤ (μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T := by
        linarith [mul_nonneg (mul_nonneg zero_le_two hK0_nn) hT]
      nlinarith [μ₀.toFiniteMeasure.mass.coe_nonneg]
    obtain ⟨hl, hW⟩ := confinedNegPowerEnergy_compact_lower_bound m_B hq0 hq1 hV_B hW_pos_B μ₀
    have hdom0 : μ₀ ∈ dom φ_B :=
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B μ₀).2.2.1
    have hl_real := EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) hdom0.ne
    simp only [EReal.toReal_coe] at hl_real
    have hC0_le : C0 * (μ₀.toFiniteMeasure.mass : ℝ) ≤ max C0 0 * M_T :=
      (mul_le_mul_of_nonneg_right (le_max_left C0 0) μ₀.toFiniteMeasure.mass.coe_nonneg).trans
        (mul_le_mul_of_nonneg_left hM0_le (le_max_right C0 0))
    exact ⟨le_rfl, hM0_le, by dsimp only [φ_B]; linarith, by
      change (1 / 2) * ∫ x : B, ((V ∘ (Subtype.val : B → E)) x + C0) ∂(μ₀.toFiniteMeasure : Measure B) ≤
        (confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) μ₀).toReal + max C0 0 * M_T + K0
      linarith⟩
  · have hdom0 : μ₀ ∈ dom φ_B :=
      (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B μ₀).2.2.1
    exact confinedNegPowerEnergy_evi_gronwall_bounds m_B hq0 hq1 hV_B hW_pos_B hW_int_B hK0_le
      hdom0 (hF.solution μ₀ (mem_univ μ₀)) (hF.startsAt μ₀ (mem_univ μ₀)) hT ⟨ht0, ht.2⟩

end ClosedBallUniformBounds

/-- A spatially constant potential is exactly a linear perturbation of the
density energy, including the cost of the singular mass. -/
theorem confinedNegPowerEnergy_compact_const_eq_relaxed {X : Type*}
    [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (v : ℝ) :
    ∃ hE : IsEnergyDensity (fun r ↦ negPow q r + v*r),
      confinedNegPowerEnergy m q (fun _ ↦ v) =
        fun μ ↦ relaxedEnergy _ hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) := by
  let E := fun r ↦ negPow q r + v*r
  have hN : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq₀ hq₁.le
  have hL := Sec5.AffineHKStep.linearDensity v
  have hE : IsEnergyDensity E :=
    ⟨hN.convexOn.add hL.convexOn, by simp [E, hN.map_zero],
      hN.continuousWithinAt_zero.add hL.continuousWithinAt_zero⟩
  have hs : slopeInf E = (v : EReal) := by
    have h := LSC.slopeInf_sub_linear (negPow q) (-v)
    have hz : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq₀ hq₁
    rw [hz] at h
    simpa [E, sub_eq_add_neg] using h
  use hE
  funext μ
  obtain ⟨hV, hρ, _⟩ := confinedNegPowerEnergy_compact_eq_relaxed_add_potential m
    hq₀ hq₁ (continuous_const (y := v)) μ
  rw [confinedNegPowerEnergy_of_dom m q _ μ ⟨hV,hρ⟩, relaxedEnergy_upper_shift hE m μ hs.le, hs]
  have hcancel (x : X) :
      v * measureDensity μ m x - E (measureDensity μ m x) = measureDensity μ m x ^ q := by
    dsimp only [E, negPow]
    ring
  simp only [hcancel, EReal.toReal_coe, sub_self, zero_mul, sub_zero, integral_const, smul_eq_mul]
  rw [mul_comm, measureReal_def]

/-- For a spatially constant potential, every sufficiently short minimizing
step propagates upper and lower density bounds. The cutoff and the
exponential rates depend only on the initial density class and the energy. -/
theorem confinedNegPowerEnergy_const_oneStep_density {X : Type*}
    [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    (m : Measure X) [IsFiniteMeasure m] (hm : m univ ≠ 0)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (v : ℝ) (j₀ : ℕ) :
    ∃ (τs lo hi : ℝ), 0 < τs ∧ 0 ≤ lo ∧ 0 ≤ hi ∧
      ∀ {τ : ℝ} {μ ν : HKMeasure X} {a b : ℝ},
        0 < τ → τ ≤ τs → 0 < a → a ≤ 1 / ((j₀ : ℝ) + 2) → (j₀ : ℝ) + 2 ≤ b →
        μ.toFiniteMeasure.toMeasure ≪ m →
        (∀ᵐ x ∂m, a ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ b) →
        IsMMStep (confinedNegPowerEnergy m q (fun _ ↦ v)) τ μ ν →
        ν.toFiniteMeasure.toMeasure ≪ m ∧
          ∀ᵐ x ∂m, min (1 / ((j₀ : ℝ) + 2)) (a * exp (-lo * τ)) ≤ measureDensity ν m x ∧
            measureDensity ν m x ≤ max ((j₀ : ℝ) + 2) (b * exp (hi * τ)) := by
  obtain ⟨hE, heq⟩ := confinedNegPowerEnergy_compact_const_eq_relaxed m hq₀ hq₁ v
  let b₀ : ℝ := (j₀ : ℝ) + 2
  let a₀ : ℝ := 1/b₀
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  have ha₀ : 0 < a₀ := one_div_pos.mpr hb₀
  obtain ⟨e₁, he₁⟩ := hE.exists_supporting_slope_at ha₀
  obtain ⟨e₂, he₂⟩ := hE.exists_supporting_slope_at hb₀
  let L := max e₁ 0
  let U := max (-e₂) 0
  have hL : 0 ≤ L := le_max_right _ _
  have hU : 0 ≤ U := le_max_right _ _
  have heU : min e₂ 0 = -U := by
    rcases le_total e₂ 0 with h | h
    · rw [min_eq_left h, show U = -e₂ from max_eq_left (neg_nonneg.mpr h), neg_neg]
    · rw [min_eq_right h, show U = 0 from max_eq_right (neg_nonpos.mpr h), neg_zero]
  refine ⟨1/(4*U+1), 4*L, 8*U, by positivity, by positivity, by positivity, ?_⟩
  intro τ μ ν a b hτ hτs ha _ hb hac hρ hstep
  rw [heq] at hstep
  have hp := ne_zero_of_density_pos m hm (hρ.mono fun _ hx ↦ ha.trans_le hx.1)
  have hcut := (le_div_iff₀ (show 0 < 4*U+1 by positivity)).mp hτs
  have hsmall : τ*U ≤ 1/4 := by nlinarith only [hcut, hτ]
  have hden : 0 < 1+2*τ*e₂ := by
    have hmin := min_le_left e₂ 0
    rw [heU] at hmin
    nlinarith only [hsmall, mul_le_mul_of_nonneg_left hmin hτ.le]
  have hlow := cp_density_hk_lower m hE hτ hp hac hstep ha (hρ.mono fun _ hx ↦ hx.1) ha₀ he₁
  have hhigh := cp_density_hk_upper m hE hτ hp hac hstep (hb₀.le.trans hb)
    (hρ.mono fun _ hx ↦ hx.2) hb₀ he₂ hden
  rw [heU, mul_neg, ← sub_eq_add_neg] at hhigh
  refine ⟨cp_nouphill_ac_hk m hE hτ _ _ hp hac hstep, ?_⟩
  have hlo := cp_density_hk_exp_lower ha.le hL hτ.le 1
  have hhi := cp_density_hk_exp_upper (hb₀.le.trans hb) hU hτ.le hsmall 1
  simp only [Nat.cast_one, mul_one] at hlo hhi
  filter_upwards [hlow,hhigh] with x hx hy
  refine ⟨?_, hy.trans (max_le_max_left _ hhi)⟩
  simpa only [neg_mul] using (min_le_min_left a₀ hlo).trans hx

/-- On every positive-radius closed ball, a constant potential has an
unconditional EVI flow with curvature twice its value. Every finite-energy
scheme has the Section 5 convergence estimates. -/
theorem confinedNegPowerEnergy_const_closedBall_hk_flow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R q : ℝ} (hR : 0 < R) (hr : QRange (Module.finrank ℝ E) q) (v : ℝ) :
    let B : Set E := Metric.closedBall x₀ R
    letI := (Metric.isClosed_closedBall (x := x₀) (ε := R)).completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let mB : Measure B := m.comap Subtype.val
    let φ := confinedNegPowerEnergy mB q (fun _ ↦ v)
    HasCompactRegularFlow φ (2*v) (regularSet φ (fun j ↦ {z | recoveryDensityClass mB j z})) ∧
      (∃ F, FiniteEnergyMMFlow φ (2*v) F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  intro B
  let _ := (Metric.isClosed_closedBall (x := x₀) (ε := R)).completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro mB φ
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hmB : mB univ = m B := by
    change m.comap Subtype.val univ = m B
    rw [comap_subtype_coe_apply hB, Subtype.coe_image_univ]
  let _ : IsFiniteMeasure mB := ⟨hmB ▸ (isCompact_closedBall x₀ R).measure_lt_top⟩
  have hpos : mB univ ≠ 0 := by
    rw [hmB]
    exact (Measure.measure_pos_of_nonempty_interior m
      ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩).ne'
  obtain ⟨_, hq₀, hq₁, _⟩ := qRange_admissible_params hr
  have hH : ConeHessianLowerBound Set.univ (fun _ : E ↦ v) (2*v) := by
    simpa only [zero_mul, add_zero] using
      (smoothPowerPotential_coneHessian (E := E) (α := v) (m := 0) (β := 0)
        le_rfl le_rfl).2
  apply confinedNegPowerEnergy_closedBall_hk_flow_of_oneStep_density (V := fun _ ↦ v) m x₀ hR
    isOpen_univ (subset_univ B) hr contDiffOn_const (fun x _ ↦ hH x (mem_univ x))
  exact confinedNegPowerEnergy_const_oneStep_density mB hpos hq₀ hq₁ v

section OutwardClosedBallHK

open EVIPaper.LogEntropyTransport
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **`Λ = 0` specialization unconditionally discharging canonical
`HKStepUpperCap` (`ConfinedCompactHKFlow.lean:1751`)** on any closed ball `Metric.closedBall x₀ R`
(`0 < R`) for any `C²` potential `V` with outward boundary normal on `Metric.sphere x₀ R`. -/
theorem confinedNegPowerEnergy_closedBall_hkStepUpperCap
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q M₀ : ℝ} {V : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hM₀ : 0 < M₀)
    (hV : ContDiffOn ℝ 2 V U)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)) :
    let B : Set E := Metric.closedBall x₀ R
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    HKStepUpperCap m_B (confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))) M₀ := by
  intro B
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  intro m_B
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  have hm_B_fin : IsFiniteMeasure m_B := finiteMeasure_comap_compact m (isCompact_closedBall x₀ R)
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  obtain ⟨C_star, τ_star, hCs, hτs, _, hcap⟩ :=
    confinedNegPowerEnergy_closedBall_shifted_upperCap m x₀ hR hU hBU hq0 hq1 hM₀ le_rfl hV hV_out
  refine ⟨C_star, τ_star, hCs, hτs, ?_⟩
  intro τ M μ ν hτ hτle hM _ _ hμ_le hstep
  obtain ⟨γ, hγ_eq, hγ_min_all⟩ := exists_ordinaryPlan_minimizes μ.toFiniteMeasure ν.toFiniteMeasure
  have hm_ac : m_B ≪ ν.toFiniteMeasure.toMeasure :=
    confinedNegPowerEnergy_hk_reference_ac_target m_B hq0 hq1 hV_B hτ hstep
  have hlabel := confinedNegPowerEnergy_hk_targetLabel m_B hq0 hq1 hV_B hτ hstep hγ_eq
  refine hcap γ (Λ := 0) hτ hτle (by simp) hM hm_ac (fun η ↦ hγ_min_all η.1) ?_ hμ_le
  filter_upwards [hlabel] with y hy
  exact hy.trans (by rw [sub_zero]; rfl)

/-- `[on actual measures]` **Unconditional §3.2 compact-ball `HK` `EVI` flow** for every `C²`
potential on `U ⊇ Metric.closedBall x₀ R` (`0 < R`) satisfying `ConeHessianLowerBound` and
the outward boundary normal condition `∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)`. -/
theorem confinedNegPowerEnergy_closedBall_hk_flow_unconditional
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : HKMeasure B → EReal := confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))
    let dens : ℕ → Set (HKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z}
    HasCompactRegularFlow φ_B lam (regularSet φ_B dens) ∧
      (∃ F : ℝ → HKMeasure B → HKMeasure B, FiniteEnergyMMFlow φ_B lam F) ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ τe → ∀ y : HKMeasure B,
        ∃ U : ℕ → HKMeasure B, U 0 = y ∧ IsMMScheme φ_B τ U ∧
          ∃ u : ℝ → HKMeasure B, IsGeodesicInterpolant τ U u) := by
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  exact confinedNegPowerEnergy_closedBall_hk_flow_of_upperCap m x₀ hR hU hBU hr hV hH fun j₀ ↦
    confinedNegPowerEnergy_closedBall_hkStepUpperCap m x₀ hR hU hBU hq0 hq1 (by positivity) hV hV_out

end OutwardClosedBallHK

end EVIPaper.E6
