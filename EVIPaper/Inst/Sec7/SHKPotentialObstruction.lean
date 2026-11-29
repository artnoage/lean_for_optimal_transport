module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.InteriorDensityEnergy
public import EVIPaper.Found.R.Energy
public import EVIPaper.Found.R.ThreeBallMidpointLimit
public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Inst.Sec6.InfiniteVolumeObstruction
public import EVIPaper.Sec2.ThreeBlockMidpoint
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Potential bounds forced by weak SHK convexity

E6 Theorem 4.1. The three-ball test yields a finite recession slope and an
essential upper bound for the potential. If the density quotient is unbounded
below, diffuse probabilities also exclude an EVI solution in the bounded-potential
case. Both conclusions apply to the concrete confined negative-power energy.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Metric Set Filter Real
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec6.InfiniteVolume EVIPaper.PhysicalCone
open scoped ENNReal NNReal Topology

section Theorem41Part1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Agreement with `∫ E(ρ) dm + ∫ V dν` on bounded compactly supported probability densities.**
Covers both the 3-ball test measures of Theorem 4.1(1) and the diffuse uniform cube probabilities of
Theorem 4.1(2), requiring no assumption on `Φ` off compactly supported bounded densities. -/
def AgreesOnBoundedCompactProbabilitiesWithPotential (m : Measure E) (E_fun : ℝ → ℝ)
    (V : E → ℝ) (Φ : SHKMeasure E → EReal) : Prop :=
  ∀ (ν : SHKMeasure E) (ρ : E → ℝ) (R : ℝ),
    Measurable ρ → (∀ x, 0 ≤ ρ x) → (∃ M : ℝ, ∀ x, ρ x ≤ M) →
    (∀ x, x ∉ closedBall (0 : E) R → ρ x = 0) →
    (ν.toProbabilityMeasure : Measure E) = m.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    Φ ν = (((∫ x, E_fun (ρ x) ∂m) + ∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) : ℝ) : EReal)

omit [BorelSpace E] in
private theorem integrable_potential_of_bounded_compact_density (m : Measure E)
    {V : E → ℝ} (hV : LocallyIntegrable V m)
    {ν : SHKMeasure E} {ρ : E → ℝ} {R : ℝ}
    (hρ : Measurable ρ) (hnn : ∀ x, 0 ≤ ρ x) (hbdd : ∃ M : ℝ, ∀ x, ρ x ≤ M)
    (hoff : ∀ x, x ∉ closedBall (0 : E) R → ρ x = 0)
    (hν : (ν.toProbabilityMeasure : Measure E) = m.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    Integrable V (ν.toProbabilityMeasure : Measure E) ∧
      ∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) = ∫ x, V x * ρ x ∂m := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hV_ball : IntegrableOn V (closedBall (0 : E) R) m :=
    hV.integrableOn_isCompact (isCompact_closedBall (0 : E) R)
  have hVρ_meas : AEStronglyMeasurable (fun x ↦ V x * ρ x) m :=
    hV.aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have hVρ_int : Integrable (fun x ↦ V x * ρ x) m := by
    have hball : IntegrableOn (fun x ↦ V x * ρ x) (closedBall (0 : E) R) m := by
      refine (hV_ball.norm.const_mul (max M 0)).mono' hVρ_meas.restrict ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn x), Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (abs_nonneg _)
    exact hball.integrable_of_forall_notMem_eq_zero fun x hx ↦ by rw [hoff x hx, mul_zero]
  have hV_int : Integrable V (ν.toProbabilityMeasure : Measure E) := by
    rw [hν, integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hVρ_int.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul, mul_comm]
  have hint_eq : ∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) = ∫ x, V x * ρ x ∂m := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1
    funext x
    rw [ENNReal.toReal_ofReal (hnn x), smul_eq_mul, mul_comm]
  exact ⟨hV_int, hint_eq⟩

omit [BorelSpace E] in
/-- `[on actual measures]` **Bridge for `confinedNegPowerEnergy` on `SHKMeasure E`.**
For every `0 < q` and every `LocallyIntegrable V m`, the confined negative-power energy
`∫ V dν - ∫ ρ^q dm` on `SHKMeasure E` satisfies `AgreesOnBoundedCompactProbabilitiesWithPotential`
with `E_fun = negPow q` (and every bounded compactly supported probability density lies in its
effective domain `dom`). -/
theorem agreesOnBoundedCompactProbabilitiesWithPotential_confinedNegPower
    (m : Measure E) [m.IsAddHaarMeasure] {q : ℝ} (hq0 : 0 < q)
    {V : E → ℝ} (hV : LocallyIntegrable V m) :
    AgreesOnBoundedCompactProbabilitiesWithPotential m (negPow q) V
      (fun ν : SHKMeasure E ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) := by
  classical
  intro ν ρ R hρ hnn hbdd hoff hν
  obtain ⟨hV_int, _⟩ := integrable_potential_of_bounded_compact_density m hV hρ hnn hbdd hoff hν
  obtain ⟨M, hM⟩ := hbdd
  have hrn : measureDensity ν.toHKMeasure m =ᵐ[m] ρ := by
    filter_upwards [Measure.rnDeriv_withDensity m hρ.ennreal_ofReal] with x hx
    change ((ν.toProbabilityMeasure : Measure E).rnDeriv m x).toReal = ρ x
    rw [hν, hx, ENNReal.toReal_ofReal (hnn x)]
  have hρq_int : Integrable (fun x ↦ ρ x ^ q) m := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ρ x ^ q) m := (hρ.pow_const q).aestronglyMeasurable
    have hball : IntegrableOn (fun x ↦ ρ x ^ q) (closedBall (0 : E) R) m := by
      refine IntegrableOn.of_bound (isCompact_closedBall (x := (0 : E)) (r := R)).measure_lt_top
        hmeas.restrict ((max M 0) ^ q) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnn x) q)]
      exact Real.rpow_le_rpow (hnn x) ((hM x).trans (le_max_left _ _)) hq0.le
    exact hball.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
      rw [hoff x hx, Real.zero_rpow hq0.ne']
  have hdens_int : Integrable (fun x ↦ measureDensity ν.toHKMeasure m x ^ q) m :=
    hρq_int.congr (hrn.mono fun x hx ↦ by dsimp only; rw [hx.symm])
  have hint_eq : ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m = ∫ x, ρ x ^ q ∂m :=
    integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hneg_eq : ∫ x, negPow q (ρ x) ∂m = -(∫ x, ρ x ^ q ∂m) := by
    simp only [negPow, integral_neg]
  change (if Integrable V (ν.toProbabilityMeasure : Measure E) ∧
      Integrable (fun x ↦ measureDensity ν.toHKMeasure m x ^ q) m
    then ((∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) -
            ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m : ℝ) : EReal)
    else ⊤) = _
  rw [ite_eq_left ⟨hV_int, hdens_int⟩, hint_eq, hneg_eq]
  congr 1
  ring

omit [BorelSpace E] in
/-- `[on actual measures]` **Bridge for canonical `relaxedEnergy + ∫ V dν` on `SHKMeasure E`.** -/
theorem agreesOnBoundedCompactProbabilitiesWithPotential_relaxedEnergy_add
    (m : Measure E) [m.IsAddHaarMeasure] {E_fun : ℝ → ℝ} (hE : IsEnergyDensity E_fun)
    (hneg : ∀ ν : SHKMeasure E, energyNegative E_fun m ν.toHKMeasure ≠ ⊤)
    {V : E → ℝ} (hV : LocallyIntegrable V m) :
    AgreesOnBoundedCompactProbabilitiesWithPotential m E_fun V
      (fun ν : SHKMeasure E ↦
        relaxedEnergy E_fun hE m ν.toHKMeasure (hneg ν) +
          open Classical in
          if Integrable V (ν.toProbabilityMeasure : Measure E)
          then ((∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) : ℝ) : EReal)
          else ⊤) := by
  classical
  intro ν ρ R hρ hnn hbdd hoff hν
  obtain ⟨hV_int, _⟩ := integrable_potential_of_bounded_compact_density m hV hρ hnn hbdd hoff hν
  obtain ⟨M, hM⟩ := hbdd
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  have hrn : measureDensity ν.toHKMeasure m =ᵐ[m] ρ := by
    filter_upwards [Measure.rnDeriv_withDensity m hρ.ennreal_ofReal] with x hx
    change ((ν.toProbabilityMeasure : Measure E).rnDeriv m x).toReal = ρ x
    rw [hν, hx, ENNReal.toReal_ofReal (hnn x)]
  have hcont : ContinuousOn E_fun (Icc 0 (max M 0)) :=
    (hE.convexOn.continuousOn_Ici hE.continuousWithinAt_zero).mono fun _ hx ↦ hx.1
  obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image hcont.norm
  have hEρ_meas : AEStronglyMeasurable (fun x ↦ E_fun (ρ x)) m :=
    (energyDensity_measurable hE ν.toHKMeasure m).aestronglyMeasurable.congr
      (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hEρ_int : Integrable (fun x ↦ E_fun (ρ x)) m := by
    have hball : IntegrableOn (fun x ↦ E_fun (ρ x)) (closedBall (0 : E) R) m :=
      IntegrableOn.of_bound (isCompact_closedBall (x := (0 : E)) (r := R)).measure_lt_top
        hEρ_meas.restrict b <|
        Eventually.of_forall fun x ↦ hb ⟨ρ x, ⟨hnn x, (hM x).trans (le_max_left _ _)⟩, rfl⟩
    exact hball.integrable_of_forall_notMem_eq_zero fun x hx ↦ by rw [hoff x hx, hE.map_zero]
  have hac : (ν.toHKMeasure.toFiniteMeasure : Measure E) ≪ m := by
    change (ν.toProbabilityMeasure : Measure E) ≪ m
    rw [hν]
    exact withDensity_absolutelyContinuous _ _
  have hrel := relaxedEnergy_ac_eq_integral_of_guard hE m ν.toHKMeasure (hneg ν) hac
    (hEρ_int.congr (hrn.mono fun x hx ↦ by dsimp only; rw [hx.symm]))
  have hint_eq : ∫ x, E_fun (measureDensity ν.toHKMeasure m x) ∂m = ∫ x, E_fun (ρ x) ∂m :=
    integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  change relaxedEnergy E_fun hE m ν.toHKMeasure (hneg ν) +
    (if Integrable V (ν.toProbabilityMeasure : Measure E)
      then ((∫ x, V x ∂(ν.toProbabilityMeasure : Measure E) : ℝ) : EReal) else ⊤) = _
  rw [hrel, hint_eq, ite_eq_left hV_int, ← EReal.coe_add]

private theorem addHaar_closedBall_toReal_eq (m : Measure E) [m.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (m (closedBall x r)).toReal = r ^ Module.finrank ℝ E * (m (Metric.ball (0 : E) 1)).toReal := by
  rw [Measure.addHaar_closedBall m x hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

omit [BorelSpace E] in
private theorem addHaar_unitBall_pos (m : Measure E) [m.IsAddHaarMeasure] :
    0 < (m (Metric.ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos m 0 zero_lt_one).ne' (measure_ball_lt_top.ne)

private theorem closedBall_uniform_prob (m : Measure E) [m.IsAddHaarMeasure]
    (x : E) {r : ℝ} (hr : 0 < r) :
    let v : ℝ := (m (closedBall x r)).toReal
    0 < v ∧
      IsProbabilityMeasure (m.withDensity (fun y ↦ ENNReal.ofReal ((closedBall x r).indicator (fun _ ↦ v⁻¹) y))) := by
  intro v
  have hv_pos : 0 < v :=
    ENNReal.toReal_pos (measure_closedBall_pos m x hr).ne'
      (isCompact_closedBall (x := x) (r := r)).measure_lt_top.ne
  have hm_eq : m (closedBall x r) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal (isCompact_closedBall (x := x) (r := r)).measure_lt_top.ne).symm
  refine ⟨hv_pos, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun y ↦ ENNReal.ofReal ((closedBall x r).indicator (fun _ ↦ v⁻¹) y)) =
      (closedBall x r).indicator (fun _ ↦ ENNReal.ofReal v⁻¹) := by
    funext y
    by_cases hy : y ∈ closedBall x r <;> simp [hy]
  rw [heq, lintegral_indicator measurableSet_closedBall, lintegral_const,
    Measure.restrict_apply_univ, hm_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hv_pos.le),
    inv_mul_cancel₀ hv_pos.ne', ENNReal.ofReal_one]

/-- `[on actual measures]` **Theorem 4.1(1) — Exact 3-ball midpoint bound `(4.1)` on `(SHKMeasure E, SHK)`.**
Let `E` be a finite-dimensional real inner product space of dimension `≥ 1` with Haar measure `m`,
`V : E → ℝ` locally integrable, `E_fun : ℝ → ℝ` with `E_fun 0 = 0`, `ContinuousAt E_fun (1 / 4)`,
and `HasDerivAt E_fun E'c0 c0` at `c0 := ((m (closedBall x₁ r₀)).toReal)⁻¹`. For any `r₀ ∈ (0, π / 4)`,
any two Lebesgue points `x₂, x₃` of `V` with `π < dist x₂ x₃`, and any `x₁` with `π < dist x₁ x₂`
and `π < dist x₁ x₃`, weak geodesic `λ`-convexity of any `Φ : SHKMeasure E → EReal` agreeing with
`∫ E_fun(ρ) dm + ∫ V dν` on bounded compactly supported probability densities forces `(4.1)`:
`⨍ y in closedBall x₁ r₀, V y ∂m ≤ (V x₂ + V x₃) / 2 - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4) - E'c0 / 2)`. -/
theorem shk_weakConvex_three_ball_bound (m : Measure E) [m.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E)
    {V : E → ℝ} (hV : LocallyIntegrable V m)
    {E_fun : ℝ → ℝ} (hE0 : E_fun 0 = 0) (hEcont : ContinuousAt E_fun (1 / 4))
    {x₁ x₂ x₃ : E} {r₀ E'c0 lam : ℝ}
    (hr₀ : 0 < r₀) (hr₀π : r₀ < Real.pi / 4)
    (hEdiff : HasDerivAt E_fun E'c0 ((m (closedBall x₁ r₀)).toReal)⁻¹)
    (hLeb₂ : Tendsto (fun r ↦ ⨍ y in closedBall x₂ r, V y ∂m) (𝓝[>] 0) (𝓝 (V x₂)))
    (hLeb₃ : Tendsto (fun r ↦ ⨍ y in closedBall x₃ r, V y ∂m) (𝓝[>] 0) (𝓝 (V x₃)))
    (h23 : Real.pi < dist x₂ x₃) (h12 : Real.pi < dist x₁ x₂) (h13 : Real.pi < dist x₁ x₃)
    {Φ : SHKMeasure E → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential m E_fun V Φ)
    (hw : WeaklyGeodesicallyConvex Φ lam) :
    ⨍ y in closedBall x₁ r₀, V y ∂m ≤
      (V x₂ + V x₃) / 2 - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4) - E'c0 / 2) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let ω : ℝ := (m (Metric.ball (0 : E) 1)).toReal
  have hω : 0 < ω := addHaar_unitBall_pos m
  let B₁ : Set E := closedBall x₁ r₀
  let v₀ : ℝ := (m B₁).toReal
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_closedBall_pos m x₁ hr₀).ne'
      (isCompact_closedBall (x := x₁) (r := r₀)).measure_lt_top.ne
  let c₀ : ℝ := v₀⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hv₀_pos
  let r_eps : ℝ → ℝ := fun ε ↦ (Real.sin ε ^ 2 / ω) ^ (1 / (d : ℝ))
  let V2_eps : ℝ → ℝ := fun ε ↦ ⨍ y in closedBall x₂ (r_eps ε), V y ∂m
  let V3_eps : ℝ → ℝ := fun ε ↦ ⨍ y in closedBall x₃ (r_eps ε), V y ∂m
  have hr_tendsto : Tendsto r_eps (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hsin_0 : Tendsto (fun ε : ℝ ↦ Real.sin ε) (𝓝[>] 0) (𝓝 0) :=
        (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans (by simp)
      have hsin0 : Tendsto (fun ε : ℝ ↦ Real.sin ε ^ 2 / ω) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hsin_0.pow 2).div_const ω
      have hr0 : Tendsto (fun t : ℝ ↦ t ^ (1 / (d : ℝ))) (𝓝 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))).tendsto 0
        rw [Real.zero_rpow (by positivity : (1 : ℝ) / (d : ℝ) ≠ 0)] at hc
        exact hc
      exact hr0.comp hsin0
    · have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Real.pi / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos]))
      filter_upwards [self_mem_nhdsWithin, hlt] with ε hε0 hεπ
      have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
      exact Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hsin) hω) _
  have hV2 : Tendsto V2_eps (𝓝[>] 0) (𝓝 (V x₂)) := hLeb₂.comp hr_tendsto
  have hV3 : Tendsto V3_eps (𝓝[>] 0) (𝓝 (V x₃)) := hLeb₃.comp hr_tendsto
  apply shk_three_ball_midpoint_limit hc₀_pos hEdiff hEcont hV2 hV3
  have hsmall_r : ∀ᶠ ε : ℝ in 𝓝[>] 0, r_eps ε < r₀ :=
    (tendsto_nhdsWithin_iff.mp hr_tendsto).1.eventually (Iio_mem_nhds hr₀)
  have hlt_pi : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < Real.pi / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [Real.pi_pos]))
  filter_upwards [self_mem_nhdsWithin, hlt_pi, hsmall_r] with ε hε0 hεπ hr_lt
  have hε_pos : 0 < ε := hε0
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin ε ^ 2 := sq_pos_of_pos hsin_pos
  have hr_pos : 0 < r_eps ε := Real.rpow_pos_of_pos (div_pos hsin2_pos hω) _
  let B₂ : Set E := closedBall x₂ (r_eps ε)
  let B₃ : Set E := closedBall x₃ (r_eps ε)
  have hr_vol : r_eps ε ^ d * ω = Real.sin ε ^ 2 := by
    dsimp only [r_eps]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hsin2_pos.le hω.le),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one, div_mul_cancel₀ _ hω.ne']
  have hmB₂ : (m B₂).toReal = Real.sin ε ^ 2 := by
    rw [addHaar_closedBall_toReal_eq m x₂ hr_pos.le]
    exact hr_vol
  have hmB₃ : (m B₃).toReal = Real.sin ε ^ 2 := by
    rw [addHaar_closedBall_toReal_eq m x₃ hr_pos.le]
    exact hr_vol
  have hsep12 : ∀ y ∈ B₁, ∀ z ∈ B₂, Real.pi / 2 < dist y z := fun y hy z hz ↦ by
    have h1 : dist y x₁ ≤ r₀ := mem_closedBall.mp hy
    have h2 : dist z x₂ ≤ r_eps ε := mem_closedBall.mp hz
    have htri := dist_triangle4 x₁ y z x₂
    rw [dist_comm x₁ y] at htri
    linarith
  have hsep13 : ∀ y ∈ B₁, ∀ z ∈ B₃, Real.pi / 2 < dist y z := fun y hy z hz ↦ by
    have h1 : dist y x₁ ≤ r₀ := mem_closedBall.mp hy
    have h3 : dist z x₃ ≤ r_eps ε := mem_closedBall.mp hz
    have htri := dist_triangle4 x₁ y z x₃
    rw [dist_comm x₁ y] at htri
    linarith
  have hsep23 : ∀ y ∈ B₂, ∀ z ∈ B₃, Real.pi / 2 < dist y z := fun y hy z hz ↦ by
    have h2 : dist y x₂ ≤ r_eps ε := mem_closedBall.mp hy
    have h3 : dist z x₃ ≤ r_eps ε := mem_closedBall.mp hz
    have htri := dist_triangle4 x₂ y z x₃
    rw [dist_comm x₂ y] at htri
    linarith
  have hd12 : Disjoint B₁ B₂ := disjoint_of_pi_div_two_lt_dist hsep12
  have hd13 : Disjoint B₁ B₃ := disjoint_of_pi_div_two_lt_dist hsep13
  have hd23 : Disjoint B₂ B₃ := disjoint_of_pi_div_two_lt_dist hsep23
  let μ₁ : SHKMeasure E := ⟨⟨m.withDensity (fun y ↦ ENNReal.ofReal (B₁.indicator (fun _ ↦ c₀) y)),
    (closedBall_uniform_prob m x₁ hr₀).2⟩⟩
  let μ₂ : SHKMeasure E := ⟨⟨m.withDensity (fun y ↦ ENNReal.ofReal (B₂.indicator (fun _ ↦ (m B₂).toReal⁻¹) y)),
    (closedBall_uniform_prob m x₂ hr_pos).2⟩⟩
  let μ₃ : SHKMeasure E := ⟨⟨m.withDensity (fun y ↦ ENNReal.ofReal (B₃.indicator (fun _ ↦ (m B₃).toReal⁻¹) y)),
    (closedBall_uniform_prob m x₃ hr_pos).2⟩⟩
  have hμ_carr (B : Set E) (hB : MeasurableSet B) (c : ℝ) :
      (m.withDensity (fun y ↦ ENNReal.ofReal (B.indicator (fun _ ↦ c) y))) Bᶜ = 0 := by
    rw [withDensity_apply _ hB.compl]
    have h0 : ∀ y ∈ Bᶜ, ENNReal.ofReal (B.indicator (fun _ ↦ c) y) = 0 := fun y hy ↦ by
      simp [indicator_of_notMem hy]
    rw [setLIntegral_congr_fun hB.compl h0, lintegral_zero]
  have hμ₁ : (μ₁.toProbabilityMeasure : Measure E) B₁ᶜ = 0 := hμ_carr B₁ measurableSet_closedBall _
  have hμ₂ : (μ₂.toProbabilityMeasure : Measure E) B₂ᶜ = 0 := hμ_carr B₂ measurableSet_closedBall _
  have hμ₃ : (μ₃.toProbabilityMeasure : Measure E) B₃ᶜ = 0 := hμ_carr B₃ measurableSet_closedBall _
  let ν₀ := threeBlockEndpoint μ₁ μ₂ ε
  let ν₁ := threeBlockEndpoint μ₁ μ₃ ε
  let νₘ := threeBlockMidSHK μ₁ μ₂ μ₃ ε
  let M : ℝ := 1 - Real.sin ε ^ 2 / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith [Real.sin_sq_le_one ε]
  let Rbig : ℝ := max (‖x₁‖ + r₀) (max (‖x₂‖ + r₀) (‖x₃‖ + r₀)) + 1
  have hsub_R : B₁ ⊆ closedBall (0 : E) Rbig ∧ B₂ ⊆ closedBall (0 : E) Rbig ∧
      B₃ ⊆ closedBall (0 : E) Rbig := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [mem_closedBall, dist_zero_right]
      have htri := dist_triangle y x₁ 0
      rw [dist_zero_right, dist_zero_right] at htri
      have h2 : dist y x₁ ≤ r₀ := mem_closedBall.mp hy
      have h3 : ‖x₁‖ + r₀ ≤ max (‖x₁‖ + r₀) (max (‖x₂‖ + r₀) (‖x₃‖ + r₀)) := le_max_left _ _
      dsimp only [Rbig]; linarith
    · intro y hy
      rw [mem_closedBall, dist_zero_right]
      have htri := dist_triangle y x₂ 0
      rw [dist_zero_right, dist_zero_right] at htri
      have h2 : dist y x₂ ≤ r_eps ε := mem_closedBall.mp hy
      have h3 : ‖x₂‖ + r₀ ≤ max (‖x₁‖ + r₀) (max (‖x₂‖ + r₀) (‖x₃‖ + r₀)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [Rbig]; linarith
    · intro y hy
      rw [mem_closedBall, dist_zero_right]
      have htri := dist_triangle y x₃ 0
      rw [dist_zero_right, dist_zero_right] at htri
      have h2 : dist y x₃ ≤ r_eps ε := mem_closedBall.mp hy
      have h3 : ‖x₃‖ + r₀ ≤ max (‖x₁‖ + r₀) (max (‖x₂‖ + r₀) (‖x₃‖ + r₀)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [Rbig]; linarith
  -- Evaluate `Φ` on any nonnegative linear combination `α₁ • μ₁ + α₂ • μ₂ + α₃ • μ₃`
  have heval_combo (ν : SHKMeasure E) (α₁ α₂ α₃ : ℝ)
      (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
      (hν_eq : (ν.toProbabilityMeasure : Measure E) =
        ENNReal.ofReal α₁ • (μ₁.toProbabilityMeasure : Measure E) +
          ENNReal.ofReal α₂ • (μ₂.toProbabilityMeasure : Measure E) +
          ENNReal.ofReal α₃ • (μ₃.toProbabilityMeasure : Measure E)) :
      Φ ν = (((v₀ * E_fun (α₁ * c₀) + Real.sin ε ^ 2 * E_fun (α₂ / Real.sin ε ^ 2) +
          Real.sin ε ^ 2 * E_fun (α₃ / Real.sin ε ^ 2)) +
        (α₁ * (⨍ y in B₁, V y ∂m) + α₂ * V2_eps ε + α₃ * V3_eps ε) : ℝ) : EReal) := by
    let ρ : E → ℝ := fun y ↦
      B₁.indicator (fun _ ↦ α₁ * c₀) y +
        B₂.indicator (fun _ ↦ α₂ / Real.sin ε ^ 2) y +
        B₃.indicator (fun _ ↦ α₃ / Real.sin ε ^ 2) y
    have hρ_meas : Measurable ρ :=
      ((measurable_const.indicator measurableSet_closedBall).add
        (measurable_const.indicator measurableSet_closedBall)).add
        (measurable_const.indicator measurableSet_closedBall)
    have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦ by
      dsimp only [ρ]
      exact add_nonneg (add_nonneg
        (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₁ hc₀_pos.le) _)
        (indicator_nonneg (fun _ _ ↦ div_nonneg hα₂ hsin2_pos.le) _))
        (indicator_nonneg (fun _ _ ↦ div_nonneg hα₃ hsin2_pos.le) _)
    have hρ_bdd : ∃ K : ℝ, ∀ y, ρ y ≤ K := by
      refine ⟨α₁ * c₀ + α₂ / Real.sin ε ^ 2 + α₃ / Real.sin ε ^ 2, fun y ↦ ?_⟩
      dsimp only [ρ]
      have h1 : B₁.indicator (fun _ ↦ α₁ * c₀) y ≤ α₁ * c₀ := by
        by_cases h : y ∈ B₁ <;> simp [h, mul_nonneg hα₁ hc₀_pos.le]
      have h2 : B₂.indicator (fun _ ↦ α₂ / Real.sin ε ^ 2) y ≤ α₂ / Real.sin ε ^ 2 := by
        by_cases h : y ∈ B₂ <;> simp [h, div_nonneg hα₂ hsin2_pos.le]
      have h3 : B₃.indicator (fun _ ↦ α₃ / Real.sin ε ^ 2) y ≤ α₃ / Real.sin ε ^ 2 := by
        by_cases h : y ∈ B₃ <;> simp [h, div_nonneg hα₃ hsin2_pos.le]
      linarith
    have hρ_off : ∀ y, y ∉ closedBall (0 : E) Rbig → ρ y = 0 := fun y hy ↦ by
      have h1 : y ∉ B₁ := fun h ↦ hy (hsub_R.1 h)
      have h2 : y ∉ B₂ := fun h ↦ hy (hsub_R.2.1 h)
      have h3 : y ∉ B₃ := fun h ↦ hy (hsub_R.2.2 h)
      simp [ρ, h1, h2, h3]
    have hν_wd : (ν.toProbabilityMeasure : Measure E) =
        m.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
      rw [hν_eq]
      have hsm (α : ℝ) (hα : 0 ≤ α) (B : Set E) (c : ℝ) (hc : 0 ≤ c) :
          ENNReal.ofReal α • m.withDensity (fun y ↦ ENNReal.ofReal (B.indicator (fun _ ↦ c) y)) =
            m.withDensity (fun y ↦ ENNReal.ofReal (B.indicator (fun _ ↦ α * c) y)) := by
        rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext y
        by_cases hy : y ∈ B
        · simp [hy, ENNReal.ofReal_mul hα]
        · simp [hy]
      change ENNReal.ofReal α₁ • m.withDensity (fun y ↦ ENNReal.ofReal (B₁.indicator (fun _ ↦ c₀) y)) +
        ENNReal.ofReal α₂ • m.withDensity (fun y ↦ ENNReal.ofReal (B₂.indicator (fun _ ↦ (m B₂).toReal⁻¹) y)) +
        ENNReal.ofReal α₃ • m.withDensity (fun y ↦ ENNReal.ofReal (B₃.indicator (fun _ ↦ (m B₃).toReal⁻¹) y)) = _
      rw [hmB₂, hmB₃, hsm α₁ hα₁ B₁ c₀ hc₀_pos.le,
        hsm α₂ hα₂ B₂ (Real.sin ε ^ 2)⁻¹ (inv_nonneg.mpr hsin2_pos.le),
        hsm α₃ hα₃ B₃ (Real.sin ε ^ 2)⁻¹ (inv_nonneg.mpr hsin2_pos.le),
        ← withDensity_add_left ((measurable_const.indicator measurableSet_closedBall).ennreal_ofReal),
        ← withDensity_add_left (((measurable_const.indicator measurableSet_closedBall).ennreal_ofReal).add
          ((measurable_const.indicator measurableSet_closedBall).ennreal_ofReal))]
      congr 1
      funext y
      dsimp only [ρ, Pi.add_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.ofReal_add (add_nonneg (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₁ hc₀_pos.le) _)
          (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₂ (inv_nonneg.mpr hsin2_pos.le)) _))
          (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₃ (inv_nonneg.mpr hsin2_pos.le)) _),
        ENNReal.ofReal_add (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₁ hc₀_pos.le) _)
          (indicator_nonneg (fun _ _ ↦ mul_nonneg hα₂ (inv_nonneg.mpr hsin2_pos.le)) _)]
    have hΦ := hagrees ν ρ Rbig hρ_meas hρ_nn hρ_bdd hρ_off hν_wd
    have hE_split : ∀ y : E, E_fun (ρ y) =
        B₁.indicator (fun _ ↦ E_fun (α₁ * c₀)) y +
          B₂.indicator (fun _ ↦ E_fun (α₂ / Real.sin ε ^ 2)) y +
          B₃.indicator (fun _ ↦ E_fun (α₃ / Real.sin ε ^ 2)) y := by
      intro y
      dsimp only [ρ]
      by_cases h1 : y ∈ B₁
      · have h2 : y ∉ B₂ := Set.disjoint_left.mp hd12 h1
        have h3 : y ∉ B₃ := Set.disjoint_left.mp hd13 h1
        simp [h1, h2, h3]
      · by_cases h2 : y ∈ B₂
        · have h3 : y ∉ B₃ := Set.disjoint_left.mp hd23 h2
          simp [h1, h2, h3]
        · by_cases h3 : y ∈ B₃
          · simp [h1, h2, h3]
          · simp [h1, h2, h3, hE0]
    have hE_int : ∫ y, E_fun (ρ y) ∂m =
        v₀ * E_fun (α₁ * c₀) + Real.sin ε ^ 2 * E_fun (α₂ / Real.sin ε ^ 2) +
          Real.sin ε ^ 2 * E_fun (α₃ / Real.sin ε ^ 2) := by
      have hi1 : Integrable (B₁.indicator (fun _ : E ↦ E_fun (α₁ * c₀))) m :=
        (integrableOn_const (isCompact_closedBall (x := x₁) (r := r₀)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      have hi2 : Integrable (B₂.indicator (fun _ : E ↦ E_fun (α₂ / Real.sin ε ^ 2))) m :=
        (integrableOn_const (isCompact_closedBall (x := x₂) (r := r_eps ε)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      have hi3 : Integrable (B₃.indicator (fun _ : E ↦ E_fun (α₃ / Real.sin ε ^ 2))) m :=
        (integrableOn_const (isCompact_closedBall (x := x₃) (r := r_eps ε)).measure_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      have hi12 : Integrable (fun y : E ↦
          B₁.indicator (fun _ : E ↦ E_fun (α₁ * c₀)) y +
            B₂.indicator (fun _ : E ↦ E_fun (α₂ / Real.sin ε ^ 2)) y) m := hi1.add hi2
      simp_rw [hE_split]
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_indicator_const _ measurableSet_closedBall,
        integral_indicator_const _ measurableSet_closedBall,
        integral_indicator_const _ measurableSet_closedBall,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change (m B₁).toReal * E_fun (α₁ * c₀) + (m B₂).toReal * E_fun (α₂ / Real.sin ε ^ 2) +
        (m B₃).toReal * E_fun (α₃ / Real.sin ε ^ 2) = _
      rw [hmB₂, hmB₃]
    have hV_int : ∫ y, V y ∂(ν.toProbabilityMeasure : Measure E) =
        α₁ * (⨍ y in B₁, V y ∂m) + α₂ * V2_eps ε + α₃ * V3_eps ε := by
      obtain ⟨_, hV_eq⟩ :=
        integrable_potential_of_bounded_compact_density m hV hρ_meas hρ_nn hρ_bdd hρ_off hν_wd
      rw [hV_eq]
      have h1 : Integrable (B₁.indicator (fun y ↦ V y * (α₁ * c₀))) m :=
        IntegrableOn.integrable_indicator
          ((hV.integrableOn_isCompact (isCompact_closedBall x₁ r₀)).mul_const _)
          measurableSet_closedBall
      have h2 : Integrable (B₂.indicator (fun y ↦ V y * (α₂ / Real.sin ε ^ 2))) m :=
        IntegrableOn.integrable_indicator
          ((hV.integrableOn_isCompact (isCompact_closedBall x₂ (r_eps ε))).mul_const _)
          measurableSet_closedBall
      have h3 : Integrable (B₃.indicator (fun y ↦ V y * (α₃ / Real.sin ε ^ 2))) m :=
        IntegrableOn.integrable_indicator
          ((hV.integrableOn_isCompact (isCompact_closedBall x₃ (r_eps ε))).mul_const _)
          measurableSet_closedBall
      have h12_int : Integrable (fun y : E ↦
          B₁.indicator (fun y ↦ V y * (α₁ * c₀)) y +
            B₂.indicator (fun y ↦ V y * (α₂ / Real.sin ε ^ 2)) y) m := h1.add h2
      have hfun : ∀ y : E, V y * ρ y =
          B₁.indicator (fun y ↦ V y * (α₁ * c₀)) y +
            B₂.indicator (fun y ↦ V y * (α₂ / Real.sin ε ^ 2)) y +
            B₃.indicator (fun y ↦ V y * (α₃ / Real.sin ε ^ 2)) y := by
        intro y
        dsimp only [ρ]
        by_cases hb1 : y ∈ B₁
        · simp [hb1, Set.disjoint_left.mp hd12 hb1, Set.disjoint_left.mp hd13 hb1]
        · by_cases hb2 : y ∈ B₂
          · simp [hb1, hb2, Set.disjoint_left.mp hd23 hb2]
          · by_cases hb3 : y ∈ B₃
            · simp [hb1, hb2, hb3]
            · simp [hb1, hb2, hb3]
      simp_rw [hfun]
      rw [integral_add h12_int h3, integral_add h1 h2,
        integral_indicator measurableSet_closedBall,
        integral_indicator measurableSet_closedBall,
        integral_indicator measurableSet_closedBall,
        integral_mul_const, integral_mul_const, integral_mul_const]
      simp only [V2_eps, V3_eps, setAverage_eq, smul_eq_mul]
      change (∫ y in B₁, V y ∂m) * (α₁ * c₀) + (∫ y in B₂, V y ∂m) * (α₂ / Real.sin ε ^ 2) +
        (∫ y in B₃, V y ∂m) * (α₃ / Real.sin ε ^ 2) =
        α₁ * ((m B₁).toReal⁻¹ * ∫ y in B₁, V y ∂m) +
          α₂ * ((m B₂).toReal⁻¹ * ∫ y in B₂, V y ∂m) +
          α₃ * ((m B₃).toReal⁻¹ * ∫ y in B₃, V y ∂m)
      rw [hmB₂, hmB₃]
      dsimp only [c₀, v₀]
      ring
    rw [hΦ, hE_int, hV_int]
  have hν₀_val : Φ ν₀ =
      (((c₀⁻¹ * E_fun (c₀ * Real.cos ε ^ 2) + Real.sin ε ^ 2 * E_fun 1) +
        (Real.cos ε ^ 2 * (⨍ y in B₁, V y ∂m) + Real.sin ε ^ 2 * V2_eps ε) : ℝ) : EReal) := by
    have h := heval_combo ν₀ (Real.cos ε ^ 2) (Real.sin ε ^ 2) 0
      (sq_nonneg _) (sq_nonneg _) le_rfl (by
        change ENNReal.ofReal (Real.cos ε ^ 2) • (μ₁.toProbabilityMeasure : Measure E) +
          ENNReal.ofReal (Real.sin ε ^ 2) • (μ₂.toProbabilityMeasure : Measure E) = _
        simp)
    rw [h]
    congr 1
    rw [div_self hsin2_pos.ne', zero_div, hE0]
    dsimp only [c₀]
    rw [inv_inv, mul_comm (Real.cos ε ^ 2) v₀⁻¹]
    ring
  have hν₁_val : Φ ν₁ =
      (((c₀⁻¹ * E_fun (c₀ * Real.cos ε ^ 2) + Real.sin ε ^ 2 * E_fun 1) +
        (Real.cos ε ^ 2 * (⨍ y in B₁, V y ∂m) + Real.sin ε ^ 2 * V3_eps ε) : ℝ) : EReal) := by
    have h := heval_combo ν₁ (Real.cos ε ^ 2) 0 (Real.sin ε ^ 2)
      (sq_nonneg _) le_rfl (sq_nonneg _) (by
        change ENNReal.ofReal (Real.cos ε ^ 2) • (μ₁.toProbabilityMeasure : Measure E) +
          ENNReal.ofReal (Real.sin ε ^ 2) • (μ₃.toProbabilityMeasure : Measure E) = _
        simp)
    rw [h]
    congr 1
    rw [div_self hsin2_pos.ne', zero_div, hE0]
    dsimp only [c₀]
    rw [inv_inv, mul_comm (Real.cos ε ^ 2) v₀⁻¹]
    ring
  have hνₘ_val : Φ νₘ =
      (((c₀⁻¹ * E_fun (c₀ * Real.cos ε ^ 2 / M) + 2 * Real.sin ε ^ 2 * E_fun (1 / (4 * M))) +
        (Real.cos ε ^ 2 * (⨍ y in B₁, V y ∂m) +
          Real.sin ε ^ 2 * (V2_eps ε + V3_eps ε) / 4) / M : ℝ) : EReal) := by
    have h := heval_combo νₘ (Real.cos ε ^ 2 / M) (Real.sin ε ^ 2 / (4 * M))
      (Real.sin ε ^ 2 / (4 * M))
      (div_nonneg (sq_nonneg _) hM_pos.le) (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (sq_nonneg _) (by positivity)) rfl
    rw [h]
    congr 1
    have hdiv1 : Real.cos ε ^ 2 / M * c₀ = c₀ * Real.cos ε ^ 2 / M := by ring
    have hdiv2 : Real.sin ε ^ 2 / (4 * M) / Real.sin ε ^ 2 = 1 / (4 * M) := by
      field_simp [hsin2_pos.ne', hM_pos.ne']
    rw [hdiv1, hdiv2]
    dsimp only [c₀]
    rw [inv_inv]
    ring
  have h₀_dom : ν₀ ∈ dom Φ := mem_dom.mpr (hν₀_val ▸ EReal.coe_lt_top _)
  have h₁_dom : ν₁ ∈ dom Φ := mem_dom.mpr (hν₁_val ▸ EReal.coe_lt_top _)
  obtain ⟨σ, hσ, hconv⟩ := hw ν₀ h₀_dom ν₁ h₁_dom
  have hmid_eq : σ (1 / 2) = νₘ :=
    threeBlock_shk_midpoint_unique measurableSet_closedBall measurableSet_closedBall
      measurableSet_closedBall hsep12 hsep13 hsep23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ hε_pos hεπ hσ
  have hdist_eq : dist ν₀ ν₁ = Real.arccos (Real.cos ε ^ 2) :=
    threeBlock_shkDistance measurableSet_closedBall measurableSet_closedBall
      measurableSet_closedBall hsep12 hsep13 hsep23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ ε
  have hchord := hconv.endpointInequality (hσ.2.1 ▸ h₀_dom) (hσ.2.2 ▸ h₁_dom) (1 / 2)
    (by constructor <;> norm_num)
  rw [hmid_eq, hσ.2.1, hσ.2.2, hν₀_val, hν₁_val, hνₘ_val, hdist_eq,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hchord
  dsimp only [M] at hchord ⊢
  linarith

private theorem quotient_le_deriv_of_convexOn {E_fun : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    {c : ℝ} (hc : 0 < c) (hdiff : DifferentiableAt ℝ E_fun c) :
    E_fun c / c ≤ deriv E_fun c := by
  simpa [slope_def_field, hE0] using hconv.slope_le_deriv self_mem_Ici hc.le hc hdiff

private theorem quotient_mono_of_convexOn {E_fun : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    E_fun a / a ≤ E_fun b / b := by
  have hb := ha.trans_le hab
  simpa [hE0] using hconv.secant_mono self_mem_Ici ha.le hb.le ha.ne' hb.ne' hab

private theorem exists_lebesgue_point_in_ball (m : Measure E) [m.IsAddHaarMeasure]
    {V : E → ℝ} (hV : LocallyIntegrable V m) (z : E) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Metric.ball z r,
      Tendsto (fun s ↦ ⨍ y in closedBall x s, V y ∂m) (𝓝[>] 0) (𝓝 (V x)) := by
  let Leb : Set E := {x | Tendsto (fun s ↦ ⨍ y in closedBall x s, V y ∂m) (𝓝[>] 0) (𝓝 (V x))}
  have hLeb : ∀ᵐ x ∂m, x ∈ Leb := by
    filter_upwards [VitaliFamily.ae_tendsto_average (Besicovitch.vitaliFamily m) hV] with x hx
    exact hx.comp (Besicovitch.tendsto_filterAt m x)
  have hne : (Metric.ball z r ∩ Leb).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball z r ⊆ Lebᶜ := fun x hx hL ↦ by
      have : x ∈ Metric.ball z r ∩ Leb := ⟨hx, hL⟩
      rw [hemp] at this
      exact this
    have h0 : m (Metric.ball z r) = 0 := measure_mono_null hsub (ae_iff.mp hLeb)
    exact (measure_ball_pos m z hr).ne' h0
  obtain ⟨x, hxB, hxL⟩ := hne
  exact ⟨x, hxB, hxL⟩

/-- `[on actual measures]` **Theorem 4.1(1) — Weak `SHK` `λ`-convexity forces `slopeInf E < ⊤` and `essSup V < ∞`.**
Let `E` be a finite-dimensional real inner product space of dimension `≥ 1` with Haar measure `m`,
`V : E → ℝ` locally integrable, and `E_fun : ℝ → ℝ` finite, convex on `[0, ∞)`, `E_fun 0 = 0`, and
differentiable on `(0, ∞)`. If `Φ : SHKMeasure E → EReal` agrees with `∫ E_fun(ρ) dm + ∫ V dν` on
bounded compactly supported probability densities and is weakly geodesically `λ`-convex on
`(SHKMeasure E, SHK)` for some `lam : ℝ`, then `slopeInf E_fun < ⊤` AND `V` is essentially bounded
above (`∃ M_V : ℝ, ∀ᵐ x ∂m, V x ≤ M_V`). -/
theorem shk_weakConvex_implies_slopeInf_lt_top_and_ae_bddAbove (m : Measure E) [m.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E)
    {V : E → ℝ} (hV : LocallyIntegrable V m)
    {E_fun : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    (hEdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ E_fun c)
    {Φ : SHKMeasure E → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential m E_fun V Φ)
    {lam : ℝ} (hw : WeaklyGeodesicallyConvex Φ lam) :
    slopeInf E_fun < ⊤ ∧ ∃ M_V : ℝ, ∀ᵐ x ∂m, V x ≤ M_V := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  let ω : ℝ := (m (Metric.ball (0 : E) 1)).toReal
  have hω : 0 < ω := addHaar_unitBall_pos m
  have hEcont : ContinuousAt E_fun (1 / 4) :=
    ((hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi).continuousAt
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hnt : Nontrivial E := Module.finrank_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hdist_smul (a b : ℝ) : dist (a • e) (b • e) = |a - b| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs]
  obtain ⟨x₂, hx₂B, hLeb₂⟩ := exists_lebesgue_point_in_ball m hV (0 : E) zero_lt_one
  obtain ⟨x₃, hx₃B, hLeb₃⟩ := exists_lebesgue_point_in_ball m hV ((6 : ℝ) • e) zero_lt_one
  obtain ⟨x₂', hx₂'B, hLeb₂'⟩ := exists_lebesgue_point_in_ball m hV ((18 : ℝ) • e) zero_lt_one
  obtain ⟨x₃', hx₃'B, hLeb₃'⟩ := exists_lebesgue_point_in_ball m hV ((24 : ℝ) • e) zero_lt_one
  have hdist_balls {a b : ℝ} {p q : E} (hp : p ∈ Metric.ball (a • e) 1)
      (hq : q ∈ Metric.ball (b • e) 1) : |a - b| - 2 < dist p q := by
    have h1 : dist p (a • e) < 1 := mem_ball.mp hp
    have h2 : dist q (b • e) < 1 := mem_ball.mp hq
    have htri := dist_triangle4 (a • e) p q (b • e)
    rw [dist_comm (a • e) p, hdist_smul] at htri
    linarith
  have hx₂B' : x₂ ∈ Metric.ball ((0 : ℝ) • e) 1 := by simpa using hx₂B
  have h23 : Real.pi < dist x₂ x₃ := by
    have h := hdist_balls hx₂B' hx₃B
    norm_num at h
    linarith [Real.pi_lt_four]
  have h23' : Real.pi < dist x₂' x₃' := by
    have h := hdist_balls hx₂'B hx₃'B
    norm_num at h
    linarith [Real.pi_lt_four]
  have hsep_pair12 : Real.pi < dist x₂' x₂ ∧ Real.pi < dist x₂' x₃ := by
    constructor
    · have h := hdist_balls hx₂'B hx₂B'
      norm_num at h
      linarith [Real.pi_lt_four]
    · have h := hdist_balls hx₂'B hx₃B
      norm_num at h
      linarith [Real.pi_lt_four]
  -- Part A: `slopeInf E_fun < ⊤` (using `x₁ = x₂'` against `x₂, x₃`)
  have hslopeInf : slopeInf E_fun < ⊤ := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, V x₂' - 1 < ⨍ y in closedBall x₂' r, V y ∂m :=
      hLeb₂'.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let r_cut : ℝ := min (δ / 2) (Real.pi / 8)
    have hr_cut_pos : 0 < r_cut := lt_min (by positivity) (by positivity)
    let c_cut : ℝ := (r_cut ^ d * ω)⁻¹
    have hc_cut_pos : 0 < c_cut := by positivity
    let B₁ : ℝ := (V x₂ + V x₃) / 2 - (V x₂' - 1) - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4))
    have hle_B1 : ∀ c : ℝ, c_cut ≤ c → E_fun c / c ≤ B₁ := by
      intro c hc_ge
      have hc_pos : 0 < c := hc_cut_pos.trans_le hc_ge
      let r : ℝ := ((c * ω)⁻¹) ^ (1 / (d : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
      have hr_pow : r ^ d * ω = c⁻¹ := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hd_pos.ne', Real.rpow_one, mul_inv, mul_assoc,
          inv_mul_cancel₀ hω.ne', mul_one]
      have hr_le_cut : r ≤ r_cut := by
        have h1 : r ^ d ≤ r_cut ^ d := by
          have : r ^ d * ω ≤ r_cut ^ d * ω := by
            rw [hr_pow]
            have hinv : c⁻¹ ≤ c_cut⁻¹ := (inv_le_inv₀ hc_pos hc_cut_pos).mpr hc_ge
            simpa only [c_cut, inv_inv] using hinv
          exact le_of_mul_le_mul_right this hω
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge h1 (pow_lt_pow_left₀ hgt hr_cut_pos.le (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)))
      have hr_lt_pi : r < Real.pi / 4 := by
        have := min_le_right (δ / 2) (Real.pi / 8)
        linarith [Real.pi_pos]
      have hr_lt_δ : r < δ := by
        have := min_le_left (δ / 2) (Real.pi / 8)
        linarith
      have havg_gt : V x₂' - 1 < ⨍ y in closedBall x₂' r, V y ∂m :=
        hδ_prop ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_δ, hr_pos⟩
      have hm_inv : ((m (closedBall x₂' r)).toReal)⁻¹ = c := by
        rw [addHaar_closedBall_toReal_eq m x₂' hr_pos.le, hr_pow, inv_inv]
      have hbound := shk_weakConvex_three_ball_bound m hd hV hE0 hEcont hr_pos hr_lt_pi
        (hm_inv ▸ (hEdiff c hc_pos).hasDerivAt) hLeb₂ hLeb₃ h23 hsep_pair12.1 hsep_pair12.2
        hagrees hw
      rw [hm_inv] at hbound
      have hqd := quotient_le_deriv_of_convexOn hconv hE0 hc_pos (hEdiff c hc_pos)
      dsimp only [B₁]
      linarith
    have hall : ∀ c : ℝ, 0 < c → E_fun c ≤ B₁ * c := by
      intro c hc
      rw [← div_le_iff₀ hc]
      rcases le_total c_cut c with hge | hle
      · exact hle_B1 c hge
      · exact (quotient_mono_of_convexOn hconv hE0 hc hle).trans (hle_B1 c_cut le_rfl)
    exact (slopeInf_le_coe_iff.mpr hall).trans_lt (EReal.coe_lt_top B₁)
  -- Part B: `∃ M_V, ∀ᵐ x ∂m, V x ≤ M_V` (covering all Lebesgue points via `{x₂, x₃}` and `{x₂', x₃'}`)
  have hLeb_bound : ∀ {p q : E},
      Tendsto (fun r ↦ ⨍ y in closedBall p r, V y ∂m) (𝓝[>] 0) (𝓝 (V p)) →
      Tendsto (fun r ↦ ⨍ y in closedBall q r, V y ∂m) (𝓝[>] 0) (𝓝 (V q)) →
      Real.pi < dist p q →
      ∀ x : E, Tendsto (fun r ↦ ⨍ y in closedBall x r, V y ∂m) (𝓝[>] 0) (𝓝 (V x)) →
        Real.pi < dist x p → Real.pi < dist x q →
        V x ≤ (V p + V q) / 2 - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4)) - E_fun 1 := by
    intro p q hLp hLq hpq x hLx hxp hxq
    apply le_of_tendsto hLx
    let r₁ : ℝ := min (Real.pi / 8) ((ω⁻¹) ^ (1 / (d : ℝ)))
    have hr₁ : 0 < r₁ := lt_min (by positivity) (Real.rpow_pos_of_pos (inv_pos.mpr hω) _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr₁)] with r hr0 hrr₁
    have hr_pos : 0 < r := hr0
    have hr_lt_pi : r < Real.pi / 4 := by
      have : r < r₁ := hrr₁
      have := min_le_left (Real.pi / 8) ((ω⁻¹) ^ (1 / (d : ℝ)))
      linarith [Real.pi_pos]
    let c₀ : ℝ := ((m (closedBall x r)).toReal)⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr
      (ENNReal.toReal_pos (measure_closedBall_pos m x hr_pos).ne'
        (isCompact_closedBall (x := x) (r := r)).measure_lt_top.ne)
    have hc₀_ge1 : 1 ≤ c₀ := by
      dsimp only [c₀]
      rw [addHaar_closedBall_toReal_eq m x hr_pos.le, one_le_inv₀ (by positivity)]
      have hr_le : r ≤ (ω⁻¹) ^ (1 / (d : ℝ)) :=
        (le_of_lt (show r < r₁ from hrr₁)).trans (min_le_right _ _)
      have hpow : r ^ d ≤ ω⁻¹ := by
        calc
          r ^ d ≤ ((ω⁻¹) ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hr_pos.le hr_le d
          _ = ω⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hω.le),
                one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have := mul_le_mul_of_nonneg_right hpow hω.le
      rwa [inv_mul_cancel₀ hω.ne'] at this
    have hbound := shk_weakConvex_three_ball_bound m hd hV hE0 hEcont hr_pos hr_lt_pi
      (hEdiff c₀ hc₀_pos).hasDerivAt hLp hLq hpq hxp hxq hagrees hw
    have hE1_le : E_fun 1 ≤ deriv E_fun c₀ := by
      have h1 := quotient_mono_of_convexOn hconv hE0 zero_lt_one hc₀_ge1
      rw [div_one] at h1
      exact h1.trans (quotient_le_deriv_of_convexOn hconv hE0 hc₀_pos (hEdiff c₀ hc₀_pos))
    linarith
  let C₁ : ℝ := (V x₂ + V x₃) / 2 - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4)) - E_fun 1
  let C₂ : ℝ := (V x₂' + V x₃') / 2 - lam / 2 + 2 * (E_fun 1 - 2 * E_fun (1 / 4)) - E_fun 1
  refine ⟨hslopeInf, max C₁ C₂, ?_⟩
  filter_upwards [VitaliFamily.ae_tendsto_average (Besicovitch.vitaliFamily m) hV] with x hx
  have hLx : Tendsto (fun r ↦ ⨍ y in closedBall x r, V y ∂m) (𝓝[>] 0) (𝓝 (V x)) :=
    hx.comp (Besicovitch.tendsto_filterAt m x)
  by_cases hfar1 : Real.pi < dist x x₂ ∧ Real.pi < dist x x₃
  · exact (hLeb_bound hLeb₂ hLeb₃ h23 x hLx hfar1.1 hfar1.2).trans (le_max_left _ _)
  · have hfar2 : Real.pi < dist x x₂' ∧ Real.pi < dist x x₃' := by
      have hclose1 : dist x x₂ ≤ Real.pi ∨ dist x x₃ ≤ Real.pi := by
        by_contra h
        push Not at h
        exact hfar1 h
      have h22' : 2 * Real.pi < dist x₂ x₂' := by
        have h := hdist_balls hx₂B' hx₂'B; norm_num at h; linarith [Real.pi_lt_four]
      have h23'' : 2 * Real.pi < dist x₂ x₃' := by
        have h := hdist_balls hx₂B' hx₃'B; norm_num at h; linarith [Real.pi_lt_four]
      have h32' : 2 * Real.pi < dist x₃ x₂' := by
        have h := hdist_balls hx₃B hx₂'B; norm_num at h; linarith [Real.pi_lt_four]
      have h33' : 2 * Real.pi < dist x₃ x₃' := by
        have h := hdist_balls hx₃B hx₃'B; norm_num at h; linarith [Real.pi_lt_four]
      rcases hclose1 with h | h
      · constructor
        · linarith [dist_triangle x₂ x x₂', dist_comm x₂ x]
        · linarith [dist_triangle x₂ x x₃', dist_comm x₂ x]
      · constructor
        · linarith [dist_triangle x₃ x x₂', dist_comm x₃ x]
        · linarith [dist_triangle x₃ x x₃', dist_comm x₃ x]
    exact (hLeb_bound hLeb₂' hLeb₃' h23' x hLx hfar2.1 hfar2.2).trans (le_max_right _ _)

/-- `[on actual measures]` **Theorem 4.1(1) contrapositive: no essentially unbounded-above locally
integrable potential `V` gives weak geodesic `λ`-convexity on `(SHKMeasure E, SHK)` for any `λ ∈ ℝ`.** -/
theorem shk_unbounded_above_potential_not_weaklyConvex (m : Measure E) [m.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E)
    {V : E → ℝ} (hV : LocallyIntegrable V m)
    (hunb : ¬ ∃ M_V : ℝ, ∀ᵐ x ∂m, V x ≤ M_V)
    {E_fun : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    (hEdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ E_fun c)
    {Φ : SHKMeasure E → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential m E_fun V Φ)
    (lam : ℝ) :
    ¬ WeaklyGeodesicallyConvex Φ lam := fun hw ↦
  hunb (shk_weakConvex_implies_slopeInf_lt_top_and_ae_bddAbove m hd hV hconv hE0 hEdiff hagrees hw).2

end Theorem41Part1

/-! ## Part 4: Complete `SHK` Dichotomy for `liminf_{c↓0} E(c)/c = -∞` (Theorem 4.1(2)) -/

section Theorem41Part2

private theorem uniformSubsetMeasure_eq_withDensity_univ {d : ℕ} {r c : ℝ} :
    uniformSubsetMeasure (Set.univ ∩ closedCube d r) c =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((closedCube d r).indicator (fun _ ↦ c) x)) := by
  have hind : (fun x ↦ ENNReal.ofReal ((closedCube d r).indicator (fun _ ↦ c) x)) =
      (closedCube d r).indicator (fun _ ↦ ENNReal.ofReal c) := by
    funext x
    by_cases hx : x ∈ closedCube d r <;> simp [hx]
  simpa only [Set.univ_inter, Measure.restrict_univ, hind] using
    uniformSubsetMeasure_eq_withDensity (measurableSet_closedCube d r) (subset_univ _) c

/-- `[on actual measures]` **Theorem 4.1(2), bounded-above branch: essentially bounded-above `V`
admits no `EVI_λ` solution on `SHKMeasure (EuclideanSpace ℝ (Fin d))` when `liminf_{c↓0} E(c)/c = -∞`.** -/
theorem shk_bounded_above_potential_no_evi {d : ℕ} (hd : 1 ≤ d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : LocallyIntegrable V volume)
    (hbdd : ∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V)
    {E_fun : ℝ → ℝ} (hE0 : E_fun 0 = 0)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E_fun c / c < B)
    {Φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential volume E_fun V Φ)
    {W : Set (SHKMeasure (EuclideanSpace ℝ (Fin d)))}
    (hW : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
        (hv : volume (Set.univ ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSHK hc hv ∈ W)
    (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))) :
    ¬ IsEVISolutionOn Φ lam W u := by
  obtain ⟨M_V, hMV⟩ := hbdd
  have hvol_univ : (volume : Measure (EuclideanSpace ℝ (Fin d))) Set.univ = ⊤ := by
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    exact measure_univ_of_isAddLeftInvariant volume
  refine no_evi_of_unbounded_below_on_balls fun ν ↦ ?_
  refine ⟨Real.pi / 2, by positivity, fun B ↦ ?_⟩
  obtain ⟨c, hc, hEc⟩ := hliminf (B - M_V)
  obtain ⟨r, hr, hv⟩ := exists_bounded_borel_subset_of_volume hd MeasurableSet.univ hvol_univ
    (inv_pos.mpr hc)
  let νc := uniformSubsetSHK hc hv
  have hdist : dist ν νc ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two ν νc
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := (closedCube d r).indicator (fun _ ↦ c)
  have hρ_meas : Measurable ρ := measurable_const.indicator (measurableSet_closedCube d r)
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ indicator_nonneg (fun _ _ ↦ hc.le) x
  have hρ_bdd : ∃ K : ℝ, ∀ x, ρ x ≤ K := ⟨c, fun x ↦ by
    dsimp only [ρ]; by_cases hx : x ∈ closedCube d r <;> simp [hx, hc.le]⟩
  have hρ_off : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d * r) → ρ x = 0 :=
    fun x hx ↦ indicator_of_notMem (fun h ↦ hx (closedCube_subset_closedBall d hr.le h)) _
  have hν_wd : (νc.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) :=
    uniformSubsetMeasure_eq_withDensity_univ
  have hΦ_eq := hagrees νc ρ (Real.sqrt d * r) hρ_meas hρ_nn hρ_bdd hρ_off hν_wd
  have hE_int : ∫ x, E_fun (ρ x) ∂volume = E_fun c / c := by
    have hfun : (fun x ↦ E_fun (ρ x)) = (closedCube d r).indicator (fun _ ↦ E_fun c) := by
      funext x
      dsimp only [ρ]
      by_cases hx : x ∈ closedCube d r <;> simp [hx, hE0]
    rw [hfun, integral_indicator_const _ (measurableSet_closedCube d r), smul_eq_mul]
    have hv' : volume (closedCube d r) = ENNReal.ofReal c⁻¹ := by simpa using hv
    change (volume (closedCube d r)).toReal * E_fun c = E_fun c / c
    rw [hv', ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), div_eq_mul_inv, mul_comm]
  have hV_le : ∫ x, V x ∂(νc.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) ≤ M_V := by
    obtain ⟨hV_int, _⟩ :=
      integrable_potential_of_bounded_compact_density volume hV hρ_meas hρ_nn hρ_bdd hρ_off hν_wd
    have hMV_ae : ∀ᵐ x ∂(νc.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))), V x ≤ M_V :=
      (hν_wd ▸ withDensity_absolutelyContinuous _ _) hMV
    have hmono := integral_mono_ae hV_int (integrable_const M_V) hMV_ae
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  refine ⟨νc, hW r c hr hc hv, hdist, ?_⟩
  rw [hΦ_eq, EReal.toReal_coe, hE_int]
  linarith

/-- `[on actual measures]` **Theorem 4.1(2) — Complete `SHK` dichotomy for `liminf_{c↓0} E(c)/c = -∞`.**
For every `d ≥ 1`, every locally integrable `V : EuclideanSpace ℝ (Fin d) → ℝ`, every finite convex
`E_fun : ℝ → ℝ` on `[0, ∞)` with `E_fun 0 = 0`, differentiable on `(0, ∞)`, and
`∀ B, ∃ c > 0, E_fun c / c < B`, and every `Φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal`
agreeing with `∫ E_fun(ρ) dx + ∫ V dν` on bounded compactly supported probability densities:
- either `V` is essentially unbounded above and `Φ` is NOT `WeaklyGeodesicallyConvex` for any `λ ∈ ℝ`;
- or `V` is essentially bounded above and `Φ` admits NO `IsEVISolutionOn Φ lam W u` for any `λ ∈ ℝ`
  and any observer set `W` containing the uniform cube probabilities. -/
theorem shk_confining_potential_dichotomy {d : ℕ} (hd : 1 ≤ d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : LocallyIntegrable V volume)
    {E_fun : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    (hEdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ E_fun c)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E_fun c / c < B)
    {Φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential volume E_fun V Φ) :
    ((¬ ∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧ ∀ lam : ℝ, ¬ WeaklyGeodesicallyConvex Φ lam) ∨
    ((∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧
      ∀ (W : Set (SHKMeasure (EuclideanSpace ℝ (Fin d)))),
        (∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
            (hv : volume (Set.univ ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
          uniformSubsetSHK hc hv ∈ W) →
        ∀ (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))),
          ¬ IsEVISolutionOn Φ lam W u) := by
  by_cases hbdd : ∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V
  · right
    exact ⟨hbdd, fun W hW lam u ↦
      shk_bounded_above_potential_no_evi hd hV hbdd hE0 hliminf hagrees hW lam u⟩
  · left
    have hfin : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      simpa [finrank_euclideanSpace_fin] using hd
    exact ⟨hbdd, fun lam ↦
      shk_unbounded_above_potential_not_weaklyConvex volume hfin hV hbdd hconv hE0 hEdiff
        hagrees lam⟩

/-- Theorem 4.1(2) for the finite-energy observer domain. Local agreement places
each uniform test probability in this domain. -/
theorem shk_confining_potential_dichotomy_on_dom {d : ℕ} (hd : 1 ≤ d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : LocallyIntegrable V volume)
    {E_fun : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) E_fun) (hE0 : E_fun 0 = 0)
    (hEdiff : ∀ c : ℝ, 0 < c → DifferentiableAt ℝ E_fun c)
    (hliminf : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ E_fun c / c < B)
    {Φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal}
    (hagrees : AgreesOnBoundedCompactProbabilitiesWithPotential volume E_fun V Φ) :
    ((¬ ∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧ ∀ lam : ℝ, ¬ WeaklyGeodesicallyConvex Φ lam) ∨
    ((∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧
      ∀ (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))),
        ¬ IsEVISolutionOn Φ lam (dom Φ) u) := by
  have hdom_mem : ∀ (r c : ℝ) (_hr : 0 < r) (hc : 0 < c)
      (hv : volume (Set.univ ∩ closedCube d r) = ENNReal.ofReal c⁻¹),
      uniformSubsetSHK hc hv ∈ dom Φ := by
    intro r c hr hc hv
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := (closedCube d r).indicator (fun _ ↦ c)
    have hΦ_eq := hagrees (uniformSubsetSHK hc hv) ρ (Real.sqrt d * r)
      (measurable_const.indicator (measurableSet_closedCube d r))
      (fun x ↦ indicator_nonneg (fun _ _ ↦ hc.le) x)
      ⟨c, fun x ↦ by dsimp only [ρ]; by_cases hx : x ∈ closedCube d r <;> simp [hx, hc.le]⟩
      (fun x hx ↦ indicator_of_notMem (fun h ↦ hx (closedCube_subset_closedBall d hr.le h)) _)
      uniformSubsetMeasure_eq_withDensity_univ
    exact mem_dom.mpr (hΦ_eq ▸ EReal.coe_lt_top _)
  rcases shk_confining_potential_dichotomy hd hV hconv hE0 hEdiff hliminf hagrees with
    h1 | ⟨hbdd, hno⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hbdd, hno (dom Φ) hdom_mem⟩

/-- `[on actual measures]` **Theorem 4.1(2) unconditional specialization to `confinedNegPowerEnergy` (`E(c) = -c^q`, `0 < q < 1`) with observer set `dom Φ`.**
Every uniform cube probability automatically lies in `dom Φ` whenever `V` is locally integrable, so
for EVERY `d ≥ 1`, `0 < q < 1`, and `LocallyIntegrable V volume`, either `V` is essentially unbounded
above (killing `WeaklyGeodesicallyConvex Φ lam` for every `λ ∈ ℝ`), or `V` is essentially bounded
above (killing `IsEVISolutionOn Φ lam (dom Φ) u` for every `λ ∈ ℝ` and every curve `u`). -/
theorem shk_confinedNegPower_dichotomy {d : ℕ} (hd : 1 ≤ d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : LocallyIntegrable V volume) :
    let Φ : SHKMeasure (EuclideanSpace ℝ (Fin d)) → EReal := fun ν ↦
      confinedNegPowerEnergy volume q V ν.toHKMeasure
    ((¬ ∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧ ∀ lam : ℝ, ¬ WeaklyGeodesicallyConvex Φ lam) ∨
    ((∃ M_V : ℝ, ∀ᵐ x ∂volume, V x ≤ M_V) ∧
      ∀ (lam : ℝ) (u : ℝ → SHKMeasure (EuclideanSpace ℝ (Fin d))),
        ¬ IsEVISolutionOn Φ lam (dom Φ) u) := by
  intro Φ
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  exact shk_confining_potential_dichotomy_on_dom hd hV hE.convexOn hE.map_zero
    (fun _c hc ↦ ((Real.hasDerivAt_rpow_const (Or.inl hc.ne')).neg).differentiableAt)
    (negPow_quotient_unbounded_below hq1)
    (agreesOnBoundedCompactProbabilitiesWithPotential_confinedNegPower volume hq0 hV)

end Theorem41Part2

end EVIPaper.E6
