module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Inst.Sec5.ConfinedEnergyTopology
public import EVIPaper.Inst.Sec5.ConfinedSubdomain
public import EVIPaper.Inst.Sec6.ConfinedResolvent
public import EVIPaper.Sec5.FiniteEnergyError
public import EVIPaper.Sec6.Exhaustion
public import EVIPaper.Sec7.SHKMeasureExhaustion
public import EVIPaper.Sec6.HKMeasureExhaustion
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Found.E.HKGeodesicExistence
import Mathlib.Tactic

/-!
# Exterior weights, restriction of confined energy, and mass along restricted HK flows

Polynomial lower growth of the potential gives an integrable exterior weight
with an explicit decay exponent. Spatial restriction controls the confined
energy even at infinite negative slope at zero. The restricted EVI with the
zero observer gives a radius-independent Gronwall estimate. Normalizing a
restricted probability controls its confined energy by the discarded mass and
the exterior integral of the potential weight.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec6
open scoped ENNReal NNReal

/-! ## Part 1: Polynomial Confinement and Exterior Tail Weight Decay (`[pointwise]`) -/

section PolynomialTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `[pointwise]` **Confinement from polynomial lower growth.**
If `a₀ * ‖x‖ ^ p - B₀ ≤ V x` with `a₀ > 0` and `p > 0`, then `Tendsto V (cocompact E) atTop`. -/
theorem tendsto_cocompact_of_power_growth {a₀ B₀ p : ℝ} {V : E → ℝ}
    (ha₀ : 0 < a₀) (hp : 0 < p) (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) :
    Tendsto V (cocompact E) atTop := by
  rw [tendsto_atTop]
  intro A
  let R : ℝ := max 1 ((max (A + B₀) 0 / a₀) ^ (1 / p))
  change {x : E | A ≤ V x} ∈ cocompact E
  rw [Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall (0 : E) R, fun x hx ↦ ?_⟩
  have hgt : R < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hbase_nn : 0 ≤ max (A + B₀) 0 / a₀ := div_nonneg (le_max_right _ _) ha₀.le
  have hR_ge : (max (A + B₀) 0 / a₀) ^ (1 / p) ≤ ‖x‖ := (le_max_right _ _).trans hgt.le
  have hpow : max (A + B₀) 0 / a₀ ≤ ‖x‖ ^ p := by
    calc
      max (A + B₀) 0 / a₀ = ((max (A + B₀) 0 / a₀) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hR_ge hp.le
  have hmul : max (A + B₀) 0 ≤ a₀ * ‖x‖ ^ p := by
    have h1 := (div_le_iff₀ ha₀).mp hpow
    linarith
  have hAB : A + B₀ ≤ max (A + B₀) 0 := le_max_left _ _
  show A ≤ V x
  linarith [hgrow x]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `[pointwise]` **Explicit exterior growth radius `R_V ≥ 1` for a polynomially growing potential.**
For `a₀ > 0`, `p > 0`, `a₀ * ‖x‖ ^ p - B₀ ≤ V x`, and any shift `C0 : ℝ`, there exists `R_V ≥ 1`
such that for all `x : E` with `R_V ≤ ‖x‖`:
`1 ≤ V x`, `(a₀ / 2) * ‖x‖ ^ p ≤ V x`, and `(a₀ / 2) * ‖x‖ ^ p ≤ V x + C0`. -/
theorem exists_exterior_growth_radius {a₀ B₀ p C0 : ℝ} {V : E → ℝ}
    (ha₀ : 0 < a₀) (hp : 0 < p) (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) :
    ∃ R_V : ℝ, 1 ≤ R_V ∧ ∀ x : E, R_V ≤ ‖x‖ →
      1 ≤ V x ∧ (a₀ / 2) * ‖x‖ ^ p ≤ V x ∧ (a₀ / 2) * ‖x‖ ^ p ≤ V x + C0 := by
  let B₁ : ℝ := max (max B₀ (B₀ - C0)) 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  let R_V : ℝ := max 1 (max ((2 * B₁ / a₀) ^ (1 / p)) ((2 / a₀) ^ (1 / p)))
  refine ⟨R_V, le_max_left _ _, fun x hx ↦ ?_⟩
  have h1 : (2 * B₁ / a₀) ^ (1 / p) ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have h2 : (2 / a₀) ^ (1 / p) ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hpow1 : 2 * B₁ / a₀ ≤ ‖x‖ ^ p := by
    have hb : 0 ≤ 2 * B₁ / a₀ := by positivity
    calc
      2 * B₁ / a₀ = ((2 * B₁ / a₀) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hb, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hb _) h1 hp.le
  have hpow2 : 2 / a₀ ≤ ‖x‖ ^ p := by
    have hb : 0 ≤ 2 / a₀ := by positivity
    calc
      2 / a₀ = ((2 / a₀) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hb, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hb _) h2 hp.le
  have hB₁_le : B₁ ≤ (a₀ / 2) * ‖x‖ ^ p := by
    have := (div_le_iff₀ ha₀).mp hpow1
    linarith
  have h1_le : 1 ≤ (a₀ / 2) * ‖x‖ ^ p := by
    have := (div_le_iff₀ ha₀).mp hpow2
    linarith
  have hB₀_le : B₀ ≤ B₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hBC_le : B₀ - C0 ≤ B₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hgx := hgrow x
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `[pointwise]` **Explicit dyadic-annulus exterior tail decay for `(max (V x) 1)^{-q/(1-q)}`.**
On a finite-dimensional real normed space `E` with Haar measure `m`, if `0 < q < 1`, `a₀ > 0`,
`p > (finrank ℝ E) * (1 - q) / q`, `V` is `m`-a.e. strongly measurable, and
`∀ x, a₀ * ‖x‖ ^ p - B₀ ≤ V x`, then `(max (V x) 1) ^ (-(q / (1 - q)))` is globally `m`-integrable
and there exist `C_tail ≥ 0` and `R_tail ≥ 1` such that for EVERY `R ≥ R_tail`:
`∫ x in (Metric.closedBall 0 R)ᶜ, (max (V x) 1) ^ (-(q / (1 - q))) ∂m ≤ C_tail * R ^ (-(p * (q / (1 - q)) - finrank ℝ E))`. -/
theorem setIntegral_exterior_power_weight_le (m : Measure E) [m.IsAddHaarMeasure]
    {q a₀ B₀ p : ℝ} {V : E → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha₀ : 0 < a₀)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hV_meas : AEStronglyMeasurable V m)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x) :
    Integrable (fun x : E ↦ (max (V x) 1) ^ (-(q / (1 - q)))) m ∧
      ∃ C_tail R_tail : ℝ, 0 ≤ C_tail ∧ 1 ≤ R_tail ∧
        (∀ x : E, R_tail ≤ ‖x‖ → 1 ≤ V x ∧ (a₀ / 2) * ‖x‖ ^ p ≤ V x) ∧
        ∀ R : ℝ, R_tail ≤ R →
          ∫ x in (Metric.closedBall (0 : E) R)ᶜ, (max (V x) 1) ^ (-(q / (1 - q))) ∂m ≤
            C_tail * R ^ (-(p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))) := by
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := q / (1 - q)
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hr_pos : 0 < r := div_pos hq0 h1q
  have hp_pos : 0 < p := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) * (1 - q) / q := by positivity
    exact hnn.trans_lt hp
  have hdr : (d : ℝ) < p * r := by
    dsimp only [r, d]
    have h1 : (Module.finrank ℝ E : ℝ) * (1 - q) < p * q := (div_lt_iff₀ hq0).mp hp
    rw [mul_div_assoc', lt_div_iff₀ h1q]
    linarith
  let f : E → ℝ := fun x ↦ (max (V x) 1) ^ (-r)
  have hmax_meas : AEStronglyMeasurable (fun x : E ↦ max (V x) 1) m :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hV_meas
  have hf_int : Integrable f m :=
    integrable_power_weight_of_growth m hq0 hq1 zero_lt_one ha₀ hp hmax_meas
      (fun x ↦ le_max_right _ _) (fun x ↦ (hgrow x).trans (le_max_left _ _))
  obtain ⟨R_tail, hR_tail_ge1, hR_tail⟩ :=
    exists_exterior_growth_radius (C0 := 0) ha₀ hp_pos hgrow
  let ρ : ℝ := (2 : ℝ) ^ ((d : ℝ) - p * r)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos zero_lt_two _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hball_lt : m (Metric.ball (0 : E) 1) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top
  let C_tail : ℝ := (a₀ / 2) ^ (-r) * (2 : ℝ) ^ d * (m (Metric.ball (0 : E) 1)).toReal / (1 - ρ)
  have hC_nn : 0 ≤ C_tail := by
    dsimp only [C_tail]
    have h1 : 0 ≤ (a₀ / 2) ^ (-r) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (m (Metric.ball (0 : E) 1)).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨hf_int, C_tail, R_tail, hC_nn, hR_tail_ge1, fun x hx ↦ ⟨(hR_tail x hx).1, (hR_tail x hx).2.1⟩, ?_⟩
  intro R hR
  have hR_pos : 0 < R := zero_lt_one.trans_le (hR_tail_ge1.trans hR)
  let A : ℕ → Set E := fun k ↦ {x : E | R * (2 : ℝ) ^ k ≤ ‖x‖ ∧ ‖x‖ < R * (2 : ℝ) ^ (k + 1)}
  have hcov : (Metric.closedBall (0 : E) R)ᶜ ⊆ ⋃ k : ℕ, A k := by
    intro x hx
    have hgt : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hex : ∃ n : ℕ, ‖x‖ < R * (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / R)
      refine ⟨n, ?_⟩
      have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
        have hlt : n < 2 ^ n := Nat.lt_two_pow_self
        have hle : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
        exact_mod_cast hlt.trans_le hle
      have hlt2 : ‖x‖ / R < (2 : ℝ) ^ (n + 1) := hn.trans hpow
      rw [mul_comm]
      exact (div_lt_iff₀ hR_pos).mp hlt2
    classical
    let k : ℕ := Nat.find hex
    have hk_hi : ‖x‖ < R * (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_lo : R * (2 : ℝ) ^ k ≤ ‖x‖ := by
      cases hk : k with
      | zero =>
        simp only [pow_zero, mul_one]
        exact hgt.le
      | succ k' =>
        have hnot : ¬ ‖x‖ < R * (2 : ℝ) ^ (k' + 1) := Nat.find_min hex (by omega)
        exact not_lt.mp hnot
    exact mem_iUnion.mpr ⟨k, hk_lo, hk_hi⟩
  let C_ann : ℝ := (a₀ / 2) ^ (-r) * (2 : ℝ) ^ d * R ^ (-(p * r - (d : ℝ)))
  have hC_ann_nn : 0 ≤ C_ann := by
    dsimp only [C_ann]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
      (Real.rpow_nonneg hR_pos.le _)
  have hA_bound : ∀ k : ℕ,
      (∫⁻ x in A k, ENNReal.ofReal (f x) ∂m) ≤
        (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) * (ENNReal.ofReal ρ) ^ k := by
    intro k
    have hrad_pos : 0 < R * (2 : ℝ) ^ (k + 1) := by positivity
    have hrad_k_pos : 0 < R * (2 : ℝ) ^ k := by positivity
    have hR_le_k : R ≤ R * (2 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
      nlinarith
    have hA_sub : A k ⊆ Metric.closedBall (0 : E) (R * (2 : ℝ) ^ (k + 1)) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.2.le
    have hval : ∀ x ∈ A k,
        f x ≤ ((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k := by
      intro x hx
      have hR_x : R_tail ≤ ‖x‖ := hR.trans (hR_le_k.trans hx.1)
      have hWx : (a₀ / 2) * (R * (2 : ℝ) ^ k) ^ p ≤ max (V x) 1 := by
        calc
          (a₀ / 2) * (R * (2 : ℝ) ^ k) ^ p
              ≤ (a₀ / 2) * ‖x‖ ^ p :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hrad_k_pos.le hx.1 hp_pos.le) (by positivity)
          _ ≤ V x := (hR_tail x hR_x).2.1
          _ ≤ max (V x) 1 := le_max_left _ _
      have hbase_pos : 0 < (a₀ / 2) * (R * (2 : ℝ) ^ k) ^ p := by positivity
      calc
        f x ≤ ((a₀ / 2) * (R * (2 : ℝ) ^ k) ^ p) ^ (-r) :=
              Real.rpow_le_rpow_of_nonpos hbase_pos hWx (neg_nonpos.mpr hr_pos.le)
        _ = (((a₀ / 2) * R ^ p) * ((2 : ℝ) ^ k) ^ p) ^ (-r) := by
              rw [Real.mul_rpow hR_pos.le (by positivity), mul_assoc]
        _ = ((a₀ / 2) * R ^ p) ^ (-r) * (((2 : ℝ) ^ k) ^ p) ^ (-r) :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = ((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k := by
              congr 1
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
                ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(p * r))) k,
                ← Real.rpow_mul zero_le_two]
              congr 1
              ring
    have hm_Ak : m (A k) ≤
        ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1) := by
      calc
        m (A k) ≤ m (Metric.closedBall (0 : E) (R * (2 : ℝ) ^ (k + 1))) := measure_mono hA_sub
        _ = ENNReal.ofReal ((R * (2 : ℝ) ^ (k + 1)) ^ d) * m (Metric.ball (0 : E) 1) := by
              simpa [d] using Measure.addHaar_closedBall m (0 : E) hrad_pos.le
        _ = ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1) := by
              congr 2
              rw [pow_succ, show R * ((2 : ℝ) ^ k * 2) = (2 * R) * (2 : ℝ) ^ k by ring,
                mul_pow, ← pow_mul, ← pow_mul, mul_comm k d]
    have hcoeff_eq :
        (((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            ((2 * R) ^ d * ((2 : ℝ) ^ d) ^ k) =
          C_ann * ρ ^ k := by
      have hpow_mul : ((2 : ℝ) ^ (-(p * r))) ^ k * ((2 : ℝ) ^ d) ^ k = ρ ^ k := by
        dsimp only [ρ]
        rw [← mul_pow]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add zero_lt_two]
        congr 1
        ring
      have hR_factor : ((a₀ / 2) * R ^ p) ^ (-r) * (2 * R) ^ d = C_ann := by
        dsimp only [C_ann]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hR_pos.le _),
          ← Real.rpow_mul hR_pos.le, mul_pow, ← Real.rpow_natCast R d]
        have hR_comb : R ^ (p * (-r)) * R ^ (d : ℝ) = R ^ (-(p * r - (d : ℝ))) := by
          rw [← Real.rpow_add hR_pos]
          congr 1
          ring
        calc
          (a₀ / 2) ^ (-r) * R ^ (p * -r) * ((2 : ℝ) ^ d * R ^ (d : ℝ))
              = (a₀ / 2) ^ (-r) * (2 : ℝ) ^ d * (R ^ (p * -r) * R ^ (d : ℝ)) := by ring
          _ = (a₀ / 2) ^ (-r) * (2 : ℝ) ^ d * R ^ (-(p * r - (d : ℝ))) := by rw [hR_comb]
      calc
        (((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            ((2 * R) ^ d * ((2 : ℝ) ^ d) ^ k)
            = (((a₀ / 2) * R ^ p) ^ (-r) * (2 * R) ^ d) *
                (((2 : ℝ) ^ (-(p * r))) ^ k * ((2 : ℝ) ^ d) ^ k) := by ring
        _ = C_ann * ρ ^ k := by rw [hR_factor, hpow_mul]
    calc
      (∫⁻ x in A k, ENNReal.ofReal (f x) ∂m)
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) ∂m := by
            refine lintegral_mono_ae ?_
            have hAm : MeasurableSet (A k) :=
              (measurableSet_le measurable_const continuous_norm.measurable).inter
                (measurableSet_lt continuous_norm.measurable measurable_const)
            filter_upwards [ae_restrict_mem hAm] with x hx
            exact ENNReal.ofReal_le_ofReal (hval x hx)
      _ = ENNReal.ofReal (((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) * m (A k) := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (((a₀ / 2) * R ^ p) ^ (-r) * ((2 : ℝ) ^ (-(p * r))) ^ k) *
            (ENNReal.ofReal ((2 * R) ^ d * ((2 : ℝ) ^ d) ^ k) * m (Metric.ball (0 : E) 1)) := by
            gcongr
      _ = ENNReal.ofReal (C_ann * ρ ^ k) * m (Metric.ball (0 : E) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hcoeff_eq]
      _ = (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) * (ENNReal.ofReal ρ) ^ k := by
            rw [ENNReal.ofReal_mul hC_ann_nn, ENNReal.ofReal_pow hρ_pos.le]
            ring
  have hlint_le :
      (∫⁻ x in (Metric.closedBall (0 : E) R)ᶜ, ENNReal.ofReal (f x) ∂m) ≤
        ENNReal.ofReal (C_tail * R ^ (-(p * r - (d : ℝ)))) := by
    have hgeom : (∑' k : ℕ, (ENNReal.ofReal ρ) ^ k) = ENNReal.ofReal ((1 - ρ)⁻¹) := by
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 hρ_pos.le, ENNReal.ofReal_inv_of_pos h1ρ_pos]
    calc
      (∫⁻ x in (Metric.closedBall (0 : E) R)ᶜ, ENNReal.ofReal (f x) ∂m)
          ≤ ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (f x) ∂m := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) ∂m := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) * (ENNReal.ofReal ρ) ^ k :=
            ENNReal.tsum_le_tsum hA_bound
      _ = (ENNReal.ofReal C_ann * m (Metric.ball (0 : E) 1)) *
            ∑' k : ℕ, (ENNReal.ofReal ρ) ^ k := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal C_ann * ENNReal.ofReal (m (Metric.ball (0 : E) 1)).toReal *
            ENNReal.ofReal ((1 - ρ)⁻¹) := by
            rw [hgeom, ENNReal.ofReal_toReal hball_lt.ne]
      _ = ENNReal.ofReal (C_ann * (m (Metric.ball (0 : E) 1)).toReal * (1 - ρ)⁻¹) := by
            rw [← ENNReal.ofReal_mul hC_ann_nn,
              ← ENNReal.ofReal_mul (mul_nonneg hC_ann_nn ENNReal.toReal_nonneg)]
      _ = ENNReal.ofReal (C_tail * R ^ (-(p * r - (d : ℝ)))) := by
            congr 1
            dsimp only [C_ann, C_tail]
            rw [div_eq_mul_inv]
            ring
  have hf_nn : ∀ x : E, 0 ≤ f x := fun x ↦
    Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
    hf_int.aestronglyMeasurable.restrict]
  have hRHS_nn : 0 ≤ C_tail * R ^ (-(p * r - (d : ℝ))) :=
    mul_nonneg hC_nn (Real.rpow_nonneg hR_pos.le _)
  calc
    (∫⁻ x in (Metric.closedBall (0 : E) R)ᶜ, ENNReal.ofReal (f x) ∂m).toReal
        ≤ (ENNReal.ofReal (C_tail * R ^ (-(p * r - (d : ℝ))))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = C_tail * R ^ (-(p * r - (d : ℝ))) := ENNReal.toReal_ofReal hRHS_nn

end PolynomialTail

/-! ## Part 2: Spatial Truncation Energy Estimate and Dense Domain (`[on actual measures]`) -/

section TruncationEnergy

variable {X : Type*} [MeasurableSpace X]

/-- `[on actual measures]` **Density of a spatial restriction `⟨μ.restrict s⟩`.**
For any σ-finite reference `m`, measurable set `s ⊆ X`, and `μ : HKMeasure X`,
`measureDensity ⟨μ.toFiniteMeasure.restrict s⟩ m =ᵐ[m] s.indicator (measureDensity μ m)`. -/
theorem measureDensity_restrict_ae (m : Measure X) [SigmaFinite m] (μ : HKMeasure X)
    {s : Set X} (hs : MeasurableSet s) :
    measureDensity (⟨μ.toFiniteMeasure.restrict s⟩ : HKMeasure X) m =ᵐ[m]
      s.indicator (measureDensity μ m) := by
  exact EVIPaper.measureDensity_restrict_ae μ m hs

/-- `[on actual measures]` **Spatial truncation energy estimate for `confinedNegPowerEnergy` despite `e₀ = -∞`.**
For any σ-finite reference `m`, `0 < q < 1`, measurable set `s ⊆ X`, potential `V : X → ℝ` with
`0 < V x` on `sᶜ` and `V^{-(q/(1-q))} ∈ L¹(sᶜ, m)`: every `μ ∈ dom (confinedNegPowerEnergy m q V)`
satisfies `⟨μ.toFiniteMeasure.restrict s⟩ ∈ dom (confinedNegPowerEnergy m q V)` and
`confinedNegPowerEnergy m q V ⟨μ.toFiniteMeasure.restrict s⟩ ≤ confinedNegPowerEnergy m q V μ + ((1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m : ℝ)`. -/
theorem confinedNegPowerEnergy_restrict_le (m : Measure X) [SigmaFinite m]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {s : Set X} (hs : MeasurableSet s)
    (hV_pos_compl : ∀ x ∈ sᶜ, 0 < V x)
    (hW_compl_int : IntegrableOn (fun x ↦ V x ^ (-(q / (1 - q)))) sᶜ m)
    {μ : HKMeasure X} (hμ : μ ∈ dom (confinedNegPowerEnergy m q V)) :
    let μ_s : HKMeasure X := ⟨μ.toFiniteMeasure.restrict s⟩
    μ_s ∈ dom (confinedNegPowerEnergy m q V) ∧
      confinedNegPowerEnergy m q V μ_s ≤
        confinedNegPowerEnergy m q V μ +
          (((1 - q) * q ^ (q / (1 - q)) *
              ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m : ℝ) : EReal) := by
  intro μ_s
  let ν : Measure X := (μ.toFiniteMeasure : Measure X)
  let μ_c : HKMeasure X := ⟨μ.toFiniteMeasure.restrict sᶜ⟩
  obtain ⟨hV_int, hρ_int⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m hμ
  have hV_s_int : Integrable V (μ_s.toFiniteMeasure : Measure X) :=
    hV_int.mono_measure Measure.restrict_le_self
  have hV_c_int : Integrable V (μ_c.toFiniteMeasure : Measure X) :=
    hV_int.mono_measure Measure.restrict_le_self
  have hρ_s_ae :
      (fun x ↦ measureDensity μ_s m x ^ q) =ᵐ[m]
        s.indicator (fun x ↦ measureDensity μ m x ^ q) := by
    filter_upwards [measureDensity_restrict_ae m μ hs] with x hx
    rw [hx]
    by_cases hxs : x ∈ s
    · simp [Set.indicator_of_mem hxs]
    · simp [Set.indicator_of_notMem hxs, Real.zero_rpow hq0.ne']
  have hρ_s_int : Integrable (fun x ↦ measureDensity μ_s m x ^ q) m :=
    (hρ_int.indicator hs).congr hρ_s_ae.symm
  have hdom_s : μ_s ∈ dom (confinedNegPowerEnergy m q V) := by
    change confinedNegPowerEnergy m q V μ_s < ⊤
    rw [confinedNegPowerEnergy_of_dom m q V μ_s ⟨hV_s_int, hρ_s_int⟩]
    exact EReal.coe_lt_top _
  refine ⟨hdom_s, ?_⟩
  rw [confinedNegPowerEnergy_of_dom m q V μ_s ⟨hV_s_int, hρ_s_int⟩,
    confinedNegPowerEnergy_of_dom m q V μ ⟨hV_int, hρ_int⟩,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hV_split_s : (∫ x in s, V x ∂ν) + (∫ x in sᶜ, V x ∂ν) = ∫ x, V x ∂ν :=
    integral_add_compl hs hV_int
  have hρ_split_s :
      (∫ x in s, measureDensity μ m x ^ q ∂m) + (∫ x in sᶜ, measureDensity μ m x ^ q ∂m) =
        ∫ x, measureDensity μ m x ^ q ∂m :=
    integral_add_compl hs hρ_int
  have hρ_s_eq : ∫ x, measureDensity μ_s m x ^ q ∂m = ∫ x in s, measureDensity μ m x ^ q ∂m := by
    rw [integral_congr_ae hρ_s_ae, integral_indicator hs]
  have hV_s_eq : ∫ x, V x ∂(μ_s.toFiniteMeasure : Measure X) = ∫ x in s, V x ∂ν := rfl
  -- Split `∫_{sᶜ} V dν` across a.c. and singular parts of `μ_c = μ.restrict sᶜ`
  obtain ⟨hVc_mul, _, hVc_split⟩ := integrable_measureDensity_split m μ_c hV_c_int
  have hVc_ae :
      (fun x ↦ V x * measureDensity μ_c m x) =ᵐ[m]
        sᶜ.indicator (fun x ↦ V x * measureDensity μ m x) := by
    filter_upwards [measureDensity_restrict_ae m μ hs.compl] with x hx
    rw [hx]
    by_cases hxc : x ∈ sᶜ
    · simp [Set.indicator_of_mem hxc]
    · simp [Set.indicator_of_notMem hxc]
  have hVc_mul_on : IntegrableOn (fun x ↦ V x * measureDensity μ m x) sᶜ m :=
    (integrable_indicator_iff hs.compl).mp (hVc_mul.congr hVc_ae)
  have hVc_mul_eq :
      ∫ x, V x * measureDensity μ_c m x ∂m = ∫ x in sᶜ, V x * measureDensity μ m x ∂m := by
    rw [integral_congr_ae hVc_ae, integral_indicator hs.compl]
  have hsing_nn : 0 ≤ ∫ x, V x ∂((μ_c.toFiniteMeasure : Measure X).singularPart m) := by
    apply integral_nonneg_of_ae
    have hnull : ((μ_c.toFiniteMeasure : Measure X).singularPart m) (sᶜ)ᶜ = 0 := by
      have hle : (μ_c.toFiniteMeasure : Measure X).singularPart m ≤ ν.restrict sᶜ :=
        Measure.singularPart_le _ _
      have h0 : (ν.restrict sᶜ) (sᶜ)ᶜ = 0 := by
        rw [Measure.restrict_apply hs.compl.compl, compl_inter_self, measure_empty]
      exact le_antisymm ((hle _).trans h0.le) bot_le
    have hae : ∀ᵐ x ∂((μ_c.toFiniteMeasure : Measure X).singularPart m), x ∈ sᶜ :=
      ae_iff.mpr hnull
    filter_upwards [hae] with x hx
    exact (hV_pos_compl x hx).le
  -- Pointwise Young tail bound integrated on `sᶜ`
  have htail_bound :
      (∫ x in sᶜ, measureDensity μ m x ^ q ∂m) - (∫ x in sᶜ, V x * measureDensity μ m x ∂m) ≤
        (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m := by
    rw [← integral_sub hρ_int.integrableOn hVc_mul_on, ← integral_const_mul]
    refine integral_mono_ae (hρ_int.integrableOn.sub hVc_mul_on)
      (hW_compl_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact tail_energy_young_bound hq0 hq1 (hV_pos_compl x hx) (measureDensity_nonneg μ m x)
  have hVc_eq : ∫ x in sᶜ, V x ∂ν =
      (∫ x in sᶜ, V x * measureDensity μ m x ∂m) +
        ∫ x, V x ∂((μ_c.toFiniteMeasure : Measure X).singularPart m) := by
    change ∫ x, V x ∂(μ_c.toFiniteMeasure : Measure X) = _
    rw [hVc_split, hVc_mul_eq]
  rw [hV_s_eq, hρ_s_eq]
  linarith

end TruncationEnergy

section NormalizedTruncation

variable {X : Type*} [MeasurableSpace X]

/-- `[on actual measures]` **Normalized spatial truncation energy estimate `(4.11)` on `SHKMeasure X`.**
For any σ-finite reference `m`, `0 < q < 1`, potential `V` with shift `C0` satisfying
`∀ x, 0 < V x + C0` and `(V + C0)^{-q/(1-q)} ∈ L¹(m)`, measurable set `s ⊆ X` with
`∀ x ∈ sᶜ, 0 < V x` and `V^{-q/(1-q)} ∈ L¹(sᶜ, m)`, and any `ν : SHKMeasure X` with
`ν.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V)` and tail mass
`a := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal ≤ 1 / 2`:
setting `η := ν.normalizedRestrict hs htail`, `K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ (V + C0)^{-q/(1-q)} dm`,
and `D := (confinedNegPowerEnergy m q V ν.toHKMeasure).toReal + C0 + K0 ≥ 0`, we have
`η.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V)` and
`confinedNegPowerEnergy m q V η.toHKMeasure ≤ confinedNegPowerEnergy m q V ν.toHKMeasure + (2 * (2 * D + max (-C0) 0) * a + (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m : ℝ)`. -/
theorem confinedNegPowerEnergy_normalizedRestrict_le (m : Measure X) [SigmaFinite m]
    {q C0 : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {s : Set X} (hs : MeasurableSet s)
    (hV_pos_compl : ∀ x ∈ sᶜ, 0 < V x)
    (hW_compl_int : IntegrableOn (fun x : X ↦ V x ^ (-(q / (1 - q)))) sᶜ m)
    {ν : SHKMeasure X} (hν : ν.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V))
    (ha_half : ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal ≤ 1 / 2) :
    have htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1 := by
      have h1 : ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal < (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_one]
        linarith
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp h1
    let η : SHKMeasure X := ν.normalizedRestrict hs htail
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : X, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let D : ℝ := (confinedNegPowerEnergy m q V ν.toHKMeasure).toReal + C0 + K0
    let a : ℝ := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
    η.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V) ∧
      confinedNegPowerEnergy m q V η.toHKMeasure ≤
        confinedNegPowerEnergy m q V ν.toHKMeasure +
          ((2 * (2 * D + max (-C0) 0) * a +
            (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m : ℝ) : EReal) := by
  intro htail η K0 D a
  let μ : Measure X := (ν.toProbabilityMeasure : Measure X)
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  have h1a_ge : 1 / 2 ≤ 1 - a := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have h1a_le1 : 1 - a ≤ 1 := by linarith
  have hs_real : (μ s).toReal = 1 - a := by
    have h1 : μ sᶜ = 1 - μ s := by
      rw [measure_compl hs (measure_ne_top μ s), measure_univ]
    have h2 : a = 1 - (μ s).toReal := by
      change (μ sᶜ).toReal = _
      rw [h1, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  let c : ℝ≥0 := (ν.toProbabilityMeasure s)⁻¹
  have hc_coe : (c : ℝ) = (1 - a)⁻¹ := by
    have hs_coe : ((ν.toProbabilityMeasure s : ℝ≥0) : ℝ) = 1 - a := by
      rw [← hs_real]
      rfl
    change ((ν.toProbabilityMeasure s : ℝ≥0) : ℝ)⁻¹ = (1 - a)⁻¹
    rw [hs_coe]
  have hη_meas : (η.toHKMeasure.toFiniteMeasure : Measure X) = (c : ℝ≥0∞) • (μ.restrict s) := by
    have h := congrArg FiniteMeasure.toMeasure (ν.normalizedRestrict_toFiniteMeasure hs htail)
    simpa [η, c, μ, SHKMeasure.toHKMeasure, FiniteMeasure.toMeasure_smul] using h
  obtain ⟨hV_int, hρ_int⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m hν
  have hV_s_int : Integrable V (μ.restrict s) := hV_int.mono_measure Measure.restrict_le_self
  have hV_η_int : Integrable V (η.toHKMeasure.toFiniteMeasure : Measure X) := by
    rw [hη_meas]
    exact hV_s_int.smul_measure ENNReal.coe_ne_top
  have hV_η_eq : ∫ x, V x ∂(η.toHKMeasure.toFiniteMeasure : Measure X) =
      (1 - a)⁻¹ * ∫ x in s, V x ∂μ := by
    rw [hη_meas, integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal, hc_coe]
  -- Density of `η`
  let μ_s : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict s⟩
  have hη_hk : η.toHKMeasure = ⟨c • μ_s.toFiniteMeasure⟩ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    exact hη_meas
  have hdens_η : measureDensity η.toHKMeasure m =ᵐ[m]
      fun x ↦ (1 - a)⁻¹ * s.indicator (measureDensity ν.toHKMeasure m) x := by
    rw [hη_hk]
    filter_upwards [Measure.rnDeriv_smul_left (μ_s.toFiniteMeasure : Measure X) m c,
      measureDensity_restrict_ae m ν.toHKMeasure hs] with x hx hres
    have h1 : measureDensity (⟨c • μ_s.toFiniteMeasure⟩ : HKMeasure X) m x =
        (c : ℝ) * measureDensity μ_s m x := by
      simpa only [measureDensity, FiniteMeasure.toMeasure_smul, Pi.smul_apply, ENNReal.smul_def,
        smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] using congrArg ENNReal.toReal hx
    rw [h1, hc_coe, hres]
  have hρq_η_ae : (fun x ↦ measureDensity η.toHKMeasure m x ^ q) =ᵐ[m]
      fun x ↦ ((1 - a)⁻¹) ^ q * s.indicator (fun y ↦ measureDensity ν.toHKMeasure m y ^ q) x := by
    filter_upwards [hdens_η] with x hx
    rw [hx]
    by_cases hxs : x ∈ s
    · simp only [Set.indicator_of_mem hxs]
      exact Real.mul_rpow (inv_nonneg.mpr h1a_pos.le) (measureDensity_nonneg _ m x)
    · simp only [Set.indicator_of_notMem hxs, mul_zero, Real.zero_rpow hq0.ne']
  have hρq_η_int : Integrable (fun x ↦ measureDensity η.toHKMeasure m x ^ q) m :=
    ((hρ_int.indicator hs).const_mul (((1 - a)⁻¹) ^ q)).congr hρq_η_ae.symm
  have hρq_η_eq : ∫ x, measureDensity η.toHKMeasure m x ^ q ∂m =
      ((1 - a)⁻¹) ^ q * ∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m := by
    rw [integral_congr_ae hρq_η_ae, integral_const_mul, integral_indicator hs]
  have hdom_η : η.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V) := by
    change confinedNegPowerEnergy m q V η.toHKMeasure < ⊤
    rw [confinedNegPowerEnergy_of_dom m q V η.toHKMeasure ⟨hV_η_int, hρq_η_int⟩]
    exact EReal.coe_lt_top _
  refine ⟨hdom_η, ?_⟩
  rw [confinedNegPowerEnergy_of_dom m q V η.toHKMeasure ⟨hV_η_int, hρq_η_int⟩,
    confinedNegPowerEnergy_of_dom m q V ν.toHKMeasure ⟨hV_int, hρ_int⟩,
    ← EReal.coe_add, EReal.coe_le_coe_iff, hV_η_eq, hρq_η_eq]
  -- 1. Normalization only lowers `-∫_s ρ^q`
  have hρ_s_nn : 0 ≤ ∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m :=
    setIntegral_nonneg hs fun x _ ↦ Real.rpow_nonneg (measureDensity_nonneg _ m x) q
  have hinv_ge1 : (1 : ℝ) ≤ (1 - a)⁻¹ := (one_le_inv₀ h1a_pos).mpr h1a_le1
  have hinv_pow_ge1 : (1 : ℝ) ≤ ((1 - a)⁻¹) ^ q := Real.one_le_rpow hinv_ge1 hq0.le
  have hρ_drop : ∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m ≤
      ((1 - a)⁻¹) ^ q * ∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_pow_ge1 hρ_s_nn
  -- 2. Scaling factor `(1 - a)⁻¹ - 1 = a / (1 - a) ≤ 2 * a` applied to `∫_s V dμ`
  obtain ⟨_, _, _, hcoerc⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := ν.toHKMeasure) hV_int
  have hmass1 : (ν.toHKMeasure.toFiniteMeasure : Measure X).real Set.univ = 1 := by
    change (μ Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  rw [hmass1, mul_one] at hcoerc
  have hcoerc' : (1 / 2) * ∫ x, (V x + C0) ∂μ ≤
      (confinedNegPowerEnergy m q V ν.toHKMeasure).toReal + C0 + K0 := hcoerc
  have hW_int_μ : Integrable (fun x ↦ V x + C0) μ := hV_int.add (integrable_const C0)
  have hW_le_2D : ∫ x, (V x + C0) ∂μ ≤ 2 * D := by
    dsimp only [D, K0]
    linarith
  have hD_nn : 0 ≤ D := by
    have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂μ := integral_nonneg fun x ↦ (hW_pos x).le
    linarith
  have hV_s_le : ∫ x in s, V x ∂μ ≤ 2 * D + max (-C0) 0 := by
    have hsplit_W : ∫ x in s, (V x + C0) ∂μ = (∫ x in s, V x ∂μ) + C0 * (μ s).toReal := by
      rw [integral_add hV_s_int (integrable_const C0), setIntegral_const, smul_eq_mul, mul_comm]
      rfl
    have hW_s_le : ∫ x in s, (V x + C0) ∂μ ≤ ∫ x, (V x + C0) ∂μ :=
      setIntegral_le_integral hW_int_μ (Eventually.of_forall fun x ↦ (hW_pos x).le)
    have hnegC : -C0 * (μ s).toReal ≤ max (-C0) 0 := by
      have hms_nn : 0 ≤ (μ s).toReal := ENNReal.toReal_nonneg
      have hms_le1 : (μ s).toReal ≤ 1 := by rw [hs_real]; exact h1a_le1
      calc
        -C0 * (μ s).toReal ≤ max (-C0) 0 * (μ s).toReal :=
          mul_le_mul_of_nonneg_right (le_max_left (-C0) 0) hms_nn
        _ ≤ max (-C0) 0 * 1 := mul_le_mul_of_nonneg_left hms_le1 (le_max_right _ _)
        _ = max (-C0) 0 := mul_one _
    linarith
  have hscale_diff : (1 - a)⁻¹ * ∫ x in s, V x ∂μ - ∫ x in s, V x ∂μ ≤
      2 * (2 * D + max (-C0) 0) * a := by
    have hfactor : (1 - a)⁻¹ - 1 = a / (1 - a) := by
      field_simp [h1a_pos.ne']
      ring
    have hfactor_nn : 0 ≤ a / (1 - a) := div_nonneg ha_nn h1a_pos.le
    have hfactor_le : a / (1 - a) ≤ 2 * a := by
      rw [div_le_iff₀ h1a_pos]
      nlinarith
    have hcap_nn : 0 ≤ 2 * D + max (-C0) 0 := add_nonneg (by linarith) (le_max_right _ _)
    calc
      (1 - a)⁻¹ * ∫ x in s, V x ∂μ - ∫ x in s, V x ∂μ
          = ((1 - a)⁻¹ - 1) * ∫ x in s, V x ∂μ := by ring
      _ = (a / (1 - a)) * ∫ x in s, V x ∂μ := by rw [hfactor]
      _ ≤ (a / (1 - a)) * (2 * D + max (-C0) 0) := mul_le_mul_of_nonneg_left hV_s_le hfactor_nn
      _ ≤ (2 * a) * (2 * D + max (-C0) 0) := mul_le_mul_of_nonneg_right hfactor_le hcap_nn
      _ = 2 * (2 * D + max (-C0) 0) * a := by ring
  -- 3. Exterior tail energy bound on `sᶜ`
  have hV_split_s : (∫ x in s, V x ∂μ) + (∫ x in sᶜ, V x ∂μ) = ∫ x, V x ∂μ :=
    integral_add_compl hs hV_int
  have hρ_split_s :
      (∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m) +
        (∫ x in sᶜ, measureDensity ν.toHKMeasure m x ^ q ∂m) =
        ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m :=
    integral_add_compl hs hρ_int
  let μ_c : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict sᶜ⟩
  have hV_c_int : Integrable V (μ_c.toFiniteMeasure : Measure X) :=
    hV_int.mono_measure Measure.restrict_le_self
  obtain ⟨hVc_mul, _, hVc_split⟩ := integrable_measureDensity_split m μ_c hV_c_int
  have hVc_ae : (fun x ↦ V x * measureDensity μ_c m x) =ᵐ[m]
      sᶜ.indicator (fun x ↦ V x * measureDensity ν.toHKMeasure m x) := by
    filter_upwards [measureDensity_restrict_ae m ν.toHKMeasure hs.compl] with x hx
    rw [hx]
    by_cases hxc : x ∈ sᶜ
    · simp [Set.indicator_of_mem hxc]
    · simp [Set.indicator_of_notMem hxc]
  have hVc_mul_on : IntegrableOn (fun x ↦ V x * measureDensity ν.toHKMeasure m x) sᶜ m :=
    (integrable_indicator_iff hs.compl).mp (hVc_mul.congr hVc_ae)
  have hVc_mul_eq : ∫ x, V x * measureDensity μ_c m x ∂m =
      ∫ x in sᶜ, V x * measureDensity ν.toHKMeasure m x ∂m := by
    rw [integral_congr_ae hVc_ae, integral_indicator hs.compl]
  have hsing_nn : 0 ≤ ∫ x, V x ∂((μ_c.toFiniteMeasure : Measure X).singularPart m) := by
    apply integral_nonneg_of_ae
    have hnull : ((μ_c.toFiniteMeasure : Measure X).singularPart m) (sᶜ)ᶜ = 0 := by
      have hle : (μ_c.toFiniteMeasure : Measure X).singularPart m ≤ μ.restrict sᶜ :=
        Measure.singularPart_le _ _
      have h0 : (μ.restrict sᶜ) (sᶜ)ᶜ = 0 := by
        rw [Measure.restrict_apply hs.compl.compl, compl_inter_self, measure_empty]
      exact le_antisymm ((hle _).trans h0.le) bot_le
    filter_upwards [ae_iff.mpr hnull] with x hx
    exact (hV_pos_compl x hx).le
  have htail_bound :
      (∫ x in sᶜ, measureDensity ν.toHKMeasure m x ^ q ∂m) -
        (∫ x in sᶜ, V x * measureDensity ν.toHKMeasure m x ∂m) ≤
        (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m := by
    rw [← integral_sub hρ_int.integrableOn hVc_mul_on, ← integral_const_mul]
    refine integral_mono_ae (hρ_int.integrableOn.sub hVc_mul_on)
      (hW_compl_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact tail_energy_young_bound hq0 hq1 (hV_pos_compl x hx) (measureDensity_nonneg _ m x)
  have hVc_eq : ∫ x in sᶜ, V x ∂μ =
      (∫ x in sᶜ, V x * measureDensity ν.toHKMeasure m x ∂m) +
        ∫ x, V x ∂((μ_c.toFiniteMeasure : Measure X).singularPart m) := by
    change ∫ x, V x ∂(μ_c.toFiniteMeasure : Measure X) = _
    rw [hVc_split, hVc_mul_eq]
  change (1 - a)⁻¹ * ∫ x in s, V x ∂μ -
      ((1 - a)⁻¹) ^ q * ∫ x in s, measureDensity ν.toHKMeasure m x ^ q ∂m ≤
    (∫ x, V x ∂μ - ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m) +
      (2 * (2 * D + max (-C0) 0) * a +
        (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m)
  linarith

/-- For the nonnegative shift in E6 (4.11), the mass term is exactly
`4 * D * a`, including when the truncation boundary carries probability mass. -/
theorem confinedNegPowerEnergy_normalizedRestrict_le_of_nonneg_shift (m : Measure X) [SigmaFinite m]
    {q C0 : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC0 : 0 ≤ C0)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {s : Set X} (hs : MeasurableSet s)
    (hV_pos_compl : ∀ x ∈ sᶜ, 0 < V x)
    (hW_compl_int : IntegrableOn (fun x : X ↦ V x ^ (-(q / (1 - q)))) sᶜ m)
    {ν : SHKMeasure X} (hν : ν.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V))
    (ha_half : ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal ≤ 1 / 2) :
    have htail : (ν.toProbabilityMeasure : Measure X) sᶜ < 1 := by
      have h1 : ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal < (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_one]
        linarith
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp h1
    let η : SHKMeasure X := ν.normalizedRestrict hs htail
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : X, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let D : ℝ := (confinedNegPowerEnergy m q V ν.toHKMeasure).toReal + C0 + K0
    let a : ℝ := ((ν.toProbabilityMeasure : Measure X) sᶜ).toReal
    η.toHKMeasure ∈ dom (confinedNegPowerEnergy m q V) ∧
      confinedNegPowerEnergy m q V η.toHKMeasure ≤
        confinedNegPowerEnergy m q V ν.toHKMeasure +
          ((4 * D * a +
            (1 - q) * q ^ (q / (1 - q)) * ∫ x in sᶜ, V x ^ (-(q / (1 - q))) ∂m : ℝ) : EReal) := by
  have h := confinedNegPowerEnergy_normalizedRestrict_le m hq0 hq1 hW_pos hW_int
    hs hV_pos_compl hW_compl_int hν ha_half
  simpa only [max_eq_right (neg_nonpos.mpr hC0), add_zero, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num] using h

end NormalizedTruncation

/-! ## Part 3: Uniform Gronwall Bounds for Restricted Ambient Flows (`[on actual measures]`) -/

section RestrictedFlowGronwall

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **Uniform ambient Gronwall mass, energy, and `W`-moment bounds
along any restricted ambient `EVI_lam` flow `S_A` on a closed subset `A ∋ ⟨0⟩`.**
Constants depend ONLY on `q, lam, C0`, the global ambient integral
`K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m`,
the initial datum `μ₀`, and the time horizon `T` — independent of the subset `A`. -/
theorem confinedNegPowerEnergy_restrictedFlow_gronwall_bounds
    (m : Measure X) [SigmaFinite m] {q lam C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {A : Set (HKMeasure X)} (hA : IsClosed A) (h0A : (⟨0⟩ : HKMeasure X) ∈ A)
    {S_A : ℝ → HKMeasure X → HKMeasure X}
    (hS : IsEVIFlow (restrictTo (confinedNegPowerEnergy m q V) A) lam A S_A)
    {μ₀ : HKMeasure X} (hμ₀ : μ₀ ∈ A ∩ dom (confinedNegPowerEnergy m q V))
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let φ := confinedNegPowerEnergy m q V
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let M_T : ℝ := Real.exp (max (2 * C0 - lam) 0 * T) * ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T)
    (φ (S_A t μ₀)).toReal ≤ (φ μ₀).toReal ∧
      ((S_A t μ₀).toFiniteMeasure.mass : ℝ) ≤ M_T ∧
      -max C0 0 * M_T - K0 ≤ (φ (S_A t μ₀)).toReal ∧
      (1 / 2) * ∫ x, (V x + C0) ∂((S_A t μ₀).toFiniteMeasure : Measure X) ≤
        (φ μ₀).toReal + max C0 0 * M_T + K0 := by
  intro φ K0 M_T
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hK0_nn : 0 ≤ K0 := by
    dsimp only [K0]
    exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  have hbot : NeverBot φ := confinedNegPowerEnergy_ne_bot m q V
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int
  let u : ℝ → HKMeasure X := fun r ↦ S_A r μ₀
  have hu_sol : IsEVISolutionOn φ lam (A ∩ dom φ) u := restrictedFlow_sol hS hμ₀.1
  have hu_cont : ContinuousOn u (Ici 0) := restrictedFlow_continuousOn hS hμ₀.1
  have hu0 : u 0 = μ₀ := hS.map_zero μ₀ hμ₀.1
  let g : ℝ → ℝ := fun r ↦ ((u r).toFiniteMeasure.mass : ℝ)
  have hg_nn : ∀ r : ℝ, 0 ≤ g r := fun r ↦ (u r).toFiniteMeasure.mass.coe_nonneg
  have hg_zero : g 0 = (μ₀.toFiniteMeasure.mass : ℝ) := by simp only [g, hu0]
  have hmass_cont : Continuous (fun μ : HKMeasure X ↦ (μ.toFiniteMeasure.mass : ℝ)) :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp HKMeasure.continuous_toFiniteMeasure)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (hmass_cont.comp_continuousOn hu_cont).mono fun r hr ↦ hr.1
  have hlow_r : ∀ {r : ℝ}, 0 ≤ r → -C0 * g r - K0 ≤ (φ (u r)).toReal := by
    intro r hr
    have hdom_r : u r ∈ dom φ := (restrictedFlow_mem hS hμ₀.1 hμ₀.2 hr).2
    have hV_r : Integrable V ((u r).toFiniteMeasure : Measure X) :=
      (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int (u r)).mp hdom_r
    obtain ⟨_, _, _, hcoerc⟩ :=
      confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := u r) hV_r
    have hmass_eq : ((u r).toFiniteMeasure : Measure X).real Set.univ = g r := by
      rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [hmass_eq] at hcoerc
    have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂((u r).toFiniteMeasure : Measure X) :=
      integral_nonneg fun x ↦ (hW_pos x).le
    linarith
  let α : ℝ := max (2 * C0 - lam) 0
  have hα_nn : 0 ≤ α := le_max_right _ _
  have h0_dom : (⟨0⟩ : HKMeasure X) ∈ A ∩ dom φ := by
    refine ⟨h0A, ?_⟩
    change confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X) < ⊤
    rw [confinedNegPowerEnergy_zero m hq0 V]
    exact EReal.coe_lt_top 0
  have hint_ineq_pos : ∀ {s r : ℝ}, 0 < s → s < r → r ≤ T →
      g r ≤ g s + 2 * K0 * (r - s) + α * ∫ τ in s..r, g τ := by
    intro s r hs hsr hrT
    have hevi := hu_sol.evi ⟨0⟩ h0_dom s r hs hsr
    unfold EVIInequality at hevi
    have hφ0 : (φ (⟨0⟩ : HKMeasure X)).toReal = 0 := by
      change (confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X)).toReal = 0
      rw [confinedNegPowerEnergy_zero m hq0 V]
      rfl
    have hdist_g : ∀ τ : ℝ, dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2 = g τ := fun τ ↦ by
      rw [HKMeasure.dist_eq_hkDistance, hkDistance_zero_right_sq, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal]
    rw [hφ0, mul_zero, hdist_g r, hdist_g s] at hevi
    have hg_int : IntervalIntegrable g volume s r :=
      (hg_cont.mono (by rw [uIcc_of_le hsr.le]; exact Icc_subset_Icc hs.le hrT)).intervalIntegrable
    have hlow_int : IntervalIntegrable (fun τ ↦ -C0 * g τ - K0 + lam / 2 * g τ) volume s r :=
      ((hg_int.const_mul (-C0)).sub intervalIntegrable_const).add (hg_int.const_mul (lam / 2))
    have hact_int : IntervalIntegrable
        (fun τ ↦ (φ (u τ)).toReal + lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) volume s r := by
      have h1 := hu_sol.intervalIntegrable s r hs hsr.le
      have hsub : uIcc s r ⊆ Ici (0 : ℝ) := by
        rw [uIcc_of_le hsr.le]
        exact fun τ hτ ↦ hs.le.trans hτ.1
      have h2 : IntervalIntegrable (fun τ ↦ lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) volume s r :=
        ((continuousOn_dist (hu_cont.mono hsub) continuousOn_const).pow 2).intervalIntegrable.const_mul _
      exact h1.add h2
    have hmono_int : ∫ τ in s..r, (-C0 * g τ - K0 + lam / 2 * g τ) ≤
        ∫ τ in s..r, ((φ (u τ)).toReal + lam / 2 * dist (u τ) (⟨0⟩ : HKMeasure X) ^ 2) := by
      refine intervalIntegral.integral_mono_on hsr.le hlow_int hact_int fun τ hτ ↦ ?_
      rw [hdist_g τ]
      linarith [hlow_r (hs.le.trans hτ.1)]
    have hlhs_eval : ∫ τ in s..r, (-C0 * g τ - K0 + lam / 2 * g τ) =
        (-(2 * C0 - lam) / 2) * (∫ τ in s..r, g τ) - K0 * (r - s) := by
      have hfn : (fun τ ↦ -C0 * g τ - K0 + lam / 2 * g τ) =
          fun τ ↦ (-(2 * C0 - lam) / 2) * g τ - K0 := by
        funext τ; ring
      rw [hfn, intervalIntegral.integral_sub (hg_int.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hlhs_eval] at hmono_int
    have hIg_nn : 0 ≤ ∫ τ in s..r, g τ :=
      intervalIntegral.integral_nonneg hsr.le fun τ _ ↦ hg_nn τ
    have hα_mul : (2 * C0 - lam) * ∫ τ in s..r, g τ ≤ α * ∫ τ in s..r, g τ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hIg_nn
    linarith
  have hgronwall_ineq : ∀ r ∈ Icc (0 : ℝ) T,
      g r ≤ ((μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T) + α * ∫ τ in (0 : ℝ)..r, g τ := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · rw [hg_zero, intervalIntegral.integral_same, mul_zero, add_zero]
      linarith [mul_nonneg (mul_nonneg zero_le_two hK0_nn) hT]
    · have hcont_g : ContinuousOn (fun s ↦ g s + 2 * K0 * (r - s) + α * ∫ τ in s..r, g τ) (Icc 0 r) := by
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
      have hlim' : Tendsto (fun s ↦ g s + 2 * K0 * (r - s) + α * ∫ τ in s..r, g τ)
          (𝓝[Ioo (0 : ℝ) r] 0) (𝓝 (g 0 + 2 * K0 * (r - 0) + α * ∫ τ in (0 : ℝ)..r, g τ)) :=
        hlim.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
      have hle_lim : g r ≤ g 0 + 2 * K0 * (r - 0) + α * ∫ τ in (0 : ℝ)..r, g τ :=
        ge_of_tendsto hlim' (by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact hint_ineq_pos hs.1 hs.2 hr.2)
      rw [hg_zero, sub_zero] at hle_lim
      have hKr : 2 * K0 * r ≤ 2 * K0 * T := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      linarith
  let A_c : ℝ := (μ₀.toFiniteMeasure.mass : ℝ) + 2 * K0 * T
  have hA_nn : 0 ≤ A_c := add_nonneg μ₀.toFiniteMeasure.mass.coe_nonneg (by positivity)
  have hg_bound : ∀ r ∈ Icc (0 : ℝ) T, g r ≤ Real.exp (α * T) * A_c := by
    intro r hr
    rcases hα_nn.eq_or_lt with hα0 | hαpos
    · have h1 := hgronwall_ineq r hr
      rw [← hα0, zero_mul, add_zero] at h1
      rw [← hα0, zero_mul, Real.exp_zero, one_mul]
      exact h1
    · let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
      let H : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (A_c + α * G s)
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
          HasDerivAt H (Real.exp (-α * s) * α * (g s - (A_c + α * G s))) s := fun s hs ↦ by
        have hd1 : HasDerivAt (fun x ↦ Real.exp (-α * x)) (Real.exp (-α * s) * (-α)) s := by
          have := ((hasDerivAt_id s).const_mul (-α)).exp
          simpa only [Function.comp_def, id_eq, mul_one] using this
        have hd2 : HasDerivAt (fun x ↦ A_c + α * G x) (α * g s) s :=
          ((hG_deriv s hs).const_mul α).const_add A_c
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
          have hsub : g s - (A_c + α * G s) ≤ 0 := by dsimp only [A_c, G]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hαpos.le) hsub
      have hHr : H r ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ hr hr.1
      have hH0 : H 0 = A_c := by simp [H, G]
      rw [hH0] at hHr
      have hAG : A_c + α * G r ≤ Real.exp (α * r) * A_c := by
        have h1 := mul_le_mul_of_nonneg_left hHr (Real.exp_pos (α * r)).le
        have h2 : Real.exp (α * r) * H r = A_c + α * G r := by
          dsimp only [H]
          rw [← mul_assoc, ← Real.exp_add, show α * r + -α * r = 0 by ring, Real.exp_zero, one_mul]
        linarith
      have hexp_le : Real.exp (α * r) ≤ Real.exp (α * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hαpos.le)
      exact (hgronwall_ineq r hr).trans (hAG.trans (mul_le_mul_of_nonneg_right hexp_le hA_nn))
  have hm_t : ((S_A t μ₀).toFiniteMeasure.mass : ℝ) ≤ M_T := hg_bound t ht
  have hE_t : (φ (S_A t μ₀)).toReal ≤ (φ μ₀).toReal := by
    have h1 := restrictedFlow_energy_mono hS hA hbot hlsc hμ₀.1 hμ₀.2 le_rfl ht.1
    rwa [hS.map_zero μ₀ hμ₀.1] at h1
  have hdom_t : S_A t μ₀ ∈ dom φ := (restrictedFlow_mem hS hμ₀.1 hμ₀.2 ht.1).2
  have hV_t : Integrable V ((S_A t μ₀).toFiniteMeasure : Measure X) :=
    (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int (S_A t μ₀)).mp hdom_t
  obtain ⟨_, _, _, hcoerc_t⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := S_A t μ₀) hV_t
  have hmass_t_eq : ((S_A t μ₀).toFiniteMeasure : Measure X).real Set.univ =
      ((S_A t μ₀).toFiniteMeasure.mass : ℝ) := by
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [hmass_t_eq] at hcoerc_t
  have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂((S_A t μ₀).toFiniteMeasure : Measure X) :=
    integral_nonneg fun x ↦ (hW_pos x).le
  have hC0_bound : C0 * ((S_A t μ₀).toFiniteMeasure.mass : ℝ) ≤ max C0 0 * M_T :=
    (mul_le_mul_of_nonneg_right (le_max_left C0 0) (S_A t μ₀).toFiniteMeasure.mass.coe_nonneg).trans
      (mul_le_mul_of_nonneg_left hm_t (le_max_right C0 0))
  exact ⟨hE_t, hm_t, by linarith, by linarith⟩

end RestrictedFlowGronwall

/-! ## Part 4: Stationarity of a Global Minimiser under Weak `λ`-Convexity (`[pointwise]`) -/

section MinimiserStationarity

variable {X : Type*} [MetricSpace X]

/-- `[pointwise]` **Quadratic growth and EVI stationarity of a global minimiser under weak `λ`-convexity.**
If `φ : X → EReal` is weakly geodesically `lam`-convex (`NeverBot φ`) and `x_* ∈ dom φ` minimizes `φ`
over `X`, then:
1. `(φ x_*).toReal + (lam / 2) * dist x_* w ^ 2 ≤ (φ w).toReal` for every `w ∈ dom φ`;
2. the constant curve `fun _ : ℝ ↦ x_*` is an `IsEVISolution φ lam` starting at `x_*`. -/
theorem isEVISolution_const_of_minimiser {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hw : WeaklyGeodesicallyConvex φ lam)
    {x_star : X} (hx_dom : x_star ∈ dom φ) (hmin : ∀ y : X, φ x_star ≤ φ y) :
    (∀ w ∈ dom φ, (φ x_star).toReal + lam / 2 * dist x_star w ^ 2 ≤ (φ w).toReal) ∧
      IsEVISolution φ lam (fun _ : ℝ ↦ x_star) ∧
      StartsAt (fun _ : ℝ ↦ x_star) x_star := by
  have hquad : ∀ w ∈ dom φ, (φ x_star).toReal + lam / 2 * dist x_star w ^ 2 ≤ (φ w).toReal := by
    intro w hw_dom
    obtain ⟨γ, ⟨hγ, hγ0, hγ1⟩, hconv⟩ := hw x_star hx_dom w hw_dom
    have h0_dom : γ 0 ∈ dom φ := by rwa [hγ0]
    have h1_dom : γ 1 ∈ dom φ := by rwa [hγ1]
    have hstep : ∀ θ : ℝ, 0 < θ → θ < 1 →
        (φ x_star).toReal + lam / 2 * (1 - θ) * dist x_star w ^ 2 ≤ (φ w).toReal := by
      intro θ hθ0 hθ1
      have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
      have hend := hconv.endpointInequality h0_dom h1_dom θ hθ
      rw [hγ0, hγ1] at hend
      have hle : φ x_star ≤ (((1 - θ) * (φ x_star).toReal + θ * (φ w).toReal -
          lam / 2 * θ * (1 - θ) * dist x_star w ^ 2 : ℝ) : EReal) :=
        (hmin (γ θ)).trans hend
      have hreal := EReal.toReal_le_toReal hle (hbot x_star) (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at hreal
      have hmul : θ * ((φ x_star).toReal + lam / 2 * (1 - θ) * dist x_star w ^ 2) ≤
          θ * (φ w).toReal := by linarith
      exact le_of_mul_le_mul_left hmul hθ0
    have hlim : Tendsto (fun θ : ℝ ↦ (φ x_star).toReal + lam / 2 * (1 - θ) * dist x_star w ^ 2)
        (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 ((φ x_star).toReal + lam / 2 * (1 - 0) * dist x_star w ^ 2)) := by
      have hc : Continuous (fun θ : ℝ ↦ (φ x_star).toReal + lam / 2 * (1 - θ) * dist x_star w ^ 2) := by
        fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    have hfin := le_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hstep θ hθ.1 hθ.2)
    simpa only [sub_zero, mul_one] using hfin
  refine ⟨hquad, ⟨fun _ _ ↦ hx_dom, continuousOn_const, fun _ _ _ _ ↦ intervalIntegrable_const,
    ?_, fun _ hw_dom ↦ hw_dom⟩, tendsto_const_nhds⟩
  intro w hw_dom s t _ hst
  unfold EVIInequality
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hq := hquad w hw_dom
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst.le
  have hmul := mul_le_mul_of_nonneg_left hq hts
  linarith

end MinimiserStationarity

/-- On a complete second-countable real normed space the clipped affine segment
provides the measurable geodesics needed for HK geodesicity. -/
theorem hk_geodesicSpace_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] :
    Sec2.GeodesicSpace (HKMeasure E) := by
  let g : (E × E) × ℝ → E := fun z ↦ Sec3.seg z.1.1 z.1.2 (max 0 (min 1 z.2))
  have hg : Continuous g := by
    unfold g Sec3.seg
    fun_prop
  refine hk_geodesicSpace_of_measurable_short_segments g hg.measurable fun x y _ ↦ ?_
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g ((x, y), t) = Sec3.seg x y t := by
    simp only [g, min_eq_right ht.2, max_eq_right ht.1]
  have h0 : g ((x, y), 0) = x := (hval 0 Sec2.zero_mem_unit).trans (Sec3.seg_zero x y)
  have h1 : g ((x, y), 1) = y := (hval 1 Sec2.one_mem_unit).trans (Sec3.seg_one x y)
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h0, h1⟩
  simp only [h0, h1, hval s hs, hval t ht]
  simpa only [Sec3.seg_zero, Sec3.seg_one] using (Sec3.isGeodesic_seg x y).dist_eq s hs t ht

end EVIPaper.E6
