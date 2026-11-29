module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec7.ConfinedSHKTopology
public import EVIPaper.Inst.Sec5.ConfinedSubdomain
public import EVIPaper.Sec8.LinearSublevelExtension
public import EVIPaper.Sec8.Scheme
public import EVIPaper.Inst.Sec7.ConfinedExhaustionBounds
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Sec8.IsometricSublevel
public import EVIPaper.Sec8.SublevelEnergyShift
public import EVIPaper.Sec8.Main
public import EVIPaper.Inst.Sec7.ConfinedCompactHKFlow
public import EVIPaper.Sec5.CompactSHKInterface
public import EVIPaper.Sec5.SHKDensityHorizon
public import EVIPaper.Sec8.InstantCreationSequence
public import EVIPaper.Found.E.LETFarTarget
public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.E.LETScaling
public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.R.PowerStepAngles
public import EVIPaper.Found.E.ClosedBallAuxiliaryUpperCap
import Mathlib.Tactic

/-!
# Sublevel convexity and extension for confined SHK energies

E6 Proposition 4.1 gives a radius-independent sublevel curvature bound on
Euclidean space and on closed balls. For Theorem 4.4 the continuous extension
uses a sublevel solution semigroup on the finite-energy domain. Exhaustion
constructs this semigroup from flows on sufficiently large balls with common
sublevel curvature rates. A density floor uniform in the radius passes to the
ambient flow and its extension to all probabilities.

On a positive-radius ball, a C² potential with outward normal derivative
satisfies the density horizon for the compact flow. An eventual outward
normal derivative gives the ambient result under polynomial confinement. The normalized
target variation and the discrete lower bound give a positive-time density
floor for all initial probabilities of the compact semigroup.

Proofs by antigravity. Canonical integration, the explicit continuity and
scheme estimates, and the quantitative large-ball comparison by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5
open EVIPaper.Sec8
open scoped ENNReal NNReal

/-- `[scalar]` Sublevel curvature rate `λ_c` of Proposition 4.1(2) (`E6.md` eq. `(4.2)`),
generalised to arbitrary real shift `C0 : ℝ` via `max C0 0`. -/
def confinedSHKLam (lam C0 K0 c : ℝ) : ℝ :=
  min 0 (lam - (8 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - 2 * C0))

/-- `[scalar]` Sublevel energy ceiling `g(c)` of Proposition 4.1(2) (`E6.md` eq. `(4.2)`),
generalised to arbitrary real shift `C0 : ℝ` via `max C0 0`. -/
def confinedSHKG (lam C0 K0 c : ℝ) : ℝ :=
  max c (4 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - C0)

/-- `[scalar]` Linear-growth intercept `K₁` of `E6.md` eq. `(4.3)` (reduces to
`max 0 (-lam + 2 * max (-lam) 0 - 2 * C0)` whenever `0 ≤ C0`). -/
def confinedSHKLinearIntercept (lam C0 : ℝ) : ℝ :=
  max 0 (-lam + 2 * max (-lam) 0 + 8 * (max C0 0 - C0) - 2 * C0)

/-- `[scalar]` **Proposition 4.1(2) scalar rate bounds (`E6.md` eq. `(4.3)`).**
`confinedSHKLam lam C0 K0` is nonpositive, antitone, and satisfies the exact linear growth bound
`-(confinedSHKLam lam C0 K0 c) ≤ 8 * (c - (-C0 - K0)) + confinedSHKLinearIntercept lam C0` for all
`c ≥ -C0 - K0`, with `0 ≤ confinedSHKLinearIntercept lam C0`. -/
theorem confinedSHKLam_rate_bounds (lam C0 K0 : ℝ) :
    Antitone (confinedSHKLam lam C0 K0) ∧
      (∀ c : ℝ, confinedSHKLam lam C0 K0 c ≤ 0) ∧
      0 ≤ confinedSHKLinearIntercept lam C0 ∧
      ∀ c : ℝ, -C0 - K0 ≤ c →
        -(confinedSHKLam lam C0 K0 c) ≤
          8 * (c - (-C0 - K0)) + confinedSHKLinearIntercept lam C0 := by
  refine ⟨fun c₁ c₂ hle ↦ min_le_min_left 0 (by linarith),
    fun c ↦ min_le_left _ _,
    le_max_left _ _,
    fun c hc ↦ ?_⟩
  unfold confinedSHKLam confinedSHKLinearIntercept
  have h0 : 0 ≤ max 0 (-lam + 2 * max (-lam) 0 + 8 * (max C0 0 - C0) - 2 * C0) := le_max_left _ _
  have h1 : -lam + 2 * max (-lam) 0 + 8 * (max C0 0 - C0) - 2 * C0 ≤
      max 0 (-lam + 2 * max (-lam) 0 + 8 * (max C0 0 - C0) - 2 * C0) := le_max_right _ _
  rcases le_total 0 (lam - (8 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - 2 * C0)) with hm | hm
  · rw [min_eq_left hm]; linarith
  · rw [min_eq_right hm]; linarith

/-- Continuity of both explicit sublevel functions in E6 (4.2). -/
theorem confinedSHK_rates_continuous (lam C0 K0 : ℝ) :
    Continuous (confinedSHKLam lam C0 K0) ∧ Continuous (confinedSHKG lam C0 K0) := by
  unfold confinedSHKLam confinedSHKG
  constructor <;> fun_prop

section SHKTopologyAndJKO

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

/-- `[on actual measures]` **Proposition 4.1(2) — Exact canonical `EVIPaper.Sec8.SL` (`(SL)`) on `(SHKMeasure X, SHK)`.**
Whenever `confinedNegPowerEnergy m q V` is `StronglyGeodesicallyConvex` with constant `lam` on
`HKMeasure X` (which holds on `HKMeasure E` under the admissible Euclidean hypotheses and on each closed ball under its local cone-Hessian hypotheses),
its restriction to `SHKMeasure X` satisfies `EVIPaper.Sec8.SL` with the linear-growth functions
`confinedSHKLam lam C0 K0` and `confinedSHKG lam C0 K0` (`E6.md` eqs. `(4.2)–(4.3)`). -/
theorem confinedNegPowerEnergy_shk_SL
    (m : Measure X) [SigmaFinite m] {q lam C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconv : StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) lam) :
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    Sec8.SL (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure)
      (confinedSHKLam lam C0 K0) (confinedSHKG lam C0 K0) := by
  intro K0
  let φ_HK : HKMeasure X → EReal := confinedNegPowerEnergy m q V
  let φ_SHK : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
  have hlsc_hk : LowerSemicontinuous φ_HK :=
    lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int
  have hbot_hk : NeverBot φ_HK := confinedNegPowerEnergy_ne_bot m q V
  obtain ⟨hanti, hnonpos, _, _⟩ := confinedSHKLam_rate_bounds lam C0 K0
  have hK0_nn : 0 ≤ K0 := by
    dsimp only [K0]
    exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  -- Key energy & potential bound along any `SHK` geodesic with endpoints in `sublevel φ_SHK c`
  have harc : ∀ (c : ℝ) (ν : ℝ → SHKMeasure X), IsGeodesic ν →
      ν 0 ∈ sublevel φ_SHK c → ν 1 ∈ sublevel φ_SHK c →
      ∀ t ∈ Icc (0 : ℝ) 1,
        (ν t).toHKMeasure ∈ dom φ_HK ∧
          ∫ x, V x ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) ≤
            4 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - C0 ∧
          φ_SHK (ν t) ≤ (confinedSHKG lam C0 K0 c : EReal) := by
    intro c ν hν h0 h1 t ht
    have hneX : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨ν 0⟩
    have hd0 : (ν 0).toHKMeasure ∈ dom φ_HK := lt_of_le_of_lt h0 (EReal.coe_lt_top c)
    have hd1 : (ν 1).toHKMeasure ∈ dom φ_HK := lt_of_le_of_lt h1 (EReal.coe_lt_top c)
    have hreal_le {z : HKMeasure X} (hz : φ_HK z ≤ (c : EReal)) : (φ_HK z).toReal ≤ c := by
      have h1 := EReal.toReal_le_toReal hz (hbot_hk z) (EReal.coe_ne_top c)
      simpa using h1
    rcases (dist_nonneg : 0 ≤ dist (ν 0) (ν 1)).eq_or_lt with hdz | hpos
    · have hνt : ν t = ν 0 := by
        apply dist_eq_zero.mp
        have h := hν.dist_eq 0 (left_mem_Icc.mpr zero_le_one) t ht
        rw [dist_comm, h, ← hdz, mul_zero]
      rw [hνt]
      have hV0 : Integrable V ((ν 0).toHKMeasure.toFiniteMeasure : Measure X) :=
        (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int (ν 0).toHKMeasure).mp hd0
      obtain ⟨_, _, _, hcoerc⟩ :=
        confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := (ν 0).toHKMeasure) hV0
      have hmass1 : ((ν 0).toHKMeasure.toFiniteMeasure : Measure X).real Set.univ = 1 := by
        change (((ν 0).toProbabilityMeasure : Measure X) Set.univ).toReal = 1
        rw [measure_univ, ENNReal.toReal_one]
      rw [hmass1, mul_one] at hcoerc
      have hW_eq : ∫ x, (V x + C0) ∂((ν 0).toHKMeasure.toFiniteMeasure : Measure X) =
          ∫ x, V x ∂((ν 0).toHKMeasure.toFiniteMeasure : Measure X) + C0 := by
        rw [integral_add hV0 (integrable_const C0), integral_const, smul_eq_mul, hmass1, one_mul]
      have hW_nn : 0 ≤ ∫ x, (V x + C0) ∂((ν 0).toHKMeasure.toFiniteMeasure : Measure X) :=
        integral_nonneg fun x ↦ (hW_pos x).le
      have hlam_nn : 0 ≤ max (-lam) 0 := le_max_right _ _
      have hC0_le : C0 ≤ max C0 0 := le_max_left _ _
      have hr0 : (φ_HK (ν 0).toHKMeasure).toReal ≤ c := hreal_le h0
      refine ⟨hd0, ?_, ?_⟩
      · dsimp only [K0]
        linarith
      · exact h0.trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    · have hlen : dist (ν 0) (ν 1) ≤ Real.pi / 2 := SHKMeasure.sphere.baseDiamLeHalfPi (ν 0) (ν 1)
      let K := SHKMeasure.metricCone (X := X)
      obtain ⟨γ, hγ, hγ0, hγ1, hγt⟩ := exists_chord K hν hpos (by linarith [Real.pi_pos])
      obtain ⟨u, hu, ρ, hρlo, hρhi, hγu⟩ := hγt t ht
      have hscale1 (ζ : SHKMeasure X) : K.scale 1 ζ = ζ.toHKMeasure := by
        show HKMeasure.hkSpace.scale 1 ζ.toHKMeasure = ζ.toHKMeasure
        exact HKMeasure.hkSpace.scale_one _
      rw [hscale1] at hγ0 hγ1
      have hg0 : γ 0 ∈ dom φ_HK := hγ0 ▸ hd0
      have hg1 : γ 1 ∈ dom φ_HK := hγ1 ▸ hd1
      have hch := (hconv γ hγ hg0 hg1).endpointInequality hg0 hg1 u hu
      rw [hγu, hγ0, hγ1] at hch
      have hdist_sq_le : dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2 ≤ 2 := by
        have h := HKMeasure.hkSpace.dist_sq_le_mass_add (ν 0).toHKMeasure (ν 1).toHKMeasure
        have hm0 : HKMeasure.hkSpace.mass (ν 0).toHKMeasure = 1 := SHKMeasure.sphere.mass_toM (ν 0)
        have hm1 : HKMeasure.hkSpace.mass (ν 1).toHKMeasure = 1 := SHKMeasure.sphere.mass_toM (ν 1)
        linarith
      have hu_prod : 0 ≤ u * (1 - u) ∧ u * (1 - u) ≤ 1 / 4 :=
        ⟨mul_nonneg hu.1 (sub_nonneg.mpr hu.2), by nlinarith [sq_nonneg (u - 1 / 2)]⟩
      have hlam_term : -(lam / 2) * u * (1 - u) * dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2 ≤
          max (-lam) 0 / 4 := by
        have h1 : -lam ≤ max (-lam) 0 := le_max_left _ _
        have h2 : u * (1 - u) * dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2 ≤ 1 / 2 := by
          nlinarith [sq_nonneg (dist (ν 0).toHKMeasure (ν 1).toHKMeasure)]
        have h3 : 0 ≤ u * (1 - u) * dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2 :=
          mul_nonneg hu_prod.1 (sq_nonneg _)
        have h4 : -(lam / 2) * u * (1 - u) * dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2 =
            (-lam) / 2 * (u * (1 - u) * dist (ν 0).toHKMeasure (ν 1).toHKMeasure ^ 2) := by ring
        rw [h4]
        nlinarith [le_max_right (-lam) 0]
      have hch_c : φ_HK (K.scale ρ (ν t)) ≤ ((c + max (-lam) 0 / 4 : ℝ) : EReal) := by
        refine hch.trans (EReal.coe_le_coe_iff.mpr ?_)
        have hr0 := hreal_le h0
        have hr1 := hreal_le h1
        have hconv_c : (1 - u) * (φ_HK (ν 0).toHKMeasure).toReal +
            u * (φ_HK (ν 1).toHKMeasure).toReal ≤ c := by
          have e1 := mul_le_mul_of_nonneg_left hr0 (sub_nonneg.mpr hu.2)
          have e2 := mul_le_mul_of_nonneg_left hr1 hu.1
          linarith
        linarith
      have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (dist (ν 0) (ν 1) / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      rw [Real.cos_pi_div_four] at hcos
      have hρ_pos : 0 < ρ := by
        have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
        linarith [div_pos hs2 two_pos]
      have hρsq_lo : 1 / 2 ≤ ρ ^ 2 := by
        have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have h1 : Real.sqrt 2 / 2 ≤ ρ := hcos.trans hρlo
        nlinarith [Real.sqrt_nonneg 2]
      have hρsq_hi : ρ ^ 2 ≤ 1 := by nlinarith
      have hdom_ρ : K.scale ρ (ν t) ∈ dom φ_HK :=
        lt_of_le_of_lt hch_c (EReal.coe_lt_top _)
      have hV_ρ : Integrable V ((K.scale ρ (ν t)).toFiniteMeasure : Measure X) :=
        (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int _).mp hdom_ρ
      have hscale_eq : ((K.scale ρ (ν t)).toFiniteMeasure : Measure X) =
          (((ρ ^ 2).toNNReal : ℝ≥0∞) • ((ν t).toProbabilityMeasure : Measure X)) := rfl
      have hρ2_nn : (0 : ℝ) < ρ ^ 2 := sq_pos_of_pos hρ_pos
      have hV_t : Integrable V ((ν t).toHKMeasure.toFiniteMeasure : Measure X) := by
        change Integrable V ((ν t).toProbabilityMeasure : Measure X)
        have hinv : (((ρ ^ 2).toNNReal : ℝ≥0∞)⁻¹ • ((K.scale ρ (ν t)).toFiniteMeasure : Measure X)) =
            ((ν t).toProbabilityMeasure : Measure X) := by
          rw [hscale_eq, smul_smul]
          have hne0 : ((ρ ^ 2).toNNReal : ℝ≥0∞) ≠ 0 :=
            ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hρ2_nn).ne'
          rw [ENNReal.inv_mul_cancel hne0 ENNReal.coe_ne_top, one_smul]
        rw [← hinv]
        have hinv_ne : (((ρ ^ 2).toNNReal : ℝ≥0∞)⁻¹) ≠ ⊤ :=
          ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hρ2_nn).ne')
        exact hV_ρ.smul_measure hinv_ne
      have hdom_t : (ν t).toHKMeasure ∈ dom φ_HK :=
        (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int _).mpr hV_t
      obtain ⟨hρt_int, _, _, hcoerc_ρ⟩ :=
        confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := K.scale ρ (ν t)) hV_ρ
      have hmass_ρ : ((K.scale ρ (ν t)).toFiniteMeasure : Measure X).real Set.univ = ρ ^ 2 := by
        rw [Measure.real, hscale_eq, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
          ENNReal.coe_toReal, Real.coe_toNNReal _ (sq_nonneg ρ)]
      have hW_scale : ∫ x, (V x + C0) ∂((K.scale ρ (ν t)).toFiniteMeasure : Measure X) =
          ρ ^ 2 * ∫ x, (V x + C0) ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) := by
        change ∫ x, (V x + C0) ∂(((ρ ^ 2).toNNReal : ℝ≥0∞) • ((ν t).toProbabilityMeasure : Measure X)) = _
        rw [integral_smul_measure, smul_eq_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (sq_nonneg ρ)]
        rfl
      have hch_real : (φ_HK (K.scale ρ (ν t))).toReal ≤ c + max (-lam) 0 / 4 := by
        have h := EReal.toReal_le_toReal hch_c (hbot_hk _) (EReal.coe_ne_top _)
        simpa only [EReal.toReal_coe] using h
      have hC0_ρ : C0 * ρ ^ 2 ≤ max C0 0 := by
        rcases le_total C0 0 with hC0 | hC0
        · rw [max_eq_right hC0]
          exact mul_nonpos_of_nonpos_of_nonneg hC0 (sq_nonneg ρ)
        · rw [max_eq_left hC0]
          exact mul_le_of_le_one_right hC0 hρsq_hi
      have hW_t_nn : 0 ≤ ∫ x, (V x + C0) ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) :=
        integral_nonneg fun x ↦ (hW_pos x).le
      have hW_t_le : ∫ x, (V x + C0) ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) ≤
          4 * (c + max (-lam) 0 / 4 + max C0 0 + K0) := by
        rw [hmass_ρ, hW_scale] at hcoerc_ρ
        have h1 : (1 / 2) * (ρ ^ 2 * ∫ x, (V x + C0) ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X)) ≤
            c + max (-lam) 0 / 4 + max C0 0 + K0 := by
          dsimp only [K0]
          linarith
        nlinarith
      have hmass1_t : ((ν t).toHKMeasure.toFiniteMeasure : Measure X).real Set.univ = 1 := by
        change (((ν t).toProbabilityMeasure : Measure X) Set.univ).toReal = 1
        rw [measure_univ, ENNReal.toReal_one]
      have hV_t_le : ∫ x, V x ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) ≤
          4 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - C0 := by
        have hW_eq : ∫ x, (V x + C0) ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) =
            ∫ x, V x ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) + C0 := by
          rw [integral_add hV_t (integrable_const C0), integral_const, smul_eq_mul, hmass1_t, one_mul]
        linarith
      obtain ⟨hρ_t_int, _, _, _⟩ :=
        confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := (ν t).toHKMeasure) hV_t
      have hφ_t_le : φ_SHK (ν t) ≤ (confinedSHKG lam C0 K0 c : EReal) := by
        change confinedNegPowerEnergy m q V (ν t).toHKMeasure ≤ _
        unfold confinedNegPowerEnergy
        rw [ite_eq_left ⟨hV_t, hρ_t_int⟩, EReal.coe_le_coe_iff]
        have hIq_nn : 0 ≤ ∫ x, measureDensity (ν t).toHKMeasure m x ^ q ∂m :=
          integral_nonneg fun x ↦ Real.rpow_nonneg (measureDensity_nonneg _ m x) q
        exact (by linarith : ∫ x, V x ∂((ν t).toHKMeasure.toFiniteMeasure : Measure X) -
            ∫ x, measureDensity (ν t).toHKMeasure m x ^ q ∂m ≤
              4 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - C0).trans (le_max_right _ _)
      exact ⟨hdom_t, hV_t_le, hφ_t_le⟩
  refine ⟨hnonpos, hanti, fun c₁ c₂ hle ↦ max_le_max hle (by linarith), fun c ↦ le_max_left _ _,
    fun c ν hν h0 h1 t ht ↦ (harc c ν hν h0 h1 t ht).2.2, ?_⟩
  intro c ν hν h0 h1
  let Cst : ℝ := 8 * (c + max (-lam) 0 / 4 + max C0 0 + K0) - 2 * C0
  have hfin : ∀ t ∈ Icc (0 : ℝ) 1, (ν t).toHKMeasure ∈ dom φ_HK :=
    fun t ht ↦ (harc c ν hν h0 h1 t ht).1
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      rightDerivAtOne (fun r : ℝ ↦ φ_HK (HKMeasure.hkSpace.scale r (ν t).toHKMeasure)) ≤
        (Cst : EReal) := by
    intro t ht
    refine (confinedNegPowerEnergy_rightDerivAtOne_le m hq0 hq1 hW_pos hW_int (hfin t ht)).trans
      (EReal.coe_le_coe_iff.mpr ?_)
    have hV_le := (harc c ν hν h0 h1 t ht).2.1
    dsimp only [Cst]
    linarith
  have htr := tr_T1_HK SHKMeasure.sphere hlsc_hk hbot_hk hconv hν hfin hD
  exact htr.mono (min_le_right 0 (lam - Cst))

/-! ## Part 5: Continuous Sublevel Extension Engine on ALL of `SHKMeasure X` (`[on actual measures]`) -/

/-- `[on actual measures]` **Theorem 4.4(4) (Continuous locally-Lipschitz extension to ALL of `SHKMeasure X`).**
Any sublevel semigroup `S` of `confinedNegPowerEnergy m q V` on `dom` with rate
`confinedSHKLam lam C0 K0` extends uniquely to a continuous locally-Lipschitz semigroup `F` on ALL
of `SHKMeasure X` with instantaneous entry into `dom` and `O(1/t)` energy smoothing (via canonical
`Sec8.linear_sublevel_extension_unique`). -/
theorem confinedNegPowerEnergy_shk_linear_extension
    (m : Measure X) [SigmaFinite m] {q lam C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {S : ℝ → SHKMeasure X → SHKMeasure X}
    (hS : ∀ ν ∈ dom (fun η : SHKMeasure X ↦ confinedNegPowerEnergy m q V η.toHKMeasure),
      S 0 ν = ν ∧
        IsSublevelSolution (fun η : SHKMeasure X ↦ confinedNegPowerEnergy m q V η.toHKMeasure)
          (confinedSHKLam lam C0
            ((1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m))
          (fun t ↦ S t ν))
    (hsemi : ∀ ν ∈ dom (fun η : SHKMeasure X ↦ confinedNegPowerEnergy m q V η.toHKMeasure),
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) :
    let φ : SHKMeasure X → EReal := fun η ↦ confinedNegPowerEnergy m q V η.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    ∃ F : ℝ → SHKMeasure X → SHKMeasure X,
      IsLinearSublevelExtensionOn φ S F Set.univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
        ∀ t ≥ 0, Continuous (F t) ∧
          ∀ G : SHKMeasure X → SHKMeasure X, Continuous G →
            (∀ ν ∈ dom φ, G ν = S t ν) → G = F t := by
  intro φ K0
  have hbot : NeverBot φ := fun ν ↦ confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  have hlow : ∀ ν : SHKMeasure X, ((-C0 - K0 : ℝ) : EReal) ≤ φ ν :=
    confinedNegPowerEnergy_shk_ge_lower m hq0 hq1 hW_pos hW_int
  have hdense : Dense (dom φ) :=
    dense_dom_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  obtain ⟨hanti, hnonpos, hBnn, hlin⟩ := confinedSHKLam_rate_bounds lam C0 K0
  obtain ⟨F, hF⟩ := linear_sublevel_extension_unique hbot hlsc hlow
    (by norm_num : (0 : ℝ) < 8) hBnn hanti hnonpos hlin
    (fun ν hν ↦ (hS ν hν).1) (fun ν hν s hs t ht ↦ hsemi ν hν s t hs ht)
    (fun ν hν ↦ (hS ν hν).2)
  rw [hdense.closure_eq] at hF
  exact ⟨F, hF, fun _ ht ↦ hF.continuous_unique_map hdense (by norm_num : (0 : ℝ) < 8) ht⟩

/-- E6 (4.9). Given the finite-energy sublevel semigroup, every exact scheme
has the quarter-power error rate under the step restriction of Theorem 4.4(3). -/
theorem confinedNegPowerEnergy_shk_mm_rate [GeodesicSpace (SHKMeasure X)]
    (m : Measure X) [SigmaFinite m] {q lam C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconv : StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) lam) :
    let φ : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ := confinedSHKLam lam C0 K0
    ∀ {S : ℝ → SHKMeasure X → SHKMeasure X},
      (∀ y ∈ dom φ, S 0 y = y ∧ IsSublevelSolution φ κ (fun t ↦ S t y)) →
      (∀ y ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) y = S t (S s y)) →
      ∀ {x : SHKMeasure X} {c τ : ℝ}, φ x = (c : EReal) → 0 < τ → τ ≤ 1 →
      12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure X}, IsMMScheme φ τ U → U 0 = x →
      ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
        dist (S t x) (piecewiseConstant τ U t) ≤
          rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4) := by
  intro φ K0 κ S hS hsemi x c τ hc hτ hτ1 hsmall U hU hU0 T t ht
  have hdom : ∀ y ∈ sublevel φ c, y ∈ dom φ := fun _ hy ↦ sublevel_subset_dom φ c hy
  have hS0 : ∀ y ∈ sublevel φ c, S 0 y = y := fun y hy ↦ (hS y (hdom y hy)).1
  have hbase : ∀ y ∈ sublevel φ c, IsBaseSolution φ c (κ c) (fun t ↦ S t y) := by
    intro y hy
    apply (hS y (hdom y hy)).2.isBaseSolution
    rw [hS0 y hy]
    exact hy
  have hSL : SL φ κ (confinedSHKG lam C0 K0) :=
    confinedNegPowerEnergy_shk_SL m hq0 hq1 hV hW_pos hW_int hconv
  have hbot : NeverBot φ := fun ν ↦ confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  have hlower : ∀ y ∈ sublevel φ c, ((-C0 - K0 : ℝ) : EReal) ≤ φ y :=
    fun y _ ↦ confinedNegPowerEnergy_shk_ge_lower m hq0 hq1 hW_pos hW_int y
  exact sub_mm (φ := φ) (lamc := κ) (g := confinedSHKG lam C0 K0) (S := S)
    (x := x) (c := c) (m := -C0 - K0) (τ := τ) (U := U) (T := T) (t := t)
    hbot hlsc hSL hc hS0 (fun s t hs ht y hy ↦ hsemi y (hdom y hy) t s ht hs) hbase
    hlower hτ hτ1 hsmall hU hU0 ht

/-- The lower density estimate (4.10) passes from the finite-energy semigroup to
its continuous extension at each positive time. The finite-energy density
estimate is an explicit hypothesis. Positive-time restarts are sublevel solutions. -/
theorem confinedNegPowerEnergy_shk_extension_density_bound
    (m : Measure X) [SigmaFinite m] {q lam C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    let φ : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ := confinedSHKLam lam C0 K0
    let floor := fun (t : ℝ) (x : X) ↦
      (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))
    ∀ {S F : ℝ → SHKMeasure X → SHKMeasure X},
      IsLinearSublevelExtensionOn φ S F univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) →
      (∀ ν ∈ dom φ, IsSublevelSolution φ κ (fun t ↦ S t ν)) →
      (∀ ν ∈ dom φ, ∀ t > 0, ∀ᵐ x ∂m, floor t x ≤ measureDensity (S t ν).toHKMeasure m x) →
      ∀ ν : SHKMeasure X, ∀ t > 0,
        IsSublevelSolution φ κ (fun h ↦ F (t + h) ν) ∧
          ∀ᵐ x ∂m, floor t x ≤ measureDensity (F t ν).toHKMeasure m x := by
  intro φ K0 κ floor S F hF hS hbound ν t ht
  refine ⟨hF.shift_solution hS (mem_univ ν) ht, ?_⟩
  have hdense : Dense (dom φ) := dense_dom_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  have hmap := (hF.continuous_unique_map hdense (by norm_num : (0 : ℝ) < 8) ht.le).1
  have hmeas : Measurable (floor t) := by
    dsimp only [floor]
    fun_prop
  let D : Set (SHKMeasure X) := {η | ∀ᵐ x ∂m, floor t x ≤ measureDensity η.toHKMeasure m x}
  have hclosed : IsClosed ((F t) ⁻¹' D) := (shk_isClosed_density_lowerBound m hmeas).preimage hmap
  have hsub : dom φ ⊆ (F t) ⁻¹' D := by
    intro y hy
    change ∀ᵐ x ∂m, floor t x ≤ measureDensity (F t y).toHKMeasure m x
    rw [hF.agrees y hy t ht.le]
    exact hbound y hy t ht
  exact closure_minimal hsub hclosed (hdense ν)

end SHKTopologyAndJKO

/-! ## Part 6: Concrete Smooth Power Potentials `V(x) = α + β (1 + ‖x‖²)^{p/2}` on `(SHKMeasure E, SHK)` -/

section SmoothPowerSHK

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Concrete Proposition 4.1 + Theorem 4.4(3) on `(SHKMeasure E, SHK)` for
`V(x) = α + β (1 + ‖x‖²)^{p/2}` (`QRange`, `β > 0`, `p > d(1-q)/q`).**
Bundles exact `Sec8.SL` (with linear rate `confinedSHKLam (2 * α) (1 - α) K0`), compact energy
sublevels, dense finite-energy domain, and unconditional `∀ τ > 0` JKO step attainment. -/
theorem confinedNegPowerEnergy_smoothPower_shk_SL_and_mm
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let C0 : ℝ := 1 - α
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    Sec8.SL φ (confinedSHKLam (2 * α) C0 K0) (confinedSHKG (2 * α) C0 K0) ∧
      (∀ c : ℝ, IsCompact (sublevel φ c)) ∧
      Dense (dom φ) ∧
      ∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure E, ∃ ν : SHKMeasure E, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ := by
  intro V φ C0 K0
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_cont, hW_pos, hW_int⟩ :=
    smoothPower_shift_integrable m hq0 hq1 hβ hp (α := α) (C0 := 1 - α) (by linarith)
  have hconf : Tendsto V (cocompact E) atTop := smoothPower_tendsto_cocompact hβ hp_pos
  have hconv := confinedNegPowerEnergy_smoothPower_stronglyConvex m hr hβ hp (α := α)
  refine ⟨confinedNegPowerEnergy_shk_SL m hq0 hq1 hV_cont hW_pos hW_int hconv,
    fun c ↦ isCompact_confinedNegPowerEnergy_sublevel_shk m hq0 hq1 hV_cont hW_pos hW_int hconf c,
    dense_dom_confinedNegPowerEnergy_shk m hq0 hq1 hV_cont hW_pos hW_int,
    fun τ hτ ν₀ ↦ confinedNegPowerEnergy_shk_exists_mmStep m hq0 hq1 hV_cont hW_pos hW_int hconf hτ ν₀⟩

/-- `[on actual measures]` **Proposition 4.1(2) on EVERY closed ball `Metric.closedBall x₀ R` with
the `$R$-independent` functions `(confinedSHKLam lam C0 K0, confinedSHKG lam C0 K0)`.**
Uses the global `K0 = (1 - q) (2 q)^{q/(1-q)} ∫_E (V + C0)^{-q/(1-q)} dm` independently of `R`,
together with compact sublevels, dense domain, and unconditional `∀ τ > 0` JKO attainment on
`SHKMeasure (Metric.closedBall x₀ R)`. -/
theorem confinedNegPowerEnergy_closedBall_shk_SL_and_mm
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam C0 : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (x₀ : E) (R : ℝ) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    Sec8.SL φ_B (confinedSHKLam lam C0 K0) (confinedSHKG lam C0 K0) ∧
      (∀ c : ℝ, IsCompact (sublevel φ_B c)) ∧
      Dense (dom φ_B) ∧
      ∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ ν : SHKMeasure B, IsMMStep φ_B τ ν₀ ν ∧ ν ∈ dom φ_B := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro φ_B K0
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) := hV.continuous.comp continuous_subtype_val
  have hW_pos_B : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := fun x ↦ hW_pos x.1
  have hW_int_B : Integrable (fun x : B ↦ ((V ∘ (Subtype.val : B → E)) x + C0) ^ (-(q / (1 - q))))
      (m.comap (Subtype.val : B → E)) := by
    have hmap := map_comap_subtype_coe hB_meas m
    have hint_res : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) (m.restrict B) :=
      hW_int.integrableOn
    rw [← hmap] at hint_res
    exact (MeasurableEmbedding.subtype_coe hB_meas).integrable_map_iff.mp hint_res
  have hH_B : ConeHessianLowerBound B V lam := fun x _ v a ↦ hH x (mem_univ x) v a
  have hconv_B := confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R isOpen_univ (subset_univ B)
    hr hV.contDiffOn hH_B
  have hSL_B := confinedNegPowerEnergy_shk_SL (m.comap (Subtype.val : B → E)) hq0 hq1 hV_B
    hW_pos_B hW_int_B hconv_B
  let K0_B : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) *
    ∫ x : B, ((V ∘ (Subtype.val : B → E)) x + C0) ^ (-(q / (1 - q))) ∂(m.comap (Subtype.val : B → E))
  have hK0_le : K0_B ≤ K0 :=
    confinedWeight_subdomain_bound m hB_meas hq0 hq1 hW_pos hW_int
  obtain ⟨hanti, hnonpos, _, _⟩ := confinedSHKLam_rate_bounds lam C0 K0
  have hSL : Sec8.SL φ_B (confinedSHKLam lam C0 K0) (confinedSHKG lam C0 K0) := by
    refine ⟨hnonpos, hanti, fun c₁ c₂ hle ↦ max_le_max hle (by linarith), fun c ↦ le_max_left _ _,
      fun c ν hν h0 h1 s hs ↦ ?_, fun c ν hν h0 h1 ↦ ?_⟩
    · exact (hSL_B.energy_le c ν hν h0 h1 s hs).trans
        (EReal.coe_le_coe_iff.mpr (max_le_max le_rfl (by linarith)))
    · exact (hSL_B.convex c ν hν h0 h1).mono (min_le_min_left 0 (by linarith))
  have hconf_B : Tendsto (V ∘ (Subtype.val : B → E)) (cocompact B) atTop := by
    rw [cocompact_eq_bot]
    exact tendsto_bot
  refine ⟨hSL,
    fun c ↦ isCompact_confinedNegPowerEnergy_sublevel_shk (m.comap (Subtype.val : B → E)) hq0 hq1
      hV_B hW_pos_B hW_int_B hconf_B c,
    dense_dom_confinedNegPowerEnergy_shk (m.comap (Subtype.val : B → E)) hq0 hq1 hV_B hW_pos_B hW_int_B,
    fun τ hτ ν₀ ↦ confinedNegPowerEnergy_shk_exists_mmStep (m.comap (Subtype.val : B → E)) hq0 hq1
      hV_B hW_pos_B hW_int_B hconf_B hτ ν₀⟩

end SmoothPowerSHK

open EVIPaper.Sec6 EVIPaper.Sec7

section GlobalSHKExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **E6 Theorem 4.4(1)–(4): Global `SHK` ball exhaustion `R → ∞` on `(SHKMeasure E, SHK)`.**
Let `m` be a Haar measure on a finite-dimensional real inner product space `E`, `(finrank ℝ E, q) ∈ QRange`,
`V ∈ C²(E)` with `ConeHessianLowerBound Set.univ V lam`, polynomial confinement
`a₀ * ‖x‖ ^ p - B₀ ≤ V x` with `a₀ > 0` and `p > (finrank ℝ E) * (1 - q) / q`, shift `C0` with
`∀ x, 0 < V x + C0`, and a family `F R` (`R ≥ Rmin`) of intrinsic compact-ball sublevel `SHK` flows
of `confinedNegPowerEnergy` on `SHKMeasure (Metric.closedBall 0 R)` with `$R$-independent` curvature
rate `κ := confinedSHKLam lam C0 K0`. Set `β := min p (p * (q / (1 - q)) - finrank ℝ E) > 0`. Then:
1. **(Global sublevel `SHK` semigroup on `dom φ`)** There is a unique semigroup `S` on `dom φ` whose
   trajectories are `IsSublevelSolution φ κ`, with sublevel contraction `exp (-κ c * t)`, monotone
   energy, and base-solution uniqueness;
2. **(Exact polynomial ball-exhaustion rate `(4.8)`)** For every `R₀ : ℝ`, every `ν₀ ∈ dom φ`
   supported in `closedBall 0 R₀`, and every `T > 0`, there exist `C₂ ≥ 0` and `R₁ ≥ max R₀ 1` such
   that `dist (extendFlow SHKMeasure.extend (F R) t ν₀) (S t ν₀) ≤ C₂ * R ^ (-(β / 6))` for all
   `R ≥ R₁` and `t ∈ Icc 0 T`;
3. **(Exact `SHK` JKO attainment for all `τ > 0` and `O(τ^{1/4})` MM rate `(4.9)`)** Exact minimisers
   exist for every `τ > 0` and every `ν₀ : SHKMeasure E`, and every exact MM scheme from `ν₀` with
   `φ ν₀ = c`, `0 < τ ≤ 1`, `12 * (-κ c) * τ ≤ 1` satisfies `(4.9)`;
4. **(Continuous locally-Lipschitz extension to ALL of `SHKMeasure E` and passage of universal
   instant creation `(4.10)`)** `S` extends uniquely to a continuous locally-Lipschitz semigroup
   `F_ext` on ALL of `SHKMeasure E` (`IsLinearSublevelExtensionOn φ S F_ext univ (-C0 - K0) 8
   (confinedSHKLinearIntercept lam C0)`), with every positive-time restart a sublevel solution; and
   whenever the compact-ball flows `F R` satisfy the `$R$-independent` instant-creation floor `(4.10)`
   on each `closedBall 0 R`, both `S` on `dom φ` and `F_ext` on ALL of `SHKMeasure E` obey `(4.10)`
   `m`-a.e. on `E` for all `t > 0`. -/
theorem confinedNegPowerEnergy_global_shk_exhaustion
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (F : (R : ℝ) → ℝ → SHKMeasure (Metric.closedBall (0 : E) R) →
      SHKMeasure (Metric.closedBall (0 : E) R))
    (hF : ∀ R : ℝ, Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let φ_B : SHKMeasure B → EReal := fun ν ↦
        confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
      let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
      ∀ ν ∈ dom φ_B, F R 0 ν = ν ∧
        IsSublevelSolution φ_B (confinedSHKLam lam C0 K0) (fun t : ℝ ↦ F R t ν)) :
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ : ℝ → ℝ := confinedSHKLam lam C0 K0
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    let floor : ℝ → E → ℝ := fun t x ↦ (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))
    0 < β ∧
    ∃ (S F_ext : ℝ → SHKMeasure E → SHKMeasure E),
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ c, ∀ ν₁ ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure E, IsBaseSolution φ c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → SHKMeasure E → SHKMeasure E,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ R₀ : ℝ, ∀ ν₀ ∈ dom φ,
        (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
        ∀ T : ℝ, 0 < T →
          ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
            ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
              dist (extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t ν₀)
                (S t ν₀) ≤ C₂ * R ^ (-(β / 6))) ∧
      (∀ τ : ℝ, 0 < τ → ∀ ν₀ : SHKMeasure E, ∃ ν : SHKMeasure E, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ) ∧
      (∀ {x : SHKMeasure E} {c τ : ℝ}, φ x = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure E}, IsMMScheme φ τ U → U 0 = x →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t x) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4)) ∧
      IsLinearSublevelExtensionOn φ S F_ext Set.univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
      (∀ t ≥ 0, Continuous (F_ext t) ∧
        ∀ G : SHKMeasure E → SHKMeasure E, Continuous G →
          (∀ ν ∈ dom φ, G ν = S t ν) → G = F_ext t) ∧
      ((∀ R : ℝ, Rmin ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          ∀ ν : SHKMeasure B,
            ν.toHKMeasure ∈ dom (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E))) →
            ∀ t > 0, ∀ᵐ x : B ∂(m.comap (Subtype.val : B → E)),
              floor t x.1 ≤ measureDensity (F R t ν).toHKMeasure (m.comap (Subtype.val : B → E)) x) →
        ∀ ν : SHKMeasure E, ∀ t > 0,
          IsSublevelSolution φ κ (fun h ↦ F_ext (t + h) ν) ∧
            ∀ᵐ x ∂m, floor t x ≤ measureDensity (F_ext t ν).toHKMeasure m x) := by
  intro φ K0 κ β floor
  let d : ℕ := Module.finrank ℝ E
  let r : ℝ := q / (1 - q)
  obtain ⟨hd, hq0, hq1, _⟩ := qRange_admissible_params hr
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
  have hβ_pos : 0 < β := lt_min hp_pos (sub_pos.mpr hdr)
  have hβ_le_p : β ≤ p := min_le_left _ _
  have hβ_le_prd : β ≤ p * r - (d : ℝ) := min_le_right _ _
  have hV_cont : Continuous V := hV.continuous
  have hconf : Tendsto V (cocompact E) atTop :=
    tendsto_cocompact_of_power_growth ha₀ hp_pos hgrow
  have hW_conf : Tendsto (fun x : E ↦ V x + C0) (cocompact E) atTop :=
    hconf.atTop_add tendsto_const_nhds
  obtain ⟨c_min, hcmin_pos, hW_lo⟩ :=
    exists_pos_lower_bound_of_tendsto_atTop (hV_cont.add continuous_const) hW_pos hW_conf
  have hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    integrable_power_weight_of_growth (B₀ := B₀ - C0) m hq0 hq1 hcmin_pos ha₀ hp
      (hV_cont.add continuous_const).aestronglyMeasurable (fun x ↦ hW_lo x)
      (fun x ↦ by linarith [hgrow x])
  have hbot : NeverBot φ := fun ν ↦ confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV_cont hW_pos hW_int
  have hconv : StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) lam :=
    confinedNegPowerEnergy_stronglyGeodesicallyConvex m hr hV hH hW_pos hW_int
  have hSL : SL φ κ (confinedSHKG lam C0 K0) :=
    confinedNegPowerEnergy_shk_SL m hq0 hq1 hV_cont hW_pos hW_int hconv
  -- Shifted energy `φ_M := φ + M ≥ 1 > 0` so `(4.11)` becomes multiplicative with `Kt = 4`
  let M : ℝ := C0 + K0 + max (-C0) 0 + 1
  let φ_M : SHKMeasure E → EReal := fun ν ↦ φ ν + (M : EReal)
  let κ_M : ℝ → ℝ := fun c ↦ κ (c - M)
  let g_M : ℝ → ℝ := fun c ↦ confinedSHKG lam C0 K0 (c - M) + M
  have hφM_ge1 : ∀ ν : SHKMeasure E, (1 : EReal) ≤ φ_M ν := fun ν ↦ by
    have hlow := confinedNegPowerEnergy_shk_ge_lower m hq0 hq1 hW_pos hW_int ν
    have hadd : ((-C0 - K0 : ℝ) : EReal) + (M : EReal) ≤ φ ν + (M : EReal) :=
      add_le_add hlow le_rfl
    have hge : (1 : EReal) ≤ ((-C0 - K0 : ℝ) : EReal) + (M : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_one, EReal.coe_le_coe_iff]
      dsimp only [M, K0]
      linarith [le_max_right (-C0) 0]
    exact hge.trans hadd
  have hφM_nonneg : ∀ ν : SHKMeasure E, 0 ≤ φ_M ν := fun ν ↦
    (EReal.coe_nonneg.mpr zero_le_one).trans (hφM_ge1 ν)
  have hlsc_M : LowerSemicontinuous φ_M :=
    LowerSemicontinuous.add' hlsc continuous_const.lowerSemicontinuous
      fun _ ↦ EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hSL_M : SL φ_M κ_M g_M := sl_add_coe hbot hSL M
  -- Exterior growth radius and dyadic tail decay
  obtain ⟨hf_int, C_tail, R_tail, hC_tail_nn, hR_tail_ge1, hR_tail_prop, htail_decay⟩ :=
    setIntegral_exterior_power_weight_le m hq0 hq1 ha₀ hp hV_cont.aestronglyMeasurable hgrow
  obtain ⟨R_grow, hR_grow_ge1, hR_grow_prop⟩ :=
    exists_exterior_growth_radius (C0 := C0) ha₀ hp_pos hgrow
  let R_V : ℝ := max R_tail R_grow
  have hR_V_ge1 : 1 ≤ R_V := hR_tail_ge1.trans (le_max_left _ _)
  let R_base : ℝ := max (max Rmin R_V) 1
  have hR_base_ge1 : 1 ≤ R_base := le_max_right _ _
  have hR_base_min : Rmin ≤ R_base := (le_max_left _ _).trans (le_max_left _ _)
  have hR_base_V : R_V ≤ R_base := (le_max_right _ _).trans (le_max_left _ _)
  -- Radius reparametrization `R_of u = (max u 0) ^ (1 / β)`
  let R_of : ℝ → ℝ := fun u ↦ (max u 0) ^ (1 / β)
  have hR_of_mono : Monotone R_of := fun u₁ u₂ hu ↦
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 hu) (by positivity)
  have hR_of_pow : ∀ R : ℝ, 0 ≤ R → R_of (R ^ β) = R := fun R hR ↦ by
    dsimp only [R_of]
    rw [max_eq_left (Real.rpow_nonneg hR β), ← Real.rpow_mul hR,
      mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
  have hR_of_ge_one_pow_neg : ∀ u : ℝ, 1 ≤ u → R_of u ^ (-β) = 1 / u := fun u hu ↦ by
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    dsimp only [R_of]
    rw [max_eq_left hu_pos.le, ← Real.rpow_mul hu_pos.le,
      show (1 / β) * (-β) = (-1 : ℝ) by field_simp [hβ_pos.ne'],
      Real.rpow_neg_one, one_div]
  have hR_of_ge1 : ∀ u : ℝ, 1 ≤ u → 1 ≤ R_of u := fun u hu ↦ by
    dsimp only [R_of]
    rw [max_eq_left (zero_le_one.trans hu)]
    exact Real.one_le_rpow hu (by positivity)
  have hR_of_tendsto : Tendsto R_of atTop atTop := by
    rw [tendsto_atTop]
    intro N
    refine eventually_atTop.mpr ⟨(max N 0) ^ β, fun u hu ↦ ?_⟩
    calc
      N ≤ max N 0 := le_max_left _ _
      _ = R_of ((max N 0) ^ β) := (hR_of_pow (max N 0) (le_max_right _ _)).symm
      _ ≤ R_of u := hR_of_mono hu
  let u_min : ℝ := R_base ^ β
  have hu_min_ge1 : 1 ≤ u_min := Real.one_le_rpow hR_base_ge1 hβ_pos.le
  have hR_of_umin : ∀ u : ℝ, u_min ≤ u → R_base ≤ R_of u := fun u hu ↦ by
    calc
      R_base = R_of u_min := (hR_of_pow R_base (zero_le_one.trans hR_base_ge1)).symm
      _ ≤ R_of u := hR_of_mono hu
  have hball_eq_height (R : ℝ) : hkExhaustionSet (fun x : E ↦ ‖x‖) R = Metric.closedBall (0 : E) R := by
    ext x
    simp [hkExhaustionSet, Metric.mem_closedBall, dist_zero_right]
  let c_q : ℝ := (1 - q) * q ^ r
  have hc_q_nn : 0 ≤ c_q := by dsimp only [c_q]; positivity
  -- Helper lemmas shared by `SubExhaustion` fields
  let XR_u : ℝ → Set (SHKMeasure E) := fun u ↦
    {ν : SHKMeasure E | (ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ = 0}
  let P_u : ℝ → SHKMeasure E → SHKMeasure E := fun u ν ↦
    shkExhaustionTrunc (g := fun x : E ↦ ‖x‖) continuous_norm.measurable (0 : E) (R_of u) ν
  let tail_u : ℝ → SHKMeasure E → ℝ := fun u ν ↦
    ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
      c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m
  have htail_nn : ∀ u ν, 0 ≤ tail_u u ν := fun u ν ↦
    add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
        fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _))
  have htail_tendsto : ∀ ν : SHKMeasure E, Tendsto (fun u : ℝ ↦ tail_u u ν) atTop (𝓝 0) := by
    intro ν
    have h1 : Tendsto (fun u : ℝ ↦
        ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal)
        atTop (𝓝 0) := by
      have ht := (tendsto_hkExhaustionTail (X := E) continuous_norm.measurable ν.toHKMeasure).comp
        hR_of_tendsto
      refine ht.congr fun u ↦ ?_
      change (ν.toProbabilityMeasure : Measure E).real (hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u))ᶜ = _
      rw [hball_eq_height, Measure.real]
    have h2 : Tendsto (fun u : ℝ ↦
        c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m)
        atTop (𝓝 0) := by
      have hup : Tendsto (fun u : ℝ ↦ c_q * (C_tail * (R_of u) ^ (-(p * r - (d : ℝ))))) atTop (𝓝 0) := by
        have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hdr)).comp hR_of_tendsto
        have hmul := (hpow.const_mul C_tail).const_mul c_q
        simpa only [Function.comp_def, mul_zero] using hmul
      refine squeeze_zero' (Eventually.of_forall fun u ↦
        mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
          fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _)) ?_ hup
      filter_upwards [eventually_ge_atTop u_min] with u hu
      have hR_tail_le : R_tail ≤ R_of u :=
        (le_max_left _ _).trans (hR_base_V.trans (hR_of_umin u hu))
      exact mul_le_mul_of_nonneg_left (htail_decay (R_of u) hR_tail_le) hc_q_nn
    simpa only [tail_u, add_zero] using h1.add h2
  have hP_mem : ∀ u : ℝ, u_min ≤ u → ∀ ν : SHKMeasure E, P_u u ν ∈ XR_u u := by
    intro u hu ν
    have h0_le : ‖(0 : E)‖ ≤ R_of u := by
      rw [norm_zero]
      exact zero_le_one.trans (hR_base_ge1.trans (hR_of_umin u hu))
    have hm := shkExhaustionTrunc_mem (g := fun x : E ↦ ‖x‖) continuous_norm.measurable (0 : E) h0_le ν
    change ((P_u u ν).toProbabilityMeasure : Measure E) (hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u))ᶜ = 0 at hm
    rwa [hball_eq_height] at hm
  have htrunc_dist : ∀ u : ℝ, u_min ≤ u → ∀ ν : SHKMeasure E,
      dist (P_u u ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 * tail_u u ν := by
    intro u _ ν
    have hterm2_nn : 0 ≤ c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m :=
      mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
        fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _)
    by_cases hlt : shkExhaustionTail (fun x : E ↦ ‖x‖) (R_of u) ν < 1
    · have htr := shkExhaustionTrunc_of_tail_lt_one (g := fun x : E ↦ ‖x‖)
        continuous_norm.measurable (0 : E) (R_of u) ν hlt
      have hd := Sec2.prelim_eq_truncSHK ν (measurableSet_le continuous_norm.measurable measurable_const)
        ((shkExhaustionTail_lt_one_iff (fun x : E ↦ ‖x‖) (R_of u) ν).mp hlt)
      have hdist : dist (P_u u ν) ν ≤ Real.pi / 2 * Real.sqrt
          (((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal) := by
        dsimp only [P_u]
        rw [htr, dist_comm]
        exact (hd.1.trans hd.2).trans_eq (by rw [← hball_eq_height]; rfl)
      have hsq : dist (P_u u ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 *
          ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal := by
        calc
          dist (P_u u ν) ν ^ 2
              ≤ (Real.pi / 2 * Real.sqrt (((ν.toProbabilityMeasure : Measure E)
                  (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal)) ^ 2 :=
                pow_le_pow_left₀ dist_nonneg hdist 2
          _ = (Real.pi / 2) ^ 2 * ((ν.toProbabilityMeasure : Measure E)
                (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal := by
                rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hle : ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
          tail_u u ν := by dsimp only [tail_u]; linarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    · have ha_eq1 : ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal = 1 := by
        have h1 := le_antisymm (shkExhaustionTail_le_one (fun x : E ↦ ‖x‖) (R_of u) ν) (le_of_not_gt hlt)
        change ((ν.toProbabilityMeasure : Measure E) (hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u))ᶜ).toReal = 1 at h1
        rwa [hball_eq_height] at h1
      have hle : (1 : ℝ) ≤ tail_u u ν := by dsimp only [tail_u]; linarith
      have hd_pi : dist (P_u u ν) ν ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two _ _
      calc
        dist (P_u u ν) ν ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hd_pi 2
        _ = (Real.pi / 2) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (Real.pi / 2) ^ 2 * tail_u u ν := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have htrunc_energy : ∀ u : ℝ, u_min ≤ u → ∀ ν ∈ dom φ_M, tail_u u ν ≤ 1 / 2 →
      φ_M (P_u u ν) ≤ (((1 + 4 * tail_u u ν) * (φ_M ν).toReal : ℝ) : EReal) := by
    intro u hu ν hν hhalf
    have hν_dom : ν ∈ dom φ := add_coe_lt_top_iff.mp hν
    have hterm2_nn : 0 ≤ c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m :=
      mul_nonneg hc_q_nn (setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl
        fun x _ ↦ Real.rpow_nonneg (zero_le_one.trans (le_max_right (V x) 1)) _)
    have ha_le : ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤ 1 / 2 := by
      dsimp only [tail_u] at hhalf
      linarith
    have hR_tail_le : R_tail ≤ R_of u :=
      (le_max_left _ _).trans (hR_base_V.trans (hR_of_umin u hu))
    have hV_ge1 : ∀ x ∈ (Metric.closedBall (0 : E) (R_of u))ᶜ, 1 ≤ V x := fun x hx ↦ by
      have hgt : R_of u < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact (hR_tail_prop x (hR_tail_le.trans hgt.le)).1
    have hV_pos_c : ∀ x ∈ (Metric.closedBall (0 : E) (R_of u))ᶜ, 0 < V x := fun x hx ↦
      zero_lt_one.trans_le (hV_ge1 x hx)
    have heq_on : Set.EqOn (fun x : E ↦ V x ^ (-r)) (fun x : E ↦ (max (V x) 1) ^ (-r))
        (Metric.closedBall (0 : E) (R_of u))ᶜ := fun x hx ↦ by
      dsimp only
      rw [max_eq_left (hV_ge1 x hx)]
    have hW_c_int : IntegrableOn (fun x : E ↦ V x ^ (-r)) (Metric.closedBall (0 : E) (R_of u))ᶜ m :=
      hf_int.integrableOn.congr_fun heq_on.symm Metric.isClosed_closedBall.measurableSet.compl
    have hlt1 : shkExhaustionTail (fun x : E ↦ ‖x‖) (R_of u) ν < 1 := by
      change ((ν.toProbabilityMeasure : Measure E) (hkExhaustionSet (fun x : E ↦ ‖x‖) (R_of u))ᶜ).toReal < 1
      rw [hball_eq_height]
      linarith
    have hP_eq : P_u u ν = ν.normalizedRestrict Metric.isClosed_closedBall.measurableSet
        (by
          have h1 : ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal <
              (1 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_one]; linarith
          exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mp h1) := by
      dsimp only [P_u]
      rw [shkExhaustionTrunc_of_tail_lt_one (g := fun x : E ↦ ‖x‖) continuous_norm.measurable (0 : E) (R_of u) ν hlt1]
      have hnorm_congr : ∀ {s₁ s₂ : Set E} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
          (ht₁ : (ν.toProbabilityMeasure : Measure E) s₁ᶜ < 1)
          (ht₂ : (ν.toProbabilityMeasure : Measure E) s₂ᶜ < 1),
          s₁ = s₂ → ν.normalizedRestrict hs₁ ht₁ = ν.normalizedRestrict hs₂ ht₂ := by
        rintro _ _ _ _ _ _ rfl
        rfl
      exact hnorm_congr _ _ _ _ (hball_eq_height (R_of u))
    obtain ⟨_, hnr⟩ := confinedNegPowerEnergy_normalizedRestrict_le m hq0 hq1 hW_pos hW_int
      Metric.isClosed_closedBall.measurableSet hV_pos_c hW_c_int hν_dom ha_le
    rw [← hP_eq] at hnr
    have hint_eq : ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, V x ^ (-r) ∂m =
        ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet.compl heq_on
    rw [hint_eq] at hnr
    have hφM_val : (φ_M ν).toReal = (φ ν).toReal + M := toReal_add_coe hν_dom.ne (hbot ν) M
    have hφM_ge1_real : 1 ≤ (φ_M ν).toReal := by
      have h1 := EReal.toReal_le_toReal (hφM_ge1 ν) (EReal.coe_ne_bot 1) hν.ne
      simpa only [EReal.toReal_one] using h1
    have h2D_le : 2 * ((φ ν).toReal + C0 + K0) + max (-C0) 0 ≤ 2 * (φ_M ν).toReal := by
      rw [hφM_val]
      dsimp only [M]
      linarith [le_max_right (-C0) 0]
    have hadd_M : φ_M (P_u u ν) ≤
        (((φ_M ν).toReal + (2 * (2 * ((φ ν).toReal + C0 + K0) + max (-C0) 0) *
          ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m) : ℝ) : EReal) := by
      have h1 : φ_M (P_u u ν) ≤ φ ν + ((2 * (2 * ((φ ν).toReal + C0 + K0) + max (-C0) 0) *
          ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m : ℝ) : EReal) +
          (M : EReal) := add_le_add hnr le_rfl
      rw [← coe_toReal_of_mem_dom hbot hν_dom, ← EReal.coe_add, ← EReal.coe_add] at h1
      refine h1.trans_eq ?_
      congr 1
      rw [EReal.toReal_coe, hφM_val]
      ring
    refine hadd_M.trans (EReal.coe_le_coe_iff.mpr ?_)
    have ha_nn : 0 ≤ ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal :=
      ENNReal.toReal_nonneg
    have h1 : 2 * (2 * ((φ ν).toReal + C0 + K0) + max (-C0) 0) *
        ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
        4 * (φ_M ν).toReal *
          ((ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal := by
      have := mul_le_mul_of_nonneg_right (by linarith : 2 * (2 * ((φ ν).toReal + C0 + K0) + max (-C0) 0) ≤ 4 * (φ_M ν).toReal) ha_nn
      exact this
    have h2 : c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m ≤
        4 * (φ_M ν).toReal *
          (c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 4 * (φ_M ν).toReal) hterm2_nn
      linarith
    dsimp only [tail_u]
    linarith
  have hflow_u : ∀ u : ℝ, u_min ≤ u → ∀ ν ∈ XR_u u ∩ dom φ_M,
      extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u))) (F (R_of u)) 0 ν = ν ∧
        IsSublevelSolution (restrictTo φ_M (XR_u u)) κ_M
          (fun t : ℝ ↦ extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u))) (F (R_of u)) t ν) := by
    intro u hu ν hν
    have hRu_min : Rmin ≤ R_of u := hR_base_min.trans (hR_of_umin u hu)
    let B : Set E := Metric.closedBall (0 : E) (R_of u)
    let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u)).completeSpace_coe
    let _ := sigmaFinite_subdomainReference
      (Metric.isClosed_closedBall (x := (0 : E)) (ε := R_of u)).measurableSet m
    have hFu := hF (R_of u) hRu_min
    dsimp only at hFu
    have heq_φ : (fun η : SHKMeasure B ↦
        confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) η.toHKMeasure) =
        φ ∘ (SHKMeasure.extend (s := B)) := by
      funext η
      have hhk : (SHKMeasure.extend (s := B) η).toHKMeasure = HKMeasure.extend η.toHKMeasure := by
        apply HKMeasure.equiv.injective
        apply FiniteMeasure.toMeasure_injective
        rfl
      change confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) η.toHKMeasure =
        confinedNegPowerEnergy m q V (SHKMeasure.extend (s := B) η).toHKMeasure
      rw [hhk]
      exact (confinedNegPowerEnergy_extend m Metric.isClosed_closedBall.measurableSet hq0 V η.toHKMeasure).symm
    rw [heq_φ] at hFu
    have htrans := sublevelFlow_extendFlow (SHKMeasure.isometry_extend Metric.isClosed_closedBall.measurableSet) hFu
    have hrange : range (SHKMeasure.extend (s := B)) = XR_u u :=
      SHKMeasure.range_extend Metric.isClosed_closedBall.measurableSet
    have hν_in : ν ∈ range (SHKMeasure.extend (s := B)) ∩ dom φ :=
      ⟨hrange.symm ▸ hν.1, add_coe_lt_top_iff.mp hν.2⟩
    obtain ⟨h0, hsub_sol⟩ := htrans ν hν_in
    rw [hrange] at hsub_sol
    have hrest_eq : restrictTo φ_M (XR_u u) = fun x ↦ restrictTo φ (XR_u u) x + (M : EReal) := by
      funext x
      by_cases hx : x ∈ XR_u u
      · simp [restrictTo, hx, φ_M]
      · simp [restrictTo, hx]
    have hA_closed : IsClosed (XR_u u) :=
      (FiniteMeasureOps.isClosed_concentrated Metric.isClosed_closedBall).preimage
        (HKMeasure.continuous_toFiniteMeasure.comp SHKMeasure.lipschitzWith_toHKMeasure.continuous)
    refine ⟨h0, ?_⟩
    rw [hrest_eq]
    exact (isSublevelSolution_add_coe_iff (neverBot_restrictTo hbot (XR_u u))
      (lowerSemicontinuous_restrictTo hlsc hA_closed)).mpr hsub_sol
  -- Build canonical `SubExhaustion φ_M κ_M`
  let SubExh : SubExhaustion φ_M κ_M := {
    XR := XR_u
    S := fun u ↦ extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u))) (F (R_of u))
    P := P_u
    tail := tail_u
    core := ⋃ R : ℝ, {ν : SHKMeasure E |
      (ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R)ᶜ = 0} ∩ dom φ_M
    Rmin := u_min
    δ := Real.pi / 2
    Kt := 4
    Kt_nonneg := by norm_num
    nonneg := hφM_nonneg
    closed := fun u ↦
      (FiniteMeasureOps.isClosed_concentrated Metric.isClosed_closedBall).preimage
        (HKMeasure.continuous_toFiniteMeasure.comp SHKMeasure.lipschitzWith_toHKMeasure.continuous)
    mono := fun u₁ u₂ hu ν hν ↦
      measure_mono_null (compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (hR_of_mono hu))) hν
    flow := hflow_u
    P_mem := hP_mem
    tail_nonneg := htail_nn
    tail_tendsto := htail_tendsto
    trunc_dist := htrunc_dist
    trunc_energy := htrunc_energy
    core_dom := by
      rintro ν hν
      obtain ⟨_, _, h2⟩ := mem_iUnion.mp hν
      exact h2
    core_supp := by
      rintro ν hν
      obtain ⟨R, hsupp, _⟩ := mem_iUnion.mp hν
      let R' : ℝ := max R R_base
      have hR'_ge1 : 1 ≤ R' := hR_base_ge1.trans (le_max_right _ _)
      refine ⟨R' ^ β, Real.rpow_le_rpow (zero_le_one.trans hR_base_ge1) (le_max_right _ _) hβ_pos.le, ?_⟩
      change (ν.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of (R' ^ β)))ᶜ = 0
      rw [hR_of_pow R' (zero_le_one.trans hR'_ge1)]
      exact measure_mono_null (compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (le_max_left R R_base))) hsupp
    tight := by
      intro u₀ hu₀ ν₀ hν₀ T _
      have hν₀_domM : ν₀ ∈ dom φ_M := by
        obtain ⟨_, _, h2⟩ := mem_iUnion.mp hν₀.1
        exact h2
      have hν₀_dom : ν₀ ∈ dom φ := add_coe_lt_top_iff.mp hν₀_domM
      let D₀ : ℝ := max ((φ ν₀).toReal + C0 + K0) 0
      let C₁ : ℝ := 2 * D₀ / (a₀ / 2) + c_q * C_tail
      have hC₁_nn : 0 ≤ C₁ := by
        dsimp only [C₁, D₀]
        exact add_nonneg (div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity))
          (mul_nonneg hc_q_nn hC_tail_nn)
      refine ⟨C₁, u₀, hC₁_nn, le_rfl, hu_min_ge1.trans hu₀, fun u u' hu hu' t ht ↦ ?_⟩
      have hu'_ge : u₀ ≤ u' := hu.trans hu'
      have hν₀_in' : ν₀ ∈ XR_u u' ∩ dom φ_M :=
        ⟨measure_mono_null (compl_subset_compl.mpr
          (Metric.closedBall_subset_closedBall (hR_of_mono hu'_ge))) hν₀.2, hν₀_domM⟩
      obtain ⟨h0_u', hsol_u'⟩ := hflow_u u' (hu₀.trans hu'_ge) ν₀ hν₀_in'
      let ν_t : SHKMeasure E :=
        extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (R_of u'))) (F (R_of u')) t ν₀
      have hen_M : restrictTo φ_M (XR_u u') ν_t ≤ restrictTo φ_M (XR_u u') ν₀ := by
        have h1 := hsol_u'.energy_le t ht.1
        rwa [h0_u'] at h1
      rw [restrictTo_of_mem hν₀_in'.1] at hen_M
      have hνt_XR : ν_t ∈ XR_u u' := by
        by_contra hnot
        have htop : restrictTo φ_M (XR_u u') ν_t = ⊤ := by simp [restrictTo, hnot]
        rw [htop] at hen_M
        exact (not_le_of_gt hν₀_domM) hen_M
      rw [restrictTo_of_mem hνt_XR] at hen_M
      have hφ_le : φ ν_t ≤ φ ν₀ := (EReal.addLECancellable_coe M).add_le_add_iff_right.mp hen_M
      have hνt_dom : ν_t ∈ dom φ := lt_of_le_of_lt hφ_le hν₀_dom
      have hVt_int : Integrable V (ν_t.toHKMeasure.toFiniteMeasure : Measure E) :=
        (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int ν_t.toHKMeasure).mp hνt_dom
      have hWt_int : Integrable (fun x : E ↦ V x + C0) (ν_t.toProbabilityMeasure : Measure E) :=
        hVt_int.add (integrable_const C0)
      obtain ⟨_, _, _, hcoerc_t⟩ :=
        confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := ν_t.toHKMeasure) hVt_int
      have hmass1 : (ν_t.toHKMeasure.toFiniteMeasure : Measure E).real Set.univ = 1 := by
        change ((ν_t.toProbabilityMeasure : Measure E) Set.univ).toReal = 1
        rw [measure_univ, ENNReal.toReal_one]
      rw [hmass1, mul_one] at hcoerc_t
      have hφt_real : (φ ν_t).toReal ≤ (φ ν₀).toReal :=
        EReal.toReal_le_toReal hφ_le (hbot ν_t) hν₀_dom.ne
      have hWt_bound : ∫ x, (V x + C0) ∂(ν_t.toProbabilityMeasure : Measure E) ≤ 2 * D₀ := by
        have hcoerc_t' : (1 / 2) * ∫ x, (V x + C0) ∂(ν_t.toProbabilityMeasure : Measure E) ≤
            (φ ν_t).toReal + C0 + K0 := hcoerc_t
        have h1 : (1 / 2) * ∫ x, (V x + C0) ∂(ν_t.toProbabilityMeasure : Measure E) ≤ D₀ := by
          have hD : (φ ν₀).toReal + C0 + K0 ≤ D₀ := le_max_left _ _
          linarith
        linarith
      have hu_ge1 : 1 ≤ u := (hu_min_ge1.trans hu₀).trans hu
      have hRu_ge1 : 1 ≤ R_of u := hR_of_ge1 u hu_ge1
      have hRu_pos : 0 < R_of u := zero_lt_one.trans_le hRu_ge1
      have hRu_V : R_V ≤ R_of u := hR_base_V.trans (hR_of_umin u (hu₀.trans hu))
      have hRu_tail : R_tail ≤ R_of u := (le_max_left _ _).trans hRu_V
      have hRu_grow : R_grow ≤ R_of u := (le_max_right _ _).trans hRu_V
      have hmarkov : ((a₀ / 2) * (R_of u) ^ p) *
          ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤ 2 * D₀ := by
        have hconst : ((a₀ / 2) * (R_of u) ^ p) *
            ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal =
            ∫ _ in (Metric.closedBall (0 : E) (R_of u))ᶜ, ((a₀ / 2) * (R_of u) ^ p)
              ∂(ν_t.toProbabilityMeasure : Measure E) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        rw [hconst]
        calc
          ∫ _ in (Metric.closedBall (0 : E) (R_of u))ᶜ, ((a₀ / 2) * (R_of u) ^ p)
              ∂(ν_t.toProbabilityMeasure : Measure E)
              ≤ ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (V x + C0)
                  ∂(ν_t.toProbabilityMeasure : Measure E) := by
                refine setIntegral_mono_on (integrable_const _).integrableOn hWt_int.integrableOn
                  Metric.isClosed_closedBall.measurableSet.compl fun x hx ↦ ?_
                have hgt : R_of u < ‖x‖ := by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hx
                calc
                  (a₀ / 2) * (R_of u) ^ p ≤ (a₀ / 2) * ‖x‖ ^ p :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRu_pos.le hgt.le hp_pos.le) (by positivity)
                  _ ≤ V x + C0 := (hR_grow_prop x (hRu_grow.trans hgt.le)).2.2
          _ ≤ ∫ x, (V x + C0) ∂(ν_t.toProbabilityMeasure : Measure E) :=
                setIntegral_le_integral hWt_int (Eventually.of_forall fun x ↦ (hW_pos x).le)
          _ ≤ 2 * D₀ := hWt_bound
      have hterm1 :
          ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
            (2 * D₀ / (a₀ / 2)) / u := by
        have hcoeff_pos : 0 < (a₀ / 2) * (R_of u) ^ p := by positivity
        have h1 : ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal ≤
            2 * D₀ / ((a₀ / 2) * (R_of u) ^ p) := by
          rw [le_div_iff₀ hcoeff_pos, mul_comm]
          exact hmarkov
        have h2 : 2 * D₀ / ((a₀ / 2) * (R_of u) ^ p) = (2 * D₀ / (a₀ / 2)) * (R_of u) ^ (-p) := by
          rw [Real.rpow_neg hRu_pos.le, div_mul_eq_div_div, div_eq_mul_inv]
        have h3 : (R_of u) ^ (-p) ≤ 1 / u :=
          (Real.rpow_le_rpow_of_exponent_le hRu_ge1 (neg_le_neg hβ_le_p)).trans_eq
            (hR_of_ge_one_pow_neg u hu_ge1)
        rw [h2] at h1
        have hD_nn : 0 ≤ 2 * D₀ / (a₀ / 2) :=
          div_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (by positivity)
        calc
          ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal
              ≤ (2 * D₀ / (a₀ / 2)) * (R_of u) ^ (-p) := h1
          _ ≤ (2 * D₀ / (a₀ / 2)) * (1 / u) := mul_le_mul_of_nonneg_left h3 hD_nn
          _ = (2 * D₀ / (a₀ / 2)) / u := by ring
      have hterm2 :
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m ≤
            (c_q * C_tail) / u := by
        have h1 := mul_le_mul_of_nonneg_left (htail_decay (R_of u) hRu_tail) hc_q_nn
        have h2 : (R_of u) ^ (-(p * r - (d : ℝ))) ≤ 1 / u :=
          (Real.rpow_le_rpow_of_exponent_le hRu_ge1 (neg_le_neg hβ_le_prd)).trans_eq
            (hR_of_ge_one_pow_neg u hu_ge1)
        calc
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m
              ≤ c_q * (C_tail * (R_of u) ^ (-(p * r - (d : ℝ)))) := h1
          _ = (c_q * C_tail) * (R_of u) ^ (-(p * r - (d : ℝ))) := by ring
          _ ≤ (c_q * C_tail) * (1 / u) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hc_q_nn hC_tail_nn)
          _ = (c_q * C_tail) / u := by ring
      change ((ν_t.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u))ᶜ).toReal +
          c_q * ∫ x in (Metric.closedBall (0 : E) (R_of u))ᶜ, (max (V x) 1) ^ (-r) ∂m ≤ C₁ / u
      dsimp only [C₁]
      rw [add_div]
      linarith
    core_recovery := by
      intro ν hν
      obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp
        ((htail_tendsto ν).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      let base : ℝ := max u_min u₀
      let seq : ℕ → ℝ := fun k ↦ (k : ℝ) + base
      have hseq_top : Tendsto seq atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have hseq_min (k : ℕ) : u_min ≤ seq k := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [seq, base]
        linarith [le_max_left u_min u₀]
      have hseq_half (k : ℕ) : tail_u (seq k) ν ≤ 1 / 2 := by
        apply hu₀
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [seq, base]
        linarith [le_max_right u_min u₀]
      have hP_dom (k : ℕ) : P_u (seq k) ν ∈ dom φ_M :=
        lt_of_le_of_lt (htrunc_energy (seq k) (hseq_min k) ν hν (hseq_half k)) (EReal.coe_lt_top _)
      have hlim_P : Tendsto (fun k : ℕ ↦ P_u (seq k) ν) atTop (𝓝 ν) :=
        (tendsto_of_dist_le_abs_mul_sqrt (htail_tendsto ν)
          fun u hu ↦ dist_le_abs_mul_sqrt (htail_nn u ν) (htrunc_dist u hu ν)).comp hseq_top
      have hbot_M : NeverBot φ_M := fun x hx ↦
        (not_le_of_gt (EReal.bot_lt_coe 0)) (hx ▸ hφM_nonneg x)
      have hlim_en : Tendsto (fun k : ℕ ↦ (φ_M (P_u (seq k) ν)).toReal) atTop (𝓝 (φ_M ν).toReal) := by
        rw [tendsto_order]
        constructor
        · intro a ha
          have ha' : ((a : ℝ) : EReal) < φ_M ν := by
            rw [← coe_toReal_of_mem_dom hbot_M hν]
            exact EReal.coe_lt_coe_iff.mpr ha
          filter_upwards [hlim_P.eventually (hlsc_M ν a ha')] with k hk
          have h1 : ((a : ℝ) : EReal) < (((φ_M (P_u (seq k) ν)).toReal : ℝ) : EReal) := by
            rw [coe_toReal_of_mem_dom hbot_M (hP_dom k)]
            exact hk
          exact EReal.coe_lt_coe_iff.mp h1
        · intro a ha
          have h1 : Tendsto (fun k : ℕ ↦ (1 + 4 * tail_u (seq k) ν) * (φ_M ν).toReal) atTop
              (𝓝 ((1 + 4 * 0) * (φ_M ν).toReal)) :=
            ((((htail_tendsto ν).comp hseq_top).const_mul 4).const_add 1).mul_const _
          rw [mul_zero, add_zero, one_mul] at h1
          filter_upwards [h1.eventually (gt_mem_nhds ha)] with k hk
          have hle := toReal_le_of_le_coe hbot_M
            (htrunc_energy (seq k) (hseq_min k) ν hν (hseq_half k))
          exact lt_of_le_of_lt hle hk
      refine ⟨fun k ↦ P_u (seq k) ν, fun k ↦ mem_iUnion.mpr ⟨R_of (seq k), hP_mem (seq k) (hseq_min k) ν, hP_dom k⟩,
        hlim_P, ?_⟩
      have hcoe := (continuous_coe_real_ereal.tendsto (φ_M ν).toReal).comp hlim_en
      rw [coe_toReal_of_mem_dom hbot_M hν] at hcoe
      refine hcoe.congr fun k ↦ ?_
      exact coe_toReal_of_mem_dom hbot_M (hP_dom k)
  }
  -- Invoke canonical `SubExhaustion.main`
  let _ : Sec2.GeodesicSpace (HKMeasure E) := hk_geodesicSpace_normed
  let _ : Sec2.GeodesicSpace (SHKMeasure E) := shk_geodesicSpace_of_hk
  obtain ⟨S, hS1_M, hS2_M, hS3_M, hS4_M, hS5_M, hS6_M, hrate_u⟩ := SubExh.main hlsc_M hSL_M
  -- Unshift all conclusions back to `(φ, κ)`
  have hS1 : ∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S t ν) := by
    intro ν hν
    obtain ⟨h0, hsub⟩ := hS1_M ν (add_coe_lt_top_iff.mpr hν)
    exact ⟨h0, (isSublevelSolution_add_coe_iff hbot hlsc).mp hsub⟩
  have hS2 : ∀ c : ℝ, ∀ ν₀ ∈ sublevel φ c, ∀ ν₁ ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
      dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁ := by
    intro c ν₀ hν₀ ν₁ hν₁ t ht
    have h0 : ν₀ ∈ sublevel φ_M (c + M) := by
      change φ ν₀ + (M : EReal) ≤ ((c + M : ℝ) : EReal)
      rw [add_coe_le_coe_iff, add_sub_cancel_right]
      exact hν₀
    have h1 : ν₁ ∈ sublevel φ_M (c + M) := by
      change φ ν₁ + (M : EReal) ≤ ((c + M : ℝ) : EReal)
      rw [add_coe_le_coe_iff, add_sub_cancel_right]
      exact hν₁
    simpa only [κ_M, add_sub_cancel_right] using hS2_M (c + M) ν₀ h0 ν₁ h1 t ht
  have hS3 : ∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν) :=
    fun ν hν s t hs ht ↦ hS3_M ν (add_coe_lt_top_iff.mpr hν) s t hs ht
  have hS4 : ∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν) :=
    fun ν hν a b ha hab ↦ (EReal.addLECancellable_coe M).add_le_add_iff_right.mp
      (hS4_M ν (add_coe_lt_top_iff.mpr hν) a b ha hab)
  have hS5 : ∀ c : ℝ, ∀ u : ℝ → SHKMeasure E, IsBaseSolution φ c (κ c) u →
      ∀ t : ℝ, 0 ≤ t → u t = S t (u 0) := by
    intro c u hu t ht
    have hu' : IsBaseSolution φ_M (c + M) (κ_M (c + M)) u := by
      rw [isBaseSolution_add_coe_iff hbot hlsc]
      simpa only [κ_M, add_sub_cancel_right] using hu
    exact hS5_M (c + M) u hu' t ht
  have hS6 : ∀ S' : ℝ → SHKMeasure E → SHKMeasure E,
      (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S' t ν)) →
      ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν := by
    intro S' hS' ν hν t ht
    refine hS6_M S' (fun x hx ↦ ?_) ν (add_coe_lt_top_iff.mpr hν) t ht
    obtain ⟨h0, hsub⟩ := hS' x (add_coe_lt_top_iff.mp hx)
    exact ⟨h0, (isSublevelSolution_add_coe_iff hbot hlsc).mpr hsub⟩
  -- Translate polynomial exhaustion rate back to physical radius `R`
  have hS_congr : ∀ {R₁ R₂ : ℝ}, R₁ = R₂ →
      extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R₁)) (F R₁) =
        extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R₂)) (F R₂) := by
    rintro _ _ rfl
    rfl
  have hrate_R : ∀ R₀ : ℝ, ∀ ν₀ ∈ dom φ,
      (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
      ∀ T : ℝ, 0 < T →
        ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
          ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
            dist (extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t ν₀)
              (S t ν₀) ≤ C₂ * R ^ (-(β / 6)) := by
    intro R₀ ν₀ hν₀ hsupp T hT
    let R₀' : ℝ := max R₀ R_base
    have hR₀'_base : R_base ≤ R₀' := le_max_right _ _
    have hR₀'_ge1 : 1 ≤ R₀' := hR_base_ge1.trans hR₀'_base
    let u₀ : ℝ := R₀' ^ β
    have hu₀_ge : SubExh.Rmin ≤ u₀ :=
      Real.rpow_le_rpow (zero_le_one.trans hR_base_ge1) hR₀'_base hβ_pos.le
    have hR_of_u₀ : R_of u₀ = R₀' := hR_of_pow R₀' (zero_le_one.trans hR₀'_ge1)
    have hν₀_in : ν₀ ∈ SubExh.core ∩ SubExh.XR u₀ := by
      refine ⟨mem_iUnion.mpr ⟨R₀, hsupp, add_coe_lt_top_iff.mpr hν₀⟩, ?_⟩
      change (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) (R_of u₀))ᶜ = 0
      rw [hR_of_u₀]
      exact measure_mono_null (compl_subset_compl.mpr
        (Metric.closedBall_subset_closedBall (le_max_left R₀ R_base))) hsupp
    obtain ⟨C₂, u₁, hC₂_nn, hu₀_u₁, hu₁_ge1, hrate_u₁⟩ := hrate_u u₀ hu₀_ge ν₀ hν₀_in T hT
    let R₁ : ℝ := R_of u₁
    have hR₁_ge_R₀' : R₀' ≤ R₁ := by
      rw [← hR_of_u₀]
      exact hR_of_mono hu₀_u₁
    refine ⟨C₂, R₁, hC₂_nn, (le_max_left R₀ R_base).trans hR₁_ge_R₀', hR₀'_ge1.trans hR₁_ge_R₀', ?_⟩
    intro R hR t ht
    have hR_ge1 : 1 ≤ R := (hR₀'_ge1.trans hR₁_ge_R₀').trans hR
    have hR_nn : 0 ≤ R := zero_le_one.trans hR_ge1
    have hu_ge : u₁ ≤ R ^ β := by
      have hu₁_nn : 0 ≤ u₁ := zero_le_one.trans hu₁_ge1
      calc
        u₁ = (u₁ ^ (1 / β)) ^ β := by
              rw [← Real.rpow_mul hu₁_nn, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        _ = R₁ ^ β := by
              dsimp only [R₁, R_of]
              rw [max_eq_left hu₁_nn]
        _ ≤ R ^ β := Real.rpow_le_rpow (zero_le_one.trans (hR₀'_ge1.trans hR₁_ge_R₀')) hR hβ_pos.le
    have h1 := hrate_u₁ (R ^ β) hu_ge t ht
    have hReq : R_of (R ^ β) = R := hR_of_pow R hR_nn
    have hexp : (R ^ β) ^ (-(1 / 6) : ℝ) = R ^ (-(β / 6)) := by
      rw [← Real.rpow_mul hR_nn]
      congr 1
      ring
    change dist (extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (R_of (R ^ β))))
      (F (R_of (R ^ β))) t ν₀) (S t ν₀) ≤ C₂ * (R ^ β) ^ (-(1 / 6) : ℝ) at h1
    rw [hS_congr hReq, hexp] at h1
    exact h1
  -- Continuous locally-Lipschitz extension to ALL of `SHKMeasure E` (canonical `4en`)
  obtain ⟨F_ext, hF_ext, hF_ext_uniq⟩ :=
    confinedNegPowerEnergy_shk_linear_extension m hq0 hq1 hV_cont hW_pos hW_int hS1 hS3
  -- Passage of universal instant creation `(4.10)` from compact-ball flows `F R` to `S` and `F_ext`
  have hfloor_pass :
      (∀ R : ℝ, Rmin ≤ R →
        let B : Set E := Metric.closedBall (0 : E) R
        letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
        ∀ ν : SHKMeasure B,
          ν.toHKMeasure ∈ dom (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E))) →
          ∀ t > 0, ∀ᵐ x : B ∂(m.comap (Subtype.val : B → E)),
            floor t x.1 ≤ measureDensity (F R t ν).toHKMeasure (m.comap (Subtype.val : B → E)) x) →
      ∀ ν : SHKMeasure E, ∀ t > 0,
        IsSublevelSolution φ κ (fun h ↦ F_ext (t + h) ν) ∧
          ∀ᵐ x ∂m, floor t x ≤ measureDensity (F_ext t ν).toHKMeasure m x := by
    intro hball_floor
    have hdom_floor : ∀ ν ∈ dom φ, ∀ t > 0,
        ∀ᵐ x ∂m, floor t x ≤ measureDensity (S t ν).toHKMeasure m x := by
      have hcore_floor : ∀ R₀ : ℝ, ∀ ν₀ ∈ dom φ,
          (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
          ∀ t > 0, ∀ᵐ x ∂m, floor t x ≤ measureDensity (S t ν₀).toHKMeasure m x := by
        intro R₀ ν₀ hν₀ hsupp t ht
        obtain ⟨C₂, R₁, _, hR₀_R₁, hR₁_ge1, hrate⟩ := hrate_R R₀ ν₀ hν₀ hsupp (t + 1) (by linarith)
        have hfloor_meas : Measurable (floor t) := by
          dsimp only [floor]
          fun_prop
        have hball_k : ∀ L : ℕ, ∀ᵐ x ∂m,
            (Metric.closedBall (0 : E) (L : ℝ)).indicator (floor t) x ≤
              measureDensity (S t ν₀).toHKMeasure m x := by
          intro L
          let R_start : ℝ := max (max R₁ Rmin) (L : ℝ)
          let seqR : ℕ → ℝ := fun k ↦ (k : ℝ) + R_start
          have hseq_top : Tendsto seqR atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          have hseq_ge_R₁ (k : ℕ) : R₁ ≤ seqR k := by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            dsimp only [seqR, R_start]
            linarith [(le_max_left R₁ Rmin).trans (le_max_left (max R₁ Rmin) (L : ℝ))]
          have hseq_ge_Rmin (k : ℕ) : Rmin ≤ seqR k := by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            dsimp only [seqR, R_start]
            linarith [(le_max_right R₁ Rmin).trans (le_max_left (max R₁ Rmin) (L : ℝ))]
          have hseq_ge_L (k : ℕ) : (L : ℝ) ≤ seqR k := by
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            dsimp only [seqR, R_start]
            linarith [le_max_right (max R₁ Rmin) (L : ℝ)]
          have hlim_seq : Tendsto (fun k : ℕ ↦
              extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) (seqR k)))
                (F (seqR k)) t ν₀) atTop (𝓝 (S t ν₀)) := by
            rw [tendsto_iff_dist_tendsto_zero]
            have hup : Tendsto (fun k : ℕ ↦ C₂ * (seqR k) ^ (-(β / 6))) atTop (𝓝 0) := by
              have h1 := ((tendsto_rpow_neg_atTop (by positivity : 0 < β / 6)).comp hseq_top).const_mul C₂
              simpa only [Function.comp_def, mul_zero] using h1
            refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hup
            exact hrate (seqR k) (hseq_ge_R₁ k) t ⟨ht.le, by linarith⟩
          have hclosed_L : IsClosed {η : SHKMeasure E |
              ∀ᵐ x ∂m, (Metric.closedBall (0 : E) (L : ℝ)).indicator (floor t) x ≤
                measureDensity η.toHKMeasure m x} :=
            shk_isClosed_density_lowerBound m
              (hfloor_meas.indicator Metric.isClosed_closedBall.measurableSet)
          refine hclosed_L.mem_of_tendsto hlim_seq (Eventually.of_forall fun k ↦ ?_)
          let Rk : ℝ := seqR k
          let Bk : Set E := Metric.closedBall (0 : E) Rk
          have hBk_meas : MeasurableSet Bk := Metric.isClosed_closedBall.measurableSet
          let _ := sigmaFinite_subdomainReference hBk_meas m
          have hν₀_range : ν₀ ∈ range (SHKMeasure.extend (s := Bk)) := by
            rw [SHKMeasure.range_extend hBk_meas]
            exact measure_mono_null (compl_subset_compl.mpr
              (Metric.closedBall_subset_closedBall (hR₀_R₁.trans (hseq_ge_R₁ k)))) hsupp
          obtain ⟨η₀, hη₀_eq⟩ := hν₀_range
          have hη₀_dom : η₀.toHKMeasure ∈ dom (confinedNegPowerEnergy
              (m.comap (Subtype.val : Bk → E)) q (V ∘ (Subtype.val : Bk → E))) := by
            have hhk : (SHKMeasure.extend (s := Bk) η₀).toHKMeasure = HKMeasure.extend η₀.toHKMeasure := by
              apply HKMeasure.equiv.injective
              apply FiniteMeasure.toMeasure_injective
              rfl
            change confinedNegPowerEnergy (m.comap (Subtype.val : Bk → E)) q (V ∘ (Subtype.val : Bk → E)) η₀.toHKMeasure < ⊤
            rw [← confinedNegPowerEnergy_extend m hBk_meas hq0 V η₀.toHKMeasure, ← hhk, hη₀_eq]
            exact hν₀
          have hfl_k := hball_floor Rk (hseq_ge_Rmin k) η₀ hη₀_dom t ht
          have hext_eq : extendFlow (SHKMeasure.extend (s := Bk)) (F Rk) t ν₀ =
              SHKMeasure.extend (s := Bk) (F Rk t η₀) := by
            rw [← hη₀_eq]
            let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := Rk)).completeSpace_coe
            exact extendFlow_apply_image (SHKMeasure.isometry_extend hBk_meas).injective (F Rk) t η₀
          rw [hext_eq]
          have hhk_t : (SHKMeasure.extend (s := Bk) (F Rk t η₀)).toHKMeasure =
              HKMeasure.extend (F Rk t η₀).toHKMeasure := by
            apply HKMeasure.equiv.injective
            apply FiniteMeasure.toMeasure_injective
            rfl
          change ∀ᵐ x ∂m, (Metric.closedBall (0 : E) (L : ℝ)).indicator (floor t) x ≤
            measureDensity (SHKMeasure.extend (s := Bk) (F Rk t η₀)).toHKMeasure m x
          rw [hhk_t]
          have hinside := measureDensity_extend_inside m hBk_meas (F Rk t η₀).toHKMeasure
          have hae_sub : ∀ᵐ x : Bk ∂(m.comap (Subtype.val : Bk → E)),
              floor t x.1 ≤ measureDensity (HKMeasure.extend (F Rk t η₀).toHKMeasure) m x.1 := by
            filter_upwards [hfl_k, hinside] with x h1 h2
            rwa [h2]
          have hae_Bk : ∀ᵐ x ∂(m.restrict Bk),
              floor t x ≤ measureDensity (HKMeasure.extend (F Rk t η₀).toHKMeasure) m x :=
            (ae_restrict_iff_subtype hBk_meas).mpr hae_sub
          have hae_imp : ∀ᵐ x ∂m, x ∈ Bk →
              floor t x ≤ measureDensity (HKMeasure.extend (F Rk t η₀).toHKMeasure) m x :=
            (ae_restrict_iff' hBk_meas).mp hae_Bk
          filter_upwards [hae_imp] with x hx
          by_cases hxL : x ∈ Metric.closedBall (0 : E) (L : ℝ)
          · rw [Set.indicator_of_mem hxL]
            exact hx (Metric.closedBall_subset_closedBall (hseq_ge_L k) hxL)
          · rw [Set.indicator_of_notMem hxL]
            exact measureDensity_nonneg _ m x
        filter_upwards [ae_all_iff.mpr hball_k] with x hx
        obtain ⟨L, hL⟩ := exists_nat_ge ‖x‖
        have hxL : x ∈ Metric.closedBall (0 : E) (L : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hL
        simpa only [Set.indicator_of_mem hxL] using hx L
      -- Extend from compactly supported data in `dom φ` to all `ν ∈ dom φ` via `core_recovery` + `hS2`
      intro ν hν t ht
      obtain ⟨νs, hνs_core, hνs_lim, hνs_en⟩ := SubExh.core_recovery ν (add_coe_lt_top_iff.mpr hν)
      have hfloor_meas : Measurable (floor t) := by dsimp only [floor]; fun_prop
      let c_hi : ℝ := (φ_M ν).toReal + 1
      have hlt_hi : φ_M ν < (c_hi : EReal) := by
        have hbot_M : NeverBot φ_M := fun x hx ↦
          (not_le_of_gt (EReal.bot_lt_coe 0)) (hx ▸ hφM_nonneg x)
        rw [← coe_toReal_of_mem_dom hbot_M (add_coe_lt_top_iff.mpr hν), EReal.coe_lt_coe_iff]
        dsimp only [c_hi]
        linarith
      have hev_sub : ∀ᶠ k : ℕ in atTop, νs k ∈ sublevel φ (c_hi - M) := by
        filter_upwards [hνs_en.eventually (Iio_mem_nhds hlt_hi)] with k hk
        exact add_coe_le_coe_iff.mp hk.le
      have hν_sub : ν ∈ sublevel φ (c_hi - M) := add_coe_le_coe_iff.mp hlt_hi.le
      have hS_lim : Tendsto (fun k : ℕ ↦ S t (νs k)) atTop (𝓝 (S t ν)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hup : Tendsto (fun k : ℕ ↦ Real.exp (-κ (c_hi - M) * t) * dist (νs k) ν) atTop (𝓝 0) := by
          have h1 := (tendsto_iff_dist_tendsto_zero.mp hνs_lim).const_mul (Real.exp (-κ (c_hi - M) * t))
          simpa only [mul_zero] using h1
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hup
        filter_upwards [hev_sub] with k hk
        exact hS2 (c_hi - M) (νs k) hk ν hν_sub t ht.le
      have hclosed := shk_isClosed_density_lowerBound m hfloor_meas
      refine hclosed.mem_of_tendsto hS_lim (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨Rk, hsupp_k, hdom_k⟩ := mem_iUnion.mp (hνs_core k)
      exact hcore_floor Rk (νs k) (add_coe_lt_top_iff.mp hdom_k) hsupp_k t ht
    exact confinedNegPowerEnergy_shk_extension_density_bound m hq0 hq1 hV_cont hW_pos hW_int
      hF_ext (fun ν hν ↦ (hS1 ν hν).2) hdom_floor
  refine ⟨hβ_pos, S, F_ext, hS1, hS2, hS3, hS4, hS5, hS6, hrate_R,
    fun τ hτ ν₀ ↦ confinedNegPowerEnergy_shk_exists_mmStep m hq0 hq1 hV_cont hW_pos hW_int hconf hτ ν₀,
    fun {_ _ _} hc hτ hτ1 hsmall {_} hU hU0 {_ _} ht ↦
      confinedNegPowerEnergy_shk_mm_rate m hq0 hq1 hV_cont hW_pos hW_int hconv hS1 hS3
        hc hτ hτ1 hsmall hU hU0 ht,
    hF_ext, hF_ext_uniq, hfloor_pass⟩

/-- `[on actual measures]` **Concrete E6 Theorem 4.4(1)–(4) for `V(x) = α + β_V * (1 + ‖x‖²)^{p/2}`.**
Covers ALL admissible `(finrank ℝ E, q) ∈ QRange` (including BOTH critical endpoints `(d = 1, q = 1/3)`
and `(d = 2, q = 1/2)`), every `α : ℝ`, `β_V > 0`, and `p > (finrank ℝ E) * (1 - q) / q`, with
`lam = 2 * α`, `C0 = 1 - α`, polynomial ball-exhaustion rate `R ^ (-(β / 6))`, unconditional
`∀ τ > 0` `SHK` JKO attainment, `O(τ^{1/4})` MM convergence `(4.9)`, unique continuous
locally-Lipschitz extension `F_ext` to ALL of `SHKMeasure E`, and passage of `(4.10)`. -/
theorem confinedNegPowerEnergy_smoothPower_global_shk_exhaustion
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β_V p Rmin : ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hβV : 0 < β_V) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (F : (R : ℝ) → ℝ → SHKMeasure (Metric.closedBall (0 : E) R) →
      SHKMeasure (Metric.closedBall (0 : E) R))
    (hF : ∀ R : ℝ, Rmin ≤ R →
      let B : Set E := Metric.closedBall (0 : E) R
      let V : E → ℝ := fun x ↦ α + β_V * (1 + ‖x‖ ^ 2) ^ (p / 2)
      let C0 : ℝ := 1 - α
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let φ_B : SHKMeasure B → EReal := fun ν ↦
        confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
      let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
      ∀ ν ∈ dom φ_B, F R 0 ν = ν ∧
        IsSublevelSolution φ_B (confinedSHKLam (2 * α) C0 K0) (fun t : ℝ ↦ F R t ν)) :
    let V : E → ℝ := fun x ↦ α + β_V * (1 + ‖x‖ ^ 2) ^ (p / 2)
    let C0 : ℝ := 1 - α
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ : ℝ → ℝ := confinedSHKLam (2 * α) C0 K0
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    let floor : ℝ → E → ℝ := fun t x ↦ (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))
    0 < β ∧
    ∃ (S F_ext : ℝ → SHKMeasure E → SHKMeasure E),
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ c, ∀ ν₁ ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure E, IsBaseSolution φ c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → SHKMeasure E → SHKMeasure E,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ R₀ : ℝ, ∀ ν₀ ∈ dom φ,
        (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
        ∀ T : ℝ, 0 < T →
          ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
            ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
              dist (extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t ν₀)
                (S t ν₀) ≤ C₂ * R ^ (-(β / 6))) ∧
      (∀ τ : ℝ, 0 < τ → ∀ ν₀ : SHKMeasure E, ∃ ν : SHKMeasure E, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ) ∧
      (∀ {x : SHKMeasure E} {c τ : ℝ}, φ x = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure E}, IsMMScheme φ τ U → U 0 = x →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t x) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4)) ∧
      IsLinearSublevelExtensionOn φ S F_ext Set.univ (-C0 - K0) 8 (confinedSHKLinearIntercept (2 * α) C0) ∧
      (∀ t ≥ 0, Continuous (F_ext t) ∧
        ∀ G : SHKMeasure E → SHKMeasure E, Continuous G →
          (∀ ν ∈ dom φ, G ν = S t ν) → G = F_ext t) ∧
      ((∀ R : ℝ, Rmin ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          ∀ ν : SHKMeasure B,
            ν.toHKMeasure ∈ dom (confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E))) →
            ∀ t > 0, ∀ᵐ x : B ∂(m.comap (Subtype.val : B → E)),
              floor t x.1 ≤ measureDensity (F R t ν).toHKMeasure (m.comap (Subtype.val : B → E)) x) →
        ∀ ν : SHKMeasure E, ∀ t > 0,
          IsSublevelSolution φ κ (fun h ↦ F_ext (t + h) ν) ∧
            ∀ᵐ x ∂m, floor t x ≤ measureDensity (F_ext t ν).toHKMeasure m x) := by
  intro V C0 φ K0 κ β floor
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβV.le
  have hgrow : ∀ x : E, β_V * ‖x‖ ^ p - (-α) ≤ V x := fun x ↦ by
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      calc
        ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
          congr 1; ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    dsimp only [V]
    nlinarith
  have hW_pos : ∀ x : E, 0 < V x + C0 := fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    dsimp only [V, C0]
    nlinarith
  exact confinedNegPowerEnergy_global_shk_exhaustion m hr hV_c2 hV_H hβV hp hgrow hW_pos F hF

end GlobalSHKExhaustion

open scoped BoundedContinuousFunction

/-! ## Minimizing movements on compact spherical spaces -/

section CompactBaseSHK

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- `[on actual measures]` On compact `X` with finite `m`, `0 < q < 1`, and continuous `V`,
the effective domain of `confinedNegPowerEnergy m q V` on `SHKMeasure X` is all of `SHKMeasure X`. -/
theorem confinedNegPowerEnergy_compact_shk_dom_eq_univ
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) :
    dom (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) = Set.univ := by
  ext ν
  simp only [mem_univ, iff_true]
  exact (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν.toHKMeasure).2.2.1

/-- `[on actual measures]` Unconditional compact-base `SHK` minimizing-step attainment for EVERY
`τ > 0` and EVERY `ν₀ : SHKMeasure X` (no small-step restriction, no shift `C0` hypothesis). -/
theorem confinedNegPowerEnergy_compact_shk_exists_mmStep
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    {τ : ℝ} (hτ : 0 < τ) (ν₀ : SHKMeasure X) :
    ∃ ν : SHKMeasure X,
      IsMMStep (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ ν₀ ν := by
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : X, 0 < V x + C0 := fun x ↦ by
    have hbx : b ≤ V x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hconf : Tendsto V (cocompact X) atTop := by
    rw [cocompact_eq_bot]; exact tendsto_bot
  exact ⟨(confinedNegPowerEnergy_shk_exists_mmStep m hq0 hq1 hV hW_pos hW_int hconf hτ ν₀).choose,
    (confinedNegPowerEnergy_shk_exists_mmStep m hq0 hq1 hV hW_pos hW_int hconf hτ ν₀).choose_spec.1⟩

/-- `[on actual measures]` Unconditional existence of an infinite exact `SHK` minimizing-movement
scheme `IsMMScheme` from every `ν₀ : SHKMeasure X` on compact `X`, for EVERY `τ > 0`. -/
theorem confinedNegPowerEnergy_compact_shk_exists_scheme
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    {τ : ℝ} (hτ : 0 < τ) (ν₀ : SHKMeasure X) :
    ∃ U : ℕ → SHKMeasure X, U 0 = ν₀ ∧
      IsMMScheme (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ U := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hν₀ : ν₀ ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν₀.toHKMeasure).2.2.1
  exact exists_scheme_of_invariant (K := dom φ) Subset.rfl
    (fun _ hx _ hs ↦ hs.mem_dom hτ hx)
    (fun z _ ↦ confinedNegPowerEnergy_compact_shk_exists_mmStep m hq0 hq1 hV hτ z) hν₀

/-- `[on actual measures]` **Core step-level bounds for every actual `SHK` minimizing step on
compact `X` (including Proposition 4.3(1)'s `θ₁ ≤ π / 4` step-angle bound).**
Proves energy descent, Euler metric-slope bound (`metricSlope φ z ≤ dist y z / τ < ⊤`),
weighted `W`-moment bound, quadratic angle bound `dist y z ^ 2 ≤ 2 * τ * ((φ y).toReal + C0 + K0)`,
and `dist y z ≤ π / 4` whenever `τ ≤ π² / (32 * D)` for any `D ≥ max ((φ y).toReal + C0 + K0) 1`. -/
theorem confinedNegPowerEnergy_compact_shk_mmStep_bounds
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ)
    {y z : SHKMeasure X}
    (hstep : IsMMStep (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) τ y z) :
    let φ : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    (φ z ≤ φ y ∧ (φ z).toReal + dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal) ∧
      (metricSlope φ z ≤ ((dist y z / τ : ℝ) : EReal) ∧ metricSlope φ z < ⊤) ∧
      (1 / 2) * ∫ x, (V x + C0) ∂(z.toProbabilityMeasure : Measure X) ≤ (φ y).toReal + C0 + K0 ∧
      dist y z ^ 2 ≤ 2 * τ * ((φ y).toReal + C0 + K0) ∧
      ∀ {D : ℝ}, max ((φ y).toReal + C0 + K0) 1 ≤ D → τ ≤ Real.pi ^ 2 / (32 * D) →
        dist y z ≤ Real.pi / 4 := by
  intro φ K0
  have hbot : NeverBot φ := fun ν ↦ confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure
  have hy_dom : y ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV y.toHKMeasure).2.2.1
  have hz_dom : z ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV z.toHKMeasure).2.2.1
  have hdesc : φ z ≤ φ y := hstep.energy_le hτ
  have hmin : (φ z).toReal + dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal := by
    simpa only [dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using
      hstep.toReal_le hbot hz_dom hy_dom
  have hslope : metricSlope φ z ≤ ((dist y z / τ : ℝ) : EReal) :=
    cp_euler_slope_step hbot hτ hstep hy_dom
  obtain ⟨hz_low, hz_W⟩ :=
    confinedNegPowerEnergy_compact_lower_bound m hq0 hq1 hV hW_pos z.toHKMeasure
  have hmass1 : (z.toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
    change (z.toProbabilityMeasure.toFiniteMeasure.mass : ℝ) = 1
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change ((z.toProbabilityMeasure : Measure X) Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  rw [hmass1, mul_one] at hz_low hz_W
  have hz_low_real : -C0 - K0 ≤ (φ z).toReal := by
    have h := EReal.toReal_le_toReal hz_low (EReal.coe_ne_bot _) hz_dom.ne
    simpa only [EReal.toReal_coe] using h
  have hW_step : (1 / 2) * ∫ x, (V x + C0) ∂(z.toProbabilityMeasure : Measure X) ≤
      (φ y).toReal + C0 + K0 := by
    have hnn : 0 ≤ dist y z ^ 2 / (2 * τ) := by positivity
    change (1 / 2) * ∫ x, (V x + C0) ∂(z.toHKMeasure.toFiniteMeasure : Measure X) ≤ _
    linarith
  have hdist_sq : dist y z ^ 2 ≤ 2 * τ * ((φ y).toReal + C0 + K0) := by
    have h1 : dist y z ^ 2 / (2 * τ) ≤ (φ y).toReal + C0 + K0 := by linarith
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp h1
    linarith
  refine ⟨⟨hdesc, hmin⟩, ⟨hslope, hslope.trans_lt (EReal.coe_lt_top _)⟩, hW_step, hdist_sq, ?_⟩
  intro D hD hτ_le
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hD)
  have hD_ge : (φ y).toReal + C0 + K0 ≤ D := (le_max_left _ _).trans hD
  have h2τD : 2 * τ * D ≤ (Real.pi / 4) ^ 2 := by
    have h1 : τ * (32 * D) ≤ Real.pi ^ 2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * D)).mp hτ_le
    nlinarith
  have hsq : dist y z ^ 2 ≤ (Real.pi / 4) ^ 2 :=
    hdist_sq.trans ((mul_le_mul_of_nonneg_left hD_ge (by positivity : (0 : ℝ) ≤ 2 * τ)).trans h2τD)
  nlinarith [dist_nonneg (x := y) (y := z), Real.pi_pos]

/-- `[on actual measures]` Multi-step bounds on any partial exact `SHK` minimizing-movement scheme
`IsMMSchemeUpTo` on compact `X`: monotone energy, telescoping quadratic dissipation, and uniform
weighted `W`-moment bound. -/
theorem confinedNegPowerEnergy_compact_shk_scheme_bounds
    (m : Measure X) [IsFiniteMeasure m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {τ : ℝ} (hτ : 0 < τ) {N : ℕ} {U : ℕ → SHKMeasure X}
    (hU : IsMMSchemeUpTo (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) τ N U) :
    let φ : SHKMeasure X → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    (∀ n ≤ N, φ (U n) ≤ φ (U 0)) ∧
      (∀ n ≤ N, ∑ k ∈ Finset.range n, dist (U k) (U (k + 1)) ^ 2 / (2 * τ) ≤
        (φ (U 0)).toReal - (φ (U n)).toReal) ∧
      (∀ n ≤ N, (1 / 2) * ∫ x, (V x + C0) ∂((U n).toProbabilityMeasure : Measure X) ≤
        (φ (U 0)).toReal + C0 + K0) := by
  intro φ K0
  have hbot : NeverBot φ := fun ν ↦ confinedNegPowerEnergy_ne_bot m q V ν.toHKMeasure
  have hdom : ∀ k : ℕ, U k ∈ dom φ := fun k ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV (U k).toHKMeasure).2.2.1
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
  refine ⟨hmono, hsum, fun n hn ↦ ?_⟩
  obtain ⟨_, hW⟩ :=
    confinedNegPowerEnergy_compact_lower_bound m hq0 hq1 hV hW_pos (U n).toHKMeasure
  have hmass1 : ((U n).toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
    change ((U n).toProbabilityMeasure.toFiniteMeasure.mass : ℝ) = 1
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change (((U n).toProbabilityMeasure : Measure X) Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  rw [hmass1, mul_one] at hW
  have hle_real : (φ (U n)).toReal ≤ (φ (U 0)).toReal :=
    EReal.toReal_le_toReal (hmono n hn) (hbot (U n)) (hdom 0).ne
  change (1 / 2) * ∫ x, (V x + C0) ∂((U n).toHKMeasure.toFiniteMeasure : Measure X) ≤ _
  linarith

end CompactBaseSHK

/-! ## Recovery and density control for the compact confined energy -/

section CompactSHKRecovery

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- `[on actual measures]` **Unconditional explicit `SHK` metric slope bound for any strictly
positive probability density `ν = ρ m` with bounded Lipschitz chemical potential `Φ = V - q ρ^{q-1}`
on compact `X`.** Immediate from `metricSlope_shk_le_hk` + `metricSlope_confinedNegPowerEnergy_le_of_lipschitz`. -/
theorem metricSlope_confinedNegPowerEnergy_shk_le_of_lipschitz
    (m : Measure X) [IsFiniteMeasure m] {q c M_Φ L_Φ : ℝ} {V ρ : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hc : 0 < c) (hM : 0 ≤ M_Φ) (hL : 0 ≤ L_Φ)
    (hρ_meas : Measurable ρ) (hρ_lo : ∀ x : X, c ≤ ρ x)
    (hΦ_bdd : ∀ x : X, |V x - q * ρ x ^ (q - 1)| ≤ M_Φ)
    (hΦ_lip : ∀ x y : X, |(V x - q * ρ x ^ (q - 1)) - (V y - q * ρ y ^ (q - 1))| ≤ L_Φ * dist x y)
    (ν : SHKMeasure X)
    (hν_eq : (ν.toProbabilityMeasure : Measure X) = m.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    metricSlope (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) ν ≤
      ((2 * (2 * M_Φ + Real.pi / 4 * L_Φ) : ℝ) : EReal) := by
  have h1 := metricSlope_shk_le_hk (confinedNegPowerEnergy m q V) ν
  have h2 := metricSlope_confinedNegPowerEnergy_le_of_lipschitz m hq0 hq1 hV hc hM hL
    hρ_meas hρ_lo hΦ_bdd hΦ_lip ν.toHKMeasure hν_eq
  have hmass1 : (ν.toHKMeasure.toFiniteMeasure.mass : ℝ) = 1 := by
    change (ν.toProbabilityMeasure.toFiniteMeasure.mass : ℝ) = 1
    rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change ((ν.toProbabilityMeasure : Measure X) Set.univ).toReal = 1
    rw [measure_univ, ENNReal.toReal_one]
  rw [hmass1, Real.sqrt_one, mul_one] at h2
  exact h1.trans h2

/-- `[on actual measures]` Let `X` be compact and let the finite Borel reference measure `m`
charge every nonempty open set. For `0 < q < 1` and continuous `V`, every `ν : SHKMeasure X`
is a limit in both SHK distance and `confinedNegPowerEnergy m q V` of probabilities whose
densities with respect to `m` have positive lower and finite upper bounds.
The bounds may depend on the approximant. — codex -/
theorem confinedNegPowerEnergy_compact_shk_cellPreparation_recovery
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (ν : SHKMeasure X) :
    ∃ (y : ℕ → SHKMeasure X) (ℓ u : ℕ → ℝ),
      (∀ n, 0 < ℓ n ∧ ℓ n ≤ u n ∧ (y n).toProbabilityMeasure.toMeasure ≪ m ∧
        ∀ᵐ x ∂m, ℓ n ≤ measureDensity (y n).toHKMeasure m x ∧
          measureDensity (y n).toHKMeasure m x ≤ u n) ∧
      Tendsto y atTop (𝓝 ν) ∧
      Tendsto (fun n ↦ confinedNegPowerEnergy m q V (y n).toHKMeasure) atTop
        (𝓝 (confinedNegPowerEnergy m q V ν.toHKMeasure)) := by
  let hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure (ν.toProbabilityMeasure : Measure X)
  have hm : m univ ≠ 0 := isOpen_univ.measure_ne_zero m univ_nonempty
  obtain ⟨p, hp⟩ := exists_recovery_partitions m
  let c := referenceProbabilityDensity m
  let νf := ν.toProbabilityMeasure.toFiniteMeasure
  let u0 (n : ℕ) : ℝ := cellWeightBound (p n) νf
  let v := cellPreparation m νf p c
  have hv_mass (n : ℕ) : (v n).mass = 1 := by
    apply finiteMeasureMix_mass_one (recoveryMixWeight_le_one n)
    · change ((p n).average ν.toProbabilityMeasure.toMeasure univ).toNNReal = 1
      rw [PositiveCellPartition.average_mass, measure_univ]
      rfl
    · exact constantDensityFiniteMeasure_reference_mass_one m hm
  let y : ℕ → SHKMeasure X := fun n ↦ ⟨⟨(v n).toMeasure, ⟨by
    rw [← FiniteMeasure.ennreal_mass, hv_mass, ENNReal.coe_one]⟩⟩⟩
  obtain ⟨hband, hvlim, hrel_lim⟩ := cellPreparation_spec m hE νf p hp c u0
    (fun n i ↦ weight_le_cellWeightBound (p n) νf i)
  have hy_shk : Tendsto y atTop (𝓝 ν) :=
    SHKMeasure.narrowHomeomorph.isInducing.tendsto_nhds_iff.mpr
      ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).mpr hvlim)
  -- Narrow continuity of `ζ ↦ ∫ V dζ` on compact `X`
  let V_bcf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨V, hV⟩
  have hV_lim : Tendsto (fun n ↦ ∫ x, V x ∂((y n).toHKMeasure.toFiniteMeasure : Measure X)) atTop
      (𝓝 (∫ x, V x ∂(ν.toHKMeasure.toFiniteMeasure : Measure X))) := by
    have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hvlim) V_bcf
    exact h
  have hpot_lim : Tendsto (fun n ↦ potentialEnergy V (y n).toHKMeasure) atTop
      (𝓝 (potentialEnergy V ν.toHKMeasure)) := by
    have hpot_eq (ζ : HKMeasure X) :
        potentialEnergy V ζ = ((∫ x, V x ∂(ζ.toFiniteMeasure : Measure X) : ℝ) : EReal) := by
      unfold potentialEnergy
      exact ite_eq_left (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [hpot_eq]
    exact (continuous_coe_real_ereal.tendsto _).comp hV_lim
  have hpot_ne_bot : potentialEnergy V ν.toHKMeasure ≠ ⊥ := potentialEnergy_ne_bot V ν.toHKMeasure
  have hpot_ne_top : potentialEnergy V ν.toHKMeasure ≠ ⊤ := by
    have hV_int := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν.toHKMeasure).1
    exact ((mem_dom_potentialEnergy_iff V ν.toHKMeasure).mpr hV_int).ne
  have hsum_lim :
      Tendsto (fun n ↦
        relaxedEnergy (negPow q) hE m (y n).toHKMeasure
          (energyNegative_ne_top_of_finite_reference hE m (y n).toHKMeasure) +
          potentialEnergy V (y n).toHKMeasure) atTop
        (𝓝 (relaxedEnergy (negPow q) hE m ν.toHKMeasure
          (energyNegative_ne_top_of_finite_reference hE m ν.toHKMeasure) +
          potentialEnergy V ν.toHKMeasure)) :=
    (EReal.continuousAt_add (Or.inr hpot_ne_bot) (Or.inr hpot_ne_top)).tendsto.comp
      (hrel_lim.prodMk_nhds hpot_lim)
  have hconf_eq (ζ : SHKMeasure X) :
      confinedNegPowerEnergy m q V ζ.toHKMeasure =
        relaxedEnergy (negPow q) hE m ζ.toHKMeasure
          (energyNegative_ne_top_of_finite_reference hE m ζ.toHKMeasure) +
          potentialEnergy V ζ.toHKMeasure :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ζ.toHKMeasure).2.2.2
  let ℓ (n : ℕ) : ℝ := (recoveryMixWeight n : ℝ) * (c : ℝ)
  let u (n : ℕ) : ℝ := max (u0 n) (c : ℝ)
  refine ⟨y, ℓ, u, fun n ↦ ?_, hy_shk, ?_⟩
  · have hℓ_pos : 0 < ℓ n :=
      mul_pos (show (0 : ℝ) < recoveryMixWeight n from recoveryMixWeight_pos n)
        (show (0 : ℝ) < c from referenceProbabilityDensity_pos m hm)
    have hℓ_le : ℓ n ≤ u n :=
      (mul_le_of_le_one_left c.coe_nonneg (show (recoveryMixWeight n : ℝ) ≤ 1 from
        recoveryMixWeight_le_one n)).trans (le_max_right _ _)
    exact ⟨hℓ_pos, hℓ_le, (hband n).1, (hband n).2⟩
  · simp_rw [hconf_eq]
    exact hsum_lim

/-- `[on actual measures]` **Energy-aware one-step multiplicative spherical density preservation →
`SHKDensityHorizon` on compact `X`.**
Because every `SHK` minimizing step decreases energy (`φ (U k) ≤ φ (U 0)`), the one-step cutoff
and exponential rates `(τ_step, c_lo, c_hi)` are allowed to depend on BOTH the initial density class
`j₀` AND the energy sublevel bound `C` (matching Proposition 4.3(2)'s dependence on `(j₀, C)`). -/
theorem confinedNegPowerEnergy_compact_shk_densityHorizon_of_oneStep
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hOne :
      let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
      ∀ (j₀ : ℕ) (C : ℝ), ∃ (τ_step c_lo c_hi : ℝ), 0 < τ_step ∧ 0 ≤ c_lo ∧ 0 ≤ c_hi ∧
        ∀ {τ : ℝ} {μ ν : SHKMeasure X} {a b : ℝ},
          0 < τ → τ ≤ τ_step →
          φ μ ≤ (C : EReal) →
          0 < a → a ≤ 1 / ((j₀ : ℝ) + 2) → ((j₀ : ℝ) + 2) ≤ b →
          μ.toProbabilityMeasure.toMeasure ≪ m →
          (∀ᵐ x ∂m, a ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ b) →
          IsMMStep φ τ μ ν →
          ν.toProbabilityMeasure.toMeasure ≪ m ∧
            ∀ᵐ x ∂m, min (1 / ((j₀ : ℝ) + 2)) (a * Real.exp (-c_lo * τ)) ≤
                measureDensity ν.toHKMeasure m x ∧
              measureDensity ν.toHKMeasure m x ≤ max ((j₀ : ℝ) + 2) (b * Real.exp (c_hi * τ))) :
    SHKDensityHorizon (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) m := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  intro j₀ ν₀ hν₀ T hT
  have hdom0 : ν₀ ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν₀.toHKMeasure).2.2.1
  let C : ℝ := (φ ν₀).toReal
  have hφ0 : φ ν₀ = (C : EReal) := (coe_toReal_of_mem_dom hbot hdom0).symm
  obtain ⟨τ_step, c_lo, c_hi, hτ_step, hlo_nn, hhi_nn, hstep⟩ := hOne j₀ C
  let u0 : ℝ := (j₀ : ℝ) + 2
  let a0 : ℝ := 1 / u0
  have hu0_pos : 0 < u0 := by dsimp only [u0]; positivity
  have ha0_pos : 0 < a0 := one_div_pos.mpr hu0_pos
  let τd : ℝ := min 1 τ_step
  have hτd_pos : 0 < τd := lt_min one_pos hτ_step
  let j₁ : ℕ := ⌈u0 * max (Real.exp (c_lo * (T + 1))) (Real.exp (c_hi * (T + 1)))⌉₊
  have hj₁ : u0 * max (Real.exp (c_lo * (T + 1))) (Real.exp (c_hi * (T + 1))) ≤ (j₁ : ℝ) + 2 :=
    (Nat.le_ceil _).trans (by linarith)
  have hjLo : u0 * Real.exp (c_lo * (T + 1)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hu0_pos.le).trans hj₁
  have hjHi : u0 * Real.exp (c_hi * (T + 1)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0_pos.le).trans hj₁
  refine ⟨j₁, τd, hτd_pos, fun τ hτ hτle U hU0 n hn hsteps ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτle.trans (min_le_left _ _)
  have hτs : τ ≤ τ_step := hτle.trans (min_le_right _ _)
  have hiter : ∀ k ≤ n, φ (U k) ≤ (C : EReal) ∧ (U k).toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ measureDensity (U k).toHKMeasure m x ∧
        measureDensity (U k).toHKMeasure m x ≤ u0 * Real.exp (c_hi * ((k : ℝ) * τ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hinit : recoveryDensityClass m j₀ (U 0).toHKMeasure := hU0 ▸ hν₀
      refine ⟨by rw [hU0, hφ0], hinit.1, hinit.2.mono fun _ hx ↦ ?_⟩
      simpa only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, a0, u0] using hx
    | succ k ih =>
      intro hk
      have hlt : k < n := hk
      obtain ⟨hE_k, hac_k, hband_k⟩ := ih hlt.le
      have hak_pos : 0 < a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) := by positivity
      have hak_le : a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ a0 := by
        have h1 : Real.exp (-c_lo * ((k : ℝ) * τ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlo_nn) (by positivity))
        nlinarith
      have hbk_ge : u0 ≤ u0 * Real.exp (c_hi * ((k : ℝ) * τ)) := by
        have h1 : 1 ≤ Real.exp (c_hi * ((k : ℝ) * τ)) := Real.one_le_exp (by positivity)
        nlinarith
      obtain ⟨hac_next, hband_next⟩ := hstep hτ hτs hE_k hak_pos hak_le hbk_ge hac_k hband_k (hsteps k hlt)
      refine ⟨((hsteps k hlt).energy_le hτ).trans hE_k, hac_next, hband_next.mono fun x hx ↦ ?_⟩
      have hexp_lo : a0 * Real.exp (-c_lo * ((k : ℝ) * τ)) * Real.exp (-c_lo * τ) =
          a0 * Real.exp (-c_lo * (((k + 1 : ℕ) : ℝ) * τ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      have hexp_hi : u0 * Real.exp (c_hi * ((k : ℝ) * τ)) * Real.exp (c_hi * τ) =
          u0 * Real.exp (c_hi * (((k + 1 : ℕ) : ℝ) * τ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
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
  obtain ⟨_, hac_n, hband_n⟩ := hiter n le_rfl
  have hnτ : (n : ℝ) * τ ≤ T + 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le).trans
      (ceil_mul_le hτ hτ1 hT.le)
  have hlo : 1 / ((j₁ : ℝ) + 2) ≤ a0 * Real.exp (-c_lo * ((n : ℝ) * τ)) := by
    calc
      1 / ((j₁ : ℝ) + 2) ≤ 1 / (u0 * Real.exp (c_lo * (T + 1))) :=
        one_div_le_one_div_of_le (by positivity) hjLo
      _ = a0 * Real.exp (-(c_lo * (T + 1))) := by
        dsimp only [a0]; rw [Real.exp_neg, one_div, one_div, mul_inv]
      _ ≤ a0 * Real.exp (-c_lo * ((n : ℝ) * τ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ha0_pos.le
  have hhi : u0 * Real.exp (c_hi * ((n : ℝ) * τ)) ≤ (j₁ : ℝ) + 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hu0_pos.le).trans hjHi
  exact ⟨hac_n, hband_n.mono fun _ hx ↦ ⟨hlo.trans hx.1, hx.2.trans hhi⟩⟩

/-- `[on actual measures]` **`SHKDensityHorizon` → `(A3)` (`RegularSetA3`) on compact `X`.**
Extracts one-step density-preserving `SHK` JKO minimisers at `T = 1` and combines them with
`confinedNegPowerEnergy_compact_shk_cellPreparation_recovery` via `finiteSlope_recovery_of_bounded_steps`
and `cp_invariance_A3`. -/
theorem confinedNegPowerEnergy_compact_shk_A3_of_densityHorizon
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hD : SHKDensityHorizon (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) m) :
    RegularSetA3 (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure)
      (fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}) := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  let dens : ℕ → Set (SHKMeasure X) := fun j ↦ {z | recoveryDensityClass m j z.toHKMeasure}
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : X, 0 < V x + C0 := fun x ↦ by
    have hbx : b ≤ V x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  have hmono : Monotone dens := fun _ _ hij _ hz ↦ recoveryDensityClass_mono m hij hz
  apply cp_invariance_A3 hmono
  intro ν _
  obtain ⟨y, ℓs, us, hy_bnd, hy_lim, hφy_lim⟩ :=
    confinedNegPowerEnergy_compact_shk_cellPreparation_recovery m hq0 hq1 hV ν
  have hy_dom (n : ℕ) : y n ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV (y n).toHKMeasure).2.2.1
  let Good (_ : ℕ) (z : SHKMeasure X) : Prop := ∃ j : ℕ, recoveryDensityClass m j z.toHKMeasure
  obtain ⟨z, hz, hz_lim, hφz_lim⟩ := finiteSlope_recovery_of_bounded_steps (φ := φ) (Good := Good)
    hbot hlsc hy_dom hy_lim hφy_lim (by
      intro n
      obtain ⟨j₀, hj₀⟩ := exists_recoveryDensityClass_of_bounds m (μ := (y n).toHKMeasure) (hy_bnd n).2.2.1
        ⟨ℓs n, us n, (hy_bnd n).1, (hy_bnd n).2.1, (hy_bnd n).2.2.2⟩
      obtain ⟨j₁, τd, hτd, hstepD⟩ := hD j₀ (y n) hj₀ 1 one_pos
      refine ⟨τd, hτd, fun t ht htle ↦ ?_⟩
      obtain ⟨w, hw⟩ := confinedNegPowerEnergy_compact_shk_exists_mmStep m hq0 hq1 hV ht (y n)
      have hceil_pos : 1 ≤ ⌈(1 : ℝ) / t⌉₊ := Nat.ceil_pos.mpr (one_div_pos.mpr ht)
      let U1 : ℕ → SHKMeasure X := fun k ↦ if k = 0 then y n else w
      have hmem := hstepD t ht htle U1 rfl 1 hceil_pos fun k hk ↦ by
        have hk0 : k = 0 := Nat.lt_one_iff.mp hk
        subst hk0
        simpa only [U1, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false] using hw
      have hmem' : recoveryDensityClass m j₁ w.toHKMeasure := by
        simpa only [U1, one_ne_zero, ite_false] using hmem
      exact ⟨w, hw, j₁, hmem'⟩)
  exact ⟨z, fun n ↦ ⟨(hz n).1, (hz n).2.1⟩, hz_lim, hφz_lim⟩

/-- `[on actual measures]` **`SHKDensityHorizon` + `Sec8.SL` → `(A2)` (`RegularSetA2`) on compact `X`.**
Uses `cp_invariance_horizon` together with `Sec8.SL.isConvexitySet` on the sublevel `sublevel φ (g (φ ν₀))`,
so no global weak convexity is required. -/
theorem confinedNegPowerEnergy_compact_shk_A2_of_densityHorizon [GeodesicSpace (SHKMeasure X)]
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} {V : X → ℝ} {lamc g : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hSL : Sec8.SL (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) lamc g)
    (hD : SHKDensityHorizon (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) m) :
    RegularSetA2 (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure)
      (fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}) := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  let dens : ℕ → Set (SHKMeasure X) := fun j ↦ {z | recoveryDensityClass m j z.toHKMeasure}
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  have hmono : Monotone dens := fun _ _ hij _ hz ↦ recoveryDensityClass_mono m hij hz
  intro x₀ hx₀ T hT
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hx₀
  have hdom0 : x₀ ∈ dom φ :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV x₀.toHKMeasure).2.2.1
  let c₀ : ℝ := (φ x₀).toReal
  let cbar : ℝ := g c₀
  let ℓ₀ : ℝ := -lamc cbar
  have hℓ₀ : 0 ≤ ℓ₀ := neg_nonneg.mpr (hSL.lam_nonpos cbar)
  have hK : IsConvexitySet φ ℓ₀ (sublevel φ cbar) x₀ :=
    hSL.isConvexitySet le_rfl (le_of_eq (coe_toReal_of_mem_dom hbot hdom0).symm)
  obtain ⟨j₁, τd, hτd, hstepD⟩ := hD j₀ x₀ hj₀.1 T hT
  let τs : ℝ := min τd (min 1 (1 / (2 * ℓ₀ + 1)))
  have hτs_pos : 0 < τs := lt_min hτd (lt_min one_pos (by positivity))
  have hsmall : ℓ₀ * τs ≤ 1 / 2 := by
    have h1 : τs ≤ 1 / (2 * ℓ₀ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ℓ₀ + 1)).mp h1
    nlinarith
  have hH_dens : Horizon φ ℓ₀ (dens j₁) x₀ T τs :=
    ⟨hτs_pos, (min_le_right _ _).trans (min_le_left _ _), hsmall,
      fun τ hτ hτle U hU0 n hn hsteps ↦
        ⟨hstepD τ hτ (hτle.trans (min_le_left _ _)) U hU0 n hn hsteps,
          fun _ ↦ confinedNegPowerEnergy_compact_shk_exists_mmStep m hq0 hq1 hV hτ (U n)⟩⟩
  have hH_reg := cp_invariance_horizon hbot hmono hℓ₀ hK hj₀ hT.le hH_dens
  exact ⟨_, τs, hH_reg.pos, hH_reg.solvable⟩

end CompactSHKRecovery

/-! ## Sublevel flows on closed balls -/

section ClosedBallSHKFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Verification of `AbstractHyp` on any closed ball `B = closedBall x₀ R`
(`0 < R`)** for `confinedNegPowerEnergy` on `SHKMeasure B`. Discharges `(A1)` via canonical
`cp_semiconc_shk_indexed`, `(A2)` via `confinedNegPowerEnergy_compact_shk_A2_of_densityHorizon`
and `confinedNegPowerEnergy_shk_SL`, and `(A3)` via `confinedNegPowerEnergy_compact_shk_A3_of_densityHorizon`. -/
theorem confinedNegPowerEnergy_closedBall_shk_abstractHyp
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    SHKDensityHorizon φ_B m_B →
    ∃ κ : ℕ → ℝ, AbstractHyp φ_B (regularSet φ_B dens) κ := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  let _ : GeodesicSpace (SHKMeasure B) :=
    shk_geodesicSpace_closed_convex Metric.isClosed_closedBall (convex_closedBall x₀ R)
  intro m_B φ_B dens hD
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas, Subtype.coe_image_univ]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hint_B : (interior B).Nonempty :=
    ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩
  have hopen_B : m_B.IsOpenPosMeasure :=
    EVIPaper.isOpenPosMeasure_comap_convex m hB_meas (convex_closedBall x₀ R) hint_B
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  obtain ⟨b, hb⟩ := isCompact_univ.bddBelow_image hV_B.continuousOn
  let C0 : ℝ := 1 - b
  have hW_pos : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := fun x ↦ by
    have hbx : b ≤ (V ∘ (Subtype.val : B → E)) x := hb ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m_B hV_B hW_pos
  have hstrong : StronglyGeodesicallyConvex (confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))) lam :=
    confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R hU hBU hr hV hH
  have hSL := confinedNegPowerEnergy_shk_SL m_B hq0 hq1 hV_B hW_pos hW_int hstrong
  obtain ⟨κ, hκ⟩ := cp_semiconc_shk_indexed m_B
  have hmono : Monotone dens := fun _ _ hij _ hz ↦ recoveryDensityClass_mono m_B hij hz
  have hdom : ∀ j, dens j ⊆ dom φ_B := fun _ z _ ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B z.toHKMeasure).2.2.1
  exact ⟨κ, cp_invariance_mono hmono,
    cp_invariance_subset_dom hdom,
    fun _ _ hz ↦ cp_invariance_slope_fin hz,
    fun j ↦ ((hκ j).2 φ_B).toDerivGeomHyp,
    confinedNegPowerEnergy_compact_shk_A2_of_densityHorizon m_B hq0 hq1 hV_B hSL hD,
    confinedNegPowerEnergy_compact_shk_A3_of_densityHorizon m_B hq0 hq1 hV_B hD⟩

/-- `[on actual measures]` **§4.4bis Compact-Ball `SHK` Sublevel Flow Theorem (Proposition 4.3(4) &
Theorem 4.4 Step 1, from `SHKDensityHorizon`).**
On any closed ball `B = Metric.closedBall x₀ R` (`0 < R`) with admissible `(finrank ℝ E, q) ∈ QRange`,
`V` `C²` on open `U ⊇ B` with `ConeHessianLowerBound B V lam`, any admissible shift `C0`
(`∀ x : B, 0 < V x + C0`), any `K ≥ K0_B` (in particular an `$R$-independent` ambient `K0`!), and
`SHKDensityHorizon φ_B m_B`:
1. Unique compact-ball sublevel `SHK` semigroup `S` on ALL of `SHKMeasure B` (`dom φ_B = Set.univ`)
   with sublevel curvature `κ := confinedSHKLam lam C0 K`, sublevel contraction, semigroup property,
   monotone energy, base-solution uniqueness, and semigroup uniqueness;
2. `O(√τ)` uniform convergence on `[0, T]` of all geodesic interpolants of all exact schemes from
   regular initial data `ν₀ ∈ ⋃ j, regularSet φ_B dens j`;
3. Unconditional `∀ τ > 0` infinite exact schemes `IsMMScheme φ_B τ U` from every `ν₀ : SHKMeasure B`
   with the exact `O(τ^{1/4})` minimizing-movement rate `(4.9)` (`rateConst T (-κ c) √(c - (-C0 - K)) τ^{1/4}`). -/
theorem confinedNegPowerEnergy_closedBall_shk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam C0 K : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam)
    (hW_pos : ∀ x : Metric.closedBall x₀ R, 0 < V x.1 + C0)
    (hK : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : Metric.closedBall x₀ R, (V x.1 + C0) ^ (-(q / (1 - q))) ∂(m.comap (Subtype.val : Metric.closedBall x₀ R → E)) ≤ K) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    let κ := confinedSHKLam lam C0 K
    SHKDensityHorizon φ_B m_B →
    ∃ S : ℝ → SHKMeasure B → SHKMeasure B,
      (∀ ν : SHKMeasure B, S 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν : SHKMeasure B, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ_B (S b ν) ≤ φ_B (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure B, IsBaseSolution φ_B c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ ⋃ j, regularSet φ_B dens j, ∀ T : ℝ, 0 < T →
        ∃ C_reg τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
          ∀ U : ℕ → SHKMeasure B, U 0 = ν₀ → IsMMSchemeUpTo φ_B τ ⌈T / τ⌉₊ U →
            ∀ w : ℝ → SHKMeasure B, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
              ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (S t ν₀) ≤ C_reg * Real.sqrt τ) ∧
      (∀ S' : ℝ → SHKMeasure B → SHKMeasure B,
        (∀ ν : SHKMeasure B, S' 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S' t ν)) →
        ∀ ν : SHKMeasure B, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ U : ℕ → SHKMeasure B, U 0 = ν₀ ∧ IsMMScheme φ_B τ U) ∧
      (∀ {ν₀ : SHKMeasure B} {c τ : ℝ}, φ_B ν₀ = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure B}, IsMMScheme φ_B τ U → U 0 = ν₀ →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K)) * τ ^ ((1 : ℝ) / 4)) := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  let _ : GeodesicSpace (SHKMeasure B) :=
    shk_geodesicSpace_closed_convex Metric.isClosed_closedBall (convex_closedBall x₀ R)
  intro m_B φ_B dens κ hD
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas, Subtype.coe_image_univ]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  have hW_pos_B : ∀ x : B, 0 < (V ∘ (Subtype.val : B → E)) x + C0 := hW_pos
  have hW_int_B := confinedNegPowerEnergy_compact_shift_integrable (q := q) m_B hV_B hW_pos_B
  have hbot : NeverBot φ_B := fun ν ↦ confinedNegPowerEnergy_ne_bot m_B q _ ν.toHKMeasure
  have hlsc : LowerSemicontinuous φ_B :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m_B hq0 hq1 hV_B hW_pos_B hW_int_B
  have hstrong : StronglyGeodesicallyConvex (confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E))) lam :=
    confinedNegPowerEnergy_closedBall_stronglyConvex m x₀ R hU hBU hr hV hH
  have hSL_B := confinedNegPowerEnergy_shk_SL m_B hq0 hq1 hV_B hW_pos_B hW_int_B hstrong
  have hK' : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : B, ((V ∘ (Subtype.val : B → E)) x + C0) ^ (-(q / (1 - q))) ∂m_B ≤ K := hK
  obtain ⟨hanti, hnonpos, _, _⟩ := confinedSHKLam_rate_bounds lam C0 K
  have hSL : Sec8.SL φ_B κ (confinedSHKG lam C0 K) := by
    refine ⟨hnonpos, hanti, fun c₁ c₂ hle ↦ max_le_max hle (by linarith), fun c ↦ le_max_left _ _,
      fun c ν hν h0 h1 s hs ↦ ?_, fun c ν hν h0 h1 ↦ ?_⟩
    · exact (hSL_B.energy_le c ν hν h0 h1 s hs).trans
        (EReal.coe_le_coe_iff.mpr (max_le_max le_rfl (by linarith)))
    · exact (hSL_B.convex c ν hν h0 h1).mono (min_le_min_left 0 (by linarith))
  obtain ⟨κA, hA⟩ := confinedNegPowerEnergy_closedBall_shk_abstractHyp m x₀ hR hU hBU hr hV hH hD
  obtain ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ := sub_abstract hbot hlsc hSL hA
  have hdom_all : ∀ ν : SHKMeasure B, ν ∈ dom φ_B := fun ν ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B ν.toHKMeasure).2.2.1
  have hlower : ∀ ν : SHKMeasure B, ((-C0 - K : ℝ) : EReal) ≤ φ_B ν := fun ν ↦
    (EReal.coe_le_coe_iff.mpr (by linarith)).trans
      (confinedNegPowerEnergy_shk_ge_lower m_B hq0 hq1 hW_pos_B hW_int_B ν)
  refine ⟨S, fun ν ↦ h1 ν (hdom_all ν), h2, fun ν ↦ h3 ν (hdom_all ν), fun ν ↦ h4 ν (hdom_all ν),
    h5, h6, fun S' hS' ν t ht ↦ h7 S' (fun y _ ↦ hS' y) ν (hdom_all ν) t ht,
    fun τ hτ ν₀ ↦ confinedNegPowerEnergy_compact_shk_exists_scheme m_B hq0 hq1 hV_B hτ ν₀, ?_⟩
  intro ν₀ c τ hc hτ hτ1 hsmall U hU hU0 T t ht
  have hS0 : ∀ y ∈ sublevel φ_B c, S 0 y = y := fun y _ ↦ (h1 y (hdom_all y)).1
  have hbase : ∀ y ∈ sublevel φ_B c, IsBaseSolution φ_B c (κ c) (fun r ↦ S r y) := fun y hy ↦ by
    apply (h1 y (hdom_all y)).2.isBaseSolution
    rw [hS0 y hy]; exact hy
  exact sub_mm (φ := φ_B) (lamc := κ) (g := confinedSHKG lam C0 K) (S := S)
    (x := ν₀) (c := c) (m := -C0 - K) (τ := τ) (U := U) (T := T) (t := t)
    hbot hlsc hSL hc hS0 (fun s r hs hr y _ ↦ h3 y (hdom_all y) r s hr hs) hbase
    (fun y _ ↦ hlower y) hτ hτ1 hsmall hU hU0 ht

/-- `[on actual measures]` **§4.4bis Compact-Ball `SHK` Sublevel Flow directly from energy-aware
one-step multiplicative spherical density preservation** (plugging
`confinedNegPowerEnergy_compact_shk_densityHorizon_of_oneStep` into
`confinedNegPowerEnergy_closedBall_shk_flow`). -/
theorem confinedNegPowerEnergy_closedBall_shk_flow_of_oneStep_density
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam C0 K : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam)
    (hW_pos : ∀ x : Metric.closedBall x₀ R, 0 < V x.1 + C0)
    (hK : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : Metric.closedBall x₀ R, (V x.1 + C0) ^ (-(q / (1 - q))) ∂(m.comap (Subtype.val : Metric.closedBall x₀ R → E)) ≤ K) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    let κ := confinedSHKLam lam C0 K
    (∀ (j₀ : ℕ) (C : ℝ), ∃ (τ_step c_lo c_hi : ℝ), 0 < τ_step ∧ 0 ≤ c_lo ∧ 0 ≤ c_hi ∧
      ∀ {τ : ℝ} {μ ν : SHKMeasure B} {a b : ℝ},
        0 < τ → τ ≤ τ_step →
        φ_B μ ≤ (C : EReal) →
        0 < a → a ≤ 1 / ((j₀ : ℝ) + 2) → ((j₀ : ℝ) + 2) ≤ b →
        μ.toProbabilityMeasure.toMeasure ≪ m_B →
        (∀ᵐ x ∂m_B, a ≤ measureDensity μ.toHKMeasure m_B x ∧ measureDensity μ.toHKMeasure m_B x ≤ b) →
        IsMMStep φ_B τ μ ν →
        ν.toProbabilityMeasure.toMeasure ≪ m_B ∧
          ∀ᵐ x ∂m_B, min (1 / ((j₀ : ℝ) + 2)) (a * Real.exp (-c_lo * τ)) ≤
              measureDensity ν.toHKMeasure m_B x ∧
            measureDensity ν.toHKMeasure m_B x ≤ max ((j₀ : ℝ) + 2) (b * Real.exp (c_hi * τ))) →
    ∃ S : ℝ → SHKMeasure B → SHKMeasure B,
      (∀ ν : SHKMeasure B, S 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν : SHKMeasure B, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ_B (S b ν) ≤ φ_B (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure B, IsBaseSolution φ_B c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ ⋃ j, regularSet φ_B dens j, ∀ T : ℝ, 0 < T →
        ∃ C_reg τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
          ∀ U : ℕ → SHKMeasure B, U 0 = ν₀ → IsMMSchemeUpTo φ_B τ ⌈T / τ⌉₊ U →
            ∀ w : ℝ → SHKMeasure B, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
              ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (S t ν₀) ≤ C_reg * Real.sqrt τ) ∧
      (∀ S' : ℝ → SHKMeasure B → SHKMeasure B,
        (∀ ν : SHKMeasure B, S' 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S' t ν)) →
        ∀ ν : SHKMeasure B, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ U : ℕ → SHKMeasure B, U 0 = ν₀ ∧ IsMMScheme φ_B τ U) ∧
      (∀ {ν₀ : SHKMeasure B} {c τ : ℝ}, φ_B ν₀ = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure B}, IsMMScheme φ_B τ U → U 0 = ν₀ →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K)) * τ ^ ((1 : ℝ) / 4)) := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens κ hOne
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas, Subtype.coe_image_univ]
    exact (isCompact_closedBall x₀ R).measure_lt_top
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  exact confinedNegPowerEnergy_closedBall_shk_flow m x₀ hR hU hBU hr hV hH hW_pos hK
    (confinedNegPowerEnergy_compact_shk_densityHorizon_of_oneStep m_B hq0 hq1 hV_B hOne)

/-- `[on actual measures]` **Concrete §4.4bis compact-ball `SHK` sublevel flow for
`V(x) = α + β (1 + ‖x‖²)^{p/2}` on `Metric.closedBall x₀ R` (`0 < R`, `QRange`, `0 < β`,
`d(1-q)/q < p`)** with the global `$R$-independent` curvature function
`confinedSHKLam (2 * α) (1 - α) K0` matching `E6GlobalSHKExhaustion`. -/
theorem confinedNegPowerEnergy_smoothPower_closedBall_shk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (x₀ : E) {R : ℝ} (hR : 0 < R) :
    let B : Set E := Metric.closedBall x₀ R
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    let C0 : ℝ := 1 - α
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    let κ := confinedSHKLam (2 * α) C0 K0
    SHKDensityHorizon φ_B m_B →
    ∃ S : ℝ → SHKMeasure B → SHKMeasure B,
      (∀ ν : SHKMeasure B, S 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν : SHKMeasure B, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ_B (S b ν) ≤ φ_B (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure B, IsBaseSolution φ_B c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ ⋃ j, regularSet φ_B dens j, ∀ T : ℝ, 0 < T →
        ∃ C_reg τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
          ∀ U : ℕ → SHKMeasure B, U 0 = ν₀ → IsMMSchemeUpTo φ_B τ ⌈T / τ⌉₊ U →
            ∀ w : ℝ → SHKMeasure B, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
              ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (S t ν₀) ≤ C_reg * Real.sqrt τ) ∧
      (∀ S' : ℝ → SHKMeasure B → SHKMeasure B,
        (∀ ν : SHKMeasure B, S' 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S' t ν)) →
        ∀ ν : SHKMeasure B, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ U : ℕ → SHKMeasure B, U 0 = ν₀ ∧ IsMMScheme φ_B τ U) ∧
      (∀ {ν₀ : SHKMeasure B} {c τ : ℝ}, φ_B ν₀ = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure B}, IsMMScheme φ_B τ U → U 0 = ν₀ →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4)) := by
  intro B V C0 K0
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβ.le
  obtain ⟨_, hW_pos, hW_int⟩ :=
    smoothPower_shift_integrable m hq0 hq1 hβ hp (α := α) (C0 := 1 - α) (by linarith)
  have hH_B : ConeHessianLowerBound B V (2 * α) := fun x _ v a ↦ hV_H x (mem_univ x) v a
  have hK_le : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : B, (V x.1 + C0) ^ (-(q / (1 - q))) ∂(m.comap (Subtype.val : B → E)) ≤ K0 :=
    confinedWeight_subdomain_bound m Metric.isClosed_closedBall.measurableSet hq0 hq1 hW_pos hW_int
  exact confinedNegPowerEnergy_closedBall_shk_flow m x₀ hR isOpen_univ (subset_univ B)
    hr hV_c2.contDiffOn hH_B (fun x ↦ hW_pos x.1) hK_le

/-- `[on actual measures]` **UNCONDITIONAL Constant-Potential Compact-Ball `SHK` Sublevel Flow**
(`V ≡ v`, any `v : ℝ`, any positive-radius ball `B = Metric.closedBall x₀ R`, admissible `QRange`,
ZERO density-horizon hypothesis!).
Discharges `SHKDensityHorizon` unconditionally via `confinedNegPowerEnergy_compact_const_eq_relaxed`
and canonical `cp_invariance_shk_density_step` (exact density-interval invariance at every `τ > 0`). -/
theorem confinedNegPowerEnergy_const_closedBall_shk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R q : ℝ} (hR : 0 < R) (hr : QRange (Module.finrank ℝ E) q) (v : ℝ) :
    let B : Set E := Metric.closedBall x₀ R
    letI := (Metric.isClosed_closedBall (x := x₀) (ε := R)).completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦ confinedNegPowerEnergy m_B q (fun _ ↦ v) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    let C0 : ℝ := 1 - v
    let K0_B : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ _ : B, ((v + C0 : ℝ) ^ (-(q / (1 - q)))) ∂m_B
    let κ := confinedSHKLam (2 * v) C0 K0_B
    ∃ S : ℝ → SHKMeasure B → SHKMeasure B,
      (∀ ν : SHKMeasure B, S 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν : SHKMeasure B, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ_B (S b ν) ≤ φ_B (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure B, IsBaseSolution φ_B c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ ⋃ j, regularSet φ_B dens j, ∀ T : ℝ, 0 < T →
        ∃ C_reg τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
          ∀ U : ℕ → SHKMeasure B, U 0 = ν₀ → IsMMSchemeUpTo φ_B τ ⌈T / τ⌉₊ U →
            ∀ w : ℝ → SHKMeasure B, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
              ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (S t ν₀) ≤ C_reg * Real.sqrt τ) ∧
      (∀ S' : ℝ → SHKMeasure B → SHKMeasure B,
        (∀ ν : SHKMeasure B, S' 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S' t ν)) →
        ∀ ν : SHKMeasure B, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ U : ℕ → SHKMeasure B, U 0 = ν₀ ∧ IsMMScheme φ_B τ U) ∧
      (∀ {ν₀ : SHKMeasure B} {c τ : ℝ}, φ_B ν₀ = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure B}, IsMMScheme φ_B τ U → U 0 = ν₀ →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0_B)) * τ ^ ((1 : ℝ) / 4)) := by
  intro B
  let _ := (Metric.isClosed_closedBall (x := x₀) (ε := R)).completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B dens C0 K0_B κ
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hmB : m_B univ = m B := by
    change m.comap Subtype.val univ = m B
    rw [comap_subtype_coe_apply hB, Subtype.coe_image_univ]
  let _ : IsFiniteMeasure m_B := ⟨hmB ▸ (isCompact_closedBall x₀ R).measure_lt_top⟩
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hH : ConeHessianLowerBound Set.univ (fun _ : E ↦ v) (2 * v) := by
    simpa only [zero_mul, add_zero] using
      (smoothPowerPotential_coneHessian (E := E) (α := v) (m := 0) (β := 0) le_rfl le_rfl).2
  obtain ⟨hE, heq⟩ := confinedNegPowerEnergy_compact_const_eq_relaxed m_B hq0 hq1 v
  have hD : SHKDensityHorizon φ_B m_B := by
    intro j₀ ν₀ hν₀ T _
    refine ⟨j₀, 1, zero_lt_one, fun τ hτ _ U hU0 n _ hsteps ↦ ?_⟩
    have hinit : recoveryDensityClass m_B j₀ (U 0).toHKMeasure := hU0 ▸ hν₀
    have hsteps' : ∀ k < n, IsMMStep (fun z : SHKMeasure B ↦
        relaxedEnergy (fun r ↦ negPow q r + v * r) hE m_B z.toHKMeasure
          (energyNegative_ne_top_of_finite_reference hE m_B z.toHKMeasure)) τ (U k) (U (k + 1)) := by
      intro k hk
      have hs := hsteps k hk
      change IsMMStep (fun z : SHKMeasure B ↦ confinedNegPowerEnergy m_B q (fun _ ↦ v) z.toHKMeasure)
        τ (U k) (U (k + 1)) at hs
      simpa only [heq] using hs
    exact (cp_invariance_shk_density_step m_B hE hτ U hinit n hsteps').1
  exact confinedNegPowerEnergy_closedBall_shk_flow (V := fun _ ↦ v) m x₀ hR isOpen_univ (subset_univ B)
    hr contDiffOn_const (fun x _ ↦ hH x (mem_univ x))
    (fun _ ↦ by dsimp only [C0]; linarith) le_rfl hD

end ClosedBallSHKFlow

/-! ## The positive-time density bound -/

section DiscreteInstantCreationPassage

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-- `[on actual measures]` **Proposition 4.3(3)–(4) discrete-to-continuous passage `(4.7d) → (4.10)`
on compact `X`.**
On a compact metric space `X` with `[GeodesicSpace (SHKMeasure X)]` and finite open-positive
reference `m`, given `0 < q < 1`, continuous `V`, any shift `A : ℝ` with `∀ x, 0 < V x + A`
(e.g. the global `$R$-independent` `A = C0 + K0`), a sublevel convexity pair `hSL : Sec8.SL φ κ g`,
a semigroup `S` on `SHKMeasure X` satisfying `hS`, `hsemi`, and sublevel contraction `hcontr`, and
the Proposition 4.3(3) discrete scheme lower bound `(4.7d)` along exact schemes started at positive
bounded probability densities (`recoveryDensityClass m j₀`), the continuous universal instant-creation
density floor `(4.10)` holds for **EVERY** `ν₀ : SHKMeasure X` and **EVERY** `t > 0`:
`∀ᵐ x ∂m, (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤ measureDensity (S t ν₀).toHKMeasure m x`. -/
theorem confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete [GeodesicSpace (SHKMeasure X)]
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q A : ℝ} {V : X → ℝ} {κ g : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hVA_pos : ∀ x : X, 0 < V x + A)
    (hSL : Sec8.SL (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) κ g)
    {S : ℝ → SHKMeasure X → SHKMeasure X}
    (hS : ∀ ν : SHKMeasure X, S 0 ν = ν ∧
      IsSublevelSolution (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) κ
        (fun t ↦ S t ν))
    (hsemi : ∀ ν : SHKMeasure X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν))
    (hcontr : ∀ c : ℝ, ∀ ν₀ ∈ sublevel (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) c,
      ∀ ν₁ ∈ sublevel (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) c,
      ∀ t : ℝ, 0 ≤ t → dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁)
    (hdisc : ∀ (j₀ : ℕ) (ν₀ : SHKMeasure X), recoveryDensityClass m j₀ ν₀.toHKMeasure →
      ∃ (τ_ic D_ic : ℝ), 0 < τ_ic ∧ 0 ≤ D_ic ∧ D_ic * τ_ic / 3 < 1 ∧
        ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_ic →
          ∀ {U : ℕ → SHKMeasure X}, U 0 = ν₀ →
            IsMMScheme (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ U →
            ∀ n : ℕ, 1 ≤ n →
              ∀ᵐ x ∂m,
                (q / (V x + A + 1 / (2 * (τ * (1 - D_ic * τ / 3)) * instantCreationSeq q n))) ^
                    (1 / (1 - q)) ≤
                  measureDensity (U n).toHKMeasure m x) :
    ∀ (ν₀ : SHKMeasure X) {t : ℝ}, 0 < t →
      ∀ᵐ x ∂m,
        (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
          measureDensity (S t ν₀).toHKMeasure m x := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  obtain ⟨bV, hbV⟩ := isCompact_univ.bddBelow_image hV.continuousOn
  let C0 : ℝ := 1 - bV
  have hW_pos : ∀ x : X, 0 < V x + C0 := fun x ↦ by
    have hbx : bV ≤ V x := hbV ⟨x, mem_univ x, rfl⟩
    dsimp only [C0]; linarith
  have hW_int := confinedNegPowerEnergy_compact_shift_integrable (q := q) m hV hW_pos
  have hlsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_confinedNegPowerEnergy_shk m hq0 hq1 hV hW_pos hW_int
  let m_low : ℝ := -C0 - (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
  have hm_low : ∀ z : SHKMeasure X, (m_low : EReal) ≤ φ z :=
    confinedNegPowerEnergy_shk_ge_lower m hq0 hq1 hW_pos hW_int
  have hdom_all : ∀ z : SHKMeasure X, z ∈ dom φ := fun z ↦
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV z.toHKMeasure).2.2.1
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  -- Step 1: Pass `τ_k = t / (k + 1) ↓ 0` for every positive bounded density `ν₀`
  have hstep_dens : ∀ (j₀ : ℕ) (ν₀ : SHKMeasure X), recoveryDensityClass m j₀ ν₀.toHKMeasure →
      ∀ {t : ℝ}, 0 < t →
        ∀ᵐ x ∂m,
          (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
            measureDensity (S t ν₀).toHKMeasure m x := by
    intro j₀ ν₀ hν₀ t ht
    obtain ⟨τ_ic, D_ic, hτ_ic, hD_nn, hD_lt, hdisc_ν₀⟩ := hdisc j₀ ν₀ hν₀
    let c : ℝ := (φ ν₀).toReal
    have hc : φ ν₀ = (c : EReal) := (coe_toReal_of_mem_dom hbot (hdom_all ν₀)).symm
    let ℓ : ℝ := -κ c
    have hℓ_nn : 0 ≤ ℓ := neg_nonneg.mpr (hSL.lam_nonpos c)
    let τ : ℕ → ℝ := fun k ↦ t / ((k : ℝ) + 1)
    have hτ_pos (k : ℕ) : 0 < τ k := div_pos ht (by positivity)
    have hτ_zero : Tendsto τ atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [τ, div_eq_mul_inv, mul_zero] using h1.const_mul t
    -- Pick an infinite exact scheme `U k` for each step `τ k`
    have hex_sch (k : ℕ) : ∃ U : ℕ → SHKMeasure X, U 0 = ν₀ ∧ IsMMScheme φ (τ k) U :=
      confinedNegPowerEnergy_compact_shk_exists_scheme m hq0 hq1 hV (hτ_pos k) ν₀
    choose U hU0 hUsch using hex_sch
    -- Convergence `U k (k + 1) → S t ν₀` via `Sec8.sub_mm`
    have hconv_node : Tendsto (fun k : ℕ ↦ U k (k + 1)) atTop (𝓝 (S t ν₀)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hrate_ev : ∀ᶠ k : ℕ in atTop,
          dist (U k (k + 1)) (S t ν₀) ≤
            rateConst t ℓ * Real.sqrt (c - m_low) * (τ k) ^ ((1 : ℝ) / 4) := by
        have hcut : 0 < min 1 (1 / (12 * ℓ + 1)) := lt_min one_pos (by positivity)
        filter_upwards [hτ_zero.eventually (gt_mem_nhds hcut)] with k hk
        have hτ1 : τ k ≤ 1 := (hk.trans_le (min_le_left _ _)).le
        have hτℓ : τ k ≤ 1 / (12 * ℓ + 1) := (hk.trans_le (min_le_right _ _)).le
        have hsmall : 12 * (-κ c) * τ k ≤ 1 := by
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * ℓ + 1)).mp hτℓ
          change 12 * ℓ * τ k ≤ 1
          nlinarith [hτ_pos k]
        have hS0 : ∀ y ∈ sublevel φ c, S 0 y = y := fun y _ ↦ (hS y).1
        have hbase : ∀ y ∈ sublevel φ c, IsBaseSolution φ c (κ c) (fun r ↦ S r y) := fun y hy ↦ by
          apply (hS y).2.isBaseSolution
          rw [hS0 y hy]; exact hy
        have hmm := sub_mm (φ := φ) (lamc := κ) (g := g) (S := S)
          (x := ν₀) (c := c) (m := m_low) (τ := τ k) (U := U k) (T := t) (t := t)
          hbot hlsc hSL hc hS0 (fun s r hs hr y _ ↦ hsemi y r s hr hs) hbase
          (fun y _ ↦ hm_low y) (hτ_pos k) hτ1 hsmall (hUsch k) (hU0 k) ⟨ht.le, le_rfl⟩
        have hnode : piecewiseConstant (τ k) (U k) t = U k (k + 1) := by
          have hmul : ((k + 1 : ℕ) : ℝ) * τ k = t := by
            dsimp only [τ]
            push_cast
            exact mul_div_cancel₀ t (by positivity : ((k : ℝ) + 1) ≠ 0)
          conv_lhs => rw [← hmul]
          exact piecewiseConstant_node (hτ_pos k) (U k) (k + 1)
        rw [hnode, dist_comm] at hmm
        exact hmm
      have hrhs_zero : Tendsto (fun k : ℕ ↦ rateConst t ℓ * Real.sqrt (c - m_low) * (τ k) ^ ((1 : ℝ) / 4))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun k : ℕ ↦ (τ k) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
          have hcont : ContinuousAt (fun r : ℝ ↦ r ^ ((1 : ℝ) / 4)) 0 :=
            Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))
          simpa only [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)] using
            hcont.tendsto.comp hτ_zero
        simpa only [mul_zero] using hpow.const_mul (rateConst t ℓ * Real.sqrt (c - m_low))
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hrate_ev hrhs_zero
    -- Pass each slack `ε_r = 1 / (r + 1)` via `shk_isClosed_density_lowerBound`
    let f_slack : ℕ → X → ℝ := fun r x ↦
      (q / (V x + A + 1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1))) ^ (1 / (1 - q))
    have htime := instantCreation_time_limit hq1 ht D_ic
    have hslack_ae : ∀ r : ℕ, ∀ᵐ x ∂m, f_slack r x ≤ measureDensity (S t ν₀).toHKMeasure m x := by
      intro r
      have hε : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
      have hev_τ : ∀ᶠ k : ℕ in atTop, τ k ≤ τ_ic :=
        (hτ_zero.eventually (gt_mem_nhds hτ_ic)).mono fun _ h ↦ h.le
      have hev_u : ∀ᶠ k : ℕ in atTop,
          1 / (2 * (τ k * (1 - D_ic * τ k / 3)) * instantCreationSeq q (k + 1)) ≤
            1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1) :=
        (htime.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono fun _ h ↦ h.le
      obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hev_τ.and hev_u)
      have hmeas_fr : Measurable (f_slack r) := by
        dsimp only [f_slack]; fun_prop
      have hclosed := shk_isClosed_density_lowerBound m hmeas_fr
      have hmem_k : ∀ k : ℕ, U (k + K0) (k + K0 + 1) ∈
          {η : SHKMeasure X | ∀ᵐ x ∂m, f_slack r x ≤ measureDensity η.toHKMeasure m x} := by
        intro k
        have hge : K0 ≤ k + K0 := Nat.le_add_left K0 k
        obtain ⟨hτle, hule⟩ := hK0 (k + K0) hge
        have hdisc_k := hdisc_ν₀ (hτ_pos (k + K0)) hτle (hU0 (k + K0)) (hUsch (k + K0))
          (k + K0 + 1) (Nat.succ_pos _)
        refine hdisc_k.mono fun x hx ↦ le_trans ?_ hx
        have hu_pos : 0 < 2 * (τ (k + K0) * (1 - D_ic * τ (k + K0) / 3)) *
            instantCreationSeq q (k + K0 + 1) := by
          have h1D : 0 < 1 - D_ic * τ (k + K0) / 3 := by
            have : D_ic * τ (k + K0) / 3 ≤ D_ic * τ_ic / 3 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτle hD_nn) (by norm_num)
            linarith
          have hu_ge1 : 0 < instantCreationSeq q (k + K0 + 1) := by
            rcases k + K0 with _ | j
            · change (0 : ℝ) < 1; exact zero_lt_one
            · exact zero_lt_one.trans ((instantCreationSeq_spec hq1).2.1 (j + 1) (Nat.succ_pos j)).1
          exact mul_pos (mul_pos two_pos (mul_pos (hτ_pos _) h1D)) hu_ge1
        have hden_pos : 0 < V x + A + 1 / (2 * (τ (k + K0) * (1 - D_ic * τ (k + K0) / 3)) *
            instantCreationSeq q (k + K0 + 1)) :=
          add_pos (hVA_pos x) (one_div_pos.mpr hu_pos)
        have hden_le : V x + A + 1 / (2 * (τ (k + K0) * (1 - D_ic * τ (k + K0) / 3)) *
            instantCreationSeq q (k + K0 + 1)) ≤
            V x + A + 1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1) := by linarith
        have hfrac_le : q / (V x + A + 1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1)) ≤
            q / (V x + A + 1 / (2 * (τ (k + K0) * (1 - D_ic * τ (k + K0) / 3)) *
              instantCreationSeq q (k + K0 + 1))) :=
          div_le_div_of_nonneg_left hq0.le hden_pos hden_le
        exact Real.rpow_le_rpow (div_nonneg hq0.le (hden_pos.trans_le hden_le).le) hfrac_le
          (one_div_nonneg.mpr h1q_pos.le)
      have hconv_shift : Tendsto (fun k : ℕ ↦ U (k + K0) (k + K0 + 1)) atTop (𝓝 (S t ν₀)) :=
        (tendsto_add_atTop_iff_nat K0).mpr hconv_node
      exact hclosed.mem_of_tendsto hconv_shift (Eventually.of_forall hmem_k)
    -- Intersect countably over `r : ℕ` and let `r → ∞`
    filter_upwards [ae_all_iff.mpr hslack_ae] with x hx
    have hden0_pos : 0 < V x + A + 1 / (4 * (1 - q) * t) :=
      add_pos (hVA_pos x) (by positivity)
    have hlim_x : Tendsto (fun r : ℕ ↦ f_slack r x) atTop
        (𝓝 ((q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)))) := by
      have hinv : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hden_lim : Tendsto (fun r : ℕ ↦ V x + A + 1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1))
          atTop (𝓝 (V x + A + 1 / (4 * (1 - q) * t))) := by
        simpa only [add_zero] using (tendsto_const_nhds.add hinv)
      have hfrac_lim : Tendsto (fun r : ℕ ↦ q / (V x + A + 1 / (4 * (1 - q) * t) + 1 / ((r : ℝ) + 1)))
          atTop (𝓝 (q / (V x + A + 1 / (4 * (1 - q) * t)))) :=
        tendsto_const_nhds.div hden_lim hden0_pos.ne'
      have hqfrac_pos : 0 < q / (V x + A + 1 / (4 * (1 - q) * t)) := div_pos hq0 hden0_pos
      exact (Real.continuousAt_rpow_const _ _ (Or.inl hqfrac_pos.ne')).tendsto.comp hfrac_lim
    exact le_of_tendsto' hlim_x hx
  -- Step 2: Extend from positive bounded densities to ALL `ν₀ : SHKMeasure X` by recovery + contraction
  intro ν₀ t ht
  obtain ⟨y, ℓs, us, hy_bnd, hy_lim, hφy_lim⟩ :=
    confinedNegPowerEnergy_compact_shk_cellPreparation_recovery m hq0 hq1 hV ν₀
  let C_lim : ℝ := (φ ν₀).toReal + 1
  have hν₀_lt : φ ν₀ < (C_lim : EReal) := by
    rw [← coe_toReal_of_mem_dom hbot (hdom_all ν₀), EReal.coe_lt_coe_iff]
    dsimp only [C_lim]; linarith
  have hev_sub : ∀ᶠ n : ℕ in atTop, y n ∈ sublevel φ C_lim :=
    ((tendsto_order.1 hφy_lim).2 _ hν₀_lt).mono fun _ h ↦ h.le
  have hS_lim : Tendsto (fun n : ℕ ↦ S t (y n)) atTop (𝓝 (S t ν₀)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdist_y : Tendsto (fun n : ℕ ↦ dist (y n) ν₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hy_lim
    have hbd : ∀ᶠ n : ℕ in atTop, dist (S t (y n)) (S t ν₀) ≤ Real.exp (-κ C_lim * t) * dist (y n) ν₀ :=
      hev_sub.mono fun n hn ↦ hcontr C_lim (y n) hn ν₀ hν₀_lt.le t ht.le
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hbd
      (by simpa only [mul_zero] using hdist_y.const_mul (Real.exp (-κ C_lim * t)))
  have hmeas_floor : Measurable (fun x : X ↦ (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))) := by
    fun_prop
  have hclosed := shk_isClosed_density_lowerBound m hmeas_floor
  refine hclosed.mem_of_tendsto hS_lim (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨j₀, hj₀⟩ := exists_recoveryDensityClass_of_bounds m (μ := (y n).toHKMeasure) (hy_bnd n).2.2.1
    ⟨ℓs n, us n, (hy_bnd n).1, (hy_bnd n).2.1, (hy_bnd n).2.2.2⟩
  exact hstep_dens j₀ (y n) hj₀ ht

end DiscreteInstantCreationPassage

/-! ## Exhaustion by flows constructed on closed balls -/

section GlobalSHKFromBallHorizons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- E6 Theorem 4.4 from density horizons on balls. The returned ball flows have the
ambient sublevel rate and approximate the same global semigroup uniformly on each finite
time interval for compactly supported finite-energy data. The positive-time floor uses
the additional discrete hypothesis (4.7d). Quantitative conclusion by codex. -/
theorem confinedNegPowerEnergy_global_shk_exhaustion_of_ball_horizons
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hD : ∀ R : ℝ, Rmin ≤ R → 0 < R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let m_B : Measure B := m.comap (Subtype.val : B → E)
      let φ_B : SHKMeasure B → EReal := fun ν ↦
        confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
      SHKDensityHorizon φ_B m_B) :
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ : ℝ → ℝ := confinedSHKLam lam C0 K0
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    let floor : ℝ → E → ℝ := fun t x ↦ (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))
    0 < β ∧
    ∃ (S F_ext : ℝ → SHKMeasure E → SHKMeasure E),
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ c, ∀ ν₁ ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure E, IsBaseSolution φ c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → SHKMeasure E → SHKMeasure E,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∃ F : (R : ℝ) → ℝ → SHKMeasure (Metric.closedBall (0 : E) R) →
          SHKMeasure (Metric.closedBall (0 : E) R),
        (∀ R : ℝ, max Rmin 1 ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          let φ_B : SHKMeasure B → EReal := fun ν ↦
            confinedNegPowerEnergy (m.comap (Subtype.val : B → E)) q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
          ∀ ν : SHKMeasure B, F R 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ F R t ν)) ∧
        (∀ R₀ : ℝ, ∀ ν₀ ∈ dom φ,
          (ν₀.toProbabilityMeasure : Measure E) (Metric.closedBall (0 : E) R₀)ᶜ = 0 →
          ∀ T : ℝ, 0 < T →
            ∃ C₂ R₁ : ℝ, 0 ≤ C₂ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
              ∀ R : ℝ, R₁ ≤ R → ∀ t ∈ Icc (0 : ℝ) T,
                dist (extendFlow (SHKMeasure.extend (s := Metric.closedBall (0 : E) R)) (F R) t ν₀)
                  (S t ν₀) ≤ C₂ * R ^ (-(β / 6)))) ∧
      (∀ τ : ℝ, 0 < τ → ∀ ν₀ : SHKMeasure E, ∃ ν : SHKMeasure E, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ) ∧
      (∀ {x : SHKMeasure E} {c τ : ℝ}, φ x = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure E}, IsMMScheme φ τ U → U 0 = x →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t x) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4)) ∧
      IsLinearSublevelExtensionOn φ S F_ext Set.univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
      (∀ t ≥ 0, Continuous (F_ext t) ∧
        ∀ G : SHKMeasure E → SHKMeasure E, Continuous G →
          (∀ ν ∈ dom φ, G ν = S t ν) → G = F_ext t) ∧
      ((∀ R : ℝ, max Rmin 1 ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          let m_B : Measure B := m.comap (Subtype.val : B → E)
          let φ_B : SHKMeasure B → EReal := fun ν ↦
            confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
          ∀ (j₀ : ℕ) (ν₀ : SHKMeasure B), recoveryDensityClass m_B j₀ ν₀.toHKMeasure →
            ∃ (τ_ic D_ic : ℝ), 0 < τ_ic ∧ 0 ≤ D_ic ∧ D_ic * τ_ic / 3 < 1 ∧
              ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_ic →
                ∀ {U : ℕ → SHKMeasure B}, U 0 = ν₀ → IsMMScheme φ_B τ U →
                  ∀ n : ℕ, 1 ≤ n →
                    ∀ᵐ x : B ∂m_B,
                      (q / (V x.1 + (C0 + K0) +
                          1 / (2 * (τ * (1 - D_ic * τ / 3)) * instantCreationSeq q n))) ^
                          (1 / (1 - q)) ≤
                        measureDensity (U n).toHKMeasure m_B x) →
        ∀ ν : SHKMeasure E, ∀ t > 0,
          IsSublevelSolution φ κ (fun h ↦ F_ext (t + h) ν) ∧
            ∀ᵐ x ∂m, floor t x ≤ measureDensity (F_ext t ν).toHKMeasure m x) := by
  intro φ K0 κ β floor
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hV_cont : Continuous V := hV.continuous
  have hconf : Tendsto V (cocompact E) atTop := tendsto_cocompact_of_power_growth ha₀ hp_pos hgrow
  have hW_conf : Tendsto (fun x : E ↦ V x + C0) (cocompact E) atTop :=
    hconf.atTop_add tendsto_const_nhds
  obtain ⟨c_min, hcmin_pos, hW_lo⟩ :=
    exists_pos_lower_bound_of_tendsto_atTop (hV_cont.add continuous_const) hW_pos hW_conf
  have hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    integrable_power_weight_of_growth (B₀ := B₀ - C0) m hq0 hq1 hcmin_pos ha₀ hp
      (hV_cont.add continuous_const).aestronglyMeasurable (fun x ↦ hW_lo x)
      (fun x ↦ by linarith [hgrow x])
  have hK0_nn : 0 ≤ K0 := by
    dsimp only [K0]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    exact mul_nonneg (by positivity) (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  let Rmin' : ℝ := max Rmin 1
  -- Construct compact-ball sublevel flows `F R` for all `R ≥ Rmin'` at the common ambient rate `κ`
  have hball_exists : ∀ R : ℝ,
      ∃ FR : ℝ → SHKMeasure (Metric.closedBall (0 : E) R) → SHKMeasure (Metric.closedBall (0 : E) R),
        Rmin' ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          let m_B : Measure B := m.comap (Subtype.val : B → E)
          let φ_B : SHKMeasure B → EReal := fun ν ↦
            confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
          (∀ ν : SHKMeasure B, FR 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ FR t ν)) ∧
          (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
            dist (FR t ν₀) (FR t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
          (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → FR (t + s) ν = FR t (FR s ν)) := by
    intro R
    by_cases hR : Rmin' ≤ R
    · have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right Rmin 1).trans hR)
      have hR_min : Rmin ≤ R := (le_max_left Rmin 1).trans hR
      have hK_le : (1 - q) * (2 * q) ^ (q / (1 - q)) *
          ∫ x : Metric.closedBall (0 : E) R, (V x.1 + C0) ^ (-(q / (1 - q)))
            ∂(m.comap (Subtype.val : Metric.closedBall (0 : E) R → E)) ≤ K0 :=
        confinedWeight_subdomain_bound m Metric.isClosed_closedBall.measurableSet hq0 hq1 hW_pos hW_int
      obtain ⟨FR, h1, h2, h3, -, -, -, -, -, -⟩ :=
        confinedNegPowerEnergy_closedBall_shk_flow m (0 : E) hR_pos isOpen_univ (subset_univ _)
          hr hV.contDiffOn (fun x _ v a ↦ hH x (mem_univ x) v a) (fun x ↦ hW_pos x.1) hK_le
          (hD R hR_min hR_pos)
      exact ⟨FR, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ ν ↦ ν, fun h ↦ absurd h hR⟩
  choose F hF_spec using hball_exists
  obtain ⟨hβ, S, F_ext, hS1, hS2, hS3, hS4, hS5, hS6, hrate, hJKO, hMM, hExt, hCont, hIC⟩ :=
    confinedNegPowerEnergy_global_shk_exhaustion (Rmin := Rmin') m hr hV hH ha₀ hp hgrow hW_pos F
      (fun R hR ν _ ↦ (hF_spec R hR).1 ν)
  refine ⟨hβ, S, F_ext, hS1, hS2, hS3, hS4, hS5, hS6,
    ⟨F, fun R hR ↦ (hF_spec R hR).1, hrate⟩, hJKO, hMM, hExt, hCont, ?_⟩
  intro hdisc_all
  refine hIC fun R hR ↦ ?_
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right Rmin 1).trans hR)
  let B : Set E := Metric.closedBall (0 : E) R
  let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let _ : GeodesicSpace (SHKMeasure B) :=
    shk_geodesicSpace_closed_convex Metric.isClosed_closedBall (convex_closedBall (0 : E) R)
  let m_B : Measure B := m.comap (Subtype.val : B → E)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hfin_B : IsFiniteMeasure m_B := by
    refine ⟨?_⟩
    change m.comap (Subtype.val : B → E) Set.univ < ⊤
    rw [comap_subtype_coe_apply hB_meas, Subtype.coe_image_univ]
    exact (isCompact_closedBall (0 : E) R).measure_lt_top
  have hint_B : (interior B).Nonempty :=
    ⟨(0 : E), Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR_pos)⟩
  have hopen_B : m_B.IsOpenPosMeasure :=
    EVIPaper.isOpenPosMeasure_comap_convex m hB_meas (convex_closedBall (0 : E) R) hint_B
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) := hV_cont.comp continuous_subtype_val
  have hSL_B := (confinedNegPowerEnergy_closedBall_shk_SL_and_mm m hr hV hH hW_pos hW_int (0 : E) R).1
  obtain ⟨hFR1, hFR2, hFR3⟩ := hF_spec R hR
  have hpass := confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete (A := C0 + K0)
    m_B hq0 hq1 hV_B (fun x ↦ by change 0 < V x.1 + (C0 + K0); linarith [hW_pos x.1])
    hSL_B hFR1 hFR3 hFR2 (hdisc_all R hR)
  dsimp only
  intro ν _ t ht
  filter_upwards [hpass ν ht] with x hx
  change floor t x.1 ≤ measureDensity (F R t ν).toHKMeasure m_B x
  dsimp only [floor]
  rw [add_assoc (V x.1) C0 K0]
  exact hx

/-- Compact density horizons give the global sublevel semigroup and minimizing-movement
estimate. Under (4.7d) its continuous extension satisfies the positive-time density floor. -/
theorem confinedNegPowerEnergy_global_shk_flow_of_ball_horizons
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hD : ∀ R : ℝ, Rmin ≤ R → 0 < R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let m_B : Measure B := m.comap (Subtype.val : B → E)
      let φ_B : SHKMeasure B → EReal := fun ν ↦
        confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
      SHKDensityHorizon φ_B m_B) :
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : E, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ : ℝ → ℝ := confinedSHKLam lam C0 K0
    let β : ℝ := min p (p * (q / (1 - q)) - (Module.finrank ℝ E : ℝ))
    let floor : ℝ → E → ℝ := fun t x ↦ (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q))
    0 < β ∧
    ∃ (S F_ext : ℝ → SHKMeasure E → SHKMeasure E),
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ c, ∀ ν₁ ∈ sublevel φ c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν ∈ dom φ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ (S b ν) ≤ φ (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure E, IsBaseSolution φ c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ S' : ℝ → SHKMeasure E → SHKMeasure E,
        (∀ ν ∈ dom φ, S' 0 ν = ν ∧ IsSublevelSolution φ κ (fun t : ℝ ↦ S' t ν)) →
        ∀ ν ∈ dom φ, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ τ : ℝ, 0 < τ → ∀ ν₀ : SHKMeasure E, ∃ ν : SHKMeasure E, IsMMStep φ τ ν₀ ν ∧ ν ∈ dom φ) ∧
      (∀ {x : SHKMeasure E} {c τ : ℝ}, φ x = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure E}, IsMMScheme φ τ U → U 0 = x →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t x) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K0)) * τ ^ ((1 : ℝ) / 4)) ∧
      IsLinearSublevelExtensionOn φ S F_ext Set.univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
      (∀ t ≥ 0, Continuous (F_ext t) ∧
        ∀ G : SHKMeasure E → SHKMeasure E, Continuous G →
          (∀ ν ∈ dom φ, G ν = S t ν) → G = F_ext t) ∧
      ((∀ R : ℝ, max Rmin 1 ≤ R →
          let B : Set E := Metric.closedBall (0 : E) R
          letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
          letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
          let m_B : Measure B := m.comap (Subtype.val : B → E)
          let φ_B : SHKMeasure B → EReal := fun ν ↦
            confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
          ∀ (j₀ : ℕ) (ν₀ : SHKMeasure B), recoveryDensityClass m_B j₀ ν₀.toHKMeasure →
            ∃ (τ_ic D_ic : ℝ), 0 < τ_ic ∧ 0 ≤ D_ic ∧ D_ic * τ_ic / 3 < 1 ∧
              ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_ic →
                ∀ {U : ℕ → SHKMeasure B}, U 0 = ν₀ → IsMMScheme φ_B τ U →
                  ∀ n : ℕ, 1 ≤ n →
                    ∀ᵐ x : B ∂m_B,
                      (q / (V x.1 + (C0 + K0) +
                          1 / (2 * (τ * (1 - D_ic * τ / 3)) * instantCreationSeq q n))) ^
                          (1 / (1 - q)) ≤
                        measureDensity (U n).toHKMeasure m_B x) →
        ∀ ν : SHKMeasure E, ∀ t > 0,
          IsSublevelSolution φ κ (fun h ↦ F_ext (t + h) ν) ∧
            ∀ᵐ x ∂m, floor t x ≤ measureDensity (F_ext t ν).toHKMeasure m x) := by
  obtain ⟨hβ, S, F_ext, hS1, hS2, hS3, hS4, hS5, hS6, _, hJKO, hMM, hExt, hCont, hIC⟩ :=
    confinedNegPowerEnergy_global_shk_exhaustion_of_ball_horizons m hr hV hH ha₀ hp hgrow hW_pos hD
  exact ⟨hβ, S, F_ext, hS1, hS2, hS3, hS4, hS5, hS6, hJKO, hMM, hExt, hCont, hIC⟩

end GlobalSHKFromBallHorizons

end EVIPaper.E6

namespace EVIPaper.E6

open MeasureTheory InformationTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec8
open EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

section CompactSHKStep

/-! ## Spherical Euler identity and positive-time density bounds

The first variation rescales the target on a measurable set and its complement
while preserving total mass. Comparison of the optimal marginals then gives
the lower bounds at a single step and along an exact scheme.

Proofs by antigravity. Canonical integration by codex. -/

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]

/-! ### Part 1: Spherical Distance, Two-Set Scaling via `scaleTargetOn`, and `klDiv` Helpers -/

private theorem hkDistance_sq_eq_two_sub_two_cos (μ ν : SHKMeasure X) :
    hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 = 2 - 2 * Real.cos (dist μ ν) := by
  have hμ_mass : ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (μ.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hle : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
    have h1 := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
    rw [hμ_mass, hν_mass] at h1; linarith
  have hc : Real.cos (dist μ ν) = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by
    rw [SHKMeasure.dist_eq_arccos, Real.cos_arccos]
    · linarith
    · linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)]
  linarith

private theorem two_div_pi_le_shkSinc {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    2 / Real.pi ≤ shkSinc θ := by
  rcases h0.eq_or_lt with rfl | hpos
  · rw [shkSinc_zero]
    exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  · rw [shkSinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    simpa [mul_comm] using Real.mul_le_sin h0 hpi

/-- Two-set scaling `c₁ • ν|_A + c₂ • ν|_{Aᶜ}` obtained by applying `scaleTargetOn` twice. -/
private def scaleTargetTwo (ν : FiniteMeasure X) (A : Set X) (c₁ c₂ : ℝ≥0) : FiniteMeasure X :=
  scaleTargetOn (scaleTargetOn ν A c₁) Aᶜ c₂

omit [MetricSpace X] [BorelSpace X] [CompactSpace X] in
private theorem scaleTargetTwo_toMeasure (ν : FiniteMeasure X) {A : Set X} (hA : MeasurableSet A)
    (c₁ c₂ : ℝ≥0) :
    (scaleTargetTwo ν A c₁ c₂ : Measure X) =
      c₁ • ν.toMeasure.restrict A + c₂ • ν.toMeasure.restrict Aᶜ := by
  change (scaleTargetOn ν A c₁ : Measure X).restrict Aᶜᶜ +
      c₂ • (scaleTargetOn ν A c₁ : Measure X).restrict Aᶜ = _
  rw [compl_compl]
  have h1 : (scaleTargetOn ν A c₁ : Measure X).restrict A = c₁ • ν.toMeasure.restrict A := by
    change (ν.toMeasure.restrict Aᶜ + c₁ • ν.toMeasure.restrict A).restrict A = _
    simp [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA]
  have h2 : (scaleTargetOn ν A c₁ : Measure X).restrict Aᶜ = ν.toMeasure.restrict Aᶜ := by
    change (ν.toMeasure.restrict Aᶜ + c₁ • ν.toMeasure.restrict A).restrict Aᶜ = _
    simp [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA.compl]
  rw [h1, h2]

omit [BorelSpace X] [CompactSpace X] in
/-- Two-set variation of the LET objective, built directly from canonical `objective_scaleTargetOn`. -/
private theorem objective_scaleTargetTwo {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    {A : Set X} (hA : MeasurableSet A) {c₁ c₂ : ℝ≥0} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : objective μ ν γ ≠ ⊤) :
    objective μ (scaleTargetTwo ν A c₁ c₂) γ ≠ ⊤ ∧
      (objective μ (scaleTargetTwo ν A c₁ c₂) γ).toReal = (objective μ ν γ).toReal +
        ((c₁ : ℝ) - 1) * ν.toMeasure.real A - Real.log (c₁ : ℝ) * γ.toMeasure.snd.real A +
        ((c₂ : ℝ) - 1) * ν.toMeasure.real Aᶜ - Real.log (c₂ : ℝ) * γ.toMeasure.snd.real Aᶜ := by
  obtain ⟨h1, hv1⟩ := objective_scaleTargetOn hA hc₁ h
  obtain ⟨h2, hv2⟩ := objective_scaleTargetOn hA.compl hc₂ h1
  have hmassAc : (scaleTargetOn ν A c₁ : Measure X).real Aᶜ = ν.toMeasure.real Aᶜ := by
    have hres : (scaleTargetOn ν A c₁ : Measure X).restrict Aᶜ = ν.toMeasure.restrict Aᶜ := by
      change (ν.toMeasure.restrict Aᶜ + c₁ • ν.toMeasure.restrict A).restrict Aᶜ = _
      simp [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA.compl]
    have := congrArg (fun ρ : Measure X ↦ ρ.real univ) hres
    simpa [measureReal_def, Measure.restrict_apply_univ] using this
  refine ⟨h2, ?_⟩
  change (objective μ (scaleTargetOn (scaleTargetOn ν A c₁) Aᶜ c₂) γ).toReal = _
  rw [hv2, hv1, hmassAc]

/-- Two-set variation of `confinedNegPowerEnergy`, built directly from canonical
`confinedNegPowerEnergy_scaleTargetOn`. -/
private theorem confinedNegPowerEnergy_scaleTargetTwo (m : Measure X) [IsFiniteMeasure m]
    {q : ℝ} {V : X → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (ν : HKMeasure X) {A : Set X} (hA : MeasurableSet A) (c₁ c₂ : ℝ≥0) :
    (confinedNegPowerEnergy m q V ⟨scaleTargetTwo ν.toFiniteMeasure A c₁ c₂⟩).toReal -
        (confinedNegPowerEnergy m q V ν).toReal =
      ((c₁ : ℝ) - 1) * (∫ x in A, V x ∂ν.toFiniteMeasure.toMeasure) -
        ((c₁ : ℝ) ^ q - 1) * (∫ x in A, measureDensity ν m x ^ q ∂m) +
      ((c₂ : ℝ) - 1) * (∫ x in Aᶜ, V x ∂ν.toFiniteMeasure.toMeasure) -
        ((c₂ : ℝ) ^ q - 1) * (∫ x in Aᶜ, measureDensity ν m x ^ q ∂m) := by
  let ν₁ : HKMeasure X := ⟨scaleTargetOn ν.toFiniteMeasure A c₁⟩
  have h1 := confinedNegPowerEnergy_scaleTargetOn m hq0 hq1 hV ν hA c₁
  have h2 := confinedNegPowerEnergy_scaleTargetOn m hq0 hq1 hV ν₁ hA.compl c₂
  have hresAc : ν₁.toFiniteMeasure.toMeasure.restrict Aᶜ =
      ν.toFiniteMeasure.toMeasure.restrict Aᶜ := by
    change (ν.toFiniteMeasure.toMeasure.restrict Aᶜ +
      c₁ • ν.toFiniteMeasure.toMeasure.restrict A).restrict Aᶜ = _
    simp [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA.compl]
  have hV_Ac : ∫ x in Aᶜ, V x ∂ν₁.toFiniteMeasure.toMeasure =
      ∫ x in Aᶜ, V x ∂ν.toFiniteMeasure.toMeasure := by
    rw [hresAc]
  have hρ_Ac : ∫ x in Aᶜ, measureDensity ν₁ m x ^ q ∂m =
      ∫ x in Aᶜ, measureDensity ν m x ^ q ∂m := by
    have hae : ∀ᵐ x ∂m.restrict Aᶜ, measureDensity ν₁ m x ^ q = measureDensity ν m x ^ q := by
      refine (ae_restrict_iff' hA.compl).mpr ?_
      filter_upwards [Measure.rnDeriv_restrict ν₁.toFiniteMeasure.toMeasure m hA.compl,
        Measure.rnDeriv_restrict ν.toFiniteMeasure.toMeasure m hA.compl] with x hx1 hx2 hxAc
      have h1' : (ν₁.toFiniteMeasure.toMeasure.restrict Aᶜ).rnDeriv m x =
          ν₁.toFiniteMeasure.toMeasure.rnDeriv m x := by
        simpa [Set.indicator_of_mem hxAc] using hx1
      have h2' : (ν.toFiniteMeasure.toMeasure.restrict Aᶜ).rnDeriv m x =
          ν.toFiniteMeasure.toMeasure.rnDeriv m x := by
        simpa [Set.indicator_of_mem hxAc] using hx2
      change (ν₁.toFiniteMeasure.toMeasure.rnDeriv m x).toReal ^ q =
        (ν.toFiniteMeasure.toMeasure.rnDeriv m x).toReal ^ q
      rw [← h1', ← h2', hresAc]
    exact integral_congr_ae hae
  change (confinedNegPowerEnergy m q V ⟨scaleTargetOn ν₁.toFiniteMeasure Aᶜ c₂⟩).toReal - _ = _
  rw [h2, h1, hV_Ac, hρ_Ac]
  ring

private theorem klDiv_ne_top_smul_right_local {η ν : Measure X}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] {c : ℝ≥0} (hc : c ≠ 0)
    (h : klDiv η ν ≠ ⊤) : klDiv η (c • ν) ≠ ⊤ := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp h
  apply klDiv_ne_top
  · simpa only [Measure.coe_nnreal_smul] using hac.smul_right (show (c : ℝ≥0∞) ≠ 0 by simpa)
  rw [integrable_congr (llr_smul_nnreal_right hac c (by simpa using hc))]
  exact hint.sub (integrable_const _)

/-- Exact change in `klDiv` under `c • ν + ε • m|_Z` when `ν Z = 0` and `c > 0`. -/
private theorem klDiv_scale_add_null {η ν m : Measure X}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] [IsFiniteMeasure m]
    (hfin : klDiv η ν ≠ ⊤) {Z : Set X} (hZ : MeasurableSet Z) (hνZ : ν Z = 0)
    {c ε : ℝ≥0} (hc : c ≠ 0) :
    let ν' : Measure X := c • ν + ε • m.restrict Z
    klDiv η ν' ≠ ⊤ ∧
      (klDiv η ν').toReal - (klDiv η ν).toReal =
        (ε : ℝ) * m.real Z + ((c : ℝ) - 1) * ν.real univ - Real.log (c : ℝ) * η.real univ := by
  intro ν'
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hηZ : η Z = 0 := hac hνZ
  have hη_Z : η.restrict Z = 0 := Measure.restrict_eq_zero.mpr hηZ
  have hη_Zc : η.restrict Zᶜ = η := by
    have h := Measure.restrict_add_restrict_compl (μ := η) hZ
    rwa [hη_Z, zero_add] at h
  have hν_Z : ν.restrict Z = 0 := Measure.restrict_eq_zero.mpr hνZ
  have hν_Zc : ν.restrict Zᶜ = ν := by
    have h := Measure.restrict_add_restrict_compl (μ := ν) hZ
    rwa [hν_Z, zero_add] at h
  have hν'_Z : ν'.restrict Z = ε • m.restrict Z := by
    dsimp only [ν']
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hν_Z, smul_zero, zero_add, Measure.restrict_restrict hZ, inter_self]
  have hν'_Zc : ν'.restrict Zᶜ = c • ν := by
    dsimp only [ν']
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      hν_Zc, Measure.restrict_restrict hZ.compl, compl_inter_self, Measure.restrict_empty,
      smul_zero, add_zero]
  have hsplit' : klDiv η ν' = (ε : ℝ≥0∞) * m Z + klDiv η (c • ν) := by
    rw [← klDiv_restrict_add_compl η ν' hZ, hη_Z, hη_Zc, hν'_Z, hν'_Zc, klDiv_zero_left]
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply_univ]
  have hfin_c : klDiv η (c • ν) ≠ ⊤ := klDiv_ne_top_smul_right_local hc hfin
  have hfin' : klDiv η ν' ≠ ⊤ := by
    rw [hsplit']
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top m Z), hfin_c⟩
  refine ⟨hfin', ?_⟩
  rw [hsplit', ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top m Z)) hfin_c,
    ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_klDiv_smul_right hac hint hc]
  simp only [measureReal_def]
  ring

private theorem two_mul_cos_sub_le_objective_sub {μ₀ μ₁ ν : SHKMeasure X}
    (γ : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure)
    (hγ : objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 =
      ENNReal.ofReal (hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2))
    (hobj_ν : objective μ₀.toProbabilityMeasure.toFiniteMeasure ν.toProbabilityMeasure.toFiniteMeasure γ.1 ≠ ⊤) :
    2 * (Real.cos (dist μ₀ μ₁) - Real.cos (dist μ₀ ν)) ≤
      (objective μ₀.toProbabilityMeasure.toFiniteMeasure ν.toProbabilityMeasure.toFiniteMeasure γ.1).toReal -
        (objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1).toReal := by
  have hle_real : hkDistance μ₀.toHKMeasure ν.toHKMeasure ^ 2 ≤
      (objective μ₀.toProbabilityMeasure.toFiniteMeasure
        ν.toProbabilityMeasure.toFiniteMeasure γ.1).toReal := by
    have h1 := ENNReal.toReal_mono hobj_ν
      (hkDistance_sq_le_objective μ₀.toProbabilityMeasure.toFiniteMeasure
        ν.toProbabilityMeasure.toFiniteMeasure γ.1)
    rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at h1
  have heq_real : hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2 =
      (objective μ₀.toProbabilityMeasure.toFiniteMeasure
        μ₁.toProbabilityMeasure.toFiniteMeasure γ.1).toReal := by
    rw [hγ, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hhk1 := hkDistance_sq_eq_two_sub_two_cos μ₀ μ₁
  have hhkν := hkDistance_sq_eq_two_sub_two_cos μ₀ ν
  linarith

private theorem m_ac_of_measureDensity_pos (m : Measure X) [IsFiniteMeasure m]
    (μ : HKMeasure X) (hpos : ∀ᵐ x ∂m, 0 < measureDensity μ m x) :
    m ≪ (μ.toFiniteMeasure : Measure X) := by
  have hne : ∀ᵐ x ∂m, (μ.toFiniteMeasure : Measure X).rnDeriv m x ≠ 0 :=
    hpos.mono fun x hx h0 ↦ hx.ne' (by simp [measureDensity, h0])
  exact (withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv _ _).aemeasurable hne).trans
    (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le _ _))

/-! ### Part 2: Strict Positivity `ρ₁ > 0` `m`-a.e. for Every Exact Compact `SHK` Step -/

/-- `[on actual measures]` **Proposition 4.3 Step 1 (`ρ₁ > 0` `m`-a.e.):**
on any compact metric space `X` with finite Borel reference `m`, `0 < q < 1`, and continuous `V`,
for every exact `SHK` minimizing step `IsMMStep φ τ μ₀ μ₁`, the target density is strictly
positive `m`-almost everywhere. -/
theorem confinedNegPowerEnergy_compact_shk_step_density_pos
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ₀ μ₁ : SHKMeasure X}
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ μ₀ μ₁) :
    ∀ᵐ x ∂m, 0 < measureDensity μ₁.toHKMeasure m x := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  let θ₁ : ℝ := dist μ₀ μ₁
  have hθ0 : 0 ≤ θ₁ := dist_nonneg
  have hθpi : θ₁ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ₀ μ₁
  obtain ⟨N₁, hN₁m, hN₁s, hN₁_null⟩ :=
    Measure.mutuallySingular_singularPart μ₁.toProbabilityMeasure.toMeasure m
  let Z : Set X := {x | measureDensity μ₁.toHKMeasure m x = 0} ∩ N₁
  have hZm : MeasurableSet Z :=
    (measurableSet_eq_fun (measureDensity_measurable μ₁.toHKMeasure m) measurable_const).inter hN₁m
  suffices hmZ : m Z = 0 by
    have hsub : {x | ¬ 0 < measureDensity μ₁.toHKMeasure m x} ⊆ Z ∪ N₁ᶜ := by
      intro x hx
      have h0 : measureDensity μ₁.toHKMeasure m x = 0 :=
        le_antisymm (not_lt.mp hx) (measureDensity_nonneg μ₁.toHKMeasure m x)
      by_cases hxN : x ∈ N₁
      · exact Or.inl ⟨h0, hxN⟩
      · exact Or.inr hxN
    rw [ae_iff]
    exact measure_mono_null hsub (measure_union_null hmZ hN₁_null)
  by_contra hmZ_ne
  have hmZ_pos : 0 < m.real Z := ENNReal.toReal_pos hmZ_ne (measure_ne_top m Z)
  have hμ₁Z : μ₁.toProbabilityMeasure.toMeasure Z = 0 := by
    rw [← Measure.rnDeriv_add_singularPart μ₁.toProbabilityMeasure.toMeasure m, Measure.add_apply]
    have hsing : μ₁.toProbabilityMeasure.toMeasure.singularPart m Z = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hN₁s
    have hac : (m.withDensity (μ₁.toProbabilityMeasure.toMeasure.rnDeriv m)) Z = 0 := by
      rw [withDensity_apply _ hZm]
      refine (setLIntegral_eq_zero_iff' hZm (Measure.measurable_rnDeriv _ _).aemeasurable).mpr ?_
      filter_upwards [Measure.rnDeriv_lt_top μ₁.toProbabilityMeasure.toMeasure m] with x hlt hxZ
      have h0 : (μ₁.toProbabilityMeasure.toMeasure.rnDeriv m x).toReal = 0 := hxZ.1
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hlt.ne
    rw [hac, hsing, add_zero]
  obtain ⟨γ, hγ_eq, hγ_min⟩ := exists_ordinaryPlan_minimizes
    μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure
  have hobj_ne : objective μ₀.toProbabilityMeasure.toFiniteMeasure
      μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 ≠ ⊤ := by
    rw [hγ_eq]; exact ENNReal.ofReal_ne_top
  have hfst_ne : klDiv γ.1.toMeasure.fst μ₀.toProbabilityMeasure.toMeasure ≠ ⊤ := by
    unfold objective at hobj_ne
    exact (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hobj_ne).1).1
  have hkl_ne : klDiv γ.1.toMeasure.snd μ₁.toProbabilityMeasure.toMeasure ≠ ⊤ := by
    unfold objective at hobj_ne
    exact (ENNReal.add_ne_top.mp (ENNReal.add_ne_top.mp hobj_ne).1).2
  have hcost_ne : ∫⁻ z, cost z ∂γ.1.toMeasure ≠ ⊤ := by
    unfold objective at hobj_ne
    exact (ENNReal.add_ne_top.mp hobj_ne).2
  have hγ_mass : γ.1.toMeasure.snd.real univ = Real.cos θ₁ := by
    have hm := hkDistance_sq_add_twice_mass_of_minimizes γ (fun η ↦ hγ_min η.1)
    have hhk := hkDistance_sq_eq_two_sub_two_cos μ₀ μ₁
    have h1 : (μ₀.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
      change (μ₀.toProbabilityMeasure : Measure X).real univ = 1; simp
    have h2 : (μ₁.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
      change (μ₁.toProbabilityMeasure : Measure X).real univ = 1; simp
    have hsnd : γ.1.toMeasure.snd.real univ = γ.1.toMeasure.real univ := by
      simp [measureReal_def, Measure.snd_univ]
    rw [h1, h2] at hm
    change hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2 + 2 * γ.1.toMeasure.real univ = 1 + 1 at hm
    linarith
  obtain ⟨hV₁, hρ₁, hdom₁, _⟩ :=
    confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ₁.toHKMeasure
  have hρ₁_nn : 0 ≤ ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (measureDensity_nonneg _ _ _) _
  let C_lin : ℝ := (Real.pi / (2 * τ)) * m.real Z +
    ((∫ x in Z, V x ∂m) - m.real Z * ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) +
    m.real Z * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m
  have hstep_bound : ∀ ε : ℝ, 0 < ε → ε * m.real Z ≤ 1 / 2 →
      0 ≤ C_lin * ε - m.real Z * ε ^ q := by
    intro ε hε hδ_le
    let δ : ℝ := ε * m.real Z
    have hδ_pos : 0 < δ := mul_pos hε hmZ_pos
    have h1mδ_pos : 0 < 1 - δ := by linarith
    let c_nn : ℝ≥0 := ⟨1 - δ, h1mδ_pos.le⟩
    let e_nn : ℝ≥0 := ⟨ε, hε.le⟩
    have hc_coe : (c_nn : ℝ) = 1 - δ := rfl
    have he_coe : (e_nn : ℝ) = ε := rfl
    have hc_ne : c_nn ≠ 0 := by
      intro h0
      have h1 : (c_nn : ℝ) = 0 := by rw [h0]; rfl
      linarith
    let ν_meas : Measure X := c_nn • μ₁.toProbabilityMeasure.toMeasure + e_nn • m.restrict Z
    have hν_prob : IsProbabilityMeasure ν_meas := by
      refine ⟨?_⟩
      dsimp only [ν_meas]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        measure_univ, Measure.restrict_apply_univ,
        ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one]
      have hmZ_eq : m Z = ENNReal.ofReal (m.real Z) :=
        (ENNReal.ofReal_toReal (measure_ne_top m Z)).symm
      rw [hmZ_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, hc_coe, he_coe,
        ← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add h1mδ_pos.le (mul_nonneg hε.le hmZ_pos.le)]
      have hsum : 1 - δ + ε * m.real Z = 1 := by dsimp only [δ]; ring
      rw [hsum, ENNReal.ofReal_one]
    let ν : SHKMeasure X := ⟨⟨ν_meas, hν_prob⟩⟩
    obtain ⟨hkl_ν, hkl_diff⟩ := klDiv_scale_add_null (m := m) hkl_ne hZm hμ₁Z hc_ne (ε := e_nn)
    have hobj_ν : objective μ₀.toProbabilityMeasure.toFiniteMeasure
        ν.toProbabilityMeasure.toFiniteMeasure γ.1 ≠ ⊤ := by
      unfold objective
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfst_ne, hkl_ν⟩, hcost_ne⟩
    have hcos_sub : 2 * (Real.cos θ₁ - Real.cos (dist μ₀ ν)) ≤ -Real.log (1 - δ) * Real.cos θ₁ := by
      have h1 := two_mul_cos_sub_le_objective_sub (ν := ν) γ hγ_eq hobj_ν
      have hdiff_obj : (objective μ₀.toProbabilityMeasure.toFiniteMeasure
          ν.toProbabilityMeasure.toFiniteMeasure γ.1).toReal -
          (objective μ₀.toProbabilityMeasure.toFiniteMeasure
            μ₁.toProbabilityMeasure.toFiniteMeasure γ.1).toReal =
          (klDiv γ.1.toMeasure.snd ν_meas).toReal -
            (klDiv γ.1.toMeasure.snd μ₁.toProbabilityMeasure.toMeasure).toReal := by
        change (klDiv γ.1.toMeasure.fst μ₀.toProbabilityMeasure.toMeasure +
            klDiv γ.1.toMeasure.snd ν_meas + ∫⁻ z, cost z ∂γ.1.toMeasure).toReal -
          (klDiv γ.1.toMeasure.fst μ₀.toProbabilityMeasure.toMeasure +
            klDiv γ.1.toMeasure.snd μ₁.toProbabilityMeasure.toMeasure +
            ∫⁻ z, cost z ∂γ.1.toMeasure).toReal = _
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfst_ne, hkl_ν⟩) hcost_ne,
          ENNReal.toReal_add hfst_ne hkl_ν,
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfst_ne, hkl_ne⟩) hcost_ne,
          ENNReal.toReal_add hfst_ne hkl_ne]
        ring
      have hμ_univ : μ₁.toProbabilityMeasure.toMeasure.real univ = 1 := by simp
      rw [hdiff_obj] at h1
      change 2 * (Real.cos θ₁ - Real.cos (dist μ₀ ν)) ≤
        (klDiv γ.1.toMeasure.snd (c_nn • μ₁.toProbabilityMeasure.toMeasure + e_nn • m.restrict Z)).toReal -
        (klDiv γ.1.toMeasure.snd μ₁.toProbabilityMeasure.toMeasure).toReal at h1
      rw [hkl_diff, hμ_univ, hγ_mass, hc_coe, he_coe] at h1
      have hlin : ε * m.real Z + ((1 - δ) - 1) * 1 - Real.log (1 - δ) * Real.cos θ₁ =
          -Real.log (1 - δ) * Real.cos θ₁ := by dsimp only [δ]; ring
      linarith
    have hlog_le : -Real.log (1 - δ) ≤ 2 * δ := by
      have h1 : Real.log ((1 - δ)⁻¹) ≤ (1 - δ)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mδ_pos)
      rw [Real.log_inv] at h1
      have h2 : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by field_simp; ring
      have h3 : δ / (1 - δ) ≤ 2 * δ := by rw [div_le_iff₀ h1mδ_pos]; nlinarith
      linarith
    have hcos_nn : 0 ≤ Real.cos θ₁ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
    have hdist_term : (dist μ₀ ν ^ 2 - θ₁ ^ 2) / (2 * τ) ≤ (Real.pi / (2 * τ)) * δ := by
      let θν : ℝ := dist μ₀ ν
      have hθν0 : 0 ≤ θν := dist_nonneg
      have hθνpi : θν ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ₀ ν
      have hsinc_lb : 2 / Real.pi ≤ shkSinc θν := two_div_pi_le_shkSinc hθν0 hθνpi
      have hsinc_pos : 0 < shkSinc θν := shkSinc_pos hθν0 hθνpi
      have hinv_le : (shkSinc θν)⁻¹ ≤ Real.pi / 2 := by
        rw [inv_le_iff_one_le_mul₀ hsinc_pos]
        have h1 := mul_le_mul_of_nonneg_left hsinc_lb (by positivity : (0 : ℝ) ≤ Real.pi / 2)
        have h2 : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp
        linarith
      by_cases hsign : 0 ≤ Real.cos θ₁ - Real.cos θν
      · have hhalf := half_sq_sub_le_inv_shkSinc_mul_cos_sub hθ0 hθpi hθν0 hθνpi
        have h1 : (θν ^ 2 - θ₁ ^ 2) / 2 ≤ (Real.pi / 2) * (Real.cos θ₁ - Real.cos θν) :=
          hhalf.trans (mul_le_mul_of_nonneg_right hinv_le hsign)
        have h2 : Real.cos θ₁ - Real.cos θν ≤ δ := by
          have : -Real.log (1 - δ) * Real.cos θ₁ ≤ 2 * δ * 1 :=
            mul_le_mul hlog_le (Real.cos_le_one _) hcos_nn (by positivity)
          linarith
        have h3 : (θν ^ 2 - θ₁ ^ 2) / 2 ≤ (Real.pi / 2) * δ :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        calc (θν ^ 2 - θ₁ ^ 2) / (2 * τ) = ((θν ^ 2 - θ₁ ^ 2) / 2) / τ := by ring
          _ ≤ ((Real.pi / 2) * δ) / τ := div_le_div_of_nonneg_right h3 hτ.le
          _ = (Real.pi / (2 * τ)) * δ := by ring
      · push Not at hsign
        have hθ_le : θν ≤ θ₁ := by
          by_contra hlt; push Not at hlt
          have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0
            (hθνpi.trans (by linarith [Real.pi_pos])) hlt
          linarith
        have hsq_le : θν ^ 2 ≤ θ₁ ^ 2 := sq_le_sq' (by linarith) hθ_le
        exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
    obtain ⟨hVν, hρν, hdomν, _⟩ :=
      confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV ν.toHKMeasure
    have hV_diff : ∫ x, V x ∂ν.toProbabilityMeasure.toMeasure -
        ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure =
        ε * ((∫ x in Z, V x ∂m) - m.real Z * ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) := by
      have h1 : Integrable V (c_nn • μ₁.toProbabilityMeasure.toMeasure) :=
        hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 : Integrable V (e_nn • m.restrict Z) :=
        hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ x, V x ∂(c_nn • μ₁.toProbabilityMeasure.toMeasure + e_nn • m.restrict Z) - _ = _
      rw [integral_add_measure h1 h2, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, hc_coe, he_coe]
      dsimp only [δ]; ring
    have hdens_ν : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ^ q =
        (1 - δ) ^ q * measureDensity μ₁.toHKMeasure m x ^ q + Z.indicator (fun _ ↦ ε ^ q) x := by
      have hadd := Measure.rnDeriv_add' (c_nn • μ₁.toProbabilityMeasure.toMeasure) (e_nn • m.restrict Z) m
      have hs1 := Measure.rnDeriv_smul_left μ₁.toProbabilityMeasure.toMeasure m c_nn
      have hs2 := Measure.rnDeriv_smul_left (m.restrict Z) m e_nn
      have hrZ := Measure.rnDeriv_restrict m m hZm
      have hself := Measure.rnDeriv_self m
      filter_upwards [hadd, hs1, hs2, hrZ, hself,
        Measure.rnDeriv_lt_top μ₁.toProbabilityMeasure.toMeasure m]
        with x hx hs1x hs2x hrZx hselfx hlt
      change ((c_nn • μ₁.toProbabilityMeasure.toMeasure + e_nn • m.restrict Z).rnDeriv m x).toReal ^ q = _
      rw [hx, Pi.add_apply, hs1x, hs2x, Pi.smul_apply, Pi.smul_apply, hrZx,
        ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      by_cases hxZ : x ∈ Z
      · have hρ0 : measureDensity μ₁.toHKMeasure m x = 0 := hxZ.1
        have hr0 : μ₁.toProbabilityMeasure.toMeasure.rnDeriv m x = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hρ0 |>.resolve_right hlt.ne
        simp only [Set.indicator_of_mem hxZ, hr0, hselfx, mul_zero, zero_add, mul_one,
          ENNReal.coe_toReal, hρ0, Real.zero_rpow hq0.ne']
        rfl
      · simp only [Set.indicator_of_notMem hxZ, mul_zero, add_zero]
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
          Real.mul_rpow c_nn.coe_nonneg ENNReal.toReal_nonneg]
        rfl
    have hρ_diff : ∫ x, measureDensity ν.toHKMeasure m x ^ q ∂m -
        ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m =
        ((1 - δ) ^ q - 1) * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m +
          m.real Z * ε ^ q := by
      have hint_ind : Integrable (Z.indicator fun _ : X ↦ ε ^ q) m :=
        (integrable_const (ε ^ q)).indicator hZm
      rw [integral_congr_ae hdens_ν, integral_add (hρ₁.const_mul _) hint_ind,
        integral_const_mul, integral_indicator hZm, setIntegral_const, smul_eq_mul]
      ring
    have h1mδ_pow : 1 - δ ≤ (1 - δ) ^ q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge h1mδ_pos (by linarith : 1 - δ ≤ 1) hq1.le
    have hφ_diff : (φ ν).toReal - (φ μ₁).toReal ≤
        ε * ((∫ x in Z, V x ∂m) - m.real Z * ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) +
          δ * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m - m.real Z * ε ^ q := by
      dsimp only [φ]
      rw [confinedNegPowerEnergy_of_dom m q V ν.toHKMeasure ⟨hVν, hρν⟩,
        confinedNegPowerEnergy_of_dom m q V μ₁.toHKMeasure ⟨hV₁, hρ₁⟩,
        EReal.toReal_coe, EReal.toReal_coe]
      have hV_diff' : ∫ x, V x ∂(ν.toHKMeasure.toFiniteMeasure : Measure X) -
          ∫ x, V x ∂(μ₁.toHKMeasure.toFiniteMeasure : Measure X) =
          ε * ((∫ x in Z, V x ∂m) - m.real Z * ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) := hV_diff
      have hpow_bound : -(((1 - δ) ^ q - 1) * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m) ≤
          δ * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m := by
        have : 1 - (1 - δ) ^ q ≤ δ := by linarith
        nlinarith
      linarith
    have hmin_real : 0 ≤ (dist μ₀ ν ^ 2 - θ₁ ^ 2) / (2 * τ) + ((φ ν).toReal - (φ μ₁).toReal) := by
      have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
      have hm := mmStep_toReal_le hstep hbot hdom₁ hdomν
      change (φ μ₁).toReal + θ₁ ^ 2 / (2 * τ) ≤ (φ ν).toReal + dist μ₀ ν ^ 2 / (2 * τ) at hm
      rw [sub_div]
      linarith
    have hCeq : (Real.pi / (2 * τ)) * δ +
        ε * ((∫ x in Z, V x ∂m) - m.real Z * ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) +
        δ * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m = C_lin * ε := by
      dsimp only [C_lin, δ]; ring
    linarith
  let K : ℝ := max C_lin 0 + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  let ε₀ : ℝ := min (1 / (4 * m.real Z)) ((m.real Z / (2 * K)) ^ (1 / (1 - q)))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ₀_le : ε₀ * m.real Z ≤ 1 / 2 := by
    have h1 : ε₀ ≤ 1 / (4 * m.real Z) := min_le_left _ _
    have h2 : ε₀ * m.real Z ≤ (1 / (4 * m.real Z)) * m.real Z :=
      mul_le_mul_of_nonneg_right h1 hmZ_pos.le
    have h3 : (1 / (4 * m.real Z)) * m.real Z = 1 / 4 := by field_simp
    linarith
  have hpow_le : ε₀ ^ (1 - q) ≤ m.real Z / (2 * K) := by
    have h1 : ε₀ ≤ (m.real Z / (2 * K)) ^ (1 / (1 - q)) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hε₀_pos.le h1 h1q_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1q_pos.ne', Real.rpow_one] at h2
    exact h2
  have hcontra := hstep_bound ε₀ hε₀_pos hδ₀_le
  have hC_lt : C_lin * ε₀ < m.real Z * ε₀ ^ q := by
    have hCK : C_lin < K := by dsimp only [K]; linarith [le_max_left C_lin 0]
    have hε_eq : ε₀ = ε₀ ^ q * ε₀ ^ (1 - q) := by
      rw [← Real.rpow_add hε₀_pos, add_sub_cancel, Real.rpow_one]
    have hK_mul : K * ε₀ ^ (1 - q) ≤ m.real Z / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hpow_le hK_pos.le
      have h2 : K * (m.real Z / (2 * K)) = m.real Z / 2 := by field_simp
      linarith
    have hεq_pos : 0 < ε₀ ^ q := Real.rpow_pos_of_pos hε₀_pos q
    calc C_lin * ε₀ < K * ε₀ := mul_lt_mul_of_pos_right hCK hε₀_pos
      _ = (K * ε₀ ^ (1 - q)) * ε₀ ^ q := by
          calc K * ε₀ = K * (ε₀ ^ q * ε₀ ^ (1 - q)) := by rw [← hε_eq]
            _ = (K * ε₀ ^ (1 - q)) * ε₀ ^ q := by ring
      _ ≤ (m.real Z / 2) * ε₀ ^ q := mul_le_mul_of_nonneg_right hK_mul hεq_pos.le
      _ < m.real Z * ε₀ ^ q := by nlinarith
  linarith

/-! ### Part 3: Proposition 4.3(1) — Spherical Euler–Lagrange Identity `(4.7a)` and Uniform Bound `(4.7b)` -/

/-- Continuity of the two-set scaling perturbation `ε ↦ dist μ₀ ν_ε` at `ε = 0`. -/
private theorem shk_two_set_tendsto_dist (μ₀ μ₁ : SHKMeasure X)
    {A : Set X} (hA : MeasurableSet A)
    (ha : 0 < μ₁.toProbabilityMeasure.toMeasure.real A)
    (hb : 0 < μ₁.toProbabilityMeasure.toMeasure.real Aᶜ)
    (ν_of : ∀ ε : ℝ, |ε| < min (μ₁.toProbabilityMeasure.toMeasure.real A)
        (μ₁.toProbabilityMeasure.toMeasure.real Aᶜ) / 2 → SHKMeasure X)
    (hν_eq : ∀ (ε : ℝ) (hε : |ε| < min (μ₁.toProbabilityMeasure.toMeasure.real A)
        (μ₁.toProbabilityMeasure.toMeasure.real Aᶜ) / 2),
      (ν_of ε hε).toProbabilityMeasure.toMeasure =
        (Real.toNNReal (1 + ε / μ₁.toProbabilityMeasure.toMeasure.real A)) •
          μ₁.toProbabilityMeasure.toMeasure.restrict A +
        (Real.toNNReal (1 - ε / μ₁.toProbabilityMeasure.toMeasure.real Aᶜ)) •
          μ₁.toProbabilityMeasure.toMeasure.restrict Aᶜ) :
    let δ₀ := min (μ₁.toProbabilityMeasure.toMeasure.real A)
      (μ₁.toProbabilityMeasure.toMeasure.real Aᶜ) / 2
    Tendsto (fun ε : ℝ ↦ if h : |ε| < δ₀ then dist μ₀ (ν_of ε h) else dist μ₀ μ₁)
      (𝓝 0) (𝓝 (dist μ₀ μ₁)) := by
  intro δ₀
  let a := μ₁.toProbabilityMeasure.toMeasure.real A
  let b := μ₁.toProbabilityMeasure.toMeasure.real Aᶜ
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hbound : ∀ (ε : ℝ) (hε : |ε| < δ₀),
      hkDistance μ₁.toHKMeasure (ν_of ε hε).toHKMeasure ^ 2 ≤
        (Real.sqrt (1 + ε / a) - 1) ^ 2 * a + (Real.sqrt (1 - ε / b) - 1) ^ 2 * b := by
    intro ε hε
    have hc₁_pos : 0 < 1 + ε / a := by
      have h1 := (abs_lt.mp hε).1
      have h2 : δ₀ ≤ a / 2 := by dsimp only [δ₀, a]; linarith [min_le_left a b]
      have h3 : -(1 / 2 : ℝ) ≤ ε / a := by rw [le_div_iff₀ ha]; linarith
      linarith
    have hc₂_pos : 0 < 1 - ε / b := by
      have h1 := (abs_lt.mp hε).2
      have h2 : δ₀ ≤ b / 2 := by dsimp only [δ₀, b]; linarith [min_le_right a b]
      have h3 : ε / b ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
      linarith
    let r₁ : ℝ≥0 := ⟨Real.sqrt (1 + ε / a), Real.sqrt_nonneg _⟩
    let r₂ : ℝ≥0 := ⟨Real.sqrt (1 - ε / b), Real.sqrt_nonneg _⟩
    let μA : HKMeasure X := ⟨μ₁.toProbabilityMeasure.toFiniteMeasure.restrict A⟩
    let μAc : HKMeasure X := ⟨μ₁.toProbabilityMeasure.toFiniteMeasure.restrict Aᶜ⟩
    have hμ₁_eq : μ₁.toHKMeasure = ⟨μA.toFiniteMeasure + μAc.toFiniteMeasure⟩ := by
      apply congrArg HKMeasure.mk; apply FiniteMeasure.toMeasure_injective
      change μ₁.toProbabilityMeasure.toMeasure =
        μ₁.toProbabilityMeasure.toMeasure.restrict A + μ₁.toProbabilityMeasure.toMeasure.restrict Aᶜ
      exact (Measure.restrict_add_restrict_compl hA).symm
    have hν_eq_hk : (ν_of ε hε).toHKMeasure =
        ⟨(μA.scaleRadius r₁).toFiniteMeasure + (μAc.scaleRadius r₂).toFiniteMeasure⟩ := by
      apply congrArg HKMeasure.mk; apply FiniteMeasure.toMeasure_injective
      change (ν_of ε hε).toProbabilityMeasure.toMeasure =
        (r₁ ^ 2) • μ₁.toProbabilityMeasure.toMeasure.restrict A +
        (r₂ ^ 2) • μ₁.toProbabilityMeasure.toMeasure.restrict Aᶜ
      rw [hν_eq ε hε]
      congr 1
      · congr 1; apply NNReal.coe_injective
        change ((1 + ε / a).toNNReal : ℝ) = ((r₁ ^ 2 : ℝ≥0) : ℝ)
        rw [Real.coe_toNNReal _ hc₁_pos.le, NNReal.coe_pow]
        exact (Real.sq_sqrt hc₁_pos.le).symm
      · congr 1; apply NNReal.coe_injective
        change ((1 - ε / b).toNNReal : ℝ) = ((r₂ ^ 2 : ℝ≥0) : ℝ)
        rw [Real.coe_toNNReal _ hc₂_pos.le, NNReal.coe_pow]
        exact (Real.sq_sqrt hc₂_pos.le).symm
    have hadd := hkDistance_sq_add_le μA (μA.scaleRadius r₁) μAc (μAc.scaleRadius r₂)
    rw [← hμ₁_eq, ← hν_eq_hk] at hadd
    have h1 : hkDistance μA (μA.scaleRadius r₁) ^ 2 = (Real.sqrt (1 + ε / a) - 1) ^ 2 * a := by
      have hs := hkDistance_scaleRadius_same μA 1 r₁
      have h1eq : μA.scaleRadius 1 = μA := by
        apply congrArg HKMeasure.mk; apply FiniteMeasure.toMeasure_injective
        change (1 ^ 2 : ℝ≥0) • (μA.toFiniteMeasure : Measure X) = (μA.toFiniteMeasure : Measure X)
        simp
      rw [h1eq] at hs
      rw [hs, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hmass : ((μA.toFiniteMeasure : Measure X) univ).toReal = a := by
        simp [μA, a, measureReal_def]
      have hr1 : (r₁ : ℝ) = Real.sqrt (1 + ε / a) := rfl
      rw [hmass, NNReal.coe_one, hr1]; ring
    have h2 : hkDistance μAc (μAc.scaleRadius r₂) ^ 2 = (Real.sqrt (1 - ε / b) - 1) ^ 2 * b := by
      have hs := hkDistance_scaleRadius_same μAc 1 r₂
      have h1eq : μAc.scaleRadius 1 = μAc := by
        apply congrArg HKMeasure.mk; apply FiniteMeasure.toMeasure_injective
        change (1 ^ 2 : ℝ≥0) • (μAc.toFiniteMeasure : Measure X) = (μAc.toFiniteMeasure : Measure X)
        simp
      rw [h1eq] at hs
      rw [hs, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hmass : ((μAc.toFiniteMeasure : Measure X) univ).toReal = b := by
        simp [μAc, b, measureReal_def]
      have hr2 : (r₂ : ℝ) = Real.sqrt (1 - ε / b) := rfl
      rw [hmass, NNReal.coe_one, hr2]; ring
    linarith
  have hrhs_tendsto : Tendsto (fun ε : ℝ ↦
      (Real.sqrt (1 + ε / a) - 1) ^ 2 * a + (Real.sqrt (1 - ε / b) - 1) ^ 2 * b)
      (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦
        (Real.sqrt (1 + ε / a) - 1) ^ 2 * a + (Real.sqrt (1 - ε / b) - 1) ^ 2 * b) 0 := by
      fun_prop
    simpa using hcont.tendsto
  have hcos_lim : Tendsto (fun ε : ℝ ↦
      Real.cos (if h : |ε| < δ₀ then dist μ₁ (ν_of ε h) else 0)) (𝓝 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun ε : ℝ ↦ 1 - ((Real.sqrt (1 + ε / a) - 1) ^ 2 * a +
        (Real.sqrt (1 - ε / b) - 1) ^ 2 * b) / 2) (𝓝 0) (𝓝 1) by
        simpa using tendsto_const_nhds.sub (hrhs_tendsto.div_const 2))
      tendsto_const_nhds ?_ ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos] with ε hε
      have habs : |ε| < δ₀ := by simpa [Real.dist_eq] using hε
      rw [dite_eq_left habs]
      have hhk := hkDistance_sq_eq_two_sub_two_cos μ₁ (ν_of ε habs)
      have hb' := hbound ε habs
      linarith
    · exact Eventually.of_forall fun ε ↦ Real.cos_le_one _
  have hdist1_lim : Tendsto (fun ε : ℝ ↦ if h : |ε| < δ₀ then dist μ₁ (ν_of ε h) else 0)
      (𝓝 0) (𝓝 0) := by
    have harc := (Real.continuous_arccos.tendsto 1).comp hcos_lim
    rw [Real.arccos_one] at harc
    refine harc.congr fun ε ↦ ?_
    dsimp only [Function.comp_apply]
    split_ifs with h
    · exact Real.arccos_cos dist_nonneg
        ((SHKMeasure.sphere.dist_le_pi_div_two μ₁ (ν_of ε h)).trans (by linarith [Real.pi_pos]))
    · exact Real.arccos_cos le_rfl Real.pi_pos.le
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos,
    hdist1_lim.eventually (gt_mem_nhds hη)] with ε hε hlt
  have habs : |ε| < δ₀ := by simpa [Real.dist_eq] using hε
  rw [dite_eq_left habs] at hlt ⊢
  rw [Real.dist_eq, dist_comm μ₀ (ν_of ε habs), dist_comm μ₀ μ₁]
  exact (abs_dist_sub_le (ν_of ε habs) μ₁ μ₀).trans_lt (by simpa only [dist_comm] using hlt)

/-- Set-integral Euler–Lagrange identity on every measurable set `A` for any exact `SHK` step
and any optimal ordinary LET plan `γ`. Built directly on `codex`'s canonical
`objective_scaleTargetOn` and `confinedNegPowerEnergy_scaleTargetOn`. -/
private theorem shk_step_integral_eulerLagrange
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V) (hτ : 0 < τ)
    {μ₀ μ₁ : SHKMeasure X}
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ μ₀ μ₁)
    (hρ_pos : ∀ᵐ x ∂m, 0 < measureDensity μ₁.toHKMeasure m x)
    (γ : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure)
    (hγ_eq : objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 =
      ENNReal.ofReal (hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2)) :
    let θ₁ : ℝ := dist μ₀ μ₁
    let τ' : ℝ := τ * shkSinc θ₁
    let I_tot : ℝ := (∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) -
      q * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m
    let Λ₁ : ℝ := I_tot + (1 - Real.cos θ₁) / (2 * τ')
    ∀ A : Set X, MeasurableSet A →
      γ.1.toMeasure.snd.real A =
        μ₁.toProbabilityMeasure.toMeasure.real A +
          2 * τ' * (((∫ x in A, V x ∂μ₁.toProbabilityMeasure.toMeasure) -
              q * ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m) -
            Λ₁ * μ₁.toProbabilityMeasure.toMeasure.real A) := by
  intro θ₁ τ' I_tot Λ₁ A hA
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  have hθ0 : 0 ≤ θ₁ := dist_nonneg
  have hθpi : θ₁ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ₀ μ₁
  have hsinc_pos : 0 < shkSinc θ₁ := shkSinc_pos hθ0 hθpi
  have hτ'_pos : 0 < τ' := mul_pos hτ hsinc_pos
  have hobj_ne : objective μ₀.toProbabilityMeasure.toFiniteMeasure
      μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 ≠ ⊤ := by
    rw [hγ_eq]; exact ENNReal.ofReal_ne_top
  have hγ_min : ∀ η : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure
      μ₁.toProbabilityMeasure.toFiniteMeasure,
      objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 ≤
        objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure η.1 :=
    fun η ↦ hγ_eq.le.trans (hkDistance_sq_le_objective _ _ η.1)
  have hγ_mass : γ.1.toMeasure.snd.real univ = Real.cos θ₁ := by
    have hm := hkDistance_sq_add_twice_mass_of_minimizes γ hγ_min
    have hhk := hkDistance_sq_eq_two_sub_two_cos μ₀ μ₁
    have h1 : (μ₀.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
      change (μ₀.toProbabilityMeasure : Measure X).real univ = 1; simp
    have h2 : (μ₁.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
      change (μ₁.toProbabilityMeasure : Measure X).real univ = 1; simp
    have hsnd : γ.1.toMeasure.snd.real univ = γ.1.toMeasure.real univ := by
      simp [measureReal_def, Measure.snd_univ]
    rw [h1, h2] at hm
    change hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2 + 2 * γ.1.toMeasure.real univ = 1 + 1 at hm
    linarith
  have hm_ac : m ≪ μ₁.toProbabilityMeasure.toMeasure :=
    m_ac_of_measureDensity_pos m μ₁.toHKMeasure hρ_pos
  let a : ℝ := μ₁.toProbabilityMeasure.toMeasure.real A
  let b : ℝ := μ₁.toProbabilityMeasure.toMeasure.real Aᶜ
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self]; simp
  by_cases ha0 : a = 0
  · have hμA : μ₁.toProbabilityMeasure.toMeasure A = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp ha0 |>.resolve_right (measure_ne_top _ _)
    have hηA : γ.1.toMeasure.snd A = 0 := γ.2.2 hμA
    have hmA : m A = 0 := hm_ac hμA
    have hηA_real : γ.1.toMeasure.snd.real A = 0 := by simp [measureReal_def, hηA]
    have hVA : ∫ x in A, V x ∂μ₁.toProbabilityMeasure.toMeasure = 0 := by
      rw [Measure.restrict_eq_zero.mpr hμA, integral_zero_measure]
    have hρA : ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m = 0 := by
      rw [Measure.restrict_eq_zero.mpr hmA, integral_zero_measure]
    change γ.1.toMeasure.snd.real A = a + 2 * τ' * ((_ - q * _) - Λ₁ * a)
    rw [hηA_real, ha0, hVA, hρA]; ring
  by_cases hb0 : b = 0
  · have hμAc : μ₁.toProbabilityMeasure.toMeasure Aᶜ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hb0 |>.resolve_right (measure_ne_top _ _)
    have hηAc : γ.1.toMeasure.snd Aᶜ = 0 := γ.2.2 hμAc
    have hmAc : m Aᶜ = 0 := hm_ac hμAc
    have ha1 : a = 1 := by linarith
    have hηA_real : γ.1.toMeasure.snd.real A = Real.cos θ₁ := by
      have hu := measureReal_union (μ := γ.1.toMeasure.snd) disjoint_compl_right hA.compl
      rw [union_compl_self, hγ_mass] at hu
      have h0 : γ.1.toMeasure.snd.real Aᶜ = 0 := by simp [measureReal_def, hηAc]
      linarith
    have hVA : ∫ x in A, V x ∂μ₁.toProbabilityMeasure.toMeasure =
        ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure := by
      have hVint : Integrable V μ₁.toProbabilityMeasure.toMeasure :=
        hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsplit := integral_add_compl hA hVint
      have h0 : ∫ x in Aᶜ, V x ∂μ₁.toProbabilityMeasure.toMeasure = 0 := by
        rw [Measure.restrict_eq_zero.mpr hμAc, integral_zero_measure]
      linarith
    have hρA : ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m =
        ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m := by
      have hρ_int := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
        μ₁.toHKMeasure).2.1
      have hsplit := integral_add_compl hA hρ_int
      have h0 : ∫ x in Aᶜ, measureDensity μ₁.toHKMeasure m x ^ q ∂m = 0 := by
        rw [Measure.restrict_eq_zero.mpr hmAc, integral_zero_measure]
      linarith
    change γ.1.toMeasure.snd.real A = a + 2 * τ' * ((_ - q * _) - Λ₁ * a)
    rw [hηA_real, ha1, hVA, hρA]
    dsimp only [Λ₁, I_tot]; field_simp [hτ'_pos.ne']; ring
  have ha : 0 < a := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha0)
  have hb : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb0)
  let δ₀ : ℝ := min a b / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hc1_pos_of : ∀ {ε : ℝ}, |ε| < δ₀ → 0 < 1 + ε / a := fun {ε} hε ↦ by
    have h1 := (abs_lt.mp hε).1
    have h2 : δ₀ ≤ a / 2 := by dsimp only [δ₀]; linarith [min_le_left a b]
    have h3 : -(1 / 2 : ℝ) ≤ ε / a := by rw [le_div_iff₀ ha]; linarith
    linarith
  have hc2_pos_of : ∀ {ε : ℝ}, |ε| < δ₀ → 0 < 1 - ε / b := fun {ε} hε ↦ by
    have h1 := (abs_lt.mp hε).2
    have h2 : δ₀ ≤ b / 2 := by dsimp only [δ₀]; linarith [min_le_right a b]
    have h3 : ε / b ≤ 1 / 2 := by rw [div_le_iff₀ hb]; linarith
    linarith
  let ν_of : ∀ ε : ℝ, |ε| < δ₀ → SHKMeasure X := fun ε hε ↦
    let c₁ : ℝ≥0 := Real.toNNReal (1 + ε / a)
    let c₂ : ℝ≥0 := Real.toNNReal (1 - ε / b)
    let νf : FiniteMeasure X := scaleTargetTwo μ₁.toProbabilityMeasure.toFiniteMeasure A c₁ c₂
    have hprob : IsProbabilityMeasure νf.toMeasure := by
      refine ⟨?_⟩
      rw [scaleTargetTwo_toMeasure _ hA c₁ c₂, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
      have hA_eq : μ₁.toProbabilityMeasure.toMeasure A = ENNReal.ofReal a :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hAc_eq : μ₁.toProbabilityMeasure.toMeasure Aᶜ = ENNReal.ofReal b :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      change (c₁ : ℝ≥0∞) * μ₁.toProbabilityMeasure.toMeasure A +
        (c₂ : ℝ≥0∞) * μ₁.toProbabilityMeasure.toMeasure Aᶜ = 1
      rw [hA_eq, hAc_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul c₁.coe_nonneg, ← ENNReal.ofReal_mul c₂.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg c₁.coe_nonneg ha.le) (mul_nonneg c₂.coe_nonneg hb.le)]
      have hsum : (c₁ : ℝ) * a + (c₂ : ℝ) * b = 1 := by
        dsimp only [c₁, c₂]
        rw [Real.coe_toNNReal _ (hc1_pos_of hε).le, Real.coe_toNNReal _ (hc2_pos_of hε).le]
        field_simp [ha.ne', hb.ne']; linarith
      rw [hsum, ENNReal.ofReal_one]
    ⟨⟨νf.toMeasure, hprob⟩⟩
  have hθ_tendsto : Tendsto (fun ε : ℝ ↦ if h : |ε| < δ₀ then dist μ₀ (ν_of ε h) else θ₁)
      (𝓝 0) (𝓝 θ₁) :=
    shk_two_set_tendsto_dist μ₀ μ₁ hA ha hb ν_of fun ε hε ↦ scaleTargetTwo_toMeasure _ hA _ _
  let pA : ℝ := γ.1.toMeasure.snd.real A
  let pAc : ℝ := γ.1.toMeasure.snd.real Aᶜ
  let VA : ℝ := ∫ x in A, V x ∂μ₁.toProbabilityMeasure.toMeasure
  let VAc : ℝ := ∫ x in Aᶜ, V x ∂μ₁.toProbabilityMeasure.toMeasure
  let ρA : ℝ := ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m
  let ρAc : ℝ := ∫ x in Aᶜ, measureDensity μ₁.toHKMeasure m x ^ q ∂m
  let f : ℝ → ℝ := fun ε ↦ -Real.log (1 + ε / a) * pA - Real.log (1 - ε / b) * pAc
  let g : ℝ → ℝ := fun ε ↦
    (ε / a) * VA - ((1 + ε / a) ^ q - 1) * ρA +
      (-(ε / b)) * VAc - ((1 - ε / b) ^ q - 1) * ρAc
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  have hf_deriv : HasDerivAt f (-pA / a + pAc / b) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε / a) (1 / a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const a).const_add 1
    have h2 : HasDerivAt (fun ε : ℝ ↦ 1 - ε / b) (-(1 / b)) 0 := by
      simpa only [id_eq, zero_sub] using
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).div_const b)
    have hlog1 : HasDerivAt (fun ε : ℝ ↦ Real.log (1 + ε / a)) ((1 / a) / (1 + 0 / a)) 0 :=
      h1.log (by norm_num)
    have hlog2 : HasDerivAt (fun ε : ℝ ↦ Real.log (1 - ε / b)) ((-(1 / b)) / (1 - 0 / b)) 0 :=
      h2.log (by norm_num)
    convert (hlog1.neg.mul_const pA).fun_sub (hlog2.mul_const pAc) using 1
    simp only [zero_div, add_zero, sub_zero, div_one]; ring
  have hg_deriv : HasDerivAt g ((VA - q * ρA) / a - (VAc - q * ρAc) / b) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε / a) (1 / a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const a).const_add 1
    have h2 : HasDerivAt (fun ε : ℝ ↦ 1 - ε / b) (-(1 / b)) 0 := by
      simpa only [id_eq, zero_sub] using
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).div_const b)
    have hp1 : HasDerivAt (fun ε : ℝ ↦ (1 + ε / a) ^ q - 1)
        (q * (1 + 0 / a) ^ (q - 1) * (1 / a)) 0 := by
      convert (h1.rpow_const (p := q) (Or.inl (by norm_num))).sub_const 1 using 1; ring
    have hp2 : HasDerivAt (fun ε : ℝ ↦ (1 - ε / b) ^ q - 1)
        (q * (1 - 0 / b) ^ (q - 1) * (-(1 / b))) 0 := by
      convert (h2.rpow_const (p := q) (Or.inl (by norm_num))).sub_const 1 using 1; ring
    have hl1 : HasDerivAt (fun ε : ℝ ↦ (ε / a) * VA) ((1 / a) * VA) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const a).mul_const VA
    have hl2 : HasDerivAt (fun ε : ℝ ↦ -(ε / b) * VAc) (-(1 / b) * VAc) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const b).neg).mul_const VAc
    convert ((hl1.fun_sub (hp1.mul_const ρA)).fun_add hl2).fun_sub (hp2.mul_const ρAc) using 1
    simp only [zero_div, add_zero, sub_zero, Real.one_rpow]; ring
  have hineq : ∀ (ε : ℝ) (hε : |ε| < δ₀),
      0 ≤ (2 * τ * shkSinc (dist μ₀ (ν_of ε hε)))⁻¹ * f ε + g ε := by
    intro ε hε
    let ν := ν_of ε hε
    let θν : ℝ := dist μ₀ ν
    have hθν0 : 0 ≤ θν := dist_nonneg
    have hθνpi : θν ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ₀ ν
    have hsinc_ν : 0 < shkSinc θν := shkSinc_pos hθν0 hθνpi
    let c₁ : ℝ≥0 := Real.toNNReal (1 + ε / a)
    let c₂ : ℝ≥0 := Real.toNNReal (1 - ε / b)
    have hc₁_coe : (c₁ : ℝ) = 1 + ε / a := Real.coe_toNNReal _ (hc1_pos_of hε).le
    have hc₂_coe : (c₂ : ℝ) = 1 - ε / b := Real.coe_toNNReal _ (hc2_pos_of hε).le
    have hc₁_ne : c₁ ≠ 0 := by
      intro h0; have h1 : (c₁ : ℝ) = 0 := by rw [h0]; rfl
      linarith [hc1_pos_of hε]
    have hc₂_ne : c₂ ≠ 0 := by
      intro h0; have h1 : (c₂ : ℝ) = 0 := by rw [h0]; rfl
      linarith [hc2_pos_of hε]
    have hν_fin : ν.toProbabilityMeasure.toFiniteMeasure =
        scaleTargetTwo μ₁.toProbabilityMeasure.toFiniteMeasure A c₁ c₂ :=
      FiniteMeasure.toMeasure_injective rfl
    obtain ⟨hobj_ν, hobj_eq⟩ := objective_scaleTargetTwo hA hc₁_ne hc₂_ne hobj_ne
    rw [← hν_fin] at hobj_ν hobj_eq
    have hcos_le : 2 * (Real.cos θ₁ - Real.cos θν) ≤ f ε := by
      have h1 := two_mul_cos_sub_le_objective_sub (ν := ν) γ hγ_eq hobj_ν
      have hlin : ((c₁ : ℝ) - 1) * a - Real.log (c₁ : ℝ) * pA +
          ((c₂ : ℝ) - 1) * b - Real.log (c₂ : ℝ) * pAc = f ε := by
        rw [hc₁_coe, hc₂_coe]; dsimp only [f, pA, pAc]; field_simp [ha.ne', hb.ne']; ring
      change 2 * (Real.cos θ₁ - Real.cos θν) ≤ _ at h1
      rw [hobj_eq] at h1
      change 2 * (Real.cos θ₁ - Real.cos θν) ≤
        (objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1).toReal +
          ((c₁ : ℝ) - 1) * a - Real.log (c₁ : ℝ) * pA +
          ((c₂ : ℝ) - 1) * b - Real.log (c₂ : ℝ) * pAc -
        (objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1).toReal at h1
      linarith
    have hhalf : (θν ^ 2 - θ₁ ^ 2) / (2 * τ) ≤ (2 * τ * shkSinc θν)⁻¹ * f ε := by
      have h1 := half_sq_sub_le_inv_shkSinc_mul_cos_sub hθ0 hθpi hθν0 hθνpi
      calc (θν ^ 2 - θ₁ ^ 2) / (2 * τ) = ((θν ^ 2 - θ₁ ^ 2) / 2) / τ := by ring
        _ ≤ ((shkSinc θν)⁻¹ * (Real.cos θ₁ - Real.cos θν)) / τ :=
            div_le_div_of_nonneg_right h1 hτ.le
        _ = (2 * τ * shkSinc θν)⁻¹ * (2 * (Real.cos θ₁ - Real.cos θν)) := by
            field_simp [hτ.ne', hsinc_ν.ne']
        _ ≤ (2 * τ * shkSinc θν)⁻¹ * f ε :=
            mul_le_mul_of_nonneg_left hcos_le (by positivity)
    have hφ_eq : (φ ν).toReal - (φ μ₁).toReal = g ε := by
      have h2 := confinedNegPowerEnergy_scaleTargetTwo m hq0 hq1 hV μ₁.toHKMeasure hA c₁ c₂
      change (confinedNegPowerEnergy m q V ⟨scaleTargetTwo μ₁.toHKMeasure.toFiniteMeasure A c₁ c₂⟩).toReal -
        (confinedNegPowerEnergy m q V μ₁.toHKMeasure).toReal =
        ((c₁ : ℝ) - 1) * VA - ((c₁ : ℝ) ^ q - 1) * ρA +
        ((c₂ : ℝ) - 1) * VAc - ((c₂ : ℝ) ^ q - 1) * ρAc at h2
      have hν_hk : ν.toHKMeasure = ⟨scaleTargetTwo μ₁.toHKMeasure.toFiniteMeasure A c₁ c₂⟩ :=
        congrArg HKMeasure.mk hν_fin
      dsimp only [φ]
      rw [hν_hk, h2, hc₁_coe, hc₂_coe]
      dsimp only [g]; ring
    have hdom₁ := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
      μ₁.toHKMeasure).2.2.1
    have hdomν := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
      ν.toHKMeasure).2.2.1
    have hm := mmStep_toReal_le hstep hbot hdom₁ hdomν
    change (φ μ₁).toReal + θ₁ ^ 2 / (2 * τ) ≤ (φ ν).toReal + θν ^ 2 / (2 * τ) at hm
    rw [sub_div] at hhalf
    linarith
  let w : ℝ → ℝ := fun ε ↦ (2 * τ * shkSinc (if h : |ε| < δ₀ then dist μ₀ (ν_of ε h) else θ₁))⁻¹
  have hw_lim : Tendsto w (𝓝 0) (𝓝 ((2 * τ')⁻¹)) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 2 * τ * shkSinc (if h : |ε| < δ₀ then dist μ₀ (ν_of ε h) else θ₁))
        (𝓝 0) (𝓝 (2 * τ')) := by
      have hc := ((continuousAt_shkSinc θ₁).tendsto.comp hθ_tendsto).const_mul (2 * τ)
      simpa only [τ', mul_assoc, Function.comp_def] using hc
    exact h1.inv₀ (by positivity)
  have hf_slope : Tendsto (fun ε : ℝ ↦ f ε / ε) (𝓝[≠] 0) (𝓝 (-pA / a + pAc / b)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hf_deriv
    refine h.congr fun ε ↦ ?_
    simp [_root_.slope, hf0, div_eq_inv_mul]
  have hg_slope : Tendsto (fun ε : ℝ ↦ g ε / ε) (𝓝[≠] 0)
      (𝓝 ((VA - q * ρA) / a - (VAc - q * ρAc) / b)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hg_deriv
    refine h.congr fun ε ↦ ?_
    simp [_root_.slope, hg0, div_eq_inv_mul]
  have hcomb_lim : Tendsto (fun ε : ℝ ↦ w ε * (f ε / ε) + g ε / ε) (𝓝[≠] 0)
      (𝓝 ((2 * τ')⁻¹ * (-pA / a + pAc / b) + ((VA - q * ρA) / a - (VAc - q * ρAc) / b))) :=
    ((hw_lim.mono_left nhdsWithin_le_nhds).mul hf_slope).add hg_slope
  have hge0 : 0 ≤ (2 * τ')⁻¹ * (-pA / a + pAc / b) + ((VA - q * ρA) / a - (VAc - q * ρAc) / b) := by
    refine ge_of_tendsto (hcomb_lim.mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_gt hx))) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos)] with ε hε_pos hε_ball
    have habs : |ε| < δ₀ := by simpa [Real.dist_eq] using hε_ball
    have hpos : 0 < ε := hε_pos
    simpa [w, dite_eq_left habs, add_div, mul_div_assoc] using div_nonneg (hineq ε habs) hpos.le
  have hle0 : (2 * τ')⁻¹ * (-pA / a + pAc / b) + ((VA - q * ρA) / a - (VAc - q * ρAc) / b) ≤ 0 := by
    refine le_of_tendsto (hcomb_lim.mono_left
      (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ ne_of_lt hx))) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₀_pos)] with ε hε_neg hε_ball
    have habs : |ε| < δ₀ := by simpa [Real.dist_eq] using hε_ball
    have hneg : ε < 0 := hε_neg
    simpa [w, dite_eq_left habs, add_div, mul_div_assoc] using
      div_nonpos_of_nonneg_of_nonpos (hineq ε habs) hneg.le
  have heq0 : (2 * τ')⁻¹ * (-pA / a + pAc / b) + ((VA - q * ρA) / a - (VAc - q * ρAc) / b) = 0 :=
    le_antisymm hle0 hge0
  have hp_sum : pA + pAc = Real.cos θ₁ := by
    dsimp only [pA, pAc]
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, hγ_mass]
  have hV_sum : VA + VAc = ∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure :=
    integral_add_compl hA (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
      μ₁.toHKMeasure).1
  have hρ_sum : ρA + ρAc = ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m :=
    integral_add_compl hA (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
      μ₁.toHKMeasure).2.1
  change pA = a + 2 * τ' * ((VA - q * ρA) - Λ₁ * a)
  dsimp only [Λ₁, I_tot]
  have hmul : a * b * ((2 * τ')⁻¹ * (-pA / a + pAc / b) +
      ((VA - q * ρA) / a - (VAc - q * ρAc) / b)) = 0 := by rw [heq0, mul_zero]
  field_simp [ha.ne', hb.ne', hτ'_pos.ne'] at hmul ⊢
  have hb_eq : b = 1 - a := by linarith
  have hpAc_eq : pAc = Real.cos θ₁ - pA := by linarith
  have hVAc_eq : VAc = (∫ x, V x ∂μ₁.toProbabilityMeasure.toMeasure) - VA := by linarith
  have hρAc_eq : ρAc = (∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m) - ρA := by linarith
  rw [hb_eq, hpAc_eq, hVAc_eq, hρAc_eq] at hmul
  linarith

/-- `[on actual measures]` **Proposition 4.3(1) (`E6.md` §4.4bis):**
for any compact metric space `X`, finite Borel reference `m`, `0 < q < 1`, continuous `V`,
positivity shift `C0` (`∀ x, 0 < V x + C0`), sublevel bound `C`, `D := max (C - (-C0 - K0)) 1`,
and any exact `SHK` minimizing step `IsMMStep φ τ μ₀ μ₁` with `φ μ₀ ≤ C` and `0 < τ ≤ π² / (32 D)`:
1. `θ₁ := dist μ₀ μ₁ ≤ π / 4` and `θ₁ ^ 2 ≤ 2 * D * τ`;
2. `ρ₁ > 0` `m`-a.e. and `m ≪ μ₁`;
3. letting `τ' := τ * shkSinc θ₁` and `Φ y := V y - q * (m.rnDeriv μ₁ y).toReal ^ (1 - q)`
   (which equals `V y - q * ρ₁ y ^ (q - 1)` `m`-a.e. and `V y` on the singular part of `μ₁`),
   `Φ` is `μ₁`-integrable, the multiplier `Λ₁ := ∫ Φ dμ₁ + (1 - cos θ₁) / (2 τ')` satisfies
   `-C0 - K0 ≤ Λ₁ ≤ 3 * D - C0` and `|Λ₁| ≤ max |C0 + K0| |3 * D - C0|` (`(4.7b)`), and for
   EVERY optimal ordinary LET plan `γ` between `μ₀` and `μ₁`, the set-integral identity and
   pointwise Euler–Lagrange equation `(4.7a)` hold both `μ₁`-a.e. and `m`-a.e. (uniformly for
   all `θ₁ ∈ [0, π / 4]`, including `θ₁ = 0`). -/
theorem confinedNegPowerEnergy_compact_shk_step_eulerLagrange
    (m : Measure X) [IsFiniteMeasure m] {q C0 C τ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {μ₀ μ₁ : SHKMeasure X}
    (hφ0 : confinedNegPowerEnergy m q V μ₀.toHKMeasure ≤ (C : EReal))
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ Real.pi ^ 2 / (32 * max (C - (-C0 - (1 - q) * (2 * q) ^ (q / (1 - q)) *
        ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m)) 1))
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ μ₀ μ₁) :
    let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let D : ℝ := max (C - (-C0 - K0)) 1
    let θ₁ : ℝ := dist μ₀ μ₁
    let τ' : ℝ := τ * shkSinc θ₁
    let Φ : X → ℝ := fun y ↦
      V y - q * (m.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal ^ (1 - q)
    let Λ₁ : ℝ := (∫ y, Φ y ∂μ₁.toProbabilityMeasure.toMeasure) + (1 - Real.cos θ₁) / (2 * τ')
    θ₁ ≤ Real.pi / 4 ∧
    θ₁ ^ 2 ≤ 2 * D * τ ∧
    (∀ᵐ x ∂m, 0 < measureDensity μ₁.toHKMeasure m x) ∧
    m ≪ μ₁.toProbabilityMeasure.toMeasure ∧
    Integrable Φ μ₁.toProbabilityMeasure.toMeasure ∧
    -C0 - K0 ≤ Λ₁ ∧ Λ₁ ≤ 3 * D - C0 ∧
    |Λ₁| ≤ max |C0 + K0| |3 * D - C0| ∧
    ∀ (γ : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure),
      objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 =
        ENNReal.ofReal (hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2) →
      (∀ A : Set X, MeasurableSet A →
        γ.1.toMeasure.snd.real A =
          μ₁.toProbabilityMeasure.toMeasure.real A +
            2 * τ' * (((∫ x in A, V x ∂μ₁.toProbabilityMeasure.toMeasure) -
                q * ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m) -
              Λ₁ * μ₁.toProbabilityMeasure.toMeasure.real A)) ∧
      (∀ᵐ y ∂μ₁.toProbabilityMeasure.toMeasure,
        (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal =
          1 + 2 * τ' * (Φ y - Λ₁)) ∧
      (∀ᵐ y ∂m,
        (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal =
          1 + 2 * τ' * (V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) - Λ₁)) := by
  intro K0 D θ₁ τ' Φ Λ₁
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  have hW_int : Integrable (fun x : X ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    confinedNegPowerEnergy_compact_shift_integrable m hV hW_pos
  have hD_ge1 : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hCD : C - (-C0 - K0) ≤ D := le_max_left _ _
  obtain ⟨hV₀, _, hdom₀, _⟩ :=
    confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ₀.toHKMeasure
  obtain ⟨hV₁, hρ₁, hdom₁, _⟩ :=
    confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV μ₁.toHKMeasure
  have hlow₁ : ((-C0 - K0 : ℝ) : EReal) ≤ φ μ₁ :=
    confinedNegPowerEnergy_shk_ge_lower m hq0 hq1 hW_pos hW_int μ₁
  have hlow₁_real : -C0 - K0 ≤ (φ μ₁).toReal := by
    rw [← coe_toReal_of_mem_dom hbot hdom₁, EReal.coe_le_coe_iff] at hlow₁; exact hlow₁
  have hφ0_real : (φ μ₀).toReal ≤ C := by
    have hφ0' : φ μ₀ ≤ (C : EReal) := hφ0
    rw [← coe_toReal_of_mem_dom hbot hdom₀, EReal.coe_le_coe_iff] at hφ0'; exact hφ0'
  have hmin0 := mmStep_toReal_le hstep hbot hdom₁ hdom₀
  change (φ μ₁).toReal + θ₁ ^ 2 / (2 * τ) ≤ (φ μ₀).toReal + dist μ₀ μ₀ ^ 2 / (2 * τ) at hmin0
  rw [dist_self, zero_pow two_ne_zero, zero_div, add_zero] at hmin0
  have hφ1_le : (φ μ₁).toReal ≤ C := by
    have hsq_nn : 0 ≤ θ₁ ^ 2 / (2 * τ) := by positivity
    linarith
  have hθ_sq : θ₁ ^ 2 ≤ 2 * D * τ := by
    have h1 : θ₁ ^ 2 / (2 * τ) ≤ D := by linarith
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp h1; linarith
  have hθ0 : 0 ≤ θ₁ := dist_nonneg
  have hθ_le : θ₁ ≤ Real.pi / 4 := by
    have hsq : θ₁ ^ 2 ≤ (Real.pi / 4) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hτ_le (by positivity : (0 : ℝ) ≤ 2 * D)
      have h2 : 2 * D * (Real.pi ^ 2 / (32 * D)) = (Real.pi / 4) ^ 2 := by
        field_simp [hD_pos.ne']; ring
      linarith
    nlinarith [Real.pi_pos]
  have hθpi : θ₁ ≤ Real.pi / 2 := hθ_le.trans (by linarith [Real.pi_pos])
  have hsinc_pos : 0 < shkSinc θ₁ := shkSinc_pos hθ0 hθpi
  have hτ'_pos : 0 < τ' := mul_pos hτ_pos hsinc_pos
  have hρ_pos : ∀ᵐ x ∂m, 0 < measureDensity μ₁.toHKMeasure m x :=
    confinedNegPowerEnergy_compact_shk_step_density_pos m hq0 hq1 hV hτ_pos hstep
  have hm_ac : m ≪ μ₁.toProbabilityMeasure.toMeasure :=
    m_ac_of_measureDensity_pos m μ₁.toHKMeasure hρ_pos
  -- Reverse density `d = dm / dμ₁`: integrability and set-integral identification of `Φ`
  let μ₁M : Measure X := μ₁.toProbabilityMeasure.toMeasure
  have hV₁_M : Integrable V μ₁M := hV₁
  let d : X → ℝ := fun y ↦ (m.rnDeriv μ₁M y).toReal
  have hr : ∀ᵐ x ∂m, d x = (measureDensity μ₁.toHKMeasure m x)⁻¹ := by
    filter_upwards [Measure.inv_rnDeriv' hm_ac] with x hx
    exact (congrArg ENNReal.toReal hx).symm.trans (ENNReal.toReal_inv _)
  have heq_mul : ∀ᵐ y ∂μ₁M, d y * measureDensity μ₁.toHKMeasure m y ^ q = d y ^ (1 - q) := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ₁M hr,
      Measure.rnDeriv_lt_top m μ₁M] with y hinv hfin
    by_cases hz : m.rnDeriv μ₁M y = 0
    · simp [d, hz, Real.zero_rpow (sub_ne_zero.mpr hq1.ne')]
    · have hd : 0 < d y := ENNReal.toReal_pos hz hfin.ne
      have hx : measureDensity μ₁.toHKMeasure m y = (d y)⁻¹ := by rw [hinv hz, inv_inv]
      rw [hx, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, mul_comm, ← Real.rpow_add_one hd.ne']
      congr 1; ring
  have hd_pow_int : Integrable (fun y ↦ d y ^ (1 - q)) μ₁M :=
    ((integrable_toReal_rnDeriv_mul_iff hm_ac).mpr hρ₁).congr heq_mul
  have hΦ_int : Integrable Φ μ₁M := hV₁_M.sub (hd_pow_int.const_mul q)
  have hΦ_setInt : ∀ A : Set X, MeasurableSet A →
      ∫ y in A, Φ y ∂μ₁M =
        (∫ y in A, V y ∂μ₁M) - q * ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m := by
    intro A hA
    have hd_set : ∫ y in A, d y ^ (1 - q) ∂μ₁M =
        ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m :=
      (integral_congr_ae (ae_restrict_of_ae (heq_mul.mono fun _ h ↦ h.symm))).trans
        (setIntegral_toReal_rnDeriv_mul hm_ac hA)
    dsimp only [Φ]
    rw [integral_sub hV₁_M.integrableOn (hd_pow_int.const_mul q).integrableOn,
      integral_const_mul, hd_set]
  have hΦ_univ : ∫ y, Φ y ∂μ₁M =
      (∫ x, V x ∂μ₁M) - q * ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m := by
    simpa [setIntegral_univ] using hΦ_setInt univ MeasurableSet.univ
  have hρ₁_nn : 0 ≤ ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (measureDensity_nonneg _ _ _) _
  have hΛ_ge : -C0 - K0 ≤ Λ₁ := by
    have hφ1_eq : (φ μ₁).toReal = (∫ x, V x ∂μ₁M) -
        ∫ x, measureDensity μ₁.toHKMeasure m x ^ q ∂m := by
      dsimp only [φ]
      rw [confinedNegPowerEnergy_of_dom m q V μ₁.toHKMeasure ⟨hV₁, hρ₁⟩, EReal.toReal_coe]
      rfl
    have hI_ge : (φ μ₁).toReal ≤ ∫ y, Φ y ∂μ₁M := by rw [hΦ_univ, hφ1_eq]; nlinarith
    have hcos_ge : 0 ≤ (1 - Real.cos θ₁) / (2 * τ') :=
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)
    linarith
  have hΛ_le : Λ₁ ≤ 3 * D - C0 := by
    have hcoer := (confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int
      (μ := μ₁.toHKMeasure) hV₁).2.2.2
    have hμ₁_univ : (μ₁.toHKMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
      change (μ₁.toProbabilityMeasure : Measure X).real univ = 1; simp
    rw [hμ₁_univ, mul_one] at hcoer
    have hW_le : ∫ x, (V x + C0) ∂μ₁M ≤ 2 * D := by
      change (1 / 2) * ∫ x, (V x + C0) ∂μ₁M ≤ (φ μ₁).toReal + C0 + K0 at hcoer; linarith
    have hV_le : ∫ x, V x ∂μ₁M ≤ 2 * D - C0 := by
      have hadd : ∫ x, (V x + C0) ∂μ₁M = (∫ x, V x ∂μ₁M) + C0 := by
        rw [integral_add hV₁_M (integrable_const C0), integral_const]; simp [μ₁M]
      linarith
    have hI_le : ∫ y, Φ y ∂μ₁M ≤ 2 * D - C0 := by rw [hΦ_univ]; nlinarith
    have hsinc_half : (1 / 2 : ℝ) ≤ shkSinc θ₁ := by
      have h1 := one_sub_sq_div_six_le_shkSinc hθ0
      have h2 : θ₁ < 1 := hθ_le.trans_lt (by linarith [Real.pi_lt_four])
      nlinarith
    have hcos_le : (1 - Real.cos θ₁) / (2 * τ') ≤ D := by
      have h1 : 1 - Real.cos θ₁ ≤ θ₁ ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos hθ0]
      have h2 : (1 - Real.cos θ₁) / (2 * τ') ≤ (θ₁ ^ 2 / 2) / (2 * τ * (1 / 2)) := by
        have hden : 2 * τ * (1 / 2) ≤ 2 * τ' := by dsimp only [τ']; nlinarith
        calc (1 - Real.cos θ₁) / (2 * τ')
            ≤ (θ₁ ^ 2 / 2) / (2 * τ') := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ (θ₁ ^ 2 / 2) / (2 * τ * (1 / 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h3 : (θ₁ ^ 2 / 2) / (2 * τ * (1 / 2)) = θ₁ ^ 2 / (2 * τ) := by field_simp [hτ_pos.ne']
      have h4 : θ₁ ^ 2 / (2 * τ) ≤ D := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mpr (by linarith)
      linarith
    dsimp only [Λ₁]; linarith
  have hΛ_abs : |Λ₁| ≤ max |C0 + K0| |3 * D - C0| := by
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (C0 + K0), le_abs_self (C0 + K0), le_max_left |C0 + K0| |3 * D - C0|]
    · linarith [le_abs_self (3 * D - C0), le_max_right |C0 + K0| |3 * D - C0|]
  refine ⟨hθ_le, hθ_sq, hρ_pos, hm_ac, hΦ_int, hΛ_ge, hΛ_le, hΛ_abs, fun γ hγ_eq ↦ ?_⟩
  have hset := shk_step_integral_eulerLagrange m hq0 hq1 hV hτ_pos hstep hρ_pos γ hγ_eq
  have hset' : ∀ A : Set X, MeasurableSet A →
      γ.1.toMeasure.snd.real A =
        μ₁M.real A + 2 * τ' * (((∫ x in A, V x ∂μ₁M) -
          q * ∫ x in A, measureDensity μ₁.toHKMeasure m x ^ q ∂m) - Λ₁ * μ₁M.real A) := by
    intro A hA; simpa only [Λ₁, hΦ_univ, μ₁M] using hset A hA
  have hv_int : Integrable (fun y ↦ (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal) μ₁M :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hrhs_int : Integrable (fun y ↦ 1 + 2 * τ' * (Φ y - Λ₁)) μ₁M :=
    (integrable_const _).add ((hΦ_int.sub (integrable_const _)).const_mul _)
  have hae_μ₁ : ∀ᵐ y ∂μ₁M,
      (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal = 1 + 2 * τ' * (Φ y - Λ₁) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hv_int hrhs_int ?_
    intro A hA _
    have hγ2 : γ.1.toMeasure.snd ≪ μ₁M := γ.2.2
    have hsub_int : IntegrableOn (fun y ↦ Φ y - Λ₁) A μ₁M :=
      hΦ_int.integrableOn.sub (integrable_const Λ₁).integrableOn
    have hrhs_eq : ∫ x in A, (1 + 2 * τ' * (Φ x - Λ₁)) ∂μ₁M =
        μ₁M.real A + 2 * τ' * (∫ y in A, Φ y ∂μ₁M - Λ₁ * μ₁M.real A) := by
      rw [integral_add (integrable_const (1 : ℝ)).integrableOn (hsub_int.const_mul (2 * τ')),
        integral_const_mul,
        integral_sub hΦ_int.integrableOn (integrable_const Λ₁).integrableOn,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
      ring
    rw [Measure.setIntegral_toReal_rnDeriv hγ2 A, hset' A hA, ← hΦ_setInt A hA, hrhs_eq]
  have hae_m : ∀ᵐ y ∂m,
      (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal =
        1 + 2 * τ' * (V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) - Λ₁) := by
    filter_upwards [hm_ac.ae_le hae_μ₁, hr, hρ_pos] with y hy hry hpy
    dsimp only [Φ] at hy
    have hpow : d y ^ (1 - q) = measureDensity μ₁.toHKMeasure m y ^ (q - 1) := by
      rw [hry, Real.inv_rpow hpy.le, ← Real.rpow_neg hpy.le]; congr 1; ring
    change (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal = 1 + 2 * τ' * (V y - q * d y ^ (1 - q) - Λ₁) at hy
    rwa [hpow] at hy
  exact ⟨hset', hae_μ₁, hae_m⟩

/-! ### Part 4: Unified Edge-Trapping Lower Comparison, Proposition 4.3(2a), and `(4.7d)` -/

/-- Unified edge-trapping lower comparison for an optimal ordinary LET plan satisfying
the reverse-density Euler–Lagrange identity `(4.7a)`. Used identically for Proposition 4.3(2a)
(lower floor `Φ_{μ₁} ≥ b₀`) and Proposition 4.3(3b) (discrete instant creation `(4.7d)`). -/
private theorem shk_lower_level_null_of_eulerLagrange
    (m : Measure X) [IsFiniteMeasure m] {q τ' Λ K k : ℝ} {V b : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV_meas : Measurable V) (hτ' : 0 < τ')
    {μ₀ μ₁ : SHKMeasure X}
    (hρ₀_pos : ∀ᵐ x ∂m, 0 < measureDensity μ₀.toHKMeasure m x)
    (hρ₁_pos : ∀ᵐ x ∂m, 0 < measureDensity μ₁.toHKMeasure m x)
    (γ : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure)
    (hγ_min : ∀ η : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure
        μ₁.toProbabilityMeasure.toFiniteMeasure,
      objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 ≤
        objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure η.1)
    (hEL_μ₁ : ∀ᵐ y ∂μ₁.toProbabilityMeasure.toMeasure,
      (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal =
        1 + 2 * τ' * (V y - q * (m.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal ^ (1 - q) - Λ))
    (hk_le_val : k ≤ 1 + 2 * τ' * (K - Λ))
    (hKV : ∀ x : X, K < V x)
    (hb_meas : Measurable b)
    (hb_strict : ∀ᵐ x ∂m,
      V x - q * measureDensity μ₁.toHKMeasure m x ^ (q - 1) < K →
        measureDensity μ₁.toHKMeasure m x < b x)
    (hb_prev : 0 < k → ∀ᵐ x ∂m, k ^ 2 * b x ≤ measureDensity μ₀.toHKMeasure m x) :
    (∀ᵐ y ∂μ₁.toProbabilityMeasure.toMeasure,
      k ≤ (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal) ∧
    (∀ᵐ y ∂m,
      k ≤ 1 + 2 * τ' * (V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) - Λ)) := by
  let μ₀M : Measure X := μ₀.toProbabilityMeasure.toMeasure
  let μ₁M : Measure X := μ₁.toProbabilityMeasure.toMeasure
  let u : X → ℝ := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ₀M x).toReal
  let v : X → ℝ := fun y ↦ (γ.1.toMeasure.snd.rnDeriv μ₁M y).toReal
  let d : X → ℝ := fun y ↦ (m.rnDeriv μ₁M y).toReal
  let Φ : X → ℝ := fun y ↦ V y - q * d y ^ (1 - q)
  have hm_ac0 : m ≪ μ₀M := m_ac_of_measureDensity_pos m μ₀.toHKMeasure hρ₀_pos
  have hm_ac1 : m ≪ μ₁M := m_ac_of_measureDensity_pos m μ₁.toHKMeasure hρ₁_pos
  have hm_eq : m = μ₁M.withDensity (m.rnDeriv μ₁M) :=
    (Measure.withDensity_rnDeriv_eq m μ₁M hm_ac1).symm
  obtain ⟨A₀, A₁, hA₀, hA₁, hprod, hγ_ae⟩ := exists_optimal_density_sets γ hγ_min
  have hdiag : ∀ x ∈ A₀ ∩ A₁, 1 ≤ u x * v x := by
    intro x hx
    have h1 := hprod x hx.1 x hx.2
    have hcos : hopfLaxCos (dist x x) = 1 := by
      simp [hopfLaxCos, dist_self, min_eq_left Real.pi_div_two_pos.le]
    rw [hcos, one_pow, ENNReal.ofReal_one] at h1
    have hne : γ.1.toMeasure.fst.rnDeriv μ₀M x * γ.1.toMeasure.snd.rnDeriv μ₁M x ≠ ⊤ :=
      ENNReal.mul_ne_top (hA₀.finite x hx.1) (hA₁.finite x hx.2)
    have h2 := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul] at h2
  have hv_meas : Measurable v := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hd_meas : Measurable d := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hΦ_meas : Measurable Φ := hV_meas.sub (measurable_const.mul (hd_meas.pow_const _))
  let E_EL : Set X := {y | v y = 1 + 2 * τ' * (Φ y - Λ)}
  have hE_EL_meas : MeasurableSet E_EL :=
    measurableSet_eq_fun hv_meas
      (measurable_const.add (measurable_const.mul (hΦ_meas.sub measurable_const)))
  have hE_EL_conull : μ₁M E_ELᶜ = 0 := by
    simpa only [E_EL, ae_iff, compl_ofPred] using hEL_μ₁
  let S_pos : Set X := {y | 0 < m.rnDeriv μ₁M y ∧ m.rnDeriv μ₁M y < ⊤}
  have hS_pos_meas : MeasurableSet S_pos :=
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).inter
      (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
  have hμ₁_restrict_S_ac : μ₁M.restrict S_pos ≪ m := by
    refine Measure.AbsolutelyContinuous.mk fun T hTm hmT ↦ ?_
    rw [hm_eq, withDensity_apply _ hTm] at hmT
    have hzero := (setLIntegral_eq_zero_iff' hTm (Measure.measurable_rnDeriv _ _).aemeasurable).mp hmT
    rw [Measure.restrict_apply hTm]
    have hnull : ∀ᵐ y ∂μ₁M, y ∉ T ∩ S_pos := by
      filter_upwards [hzero] with y hy ⟨hyT, hyS⟩
      exact hyS.1.ne' (hy hyT)
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have hm_A₀c : m A₀ᶜ = 0 := hm_ac0 hA₀.conull
  have hμ₁_SA₀c : μ₁M (S_pos ∩ A₀ᶜ) = 0 := by
    have h := hμ₁_restrict_S_ac hm_A₀c
    rwa [Measure.restrict_apply hA₀.measurableSet.compl, inter_comm] at h
  let B_raw : Set X := {y | v y < k}
  have hB_raw_meas : MeasurableSet B_raw := measurableSet_lt hv_meas measurable_const
  -- Any `y ∈ E_EL ∩ B_raw` with `m.rnDeriv μ₁M y < ⊤` MUST satisfy `0 < m.rnDeriv μ₁M y`
  have hpos_of_B : ∀ y ∈ E_EL, y ∈ B_raw → m.rnDeriv μ₁M y < ⊤ → y ∈ S_pos := by
    intro y hyEL hyB hlt
    refine ⟨?_, hlt⟩
    by_contra h0
    have hz : m.rnDeriv μ₁M y = 0 := le_antisymm (not_lt.mp h0) bot_le
    have hvy : v y = 1 + 2 * τ' * (V y - Λ) := by
      have h : v y = 1 + 2 * τ' * (V y - q * (m.rnDeriv μ₁M y).toReal ^ (1 - q) - Λ) := hyEL
      rwa [hz, ENNReal.toReal_zero, Real.zero_rpow (sub_ne_zero.mpr hq1.ne'), mul_zero, sub_zero] at h
    have : 1 + 2 * τ' * (K - Λ) < 1 + 2 * τ' * (V y - Λ) := by nlinarith [hKV y]
    exact (lt_asymm hyB (lt_of_le_of_lt hk_le_val (hvy ▸ this))).elim
  let B_minus : Set X := A₀ ∩ A₁ ∩ E_EL ∩ S_pos ∩ B_raw
  have hBm : MeasurableSet B_minus :=
    (((hA₀.measurableSet.inter hA₁.measurableSet).inter hE_EL_meas).inter hS_pos_meas).inter hB_raw_meas
  have hμ₁B : μ₁M B_minus = 0 := by
    by_cases hk_pos : 0 < k
    · have hγ_snd_EL : ∀ᵐ z ∂γ.1.toMeasure, z.2 ∈ E_EL :=
        ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hEL_μ₁)
      have hγ_snd_lt : ∀ᵐ z ∂γ.1.toMeasure, m.rnDeriv μ₁M z.2 < ⊤ :=
        ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le (Measure.rnDeriv_lt_top m μ₁M))
      have hγ_snd_A₀ : ∀ᵐ z ∂γ.1.toMeasure, z.2 ∉ S_pos ∨ z.2 ∈ A₀ := by
        have hμ : ∀ᵐ y ∂μ₁M, y ∉ S_pos ∨ y ∈ A₀ := by
          rw [ae_iff]
          convert hμ₁_SA₀c using 2
          ext y; simp [not_or]
        exact ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hμ)
      have htrap : γ.1.toMeasure (B_minus ×ˢ B_minusᶜ) = 0 := by
        have hae : ∀ᵐ z ∂γ.1.toMeasure, z ∉ B_minus ×ˢ B_minusᶜ := by
          filter_upwards [hγ_ae, hγ_snd_EL, hγ_snd_lt, hγ_snd_A₀] with z hz hELz hltz hSAz hzmem
          rcases hz with ⟨hxA₀, hyA₁, hprod_eq⟩
          rcases hzmem with ⟨hxB, hy_notB⟩
          have hdiag_x : 1 ≤ u z.1 * v z.1 := hdiag z.1 ⟨hxB.1.1.1.1, hxB.1.1.1.2⟩
          have hux_pos : 0 < u z.1 := by
            by_contra h0; have : u z.1 = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
            rw [this, zero_mul] at hdiag_x; linarith
          have hux_gt : 1 / k < u z.1 := by
            rw [div_lt_iff₀ hk_pos]
            have : u z.1 * v z.1 < u z.1 * k := mul_lt_mul_of_pos_left hxB.2 hux_pos
            linarith
          have hprod_real : u z.1 * v z.2 = hopfLaxCos (dist z.1 z.2) ^ 2 := by
            have hto := congrArg ENNReal.toReal hprod_eq
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hto
          have hcos_le1 : hopfLaxCos (dist z.1 z.2) ^ 2 ≤ 1 := by
            rw [hopfLaxCos]
            nlinarith [Real.neg_one_le_cos (min (dist z.1 z.2) (π / 2)),
              Real.cos_le_one (min (dist z.1 z.2) (π / 2))]
          have hvy_lt : v z.2 < k := by
            have h1 : u z.1 * v z.2 ≤ 1 := hprod_real.le.trans hcos_le1
            have h2 : (1 / k) * k = 1 := by field_simp [hk_pos.ne']
            nlinarith [ENNReal.toReal_nonneg (a := γ.1.toMeasure.snd.rnDeriv μ₁M z.2)]
          have hyS : z.2 ∈ S_pos := hpos_of_B z.2 hELz hvy_lt hltz
          have hyA₀ : z.2 ∈ A₀ := hSAz.resolve_left (not_not.mpr hyS)
          exact hy_notB ⟨⟨⟨⟨hyA₀, hyA₁⟩, hELz⟩, hyS⟩, hvy_lt⟩
        simpa only [ae_iff, not_not, ofPred_mem_eq] using hae
      have hη_le : γ.1.toMeasure.fst.real B_minus ≤ γ.1.toMeasure.snd.real B_minus := by
        have hfst : γ.1.toMeasure.fst.real B_minus = γ.1.toMeasure.real (B_minus ×ˢ univ) := by
          rw [measureReal_def, measureReal_def, Measure.fst_apply hBm]
          congr 2; ext ⟨x, y⟩; simp
        have hsnd : γ.1.toMeasure.snd.real B_minus = γ.1.toMeasure.real (univ ×ˢ B_minus) := by
          rw [measureReal_def, measureReal_def, Measure.snd_apply hBm]
          congr 2; ext ⟨x, y⟩; simp
        have hsplit : B_minus ×ˢ univ = (B_minus ×ˢ B_minus) ∪ (B_minus ×ˢ B_minusᶜ) := by
          ext ⟨x, y⟩; simp; tauto
        have hdisj : Disjoint (B_minus ×ˢ B_minus) (B_minus ×ˢ B_minusᶜ) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        have htrap_real : γ.1.toMeasure.real (B_minus ×ˢ B_minusᶜ) = 0 := by
          simp [measureReal_def, htrap]
        rw [hfst, hsnd, hsplit, measureReal_union hdisj (hBm.prod hBm.compl), htrap_real, add_zero]
        exact measureReal_mono (Set.prod_mono_left (subset_univ _))
      have hu_int : Integrable u μ₀M :=
        integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
          (Measure.lintegral_rnDeriv_lt_top _ _).ne
      have hη₀_ge : (1 / k) * μ₀M.real B_minus ≤ γ.1.toMeasure.fst.real B_minus := by
        rw [← Measure.setIntegral_toReal_rnDeriv γ.2.1 B_minus]
        have hconst : (1 / k) * μ₀M.real B_minus = ∫ _ in B_minus, (1 / k) ∂μ₀M := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        refine setIntegral_mono_on (integrable_const _).integrableOn hu_int.integrableOn hBm fun x hx ↦ ?_
        have hdiag_x : 1 ≤ u x * v x := hdiag x ⟨hx.1.1.1.1, hx.1.1.1.2⟩
        have hux_pos : 0 < u x := by
          by_contra h0; have : u x = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
          rw [this, zero_mul] at hdiag_x; linarith
        change 1 / k ≤ u x
        rw [div_le_iff₀ hk_pos]
        have : u x * v x ≤ u x * k := mul_le_mul_of_nonneg_left hx.2.le hux_pos.le
        linarith
      have hv_int : Integrable v μ₁M :=
        integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
          (Measure.lintegral_rnDeriv_lt_top _ _).ne
      have hη₁_le : γ.1.toMeasure.snd.real B_minus ≤ k * μ₁M.real B_minus := by
        rw [← Measure.setIntegral_toReal_rnDeriv γ.2.2 B_minus]
        have hconst : k * μ₁M.real B_minus = ∫ _ in B_minus, k ∂μ₁M := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [hconst]
        exact setIntegral_mono_on hv_int.integrableOn (integrable_const _).integrableOn hBm
          fun y hy ↦ hy.2.le
      -- Compare `∫_{B_minus} b dm = ∫_{B_minus} d * b dμ₁` against `μ₁M.real B_minus = ∫_{B_minus} 1 dμ₁`
      have hρ₀_int : Integrable (fun x ↦ measureDensity μ₀.toHKMeasure m x) m :=
        integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
          (Measure.lintegral_rnDeriv_lt_top _ _).ne
      have hr_inv : ∀ᵐ x ∂m, d x = (measureDensity μ₁.toHKMeasure m x)⁻¹ := by
        filter_upwards [Measure.inv_rnDeriv' hm_ac1] with x hx
        exact (congrArg ENNReal.toReal hx).symm.trans (ENNReal.toReal_inv _)
      have hdb_gt1_m : ∀ᵐ x ∂m.restrict B_minus, 1 < d x * b x ∧ 0 ≤ b x := by
        refine (ae_restrict_iff' hBm).mpr ?_
        filter_upwards [hb_strict, hr_inv, hρ₁_pos] with x hstr hinv hpos hmem
        have hpow : d x ^ (1 - q) = measureDensity μ₁.toHKMeasure m x ^ (q - 1) := by
          rw [hinv, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]; congr 1; ring
        have hlt_K : V x - q * measureDensity μ₁.toHKMeasure m x ^ (q - 1) < K := by
          have hEL : v x = 1 + 2 * τ' * (V x - q * d x ^ (1 - q) - Λ) := hmem.1.1.2
          rw [hpow] at hEL
          have : 1 + 2 * τ' * (V x - q * measureDensity μ₁.toHKMeasure m x ^ (q - 1) - Λ) <
              1 + 2 * τ' * (K - Λ) := lt_of_lt_of_le (hEL ▸ hmem.2) hk_le_val
          nlinarith
        have hρ_lt : measureDensity μ₁.toHKMeasure m x < b x := hstr hlt_K
        have hd_pos : 0 < d x := by rw [hinv]; positivity
        have hmul : d x * measureDensity μ₁.toHKMeasure m x = 1 := by
          rw [hinv, inv_mul_cancel₀ hpos.ne']
        exact ⟨by nlinarith, hpos.le.trans hρ_lt.le⟩
      have hb_int_m : IntegrableOn b B_minus m := by
        refine (hρ₀_int.integrableOn.div_const (k ^ 2)).mono' hb_meas.aestronglyMeasurable ?_
        filter_upwards [hdb_gt1_m, ae_restrict_of_ae (hb_prev hk_pos)] with x ⟨_, hb_nn⟩ hprev
        rw [Real.norm_of_nonneg hb_nn, le_div_iff₀ (sq_pos_of_pos hk_pos)]
        linarith
      have hμ₀_ge : k ^ 2 * ∫ x in B_minus, b x ∂m ≤ μ₀M.real B_minus := by
        have h1 : k ^ 2 * ∫ x in B_minus, b x ∂m ≤
            ∫ x in B_minus, measureDensity μ₀.toHKMeasure m x ∂m := by
          rw [← integral_const_mul]
          exact integral_mono_ae (hb_int_m.const_mul _) hρ₀_int.integrableOn
            (ae_restrict_of_ae (hb_prev hk_pos))
        have h2 : ∫ x in B_minus, measureDensity μ₀.toHKMeasure m x ∂m ≤ μ₀M.real B_minus := by
          have hle := Measure.setLIntegral_rnDeriv_le (μ := μ₀M) (ν := m) B_minus
          have hto := ENNReal.toReal_mono (measure_ne_top μ₀M B_minus) hle
          have heq : (∫⁻ x in B_minus, μ₀M.rnDeriv m x ∂m).toReal =
              ∫ x in B_minus, measureDensity μ₀.toHKMeasure m x ∂m := by
            rw [← integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable
              (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))]
            rfl
          rwa [heq] at hto
        linarith
      have hdb_eq : ∫ x in B_minus, b x ∂m = ∫ y in B_minus, d y * b y ∂μ₁M :=
        (setIntegral_toReal_rnDeriv_mul hm_ac1 hBm).symm
      have hdb_int_μ₁ : IntegrableOn (fun y ↦ d y * b y) B_minus μ₁M := by
        have h := hb_int_m
        rw [IntegrableOn, hm_eq, restrict_withDensity hBm] at h
        have h' := (integrable_withDensity_iff_integrable_smul₀'
          (Measure.measurable_rnDeriv _ _).aemeasurable
          (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))).mp h
        simpa only [IntegrableOn, d, smul_eq_mul] using h'
      have hμ₁B_ac : μ₁M.restrict B_minus ≪ m.restrict B_minus := by
        refine Measure.AbsolutelyContinuous.mk fun T hTm hmT ↦ ?_
        rw [Measure.restrict_apply hTm] at hmT ⊢
        have h := hμ₁_restrict_S_ac hmT
        rw [Measure.restrict_apply (hTm.inter hBm)] at h
        have hsub : T ∩ B_minus ⊆ (T ∩ B_minus) ∩ S_pos := fun y hy ↦ ⟨hy, hy.2.1.2⟩
        exact measure_mono_null hsub h
      have hdb_gt1_μ₁ : ∀ᵐ y ∂μ₁M.restrict B_minus, 1 < d y * b y :=
        hμ₁B_ac.ae_le (hdb_gt1_m.mono fun _ h ↦ h.1)
      have hint_le : ∫ y in B_minus, (d y * b y - 1) ∂μ₁M ≤ 0 := by
        have hcomb : k * ∫ y in B_minus, d y * b y ∂μ₁M ≤ k * μ₁M.real B_minus := by
          have hk1 : (1 / k) * (k ^ 2 * ∫ x in B_minus, b x ∂m) = k * ∫ x in B_minus, b x ∂m := by
            field_simp [hk_pos.ne']
          have hlow := mul_le_mul_of_nonneg_left hμ₀_ge (by positivity : (0 : ℝ) ≤ 1 / k)
          rw [hdb_eq] at hk1 hlow
          linarith
        have hdiv : ∫ y in B_minus, d y * b y ∂μ₁M ≤ μ₁M.real B_minus := by nlinarith
        rw [integral_sub hdb_int_μ₁ (integrable_const _).integrableOn, setIntegral_const,
          smul_eq_mul, mul_one]
        linarith
      have hdiff_nn : 0 ≤ᵐ[μ₁M.restrict B_minus] fun y ↦ d y * b y - 1 :=
        hdb_gt1_μ₁.mono fun _ h ↦ sub_nonneg.mpr h.le
      have hint_eq0 : ∫ y in B_minus, (d y * b y - 1) ∂μ₁M = 0 :=
        le_antisymm hint_le (integral_nonneg_of_ae hdiff_nn)
      have hae_eq0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn
        (hdb_int_μ₁.sub (integrable_const _).integrableOn)).mp hint_eq0
      have hfalse : ∀ᵐ y ∂μ₁M.restrict B_minus, False := by
        filter_upwards [hdb_gt1_μ₁, hae_eq0] with y hlt heq
        change d y * b y - 1 = 0 at heq; linarith
      simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
    · push Not at hk_pos
      have hempty : B_minus = ∅ := by
        ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
        have hdiag_x : 1 ≤ u x * v x := hdiag x ⟨hx.1.1.1.1, hx.1.1.1.2⟩
        have hux_nn : 0 ≤ u x := ENNReal.toReal_nonneg
        have hvx_lt : v x < k := hx.2
        have hvx_neg : v x < 0 := lt_of_lt_of_le hvx_lt hk_pos
        nlinarith only [hdiag_x, hux_nn, hvx_neg]
      rw [hempty, measure_empty]
  -- Upgrade `μ₁M B_minus = 0` to `μ₁M B_raw = 0`
  have hμ₁B_raw : μ₁M B_raw = 0 := by
    let T_top : Set X := {y | ¬ m.rnDeriv μ₁M y < ⊤}
    have hT_top : μ₁M T_top = 0 := by simpa only [T_top, ae_iff] using Measure.rnDeriv_lt_top m μ₁M
    have hsub : B_raw ⊆ B_minus ∪ A₁ᶜ ∪ E_ELᶜ ∪ T_top ∪ (S_pos ∩ A₀ᶜ) := by
      intro y hy
      by_cases h1 : y ∈ A₁
      · by_cases h2 : y ∈ E_EL
        · by_cases h3 : m.rnDeriv μ₁M y < ⊤
          · have hyS : y ∈ S_pos := hpos_of_B y h2 hy h3
            by_cases h4 : y ∈ A₀
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨h4, h1⟩, h2⟩, hyS⟩, hy⟩)))
            · exact Or.inr ⟨hyS, h4⟩
          · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null
        (measure_union_null hμ₁B hA₁.conull) hE_EL_conull) hT_top) hμ₁_SA₀c)
  have hμ₁_ge : ∀ᵐ y ∂μ₁M, k ≤ v y := by
    rw [ae_iff]; convert hμ₁B_raw using 2; ext y; simp [B_raw]
  refine ⟨hμ₁_ge, ?_⟩
  have hr_inv : ∀ᵐ x ∂m, d x = (measureDensity μ₁.toHKMeasure m x)⁻¹ := by
    filter_upwards [Measure.inv_rnDeriv' hm_ac1] with x hx
    exact (congrArg ENNReal.toReal hx).symm.trans (ENNReal.toReal_inv _)
  filter_upwards [hm_ac1.ae_le hμ₁_ge, hm_ac1.ae_le hEL_μ₁, hr_inv, hρ₁_pos] with y hge hEL hry hpy
  have hpow : d y ^ (1 - q) = measureDensity μ₁.toHKMeasure m y ^ (q - 1) := by
    rw [hry, Real.inv_rpow hpy.le, ← Real.rpow_neg hpy.le]; congr 1; ring
  change v y = 1 + 2 * τ' * (V y - q * d y ^ (1 - q) - Λ) at hEL
  rw [hpow] at hEL
  linarith

/-- `[on actual measures]` **Proposition 4.3(2a) (`E6.md` §4.4bis — one-step lower floor):**
on a compact metric space `X` with finite open-positive reference `[m.IsOpenPosMeasure]`,
`0 < q < 1`, continuous `V`, positivity shift `C0` (`∀ x, 0 < V x + C0`), sublevel bound `C`,
and `0 < τ ≤ π² / (32 D)`, if `μ₀` satisfies `0 < l ≤ ρ₀ ≤ M₀` `m`-a.e.
with chemical-potential lower bound `b₀ ≤ V x - q * ρ₀ x ^ (q - 1)` `m`-a.e. and `φ μ₀ ≤ C`,
then every exact `SHK` minimizing step `IsMMStep φ τ μ₀ μ₁` preserves the chemical-potential
floor with ZERO step-size loss:
1. `b₀ < V x` for every `x : X`;
2. `b₀ ≤ V y - q * ρ₁ y ^ (q - 1)` `m`-a.e.;
3. `(q / (V y - b₀)) ^ (1 / (1 - q)) ≤ ρ₁ y` `m`-a.e. -/
theorem confinedNegPowerEnergy_compact_shk_step_lowerFloor
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q C0 C τ l M₀ b₀ : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    {μ₀ μ₁ : SHKMeasure X}
    (hl : 0 < l)
    (hρ₀_band : ∀ᵐ x ∂m,
      l ≤ measureDensity μ₀.toHKMeasure m x ∧ measureDensity μ₀.toHKMeasure m x ≤ M₀)
    (hb₀ : ∀ᵐ x ∂m, b₀ ≤ V x - q * measureDensity μ₀.toHKMeasure m x ^ (q - 1))
    (hφ0 : confinedNegPowerEnergy m q V μ₀.toHKMeasure ≤ (C : EReal))
    (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ Real.pi ^ 2 / (32 * max (C - (-C0 - (1 - q) * (2 * q) ^ (q / (1 - q)) *
        ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m)) 1))
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ μ₀ μ₁) :
    (∀ x : X, b₀ < V x) ∧
    (∀ᵐ y ∂m, b₀ ≤ V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1)) ∧
    (∀ᵐ y ∂m, (q / (V y - b₀)) ^ (1 / (1 - q)) ≤ measureDensity μ₁.toHKMeasure m y) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hne_X : (univ : Set X).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : μ₀.toProbabilityMeasure.toMeasure univ = 1 := measure_univ
    rw [h, measure_empty] at h1
    exact zero_ne_one h1
  have hm_univ_ne : m univ ≠ 0 := isOpen_univ.measure_ne_zero m hne_X
  have hM₀_pos : 0 < M₀ := by
    have hae : ∃ z : X, l ≤ measureDensity μ₀.toHKMeasure m z ∧ measureDensity μ₀.toHKMeasure m z ≤ M₀ := by
      by_contra h; push Not at h
      have hsub : (univ : Set X) ⊆
          {z | ¬ (l ≤ measureDensity μ₀.toHKMeasure m z ∧ measureDensity μ₀.toHKMeasure m z ≤ M₀)} :=
        fun z _ hz ↦ (not_le_of_gt (h z hz.1)) hz.2
      exact hm_univ_ne (measure_mono_null hsub (by simpa only [ae_iff] using hρ₀_band))
    obtain ⟨z, hz1, hz2⟩ := hae; linarith
  have hb₀_lt_V : ∀ x : X, b₀ < V x := by
    intro x
    have hle : b₀ ≤ V x - q * M₀ ^ (q - 1) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let U : Set X := V ⁻¹' Iio (V x + ε)
      have hmU : m U ≠ 0 := (isOpen_Iio.preimage hV).measure_ne_zero m ⟨x, by simp [hε]⟩
      have hex : ∃ z ∈ U, (l ≤ measureDensity μ₀.toHKMeasure m z ∧ measureDensity μ₀.toHKMeasure m z ≤ M₀) ∧
          b₀ ≤ V z - q * measureDensity μ₀.toHKMeasure m z ^ (q - 1) := by
        by_contra h; push Not at h
        have hbad : m {z | ¬ ((l ≤ measureDensity μ₀.toHKMeasure m z ∧
            measureDensity μ₀.toHKMeasure m z ≤ M₀) ∧
            b₀ ≤ V z - q * measureDensity μ₀.toHKMeasure m z ^ (q - 1))} = 0 := by
          simpa only [ae_iff] using hρ₀_band.and hb₀
        have hsub : U ⊆ {z | ¬ ((l ≤ measureDensity μ₀.toHKMeasure m z ∧
            measureDensity μ₀.toHKMeasure m z ≤ M₀) ∧
            b₀ ≤ V z - q * measureDensity μ₀.toHKMeasure m z ^ (q - 1))} :=
          fun z hz hgood ↦ (not_le_of_gt (h z hz hgood.1)) hgood.2
        exact hmU (measure_mono_null hsub hbad)
      obtain ⟨z, hzU, ⟨hzl, hzM⟩, hzb⟩ := hex
      have hρz_pos : 0 < measureDensity μ₀.toHKMeasure m z := lt_of_lt_of_le hl hzl
      have hpow : M₀ ^ (q - 1) ≤ measureDensity μ₀.toHKMeasure m z ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hρz_pos hzM (by linarith)
      have hVz : V z < V x + ε := hzU
      nlinarith
    have hqM : 0 < q * M₀ ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos hM₀_pos _)
    linarith
  have hfloor : ∀ᵐ y ∂m, b₀ ≤ V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) := by
    by_cases hθ0 : dist μ₀ μ₁ = 0
    · have hEq : μ₁ = μ₀ := (dist_eq_zero.mp hθ0).symm
      simpa only [hEq] using hb₀
    · have hθ_pos : 0 < dist μ₀ μ₁ := lt_of_le_of_ne dist_nonneg (Ne.symm hθ0)
      obtain ⟨hθ_le, _, hρ₁_pos, _, _, _, _, _, hEL_all⟩ :=
        confinedNegPowerEnergy_compact_shk_step_eulerLagrange m hq0 hq1 hV hW_pos hφ0 hτ_pos hτ_le hstep
      obtain ⟨γ, hγ_eq, hγ_min_all⟩ := exists_ordinaryPlan_minimizes
        μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure
      have hγ_min : ∀ η : OrdinaryPlan μ₀.toProbabilityMeasure.toFiniteMeasure
          μ₁.toProbabilityMeasure.toFiniteMeasure,
          objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure γ.1 ≤
            objective μ₀.toProbabilityMeasure.toFiniteMeasure μ₁.toProbabilityMeasure.toFiniteMeasure η.1 :=
        fun η ↦ hγ_min_all η.1
      obtain ⟨_, hEL_μ₁, _⟩ := hEL_all γ hγ_eq
      let θ₁ : ℝ := dist μ₀ μ₁
      let τ' : ℝ := τ * shkSinc θ₁
      let Φ : X → ℝ := fun y ↦
        V y - q * (m.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal ^ (1 - q)
      let Λ₁ : ℝ := (∫ y, Φ y ∂μ₁.toProbabilityMeasure.toMeasure) + (1 - Real.cos θ₁) / (2 * τ')
      have hsinc_pos : 0 < shkSinc θ₁ := shkSinc_pos dist_nonneg (hθ_le.trans (by linarith [Real.pi_pos]))
      have hτ'_pos : 0 < τ' := mul_pos hτ_pos hsinc_pos
      let k₀ : ℝ := min 1 (1 + 2 * τ' * (b₀ - Λ₁))
      have hρ₀_pos : ∀ᵐ x ∂m, 0 < measureDensity μ₀.toHKMeasure m x :=
        hρ₀_band.mono fun _ h ↦ lt_of_lt_of_le hl h.1
      have hlow := shk_lower_level_null_of_eulerLagrange m hq0 hq1 hV.measurable hτ'_pos
        hρ₀_pos hρ₁_pos γ hγ_min hEL_μ₁ (min_le_right _ _) hb₀_lt_V
        (measureDensity_measurable μ₀.toHKMeasure m)
        (by
          filter_upwards [hρ₀_pos, hρ₁_pos, hb₀] with x h0 h1 hb0x hlt
          have hpow : measureDensity μ₀.toHKMeasure m x ^ (q - 1) <
              measureDensity μ₁.toHKMeasure m x ^ (q - 1) := by nlinarith
          by_contra hle; push Not at hle
          have hge := Real.rpow_le_rpow_of_nonpos h0 hle (sub_nonpos.mpr hq1.le)
          linarith)
        (fun hk_pos ↦ hρ₀_pos.mono fun x h0 ↦ by
          have hk1 : k₀ ≤ 1 := min_le_left _ _
          have hsq : k₀ ^ 2 ≤ 1 := pow_le_one₀ hk_pos.le hk1
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq h0.le)
      have hlow1 : ∀ᵐ y ∂μ₁.toProbabilityMeasure.toMeasure,
          k₀ ≤ (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal := hlow.1
      have hlow2 : ∀ᵐ y ∂m,
          k₀ ≤ 1 + 2 * τ' * (V y - q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) - Λ₁) := hlow.2
      have hb₀_le_Λ : b₀ ≤ Λ₁ := by
        by_contra hlt; push Not at hlt
        have hk1 : k₀ = 1 := min_eq_left (by nlinarith only [hτ'_pos, hlt])
        have hv1 : ∀ᵐ y ∂μ₁.toProbabilityMeasure.toMeasure,
            1 ≤ (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal := by
          simpa only [hk1] using hlow1
        have hv_int : Integrable (fun y ↦
            (γ.1.toMeasure.snd.rnDeriv μ₁.toProbabilityMeasure.toMeasure y).toReal)
            μ₁.toProbabilityMeasure.toMeasure :=
          integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
            (Measure.lintegral_rnDeriv_lt_top _ _).ne
        have hint : 1 ≤ γ.1.toMeasure.snd.real univ := by
          have h1 : (1 : ℝ) = ∫ _ : X, (1 : ℝ) ∂μ₁.toProbabilityMeasure.toMeasure := by simp
          rw [h1, ← Measure.integral_toReal_rnDeriv γ.2.2]
          exact integral_mono_ae (integrable_const _) hv_int hv1
        have hγ_mass : γ.1.toMeasure.snd.real univ = Real.cos θ₁ := by
          have hm := hkDistance_sq_add_twice_mass_of_minimizes γ hγ_min
          have hhk := hkDistance_sq_eq_two_sub_two_cos μ₀ μ₁
          have h1 : (μ₀.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
            change (μ₀.toProbabilityMeasure : Measure X).real univ = 1; simp
          have h2 : (μ₁.toProbabilityMeasure.toFiniteMeasure : Measure X).real univ = 1 := by
            change (μ₁.toProbabilityMeasure : Measure X).real univ = 1; simp
          have hsnd : γ.1.toMeasure.snd.real univ = γ.1.toMeasure.real univ := by
            simp [measureReal_def, Measure.snd_univ]
          rw [h1, h2] at hm
          change hkDistance μ₀.toHKMeasure μ₁.toHKMeasure ^ 2 + 2 * γ.1.toMeasure.real univ = 1 + 1 at hm
          linarith
        have hcos_lt : Real.cos θ₁ < 1 := by
          have hcos0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
            (hθ_le.trans (by linarith [Real.pi_pos])) hθ_pos
          rwa [Real.cos_zero] at hcos0
        linarith
      have hk_eq : k₀ = 1 + 2 * τ' * (b₀ - Λ₁) := min_eq_right (by nlinarith only [hτ'_pos, hb₀_le_Λ])
      filter_upwards [hlow2] with y hy
      rw [hk_eq] at hy
      nlinarith only [hτ'_pos, hy]
  have hρ₁_pos : ∀ᵐ y ∂m, 0 < measureDensity μ₁.toHKMeasure m y :=
    confinedNegPowerEnergy_compact_shk_step_density_pos m hq0 hq1 hV hτ_pos hstep
  refine ⟨hb₀_lt_V, hfloor, ?_⟩
  filter_upwards [hfloor, hρ₁_pos] with y hy hpos
  have hVb_pos : 0 < V y - b₀ := sub_pos.mpr (hb₀_lt_V y)
  have h1 : q * measureDensity μ₁.toHKMeasure m y ^ (q - 1) ≤ V y - b₀ := by linarith
  have hinv : measureDensity μ₁.toHKMeasure m y ^ (q - 1) =
      (measureDensity μ₁.toHKMeasure m y ^ (1 - q))⁻¹ := by
    rw [← Real.rpow_neg hpos.le]; congr 1; ring
  rw [hinv] at h1
  have hpow_pos : 0 < measureDensity μ₁.toHKMeasure m y ^ (1 - q) := Real.rpow_pos_of_pos hpos _
  have h2 : q / (V y - b₀) ≤ measureDensity μ₁.toHKMeasure m y ^ (1 - q) := by
    rw [div_le_iff₀ hVb_pos]
    have := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at this; linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / (1 - q))
  rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel h1q_pos.ne', Real.rpow_one] at h3

/-- `[on actual measures]` **Proposition 4.3(3b) (`E6.md` §4.4bis — discrete instant creation `(4.7d)`):**
on any compact metric space `X` with finite Borel reference `m`, `0 < q < 1`, continuous `V`,
positivity shift `C0` (`∀ x, 0 < V x + C0`), and ANY global shift `A ≥ C0 + K0`, every exact
`SHK` minimizing-movement scheme started from a positive bounded probability density
`ν₀ ∈ recoveryDensityClass m j₀` satisfies the discrete instant-creation floor `(4.7d)` for all
sufficiently small `τ` and all `n ≥ 1`. Directly discharges `hdisc` in canonical
`confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete` and `hdisc_all` in
`confinedNegPowerEnergy_global_shk_flow_of_ball_horizons`. -/
theorem confinedNegPowerEnergy_compact_shk_discrete_instantCreation
    (m : Measure X) [IsFiniteMeasure m] {q C0 A : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hA_ge : C0 + (1 - q) * (2 * q) ^ (q / (1 - q)) *
        ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m ≤ A)
    (j₀ : ℕ) (ν₀ : SHKMeasure X) (hν₀ : recoveryDensityClass m j₀ ν₀.toHKMeasure) :
    ∃ (τ_ic D_ic : ℝ), 0 < τ_ic ∧ 0 ≤ D_ic ∧ D_ic * τ_ic / 3 < 1 ∧
      ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_ic →
        ∀ {U : ℕ → SHKMeasure X}, U 0 = ν₀ →
          IsMMScheme (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) τ U →
          ∀ n : ℕ, 1 ≤ n →
            ∀ᵐ x ∂m,
              (q / (V x + A + 1 / (2 * (τ * (1 - D_ic * τ / 3)) * instantCreationSeq q n))) ^
                  (1 / (1 - q)) ≤
                measureDensity (U n).toHKMeasure m x := by
  let φ : SHKMeasure X → EReal := fun z ↦ confinedNegPowerEnergy m q V z.toHKMeasure
  have hbot : NeverBot φ := fun z ↦ confinedNegPowerEnergy_ne_bot m q V z.toHKMeasure
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
  have hK0_nn : 0 ≤ K0 := by
    dsimp only [K0]
    exact mul_nonneg (mul_nonneg h1q_pos.le (Real.rpow_nonneg (by positivity) _))
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  have hVA_pos : ∀ x : X, 0 < V x + A := fun x ↦ by linarith [hW_pos x, hA_ge, hK0_nn]
  have hdom0 := (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m hq0 hq1 hV
    ν₀.toHKMeasure).2.2.1
  let C : ℝ := (φ ν₀).toReal
  have hφ0_eq : φ ν₀ = (C : EReal) := (coe_toReal_of_mem_dom hbot hdom0).symm
  let D_ic : ℝ := max (C - (-C0 - K0)) 1
  have hD_ge1 : 1 ≤ D_ic := le_max_right _ _
  have hD_pos : 0 < D_ic := lt_of_lt_of_le zero_lt_one hD_ge1
  let τ_ic : ℝ := min (Real.pi ^ 2 / (32 * D_ic)) (1 / D_ic)
  have hτ_ic_pos : 0 < τ_ic := lt_min (by positivity) (by positivity)
  have hDτ_lt : D_ic * τ_ic / 3 < 1 := by
    have h1 : τ_ic ≤ 1 / D_ic := min_le_right _ _
    have h2 : D_ic * τ_ic ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hD_pos.le
      rwa [mul_one_div_cancel hD_pos.ne'] at this
    linarith
  refine ⟨τ_ic, D_ic, hτ_ic_pos, hD_pos.le, hDτ_lt, fun {τ} hτ hτ_le {U} hU0 hsch ↦ ?_⟩
  have hτ_euler : τ ≤ Real.pi ^ 2 / (32 * D_ic) := hτ_le.trans (min_le_left _ _)
  have hτ_tilde_factor : 0 < 1 - D_ic * τ / 3 := by
    have : D_ic * τ / 3 ≤ D_ic * τ_ic / 3 := by nlinarith
    linarith
  let τ_tilde : ℝ := τ * (1 - D_ic * τ / 3)
  have hτt_pos : 0 < τ_tilde := mul_pos hτ hτ_tilde_factor
  have hE_le : ∀ n : ℕ, φ (U n) ≤ (C : EReal) := by
    intro n; induction n with
    | zero => rw [hU0, hφ0_eq]
    | succ n ih => exact ((hsch.step n).energy_le hτ).trans ih
  have hρ_pos : ∀ n : ℕ, ∀ᵐ x ∂m, 0 < measureDensity (U n).toHKMeasure m x := by
    intro n; cases n with
    | zero => rw [hU0]; exact hν₀.2.mono fun _ hx ↦ lt_of_lt_of_le (by positivity) hx.1
    | succ n => exact confinedNegPowerEnergy_compact_shk_step_density_pos m hq0 hq1 hV hτ (hsch.step n)
  obtain ⟨hu1, hustep, _, _, _⟩ := instantCreationSeq_spec hq1
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _
    obtain ⟨_, hθ_sq, hρ₁_pos, _, _, hΛ_ge, _, _, hEL_all⟩ :=
      confinedNegPowerEnergy_compact_shk_step_eulerLagrange m hq0 hq1 hV hW_pos
        (hE_le n) hτ hτ_euler (hsch.step n)
    obtain ⟨γ, hγ_eq, hγ_min_all⟩ := exists_ordinaryPlan_minimizes
      (U n).toProbabilityMeasure.toFiniteMeasure (U (n + 1)).toProbabilityMeasure.toFiniteMeasure
    have hγ_min : ∀ η : OrdinaryPlan (U n).toProbabilityMeasure.toFiniteMeasure
        (U (n + 1)).toProbabilityMeasure.toFiniteMeasure,
        objective (U n).toProbabilityMeasure.toFiniteMeasure
          (U (n + 1)).toProbabilityMeasure.toFiniteMeasure γ.1 ≤
        objective (U n).toProbabilityMeasure.toFiniteMeasure
          (U (n + 1)).toProbabilityMeasure.toFiniteMeasure η.1 :=
      fun η ↦ hγ_min_all η.1
    obtain ⟨_, hEL_μ₁, _⟩ := hEL_all γ hγ_eq
    let θ : ℝ := dist (U n) (U (n + 1))
    let τ' : ℝ := τ * shkSinc θ
    let Φ : X → ℝ := fun y ↦
      V y - q * (m.rnDeriv (U (n + 1)).toProbabilityMeasure.toMeasure y).toReal ^ (1 - q)
    let Λ₁ : ℝ := (∫ y, Φ y ∂(U (n + 1)).toProbabilityMeasure.toMeasure) + (1 - Real.cos θ) / (2 * τ')
    have hsinc_ge : 1 - D_ic * τ / 3 ≤ shkSinc θ := by
      have h1 := one_sub_sq_div_six_le_shkSinc (dist_nonneg (x := U n) (y := U (n + 1)))
      linarith
    have hτ'_ge : τ_tilde ≤ τ' := mul_le_mul_of_nonneg_left hsinc_ge hτ.le
    have hτ'_pos : 0 < τ' := lt_of_lt_of_le hτt_pos hτ'_ge
    have hΛ_ge_negA : -A ≤ Λ₁ := by linarith
    let un1 : ℝ := instantCreationSeq q (n + 1)
    have hun1_ge1 : 1 ≤ un1 := by
      cases n with
      | zero => simp [un1, hu1]
      | succ m' => exact (hustep (m' + 1) (Nat.succ_pos _)).1.le
    have hun1_pos : 0 < un1 := lt_of_lt_of_le zero_lt_one hun1_ge1
    let y_n1 : ℝ := 1 / (2 * τ_tilde * un1)
    have hyn1_pos : 0 < y_n1 := by dsimp only [y_n1]; positivity
    let K : ℝ := -A - y_n1
    let k : ℝ := 1 + 2 * τ' * (K - Λ₁)
    have hKV : ∀ x : X, K < V x := fun x ↦ by dsimp only [K]; linarith [hVA_pos x]
    let b : X → ℝ := fun x ↦ (q / (V x + A + y_n1)) ^ (1 / (1 - q))
    have hb_meas : Measurable b :=
      (measurable_const.div ((hV.measurable.add measurable_const).add measurable_const)).pow_const _
    have hb_strict : ∀ᵐ x ∂m,
        V x - q * measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) < K →
          measureDensity (U (n + 1)).toHKMeasure m x < b x := by
      filter_upwards [hρ₁_pos] with x hpos hlt
      have hden_pos : 0 < V x + A + y_n1 := by linarith [hVA_pos x]
      have h1 : V x + A + y_n1 < q * measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) := by
        dsimp only [K] at hlt; linarith
      have hinv : measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) =
          (measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q))⁻¹ := by
        rw [← Real.rpow_neg hpos.le]; congr 1; ring
      rw [hinv] at h1
      have hpow_pos : 0 < measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q) :=
        Real.rpow_pos_of_pos hpos _
      have h2 : measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q) < q / (V x + A + y_n1) := by
        rw [lt_div_iff₀ hden_pos]
        have := mul_lt_mul_of_pos_right h1 hpow_pos
        rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at this; linarith
      have h3 := Real.rpow_lt_rpow hpow_pos.le h2 (by positivity : 0 < 1 / (1 - q))
      rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel h1q_pos.ne', Real.rpow_one] at h3
    have hk_le_1sub : k ≤ 1 - 1 / un1 := by
      have h1 : K - Λ₁ ≤ -y_n1 := by dsimp only [K]; linarith
      have h2 : 2 * τ' * (K - Λ₁) ≤ -(2 * τ' * y_n1) := by nlinarith
      have h3 : 2 * τ_tilde * y_n1 ≤ 2 * τ' * y_n1 := by nlinarith
      have h4 : 2 * τ_tilde * y_n1 = 1 / un1 := by
        dsimp only [y_n1]; field_simp [hτt_pos.ne', hun1_pos.ne']
      linarith
    have hb_prev : 0 < k → ∀ᵐ x ∂m, k ^ 2 * b x ≤ measureDensity (U n).toHKMeasure m x := by
      intro hk_pos
      cases n with
      | zero =>
        have h1 : un1 = 1 := hu1
        rw [h1, div_one, sub_self] at hk_le_1sub
        linarith
      | succ m' =>
        obtain ⟨hun_gt1, hrec, _⟩ := hustep (m' + 1) (Nat.succ_pos _)
        let un : ℝ := instantCreationSeq q (m' + 1)
        have hun_pos : 0 < un := by
          have h0 : 0 < 1 - 1 / un1 := by
            have : 1 / un1 < 1 := (div_lt_one (lt_trans zero_lt_one hun_gt1)).mpr hun_gt1
            linarith
          have hpow : 0 < (1 - 1 / un1) ^ (2 * (1 - q)) := Real.rpow_pos_of_pos h0 _
          have hprod : un1 * (1 - 1 / un1) ^ (2 * (1 - q)) = un := hrec
          nlinarith
        let y_n : ℝ := 1 / (2 * τ_tilde * un)
        filter_upwards [ih (Nat.succ_pos _)] with x hx
        have hVA_x : 0 < V x + A := hVA_pos x
        have hden_prev : 0 < V x + A + y_n := by dsimp only [y_n]; positivity
        have hden_cur : 0 < V x + A + y_n1 := by positivity
        have h1u_nn : 0 ≤ 1 - 1 / un1 := by
          have : 1 / un1 ≤ 1 := (div_le_one hun1_pos).mpr hun1_ge1
          linarith
        have hrec_y : (1 - 1 / un1) ^ (2 * (1 - q)) * y_n = y_n1 := by
          have hrec' : un1 * (1 - 1 / un1) ^ (2 * (1 - q)) = un := hrec
          dsimp only [y_n, y_n1]
          rw [← hrec']
          have hpow_ne : (1 - 1 / un1) ^ (2 * (1 - q)) ≠ 0 :=
            (Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hun1_pos).mpr hun_gt1)) _).ne'
          have hden : 2 * τ_tilde * (un1 * (1 - 1 / un1) ^ (2 * (1 - q))) =
              (2 * τ_tilde * un1) * (1 - 1 / un1) ^ (2 * (1 - q)) := by ring
          rw [hden, mul_one_div, div_mul_eq_div_div_swap, div_self hpow_ne]
        have hk_pow : k ^ (2 * (1 - q)) ≤ (1 - 1 / un1) ^ (2 * (1 - q)) :=
          Real.rpow_le_rpow hk_pos.le hk_le_1sub (by positivity)
        have h1u_le1 : (1 - 1 / un1) ^ (2 * (1 - q)) ≤ 1 :=
          Real.rpow_le_one h1u_nn (sub_le_self 1 (by positivity)) (by positivity)
        have hden_ineq : k ^ (2 * (1 - q)) * (V x + A + y_n) ≤ V x + A + y_n1 := by
          calc k ^ (2 * (1 - q)) * (V x + A + y_n)
              ≤ (1 - 1 / un1) ^ (2 * (1 - q)) * (V x + A + y_n) :=
                mul_le_mul_of_nonneg_right hk_pow hden_prev.le
            _ = (1 - 1 / un1) ^ (2 * (1 - q)) * (V x + A) +
                (1 - 1 / un1) ^ (2 * (1 - q)) * y_n := by ring
            _ ≤ 1 * (V x + A) + y_n1 := by
                rw [hrec_y]; linarith only [mul_le_mul_of_nonneg_right h1u_le1 hVA_x.le]
            _ = V x + A + y_n1 := by ring
        have hfrac : k ^ (2 * (1 - q)) * (q / (V x + A + y_n1)) ≤ q / (V x + A + y_n) := by
          rw [mul_div_assoc', div_le_div_iff₀ hden_cur hden_prev]
          have hq_mul := mul_le_mul_of_nonneg_left hden_ineq hq0.le
          linarith only [hq_mul]
        have hrpow := Real.rpow_le_rpow (by positivity) hfrac (by positivity : 0 ≤ 1 / (1 - q))
        rw [Real.mul_rpow (Real.rpow_nonneg hk_pos.le _) (by positivity),
          ← Real.rpow_mul hk_pos.le,
          show 2 * (1 - q) * (1 / (1 - q)) = (2 : ℝ) by field_simp [h1q_pos.ne'],
          Real.rpow_two] at hrpow
        exact hrpow.trans hx
    have hlow := shk_lower_level_null_of_eulerLagrange m hq0 hq1 hV.measurable hτ'_pos
      (hρ_pos n) hρ₁_pos γ hγ_min hEL_μ₁ le_rfl hKV hb_meas hb_strict hb_prev
    have hlow2 : ∀ᵐ x ∂m,
        k ≤ 1 + 2 * τ' * (V x - q * measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) - Λ₁) := hlow.2
    filter_upwards [hlow2, hρ₁_pos] with x hx hpos
    have hK_le : K ≤ V x - q * measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) := by
      dsimp only [k] at hx; nlinarith only [hτ'_pos, hx]
    have hden_pos : 0 < V x + A + y_n1 := by linarith [hVA_pos x]
    have h1 : q * measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) ≤ V x + A + y_n1 := by
      dsimp only [K] at hK_le; linarith
    have hinv : measureDensity (U (n + 1)).toHKMeasure m x ^ (q - 1) =
        (measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q))⁻¹ := by
      rw [← Real.rpow_neg hpos.le]; congr 1; ring
    rw [hinv] at h1
    have hpow_pos : 0 < measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q) :=
      Real.rpow_pos_of_pos hpos _
    have h2 : q / (V x + A + y_n1) ≤ measureDensity (U (n + 1)).toHKMeasure m x ^ (1 - q) := by
      rw [div_le_iff₀ hden_pos]
      have := mul_le_mul_of_nonneg_right h1 hpow_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at this; linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / (1 - q))
    rwa [← Real.rpow_mul hpos.le, mul_one_div_cancel h1q_pos.ne', Real.rpow_one] at h3

/-- `[on actual measures]` **Continuous universal instant-creation floor `(4.10)` on compact `X`
for any sublevel `SHK` semigroup (discharging `hdisc` of
`confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete`):**
on a compact metric space `X` with `[GeodesicSpace (SHKMeasure X)]` and finite open-positive
reference `[m.IsOpenPosMeasure]`, given `0 < q < 1`, continuous `V`, positivity shift `C0`
(`∀ x, 0 < V x + C0`), any shift `A ≥ C0 + K0`, a sublevel convexity pair `hSL`, and a sublevel
semigroup `S` with contraction `hcontr`, EVERY datum `ν₀ : SHKMeasure X` and EVERY `t > 0`
satisfies the universal positive-time density floor `(4.10)`:
`∀ᵐ x ∂m, (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤ measureDensity (S t ν₀).toHKMeasure m x`. -/
theorem confinedNegPowerEnergy_compact_shk_instantCreation [GeodesicSpace (SHKMeasure X)]
    (m : Measure X) [IsFiniteMeasure m] [m.IsOpenPosMeasure]
    {q C0 A : ℝ} {V : X → ℝ} {κ g : ℝ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x : X, 0 < V x + C0)
    (hA_ge : C0 + (1 - q) * (2 * q) ^ (q / (1 - q)) *
        ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m ≤ A)
    (hSL : Sec8.SL (fun ν : SHKMeasure X ↦ confinedNegPowerEnergy m q V ν.toHKMeasure) κ g)
    {S : ℝ → SHKMeasure X → SHKMeasure X}
    (hS : ∀ ν : SHKMeasure X, S 0 ν = ν ∧
      IsSublevelSolution (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) κ
        (fun t ↦ S t ν))
    (hsemi : ∀ ν : SHKMeasure X, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν))
    (hcontr : ∀ c : ℝ, ∀ ν₀ ∈ sublevel (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) c,
      ∀ ν₁ ∈ sublevel (fun z : SHKMeasure X ↦ confinedNegPowerEnergy m q V z.toHKMeasure) c,
      ∀ t : ℝ, 0 ≤ t → dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) :
    ∀ (ν₀ : SHKMeasure X) {t : ℝ}, 0 < t →
      ∀ᵐ x ∂m,
        (q / (V x + A + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
          measureDensity (S t ν₀).toHKMeasure m x := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hK0_nn : 0 ≤ (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m :=
    mul_nonneg (mul_nonneg h1q_pos.le (Real.rpow_nonneg (by positivity) _))
      (integral_nonneg fun x ↦ Real.rpow_nonneg (hW_pos x).le _)
  have hVA_pos : ∀ x : X, 0 < V x + A := fun x ↦ by linarith [hW_pos x, hA_ge, hK0_nn]
  exact confinedNegPowerEnergy_compact_shk_instantCreation_of_discrete m hq0 hq1 hV hVA_pos
    hSL hS hsemi hcontr
    (fun j₀ ν₀ hν₀ ↦ confinedNegPowerEnergy_compact_shk_discrete_instantCreation m hq0 hq1 hV
      hW_pos hA_ge j₀ ν₀ hν₀)

end CompactSHKStep

section GlobalInstantCreation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Under the density horizons on sufficiently large balls, the same global sublevel
semigroup and continuous extension constructed by exhaustion satisfy (4.10) for every
initial probability. The single ambient Young constant bounds every ball constant.
Canonical assembly by codex. -/
theorem confinedNegPowerEnergy_global_shk_instantCreation_of_ball_horizons
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hD : ∀ R : ℝ, Rmin ≤ R → 0 < R →
      let B : Set E := Metric.closedBall (0 : E) R
      letI := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
      letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
      let m_B : Measure B := m.comap (Subtype.val : B → E)
      let φ_B : SHKMeasure B → EReal := fun ν ↦
        confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
      SHKDensityHorizon φ_B m_B) :
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ := confinedSHKLam lam C0 K0
    ∃ S F : ℝ → SHKMeasure E → SHKMeasure E,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t ↦ S t ν)) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
      (∀ t ≥ 0, Continuous (F t)) ∧
      ∀ ν : SHKMeasure E, ∀ t > 0,
        IsSublevelSolution φ κ (fun h ↦ F (t + h) ν) ∧
          ∀ᵐ x ∂m, (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
            measureDensity (F t ν).toHKMeasure m x := by
  intro φ K0 κ
  obtain ⟨_, S, F, hS, _, hsemi, _, _, _, _, _, hExt, hCont, hFloor⟩ :=
    confinedNegPowerEnergy_global_shk_flow_of_ball_horizons m hr hV hH ha₀ hp hgrow hW_pos hD
  refine ⟨S, F, hS, hsemi, hExt, fun t ht ↦ (hCont t ht).1, hFloor ?_⟩
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  have hV_cont : Continuous V := hV.continuous
  have hconf : Tendsto V (cocompact E) atTop := tendsto_cocompact_of_power_growth ha₀ hp_pos hgrow
  have hW_conf : Tendsto (fun x : E ↦ V x + C0) (cocompact E) atTop :=
    hconf.atTop_add tendsto_const_nhds
  obtain ⟨c_min, hcmin_pos, hW_lo⟩ :=
    exists_pos_lower_bound_of_tendsto_atTop (hV_cont.add continuous_const) hW_pos hW_conf
  have hW_int : Integrable (fun x : E ↦ (V x + C0) ^ (-(q / (1 - q)))) m :=
    integrable_power_weight_of_growth (B₀ := B₀ - C0) m hq0 hq1 hcmin_pos ha₀ hp
      (hV_cont.add continuous_const).aestronglyMeasurable (fun x ↦ hW_lo x)
      (fun x ↦ by linarith [hgrow x])
  intro R _ B
  let _ := (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet m
  let mB : Measure B := m.comap Subtype.val
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let _ : IsFiniteMeasure mB := finiteMeasure_comap_compact m (isCompact_closedBall (0 : E) R)
  have hK := confinedWeight_subdomain_bound (B := B) m Metric.isClosed_closedBall.measurableSet
    hq0 hq1 hW_pos hW_int
  exact confinedNegPowerEnergy_compact_shk_discrete_instantCreation (C0 := C0) (A := C0 + K0)
    mB hq0 hq1 (hV.continuous.comp continuous_subtype_val) (fun x ↦ hW_pos x.1)
    (add_le_add_right hK C0)

end GlobalInstantCreation

section OutwardClosedBallSHK

open EVIPaper.LogEntropyTransport
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[on actual measures]` **Unconditional `SHKDensityHorizon` on `B := Metric.closedBall x₀ R` (`0 < R`)**
for every `C²` potential `V` on `U ⊇ B` with outward boundary normal on `Metric.sphere x₀ R`,
combining `confinedNegPowerEnergy_closedBall_shifted_upperCap` with canonical `4fb`
`confinedNegPowerEnergy_compact_shk_step_eulerLagrange` and
`confinedNegPowerEnergy_compact_shk_step_lowerFloor`. -/
theorem confinedNegPowerEnergy_closedBall_shk_densityHorizon
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q : ℝ} {V : E → ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hV : ContDiffOn ℝ 2 V U)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    SHKDensityHorizon φ_B m_B := by
  intro B
  let _ := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
  let _ := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ R)
  intro m_B φ_B
  have hB_comp : IsCompact B := isCompact_closedBall x₀ R
  have hm_B_fin : IsFiniteMeasure m_B := finiteMeasure_comap_compact m hB_comp
  have hint_B : (interior B).Nonempty :=
    ⟨x₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩
  have hm_B_open : m_B.IsOpenPosMeasure :=
    EVIPaper.isOpenPosMeasure_comap_convex m Metric.isClosed_closedBall.measurableSet
      (convex_closedBall x₀ R) hint_B
  have hV_B : Continuous (V ∘ (Subtype.val : B → E)) :=
    continuousOn_iff_continuous_domRestrict.mp (hV.continuousOn.mono hBU)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hbot : NeverBot φ_B := fun z ↦ confinedNegPowerEnergy_ne_bot m_B q _ z.toHKMeasure
  -- Global min/max of `V` on compact `B`
  obtain ⟨V_min, hVmin⟩ := isCompact_univ.bddBelow_image hV_B.continuousOn
  obtain ⟨V_max, hVmax⟩ := isCompact_univ.bddAbove_image hV_B.continuousOn
  have hV_lo : ∀ x : B, V_min ≤ V x.1 := fun x ↦ hVmin ⟨x, mem_univ x, rfl⟩
  have hV_hi : ∀ x : B, V x.1 ≤ V_max := fun x ↦ hVmax ⟨x, mem_univ x, rfl⟩
  let C0 : ℝ := 1 - V_min
  have hW_pos : ∀ x : B, 0 < V x.1 + C0 := fun x ↦ by dsimp only [C0]; linarith [hV_lo x]
  let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x : B, (V x.1 + C0) ^ (-(q / (1 - q))) ∂m_B
  intro j₀ ν₀ hν₀ T hT
  have hdom0 : ν₀ ∈ dom φ_B :=
    (confinedNegPowerEnergy_compact_eq_relaxed_add_potential m_B hq0 hq1 hV_B ν₀.toHKMeasure).2.2.1
  let C : ℝ := (φ_B ν₀).toReal
  have hφ0_eq : φ_B ν₀ = (C : EReal) := (coe_toReal_of_mem_dom hbot hdom0).symm
  let D : ℝ := max (C - (-C0 - K0)) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L : ℝ := max |C0 + K0| |3 * D - C0|
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  let M₀ : ℝ := (j₀ : ℝ) + 2
  let a₀ : ℝ := 1 / M₀
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have ha₀_pos : 0 < a₀ := one_div_pos.mpr hM₀_pos
  -- Uniform chemical-potential floor `b₀` and resulting positive density floor `l_star`
  let b₀ : ℝ := V_min - q * a₀ ^ (q - 1)
  have hqa₀_pos : 0 < q * a₀ ^ (q - 1) := mul_pos hq0 (Real.rpow_pos_of_pos ha₀_pos _)
  have hVb₀_pos : ∀ x : B, 0 < V x.1 - b₀ := fun x ↦ by dsimp only [b₀]; linarith [hV_lo x]
  have hVmax_b₀ : 0 < V_max - b₀ := by
    have hx₀ : (⟨x₀, Metric.mem_closedBall_self hR.le⟩ : B) ∈ (univ : Set B) := mem_univ _
    linarith [hV_lo ⟨x₀, Metric.mem_closedBall_self hR.le⟩, hV_hi ⟨x₀, Metric.mem_closedBall_self hR.le⟩,
      hVb₀_pos ⟨x₀, Metric.mem_closedBall_self hR.le⟩]
  let l_star : ℝ := (q / (V_max - b₀)) ^ (1 / (1 - q))
  have hl_pos : 0 < l_star := Real.rpow_pos_of_pos (div_pos hq0 hVmax_b₀) _
  have hl_le_prof : ∀ x : B, l_star ≤ (q / (V x.1 - b₀)) ^ (1 / (1 - q)) := fun x ↦
    Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hq0.le (hVb₀_pos x) (by linarith [hV_hi x])) (by positivity)
  have hl_le_a₀ : l_star ≤ a₀ := by
    have hle : q / (V_max - b₀) ≤ a₀ ^ (1 - q) := by
      have h1 : q * a₀ ^ (q - 1) ≤ V_max - b₀ := by
        have hx₀ : V_min ≤ V_max :=
          (hV_lo ⟨x₀, Metric.mem_closedBall_self hR.le⟩).trans (hV_hi ⟨x₀, Metric.mem_closedBall_self hR.le⟩)
        dsimp only [b₀]; linarith
      rw [div_le_iff₀ hVmax_b₀]
      have hinv : a₀ ^ (q - 1) * a₀ ^ (1 - q) = 1 := by
        rw [← Real.rpow_add ha₀_pos, show (q - 1) + (1 - q) = 0 by ring, Real.rpow_zero]
      have hm := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ha₀_pos.le (1 - q))
      rw [mul_assoc, hinv, mul_one] at hm
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (1 - q))
    rwa [← Real.rpow_mul ha₀_pos.le, mul_one_div_cancel h1q_pos.ne', Real.rpow_one] at hpow
  -- Invoke the shared shifted upper cap at `(M₀, L)`
  obtain ⟨C_star, τ_star, hCs_nn, hτs_pos, hCsτs, hcap⟩ :=
    confinedNegPowerEnergy_closedBall_shifted_upperCap m x₀ hR hU hBU hq0 hq1 hM₀_pos hL_nn hV hV_out
  let τd : ℝ := min 1 (min τ_star (min (Real.pi ^ 2 / (32 * D)) (1 / (2 * C_star + 1))))
  have hτd_pos : 0 < τd :=
    lt_min one_pos (lt_min hτs_pos (lt_min (by positivity) (by positivity)))
  have hτd_cuts : τd ≤ 1 ∧ τd ≤ τ_star ∧ τd ≤ Real.pi ^ 2 / (32 * D) ∧
      τd ≤ 1 / (2 * C_star + 1) := by
    simpa only [τd, le_min_iff] using le_refl τd
  let F : ℝ := M₀ * Real.exp (2 * C_star * (T + 1))
  obtain ⟨j₁, hj₁⟩ := exists_nat_ge (max (1 / l_star) F)
  have hloJ : 1 / ((j₁ : ℝ) + 2) ≤ l_star := by
    have hb : 1 / l_star ≤ (j₁ : ℝ) + 2 := by linarith [(le_max_left (1 / l_star) F).trans hj₁]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_le_iff₀ hl_pos).mp hb])
  have hhiJ : F ≤ (j₁ : ℝ) + 2 := by linarith [(le_max_right (1 / l_star) F).trans hj₁]
  refine ⟨j₁, τd, hτd_pos, fun τ hτ hτle U hU0 n hn hsteps ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτle.trans hτd_cuts.1
  have hτs : τ ≤ τ_star := hτle.trans hτd_cuts.2.1
  have hτ_euler : τ ≤ Real.pi ^ 2 / (32 * D) := hτle.trans hτd_cuts.2.2.1
  have hCsτ : C_star * τ ≤ 1 / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C_star + 1)).mp (hτle.trans hτd_cuts.2.2.2)
    nlinarith
  let M : ℕ → ℝ := fun k ↦ M₀ * Real.exp (2 * C_star * ((k : ℝ) * τ))
  have hM_pos (k : ℕ) : 0 < M k := mul_pos hM₀_pos (Real.exp_pos _)
  have hM_ge (k : ℕ) : M₀ ≤ M k :=
    le_mul_of_one_le_right hM₀_pos.le (Real.one_le_exp (by positivity))
  -- Joint induction on `k ≤ n`: energy ≤ C, upper measure cap `U k ≤ M k • m_B`, lower floor `b₀` & `l_star`
  have hiter : ∀ k ≤ n,
      φ_B (U k) ≤ (C : EReal) ∧
      (U k).toProbabilityMeasure.toMeasure ≤ ENNReal.ofReal (M k) • m_B ∧
      (∀ᵐ x ∂m_B, b₀ ≤ V x.1 - q * measureDensity (U k).toHKMeasure m_B x ^ (q - 1)) ∧
      (∀ᵐ x ∂m_B, l_star ≤ measureDensity (U k).toHKMeasure m_B x) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hinit : recoveryDensityClass m_B j₀ (U 0).toHKMeasure := hU0 ▸ hν₀
      have hdom0_le : (U 0).toProbabilityMeasure.toMeasure ≤ ENNReal.ofReal (M 0) • m_B := by
        have hwith := (Measure.withDensity_rnDeriv_eq (U 0).toProbabilityMeasure.toMeasure m_B hinit.1).symm
        calc (U 0).toProbabilityMeasure.toMeasure
            = m_B.withDensity ((U 0).toProbabilityMeasure.toMeasure.rnDeriv m_B) := hwith
          _ ≤ m_B.withDensity (fun _ ↦ ENNReal.ofReal (M 0)) := by
              apply withDensity_mono
              filter_upwards [hinit.2, Measure.rnDeriv_lt_top (U 0).toProbabilityMeasure.toMeasure m_B]
                with x hx hfin
              have hM0_eq : M 0 = M₀ := by simp [M]
              rw [hM0_eq, ← ENNReal.ofReal_toReal hfin.ne]
              exact ENNReal.ofReal_le_ofReal hx.2
          _ = ENNReal.ofReal (M 0) • m_B := withDensity_const (ENNReal.ofReal (M 0))
      refine ⟨by rw [hU0, hφ0_eq], hdom0_le, ?_, ?_⟩
      · filter_upwards [hinit.2] with x hx
        have hpow : measureDensity (U 0).toHKMeasure m_B x ^ (q - 1) ≤ a₀ ^ (q - 1) :=
          Real.rpow_le_rpow_of_nonpos ha₀_pos hx.1 (by linarith)
        dsimp only [b₀]
        nlinarith [hV_lo x, hq0]
      · filter_upwards [hinit.2] with x hx
        exact hl_le_a₀.trans hx.1
    | succ k ih =>
      intro hk
      have hlt : k < n := hk
      obtain ⟨hEk, hdom_k, hb_k, hl_k⟩ := ih hlt.le
      have hstep_k := hsteps k hlt
      have hdens_le_k : ∀ᵐ x ∂m_B, measureDensity (U k).toHKMeasure m_B x ≤ M k := by
        have hfin_Mk : IsFiniteMeasure (ENNReal.ofReal (M k) • m_B) := by
          rw [← withDensity_const]
          exact isFiniteMeasure_withDensity_ofReal (integrable_const _).hasFiniteIntegral
        let _ := hfin_Mk
        have hmono := measureDensity_mono_ae m_B (ν := (U k).toHKMeasure) (μ := ⟨⟨_, hfin_Mk⟩⟩) hdom_k
        have hconst : ∀ᵐ x ∂m_B, ((ENNReal.ofReal (M k) • m_B).rnDeriv m_B x).toReal = M k := by
          rw [← withDensity_const]
          filter_upwards [Measure.rnDeriv_withDensity m_B (measurable_const (a := ENNReal.ofReal (M k)))]
            with x hx
          rw [hx, ENNReal.toReal_ofReal (hM_pos k).le]
        filter_upwards [hmono, hconst] with x hx hc
        exact hx.trans_eq hc
      have hband_k : ∀ᵐ x ∂m_B, l_star ≤ measureDensity (U k).toHKMeasure m_B x ∧
          measureDensity (U k).toHKMeasure m_B x ≤ M k := by
        filter_upwards [hl_k, hdens_le_k] with x h1 h2; exact ⟨h1, h2⟩
      obtain ⟨_, hb_next, hprof_next⟩ := confinedNegPowerEnergy_compact_shk_step_lowerFloor m_B
        hq0 hq1 hV_B hW_pos hl_pos hband_k hb_k hEk hτ hτ_euler hstep_k
      obtain ⟨hθ_le, _, _, hm_ac_next, _, _, _, hΛ_le, hEL_all⟩ :=
        confinedNegPowerEnergy_compact_shk_step_eulerLagrange m_B hq0 hq1 hV_B hW_pos hEk hτ
          hτ_euler hstep_k
      obtain ⟨γ, hγ_eq, hγ_min_all⟩ := exists_ordinaryPlan_minimizes
        (U k).toProbabilityMeasure.toFiniteMeasure (U (k + 1)).toProbabilityMeasure.toFiniteMeasure
      have hEL_γ := (hEL_all γ hγ_eq).2.1
      let θ₁ : ℝ := dist (U k) (U (k + 1))
      let τ' : ℝ := τ * shkSinc θ₁
      have hθ0 : 0 ≤ θ₁ := dist_nonneg
      have hθpi : θ₁ ≤ Real.pi / 2 := hθ_le.trans (by linarith [Real.pi_pos])
      have hsinc_pos : 0 < shkSinc θ₁ := shkSinc_pos hθ0 hθpi
      have hsinc_le1 : shkSinc θ₁ ≤ 1 := shkSinc_le_one hθ0
      have hτ'_pos : 0 < τ' := mul_pos hτ hsinc_pos
      have hτ'_le_τ : τ' ≤ τ := mul_le_of_le_one_right hτ.le hsinc_le1
      have hdom_next : (U (k + 1)).toProbabilityMeasure.toMeasure ≤ ENNReal.ofReal (M (k + 1)) • m_B := by
        refine hcap γ hτ'_pos (hτ'_le_τ.trans hτs) hΛ_le (hM_ge (k + 1)) hm_ac_next
          (fun η ↦ hγ_min_all η.1) hEL_γ ?_
        refine hdom_k.trans ?_
        have hmstep : M k * Real.exp (2 * C_star * τ) = M (k + 1) := by
          dsimp only [M]; rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        have hrat : M k / (1 - C_star * τ) ≤ M (k + 1) := by
          rw [← hmstep]
          simpa using oneStep_exp_of_rational_upper (hM_pos k).le hCs_nn hτ.le hCsτ 1
        have hfac1 : M k ≤ (1 - C_star * τ) * M (k + 1) := by
          linarith [(div_le_iff₀ (by linarith : 0 < 1 - C_star * τ)).mp hrat]
        have hfac2 : (1 - C_star * τ) * M (k + 1) ≤ (1 - C_star * τ') * M (k + 1) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hCs_nn, hτ'_le_τ]) (hM_pos (k + 1)).le
        exact fun s ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal (hfac1.trans hfac2)) (m_B s)
      refine ⟨(hstep_k.energy_le hτ).trans hEk, hdom_next, hb_next, ?_⟩
      filter_upwards [hprof_next] with x hx
      exact (hl_le_prof x).trans hx
  obtain ⟨_, hdom_n, _, hl_n⟩ := hiter n le_rfl
  have hnτ : (n : ℝ) * τ ≤ T + 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hτ.le).trans (ceil_mul_le hτ hτ1 hT.le)
  have hMn_le : M n ≤ F := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnτ (by positivity))) hM₀_pos.le
  have hac_n : (U n).toHKMeasure.toFiniteMeasure.toMeasure ≪ m_B :=
    hdom_n.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have hdens_le_n : ∀ᵐ x ∂m_B, measureDensity (U n).toHKMeasure m_B x ≤ M n := by
    have hfin_Mn : IsFiniteMeasure (ENNReal.ofReal (M n) • m_B) := by
      rw [← withDensity_const]
      exact isFiniteMeasure_withDensity_ofReal (integrable_const _).hasFiniteIntegral
    let _ := hfin_Mn
    have hmono := measureDensity_mono_ae m_B (ν := (U n).toHKMeasure) (μ := ⟨⟨_, hfin_Mn⟩⟩) hdom_n
    have hconst : ∀ᵐ x ∂m_B, ((ENNReal.ofReal (M n) • m_B).rnDeriv m_B x).toReal = M n := by
      rw [← withDensity_const]
      filter_upwards [Measure.rnDeriv_withDensity m_B (measurable_const (a := ENNReal.ofReal (M n)))]
        with x hx
      rw [hx, ENNReal.toReal_ofReal (hM_pos n).le]
    filter_upwards [hmono, hconst] with x hx hc
    exact hx.trans_eq hc
  refine ⟨hac_n, ?_⟩
  filter_upwards [hl_n, hdens_le_n] with x h1 h2
  exact ⟨hloJ.trans h1, (h2.trans hMn_le).trans hhiJ⟩

/-- `[on actual measures]` **Unconditional §4.4bis compact-ball `SHK` sublevel flow**
(Proposition 4.3(4)) on any closed ball `B := Metric.closedBall x₀ R` (`0 < R`) under
`QRange (finrank ℝ E) q`, `ContDiffOn ℝ 2 V U` (`B ⊆ U`, `IsOpen U`),
`ConeHessianLowerBound B V lam`, outward boundary normal
`∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀)`, shifted positivity `∀ x : B, 0 < V x.1 + C0`,
and integral upper bound `(1 - q) (2 q)^{q/(1-q)} ∫_B (V + C0)^{-q/(1-q)} dm_B ≤ K`. -/
theorem confinedNegPowerEnergy_closedBall_shk_flow_unconditional
    (m : Measure E) [m.IsAddHaarMeasure]
    (x₀ : E) {R : ℝ} (hR : 0 < R) {U : Set E} (hU : IsOpen U) (hBU : Metric.closedBall x₀ R ⊆ U)
    {q lam C0 K : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound (Metric.closedBall x₀ R) V lam)
    (hV_out : ∀ y ∈ Metric.sphere x₀ R, 0 ≤ fderiv ℝ V y (y - x₀))
    (hW_pos : ∀ x : Metric.closedBall x₀ R, 0 < V x.1 + C0)
    (hK : (1 - q) * (2 * q) ^ (q / (1 - q)) *
      ∫ x : Metric.closedBall x₀ R, (V x.1 + C0) ^ (-(q / (1 - q)))
        ∂(m.comap (Subtype.val : Metric.closedBall x₀ R → E)) ≤ K) :
    let B : Set E := Metric.closedBall x₀ R
    letI := Metric.isClosed_closedBall (x := x₀) (ε := R) |>.completeSpace_coe
    letI := sigmaFinite_subdomainReference (Metric.isClosed_closedBall (x := x₀) (ε := R)).measurableSet m
    let m_B : Measure B := m.comap (Subtype.val : B → E)
    let φ_B : SHKMeasure B → EReal := fun ν ↦
      confinedNegPowerEnergy m_B q (V ∘ (Subtype.val : B → E)) ν.toHKMeasure
    let dens : ℕ → Set (SHKMeasure B) := fun j ↦ {z | recoveryDensityClass m_B j z.toHKMeasure}
    let κ := confinedSHKLam lam C0 K
    ∃ S : ℝ → SHKMeasure B → SHKMeasure B,
      (∀ ν : SHKMeasure B, S 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S t ν)) ∧
      (∀ c : ℝ, ∀ ν₀ ∈ sublevel φ_B c, ∀ ν₁ ∈ sublevel φ_B c, ∀ t : ℝ, 0 ≤ t →
        dist (S t ν₀) (S t ν₁) ≤ Real.exp (-κ c * t) * dist ν₀ ν₁) ∧
      (∀ ν : SHKMeasure B, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      (∀ ν : SHKMeasure B, ∀ a b : ℝ, 0 ≤ a → a ≤ b → φ_B (S b ν) ≤ φ_B (S a ν)) ∧
      (∀ c : ℝ, ∀ u : ℝ → SHKMeasure B, IsBaseSolution φ_B c (κ c) u →
        ∀ t : ℝ, 0 ≤ t → u t = S t (u 0)) ∧
      (∀ ν₀ ∈ ⋃ j, regularSet φ_B dens j, ∀ T : ℝ, 0 < T →
        ∃ C_reg τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ →
          ∀ U : ℕ → SHKMeasure B, U 0 = ν₀ → IsMMSchemeUpTo φ_B τ ⌈T / τ⌉₊ U →
            ∀ w : ℝ → SHKMeasure B, IsGeodesicInterpolantUpTo τ ⌈T / τ⌉₊ U w →
              ∀ t ∈ Icc (0 : ℝ) T, dist (w t) (S t ν₀) ≤ C_reg * Real.sqrt τ) ∧
      (∀ S' : ℝ → SHKMeasure B → SHKMeasure B,
        (∀ ν : SHKMeasure B, S' 0 ν = ν ∧ IsSublevelSolution φ_B κ (fun t ↦ S' t ν)) →
        ∀ ν : SHKMeasure B, ∀ t : ℝ, 0 ≤ t → S' t ν = S t ν) ∧
      (∀ (τ : ℝ), 0 < τ → ∀ ν₀ : SHKMeasure B, ∃ U : ℕ → SHKMeasure B, U 0 = ν₀ ∧ IsMMScheme φ_B τ U) ∧
      (∀ {ν₀ : SHKMeasure B} {c τ : ℝ}, φ_B ν₀ = (c : EReal) → 0 < τ → τ ≤ 1 →
        12 * (-κ c) * τ ≤ 1 → ∀ {U : ℕ → SHKMeasure B}, IsMMScheme φ_B τ U → U 0 = ν₀ →
        ∀ {T t : ℝ}, t ∈ Icc (0 : ℝ) T →
          dist (S t ν₀) (piecewiseConstant τ U t) ≤
            rateConst T (-κ c) * Real.sqrt (c - (-C0 - K)) * τ ^ ((1 : ℝ) / 4)) := by
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  exact confinedNegPowerEnergy_closedBall_shk_flow m x₀ hR hU hBU hr hV hH hW_pos hK
    (confinedNegPowerEnergy_closedBall_shk_densityHorizon m x₀ hR hU hBU hq0 hq1 hV hV_out)

/-- `[on actual measures]` **Unconditional E6 Theorem 4.4 global `SHK` sublevel semigroup,
continuous extension to ALL of `SHKMeasure E`, and universal instant-creation floor `(4.10)`**
under `QRange (finrank ℝ E) q`, `ContDiff ℝ 2 V`, `ConeHessianLowerBound Set.univ V lam`,
power growth `a₀ ‖x‖^p - B₀ ≤ V x` (`0 < a₀`, `d (1 - q) / q < p`), global shifted positivity
`∀ x, 0 < V x + C0`, and eventual outward boundary normal
`∀ R ≥ Rmin, 0 < R → ∀ y ∈ Metric.sphere 0 R, 0 ≤ fderiv ℝ V y y`. -/
theorem confinedNegPowerEnergy_global_shk_flow_unconditional
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam a₀ B₀ p C0 Rmin : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (ha₀ : 0 < a₀) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hgrow : ∀ x : E, a₀ * ‖x‖ ^ p - B₀ ≤ V x)
    (hW_pos : ∀ x : E, 0 < V x + C0)
    (hV_out : ∀ R : ℝ, Rmin ≤ R → 0 < R →
      ∀ y ∈ Metric.sphere (0 : E) R, 0 ≤ fderiv ℝ V y y) :
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ := confinedSHKLam lam C0 K0
    ∃ S F : ℝ → SHKMeasure E → SHKMeasure E,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t ↦ S t ν)) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ (-C0 - K0) 8 (confinedSHKLinearIntercept lam C0) ∧
      (∀ t ≥ 0, Continuous (F t)) ∧
      ∀ ν : SHKMeasure E, ∀ t > 0,
        IsSublevelSolution φ κ (fun h ↦ F (t + h) ν) ∧
          ∀ᵐ x ∂m, (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
            measureDensity (F t ν).toHKMeasure m x := by
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  exact confinedNegPowerEnergy_global_shk_instantCreation_of_ball_horizons (Rmin := Rmin)
    m hr hV hH ha₀ hp hgrow hW_pos fun R hR hR_pos ↦
      confinedNegPowerEnergy_closedBall_shk_densityHorizon m (0 : E) hR_pos isOpen_univ (subset_univ _)
        hq0 hq1 hV.contDiffOn fun y hy ↦ by simpa only [sub_zero] using hV_out R hR hR_pos y hy

/-- `[on actual measures]` **Unconditional E6 Theorem 4.4 global `SHK` flow and universal
instant-creation floor `(4.10)` for `V(x) = α + β (1 + ‖x‖²)^{p/2}`** (`QRange`, `0 < β`,
`d (1 - q) / q < p`). -/
theorem confinedNegPowerEnergy_smoothPower_global_shk_flow
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hr : QRange (Module.finrank ℝ E) q)
    (hβ : 0 < β) (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    let C0 : ℝ := 1 - (α + β)
    let φ : SHKMeasure E → EReal := fun ν ↦ confinedNegPowerEnergy m q V ν.toHKMeasure
    let K0 := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
    let κ := confinedSHKLam (2 * α) C0 K0
    ∃ S F : ℝ → SHKMeasure E → SHKMeasure E,
      (∀ ν ∈ dom φ, S 0 ν = ν ∧ IsSublevelSolution φ κ (fun t ↦ S t ν)) ∧
      (∀ ν ∈ dom φ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (t + s) ν = S t (S s ν)) ∧
      IsLinearSublevelExtensionOn φ S F univ (-C0 - K0) 8 (confinedSHKLinearIntercept (2 * α) C0) ∧
      (∀ t ≥ 0, Continuous (F t)) ∧
      ∀ ν : SHKMeasure E, ∀ t > 0,
        IsSublevelSolution φ κ (fun h ↦ F (t + h) ν) ∧
          ∀ᵐ x ∂m, (q / (V x + C0 + K0 + 1 / (4 * (1 - q) * t))) ^ (1 / (1 - q)) ≤
            measureDensity (F t ν).toHKMeasure m x := by
  intro V C0
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβ.le
  have hgrow : ∀ x : E, β * ‖x‖ ^ p - (-α) ≤ V x := fun x ↦ by
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
      calc ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
            rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring
        _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    dsimp only [V]; nlinarith
  have hW_pos : ∀ x : E, 0 < V x + C0 := fun x ↦ by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) :=
      Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
    dsimp only [V, C0]; nlinarith
  exact confinedNegPowerEnergy_global_shk_flow_unconditional (Rmin := 1)
    m hr hV_c2 hV_H hβ hp hgrow hW_pos fun _ _ _ y _ ↦
      smoothPowerPotential_outward_normal hβ.le hp_pos.le y

end OutwardClosedBallSHK

end EVIPaper.E6
