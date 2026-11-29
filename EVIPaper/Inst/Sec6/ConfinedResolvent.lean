module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec5.ConfinedEnergyTopology
public import EVIPaper.Sec5.HKResolventExistence
import Mathlib.Tactic

/-!
# JKO minimisers for the confined negative-power energy

E6 Theorem 3.1(3), discrete attainment. A comparison with the zero measure
bounds the mass of competitors. The argument applies also to initial measures
of infinite energy.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.LSC
open scoped ENNReal NNReal BoundedContinuousFunction

/-- `[on actual measures]` **Theorem 3.1(3) (Exact JKO / minimizing-movement step attainment on `(HKMeasure X, HK)`).**
For every σ-finite `m`, `0 < q < 1`, continuous confining potential `V` (`Tendsto V (cocompact X) atTop`),
offset `C0 : ℝ` with `V + C0 > 0` and `(V + C0)^{-(q/(1-q))} ∈ L¹(m)`, initial measure `μ₀ : HKMeasure X`
(even with infinite initial energy), and time step `τ > 0` satisfying `2 * C0 * τ < 1` (hence every
`τ > 0` when this shift satisfies `C0 ≤ 0`): there exists a global minimiser
`μ ∈ dom (confinedNegPowerEnergy m q V)` of `mmFunctional (confinedNegPowerEnergy m q V) τ μ₀`. -/
theorem confinedNegPowerEnergy_exists_mmStep
    {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hV : Continuous V)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    (hconf : Tendsto V (cocompact X) atTop)
    {τ : ℝ} (hτ : 0 < τ) (hsmall : 2 * C0 * τ < 1) (μ₀ : HKMeasure X) :
    ∃ μ : HKMeasure X,
      IsMMStep (confinedNegPowerEnergy m q V) τ μ₀ μ ∧
        μ ∈ dom (confinedNegPowerEnergy m q V) := by
  let φ : HKMeasure X → EReal := confinedNegPowerEnergy m q V
  let zero : HKMeasure X := ⟨0⟩
  let M₀ : ℝ := ((μ₀.toFiniteMeasure : Measure X) Set.univ).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  let C : ℝ := M₀ / (2 * τ)
  have hzero : mmFunctional φ τ μ₀ zero = (C : EReal) := by
    change confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X) +
      ((dist μ₀ (⟨0⟩ : HKMeasure X) ^ 2 / (2 * τ) : ℝ) : EReal) = _
    rw [confinedNegPowerEnergy_zero m hq0 V, zero_add, HKMeasure.dist_eq_hkDistance,
      hkDistance_zero_right_sq]
  let K0 : ℝ := (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m
  let k : ℝ := 1 - 2 * C0 * τ
  let M_cap : ℝ := max ((4 * M₀ + 4 * k * τ * K0) / k ^ 2) 0
  let S : Set (HKMeasure X) :=
    {μ : HKMeasure X | φ μ ≤ (C : EReal) ∧ ((μ.toFiniteMeasure : Measure X) Set.univ).toReal ≤ M_cap}
  have hsub : ∀ μ : HKMeasure X, mmFunctional φ τ μ₀ μ ≤ (C : EReal) → μ ∈ S := by
    intro μ hμ
    have hdom : μ ∈ dom φ := by
      by_contra hnot
      have htop : φ μ = ⊤ := not_lt_top_iff.mp hnot
      have : mmFunctional φ τ μ₀ μ = ⊤ := by simp [mmFunctional, htop]
      rw [this] at hμ
      exact (EReal.coe_lt_top C).not_ge hμ
    have hφ_le : φ μ ≤ (C : EReal) := by
      have hnn : (0 : EReal) ≤ ((dist μ₀ μ ^ 2 / (2 * τ) : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (div_nonneg (sq_nonneg _) (by positivity))
      calc
        φ μ = φ μ + 0 := (add_zero _).symm
        _ ≤ φ μ + ((dist μ₀ μ ^ 2 / (2 * τ) : ℝ) : EReal) := add_le_add_right hnn _
        _ ≤ (C : EReal) := hμ
    have hV_int : Integrable V (μ.toFiniteMeasure : Measure X) :=
      (mem_dom_confinedNegPowerEnergy_iff m hq0 hq1 hW_pos hW_int μ).mp hdom
    obtain ⟨_, _, _, hcoerc⟩ :=
      confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int (μ := μ) hV_int
    have hW_int_nn : 0 ≤ ∫ x, (V x + C0) ∂(μ.toFiniteMeasure : Measure X) :=
      integral_nonneg fun x ↦ (hW_pos x).le
    let M : ℝ := ((μ.toFiniteMeasure : Measure X) Set.univ).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hφ_low : -C0 * M - K0 ≤ (φ μ).toReal := by
      change _ ≤ (confinedNegPowerEnergy m q V μ).toReal
      have hM_eq : (μ.toFiniteMeasure : Measure X).real Set.univ = M := rfl
      rw [hM_eq] at hcoerc
      dsimp only [K0]
      linarith
    have hdist : (Real.sqrt M₀ - Real.sqrt M) ^ 2 ≤ dist μ₀ μ ^ 2 := by
      rw [HKMeasure.dist_eq_hkDistance]
      exact sqrt_mass_sub_sq_le_hkDistance_sq μ₀ μ
    have hφ_real : ((φ μ).toReal : EReal) = φ μ :=
      EReal.coe_toReal hdom.ne (confinedNegPowerEnergy_ne_bot m q V μ)
    have hcap_real : (φ μ).toReal + dist μ₀ μ ^ 2 / (2 * τ) ≤ C := by
      have h1 : (((φ μ).toReal + dist μ₀ μ ^ 2 / (2 * τ) : ℝ) : EReal) ≤ (C : EReal) := by
        rw [EReal.coe_add, hφ_real]
        exact hμ
      exact EReal.coe_le_coe_iff.mp h1
    have hsub_ineq : -C0 * M - K0 + (Real.sqrt M₀ - Real.sqrt M) ^ 2 / (2 * τ) ≤ M₀ / (2 * τ) := by
      have hdiv := div_le_div_of_nonneg_right hdist (by positivity : (0 : ℝ) ≤ 2 * τ)
      dsimp only [C] at hcap_real
      linarith
    have hM_le : M ≤ M_cap :=
      (hk_mass_bound_of_step_inequality hM₀_nn hM_nn hτ hsmall hsub_ineq).trans (le_max_left _ _)
    exact ⟨hφ_le, hM_le⟩
  have hS_comp : IsCompact S :=
    isCompact_confinedNegPowerEnergy_capped_sublevel_hk m hq0 hq1 hV hW_pos hW_int hconf C M_cap
  have hzS : zero ∈ S := hsub zero hzero.le
  have hlsc := lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV hW_pos hW_int
  have hstepLsc := lowerSemicontinuous_mmFunctional hlsc τ μ₀
  obtain ⟨ν, hνS, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨zero, hzS⟩ hS_comp
    (hstepLsc.lowerSemicontinuousOn S)
  refine ⟨ν, fun μ ↦ ?_, lt_of_le_of_lt hνS.1 (EReal.coe_lt_top C)⟩
  by_cases hμ : mmFunctional φ τ μ₀ μ ≤ (C : EReal)
  · exact hmin (hsub μ hμ)
  · exact (hmin hzS).trans (hzero.le.trans (le_of_not_ge hμ))

/-! ## Part 5: Concrete Smooth Power Potentials `V(x) = α + β (1 + ‖x‖²)^{p/2}` (`[on actual measures]`) -/

section SmoothPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A radial power potential with positive coefficient and exponent tends to infinity off compact sets. -/
theorem smoothPower_tendsto_cocompact {α β p : ℝ} (hβ : 0 < β) (hp : 0 < p) :
    Tendsto (fun x : E ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)) (cocompact E) atTop := by
  rw [tendsto_atTop]
  intro A
  let R : ℝ := max 1 ((max (A - α) 0 / β) ^ (1 / p))
  change {x : E | A ≤ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)} ∈ cocompact E
  rw [Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall (0 : E) R, fun x hx ↦ ?_⟩
  have hgt : R < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hbase_nn : 0 ≤ max (A - α) 0 / β := div_nonneg (le_max_right _ _) hβ.le
  have hR_ge : (max (A - α) 0 / β) ^ (1 / p) ≤ ‖x‖ := (le_max_right _ _).trans hgt.le
  have hpow1 : max (A - α) 0 / β ≤ ‖x‖ ^ p := by
    calc
      max (A - α) 0 / β = ((max (A - α) 0 / β) ^ (1 / p)) ^ p := by
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
      _ ≤ ‖x‖ ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hR_ge hp.le
  have hpow2 : ‖x‖ ^ p ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := by
    calc
      ‖x‖ ^ p = (‖x‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]
        congr 1; ring
      _ ≤ (1 + ‖x‖ ^ 2) ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  have hmul : max (A - α) 0 ≤ β * (1 + ‖x‖ ^ 2) ^ (p / 2) := by
    have h1 := (div_le_iff₀ hβ).mp (hpow1.trans hpow2)
    linarith
  have hAa : A - α ≤ max (A - α) 0 := le_max_left _ _
  show A ≤ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
  linarith

/-- `[on actual measures]` **Concrete Lemma 3.1(1) l.s.c. and compact closed mass-capped sublevels
for `V(x) = α + β (1 + ‖x‖²)^{p/2}` on `(HKMeasure E, HK)`.** -/
theorem confinedNegPowerEnergy_smoothPower_lsc_and_compact_sublevels
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    LowerSemicontinuous (confinedNegPowerEnergy m q V) ∧
      ∀ c M : ℝ, IsCompact {μ : HKMeasure E |
        confinedNegPowerEnergy m q V μ ≤ (c : EReal) ∧
          ((μ.toFiniteMeasure : Measure E) Set.univ).toReal ≤ M} := by
  intro V
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  obtain ⟨hV_cont, hW_pos, hW_int⟩ :=
    smoothPower_shift_integrable m hq0 hq1 hβ hp (α := α) (C0 := 1 - (α + β)) (by linarith)
  have hconf : Tendsto V (cocompact E) atTop := smoothPower_tendsto_cocompact (α := α) hβ hp_pos
  exact ⟨lowerSemicontinuous_confinedNegPowerEnergy_hk m hq0 hq1 hV_cont hW_pos hW_int,
    fun c M ↦ isCompact_confinedNegPowerEnergy_capped_sublevel_hk m hq0 hq1 hV_cont hW_pos hW_int
      hconf c M⟩

/-- `[on actual measures]` **Concrete Theorem 3.1(3) exact JKO minimisers for
`V(x) = α + β (1 + ‖x‖²)^{p/2}` on `(HKMeasure E, HK)`.**
Holds for every `μ₀ : HKMeasure E` and every `τ > 0` with `2 * (-(α + β)) * τ < 1` (in particular,
for every `τ > 0` whenever `0 ≤ α + β`). -/
theorem confinedNegPowerEnergy_smoothPower_exists_mmStep
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p)
    (hτ : 0 < τ) (hsmall : 2 * (-(α + β)) * τ < 1) (μ₀ : HKMeasure E) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    ∃ μ : HKMeasure E,
      IsMMStep (confinedNegPowerEnergy m q V) τ μ₀ μ ∧
        μ ∈ dom (confinedNegPowerEnergy m q V) := by
  intro V
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_pos : 0 < p := lt_of_le_of_lt (by positivity) hp
  let C0 : ℝ := (-(α + β) + 1 / (2 * τ)) / 2
  have hlt : -(α + β) < 1 / (2 * τ) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)]
    linarith
  have hC0_pos : 0 < α + β + C0 := by dsimp only [C0]; linarith
  have hC0_small : 2 * C0 * τ < 1 := by
    have h1 : C0 < 1 / (2 * τ) := by dsimp only [C0]; linarith
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp h1
    linarith
  obtain ⟨hV_cont, hW_pos, hW_int⟩ :=
    smoothPower_shift_integrable m hq0 hq1 hβ hp (α := α) (C0 := C0) hC0_pos
  have hconf : Tendsto V (cocompact E) atTop := smoothPower_tendsto_cocompact (α := α) hβ hp_pos
  exact confinedNegPowerEnergy_exists_mmStep m hq0 hq1 hV_cont hW_pos hW_int hconf hτ hC0_small μ₀

end SmoothPower

end EVIPaper.E6
