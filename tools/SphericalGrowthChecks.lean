module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

import EVIPaper.Inst.Sec8.PowerEnergy
import EVIPaper.Inst.Sec7.PlanGrowthNormalization
import EVIPaper.Sec6.PlanLipschitzStep
import Mathlib.Tactic

/-! codex. Boundary cases of Lemmas 7.3 and 8.10 and the one-step cutoff. -/

/-! codex. Tests for purely singular probabilities, negative and equal endpoint
slopes, and the maximal angular mass parameter n=1. -/

namespace EVIPaper.Sec7.SphericalGrowthChecks

open Filter Set Topology MeasureTheory

private theorem negEnergy : Sec2.IsEnergyDensity (fun c : ℝ ↦ -c) :=
  ⟨(concaveOn_id (convex_Ici _)).neg, neg_zero, continuous_neg.continuousWithinAt⟩

private theorem negLower : ((-1 : ℝ) : EReal) ≤ Sec2.slopeZero (fun c : ℝ ↦ -c) :=
  Sec2.coe_le_slopeZero_iff.mpr fun _ _ ↦ by simp

private theorem negUpper : Sec2.slopeInf (fun c : ℝ ↦ -c) ≤ ((-1 : ℝ) : EReal) :=
  Sec2.slopeInf_le_coe_iff.mpr fun _ _ ↦ by simp

private noncomputable def atom (x : ℝ) : SHKMeasure ℝ := ⟨⟨Measure.dirac x, inferInstance⟩⟩

example : ¬ (atom 0).toHKMeasure.toFiniteMeasure.toMeasure ≪ volume ∧
    boundedSlopeSHKEnergy negEnergy volume negLower (atom 0) = ((-1 : ℝ) : EReal) ∧
    boundedSlopeSHKEnergy negEnergy volume negLower (atom 1) = ((-1 : ℝ) : EReal) := by
  have hv (x : ℝ) := shk_energy_bounds_of_bounded_slopes negEnergy volume negLower negUpper (atom x)
  refine ⟨?_, le_antisymm (hv _).2 (hv _).1, le_antisymm (hv _).2 (hv _).1⟩
  intro hac
  have h := hac (s := ({0} : Set ℝ)) (by simp)
  change Measure.dirac (0 : ℝ) ({0} : Set ℝ) = 0 at h
  simp at h

example (w : ℝ → SHKMeasure ℝ)
    (hd : ∀ᶠ t in 𝓝[<] (1 : ℝ), (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal ((t ^ 2)⁻¹) • (atom 0).toHKMeasure.toFiniteMeasure.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    let Φ := boundedSlopeSHKEnergy negEnergy volume negLower
    ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ Sec2.dom Φ ∧
      (Φ (w t)).toReal - (Φ (atom 0)).toReal ≤ ε * (1 - t) := by
  simpa only [sub_self, mul_zero, zero_mul, zero_add] using
    shk_G2_of_bounded_slopes negEnergy volume negLower negUpper (atom 0) w
      (n := 1) zero_lt_one le_rfl (by simpa only [mul_one, sub_sub_cancel] using hd) hε


end EVIPaper.Sec7.SphericalGrowthChecks

namespace EVIPaper.SphericalGrowthChecks.power
/-! codex. Exact-constant and boundary checks for the measure-level spherical power estimates. -/
open MeasureTheory Set Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec8
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]

-- An empty finite index set gives an input in the energy domain and a zero bound in (G1).
example {μ : SHKMeasure X} (ν : SHKMeasure X) (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    {M : ℝ} (hM : ∀ᵐ x ∂m, measureDensity μ.toHKMeasure m x ≤ M) :
    let hα : ∀ i : Fin 0, 0 ≤ (fun _ : Fin 0 ↦ (0 : ℝ)) i := fun i ↦ Fin.elim0 i
    let hp : ∀ i : Fin 0, 1 < (fun _ : Fin 0 ↦ (2 : ℝ)) i := fun i ↦ Fin.elim0 i
    μ ∈ dom (powerGrowthEnergy m hα hp) ∧
      (powerGrowthEnergy m hα hp μ).toReal - (powerGrowthEnergy m hα hp ν).toReal ≤ 0 := by
  intro hα hp
  simpa only [powerE', Finset.univ_eq_empty, Finset.sum_empty] using
    powerGrowth_G1 m hα hp hμ hM ν

-- The quadratic energy gives coefficient 4M at n=1, with the actual inverse-square domination.
example {ν : SHKMeasure X} (hν : ν.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    {M : ℝ} (hM : ∀ᵐ x ∂m, measureDensity ν.toHKMeasure m x ≤ M) (w : ℝ → SHKMeasure X)
    (hdom : ∀ᶠ t in 𝓝[<] (1 : ℝ), (w t).toHKMeasure.toFiniteMeasure.toMeasure ≤
      ENNReal.ofReal ((t^2)⁻¹) • ν.toHKMeasure.toFiniteMeasure.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    let hα : ∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 ↦ (1 : ℝ)) i := fun _ ↦ zero_le_one
    let hp : ∀ i : Fin 1, 1 < (fun _ : Fin 1 ↦ (2 : ℝ)) i := fun _ ↦ by norm_num
    ∀ᶠ t in 𝓝[<] (1 : ℝ), w t ∈ dom (powerGrowthEnergy m hα hp) ∧
      (powerGrowthEnergy m hα hp (w t)).toReal - (powerGrowthEnergy m hα hp ν).toReal ≤
        (4 * M + ε) * (1 - t) := by
  intro hα hp
  have h := powerGrowth_G2 m hα hp hν hM w (n := 1) zero_lt_one le_rfl
    (by simpa only [mul_one, sub_sub_cancel] using hdom) hε
  have hD : powerE' (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 2) M = 2*M := by
    norm_num [powerE']
  simpa only [hD, mul_one, show (2 : ℝ)*(2*M) = 4*M by ring] using h
end EVIPaper.SphericalGrowthChecks.power

namespace EVIPaper.SphericalGrowthChecks.powerStep
/-! codex. Stationary and pure-creation boundary checks for the spherical power-growth step. -/
open MeasureTheory Set Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec8
open EVIPaper.PhysicalCone EVIPaper.ConeCoordinates EVIPaper.LogEntropyTransport
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] (m : Measure X) [IsFiniteMeasure m]
variable {μ ν : SHKMeasure X} {ℓ M τ : ℝ}

-- Applying the plan theorem to an attained optimizer, an empty power sum forces a stationary step.
example (hτ : 0 < τ) (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M) :
    let hα : ∀ i : Fin 0, 0 ≤ (fun _ : Fin 0 ↦ (0 : ℝ)) i := fun i ↦ Fin.elim0 i
    let hp : ∀ i : Fin 0, 1 < (fun _ : Fin 0 ↦ (2 : ℝ)) i := fun i ↦ Fin.elim0 i
    IsMMStep (powerGrowthEnergy m hα hp) τ μ ν → μ = ν := by
  intro hα hp hstep
  obtain ⟨Q, hQ, hopt⟩ := exists_sphericalPlan_attaining_hkCostInf μ.toHKMeasure ν.toHKMeasure
  have hw : powerE' (fun _ : Fin 0 ↦ (0 : ℝ)) (fun _ ↦ 2) M = 0 := by simp [powerE']
  obtain ⟨_, _, hangle, _, _⟩ := sub_growth_optimal_plan m hα hp hτ (by simp [hw]) hμ hstep
    hℓ hℓM hband hQ.1 (hQ.1.halfCost_eq_of_optimal hopt)
  have hcos : Real.cos (dist μ ν) = 1 := le_antisymm (Real.cos_le_one _) (by simpa [hw] using hangle)
  have heq := Real.arccos_cos (dist_nonneg (x := μ) (y := ν))
    ((SHKMeasure.sphere.dist_le_pi_div_two μ ν).trans (by linarith [Real.pi_pos]))
  rw [hcos, Real.arccos_one] at heq
  exact dist_eq_zero.mp heq.symm

-- A pure creation label has zero target radius on each optimal half-angle plan.
example {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hτ : 0 < τ) (h3 : 3 * τ * powerE' α p M < 1) (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    ∀ᵐ z ∂P.toMeasure, radius z.1 = 0 → radius z.2 = 0 := by
  obtain ⟨_, _, _, _, hz⟩ := sub_growth_optimal_plan m hα hp hτ h3 hμ hstep hℓ hℓM hband hP hopt
  filter_upwards [hz] with z h
  intro hzero
  exact le_antisymm (le_of_not_gt fun hpos ↦ (h.1 hpos).1.ne' hzero) (radius_nonneg _)

-- The F1 convention sets χ to zero when either ray is the apex.
example {ι : Type*} [Fintype ι] {α p : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i)
    (hτ : 0 < τ) (h3 : 3 * τ * powerE' α p M < 1) (hμ : μ.toHKMeasure.toFiniteMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (powerGrowthEnergy m hα hp) τ μ ν) (hℓ : 0 < ℓ) (hℓM : ℓ ≤ M)
    (hband : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ.toHKMeasure m x ∧ measureDensity μ.toHKMeasure m x ≤ M)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure) :
    ∀ᵐ z ∂P.toMeasure, ∀ o : X,
      let χ := if 0 < radius z.1 ∧ 0 < radius z.2 then
        hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)) else 0
      let ω := powerE' α p M
      let sharp := (Real.cos (dist μ ν) - 2 * τ * ω)⁻¹ * (radius z.1 * χ)
      radius z.2 ≤ sharp ∧ sharp ≤ (1 - 3 * τ * ω)⁻¹ * radius z.1 := by
  obtain ⟨_, _, _, _, hz⟩ := sub_growth_optimal_plan m hα hp hτ h3 hμ hstep hℓ hℓM hband hP hopt
  filter_upwards [hz] with z h
  intro o
  by_cases ha : 0 < radius z.1 ∧ 0 < radius z.2
  · simpa only [ite_eq_left ha] using h.2.2 o
  · have hr : radius z.2 ≤ 0 := le_of_not_gt fun hr ↦ ha ⟨(h.1 hr).1, hr⟩
    simpa only [ite_eq_right ha, mul_zero] using
      And.intro hr (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr h3).le) (radius_nonneg z.1))
end EVIPaper.SphericalGrowthChecks.powerStep

namespace EVIPaper.SphericalGrowthChecks.graph
/-! codex. Boundary checks for the source restriction of a transport–growth graph. -/

open MeasureTheory EVIPaper EVIPaper.PhysicalCone EVIPaper.LogEntropyTransport
open scoped NNReal

variable {X : Type*} [MeasurableSpace X]

-- A vertical collapse has zero target, even for a constant nonzero source measure.
example (μ : FiniteMeasure X) {T : X → X} (hT : AEMeasurable T μ.toMeasure) :
    homogeneousMarginalAt 1 (halfConeGraph μ T (fun _ ↦ 0)) = 0 := by
  rw [halfConeGraph_target_eq_transportGrowthMeasure μ hT aemeasurable_const]
  simp [transportGrowthMeasure]

-- Empty event with arbitrary completed-measurable coordinates.
example (μ : FiniteMeasure X) {T : X → X} {q : X → ℝ≥0}
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure) :
    ∃ B : Set X, MeasurableSet B ∧
      homogeneousMarginalAt 1 ((halfConeGraph μ T q).restrict ∅) =
        transportGrowthMeasure (μ.toMeasure.restrict B) T q := by
  obtain ⟨B, hB, _, htarget⟩ :=
    exists_restrict_halfConeGraph_eq_weightedImage μ hT hq MeasurableSet.empty
  exact ⟨B, hB, htarget⟩

-- On the full event, the squared-radius mass is exactly the full source integral.
example (μ : FiniteMeasure X) {T : X → X} {q : X → ℝ≥0}
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure) :
    (∫ z in Set.univ, radius z.2 ^ 2 ∂(halfConeGraph μ T q).toMeasure) =
      ∫ x, (q x : ℝ) ^ 2 ∂μ.toMeasure := by
  simpa using halfConeGraph_integral_target_radius_sq μ hT hq
end EVIPaper.SphericalGrowthChecks.graph

namespace EVIPaper.SphericalGrowthChecks.cutoff
/-! Author: codex. Boundary and axiom regressions for the plan-level cutoff bound. -/

namespace LipStepChecks

open MeasureTheory EVIPaper Sec6 PhysicalCone FiniteMeasureOps Set

/-- A nonzero double-apex plan over the empty base satisfies the actual theorem at k=0. -/
theorem empty_base_double_apex :
    let P := pointMass ((apex, apex) : PhysicalCone Empty × PhysicalCone Empty)
    P.toMeasure univ = 1 ∧ AdmissiblePlan ⟨0⟩ ⟨0⟩ P ∧
      halfConePlanCost P = hkCostInf (⟨0⟩ : HKMeasure Empty) ⟨0⟩ ∧
      (∫ _ : Empty, (0 : ℝ) ∂(0 : Measure Empty)) ≤ 0 := by
  intro P
  have he : (pointMass ()).map (fun _ ↦ ((apex : PhysicalCone Empty), apex)) = P :=
    FiniteMeasure.toMeasure_injective (Measure.map_dirac' measurable_const ())
  have ha : AdmissiblePlan ⟨0⟩ ⟨0⟩ P := by
    constructor <;> rw [← he] <;> exact homogeneousMarginalAt_const_apex _ _
  have ho := ha.halfCost_eq_of_optimal
    (ha.cost_zero_right.trans (hkCostInf_zero_right ⟨0⟩).symm)
  have hg : ∀ᵐ z ∂P.toMeasure, ∀ o : Empty, radius z.2 ≤ (0 : ℝ) *
      (radius z.1 * hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2))) :=
    ae_of_all _ fun _ o ↦ Empty.elim o
  have hc := hk_eq_onestep_plan_of_clipped_growth ha ho le_rfl hg
    (LipschitzWith.const (0 : ℝ)) (fun _ ↦ (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
  refine ⟨by simp [P, pointMass], ha, ho, ?_⟩
  convert hc using 1 <;> norm_num

/-- A positive-radius pair at the exact right-angle cutoff cannot obey clipped growth. -/
theorem right_angle_excluded (k : ℝ) :
    ¬ (∀ o : ℝ, radius (unitLift (Real.pi / 2)) ≤ k * (radius (unitLift (0 : ℝ)) *
      hopfLaxCos (dist (baseWithDefault o (unitLift (0 : ℝ)))
        (baseWithDefault o (unitLift (Real.pi / 2)))))) := by
  intro h
  have hh := h 0
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  change (1 : ℝ) ≤ k * (1 * hopfLaxCos (dist (0 : ℝ) (Real.pi / 2))) at hh
  rw [hd, hopfLaxCos_of_far le_rfl] at hh
  norm_num at hh

/-- Mass one forces k≥1, as the constant cutoff in the probability theorem predicts. -/
theorem probability_growth_forces_one_le {X : Type*} [MeasurableSpace X]
    [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    {μ ν : SHKMeasure X} {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hP : AdmissiblePlan μ.toHKMeasure ν.toHKMeasure P)
    (hopt : halfConePlanCost P = hkCostInf μ.toHKMeasure ν.toHKMeasure)
    {k : ℝ} (hk : 0 ≤ k)
    (hg : ∀ᵐ z ∂P.toMeasure, radius z.2 ≤ k * radius z.1 ∧
      (0 < radius z.2 → z ∈ ConePair.shortPairs X)) : 1 ≤ k := by
  have h := shk_eq_onestep_plan hP hopt hk hg (LipschitzWith.const (1 : ℝ))
    (fun _ ↦ (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have hh : 1 ≤ k ^ 2 := by simpa using h
  nlinarith


end LipStepChecks
end EVIPaper.SphericalGrowthChecks.cutoff

namespace EVIPaper.SphericalGrowthChecks.wording
/- codex, 2026-11-26. Scalar checks for the one-step HK examples in the
   wording audit. The two-Dirac HK formula is LMS23, Example 4.5. -/
open EVIPaper

private noncomputable def objective (d r : ℝ) : ℝ :=
  (1 + r ^ 2 - 2 * r * hopfLaxCos d) / 2 + r ^ 4

example : objective (Real.pi / 3) (1 / 4) = 105 / 256 ∧
    objective (Real.pi / 3) (1 / 4) < objective (Real.pi / 3) 0 := by
  have h : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  norm_num [objective, hopfLaxCos, min_eq_left h, Real.cos_pi_div_three]

example (r : ℝ) (hr : 0 < r) : objective Real.pi 0 < objective Real.pi r := by
  rw [objective, objective, hopfLaxCos_of_far (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)]
  nlinarith [sq_pos_of_pos hr, sq_nonneg (r ^ 2)]

example : hopfLaxCos Real.pi = 0 ∧ ¬ (0 ≤ Real.cos Real.pi) := by
  rw [hopfLaxCos_of_far (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi), Real.cos_pi]
  norm_num
end EVIPaper.SphericalGrowthChecks.wording
