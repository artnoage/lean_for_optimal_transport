/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.ActualCompactFlow
import EVIPaper.Sec5.FiniteEnergyInterface
import EVIPaper.Sec5.FiniteEnergyUpTo
import EVIPaper.Found.G.Planar
import Mathlib.Tactic

/-! codex. Checks of finite-energy scales, time and mesh endpoints, and the minus-mass envelope. -/

open EVIPaper EVIPaper.Sec2 MeasureTheory Set Filter Topology

namespace FiniteEnergyConstantChecks

theorem exactScale_neg_two_lt_half (H τ : ℝ) : mmEnvelopeScale (-2) H τ < 1 / 2 := by
  rw [mmEnvelopeScale, mmIntegratedTime,
    intervalIntegral.integral_comp_mul_left Real.exp (show (-2 : ℝ) ≠ 0 by norm_num),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  linarith only [Real.exp_pos (-2 * (3 * Real.sqrt (τ * H)))]

theorem exactScale_zero_lambda : mmEnvelopeScale 0 9 (1 / 9) = 3 := by
  norm_num [mmEnvelopeScale, mmIntegratedTime]

private theorem zeroFlow : IsEVIFlow (fun _ : ℝ ↦ (0 : EReal)) 0 univ (fun _ x ↦ x) := by
  refine ⟨fun _ _ _ h ↦ h, fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ ↦ continuousOn_id,
    ?_, fun _ _ ↦ tendsto_const_nhds⟩
  intro x _
  refine ⟨fun _ _ ↦ by simp [dom], continuousOn_const, fun _ _ _ _ ↦ ?_,
    fun _ _ _ _ _ _ ↦ ?_, Subset.rfl⟩
  · simp
  · simp [EVIInequality]

private theorem zeroWeak : WeaklyGeodesicallyConvex (fun _ : ℝ ↦ (0 : EReal)) 0 := by
  intro x _ y _
  refine ⟨Sec3.seg x y, ⟨Sec3.isGeodesic_seg x y, Sec3.seg_zero x y, Sec3.seg_one x y⟩, ?_⟩
  intro s _ t _ _ _ θ _
  simp

/-- A step of size 17 crosses all of the horizon [0,1]. The unrestricted formula applies,
and at time one the exact envelope defect forces the first iterate to equal the datum. -/
theorem long_step_short_horizon {U : ℕ → ℝ} (hU₀ : U 0 = 2)
    (hU : IsMMScheme (fun _ : ℝ ↦ (0 : EReal)) 17 U) : U 1 = 2 := by
  let φ := fun _ : ℝ ↦ (0 : EReal)
  have hbot : NeverBot φ := fun _ ↦ by simp [φ]
  have hx : (2 : ℝ) ∈ dom φ := by simp [φ, dom]
  have herr := finiteEnergy_constant_error_any_step hbot lowerSemicontinuous_const le_rfl
    zeroWeak zeroFlow (subset_univ _) hx (T := 1) (by norm_num) (by norm_num) (by norm_num)
    hU₀ hU (t := 1) ⟨by norm_num, le_rfl⟩
  obtain ⟨_, h₁, h₂, _⟩ := mm_flow_envelope_bounds hbot lowerSemicontinuous_const zeroFlow
    (subset_univ _) hx (R := 3 * Real.sqrt (17 * (1 + 17))) (by positivity)
  have henv : moreauYosida φ (mmEnvelopeScale 0 (1 + 17) 17) 2 = 0 := le_antisymm h₂ h₁
  have hgap : mmEnvelopeGap φ 2 0 (1 + 17) 17 = 0 := by simp [mmEnvelopeGap, henv, φ]
  rw [hgap, Real.sqrt_zero, mul_zero, zero_mul] at herr
  have had := (dist_le_zero.mp herr).symm
  norm_num [piecewiseConstant] at had
  exact had

/-- The local uniform assertion includes T=0 for any eventually exact family. -/
theorem singleton_horizon (U : ℝ → ℕ → ℝ)
    (hU : ∀ᶠ τ : ℝ in 𝓝[>] 0, U τ 0 = 2 ∧ IsMMScheme (fun _ : ℝ ↦ (0 : EReal)) τ (U τ)) :
    TendstoUniformlyOn (fun τ ↦ piecewiseConstant τ (U τ)) (fun _ : ℝ ↦ (2 : ℝ))
      (𝓝[>] (0 : ℝ)) (Icc 0 0) :=
  tendstoUniformlyOn_piecewiseConstant_of_finiteEnergy (fun _ ↦ by simp)
    lowerSemicontinuous_const le_rfl zeroWeak zeroFlow (subset_univ _) (by simp [dom])
    le_rfl U hU

#print axioms mm_flow_envelope_bounds
#print axioms mmEnvelopeScale_bounds
#print axioms mmEnvelopeGap_tendsto
#print axioms mmEnvelopeGap_nonneg
#print axioms mmEnvelopeGap_le_flowEnergyDrop
#print axioms mmFlowDisplacement_nonneg
#print axioms mmFlowEnergyDrop_nonneg
#print axioms mmNodeRadius_nonneg
#print axioms mmStepBudget_nonneg
#print axioms finiteEnergy_constant_error_of_grid_le
#print axioms finiteEnergy_constant_error
#print axioms finiteEnergy_constant_error_any_step
#print axioms finiteEnergy_node_energy_loss
#print axioms finiteEnergy_step_length
#print axioms finiteEnergy_piecewise_uniform_littleO
#print axioms tendstoUniformlyOn_piecewiseConstant_of_finiteEnergy
#print axioms exactScale_neg_two_lt_half
#print axioms exactScale_zero_lambda
#print axioms long_step_short_horizon
#print axioms singleton_horizon

end FiniteEnergyConstantChecks

namespace EVIPaper.FiniteEnergyChecks

open Sec2 Sec5

/-- The full-interpolant statement includes time zero without a positive horizon. -/
theorem zero_time_error {X : Type*} [PseudoMetricSpace X] {τ : ℝ}
    {U : ℕ → X} {u : ℝ → X} (hu : IsGeodesicInterpolant τ U u) :
    dist (u 0) (piecewiseConstant τ U 0) = 0 := by
  simp only [hu.eq_zero, piecewiseConstant, zero_div, Nat.ceil_zero, dist_self]

/-- Both parameterizations match exactly at every closed right grid endpoint. -/
theorem grid_node_error {X : Type*} [PseudoMetricSpace X] {τ : ℝ} (hτ : 0 < τ)
    {U : ℕ → X} {u : ℝ → X} (hu : IsGeodesicInterpolant τ U u) (n : ℕ) :
    dist (u (((n + 1 : ℕ) : ℝ) * τ))
      (piecewiseConstant τ U (((n + 1 : ℕ) : ℝ) * τ)) = 0 := by
  obtain ⟨γ, hγ, hγu⟩ := hu n
  have he : u (((n + 1 : ℕ) : ℝ) * τ) = U (n + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, hγ.2.2] using hγu 1 one_mem_unit
  rw [piecewiseConstant_node hτ U (n + 1), he, dist_self]

/-- A partial interpolant with zero segments gives no initial-value constraint;
this is why its finite-horizon error theorem explicitly requires T > 0. -/
theorem partial_zero_horizon_missing_initial :
    IsGeodesicInterpolantUpTo 1 0 (fun _ : ℕ ↦ (0 : ℝ)) (fun _ : ℝ ↦ 1) ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠ (fun _ : ℕ ↦ (0 : ℝ)) 0 := by
  exact ⟨fun _ hn ↦ False.elim (Nat.not_lt_zero _ hn), by norm_num⟩

#check @Sec2.finiteEnergy_mm_convergence
#check @Sec5.MeasureInterface.cp_main_finiteEnergy
#print axioms IsGeodesicInterpolant.exists_step_bound
#print axioms FiniteEnergyMMConvergence.eventually_uniform
#print axioms quarterRateModulus_tendsto
#print axioms mmCombinedError_tendsto
#print axioms finiteEnergy_geodesic_error
#print axioms Sec2.finiteEnergy_mm_convergence
#print axioms finiteEnergy_geodesic_error_upTo
#print axioms Sec5.MeasureInterface.exists_scheme_interpolant
#print axioms Sec5.MeasureInterface.finiteEnergy_mm_convergence
#print axioms Sec5.MeasureInterface.cp_main_finiteEnergy
#print axioms zero_time_error
#print axioms grid_node_error
#print axioms partial_zero_horizon_missing_initial

end EVIPaper.FiniteEnergyChecks

namespace EVIPaper

open MeasureTheory Set Sec2

theorem critical_moreau_negMass_at_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] :
    moreauYosida (fun ν : HKMeasure X ↦ ((-((ν.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal))
      (1 / 2) (⟨0⟩ : HKMeasure X) = 0 := by
  let : Nonempty (HKMeasure X) := ⟨⟨0⟩⟩
  rw [moreauYosida_of_ne_zero _ (by norm_num)]
  have h (ν : HKMeasure X) :
      mmFunctional (fun v : HKMeasure X ↦ ((-((v.toFiniteMeasure : Measure X) univ).toReal : ℝ) : EReal))
        (1 / 2) (⟨0⟩ : HKMeasure X) ν = 0 := by
    rw [mmFunctional, HKMeasure.dist_eq_hkDistance, hkDistance_zero_left_sq, ← EReal.coe_add]
    norm_num
  simp only [h, ciInf_const]

#print axioms critical_moreau_negMass_at_zero

end EVIPaper

namespace EVIPaper.FiniteEnergyChecks

open Filter Set Sec2
open scoped Topology

/-- The zero-time identity uses the printed flow domain and allows two distinct initial data. -/
theorem distinct_starts_at_zero {X : Type*} [MetricSpace X] {φ : X → EReal} {lam τ : ℝ}
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S)
    (U : ℕ → X) {x : X} (hx : x ∈ closure (dom φ)) :
    dist (S 0 x) (piecewiseConstant τ U 0) = dist x (U 0) := by
  simp [hS.map_zero x hx, piecewiseConstant]

/-- The error term printed in (2.30) tends to zero locally uniformly for equal starts. -/
theorem printed_error_bound_uniform {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hlam : lam ≤ 0)
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S) {x : X} (hx : x ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun τ t ↦
      let k := (⌈t / τ⌉₊ : ℝ) * τ
      10 * (τ * k) ^ (1 / 4 : ℝ) * Real.exp (-6 * lam * k) *
        Real.sqrt ((φ x).toReal - (moreauYosida φ
          (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * k), Real.exp (lam * r)) x).toReal))
      (fun _ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (Icc 0 T) :=
  tendstoUniformlyOn_mmGridError hbot hlsc hlam hS subset_closure hx hT

#print axioms distinct_starts_at_zero
#print axioms printed_error_bound_uniform

end EVIPaper.FiniteEnergyChecks
