/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.FarCut
import Mathlib.Analysis.Real.Pi.Bounds

namespace ScratchFarCutMeasureCheck

open EVIPaper MeasureTheory Set PhysicalCone
open scoped NNReal ENNReal

theorem cone_hk_strictly_increases_on_farCut {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hε1 : (ε : ℝ) < 1) :
    let μ₀ : HKMeasure ℝ := ⟨(1 - ε) • FiniteMeasureOps.pointMass 0 + ε • FiniteMeasureOps.pointMass 2⟩
    let μ : HKMeasure ℝ := ⟨(1 - ε) • FiniteMeasureOps.pointMass 0 + ε • FiniteMeasureOps.pointMass 3⟩
    let μ_cut : HKMeasure ℝ := ⟨(1 - ε) • FiniteMeasureOps.pointMass 0⟩
    hkDistance μ₀ μ ^ 2 ≤ 2 * (ε : ℝ) * (1 - Real.cos 1) ∧
      hkDistance μ₀ μ_cut ^ 2 = (ε : ℝ) ∧
      hkDistance μ₀ μ ^ 2 < hkDistance μ₀ μ_cut ^ 2 := by
  intro μ₀ μ μ_cut
  have h_atoms : hkDistance ⟨ε • FiniteMeasureOps.pointMass (2 : ℝ)⟩
      ⟨ε • FiniteMeasureOps.pointMass (3 : ℝ)⟩ ^ 2 ≤ 2 * (ε : ℝ) * (1 - Real.cos 1) := by
    let σ : FiniteMeasure ℝ := ε • FiniteMeasureOps.pointMass 2
    let τ : FiniteMeasure ℝ := ε • FiniteMeasureOps.pointMass 3
    let f : ℝ → PhysicalCone ℝ × PhysicalCone ℝ := fun x ↦ (unitLift x, unitLift 3)
    have hf : Measurable f := measurable_unitLift.prodMk measurable_const
    have hadm : AdmissiblePlan ⟨σ⟩ ⟨τ⟩ (σ.map f) := by
      constructor
      · simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, ite_true,
          Measure.map_map measurable_fst hf, Function.comp_def, homogeneousMarginal_unitLift]
      · have hconst : (σ : Measure ℝ).map (fun _ ↦ unitLift (3 : ℝ)) = (τ : Measure ℝ).map unitLift := by
          ext s hs
          rw [Measure.map_apply measurable_const hs, Measure.map_apply measurable_unitLift hs]
          change ((ε : ℝ≥0∞) • Measure.dirac (2 : ℝ)) ((fun _ : ℝ ↦ unitLift (3 : ℝ)) ⁻¹' s) =
            ((ε : ℝ≥0∞) • Measure.dirac (3 : ℝ)) (unitLift ⁻¹' s)
          by_cases hm : unitLift (3 : ℝ) ∈ s <;> simp [hm, Measure.dirac_apply' _ (measurable_unitLift hs)]
        simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, Fin.one_eq_zero_iff,
          Nat.reduceEqDiff, ite_false, Measure.map_map measurable_snd hf, Function.comp_def, hconst,
          homogeneousMarginal_unitLift]
    have hcost : conePlanCost (σ.map f) ≤ ENNReal.ofReal (2 * (ε : ℝ) * (1 - Real.cos 1)) := by
      calc
        conePlanCost (σ.map f) ≤ ∫⁻ x, cost (unitLift x) (unitLift 3) ∂(σ : Measure ℝ) :=
          lintegral_map_le (fun p : PhysicalCone ℝ × PhysicalCone ℝ ↦ cost p.1 p.2) hf.aemeasurable
        _ = (ε : ℝ≥0∞) * cost (unitLift (2 : ℝ)) (unitLift (3 : ℝ)) := by
          change (∫⁻ x, cost (unitLift x) (unitLift (3 : ℝ)) ∂((ε : ℝ≥0∞) • Measure.dirac (2 : ℝ))) = _
          rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
        _ ≤ ENNReal.ofReal (2 * (ε : ℝ) * (1 - Real.cos 1)) := by
          have hd23 : min (dist (2 : ℝ) 3) Real.pi = 1 := by
            rw [show dist (2 : ℝ) 3 = 1 by norm_num [Real.dist_eq]]
            exact min_eq_left (by linarith [Real.pi_gt_three])
          have hcs : cost (unitLift (2 : ℝ)) (unitLift (3 : ℝ)) = ENNReal.ofReal (2 * (1 - Real.cos 1)) := by
            dsimp [cost, costSq, unitLift, positive]
            rw [hd23]
            ring_nf
          change (ε : ℝ≥0∞) * cost (unitLift (2 : ℝ)) (unitLift (3 : ℝ)) ≤ _
          rw [hcs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg ε)]
          exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    have hle := (hkCostInf_le_cost hadm).trans hcost
    have hc1 : 0 ≤ 2 * (ε : ℝ) * (1 - Real.cos 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one 1))
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.toReal_ofReal hc1] using hreal
  have h_upper : hkDistance μ₀ μ ^ 2 ≤ 2 * (ε : ℝ) * (1 - Real.cos 1) := by
    calc
      hkDistance μ₀ μ ^ 2
        ≤ hkDistance ⟨(1 - ε) • FiniteMeasureOps.pointMass 0⟩ ⟨(1 - ε) • FiniteMeasureOps.pointMass 0⟩ ^ 2 +
            hkDistance ⟨ε • FiniteMeasureOps.pointMass 2⟩ ⟨ε • FiniteMeasureOps.pointMass 3⟩ ^ 2 :=
          hkDistance_sq_add_le _ _ _ _
      _ ≤ 2 * (ε : ℝ) * (1 - Real.cos 1) := by
          rw [hkDistance_self, zero_pow two_ne_zero, zero_add]
          exact h_atoms
  have h_exact : hkDistance μ₀ μ_cut ^ 2 = (ε : ℝ) := by
    rw [hkDistance_comm]
    have hsep : ∀ x ∈ ({(0 : ℝ)} : Set ℝ), ∀ y ∈ ({(2 : ℝ)} : Set ℝ), Real.pi / 2 ≤ dist x y := by
      intro x hx y hy; subst hx; subst hy; norm_num [Real.dist_eq]; linarith [Real.pi_lt_four]
    have hS : (μ_cut.toFiniteMeasure : Measure ℝ) ({(0 : ℝ)} : Set ℝ)ᶜ = 0 := by
      change (((1 - ε : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) ({(0 : ℝ)} : Set ℝ)ᶜ = 0
      simp
    have hft := hkDistance_farTarget_sq (measurableSet_singleton (0 : ℝ))
      (measurableSet_singleton (2 : ℝ)) hsep μ_cut μ₀ hS
    have hrest : μ₀.toFiniteMeasure.restrict ({(2 : ℝ)} : Set ℝ)ᶜ = μ_cut.toFiniteMeasure := by
      apply FiniteMeasure.toMeasure_injective
      ext s hs
      rw [FiniteMeasure.restrict_measure_eq, Measure.restrict_apply hs]
      change ((((1 - ε : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          (ε : ℝ≥0∞) • Measure.dirac (2 : ℝ) : Measure ℝ)) (s ∩ {2}ᶜ) =
        (((1 - ε : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) s
      by_cases h0 : (0 : ℝ) ∈ s <;>
        simp [h0, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.inter (measurableSet_singleton 2).compl)]
    have hmass2 : ((μ₀.toFiniteMeasure : Measure ℝ) {(2 : ℝ)}).toReal = (ε : ℝ) := by
      change (((((1 - ε : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          (ε : ℝ≥0∞) • Measure.dirac (2 : ℝ) : Measure ℝ)) {(2 : ℝ)}).toReal = _
      simp
    rw [hrest, hkDistance_self, zero_pow two_ne_zero, zero_add, hmass2] at hft
    exact hft
  have hcos : 1 / 2 < Real.cos 1 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])
  refine ⟨h_upper, h_exact, ?_⟩
  rw [h_exact]
  nlinarith

end ScratchFarCutMeasureCheck
