/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.NarrowContinuity
import EVIPaper.Inst.Sec2.HKMeasure
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace ScratchE7S3

open EVIPaper MeasureTheory Filter Set PhysicalCone
open scoped Topology NNReal ENNReal

-- 1. Check Mathlib declarations referenced by codex and Portmanteau:
#check @MeasureTheory.LevyProkhorov.instPseudoMetricSpaceFiniteMeasure
#check @MeasureTheory.LevyProkhorov.eq_convergenceInDistribution
#check (inferInstance : TopologicalSpace.MetrizableSpace (ProbabilityMeasure ℝ))
#check @MeasureTheory.exists_null_frontier_thickening
#check @MeasureTheory.FiniteMeasure.limsup_measure_closed_le_of_tendsto

-- 2. Verify instance synthesis failure on standard FiniteMeasure ℝ as reported by codex:
/--
error: failed to synthesize
  TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth TopologicalSpace.MetrizableSpace (FiniteMeasure ℝ)

/--
error: failed to synthesize
  TopologicalSpace.SeparableSpace (FiniteMeasure ℝ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth TopologicalSpace.SeparableSpace (FiniteMeasure ℝ)

-- 3. Kernel-check the elementary scalar-weight HK bound for ANY probability measure P:
theorem hkDistance_smul_sub_sq_le {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (P : FiniteMeasure X) [IsProbabilityMeasure (P : Measure X)] (a b : ℝ≥0) :
    hkDistance ⟨a • P⟩ ⟨b • P⟩ ^ 2 ≤ |(a : ℝ) - (b : ℝ)| := by
  wlog hab : a ≤ b generalizing a b
  · rw [hkDistance_comm, abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hb : b • P = a • P + (b - a) • P := by
    rw [← add_smul, add_tsub_cancel_of_le hab]
  have hmass : (((b - a) • P : FiniteMeasure X) : Measure X) univ = ((b - a : ℝ≥0) : ℝ≥0∞) := by
    simp
  calc
    hkDistance ⟨a • P⟩ ⟨b • P⟩ ^ 2
      = hkDistance ⟨a • P + 0⟩ ⟨a • P + (b - a) • P⟩ ^ 2 := by rw [add_zero, hb]
    _ ≤ hkDistance ⟨a • P⟩ ⟨a • P⟩ ^ 2 + hkDistance ⟨0⟩ ⟨(b - a) • P⟩ ^ 2 :=
      hkDistance_sq_add_le ⟨a • P⟩ ⟨a • P⟩ ⟨0⟩ ⟨(b - a) • P⟩
    _ = ((b : ℝ) - (a : ℝ)) := by
      rw [hkDistance_self, zero_pow two_ne_zero, zero_add, hkDistance_zero_left_sq, hmass,
        ENNReal.coe_toReal, NNReal.coe_sub hab]
    _ ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]

-- 4. Kernel-check the concentration bound to a point mass on a small ball:
theorem hkDistance_pointMass_le_of_support_ball {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (σ : FiniteMeasure X) (x₀ : X) {r : ℝ} (hr : 0 ≤ r)
    (hsupp : (σ : Measure X) {x | r < dist x x₀} = 0) :
    hkDistance ⟨σ⟩ ⟨σ.mass • FiniteMeasureOps.pointMass x₀⟩ ^ 2 ≤ r ^ 2 * (σ.mass : ℝ) := by
  let f : X → PhysicalCone X × PhysicalCone X := fun x ↦ (unitLift x, unitLift x₀)
  have hf : Measurable f := measurable_unitLift.prodMk measurable_const
  have hadm : AdmissiblePlan ⟨σ⟩ ⟨σ.mass • FiniteMeasureOps.pointMass x₀⟩ (σ.map f) := by
    constructor
    · simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, ite_true,
        Measure.map_map measurable_fst hf, Function.comp_def, homogeneousMarginal_unitLift]
    · have hconst : (σ : Measure X).map (fun _ ↦ unitLift x₀) =
          ((σ.mass • FiniteMeasureOps.pointMass x₀ : FiniteMeasure X) : Measure X).map unitLift := by
        ext s hs
        rw [Measure.map_apply measurable_const hs, Measure.map_apply measurable_unitLift hs]
        change (σ : Measure X) ((fun _ : X ↦ unitLift x₀) ⁻¹' s) =
          ((σ.mass : ℝ≥0∞) • Measure.dirac x₀) (unitLift ⁻¹' s)
        rw [Measure.smul_apply, Measure.dirac_apply' x₀ (measurable_unitLift hs)]
        by_cases hmem : unitLift x₀ ∈ s
        · simp [hmem, ← FiniteMeasure.ennreal_mass]
        · simp [hmem]
      simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false, Measure.map_map measurable_snd hf, Function.comp_def, hconst,
        homogeneousMarginal_unitLift]
  have hcost : conePlanCost (σ.map f) ≤ ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ := by
    calc
      conePlanCost (σ.map f) ≤ ∫⁻ x, cost (unitLift x) (unitLift x₀) ∂(σ : Measure X) :=
        lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2) hf.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (r ^ 2) ∂(σ : Measure X) := by
        apply lintegral_mono_ae
        have hae : ∀ᵐ x ∂(σ : Measure X), dist x x₀ ≤ r := by
          rw [ae_iff]; simpa only [not_le] using hsupp
        filter_upwards [hae] with x hx
        apply ENNReal.ofReal_le_ofReal
        have hcos : 1 - min (dist x x₀) Real.pi ^ 2 / 2 ≤ Real.cos (min (dist x x₀) Real.pi) :=
          Real.one_sub_sq_div_two_le_cos
        have hmin : min (dist x x₀) Real.pi ≤ r := (min_le_left _ _).trans hx
        have hmin_nn : 0 ≤ min (dist x x₀) Real.pi := le_min dist_nonneg Real.pi_pos.le
        have hsq : min (dist x x₀) Real.pi ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hmin_nn, abs_of_nonneg hr]; exact hmin)
        dsimp [costSq, unitLift, positive]
        linarith
      _ = ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ := by simp
  have hle := hkCostInf_le_cost hadm |>.trans hcost
  have hfin : ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hle
  simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r), ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using hreal

end ScratchE7S3
