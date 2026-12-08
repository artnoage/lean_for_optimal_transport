module

public import CurvatureSign.Transport.FiniteMatching
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite approximation of quadratic Wasserstein laws

A nearest-point approximation of the identity has finite range and squared
error bounded by the squared distance to its first site. The same finite
labels approximate every Lipschitz observable in quadratic Wasserstein distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows TopologicalSpace
open scoped ENNReal NNReal Topology

local infixr:25 " →ₛ " => SimpleFunc

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SeparableSpace Z]

/-- Approximate each point by one of finitely many sites, including the anchor. -/
noncomputable def finiteQuantizer (o : Z) (n : ℕ) : Z →ₛ Z :=
  SimpleFunc.approxOn id measurable_id univ o (mem_univ _) n

theorem tendsto_finiteQuantizer (o p : Z) :
    Tendsto (fun n ↦ finiteQuantizer o n p) atTop (𝓝 p) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ o) (by simp)

theorem dist_finiteQuantizer_le (o p : Z) (n : ℕ) :
    dist (finiteQuantizer o n p) p ≤ dist p o := by
  have B := SimpleFunc.edist_approxOn_le (f := id) measurable_id (mem_univ o) p n
  simpa only [finiteQuantizer, id_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
    dist_comm o p] using B

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Weights of the finitely many cells of a simple function. -/
noncomputable def rangeWeights (m : ProbabilityMeasure Ω) (q : Ω →ₛ Z) :
    ProbabilityMeasure q.range :=
  m.map fun x ↦ (⟨q x, q.mem_range_self x⟩ : q.range)

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]

omit [MetricSpace Z] [BorelSpace Z] [SeparableSpace Z] [MetricSpace Y] [BorelSpace Y] [SeparableSpace Y] in
/-- Evaluating an observable on the cells gives its original quantized law. -/
theorem map_rangeWeights (m : ProbabilityMeasure Ω) (q : Ω →ₛ Z) {F : Z → Y} (hF : Measurable F) :
    (rangeWeights m q).map (fun i ↦ F i.val) = m.map (fun x ↦ F (q x)) := by
  let label := fun x ↦ (⟨q x, q.mem_range_self x⟩ : q.range)
  let value := fun i : q.range ↦ F i.val
  have hl : Measurable label := q.measurable.subtype_mk
  have hv : Measurable value := hF.comp measurable_subtype_coe
  apply Subtype.ext
  change ((m : Measure Ω).map label).map value = (m : Measure Ω).map (value ∘ label)
  exact Measure.map_map hv hl

/-- The expected squared error of a Lipschitz observable tends to zero
whenever the particle law has a finite second moment. -/
theorem integral_quantizer_error_tendsto (m : ProbabilityMeasure Z) (o : Z)
    (I : Integrable (fun p ↦ dist p o ^ 2) (m : Measure Z)) {K : ℝ≥0} {F : Z → Y}
    (hF : LipschitzWith K F) :
    Tendsto (fun n ↦ ∫ p, dist (F (finiteQuantizer o n p)) (F p) ^ 2 ∂(m : Measure Z))
      atTop (𝓝 0) := by
  let D := fun n p ↦ dist (F (finiteQuantizer o n p)) (F p) ^ 2
  have meas (n : ℕ) : Measurable (D n) :=
    ((hF.continuous.measurable.comp (finiteQuantizer o n).measurable).dist
      hF.continuous.measurable).pow_const (2 : ℕ)
  have bound (n : ℕ) (p : Z) : ‖D n p‖ ≤ (K : ℝ)^2 * dist p o ^ 2 := by
    change ‖dist _ _ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_sq, ← mul_pow]
    apply pow_le_pow_left₀ dist_nonneg
    exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (dist_finiteQuantizer_le o p n) K.2)
  have lim (p : Z) : Tendsto (fun n ↦ D n p) atTop (𝓝 0) := by
    have L := (hF.continuous.tendsto p).comp (tendsto_finiteQuantizer o p)
    simpa only [D, Function.comp_def, dist_self, zero_pow (by decide : 2 ≠ 0)] using
      (L.dist (tendsto_const_nhds (x := F p))).pow 2
  have T := tendsto_integral_of_dominated_convergence (fun p ↦ (K : ℝ)^2 * dist p o ^ 2)
    (fun n ↦ (meas n).aestronglyMeasurable) (I.const_mul _)
    (fun n ↦ ae_of_all _ (bound n)) (ae_of_all _ lim)
  simpa only [integral_zero] using T

variable [CompleteSpace Y]

/-- One finite quantization of the particle space works for each Lipschitz
observable, with the original cell weights. -/
theorem tendsto_quantized_law (m : ProbabilityMeasure Z) (o : Z)
    (I : Integrable (fun p ↦ dist p o ^ 2) (m : Measure Z)) {K : ℝ≥0} {F : Z → Y}
    (hF : LipschitzWith K F) {μ : Wasserstein Y 2} (hμ : m.map F = μ.toProbabilityMeasure) :
    Tendsto (fun n ↦ labelLaw (rangeWeights m (finiteQuantizer o n)) (fun i ↦ F i.val))
      atTop (𝓝 μ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have T := integral_quantizer_error_tendsto m o I hF
  filter_upwards [T.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn
  let q := finiteQuantizer o n
  have B := wasserstein_sq_le_particle_cost m (hF.continuous.measurable.comp q.measurable)
    hF.continuous.measurable (μ := labelLaw (rangeWeights m q) (fun i ↦ F i.val))
    (map_rangeWeights m q hF.continuous.measurable).symm hμ
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp (B.trans_lt hn)

end CurvatureSign.Transport
