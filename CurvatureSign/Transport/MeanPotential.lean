module

public import CurvatureSign.Transport.CouplingInterpolation
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Means of Lipschitz potentials on quadratic Wasserstein space

Finite second moments control the mean of a Lipschitz potential on an unbounded
base. Integration along an optimal coupling gives the same Lipschitz constant
on quadratic Wasserstein space.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows TopologicalSpace
open scoped NNReal

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The expected value of a real particle potential. -/
noncomputable def meanPotential (V : Y → ℝ) (μ : Wasserstein Y 2) : ℝ :=
  ∫ y, V y ∂μ.toProbabilityMeasure.toMeasure

private theorem integrable_of_square (m : ProbabilityMeasure Ω) {f : Ω → ℝ}
    (hf : Measurable f) (h₂ : Integrable (fun p ↦ f p^2) m.toMeasure) : Integrable f m.toMeasure := by
  apply ((integrable_const 1).add h₂).mono' hf.aestronglyMeasurable
  apply ae_of_all
  intro p
  simp only [Pi.add_apply,Real.norm_eq_abs]
  nlinarith only [sq_nonneg (|f p|-1/2),sq_abs (f p)]

variable [BorelSpace Y] [SeparableSpace Y]

theorem integrable_meanPotential {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    (μ : Wasserstein Y 2) : Integrable V μ.toProbabilityMeasure.toMeasure := by
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  have hm : μ.toProbabilityMeasure.map id = μ.toProbabilityMeasure := Subtype.ext Measure.map_id
  have sq := integrable_mapped_radius μ.toProbabilityMeasure measurable_id (hm.symm ▸ μ.hasFiniteMoment) o
  have d := integrable_of_square μ.toProbabilityMeasure (f := fun y ↦ dist y o)
    (by fun_prop) sq
  apply ((integrable_const |V o|).add (d.const_mul (K:ℝ))).mono' hV.continuous.measurable.aestronglyMeasurable
  apply ae_of_all
  intro y
  have B := hV.dist_le_mul y o
  rw [Real.dist_eq] at B
  simp only [Pi.add_apply,Real.norm_eq_abs]
  linarith only [B,abs_sub_abs_le_abs_sub (V y) (V o)]

/-- On any measurable particle representation, the potential integral equals the mean
of the represented law. -/
theorem mapped_meanPotential {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    (m : ProbabilityMeasure Ω) {x : Ω → Y} (hx : Measurable x) {μ : Wasserstein Y 2}
    (law : m.map x = μ.toProbabilityMeasure) :
    Integrable (fun p ↦ V (x p)) m.toMeasure ∧
      ∫ p, V (x p) ∂m.toMeasure = meanPotential V μ := by
  have H := integrable_meanPotential hV μ
  have eq : m.toMeasure.map x = μ.toProbabilityMeasure.toMeasure := congrArg Subtype.val law
  constructor
  · rw [← eq] at H
    exact H.comp_measurable hx
  · rw [← integral_map hx.aemeasurable hV.continuous.measurable.aestronglyMeasurable,eq]
    rfl

variable [CompleteSpace Y]

/-- Lifting a Lipschitz potential to its mean preserves the Lipschitz bound in W₂. -/
theorem meanPotential_lipschitz {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V) :
    LipschitzWith K (meanPotential V) := by
  apply LipschitzWith.of_dist_le_mul
  intro μ ν
  have R := (inferInstance : Fact (RadonSpace Y)).out
  obtain ⟨π,hπ⟩ := exists_mem_optimalPlans R R (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
    μ.toProbabilityMeasure ν.toProbabilityMeasure
  have left : π.map Prod.fst = μ.toProbabilityMeasure := Subtype.ext hπ.1.1
  have right : π.map Prod.snd = ν.toProbabilityMeasure := Subtype.ext hπ.1.2
  obtain ⟨I₁,H₁⟩ := mapped_meanPotential hV π measurable_fst left
  obtain ⟨I₂,H₂⟩ := mapped_meanPotential hV π measurable_snd right
  let d := fun p : Y × Y ↦ dist p.1 p.2
  have hm : Measurable d := measurable_fst.dist measurable_snd
  have I := integrable_mapped_distance π measurable_fst measurable_snd
    (left.symm ▸ μ.hasFiniteMoment) (right.symm ▸ ν.hasFiniteMoment)
  have Id := integrable_of_square π hm I
  have jensen := (strictConvexOn_pow (n := 2) le_rfl).convexOn.map_integral_le
    (μ := π.toMeasure) (by fun_prop) isClosed_Ici (ae_of_all _ fun p ↦ dist_nonneg (x := p.1) (y := p.2))
    Id I
  have cost := (optimal_iff_coupling_cost_eq hπ.1).mp hπ
  have avg : ∫ p, d p ∂π.toMeasure ≤ dist μ ν :=
    (sq_le_sq₀ (integral_nonneg fun _ ↦ dist_nonneg) dist_nonneg).mp (jensen.trans_eq cost)
  rw [Real.dist_eq,← H₁,← H₂,← integral_sub I₁ I₂]
  calc
    _ ≤ ∫ p, |V p.1-V p.2| ∂π.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ p, (K:ℝ)*d p ∂π.toMeasure := integral_mono (I₁.sub I₂).abs (Id.const_mul _)
      (fun p ↦ by simpa only [Real.dist_eq] using hV.dist_le_mul p.1 p.2)
    _ = (K:ℝ)*(∫ p, d p ∂π.toMeasure) := integral_const_mul _ _
    _ ≤ (K:ℝ)*dist μ ν := mul_le_mul_of_nonneg_left avg K.2

end CurvatureSign.Transport
