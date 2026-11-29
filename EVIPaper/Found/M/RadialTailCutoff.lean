module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# Lipschitz cutoffs of outer mass

The cutoff is zero on the closed inner region `g ≤ ρ/2` and one on the closed outer region
`ρ ≤ g`. The height can be the distance from an ambient center after inclusion of a
subdomain. The center need not belong to the subdomain.

Author: codex.
-/

@[expose] public section

namespace EVIPaper

open Set Filter Topology MeasureTheory Metric
open scoped NNReal BoundedContinuousFunction

variable {X Y : Type*}

/-- The linear radial cutoff with transition between heights `ρ / 2` and `ρ`. -/
noncomputable def radialTailCutoff (ρ : ℝ) (g : X → ℝ) (x : X) : ℝ :=
  min 1 (max 0 (2 * g x / ρ - 1))

theorem radialTailCutoff_nonneg (ρ : ℝ) (g : X → ℝ) (x : X) : 0 ≤ radialTailCutoff ρ g x :=
  le_min zero_le_one (le_max_left _ _)

theorem radialTailCutoff_le_one (ρ : ℝ) (g : X → ℝ) (x : X) : radialTailCutoff ρ g x ≤ 1 :=
  min_le_left _ _

/-- The cutoff vanishes at and below the inner radius. -/
theorem radialTailCutoff_eq_zero {ρ : ℝ} {g : X → ℝ} {x : X} (hρ : 0 < ρ)
    (hx : g x ≤ ρ / 2) : radialTailCutoff ρ g x = 0 := by
  have h : 2 * g x / ρ ≤ 1 := (div_le_iff₀ hρ).2 (by linarith)
  rw [radialTailCutoff, max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

/-- The cutoff has already reached one at the outer radius. -/
theorem radialTailCutoff_eq_one {ρ : ℝ} {g : X → ℝ} {x : X} (hρ : 0 < ρ)
    (hx : ρ ≤ g x) : radialTailCutoff ρ g x = 1 := by
  have h : 2 ≤ 2 * g x / ρ := (le_div_iff₀ hρ).2 (by linarith)
  exact min_eq_left ((show 1 ≤ 2 * g x / ρ - 1 by linarith).trans (le_max_right _ _))

section Metric

variable [PseudoMetricSpace X] {ρ : ℝ} {g : X → ℝ}

/-- Clipping an affine transform of a 1-Lipschitz height gives the constant `2/ρ`. -/
theorem radialTailCutoff_lipschitzWith (hρ : 0 < ρ) (hg : LipschitzWith 1 g) :
    LipschitzWith (2 / ρ).toNNReal (radialTailCutoff ρ g) := by
  have ha : LipschitzWith (2 / ρ).toNNReal (fun x ↦ 2 * g x / ρ - 1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hscale : 0 ≤ 2 / ρ := by positivity
    rw [Real.dist_eq, show 2 * g x / ρ - 1 - (2 * g y / ρ - 1) = (2 / ρ) * (g x - g y) by ring,
      abs_mul, abs_of_nonneg hscale, Real.coe_toNNReal _ hscale]
    have hxy : |g x - g y| ≤ dist x y := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
    exact mul_le_mul_of_nonneg_left hxy hscale
  exact (ha.const_max 0).const_min 1

/-- The bounded continuous test function for narrow convergence of finite measures. -/
noncomputable def radialTailCutoffBCF (hρ : 0 < ρ) (hg : LipschitzWith 1 g) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radialTailCutoff ρ g)
    (radialTailCutoff_lipschitzWith hρ hg).continuous 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialTailCutoff_nonneg _ _ _)]
      exact radialTailCutoff_le_one _ _ _

@[simp] theorem radialTailCutoffBCF_apply (hρ : 0 < ρ) (hg : LipschitzWith 1 g) (x : X) :
    radialTailCutoffBCF hρ hg x = radialTailCutoff ρ g x := rfl

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The cutoff integral bounds the real mass at or beyond the outer radius, including the
level set `g = ρ`. -/
theorem real_outerMass_le_integral_radialTailCutoff (μ : Measure X) [IsFiniteMeasure μ]
    (hρ : 0 < ρ) (hg : LipschitzWith 1 g) :
    μ.real {x | ρ ≤ g x} ≤ ∫ x, radialTailCutoff ρ g x ∂μ := by
  have hm : MeasurableSet {x | ρ ≤ g x} :=
    measurableSet_le measurable_const hg.continuous.measurable
  rw [← integral_indicator_one hm]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hm)
    ((radialTailCutoffBCF hρ hg).integrable μ)
  intro x
  by_cases hx : x ∈ {x | ρ ≤ g x}
  · rw [indicator_of_mem hx, radialTailCutoffBCF_apply, radialTailCutoff_eq_one hρ hx]
  · rw [indicator_of_notMem hx]
    exact radialTailCutoff_nonneg _ _ _

/-- Integration of the cutoff is continuous in the narrow topology on finite measures. -/
theorem continuous_integral_radialTailCutoff (hρ : 0 < ρ) (hg : LipschitzWith 1 g) :
    Continuous (fun μ : FiniteMeasure X ↦ ∫ x, radialTailCutoff ρ g x ∂μ) :=
  FiniteMeasure.continuous_integral_boundedContinuousFunction (radialTailCutoffBCF hρ hg)

/-- The integrals of the cutoff converge along every narrowly convergent family. -/
theorem tendsto_integral_radialTailCutoff (hρ : 0 < ρ) (hg : LipschitzWith 1 g)
    {ι : Type*} {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ ∫ x, radialTailCutoff ρ g x ∂(μs i)) l
      (𝓝 (∫ x, radialTailCutoff ρ g x ∂μ)) :=
  ((continuous_integral_radialTailCutoff hρ hg).tendsto μ).comp hμ

/-- A pulled-back distance can use a center anywhere in an ambient metric space. The outer
set is the preimage of the complement of the open ball. -/
theorem real_preimage_compl_ball_le_integral_radialTailCutoff [PseudoMetricSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : LipschitzWith 1 f)
    (o : Y) (hρ : 0 < ρ) :
    μ.real (f ⁻¹' (ball o ρ)ᶜ) ≤ ∫ x, radialTailCutoff ρ (fun y ↦ dist (f y) o) x ∂μ := by
  have hheight : LipschitzWith 1 (fun x ↦ dist (f x) o) := by
    simpa only [one_mul, Function.comp_def] using (LipschitzWith.dist_left o).comp hf
  have heq : f ⁻¹' (ball o ρ)ᶜ = {x | ρ ≤ dist (f x) o} := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_ball, not_lt, mem_ofPred_eq]
  rw [heq]
  exact real_outerMass_le_integral_radialTailCutoff μ hρ hheight

/-- In the original space the outer mass is that of the complement of the open ball. -/
theorem real_compl_ball_le_integral_radialTailCutoff (μ : Measure X) [IsFiniteMeasure μ]
    (o : X) (hρ : 0 < ρ) :
    μ.real (ball o ρ)ᶜ ≤ ∫ x, radialTailCutoff ρ (fun y ↦ dist y o) x ∂μ :=
  real_preimage_compl_ball_le_integral_radialTailCutoff μ LipschitzWith.id o hρ

end Metric

variable [MeasurableSpace X] {ρ : ℝ} {g : X → ℝ}

/-- Concentration on the closed inner height region makes the cutoff integral vanish.
This assertion also applies to measures of infinite total mass. -/
theorem integral_radialTailCutoff_eq_zero_of_ae (μ : Measure X) (hρ : 0 < ρ)
    (hinner : ∀ᵐ x ∂μ, g x ≤ ρ / 2) : (∫ x, radialTailCutoff ρ g x ∂μ) = 0 :=
  integral_eq_zero_of_ae (hinner.mono fun _ hx ↦ radialTailCutoff_eq_zero hρ hx)

/-- Concentration on the preimage of a closed ambient ball suffices, also when its center
is outside the image of the map. -/
theorem integral_radialTailCutoff_eq_zero_of_preimage_closedBall [PseudoMetricSpace Y]
    (μ : Measure X) (f : X → Y) (o : Y) (hρ : 0 < ρ)
    (hinner : μ (f ⁻¹' (closedBall o (ρ / 2))ᶜ) = 0) :
    (∫ x, radialTailCutoff ρ (fun y ↦ dist (f y) o) x ∂μ) = 0 :=
  integral_radialTailCutoff_eq_zero_of_ae μ hρ (ae_iff.mpr hinner)

/-- A measure carried by the closed half-radius ball has zero cutoff integral. -/
theorem integral_radialTailCutoff_eq_zero_of_closedBall [PseudoMetricSpace X] (μ : Measure X)
    (o : X) (hρ : 0 < ρ) (hinner : μ (closedBall o (ρ / 2))ᶜ = 0) :
    (∫ x, radialTailCutoff ρ (fun y ↦ dist y o) x ∂μ) = 0 :=
  integral_radialTailCutoff_eq_zero_of_preimage_closedBall μ id o hρ hinner

/-- The topological-support formulation on a space where the measure has conull support. -/
theorem integral_radialTailCutoff_eq_zero_of_support_subset_closedBall [PseudoMetricSpace X]
    [HereditarilyLindelofSpace X] (μ : Measure X) (o : X) (hρ : 0 < ρ)
    (hs : μ.support ⊆ closedBall o (ρ / 2)) :
    (∫ x, radialTailCutoff ρ (fun y ↦ dist y o) x ∂μ) = 0 := by
  have hmem : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  exact integral_radialTailCutoff_eq_zero_of_ae μ hρ (hmem.mono fun _ hx ↦ hs hx)

end EVIPaper
