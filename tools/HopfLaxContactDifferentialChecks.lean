/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxContactDifferential
import EVIPaper.Found.E.HopfLaxCutoffGradient
import EVIPaper.Found.G.ContactDifferentialSymmetry
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! codex. Checks of the R5.5 relative differential on the two-site cutoff
example of LMS23 and on constant zero potentials. -/

namespace EVIPaper.HopfLaxContactDifferentialChecks

open Filter MeasureTheory Metric Real Set HopfLaxCutoff
open scoped Topology

private theorem fullDensityAt_of_mem_nhds {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x) :
    FullDensityAt volume S x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hS
  have h : (fun r : ℝ ↦ volume (S ∩ closedBall x r) / volume (closedBall x r)) =ᶠ[𝓝[>] 0]
      fun _ ↦ 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr hlt
    have hsub : closedBall x r ⊆ S := (closedBall_subset_ball hlt).trans hball
    change volume (S ∩ closedBall x r) / volume (closedBall x r) = 1
    rw [inter_eq_right.mpr hsub]
    exact ENNReal.div_self (measure_closedBall_pos volume x hr).ne'
      measure_closedBall_lt_top.ne
  exact (tendsto_congr' h).mpr tendsto_const_nhds

/-- Every point in the open contact segment is in the actual differentiability
set, and its relative differential acts by the derivative of the sine profile. -/
theorem cutoff_differential_on_open_segment {s x : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hx : x ∈ Ioo 0 (π / 2)) :
    x ∈ hopfLaxDifferentiabilitySet volume s initial terminal ∧
    ∀ w : ℝ, hopfLaxContactDifferential s initial terminal x w = w * (cos (2 * x) / (s * (1 - s))) := by
  have hseg : Icc (0 : ℝ) (π / 2) ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hS : hopfLaxContactSet s initial terminal ∈ 𝓝 x :=
    mem_of_superset hseg (segment_subset_contactSet hs hs')
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hsin : HasDerivAt (fun y : ℝ ↦ sin (2 * y) / (2 * s * (1 - s)))
      (cos (2 * x) / (s * (1 - s))) x := by
    convert! hlin.sin.div_const (2 * s * (1 - s)) using 1
    field_simp [hs.ne', (sub_pos.mpr hs').ne']
  have hg : HasDerivAt (hopfLaxContactGradient s initial) (cos (2 * x) / (s * (1 - s))) x :=
    hsin.congr_of_eventuallyEq (by
      filter_upwards [hseg] with y hy
      exact contactGradient_on_segment hs hs' hy)
  have hD : x ∈ hopfLaxDifferentiabilitySet volume s initial terminal :=
    ⟨⟨mem_of_mem_nhds hS, fullDensityAt_of_mem_nhds hS⟩, hg.differentiableAt.differentiableWithinAt⟩
  have hd := eq_of_hasFDerivWithinAt_hopfLaxDensitySet hD.1
    (hasFDerivWithinAt_hopfLaxContactGradient hD) hg.hasFDerivAt.hasFDerivWithinAt
  exact ⟨hD, fun w ↦ DFunLike.congr_fun hd w⟩

/-- At time one half the two relative differentials act by +2 and −2. -/
theorem cutoff_half_time_opposite_signs :
    hopfLaxContactDifferential (1 / 2) initial terminal (π / 6) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
    hopfLaxContactDifferential (1 / 2) initial terminal (π / 3) = (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  have hs : 0 < (1 / 2 : ℝ) := by norm_num
  have hs' : (1 / 2 : ℝ) < 1 := by norm_num
  have h₁ : π / 6 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  have h₂ : π / 3 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  constructor
  · apply ContinuousLinearMap.ext
    intro w
    rw [(cutoff_differential_on_open_segment hs hs' h₁).2, show 2 * (π / 6) = π / 3 by ring,
      cos_pi_div_three]
    norm_num [smul_eq_mul, mul_comm]
  · apply ContinuousLinearMap.ext
    intro w
    rw [(cutoff_differential_on_open_segment hs hs' h₂).2, show 2 * (π / 3) = π - π / 3 by ring,
      cos_pi_sub, cos_pi_div_three]
    norm_num [smul_eq_mul, mul_comm]

private theorem zero_forward {s : ℝ} (hs : 0 < s) : forwardHopfLax s (0 : ℝ → EReal) = 0 := by
  funext x
  change forwardHopfLax s (fun _ : ℝ ↦ (0 : EReal)) x = 0
  rw [forwardHopfLax_const hs]
  change hopfLaxKernel s 1 ((0 : ℝ) : EReal) = 0
  rw [hopfLaxKernel_one_regular hs (by norm_num)]
  simp

/-- Zero endpoint data give the entire line as a differentiability set
and zero as the canonical relative differential at every point. -/
theorem zero_data_differential {s : ℝ} (hs : 0 < s) (hs' : s < 1) (x : ℝ) :
    x ∈ hopfLaxDifferentiabilitySet volume s 0 0 ∧ hopfLaxContactDifferential s 0 0 x = 0 := by
  have hS : hopfLaxContactSet s (0 : ℝ → EReal) 0 = univ := by
    apply eq_univ_of_forall
    intro y
    simp [mem_hopfLaxContactSet, backwardHopfLax, zero_forward hs, zero_forward (sub_pos.mpr hs')]
  have hg : hopfLaxContactGradient s (0 : ℝ → EReal) = 0 := by
    funext y
    simp [hopfLaxContactGradient, zero_forward hs]
  constructor
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [hS]
    · rw [hS]
      exact fullDensityAt_of_mem_nhds univ_mem
    · rw [hg]
      fun_prop
  · simp [hopfLaxContactDifferential, hg, hS]

/-- On the real plane a supporting field cannot have a quarter-turn as its relative
differential at a density point. Pairing the vectors 1 and I gives 1 and −1. -/
theorem quarter_turn_excluded_at_full_density {S : Set ℂ} {x : ℂ} {g : ℂ → ℂ} {f : ℂ → ℝ}
    (hx : FullDensityAt volume S x) (hsupp : ∀ z ∈ S, ∀ y ∈ S, inner ℝ (g z) (y - z) ≤ f y - f z) :
    ¬ HasFDerivWithinAt g (ContinuousLinearMap.mul ℝ ℂ Complex.I) S x := by
  intro hd
  have h := hx.isSymmetric_fderivWithin_of_support hd hsupp (1 : ℂ) Complex.I
  change inner ℝ (Complex.I * 1) Complex.I = inner ℝ (1 : ℂ) (Complex.I * Complex.I) at h
  norm_num [Complex.I_mul_I, inner_neg_right, real_inner_self_eq_norm_sq] at h

#print axioms cutoff_differential_on_open_segment
#print axioms cutoff_half_time_opposite_signs
#print axioms zero_data_differential
#print axioms quarter_turn_excluded_at_full_density

end EVIPaper.HopfLaxContactDifferentialChecks
