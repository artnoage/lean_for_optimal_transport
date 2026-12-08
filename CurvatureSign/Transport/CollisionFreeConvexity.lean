module

public import CurvatureSign.Transport.SeparatedParticles
public import CurvatureSign.Transport.GeodesicRigidity
public import EVIPaper.Sec3.SphericalConvexityScalar

/-!
# Displacement convexity along collision-free empirical interpolations

Local optimality and uniqueness identify the short Wasserstein segments.
Subtracting the quadratic time correction and applying the real local
midpoint criterion gives the endpoint estimate over the full interval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {ι Y : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

/-- The law of finitely many constant-speed particles is continuous in W₂,
also through collisions and times of nonoptimal label matching. -/
theorem continuousOn_label_curve (m : ProbabilityMeasure ι) {c : ι → ℝ → Y} (hc : ∀ i, IsGeodesic (c i)) :
    ContinuousOn (fun s : ℝ ↦ labelLaw m (fun i ↦ c i s)) (Icc 0 1) := by
  let Q := labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1)
  have hQ : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  suffices H : LipschitzOnWith ⟨Real.sqrt Q,Real.sqrt_nonneg _⟩
      (fun s : ℝ ↦ labelLaw m (fun i ↦ c i s)) (Icc 0 1) from H.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs u hu
  change dist (labelLaw m (fun i ↦ c i s)) (labelLaw m (fun i ↦ c i u)) ≤ Real.sqrt Q * dist s u
  rw [Real.dist_eq,abs_sub_comm s u]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hQ,sq_abs,mul_comm Q]
  exact (wasserstein_sq_le_particle_cost m (measurable_of_finite _) (measurable_of_finite _)
    (μ := labelLaw m (fun i ↦ c i s)) (ν := labelLaw m (fun i ↦ c i u)) rfl rfl).trans_eq
    (labelCost_subinterval m hc hs hu)

variable [GeodesicSpace Y] (C : CAT0On (univ : Set Y))

omit [CompleteSpace Y] in
/-- The interpolation of a short or long label coupling recovers the
particle law at the affine time of the subinterval. -/
theorem labelChord_subinterval (m : ProbabilityMeasure ι) {c : ι → ℝ → Y} (hc : ∀ i, IsGeodesic (c i))
    {s u : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (t : unitInterval) :
    couplingChord C (labelPlan_mem m (fun i ↦ c i s) (fun i ↦ c i u)) t =
      labelLaw m (fun i ↦ c i (s+(t:ℝ)*(u-s))) := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change ((m : Measure ι).map (fun i ↦ (c i s,c i u))).map (couplingPoint t) = (m : Measure ι).map _
  rw [Measure.map_map (measurable_couplingPoint C t) (measurable_of_finite _)]
  apply Measure.map_congr
  exact ae_of_all _ fun i ↦ cat0_chord_unique C (baseChord_between (c i s) (c i u))
    ((IsGeodesicBetween.of_isGeodesic (hc i)).restrict hs hu) t.2

include C in
/-- A finite continuous weakly displacement-convex energy obeys the
full-cost endpoint inequality on every collision-free finite particle
interpolation, for any common probability weights and any real modulus. -/
theorem energy_on_collision_free_labels (m : ProbabilityMeasure ι) {c : ι → ℝ → Y} (hc : ∀ i, IsGeodesic (c i))
    (hf : ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ c i t))
    {φ : Wasserstein Y 2 → ℝ} (hcont : Continuous φ) {lam : ℝ}
    (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam) (t : unitInterval) :
    φ (labelLaw m (fun i ↦ c i t)) ≤ (1-(t:ℝ))*φ (labelLaw m (fun i ↦ c i 0)) +
      (t:ℝ)*φ (labelLaw m (fun i ↦ c i 1)) -
      lam/2*(t:ℝ)*(1-(t:ℝ))*labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1) := by
  let μ := fun s : ℝ ↦ labelLaw m (fun i ↦ c i s)
  let Q := labelCost m (fun i ↦ c i 0) (fun i ↦ c i 1)
  let G := fun s : ℝ ↦ φ (μ s) - lam/2*Q*s^2
  obtain ⟨ε,hε,short⟩ := collision_free_local_matching m hc hf
  have convex : ConvexOn ℝ (Icc 0 1) G := by
    apply EVIPaper.Sec3.SHKCharacterisation.convexOn_Icc_of_local_midpoint
      ((hcont.comp_continuousOn (continuousOn_label_curve m hc)).sub (by fun_prop))
    intro s _
    refine ⟨ε/2,by positivity,?_⟩
    intro h hh hlo hhi
    have close : |(s+h)-(s-h)| < ε := by
      rw [abs_of_nonneg (by linarith [hh.1])]
      linarith [hh.2]
    obtain ⟨ho,huq,_⟩ := short (s-h) hlo (s+h) hhi close
    let θ : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    have B := energy_on_unique_coupling C hφ (hμ := EReal.coe_lt_top _) (hν := EReal.coe_lt_top _) ho huq θ
    rw [labelChord_subinterval C m hc hlo hhi θ,labelPlan_real_cost,labelCost_subinterval m hc hlo hhi] at B
    have center : s-h+(θ:ℝ)*((s+h)-(s-h)) = s := by dsimp [θ]; ring
    rw [center] at B
    simp only [EReal.toReal_coe,EReal.coe_le_coe_iff] at B
    change φ (μ s) ≤ (1-1/2)*φ (μ (s-h))+(1/2)*φ (μ (s+h))-lam/2*(1/2)*(1-1/2)*(((s+h)-(s-h))^2*Q) at B
    change φ (μ s)-lam/2*Q*s^2 ≤ (φ (μ (s-h))-lam/2*Q*(s-h)^2+(φ (μ (s+h))-lam/2*Q*(s+h)^2))/2
    linarith only [B]
  have H := convex.2 (x := (0:ℝ)) zero_mem_unit (y := (1:ℝ)) one_mem_unit
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring : 1-(t:ℝ)+(t:ℝ)=1)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,G,one_pow] at H
  change φ (μ t) ≤ (1-(t:ℝ))*φ (μ 0)+(t:ℝ)*φ (μ 1)-lam/2*(t:ℝ)*(1-(t:ℝ))*Q
  linarith only [H]

omit [CompleteSpace Y] in
/-- Moving a finite coupling by the base interpolation amounts to moving
each label by that same interpolation. -/
theorem couplingChord_labelPlan (m : ProbabilityMeasure ι) (x y : ι → Y) (t : unitInterval) :
    couplingChord C (labelPlan_mem m x y) t = labelLaw m (fun i ↦ baseChord (x i) (y i) t) := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change ((m : Measure ι).map (fun i ↦ (x i,y i))).map (couplingPoint t) = (m : Measure ι).map _
  rw [Measure.map_map (measurable_couplingPoint C t) (measurable_of_finite _)]
  rfl

/-- The all-coupling inequality of the manuscript for a collision-free
empirical plan, expressed using the actual integral against that plan. -/
theorem energy_on_collision_free_labelPlan (m : ProbabilityMeasure ι) (x y : ι → Y)
    (hf : ∀ t ∈ Icc 0 1, Function.Injective (fun i ↦ baseChord (x i) (y i) t))
    {φ : Wasserstein Y 2 → ℝ} (hcont : Continuous φ) {lam : ℝ}
    (hφ : MSConvex (fun μ ↦ (φ μ : EReal)) lam) (t : unitInterval) :
    φ (couplingChord C (labelPlan_mem m x y) t) ≤ (1-(t:ℝ))*φ (labelLaw m x)+(t:ℝ)*φ (labelLaw m y)-
      lam/2*(t:ℝ)*(1-(t:ℝ))*(∫ p, dist p.1 p.2^2 ∂(labelPlan m x y : Measure (Y × Y))) := by
  have B := energy_on_collision_free_labels C m (fun i ↦ (baseChord_between (x i) (y i)).1) hf hcont hφ t
  have h₀ : (fun i ↦ baseChord (x i) (y i) 0) = x := funext fun i ↦ (baseChord_between (x i) (y i)).2.1
  have h₁ : (fun i ↦ baseChord (x i) (y i) 1) = y := funext fun i ↦ (baseChord_between (x i) (y i)).2.2
  rw [h₀,h₁] at B
  rwa [couplingChord_labelPlan,labelPlan_real_cost]

end CurvatureSign.Transport

