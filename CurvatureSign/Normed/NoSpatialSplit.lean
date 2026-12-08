module

public import CurvatureSign.Normed.ExactAngleObstruction

/-!
# Failure of the spatial and nearly-straight hypotheses on every ball

The affine chain has zero turn at every scale. Its deficit is bounded
below by a positive constant times the step duration, while the length
of the two arms is twice the duration times the speed.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Filter Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped Topology NNReal

private theorem near_of_spatial {X : Type*} [MetricSpace X] {B : Set X} {φ : X → EReal}
    {lam r L KA KG C : ℝ} {back : X → X → ℝ → X} {A G : X → X → ℝ}
    (H : SpatialSplitOn B φ lam back A G r L KA KG C) :
    NearlyStraightSplitOn B φ lam back A G r L KA KG := by
  refine ⟨H.toSpatialSplitData,?_⟩
  intro ε hε
  have hc : 0 < C+1 := by linarith only [H.C_nonneg]
  refine ⟨1, ε/(C+1),zero_lt_one,div_pos hε hc,?_⟩
  intro a ha x hx b hb w hw hxa hxb ζ η hζ eζ hη eη hlen _ ht
  have bound := H.angle a ha x hx b hb w hw hxa hxb ζ η hζ eζ hη eη
  let t := Real.sqrt (DeltaSq (back x a) ζ)
  let S := dist x a+dist x b
  have h₁ : C*t ≤ (C+1)*t := by linarith only [Real.sqrt_nonneg (DeltaSq (back x a) ζ)]
  have h₂ : (C+1)*t ≤ ε*S := by
    calc
      _ ≤ (C+1)*(ε/(C+1)*S) := mul_le_mul_of_nonneg_left ht hc.le
      _ = _ := by field_simp [hc.ne']
  exact max_le (mul_nonneg hε.le hlen.le) (by linarith only [bound,h₁,h₂])

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]

/-- Every spatial split and every nearly-straight split fails on every
positive-radius ball in a non-Euclidean smooth strictly convex plane, for
the affine energy at any of its nonpositive convexity moduli. -/
theorem affine_no_spatial_or_nearlyStraight_split (hdim : Module.finrank ℝ V = 2)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0) (hne : ¬ InnerProductSpaceable V)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    (x₀ : V) {R : ℝ} (hR : 0 < R) {lam : ℝ} (hlam : lam ≤ 0)
    (back : V → V → ℝ → V) (A G : V → V → ℝ) (r L KA KG C : ℝ) :
    (¬ SpatialSplitOn (Metric.ball x₀ R) (affineEnergy l) lam back A G r L KA KG C) ∧
    (¬ NearlyStraightSplitOn (Metric.ball x₀ R) (affineEnergy l) lam back A G r L KA KG) := by
  suffices hn : ¬ NearlyStraightSplitOn (Metric.ball x₀ R) (affineEnergy l) lam back A G r L KA KG from
    ⟨fun H ↦ hn (near_of_spatial H),hn⟩
  intro H
  let v := affineVelocity l
  have hv : v ≠ 0 := by
    intro h
    have Hd := hasFDerivAt_halfNormSq_velocity l smooth
    change HasFDerivAt halfNormSq l v at Hd
    rw [h] at Hd
    exact hl (Hd.unique hasFDerivAt_halfNormSq_zero)
  obtain ⟨w,hw,d,hd,W⟩ := fixed_observer_exact_angle_obstruction hdim l hl hne smooth x₀ hR
  let K : ℝ≥0 := ⟨L,H.L_nonneg⟩
  have lip : LipschitzOnWith K (A w) (Metric.ball x₀ R) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, abs_sub_comm]
    exact (H.lip w hw x hx y hy).1
  obtain ⟨x,hx,steps⟩ := W (A w) K lip
  let ε := d/(2*‖v‖+1)
  have he : 0 < ε := div_pos hd (by positivity)
  have heq : ε*(2*‖v‖+1) = d := div_mul_cancel₀ _ (by positivity)
  obtain ⟨q,θ,hq,hθ,near⟩ := H.near ε he
  have hc : Continuous (fun h : ℝ ↦ 2*h*‖v‖) := by fun_prop
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, 2*h*‖v‖ < min r q :=
    (hc.continuousAt.eventually_lt continuousAt_const
      (by simpa using lt_min H.r_pos hq : 2*(0:ℝ)*‖v‖ < min r q)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,sample,shr⟩ := (steps.and small).exists
  obtain ⟨hh,ha,hb,_,_,angle⟩ := sample
  let a := x-h • v
  let b := x+h • v
  have la : dist x a = h*‖v‖ := by simp [a,norm_smul,Real.norm_of_nonneg hh.le]
  have lb : dist x b = h*‖v‖ := by simp [b,dist_eq_norm,norm_smul,Real.norm_of_nonneg hh.le]
  have lenpos := mul_pos hh (norm_pos_iff.mpr hv)
  have hra : dist x a ≤ r := by rw [la]; linarith only [lt_of_lt_of_le shr (min_le_left r q),lenpos]
  have hrb : dist x b ≤ r := by rwa [lb, ← la]
  have hlen : 0 < dist x a+dist x b := by rw [la,lb]; linarith only [lenpos]
  have hlenq : dist x a+dist x b ≤ q := by rw [la,lb]; linarith only [lt_of_lt_of_le shr (min_le_right r q)]
  let ζ := straightArm x (h • v)
  let η := straightArm x (w-x)
  have hζ := straightArm_between x (h • v)
  have hη : IsGeodesicBetween η x w := by simpa [η] using straightArm_between x (w-x)
  have eζ := endpointInequality_mono (affineEnergy_convex_along l hζ.1).endpointInequality hlam
  have eη := endpointInequality_mono (affineEnergy_convex_along l hη.1).endpointInequality hlam
  obtain ⟨turn,ders,pair⟩ := angle (back x a) ζ η (H.back_between x hx a ha hra) hζ hη
  have nearbound := near a ha x hx b hb w hw hra hrb ζ η hζ eζ hη eη hlen hlenq
    (by rw [turn,Real.sqrt_zero]; exact mul_nonneg hθ.le hlen.le)
  unfold spatialDeficit at nearbound
  have upper := (le_max_right _ _).trans nearbound
  rw [la,lb] at upper
  have strict : ε*(h*‖v‖+h*‖v‖) < h*d := by
    calc
      _ < h*(ε*(2*‖v‖+1)) := by nlinarith only [mul_pos hh he]
      _ = h*d := by rw [heq]
  linarith only [upper,strict,pair,ders]

end CurvatureSign.Normed

