module

public import CurvatureSign.Metric.StepCredits
public import CurvatureSign.GraphCones.Apex
public import EVIPaper.Found.G.PhysicalConeRadialLaw
public import EVIPaper.Found.G.TwoRadiusCost
public import EVIPaper.Sec2.MS.DiniExtendedObservers

/-!
# Ordinary upper Dini defect and the discrete arrival inequality

For chords with a nonpositive defect the exact step retains the full
quadratic gain. On a cone an apical anchor or chord endpoint has zero defect.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X]

/-- Ordinary chord defect in the girth-rate theorem, with the upper Dini
derivative taken through positive times at zero. -/
noncomputable def ordinaryDefect (a : X) (γ : ℝ → X) : EReal :=
  upperRightDini (fun t ↦ Fsq a (γ t)) 0 -
    ((Fsq a (γ 1) - Fsq a (γ 0) - dist (γ 0) (γ 1) ^ 2 / 2 : ℝ) : EReal)

theorem dini_Fsq_eq_neg_initialDescent (a : X) (γ : ℝ → X) :
    upperRightDini (fun t ↦ Fsq a (γ t)) 0 = -metricInitialDescent a γ := by
  unfold upperRightDini metricInitialDescent
  rw [← EReal.limsup_neg]
  congr 1
  ext t
  simp only [zero_add, Pi.neg_apply, ← EReal.coe_neg, ← neg_div, neg_sub]

/-- Nonpositive ordinary defect pays the arrival increment and the full
half squared step length. The observer chord need only be endpoint admissible. -/
theorem arrival_of_nonpositive_defect {φ : X → EReal} {lam τ : ℝ} {a x w : X}
    {γ : ℝ → X} (hbot : NeverBot φ) (hτ : 0 < τ) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (hstep : IsMMStep φ τ a x) (hγ : IsGeodesicBetween γ x w)
    (hadm : EndpointInequality φ lam γ) (hdefect : ordinaryDefect a γ ≤ 0) :
    Fsq w x - Fsq w a + dist a x ^ 2 / 2 + lam * τ * Fsq w x ≤
      τ * ((φ w).toReal - (φ x).toReal) := by
  rw [ordinaryDefect, EReal.sub_nonpos, dini_Fsq_eq_neg_initialDescent,
    EReal.neg_le, hγ.2.1, hγ.2.2, ← EReal.coe_neg] at hdefect
  have hcap := l_descent hbot hτ hx hγ.2.1 (S := univ) (fun _ _ ↦ mem_univ _)
    (fun y _ ↦ hstep y) (fun t ht ↦ by
      simpa only [hγ.2.1, hγ.2.2] using hadm (hγ.2.1 ▸ hx) (hγ.2.2 ▸ hw) t ht)
  have h := EReal.coe_le_coe_iff.mp (hdefect.trans hcap)
  unfold Fsq at h ⊢
  rw [dist_comm w a, dist_comm x a] at h
  linarith only [h]

/-- The exact endpoint quadratic along a chord gives a vanishing upper Dini
defect, without any smoothness assumption outside the unit interval. -/
theorem ordinaryDefect_eq_zero_of_quadratic {a x w : X} {γ : ℝ → X}
    (h₀ : γ 0 = x) (h₁ : γ 1 = w)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, Fsq a (γ t) =
      (1 - t) * Fsq a x + t * Fsq a w - t * (1 - t) * dist x w ^ 2 / 2) :
    ordinaryDefect a γ = 0 := by
  let B := Fsq a w - Fsq a x - dist x w ^ 2 / 2
  have hc : ContinuousAt (fun t : ℝ ↦ B + t * dist x w ^ 2 / 2) 0 := by fun_prop
  have hlim : Tendsto (fun t : ℝ ↦ B + t * dist x w ^ 2 / 2) (𝓝[>] 0) (𝓝 B) := by
    simpa only [zero_mul, zero_div, add_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hquot : Tendsto (fun t : ℝ ↦ (Fsq a (γ t) - Fsq a x) / t) (𝓝[>] 0) (𝓝 B) := by
    apply hlim.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    rw [hq t ⟨ht.1.le, ht.2⟩, eq_div_iff ht.1.ne']
    dsimp [B]
    ring
  have hd : upperRightDini (fun t ↦ Fsq a (γ t)) 0 = (B : EReal) := by
    simp only [upperRightDini, zero_add, h₀]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp hquot).limsup_eq
  rw [ordinaryDefect, hd, h₀, h₁, ← EReal.coe_sub]
  simp [B]

namespace GraphCone

open EVIPaper.PhysicalCone
open scoped NNReal

variable {Γ : Type*} [MetricSpace Γ]

/-- Half squared distance to any anchor is the exact Euclidean quadratic
along each radial segment, also when the link is empty or a point is apical. -/
theorem Fsq_scale (a w : PhysicalCone Γ) {t : ℝ} (ht : 0 ≤ t) :
    Fsq a (scale t w) = (1-t) * Fsq a apex + t * Fsq a w -
      t*(1-t)*radius w^2/2 := by
  have h := costSq_scale_two (⟨t, ht⟩ : ℝ≥0) 1 w a
  simp only [NNReal.coe_one, scale_one, mul_one, one_pow, one_mul,
    ← PhysicalCone.dist_sq] at h
  change dist (scale t w) a ^ 2 + t * (radius w ^ 2 + radius a ^ 2) =
    t * dist w a ^ 2 + t ^ 2 * radius w ^ 2 + radius a ^ 2 at h
  simp only [Fsq, dist_apex_left]
  linarith only [h]

theorem ordinaryDefect_apex_anchor {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) :
    ordinaryDefect apex γ = 0 := by
  apply ordinaryDefect_eq_zero_of_quadratic rfl rfl
  intro t ht
  simp only [Fsq, dist_apex_right]
  rw [radius_sq_on_segment hγ ht]
  ring

theorem ordinaryDefect_from_apex (a : PhysicalCone Γ) {w : PhysicalCone Γ}
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ apex w) : ordinaryDefect a γ = 0 := by
  apply ordinaryDefect_eq_zero_of_quadratic hγ.2.1 hγ.2.2
  intro t ht
  rw [geodesic_from_apex hγ ht, dist_apex_left, Fsq_scale a w ht.1]

theorem ordinaryDefect_to_apex (a : PhysicalCone Γ) {x : PhysicalCone Γ}
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x apex) : ordinaryDefect a γ = 0 := by
  apply ordinaryDefect_eq_zero_of_quadratic hγ.2.1 hγ.2.2
  intro t ht
  have h := geodesic_from_apex hγ.reverse
    (t := 1-t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  change γ (1-(1-t)) = _ at h
  rw [sub_sub_cancel] at h
  rw [h, Fsq_scale _ _ (sub_nonneg.mpr ht.2), dist_apex_right]
  ring

/-- Discrete half of (e:radial), for every exact step with finite apex
energy. In particular it applies when the modulus is negative. -/
theorem exact_step_radial {φ : PhysicalCone Γ → EReal} {lam τ : ℝ} {a x : PhysicalCone Γ}
    (hbot : NeverBot φ) (hφ : MSConvex φ lam) (hτ : 0 < τ)
    (hx : x ∈ dom φ) (ho : apex ∈ dom φ) (hstep : IsMMStep φ τ a x) :
    radius x ^ 2 / 2 - radius a ^ 2 / 2 + lam * τ * (radius x ^ 2 / 2) +
      dist a x ^ 2 / 2 ≤ τ * ((φ apex).toReal - (φ x).toReal) := by
  obtain ⟨γ, hγ, hadm⟩ := hφ x hx apex ho
  have h := arrival_of_nonpositive_defect hbot hτ hx ho hstep hγ hadm
    (ordinaryDefect_to_apex a hγ).le
  simp only [Fsq, dist_apex_right] at h
  linarith only [h]

/-- Continuous half of (e:radial), in upper right Dini form at every
positive time for a flow given by the integrated EVI. -/
theorem evi_radial {φ : PhysicalCone Γ → EReal} {lam t : ℝ} {u : ℝ → PhysicalCone Γ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hu : IsEVISolution φ lam u)
    (ho : apex ∈ dom φ) (ht : 0 < t) :
    upperRightDini (fun s ↦ 1 / 2 * radius (u s) ^ 2) t +
      ((lam / 2 * radius (u t) ^ 2 : ℝ) : EReal) ≤
      (((φ apex).toReal - (φ (u t)).toReal : ℝ) : EReal) := by
  rw [upperRightDini_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simpa only [dist_apex_right] using (hu.isEVISolutionDini hbot hlsc).evi apex ho t ht

end GraphCone
end CurvatureSign
