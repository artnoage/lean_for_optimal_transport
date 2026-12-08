module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import EVIPaper.Found.G.Geodesic

/-!
# Small affine isometries of the hyperbolic upper half-plane

Each pair of points determines the unique affine isometry with positive
scale carrying the first to the second. Hyperbolic geodesics have
Lipschitz complex coordinates on the unit interval.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Metric EVIPaper.Sec2
open scoped UpperHalfPlane Topology NNReal

/-- Parameters of the affine motion with positive scale and real translation. -/
abbrev HyperbolicMotion := {p : ℝ × ℝ // 0 < p.1}

/-- The identity motion has scale one and translation zero. -/
def identityMotion : HyperbolicMotion := ⟨(1,0),one_pos⟩

/-- The upper half-plane isometry sending z to az+b. -/
noncomputable def hyperbolicMotion (g : HyperbolicMotion) (z : ℍ) : ℍ :=
  g.1.2 +ᵥ ((⟨g.1.1,g.2⟩ : {a : ℝ // 0 < a}) • z)

theorem isometry_hyperbolicMotion (g : HyperbolicMotion) : Isometry (hyperbolicMotion g) :=
  (UpperHalfPlane.isometry_real_vadd g.1.2).comp (UpperHalfPlane.isometry_pos_mul ⟨g.1.1,g.2⟩)

theorem hyperbolicMotion_identity (z : ℍ) : hyperbolicMotion identityMotion z = z := by
  apply UpperHalfPlane.coe_injective
  simp [hyperbolicMotion,identityMotion,UpperHalfPlane.coe_pos_real_smul]

theorem continuous_hyperbolicMotion (z : ℍ) : Continuous (fun g ↦ hyperbolicMotion g z) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun g : HyperbolicMotion ↦ (g.1.2 : ℂ) + g.1.1 • (z : ℂ))
  fun_prop

theorem hyperbolicMotion_geodesic (g : HyperbolicMotion) {c : ℝ → ℍ} (hc : IsGeodesic c) :
    IsGeodesic (fun t ↦ hyperbolicMotion g (c t)) := by
  constructor
  intro s hs t ht
  simpa only [(isometry_hyperbolicMotion g).dist_eq] using hc.dist_eq s hs t ht

/-- Scale and translation of a possible collision, in the coordinates of the two particles. -/
noncomputable def collisionParameter (p : ℂ × ℂ) : ℝ × ℝ :=
  (p.2.im/p.1.im,p.2.re-(p.2.im/p.1.im)*p.1.re)

theorem parameter_of_collision {g : HyperbolicMotion} {z w : ℍ} (h : hyperbolicMotion g z = w) :
    g.1 = collisionParameter ((z:ℂ),(w:ℂ)) := by
  have hi := congrArg UpperHalfPlane.im h
  have hr := congrArg UpperHalfPlane.re h
  simp only [hyperbolicMotion,UpperHalfPlane.vadd_im,UpperHalfPlane.pos_real_im] at hi
  simp only [hyperbolicMotion,UpperHalfPlane.vadd_re,UpperHalfPlane.pos_real_re] at hr
  have a : g.1.1 = w.im/z.im := (eq_div_iff z.im_ne_zero).2 hi
  apply Prod.ext a
  change g.1.2 = w.re-(w.im/z.im)*z.re
  rw [← a]
  linarith only [hr]

/-- A constant-speed hyperbolic segment is Lipschitz in the ordinary complex
coordinates, including vertical and stationary segments. -/
theorem hyperbolic_geodesic_lipschitz_coe {c : ℝ → ℍ} (hc : IsGeodesic c) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ (c t : ℂ)) (Icc 0 1) := by
  let D := dist (c 0) (c 1)
  have hD : 0 ≤ D := dist_nonneg
  have diam (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : dist (c s) (c t) ≤ D := by
    have dt : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩
    rw [hc.dist_eq s hs t ht]
    exact (mul_le_mul_of_nonneg_right dt hD).trans_eq (one_mul D)
  let H := (c 0).im * Real.exp D
  have hH : 0 ≤ H := mul_nonneg (c 0).im_pos.le (Real.exp_pos _).le
  have height (t : ℝ) (ht : t ∈ Icc 0 1) : (c t).im ≤ H :=
    (UpperHalfPlane.im_le_im_mul_exp_dist _ _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (diam t 0 ht zero_mem_unit)) (c 0).im_pos.le)
  refine ⟨⟨H*Real.exp D*D,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs t ht
  let d := dist (c s) (c t)
  have exp_bound : Real.exp d - 1 ≤ Real.exp D * d := calc
    Real.exp d - 1 = Real.exp d * (1-Real.exp (-d)) := by
      rw [mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
    _ ≤ Real.exp d * d := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-d)]) (Real.exp_pos _).le
    _ ≤ Real.exp D * d := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (diam s t hs ht)) dist_nonneg
  have ed : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp dist_nonneg)
  calc
    dist (c s : ℂ) (c t : ℂ) ≤ (c t).im * (Real.exp d - 1) := UpperHalfPlane.dist_coe_le _ _
    _ ≤ H*(Real.exp D*d) := mul_le_mul (height t ht) exp_bound ed hH
    _ = (H*Real.exp D*D)*dist s t := by
      rw [show d = |t-s| * D from hc.dist_eq s hs t ht,Real.dist_eq,abs_sub_comm s t]
      ring

end CurvatureSign.Transport

