module

public import CurvatureSign.Complexes.RadialCutoff
public import EVIPaper.Sec3.SphericalConvexityScalar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Uniform midpoint bounds for the cutoff and the zero collar

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3
open scoped NNReal ContDiff

variable {X : Type*} [MetricSpace X]

/-- A Lipschitz derivative controls the symmetric second difference, including
coincident endpoints. The factor 1/4 suffices by the two mean value estimates. -/
private theorem scalar_midpoint_defect {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {H : ℝ≥0} (hH : LipschitzWith H (deriv f)) (a b : ℝ) :
    |f ((a+b)/2) - (f a+f b)/2| ≤ (H:ℝ)*(b-a)^2/4 := by
  have ordered (x y : ℝ) (hxy : x < y) :
      |f ((x+y)/2) - (f x+f y)/2| ≤ (H:ℝ)*(y-x)^2/4 := by
    let m := (x+y)/2
    have hxm : x < m := by dsimp [m]; linarith
    have hmy : m < y := by dsimp [m]; linarith
    obtain ⟨u,hu,eu⟩ := exists_deriv_eq_slope f hxm hf.continuous.continuousOn hf.differentiableOn
    obtain ⟨v,hv,ev⟩ := exists_deriv_eq_slope f hmy hf.continuous.continuousOn hf.differentiableOn
    have eu' := (eq_div_iff (sub_ne_zero.mpr hxm.ne')).mp eu
    have ev' := (eq_div_iff (sub_ne_zero.mpr hmy.ne')).mp ev
    have hUV := hH.dist_le_mul u v
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hu.2,hv.1] : u-v ≤ 0)] at hUV
    have hfull := hUV.trans (mul_le_mul_of_nonneg_left
      (show -(u-v) ≤ y-x by linarith [hu.1,hv.2]) H.coe_nonneg)
    calc
      _ = |(deriv f u - deriv f v)*((y-x)/4)| := by
        congr 1
        change f m - (f x+f y)/2 = _
        dsimp only [m] at eu' ev' ⊢
        linarith only [eu', ev']
      _ ≤ ((H:ℝ)*(y-x))*((y-x)/4) := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (y-x)/4)]
        exact mul_le_mul_of_nonneg_right hfull (by linarith)
      _ = _ := by ring
  rcases lt_trichotomy a b with h | rfl | h
  · exact ordered a b h
  · simp [← two_mul]
  · have hh := ordered b a h
    rwa [add_comm b a, add_comm (f b) (f a), ← neg_sub b a, neg_sq] at hh

/-- At the midpoint of a cone chord the squared radius is the average squared
radius minus one quarter of the squared chord length. This gives a quadratic
bound on the midpoint defect of the scalar cutoff. -/
theorem squaredRadiusBump_chord_defect {r : ℝ} (hr : 0 < r) :
    ∃ E : ℝ≥0, ∀ {a b m d : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ 4*r → b ≤ 4*r →
      |a-b| ≤ d → m^2 = (a^2+b^2)/2-d^2/4 →
      |squaredRadiusBump hr (m^2) -
        (squaredRadiusBump hr (a^2)+squaredRadiusBump hr (b^2))/2| ≤ (E:ℝ)*d^2 := by
  let f : ℝ → ℝ := squaredRadiusBump hr
  have hf : ContDiff ℝ 2 f := (squaredRadiusBump hr).contDiff
  have hc : HasCompactSupport f := (squaredRadiusBump hr).hasCompactSupport
  obtain ⟨P,hP⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
  obtain ⟨H,hH⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc.deriv hd one_ne_zero
  let E : ℝ≥0 := ⟨((P:ℝ)+(H:ℝ)*(8*r)^2)/4, by positivity⟩
  refine ⟨E, fun {a b m d} ha hb ha4 hb4 hab hm ↦ ?_⟩
  have hsq : |b^2-a^2| ≤ (8*r)*d := by
    rw [show b^2-a^2 = (a+b)*(b-a) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb), abs_sub_comm b a]
    exact mul_le_mul (by linarith) hab (abs_nonneg _) (by positivity)
  have hj := scalar_midpoint_defect (hf.differentiable (by norm_num)) hH (a^2) (b^2)
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) hsq 2
  rw [sq_abs] at hsquare
  have hHsq := mul_le_mul_of_nonneg_left hsquare H.coe_nonneg
  have hPmid := hP.dist_le_mul (m^2) ((a^2+b^2)/2)
  rw [Real.dist_eq, Real.dist_eq, show m^2-(a^2+b^2)/2 = -(d^2/4) by linarith,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ d^2/4)] at hPmid
  change |f (m^2)-(f (a^2)+f (b^2))/2| ≤ (((P:ℝ)+(H:ℝ)*(8*r)^2)/4)*d^2
  calc
    _ ≤ |f (m^2)-f ((a^2+b^2)/2)| + |f ((a^2+b^2)/2)-(f (a^2)+f (b^2))/2| :=
      abs_sub_le _ _ _
    _ ≤ _ := by linarith only [hPmid,hj,hHsq]

/-- A continuous potential vanishing from radius 3r needs its midpoint bound
only between endpoints in the 4r-ball. The zero collar propagates it to every
constant-speed geodesic, with the squared speed appearing in the conclusion. -/
theorem cutoff_semiconvex_of_midpoints {o : X} {r : ℝ} (hr : 0 < r) {U : X → ℝ}
    (hc : Continuous U) (hz : ∀ x, 3*r ≤ dist x o → U x = 0) {K : ℝ≥0}
    (hmid : ∀ {a b : X} {β : ℝ → X}, IsGeodesicBetween β a b →
      a ∈ Metric.ball o (4*r) → b ∈ Metric.ball o (4*r) →
      U (β (1/2)) ≤ (U a+U b)/2 + (K:ℝ)/8*dist a b^2)
    {γ : ℝ → X} (hγ : IsGeodesic γ) (u : ℝ) (hu : u ∈ Icc 0 1) :
    U (γ u) ≤ (1-u)*U (γ 0)+u*U (γ 1)+(K:ℝ)/2*u*(1-u)*dist (γ 0) (γ 1)^2 := by
  let D := dist (γ 0) (γ 1)
  have hD : 0 ≤ D := dist_nonneg
  let F (t : ℝ) := U (γ t)+(K:ℝ)/2*D^2*t^2
  have cont : ContinuousOn F (Icc 0 1) :=
    (hc.comp_continuousOn hγ.continuousOn).add (continuousOn_const.mul (continuousOn_id.pow 2))
  have cv : ConvexOn ℝ (Icc 0 1) F := by
    apply SHKCharacterisation.convexOn_Icc_of_local_midpoint cont
    intro t ht
    have hden : 0 < 2*(D+1) := by positivity
    refine ⟨r/(2*(D+1)), div_pos hr hden, fun h hh ha hb ↦ ?_⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    have hmove : h*D < r/2 := by linarith only [(lt_div_iff₀ hden).mp hh.2,hh.1]
    have left := hγ.dist_eq (t-h) ha t ht'
    have right := hγ.dist_eq (t+h) hb t ht'
    rw [show t-(t-h)=h by ring, abs_of_pos hh.1] at left
    rw [show t-(t+h)= -h by ring, abs_neg, abs_of_pos hh.1] at right
    change dist (γ (t-h)) (γ t) = h*D at left
    change dist (γ (t+h)) (γ t) = h*D at right
    have hU : U (γ t) ≤ (U (γ (t-h))+U (γ (t+h)))/2+(K:ℝ)/8*(2*h*D)^2 := by
      by_cases htball : dist (γ t) o ≤ 7*r/2
      · have ha' : γ (t-h) ∈ Metric.ball o (4*r) := Metric.mem_ball.mpr (by
          linarith only [dist_triangle (γ (t-h)) (γ t) o,left,htball,hmove])
        have hb' : γ (t+h) ∈ Metric.ball o (4*r) := Metric.mem_ball.mpr (by
          linarith only [dist_triangle (γ (t+h)) (γ t) o,right,htball,hmove])
        have H := hmid ((IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb) ha' hb'
        have hd := hγ.dist_eq (t-h) ha (t+h) hb
        rw [show t+h-(t-h)=2*h by ring, abs_of_pos (by linarith only [hh.1])] at hd
        simpa only [show t-h+1/2*(t+h-(t-h))=t by ring, hd] using H
      · have atLeft : 3*r ≤ dist (γ (t-h)) o := by
          have H := dist_triangle (γ t) (γ (t-h)) o
          rw [dist_comm (γ t) (γ (t-h)),left] at H
          linarith
        have atRight : 3*r ≤ dist (γ (t+h)) o := by
          have H := dist_triangle (γ t) (γ (t+h)) o
          rw [dist_comm (γ t) (γ (t+h)),right] at H
          linarith
        rw [hz _ (by linarith),hz _ atLeft,hz _ atRight]
        positivity
    dsimp only [F]
    linarith only [hU]
  have H := cv.2 zero_mem_unit one_mem_unit (sub_nonneg.mpr hu.2) hu.1
    (by ring : 1-u+u=1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, F, zero_pow (by decide : 2 ≠ 0),
    one_pow, add_zero] at H
  change U (γ u) ≤ (1-u)*U (γ 0)+u*U (γ 1)+(K:ℝ)/2*u*(1-u)*D^2
  linarith only [H]

end CurvatureSign
