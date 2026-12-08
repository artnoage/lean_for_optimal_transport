module

public import CurvatureSign.GraphCones.ThetaArms
public import CurvatureSign.GraphCones.ThetaConvexity

/-!
# Distances through the terminal ray of the theta book

The tangential component is measured along the terminal ray. The normal
component is positive inside the page. Unfolding through this ray adds the
two normal components for points on different pages.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalCone

variable (T : ThetaBook)

noncomputable def inward (z : ℂ) : ℝ := sin T.β * z.re - cos T.β * z.im
noncomputable def terminalVector (u v : ℝ) : ℂ := ⟨cos T.β*u + sin T.β*v, sin T.β*u - cos T.β*v⟩

theorem terminal_components (u v : ℝ) :
    component T.β (T.terminalVector u v) = u ∧ T.inward (T.terminalVector u v) = v := by
  unfold terminalVector component inward
  dsimp
  constructor
  · linear_combination u * sin_sq_add_cos_sq T.β
  · linear_combination v * sin_sq_add_cos_sq T.β

theorem terminal_reconstruct (z : ℂ) : T.terminalVector (component T.β z) (T.inward z) = z := by
  apply Complex.ext
  · change cos T.β * (cos T.β*z.re + sin T.β*z.im) + sin T.β * (sin T.β*z.re-cos T.β*z.im) = _
    linear_combination z.re * sin_sq_add_cos_sq T.β
  · change sin T.β * (cos T.β*z.re + sin T.β*z.im) - cos T.β * (sin T.β*z.re-cos T.β*z.im) = _
    linear_combination z.im * sin_sq_add_cos_sq T.β

theorem terminal_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : T.terminalVector u v ∈ closedSector T.β := by
  refine ⟨sub_nonneg.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg T.cos_neg.le hv) (mul_nonneg T.sin_pos.le hu)), ?_⟩
  change 0 ≤ T.inward (T.terminalVector u v)
  rw [(T.terminal_components u v).2]
  exact hv

theorem inward_vector (a b : ℝ) : T.inward (T.vector a b) = a * sin T.β := by
  change sin T.β*(a+b*cos T.β)-cos T.β*(b*sin T.β)=_
  ring

theorem polar_components (z : ℂ) :
    ‖z‖ * cos (T.β - z.arg) = component T.β z ∧ ‖z‖ * sin (T.β - z.arg) = T.inward z := by
  constructor
  · rw [show T.β-z.arg=-(z.arg-T.β) by ring,Real.cos_neg,← component_polar,← eq_polar_arg_norm]
  · rw [sin_sub,inward,← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z]
    ring

theorem terminal_half_of_support {z : ℂ} (hz : z ∈ closedSector T.β) (h : z.re < component T.β z) :
    T.β/2 < z.arg := by
  have ht := arg_mem_of_mem_closedSector T.positive hz
  by_contra! hle
  have hcos := cos_le_cos_of_nonneg_of_le_pi ht.1
    (show T.β-z.arg ≤ π by linarith only [ht.1,T.short]) (show z.arg ≤ T.β-z.arg by linarith)
  have h' := mul_le_mul_of_nonneg_left hcos (norm_nonneg z)
  rw [(T.polar_components z).1,Complex.norm_mul_cos_arg] at h'
  exact h.not_ge h'

theorem terminal_half {u v : ℝ} (hv : 0 ≤ v) (hu : v < u) : T.β/2 < (T.terminalVector u v).arg := by
  have hpos := hv.trans hu.le
  apply T.terminal_half_of_support (T.terminal_mem hpos hv)
  rw [(T.terminal_components u v).1]
  change cos T.β * u + sin T.β * v < u
  linarith only [hu,mul_nonpos_of_nonpos_of_nonneg T.cos_neg.le hpos,
    mul_le_of_le_one_left hv (sin_le_one T.β)]

theorem radius_chart (i : Fin T.m) (z : ℂ) : radius ((T.edge i).chart z) = ‖z‖ := by
  rw [LinkEdge.chart,rayPoint,radius_scale (norm_nonneg z),radius_unitLift,mul_one]

theorem dist_sq_same (i : Fin T.m) {z y : ℂ} (hz : z ∈ closedSector T.β) (hy : y ∈ closedSector T.β) :
    dist ((T.edge i).chart z) ((T.edge i).chart y) ^ 2 =
      (component T.β z - component T.β y)^2 + (T.inward z - T.inward y)^2 := by
  rw [(T.edge i).dist_chart T.short.le hz hy,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,component,inward]
  linear_combination -((z.re-y.re)^2 + (z.im-y.im)^2) * sin_sq_add_cos_sq T.β

private theorem components_norm (z : ℂ) : component T.β z ^ 2 + T.inward z ^ 2 = ‖z‖^2 := by
  rw [← (T.polar_components z).1,← (T.polar_components z).2]
  linear_combination ‖z‖^2 * sin_sq_add_cos_sq (T.β-z.arg)

theorem dist_sq_across_terminal {i j : Fin T.m} (hij : i ≠ j) {z y : ℂ}
    (hz : z ∈ closedSector T.β) (hy : y ∈ closedSector T.β) (hvia : T.β ≤ z.arg + y.arg) :
    dist ((T.edge i).chart z) ((T.edge j).chart y) ^ 2 =
      (component T.β z - component T.β y)^2 + (T.inward z + T.inward y)^2 := by
  have h := theta_cone_dist_sq T.pages T.positive T.short i j
    (arg_mem_of_mem_closedSector T.positive hz) (arg_mem_of_mem_closedSector T.positive hy) (norm_nonneg z) (norm_nonneg y)
  rw [ite_eq_right hij,min_eq_right (by linarith only [hvia]),show 2*T.β-z.arg-y.arg=(T.β-z.arg)+(T.β-y.arg) by ring,cos_add] at h
  have hprod₁ : (‖z‖*cos (T.β-z.arg))*(‖y‖*cos (T.β-y.arg)) = component T.β z*component T.β y := by
    rw [(T.polar_components z).1,(T.polar_components y).1]
  have hprod₂ : (‖z‖*sin (T.β-z.arg))*(‖y‖*sin (T.β-y.arg)) = T.inward z*T.inward y := by
    rw [(T.polar_components z).2,(T.polar_components y).2]
  change dist (rayPoint (T.graph.site i z.arg) ‖z‖) (rayPoint (T.graph.site j y.arg) ‖y‖)^2 = _
  linarith only [h,T.components_norm z,T.components_norm y,hprod₁,hprod₂]

end CurvatureSign.GraphCone.ThetaBook
