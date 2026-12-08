module

public import CurvatureSign.GraphCones.ThetaEnergy
public import CurvatureSign.Metric.StepCredits

/-!
# Two exact proximal minimizers on distinct theta pages

In the page basis the anchor is (τε,0) and each minimizer is (τε,τ).
Every page admits the same planar quadratic lower bound. Completing its
square proves global minimality even against competitors on the other pages.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.ThetaBook

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable (T : ThetaBook)

noncomputable def chartPoint (i : Fin T.m) (a b : ℝ) : T.Cone := (T.edge i).chart (T.vector a b)

noncomputable def anchor (a : ℝ) : T.Cone := rayPoint (.vertex false : T.graph.Point) a

theorem chartPoint_anchor (i : Fin T.m) {a : ℝ} (ha : 0 ≤ a) : T.chartPoint i a 0 = T.anchor a := by
  have hv : T.vector a 0 = polar 0 a := by apply Complex.ext <;> simp [vector]
  rw [chartPoint, hv, (T.edge i).chart_polar ha ⟨le_rfl, pi_pos.le⟩]
  exact congrArg (fun u ↦ rayPoint u a) (T.graph.site_zero i)

theorem vector_arg_interior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (T.vector a b).arg ∈ Ioo 0 T.β := by
  let z := T.vector a b
  have hz : z ∈ closedSector T.β := T.vector_mem ha.le hb.le
  have harg := arg_mem_of_mem_closedSector T.positive hz
  have him : 0 < z.im := mul_pos hb T.sin_pos
  have hcross : 0 < sin T.β * z.re - cos T.β * z.im := by
    change 0 < sin T.β * (a + b * cos T.β) - cos T.β * (b * sin T.β)
    linarith only [mul_pos T.sin_pos ha]
  refine ⟨harg.1.lt_of_ne (fun he ↦ ?_), harg.2.lt_of_ne (fun he ↦ ?_)⟩
  · have h := Complex.norm_mul_sin_arg z
    rw [← he, sin_zero, mul_zero] at h
    exact him.ne' h.symm
  · rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z, he] at hcross
    linarith only [hcross]

theorem chartPoint_ne_of_pages {i j : Fin T.m} (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    T.chartPoint i a b ≠ T.chartPoint j a b := by
  have ht := T.vector_arg_interior ha hb
  have hr : 0 < ‖T.vector a b‖ := norm_pos_iff.mpr (fun he ↦ by
    have h := congrArg Complex.im he
    exact (mul_pos hb T.sin_pos).ne' h)
  let o : T.graph.Point := .vertex false
  intro he
  have hdir := congrArg (baseWithDefault o) he
  simp only [chartPoint, LinkEdge.chart, rayPoint, unitLift, scale_positive hr] at hdir
  change T.graph.site i (T.vector a b).arg = T.graph.site j (T.vector a b).arg at hdir
  rw [T.graph.site_inside i ⟨_, ht⟩, T.graph.site_inside j ⟨_, ht⟩] at hdir
  cases hdir
  exact hij rfl

/-- In the first two pages the terminal form is active strictly near the chosen point. -/
theorem active_at_minimizer {i : Fin T.m} (hi : i.val < 2) {τ ε : ℝ} (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hgap : ε * (T.C + cos T.β) < 1) :
    T.energy (T.chartPoint i (τ*ε) τ) = -component T.β (T.vector (τ*ε) τ) := by
  rw [chartPoint, T.energy_chart i (T.vector_mem (mul_nonneg hτ.le hε) hτ.le),
    planarEnergy, ite_eq_left hi, max_eq_right]
  rw [T.component_vector]
  change T.C * (τ*ε + τ * cos T.β) ≤ _
  linarith only [mul_lt_mul_of_pos_left hgap hτ, congrArg (τ * ·) T.C_cos]

/-- Difference from the minimum of the supporting planar objective equals a square. -/
private theorem complete_square {τ : ℝ} (hτ : 0 < τ) (k : ℝ) (z : ℂ) :
    -component T.β z + dist (T.vector k 0) z ^ 2 / (2*τ) =
    -component T.β (T.vector k τ) + dist (T.vector k 0) (T.vector k τ) ^ 2 / (2*τ) +
      dist (T.vector k τ) z ^ 2 / (2*τ) := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    component, vector, zero_mul, add_zero]
  field_simp [hτ.ne']
  ring

theorem exact_at_page {i : Fin T.m} (hi : i.val < 2) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hgap : ε * (T.C + cos T.β) < 1) :
    IsMMStep (fun y ↦ (T.energy y : EReal)) τ (T.anchor (τ * ε)) (T.chartPoint i (τ*ε) τ) := by
  intro y
  obtain ⟨j, z, hz, rfl⟩ := T.exists_chart y
  have ha := mul_nonneg hτ.le hε
  have h₀ := T.vector_mem ha (le_refl 0)
  have hq := T.vector_mem ha hτ.le
  have d₁ : dist (T.anchor (τ*ε)) (T.chartPoint i (τ*ε) τ) =
      dist (T.vector (τ*ε) 0) (T.vector (τ*ε) τ) := by
    rw [← T.chartPoint_anchor i ha]
    exact (T.edge i).dist_chart T.short.le h₀ hq
  have d₂ : dist (T.anchor (τ*ε)) ((T.edge j).chart z) = dist (T.vector (τ*ε) 0) z := by
    rw [← T.chartPoint_anchor j ha]
    exact (T.edge j).dist_chart T.short.le h₀ hz
  simp only [mmFunctional, ← EReal.coe_add, EReal.coe_le_coe_iff, d₁, d₂,
    T.active_at_minimizer hi hτ hε hgap, T.energy_chart j hz]
  have hc := T.complete_square hτ (τ*ε) z
  linarith only [hc, (T.planar_supports j hz).2, div_nonneg (sq_nonneg (dist (T.vector (τ*ε) τ) z)) (by positivity : 0 ≤ 2*τ)]

/-- One positive choice of ε works at every positive mesh, for the same real-valued energy. -/
theorem two_exact_minimizers :
    ∃ ε > 0, ε * (T.C + cos T.β) < 1 ∧ ∀ τ > 0, ∃ x y : T.Cone, x ≠ y ∧
      IsMMStep (fun z ↦ (T.energy z : EReal)) τ (T.anchor (τ*ε)) x ∧
      IsMMStep (fun z ↦ (T.energy z : EReal)) τ (T.anchor (τ*ε)) y := by
  let ε := (1/2 : ℝ) / (T.C + cos T.β)
  have hε : 0 < ε := div_pos (by norm_num) T.boundary_gap
  have hgap : ε * (T.C + cos T.β) < 1 := by
    rw [show ε * (T.C + cos T.β) = 1/2 from div_mul_cancel₀ _ T.boundary_gap.ne']
    norm_num
  refine ⟨ε, hε, hgap, fun τ hτ ↦ ?_⟩
  let i : Fin T.m := ⟨0, by have := T.pages; omega⟩
  let j : Fin T.m := ⟨1, by have := T.pages; omega⟩
  refine ⟨_, _, T.chartPoint_ne_of_pages (i := i) (j := j) (by intro h; exact Nat.zero_ne_one (congrArg Fin.val h))
    (mul_pos hτ hε) hτ, T.exact_at_page (i := i) (by change 0 < 2; decide) hτ hε.le hgap,
    T.exact_at_page (i := j) (by change 1 < 2; decide) hτ hε.le hgap⟩

/-- For each fixed modulus the shared-curve AGS comparison is impossible at
every positive mesh for which the comparison functional has positive modulus. -/
theorem joint_fails {ν τ : ℝ} {I : Set ℝ} (hτ : 0 < τ) (hI : τ ∈ I) (hpos : 0 < 1/τ+ν) :
    ∃ a x y : T.Cone, x ≠ y ∧
      IsMMStep (fun z ↦ (T.energy z : EReal)) τ a x ∧ IsMMStep (fun z ↦ (T.energy z : EReal)) τ a y ∧
      ¬JointComparisonOn (fun z ↦ (T.energy z : EReal)) ν I a x y := by
  obtain ⟨ε,_,_,hm⟩ := T.two_exact_minimizers
  obtain ⟨x,y,hne,hx,hy⟩ := hm τ hτ
  exact ⟨_,x,y,hne,hx,hy,not_jointComparisonOn_of_two_minimizers (fun z ↦ EReal.coe_ne_bot _)
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) hI hpos hne hx hy⟩

end CurvatureSign.GraphCone.ThetaBook
