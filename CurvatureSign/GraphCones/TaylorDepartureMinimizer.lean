module

public import CurvatureSign.GraphCones.TaylorDeparture

/-!
# Exact departure step from the added Taylor sector

The global Lipschitz bound places any improving proximal competitor in
the three sectors incident at the foot. The two possible unfolded squares
then prove global minimality there.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

theorem departure_exact_at {d τ L : ℝ} (hτ : 0 < τ) (hsmall : τ*(1+E.n) < d)
    (hL : 0 ≤ L) (hlip : ∀ p q, |E.energy p-E.energy q| ≤ L*dist p q)
    (hlocal : 2*(τ*E.speed)+2*τ*L < d) :
    IsMMStep (fun y ↦ (E.energy y : EReal)) τ (E.departureAnchor d τ) (E.foot d) := by
  let n := E.n
  let a := E.departureAnchor d τ
  let x := E.foot d
  let z : ℂ := ⟨d-τ,τ*n⟩
  have hn : 0 ≤ τ*n := mul_nonneg hτ.le (E.slope_pos 2).le
  have hback : τ*n < d-τ := by dsimp only [n]; linarith only [hsmall]
  have hd : 0 < d := by linarith only [hτ,hn,hback]
  have hz : z.arg ∈ Icc 0 (π/4) := quarter_arg hn hback
  have hax : dist a x = τ*E.speed := (dist_comm _ _).trans (E.departure_lengths hτ hsmall).1
  have hax₂ : dist a x^2 = τ^2*(1+n^2) := by rw [hax,mul_pow,E.speed_sq]
  have hx : E.energy x = -d := E.foot_energy hd.le
  intro y
  simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff]
  change E.energy x+dist a x^2/(2*τ) ≤ E.energy y+dist a y^2/(2*τ)
  by_contra! hcomp
  have hnear := proximal_competitor_distance hL hlip hτ hcomp.le
  rw [hax] at hnear
  let u := baseWithDefault E.pole y
  let r := radius y
  have hr : 0 ≤ r := radius_nonneg y
  have hy : rayPoint u r = y := rayPoint_coords E.pole y
  have hθ : dist E.pole u < π/2 := E.near_foot_angle hd (hnear.trans_lt hlocal)
  have hden : 0 < 2*τ := by linarith only [hτ]
  have hscaled : 2*τ*E.energy y + dist a y^2 < 2*τ*(-d)+τ^2*(1+n^2) := by
    have h : (dist a y^2-dist a x^2)/(2*τ) < E.energy x-E.energy y := by
      rw [sub_div]; linarith only [hcomp]
    rw [hx,hax₂,div_lt_iff₀ hden] at h
    linarith only [h]
  obtain ho | ⟨s,hs,hh⟩ := E.near_pole_cases u (hθ.trans E.obtuse)
  · let U := r*cos (dist E.pole u)
    let V := r*sin (dist E.pole u)
    have hdist : dist a y^2 = (d-τ-U)^2+(τ*n+V)^2 := by
      rw [← hy]
      exact E.high_old_sq ho hθ.le hz hr
    have hval : -U ≤ E.energy y := by
      rw [E.energy_coords E.pole y]
      have h := mul_le_mul_of_nonneg_left (E.old_profile_lower ho) hr
      change r*(-cos (dist E.pole u)) ≤ r*E.profile u at h
      simpa only [mul_neg] using h
    have hv : 0 ≤ V := mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi dist_nonneg
      (by linarith only [hθ,pi_pos]))
    rw [hdist] at hscaled
    linarith only [hscaled,mul_le_mul_of_nonneg_left hval hden.le,sq_nonneg (d-U),sq_nonneg V,mul_nonneg hn hv]
  · let v := polar s r
    have hv : v ∈ closedSector E.l := polar_mem_closedSector E.lt_pi.le hr hs
    have hvy : E.highPoint v = y := by
      change (E.G.linkEdge e23).chart (polar s r) = y
      rw [(E.G.linkEdge e23).chart_polar hr ⟨hs.1,hs.2.trans E.lt_pi.le⟩]
      exact (congrArg (fun w ↦ rayPoint w r) hh.symm).trans hy
    have hdist := E.high_sq (E.quarter_mem hz) hv
    change dist a (E.highPoint v)^2 = (d-τ-v.re)^2+(τ*n-v.im)^2 at hdist
    rw [← hvy,E.high_energy hv,hdist] at hscaled
    linarith only [hscaled,sq_nonneg (d-v.re),sq_nonneg v.im]

end CurvatureSign.GraphCone.TaylorPotential
