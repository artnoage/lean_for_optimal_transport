module

public import CurvatureSign.GraphCones.ThetaDeparture

/-!
# Exactness of the step from the third page to the observer's foot

Any competitor whose objective is no larger than the one at the foot lies
in a ball where the terminal-ray development applies. In the high page the
objective difference is a squared distance, and on the other pages the
reflected normal gives an additional nonnegative term.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

theorem proximal_competitor_distance {X : Type*} [MetricSpace X] {φ : X → ℝ} {L τ : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ p q, |φ p - φ q| ≤ L*dist p q) (hτ : 0 < τ) {a x y : X}
    (hcomp : φ y + dist a y^2/(2*τ) ≤ φ x + dist a x^2/(2*τ)) :
    dist x y ≤ 2*dist a x + 2*τ*L := by
  have hr := dist_triangle x a y
  rw [dist_comm x a] at hr
  have hφ := (le_abs_self (φ x - φ y)).trans ((hlip x y).trans (mul_le_mul_of_nonneg_left hr hL))
  have hquot : (dist a y^2 - dist a x^2)/(2*τ) ≤ φ x - φ y := by
    rw [sub_div]; linarith only [hcomp]
  have hd := (div_le_iff₀ (by linarith only [hτ] : 0 < 2*τ)).mp hquot
  by_contra! hfar
  have hpos : 0 < dist a x + dist a y := by linarith only [hr,hfar,dist_nonneg (x := a) (y := x),mul_nonneg hτ.le hL]
  have hcontra := mul_pos
    (show 0 < dist a y - dist a x - 2*τ*L by linarith only [hfar,hr]) hpos
  linarith only [hd,hcontra,mul_le_mul_of_nonneg_right hφ (by linarith only [hτ] : 0 ≤ 2*τ)]

namespace GraphCone.ThetaBook

variable (T : ThetaBook)

theorem terminal_half_near_foot (i : Fin T.m) {d : ℝ} (hd : 0 ≤ d) {z : ℂ}
    (hz : z ∈ closedSector T.β) (hnear : dist (T.foot d) ((T.edge i).chart z) < d/2) :
    T.β/2 < z.arg := by
  let r := dist (T.foot d) ((T.edge i).chart z)
  let u := component T.β z
  let v := T.inward z
  have hv : 0 ≤ v := hz.2
  have hs : r^2 = (d-u)^2+v^2 := T.foot_dist_sq_page i hd hz
  have hu : |d-u| ≤ r := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp (by rw [sq_abs,hs]; linarith only [sq_nonneg v])
  have hn : v ≤ r := (sq_le_sq₀ hv dist_nonneg).mp (by rw [hs]; linarith only [sq_nonneg (d-u)])
  have h : v < u := by change r < d/2 at hnear; linarith only [hnear,hu,hn,le_abs_self (d-u)]
  exact T.terminal_reconstruct z ▸ T.terminal_half hv h

theorem departure_exact_at {d τ L : ℝ} (hτ : 0 < τ) (hsmall : τ*(1+T.departureSlope) < d)
    (hL : 0 ≤ L) (hlip : ∀ p q, |T.energy p - T.energy q| ≤ L*dist p q)
    (hlocal : 2*(τ*T.departureSpeed)+2*τ*L < d/2) :
    IsMMStep (fun y ↦ (T.energy y : EReal)) τ (T.departureAnchor d τ) (T.foot d) := by
  let n := T.departureSlope
  let a := T.departureAnchor d τ
  let x := T.foot d
  have hn : 0 ≤ τ*n := mul_nonneg hτ.le T.departureSlope_pos.le
  have hback : τ*n < d-τ := by change τ*(1+n)<d at hsmall; linarith only [hsmall]
  have hd : 0 ≤ d := by linarith only [hn,hback,hτ]
  have hax : dist a x = τ*T.departureSpeed := (dist_comm _ _).trans (T.departure_lengths hτ hsmall).1
  have hx : T.energy x = -d := T.foot_energy hd
  have hax₂ : dist a x^2 = τ^2*(1+n^2) := by rw [hax,mul_pow,T.departureSpeed_sq]
  intro y
  simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff]
  change T.energy x + dist a x^2/(2*τ) ≤ T.energy y + dist a y^2/(2*τ)
  by_contra! hcomp
  have hnear := proximal_competitor_distance hL hlip hτ hcomp.le
  rw [hax] at hnear
  obtain ⟨i,z,hz,rfl⟩ := T.exists_chart y
  let u := component T.β z
  let v := T.inward z
  have hv : 0 ≤ v := hz.2
  have hangle := T.terminal_half_near_foot i hd hz (hnear.trans_lt hlocal)
  have hden : 0 < 2*τ := by linarith only [hτ]
  have hscaled : 2*τ*T.energy ((T.edge i).chart z) + dist a ((T.edge i).chart z)^2 <
      2*τ*(-d) + τ^2*(1+n^2) := by
    have h : (dist a ((T.edge i).chart z)^2-dist a x^2)/(2*τ) < T.energy x - T.energy ((T.edge i).chart z) := by
      rw [sub_div]; linarith only [hcomp]
    rw [hx,hax₂,div_lt_iff₀ hden] at h
    linarith only [h]
  rw [T.energy_chart i hz] at hscaled
  by_cases hi : T.thirdPage = i
  · subst i
    have hz' : dist a ((T.edge T.thirdPage).chart z)^2 = (d-τ-u)^2+(τ*n-v)^2 := by
      change dist ((T.edge T.thirdPage).chart (T.terminalVector (d-τ) (τ*n))) _^2 = _
      rw [T.dist_sq_same _ (T.terminal_mem (hn.trans hback.le) hn) hz,
        (T.terminal_components _ _).1,(T.terminal_components _ _).2]
    rw [T.high_page_energy,hz'] at hscaled
    change 2*τ*(-u+n*v) + _ < _ at hscaled
    linarith only [hscaled,sq_nonneg (d-u),sq_nonneg v]
  · have hb := T.terminal_half hn hback
    have hz' : dist a ((T.edge i).chart z)^2 = (d-τ-u)^2+(τ*n+v)^2 := by
      change dist ((T.edge T.thirdPage).chart (T.terminalVector (d-τ) (τ*n))) _^2 = _
      rw [T.dist_sq_across_terminal hi (T.terminal_mem (hn.trans hback.le) hn) hz
        (by linarith only [hb,hangle]),(T.terminal_components _ _).1,(T.terminal_components _ _).2]
    rw [hz'] at hscaled
    have hs : -u ≤ T.planarEnergy i z := (T.planar_supports i hz).2
    linarith only [hscaled,mul_le_mul_of_nonneg_left hs hden.le,sq_nonneg (d-u),sq_nonneg v,mul_nonneg hn hv]

end GraphCone.ThetaBook
end CurvatureSign
