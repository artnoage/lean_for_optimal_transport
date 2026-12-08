module

public import CurvatureSign.GraphCones.TaylorDepartureMinimizer

/-!
# Both pure tests fail with one observer on Taylor's full cone

The observer scale is chosen after the ball and the weaker modulus and
before the quadratic allowance and the mesh.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

variable (E : TaylorPotential)

theorem departure_failure_at_scale {R lam σ : ℝ} (hσ : 0 < σ) (hR : 3*σ < R)
    (hsmall : max 0 (-lam)*E.book.normalFactor^2*σ < E.n*E.book.normalFactor) (C : ℝ) :
    let d := σ*E.book.tangentFactor
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      PureTestFailure (fun y ↦ (E.energy y : EReal)) (Metric.ball apex R) observedIncrement lam τ C
        (E.departureAnchor d τ) (E.foot d) (E.departureForward d τ) (E.arrivalPoint false σ) := by
  let d := σ*E.book.tangentFactor
  let V := E.book.normalFactor
  let n := E.n
  let k := E.speed
  let w := E.arrivalPoint false σ
  let ell := max 0 (-lam)
  obtain ⟨L,hL,hLip⟩ := E.energy_lipschitz
  have hd : 0 < d := mul_pos hσ E.book.factors_pos.1
  have hdσ : d ≤ σ := mul_le_of_le_one_right hσ.le E.book.tangentFactor_le_one
  have hn : 0 < n := E.slope_pos 2
  have hk : 0 < k := E.speed_pos
  have hV : 0 < V := E.book.factors_pos.2
  have hC : 0 ≤ 2*|C| *k^2 := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg C)) (sq_nonneg k)
  let D := 1+n+2*k+2*L+2*|C| *k^2
  let m := min d (min σ (σ*n*V/2))
  have hm : 0 < m := lt_min hd (lt_min hσ (half_pos (mul_pos (mul_pos hσ hn) hV)))
  obtain ⟨τ₀,h₀,_,hmesh⟩ := ThetaBook.exists_small_scale one_pos hm D
  refine ⟨τ₀,h₀,fun τ hτ ht ↦ ?_⟩
  have bound {t : ℝ} (ht₀ : 0 ≤ t) (htD : t ≤ D) : t*τ < m :=
    ((mul_le_mul_of_nonneg_left ht.le ht₀).trans (mul_le_mul_of_nonneg_right htD h₀.le)).trans_lt hmesh
  have hgeo : τ*(1+n) < d := by
    rw [mul_comm]
    exact (bound (by linarith only [hn]) (by dsimp only [D]; linarith only [hk,hL,hC])).trans_le (min_le_left _ _)
  have hlocal : 2*(τ*k)+2*τ*L < d := by
    have h := (bound (t := 2*k+2*L) (by linarith only [hk,hL])
      (by dsimp only [D]; linarith only [hn,hC])).trans_le (min_le_left _ _)
    linarith only [h]
  have hshift : τ*k < σ := by
    rw [mul_comm]
    exact (bound hk.le (by dsimp only [D]; linarith only [hn,hk,hL,hC])).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hquad : (2*|C| *k^2)*τ < σ*n*V/2 :=
    (bound hC (by dsimp only [D]; linarith only [hn,hk,hL])).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let x := E.foot d
  let a := E.departureAnchor d τ
  let b := E.departureForward d τ
  obtain ⟨hxa,hxb,hab⟩ := E.departure_lengths hτ hgeo
  change dist x a = τ*k at hxa
  change dist x b = τ*k at hxb
  change dist a b = 2*(τ*k) at hab
  have hstep := E.departure_exact_at hτ hgeo hL hLip hlocal
  have hx : radius x = d := by
    change radius (rayPoint _ d) = d
    rw [rayPoint,radius_scale hd.le,radius_unitLift,mul_one]
  have ha := dist_triangle a x apex
  have hb := dist_triangle b x apex
  rw [dist_apex_right,dist_apex_right,hx,dist_comm a x,hxa] at ha
  rw [dist_apex_right,dist_apex_right,hx,dist_comm b x,hxb] at hb
  have hw : radius w ≤ 2*σ := (E.arrival_radii hσ).2.2.2
  apply PureTestFailure.of_midpoint E.G.finiteMetricLink.cone_geodesic hτ _ hstep (hxa.trans hxb.symm)
    (by change dist a b = dist x a+dist x b; rw [hab,hxa,hxb]; ring)
  · obtain ⟨hF,henergy,hex⟩ := E.departure_increment_exact hσ hτ hgeo
    change Fsq w x = (σ*V)^2/2 at hF
    change E.energy w = E.energy x at henergy
    change observedIncrement x b w = τ*n*(σ*V)+τ^2*(1+n^2)/2 at hex
    have hweak : ell*Fsq w x < σ*n*V/2 := by
      rw [hF]
      change ell*V^2*σ < n*V at hsmall
      linarith only [mul_lt_mul_of_pos_right hsmall hσ]
    have hc' : (2*C*k^2)*τ ≤ (2*|C| *k^2)*τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) (sq_nonneg _)) hτ.le
    change τ*(E.energy w-E.energy x+ell*Fsq w x)+C*(dist x a^2+dist x b^2) < assignedIncrement observedIncrement a x b w
    rw [henergy,sub_self,zero_add,hxa,hxb,assignedIncrement,sub_self,zero_add,hex]
    linarith only [mul_lt_mul_of_pos_left hweak hτ,mul_lt_mul_of_pos_left (hc'.trans_lt hquad) hτ,
      mul_nonneg (sq_nonneg τ) (show 0 ≤ 1+n^2 by linarith only [sq_nonneg n])]
  · change a ∈ Metric.ball apex R ∧ x ∈ _ ∧ b ∈ _ ∧ w ∈ _
    simp only [Metric.mem_ball,dist_apex_right]
    exact ⟨by linarith only [ha,hshift,hdσ,hσ,hR],by linarith only [hx,hdσ,hσ,hR],
      by linarith only [hb,hshift,hdσ,hσ,hR],by linarith only [hw,hσ,hR]⟩

theorem common_observer_failures {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, let w := E.arrivalPoint false σ
             let d := σ*E.book.tangentFactor
             w ∈ Metric.ball apex R ∧ ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
               PureTestFailure (fun y ↦ (E.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
                 (E.arrivalAnchor τ) (E.arrivalPoint true τ) (E.arrivalForward τ) w ∧
               PureTestFailure (fun y ↦ (E.energy y : EReal)) (Metric.ball apex R) observedIncrement lam τ C
                 (E.departureAnchor d τ) (E.foot d) (E.departureForward d τ) w := by
  let ell := max 0 (-lam)
  obtain ⟨s,hs,hR',h₁⟩ := ThetaBook.exists_small_scale (show 0 < R/3 by linarith only [hR])
    (sq_pos_of_pos E.book.factors_pos.2) (8*ell)
  obtain ⟨σ,hσ,hσs,h₂⟩ := ThetaBook.exists_small_scale hs (mul_pos (E.slope_pos 2) E.book.factors_pos.2)
    (ell*E.book.normalFactor^2)
  have hball : 3*σ < R := by linarith only [hR',hσs]
  have harr := (mul_le_mul_of_nonneg_left hσs.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (le_max_left 0 (-lam)))).trans_lt h₁
  refine ⟨σ,hσ,?_,fun C ↦ ?_⟩
  · rw [Metric.mem_ball,dist_apex_right]
    linarith only [(E.arrival_radii hσ).2.2.2,hσ,hball]
  obtain ⟨ta,ha,hA⟩ := E.arrival_failure_at_scale hσ hball harr C
  obtain ⟨td,hd,hD⟩ := E.departure_failure_at_scale hσ hball h₂ C
  exact ⟨min ta td,lt_min ha hd,fun τ hτ ht ↦ ⟨hA τ hτ (lt_min_iff.mp ht).1,hD τ hτ (lt_min_iff.mp ht).2⟩⟩

end CurvatureSign.GraphCone.TaylorPotential
