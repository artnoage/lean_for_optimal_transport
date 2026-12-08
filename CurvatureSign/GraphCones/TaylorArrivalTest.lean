module

public import CurvatureSign.GraphCones.TaylorArrival

/-!
# Pure arrival obstruction on the full tetrahedral cone

The competitor and credit quantifiers refer to the ambient cone. Only the
distances and energy values of the specified cycle points are transported.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone MetricFlows

theorem PureTestFailure.of_midpoint {X : Type*} [MetricSpace X] (g : GeodesicSpace X)
    {φ : X → ℝ} {K : Set X} {S : X → X → X → ℝ} {lam τ C : ℝ} {a x b w : X}
    (hτ : 0 < τ) (hK : a ∈ K ∧ x ∈ K ∧ b ∈ K ∧ w ∈ K)
    (hstep : IsMMStep (fun y ↦ (φ y : EReal)) τ a x)
    (hbal : dist x a = dist x b) (hstraight : dist a b = dist x a+dist x b)
    (hgap : τ*(φ w-φ x+max 0 (-lam)*Fsq w x)+C*(dist x a^2+dist x b^2) < assignedIncrement S a x b w) :
    PureTestFailure (fun y ↦ (φ y : EReal)) K S lam τ C a x b w := by
  obtain ⟨ξ,hξ⟩ := g.exists_geodesic x a
  obtain ⟨ζ,hζ⟩ := g.exists_geodesic x b
  obtain ⟨η,hη⟩ := g.exists_geodesic x w
  refine ⟨hK,hstep,⟨ξ,ζ,η,hξ,hζ,hη⟩,?_⟩
  intro α β η hα hβ I hI B hB L
  apply not_staticTestAt_of_cap_lt (fun _ ↦ EReal.coe_ne_bot _) hτ hI
    (EReal.coe_lt_top _) (EReal.coe_lt_top _) hstep _ hB
  simpa only [zero_turn_at_midpoint hα hβ hbal hstraight,sqrt_zero,zero_add,dist_comm a x,
    EReal.toReal_coe] using! hgap

namespace GraphCone.TaylorPotential

open TetrahedralCycle

variable (E : TaylorPotential)

theorem intoTheta_radius (p : E.Cone) : radius (E.intoTheta p) = radius p :=
  (coneLift_radius _ _).trans (coneLift_radius _ _)

theorem arrival_radii {τ : ℝ} (hτ : 0 < τ) :
    radius (E.arrivalAnchor τ) ≤ τ ∧ radius (E.arrivalPoint true τ) ≤ 2*τ ∧
      radius (E.arrivalForward τ) ≤ 3*τ ∧ radius (E.arrivalPoint false τ) ≤ 2*τ := by
  rw [← E.intoTheta_radius (E.arrivalAnchor τ),← E.intoTheta_radius (E.arrivalPoint true τ),
    ← E.intoTheta_radius (E.arrivalForward τ),← E.intoTheta_radius (E.arrivalPoint false τ),
    E.intoTheta_anchor hτ.le,E.intoTheta_arrival _ hτ.le,E.intoTheta_arrival _ hτ.le,E.intoTheta_forward hτ.le]
  obtain ⟨ha,hx,hb⟩ := E.book.arrival_radii E.book.firstPage hτ
  exact ⟨ha,hx,hb,(E.book.arrival_radii E.book.observerPage hτ).2.1⟩

theorem arrival_failure_at_scale {R lam σ : ℝ} (hσ : 0 < σ) (hR : 3*σ < R)
    (hsmall : 8*(max 0 (-lam))*σ < E.book.normalFactor^2) (C : ℝ) :
    ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
      PureTestFailure (fun y ↦ (E.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
        (E.arrivalAnchor τ) (E.arrivalPoint true τ) (E.arrivalForward τ) (E.arrivalPoint false σ) := by
  let ell := max 0 (-lam)
  let v := E.book.normalFactor
  obtain ⟨τ₀,h₀,h₀σ,hmesh⟩ := ThetaBook.exists_small_scale hσ (mul_pos hσ (sq_pos_of_pos E.book.factors_pos.2)) (1/2+2*|C|)
  refine ⟨τ₀,h₀,fun τ hτ ht ↦ ?_⟩
  let x := E.arrivalPoint true τ
  let w := E.arrivalPoint false σ
  have hτσ := (ht.trans h₀σ).le
  obtain ⟨ha,hx,hb,_⟩ := E.arrival_radii hτ
  have hw := (E.arrival_radii hσ).2.2.2
  obtain ⟨hxa,hxb,hab⟩ := E.arrival_lengths hτ
  apply PureTestFailure.of_midpoint E.G.finiteMetricLink.cone_geodesic hτ _ (E.arrival_exact true hτ)
    (hxa.trans hxb.symm) (by rw [hab,hxa,hxb]; ring)
  · rw [hxa,hxb,assignedIncrement,sub_zero,add_zero]
    have hF : Fsq w x ≤ 8*σ^2 := by
      change 1/2*dist (E.arrivalPoint true τ) (E.arrivalPoint false σ)^2 ≤ _
      rw [E.dist_onCycle (E.cycleChart_mem _ _) (E.cycleChart_mem _ _),
        E.intoTheta_arrival _ hτ.le,E.intoTheta_arrival _ hσ.le]
      exact E.book.arrival_Fsq_le hτ hτσ
    have hweak : ell*Fsq w x < σ*v^2 := calc
      _ ≤ ell*(8*σ^2) := mul_le_mul_of_nonneg_left hF (le_max_left _ _)
      _ = (8*ell*σ)*σ := by ring
      _ < v^2*σ := mul_lt_mul_of_pos_right hsmall hσ
      _ = _ := mul_comm _ _
    have hD : 0 ≤ 1/2+2*|C| := by linarith only [abs_nonneg C]
    have hquad : (1/2+2*C)*τ < σ*v^2 := calc
      _ ≤ (1/2+2*|C|)*τ := mul_le_mul_of_nonneg_right (by linarith only [le_abs_self C]) hτ.le
      _ ≤ (1/2+2*|C|)*τ₀ := mul_le_mul_of_nonneg_left ht.le hD
      _ < _ := hmesh
    linarith only [E.arrival_excess hτ hσ,mul_lt_mul_of_pos_left hweak hτ,mul_lt_mul_of_pos_left hquad hτ]
  · simp only [Metric.mem_ball,dist_apex_right]
    exact ⟨by linarith only [ha,hτσ,hσ,hR],by linarith only [hx,hτσ,hσ,hR],
      by linarith only [hb,hτσ,hR],by linarith only [hw,hσ,hR]⟩

theorem arrival_failure_in_every_ball {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, E.arrivalPoint false σ ∈ Metric.ball apex R ∧
      ∀ C : ℝ, ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ →
        PureTestFailure (fun y ↦ (E.energy y : EReal)) (Metric.ball apex R) (fun _ _ _ ↦ 0) lam τ C
          (E.arrivalAnchor τ) (E.arrivalPoint true τ) (E.arrivalForward τ) (E.arrivalPoint false σ) := by
  obtain ⟨σ,hσ,hball,hsmall⟩ := ThetaBook.exists_small_scale (show 0 < R/3 by linarith only [hR])
    (sq_pos_of_pos E.book.factors_pos.2) (8*max 0 (-lam))
  refine ⟨σ,hσ,?_,E.arrival_failure_at_scale hσ (by linarith only [hball]) hsmall⟩
  rw [Metric.mem_ball,dist_apex_right]
  linarith only [(E.arrival_radii hσ).2.2.2,hball,hσ]

theorem arrival_no_joint_in_every_ball {R : ℝ} (hR : 0 < R) (lam : ℝ) :
    ∃ σ > 0, E.arrivalPoint false σ ∈ Metric.ball apex R ∧
      ∃ τ₀ > 0, ∀ τ > 0, τ < τ₀ → ∀ I : Set ℝ, τ ∈ I →
        ¬JointComparisonOn (fun y ↦ (E.energy y : EReal)) (-max 0 (-lam)) I
          (E.arrivalAnchor τ) (E.arrivalPoint true τ) (E.arrivalPoint false σ) := by
  obtain ⟨σ,hσ,hw,h⟩ := E.arrival_failure_in_every_ball hR lam
  obtain ⟨τ₀,h₀,hf⟩ := h 0
  exact ⟨σ,hσ,hw,τ₀,h₀,fun τ hτ ht _ hI ↦ (hf τ hτ ht).arrival_no_joint hI⟩

theorem two_minimizers_in_ball {R τ : ℝ} (hτ : 0 < τ) (hR : τ < R/2) :
    let a := E.arrivalAnchor τ
    let x := E.arrivalPoint true τ
    let y := E.arrivalPoint false τ
    a ∈ Metric.ball apex R ∧ x ∈ Metric.ball apex R ∧ y ∈ Metric.ball apex R ∧ x ≠ y ∧
      IsMMStep (fun z ↦ (E.energy z : EReal)) τ a x ∧ IsMMStep (fun z ↦ (E.energy z : EReal)) τ a y := by
  dsimp only
  simp only [Metric.mem_ball,dist_apex_right]
  obtain ⟨ha,hx,_,hy⟩ := E.arrival_radii hτ
  refine ⟨by linarith only [ha,hτ,hR],by linarith only [hx,hR],by linarith only [hy,hR],?_,
    E.arrival_exact true hτ,E.arrival_exact false hτ⟩
  intro h
  have he := congrArg E.intoTheta h
  rw [E.intoTheta_arrival _ hτ.le,E.intoTheta_arrival _ hτ.le] at he
  exact (E.book.two_minimizers_in_ball hτ hR).2.2.2.1 he

end GraphCone.TaylorPotential
end CurvatureSign
