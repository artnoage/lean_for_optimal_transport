module

public import CurvatureSign.GraphCones.TaylorConvexity
public import CurvatureSign.GraphCones.ThetaDepartureTest

/-!
# Exact arrival steps and the observation excess on the full Taylor cone

Projection from the tetrahedral cone to the circle followed by its
two-page embedding preserves all the distances between cycle points.
Domination of the projected energy transfers an exact step back to the
full space, even with competitors in the added pages.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone TetrahedralCycle MetricFlows

variable (E : TaylorPotential)

noncomputable abbrev intoTheta (p : E.Cone) : E.book.Cone :=
  coneLift (E.book.lowEmbedding (cycle_period E.obtuse E.short) (E.l/2)) (coneLift (phase E.pos) p)

theorem intoTheta_dist (p q : E.Cone) : dist (E.intoTheta p) (E.intoTheta q) ≤ dist p q := by
  unfold intoTheta
  rw [(E.book.lowCone_isometry _ _).dist_eq]
  exact coneLift_nonexpansive (vertex E.pos 0) (phase_nonexpansive E.pos) p q

theorem dist_onCycle {p q : E.Cone} (hp : E.onCycle p) (hq : E.onCycle q) :
    dist p q = dist (E.intoTheta p) (E.intoTheta q) := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  rw [intoTheta,intoTheta,(E.book.lowCone_isometry _ _).dist_eq,E.retract_embed,E.retract_embed,
    (cone_embedding_isometry E.pos).dist_eq]

theorem exact_of_onCycle {a x : E.Cone} (ha : E.onCycle a) (hx : E.onCycle x) {τ : ℝ} (hτ : 0 < τ)
    (hstep : IsMMStep (fun y ↦ (E.book.energy y : EReal)) τ (E.intoTheta a) (E.intoTheta x)) :
    IsMMStep (fun y ↦ (E.energy y : EReal)) τ a x := by
  intro y
  have h := hstep (E.intoTheta y)
  simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff] at h ⊢
  rw [E.dist_onCycle ha hx,show E.energy x = E.book.energy (E.intoTheta x) from E.energy_of_onCycle hx]
  exact h.trans (add_le_add (E.energy_dominates y) (div_le_div_of_nonneg_right
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (E.intoTheta_dist a y)) (by linarith only [hτ])))

noncomputable def cycleChart (side : Bool) (z : ℂ) : E.Cone :=
  coneLift (embedding E.pos) (rayPoint (↑(if side then E.l/2+z.arg else E.l/2-z.arg) : AddCircle (3*E.l)) ‖z‖)

theorem cycleChart_mem (side : Bool) (z : ℂ) : E.onCycle (E.cycleChart side z) := ⟨_,rfl⟩

theorem intoTheta_chart (side : Bool) {z : ℂ} (hz : z ∈ closedSector E.book.β) :
    E.intoTheta (E.cycleChart side z) = (E.book.edge (if side then E.book.firstPage else E.book.observerPage)).chart z := by
  have hs := arg_mem_of_mem_closedSector E.book.positive hz
  rw [intoTheta,cycleChart,E.retract_embed,coneLift_ray _ _ (norm_nonneg _),LinkEdge.chart]
  cases side
  · exact congrArg (fun u ↦ rayPoint u ‖z‖) (E.book.lowEmbedding_minus _ _ hs)
  · exact congrArg (fun u ↦ rayPoint u ‖z‖) (E.book.lowEmbedding_plus _ _ hs)

noncomputable abbrev arrivalAnchor (τ : ℝ) : E.Cone := rayPoint (midpoint E.pos) (τ*E.book.epsilon)
noncomputable abbrev arrivalPoint (side : Bool) (s : ℝ) := E.cycleChart side (E.book.arrivalVector s)
noncomputable abbrev arrivalForward (τ : ℝ) := E.cycleChart true (E.book.vector (τ*E.book.epsilon) (2*τ))

theorem anchor_mem {τ : ℝ} (hτ : 0 ≤ τ) : E.onCycle (E.arrivalAnchor τ) :=
  E.ray_onCycle ⟨_,(triangle_coordinates E.pos).1⟩ (mul_nonneg hτ E.book.epsilon_spec.1.le)

theorem intoTheta_anchor {τ : ℝ} (hτ : 0 ≤ τ) :
    E.intoTheta (E.arrivalAnchor τ) = E.book.anchor (τ*E.book.epsilon) := by
  have hr := mul_nonneg hτ E.book.epsilon_spec.1.le
  unfold intoTheta arrivalAnchor
  rw [coneLift_ray _ _ hr,coneLift_ray _ _ hr,← (triangle_coordinates E.pos).1,phase_embedding,
    E.book.lowEmbedding_initial]
  rfl

theorem intoTheta_arrival (side : Bool) {s : ℝ} (hs : 0 ≤ s) :
    E.intoTheta (E.arrivalPoint side s) = E.book.arrivalPoint (if side then E.book.firstPage else E.book.observerPage) s :=
  E.intoTheta_chart side (E.book.arrival_mem hs)

theorem intoTheta_forward {τ : ℝ} (hτ : 0 ≤ τ) :
    E.intoTheta (E.arrivalForward τ) = E.book.chartPoint E.book.firstPage (τ*E.book.epsilon) (2*τ) :=
  E.intoTheta_chart true (E.book.vector_mem (mul_nonneg hτ E.book.epsilon_spec.1.le) (by linarith only [hτ]))

theorem arrival_exact (side : Bool) {τ : ℝ} (hτ : 0 < τ) :
    IsMMStep (fun y ↦ (E.energy y : EReal)) τ (E.arrivalAnchor τ) (E.arrivalPoint side τ) := by
  apply E.exact_of_onCycle (E.anchor_mem hτ.le) (E.cycleChart_mem _ _) hτ
  rw [E.intoTheta_anchor hτ.le,E.intoTheta_arrival _ hτ.le]
  apply E.book.arrival_exact _ hτ
  cases side
  · change (1:ℕ) < 2; decide
  · change (0:ℕ) < 2; decide

theorem arrival_lengths {τ : ℝ} (hτ : 0 < τ) :
    dist (E.arrivalPoint true τ) (E.arrivalAnchor τ) = τ ∧
    dist (E.arrivalPoint true τ) (E.arrivalForward τ) = τ ∧
    dist (E.arrivalAnchor τ) (E.arrivalForward τ) = 2*τ := by
  have ha := E.anchor_mem hτ.le
  have hx := E.cycleChart_mem true (E.book.arrivalVector τ)
  have hb := E.cycleChart_mem true (E.book.vector (τ*E.book.epsilon) (2*τ))
  rw [E.dist_onCycle hx ha,E.dist_onCycle hx hb,E.dist_onCycle ha hb,E.intoTheta_anchor hτ.le,
    E.intoTheta_arrival true hτ.le,E.intoTheta_forward hτ.le]
  have hk := mul_nonneg hτ.le E.book.epsilon_spec.1.le
  obtain ⟨hxa,hxb,_⟩ := E.book.arrival_arms E.book.firstPage E.book.epsilon_spec.1.le hτ
  refine ⟨hxa,hxb,?_⟩
  rw [← E.book.chartPoint_anchor E.book.firstPage hk,E.book.dist_chartPoint_parallel _ hk le_rfl (by linarith only [hτ]),
    zero_sub,abs_neg,abs_of_nonneg (by linarith only [hτ] : 0 ≤ 2*τ)]

theorem arrival_excess {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    let a := E.arrivalAnchor τ
    let x := E.arrivalPoint true τ
    let w := E.arrivalPoint false σ
    observedIncrement a x w+τ^2/2-τ*(E.energy w-E.energy x) = 2*τ*σ*E.book.normalFactor^2 := by
  dsimp only
  have hx := E.cycleChart_mem true (E.book.arrivalVector τ)
  have hw := E.cycleChart_mem false (E.book.arrivalVector σ)
  change E.onCycle (E.arrivalPoint true τ) at hx
  change E.onCycle (E.arrivalPoint false σ) at hw
  have h := E.book.arrival_excess hτ hσ
  rw [show E.energy _ = E.book.energy (E.intoTheta _) from E.energy_of_onCycle hw,
    show E.energy _ = E.book.energy (E.intoTheta _) from E.energy_of_onCycle hx]
  simp only [observedIncrement,Fsq,E.dist_onCycle hx hw,E.dist_onCycle (E.anchor_mem hτ.le) hw,
    E.intoTheta_arrival _ hτ.le,E.intoTheta_arrival _ hσ.le,E.intoTheta_anchor hτ.le]
  exact h

theorem angle_credit_available {x a w : E.Cone} {lam : ℝ} (hlam : lam ≤ 0) (I : Set ℝ)
    {ξ η : ℝ → E.Cone} (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w) :
    ExactStepCredit (fun y ↦ (E.energy y : EReal)) lam I a x w ξ η (upProd ξ η) := by
  apply ExactStepCredit.angle hξ hη
  apply endpointInequality_mono (lam := 0) _ hlam
  intro _ _ t ht
  have h := (E.energy_convex_on_chord hη.1).2 zero_mem_unit one_mem_unit (sub_nonneg.mpr ht.2) ht.1
    (by ring : 1-t+t=1)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,EReal.toReal_coe,zero_div,zero_mul,sub_zero,
    EReal.coe_le_coe_iff] using h

end CurvatureSign.GraphCone.TaylorPotential
