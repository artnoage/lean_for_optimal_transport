module

public import CurvatureSign.Normed.AffineEVI
public import CurvatureSign.Normed.AngleDeficit
public import CurvatureSign.Metric.NearlyStraight

/-!
# A fixed observer for opposite affine Euler steps inside any ball

Choose the observer before the spatial correction. Its strict pairing
deficit persists as the node moves on a short open segment. Any Lipschitz
correction is differentiable at some interior point of that segment,
where its two directional derivatives cancel.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Filter Set MeasureTheory EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A strictly negative sum of opposite pairings gives one observer in
the ball and a uniform strict gap on a whole segment of moving nodes. -/
theorem fixed_observer_on_segment (x₀ v z : V) {R : ℝ} (hR : 0 < R)
    (hz : upProd (straightArm x₀ v) (straightArm x₀ z) +
      upProd (straightArm x₀ (-v)) (straightArm x₀ z) < 0) :
    ∃ w ∈ Metric.ball x₀ R, ∃ d > 0, ∃ a > 0, ∀ s ∈ Ioo (-a) a,
      let x := straightArm x₀ v s
      x ∈ Metric.ball x₀ R ∧
        upProd (straightArm x v) (straightArm x (w-x)) +
        upProd (straightArm x (-v)) (straightArm x (w-x)) < -d := by
  let c := R/(‖z‖+1)
  have hc : 0 < c := div_pos hR (by positivity)
  have hcz : c*‖z‖ < R := by
    have H : c*(‖z‖+1) = R := div_mul_cancel₀ _ (by positivity)
    linarith only [H,hc]
  let w := x₀+c • z
  have hw : w ∈ Metric.ball x₀ R := by
    simpa [w,Metric.mem_ball,dist_eq_norm,norm_smul,Real.norm_of_nonneg hc.le] using hcz
  let B := fun y : V ↦ upProd (straightArm x₀ v) (straightArm x₀ y) +
    upProd (straightArm x₀ (-v)) (straightArm x₀ y)
  have hB : B (c • z) < 0 := by
    dsimp [B]
    rw [straight_upProd_smul _ _ _ hc,straight_upProd_smul _ _ _ hc, ← mul_add]
    exact mul_neg_of_pos_of_neg hc hz
  let d := -(B (c • z))/2
  have hd : 0 < d := by dsimp [d]; linarith only [hB]
  let p := straightArm x₀ v
  have hp : Continuous p := by
    change Continuous (fun t : ℝ ↦ x₀+t • v)
    fun_prop
  have hb : ∀ᶠ s in 𝓝 (0:ℝ), p s ∈ Metric.ball x₀ R :=
    hp.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds (by simpa [p,straightArm] using hR))
  have sc : UpperSemicontinuous B :=
    (upperSemicontinuous_straight_upProd x₀ v).add (upperSemicontinuous_straight_upProd x₀ (-v))
  have limit : B (w-p 0) < -d := by
    simpa only [w,p,straightArm,zero_smul,add_zero,add_sub_cancel_left] using
      (show B (c • z) < -d by dsimp [d]; linarith only [hB])
  have hg : ∀ᶠ s in 𝓝 (0:ℝ), B (w-p s) < -d :=
    (sc.comp (continuous_const.sub hp)) 0 _ limit
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (hb.and hg)
  refine ⟨w,hw,d,hd,a,ha,?_⟩
  intro s hsa
  have H := hs (show s ∈ Metric.ball (0:ℝ) a by simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using hsa)
  refine ⟨H.1,?_⟩
  rw [straight_upProd_base _ x₀ v,straight_upProd_base _ x₀ (-v)]
  exact H.2

private theorem chord_deriv_on_line {A : V → ℝ} {x₀ v : V} {s D : ℝ}
    (hs : HasDerivAt (fun t ↦ A (straightArm x₀ v t)) D s) (h : ℝ) :
    chordRightDeriv A (straightArm (straightArm x₀ v s) (h • v)) = h*D := by
  have line : HasDerivAt (fun r : ℝ ↦ s+r*h) h 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const h).const_add s)
  have H := hs.comp_of_eq 0 line (by simp)
  have hd : HasDerivAt (fun t ↦ A (straightArm (straightArm x₀ v s) (h • v) t)) (h*D) 0 := by
    convert H using 1
    · ext t
      simp [straightArm,add_smul,smul_smul,add_assoc]
    · ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)

variable [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]

/-- One observer works for every Lipschitz correction on the ball. For each
correction there is a node at which its two chord derivatives cancel and
the pairings have a uniform deficit per unit step size. -/
theorem fixed_observer_negative_node (hdim : Module.finrank ℝ V = 2)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0) (hne : ¬ InnerProductSpaceable V)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    (x₀ : V) {R : ℝ} (hR : 0 < R) :
    ∃ w ∈ Metric.ball x₀ R, ∃ d > 0, ∀ (A : V → ℝ) (L : ℝ≥0),
      LipschitzOnWith L A (Metric.ball x₀ R) → ∃ x ∈ Metric.ball x₀ R, ∀ h : ℝ, 0 < h →
        let v := affineVelocity l
        let ξ := straightArm x (-(h • v))
        let ζ := straightArm x (h • v)
        let η := straightArm x (w-x)
        chordRightDeriv A ξ + chordRightDeriv A ζ = 0 ∧ upProd ξ η + upProd ζ η < -(h*d) := by
  let v := affineVelocity l
  obtain ⟨z,hz⟩ := exists_strict_angle_deficit hdim l hl hne smooth x₀
  obtain ⟨w,hw,d,hd,a,ha,seg⟩ := fixed_observer_on_segment x₀ v z hR hz
  refine ⟨w,hw,d,hd,?_⟩
  intro A L hA
  let p := straightArm x₀ v
  have hab : -a/2 < a/2 := by linarith only [ha]
  have sub : uIcc (-a/2) (a/2) ⊆ Ioo (-a) a := by
    rw [uIcc_of_le hab.le]
    intro t ht
    exact ⟨lt_of_lt_of_le (by linarith only [ha]) ht.1,lt_of_le_of_lt ht.2 (by linarith only [ha])⟩
  have hAC : AbsolutelyContinuousOnInterval (A ∘ p) (-a/2) (a/2) :=
    (hA.comp (affine_translation_lipschitz l x₀).lipschitzOnWith
      (fun s hs ↦ (seg s (sub hs)).1)).absolutelyContinuousOnInterval
  obtain ⟨s,hs,hds⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) (s := Ioo (-a/2) (a/2))
    (by simp [Real.volume_Ioo,hab]) (ae_restrict_of_ae hAC.ae_differentiableAt)
  have hsi : s ∈ uIcc (-a/2) (a/2) := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hs
  have H := seg s (sub hsi)
  refine ⟨p s,H.1,?_⟩
  intro h hh
  dsimp only
  constructor
  · have Hpos := chord_deriv_on_line (hds hsi).hasDerivAt h
    have Hneg := chord_deriv_on_line (hds hsi).hasDerivAt (-h)
    rw [neg_smul] at Hneg
    rw [Hneg,Hpos]
    ring
  · have sc (u : V) : upProd (straightArm (p s) (h • u)) (straightArm (p s) (w-p s)) =
        h*upProd (straightArm (p s) u) (straightArm (p s) (w-p s)) := by
      rw [upProd_comm,straight_upProd_smul _ _ _ hh,upProd_comm]
    rw [← smul_neg,sc,sc, ← mul_add, add_comm]
    exact (mul_lt_mul_of_pos_left H.2 hh).trans_eq (mul_neg h d)

end CurvatureSign.Normed

