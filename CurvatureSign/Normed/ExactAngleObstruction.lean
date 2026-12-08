module

public import CurvatureSign.Normed.FixedObserver
public import CurvatureSign.Normed.AffineGeodesics

/-!
# The spatial angle obstruction on two consecutive exact steps

Every positive-radius ball has an observer that witnesses failure of the
angle bound for every Lipschitz spatial correction. The two steps can have
arbitrarily small duration and use any choice of ordinary minimizing chords.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Normed

open Filter Set EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped Topology NNReal

variable {V : Type*} [NormedAddCommGroup V]

private theorem arm_upProd_congr {f f' g g' : ℝ → V}
    (hf : EqOn f f' (Icc 0 1)) (hg : EqOn g g' (Icc 0 1)) : upProd f g = upProd f' g' := by
  apply Filter.liminf_congr
  filter_upwards [eventually_dbl_mem] with p hp
  rw [Theta,Theta,hf zero_mem_unit,hg zero_mem_unit,hf ⟨hp.1.1.le,hp.1.2⟩,hg ⟨hp.2.1.le,hp.2.2⟩]

private theorem arm_turn_congr {f f' g g' : ℝ → V}
    (hf : EqOn f f' (Icc 0 1)) (hg : EqOn g g' (Icc 0 1)) : DeltaSq f g = DeltaSq f' g' := by
  rw [DeltaSq,DeltaSq,hf zero_mem_unit,hg zero_mem_unit,hf one_mem_unit,hg one_mem_unit,
    arm_upProd_congr hf hg]

private theorem arm_chordDeriv_congr {Y : Type*} (A : Y → ℝ) {f g : ℝ → Y}
    (h : EqOn f g (Icc 0 1)) : chordRightDeriv A f = chordRightDeriv A g := by
  have E : (fun t : ℝ ↦ A (f t)) =ᶠ[𝓝[>] 0] (fun t ↦ A (g t)) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact congrArg A (h ⟨ht.1.le,ht.2⟩)
  exact E.derivWithin_eq (congrArg A (h zero_mem_unit))

variable [NormedSpace ℝ V] [StrictConvexSpace ℝ V]

private theorem eqOn_straightArm {x v : V} {γ : ℝ → V} (h : IsGeodesicBetween γ x (x+v)) :
    EqOn γ (straightArm x v) (Icc 0 1) := by
  intro t ht
  simpa only [h.2.1,h.2.2,add_sub_cancel_left,straightArm] using affine_of_geodesic h.1 ht

variable [FiniteDimensional ℝ V]

/-- In every ball a fixed observer defeats every Lipschitz correction on
two consecutive exact affine Euler steps, for all sufficiently small
positive step sizes. The chords may be chosen arbitrarily. The turn is
zero and the opposite pairing deficit is bounded below linearly in h. -/
theorem fixed_observer_exact_angle_obstruction (hdim : Module.finrank ℝ V = 2)
    (l : V →L[ℝ] ℝ) (hl : l ≠ 0) (hne : ¬ InnerProductSpaceable V)
    (smooth : ∀ y : V, y ≠ 0 → DifferentiableAt ℝ (fun z : V ↦ ‖z‖) y)
    (x₀ : V) {R : ℝ} (hR : 0 < R) :
    ∃ w ∈ Metric.ball x₀ R, ∃ d > 0, ∀ (A : V → ℝ) (L : ℝ≥0),
      LipschitzOnWith L A (Metric.ball x₀ R) → ∃ x ∈ Metric.ball x₀ R,
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let a := x-h • affineVelocity l
        let b := x+h • affineVelocity l
        0 < h ∧ a ∈ Metric.ball x₀ R ∧ b ∈ Metric.ball x₀ R ∧
        IsMMStep (affineEnergy l) h a x ∧ IsMMStep (affineEnergy l) h x b ∧
        ∀ ξ ζ η : ℝ → V, IsGeodesicBetween ξ x a → IsGeodesicBetween ζ x b → IsGeodesicBetween η x w →
          DeltaSq ξ ζ = 0 ∧ chordRightDeriv A ξ+chordRightDeriv A ζ = 0 ∧
          upProd ξ η+upProd ζ η < -(h*d) := by
  obtain ⟨w,hw,d,hd,H⟩ := fixed_observer_negative_node hdim l hl hne smooth x₀ hR
  refine ⟨w,hw,d,hd,?_⟩
  intro A L hA
  obtain ⟨x,hx,N⟩ := H A L hA
  refine ⟨x,hx,?_⟩
  let v := affineVelocity l
  have before : Continuous (fun h : ℝ ↦ x-h • v) := by fun_prop
  have after : Continuous (fun h : ℝ ↦ x+h • v) := by fun_prop
  have hbefore := before.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
    (by simpa using hx : x-(0:ℝ) • v ∈ Metric.ball x₀ R))
  have hafter := after.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
    (by simpa using hx : x+(0:ℝ) • v ∈ Metric.ball x₀ R))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), hbefore.filter_mono nhdsWithin_le_nhds,
    hafter.filter_mono nhdsWithin_le_nhds] with h hh ha hb
  refine ⟨hh,ha,hb,(affine_resolvent l hh _ _).mpr (by simp), (affine_resolvent l hh _ _).mpr rfl,?_⟩
  intro ξ ζ η hξ hζ hη
  have Eξ := eqOn_straightArm (x := x) (γ := ξ) (v := -(h • v)) (by simpa only [sub_eq_add_neg] using hξ)
  have Eζ := eqOn_straightArm hζ
  have Eη := eqOn_straightArm (x := x) (γ := η) (v := w-x) (by simpa only [add_sub_cancel] using hη)
  rw [arm_turn_congr Eξ Eζ,arm_chordDeriv_congr A Eξ,arm_chordDeriv_congr A Eζ,
    arm_upProd_congr Eξ Eη,arm_upProd_congr Eζ Eη]
  exact ⟨straight_opposite_delta_zero x (h • v),N h hh⟩

end CurvatureSign.Normed

