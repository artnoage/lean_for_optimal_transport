module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.QuadraticTestMap
import Mathlib.Tactic

/-! codex. A common ball for the spatial derivatives of the quadratic test transports
throughout the whole closed time interval in Appendix B, Proposition B.5(1). -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Set Metric Filter
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Time and space are jointly smooth at every point with time in the closed unit interval. -/
theorem contDiffAt_transport_uncurry (M : V →L[ℝ] V) (α : ℝ) (x : V) {p : ℝ × V}
    (hs : p.1 ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × V ↦ transport M α z.1 x z.2) p := by
  have hv : ContDiff ℝ ∞ (fun z : ℝ × V ↦ z.2 - x) := contDiff_snd.sub contDiff_const
  have hnum : ContDiff ℝ ∞ (fun z : ℝ × V ↦ (1 - z.1) * scale M α (z.2 - x)) :=
    (contDiff_const.sub contDiff_fst).mul ((contDiff_scale M α).comp hv)
  have hp : ContDiffAt ℝ ∞ (fun z : ℝ × V ↦ fraction M α z.1 (z.2 - x)) p :=
    hnum.contDiffAt.div (hnum.add contDiff_fst).contDiffAt (horizontal_pos M α hs (p.2 - x)).ne'
  exact contDiffAt_snd.sub (contDiff_radialArctan.contDiffAt.comp p
    (hp.smul (M.contDiff.comp hv).contDiffAt))

/-- The spatial Fréchet derivative depends continuously on the spatial and time coordinates. -/
theorem continuousAt_fderiv_transport (M : V →L[ℝ] V) (α : ℝ) (x y : V) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    ContinuousAt (fun z : V × ℝ ↦ fderiv ℝ (transport M α z.2 x) z.1) (y, s) := by
  let F := fun (z : V × ℝ) (v : V) ↦ transport M α z.2 x v
  have hg : ContDiff ℝ ∞ (fun p : (V × ℝ) × V ↦ (p.1.2, p.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) ((y, s), y) :=
    (contDiffAt_transport_uncurry M α x (p := (s, y)) hs).comp ((y, s), y)
      (f := fun p : (V × ℝ) × V ↦ (p.1.2, p.2)) hg.contDiffAt
  exact (hF.fderiv (g := Prod.fst) (m := 0) contDiffAt_fst (by simp)).continuousAt

/-- The derivative difference is precisely the derivative of the displacement in B.5(1). -/
theorem fderiv_transport_sub_id (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x y : V) :
    fderiv ℝ (fun z ↦ transport M α s x z - z) y =
      fderiv ℝ (transport M α s x) y - ContinuousLinearMap.id ℝ V := by
  exact (((contDiff_transport M α hs x).differentiable (by simp) y).hasFDerivAt.sub
    (hasFDerivAt_id y)).fderiv

/-- One positive-radius ball works for every interpolation time, including both endpoints. -/
theorem exists_uniform_transport_fderiv_bound (M : V →L[ℝ] V) (hM : ‖M‖ ≤ 1 / 4)
    (α : ℝ) (x : V) {r : ℝ} (hr : 0 < r) :
    ∃ R, 0 < R ∧ R ≤ r ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball x R,
      ‖fderiv ℝ (transport M α s x) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 := by
  let P (y : V) (s : ℝ) := ‖fderiv ℝ (transport M α s x) y - ContinuousLinearMap.id ℝ V‖ < 1 / 2
  have hnear (s : ℝ) (hs : s ∈ Icc 0 1) : ∀ᶠ z : V × ℝ in 𝓝 (x, s), P z.1 z.2 := by
    have hc : P x s := by
      dsimp only [P]
      rw [(hasFDerivAt_transport_center M α hs x).fderiv, sub_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_of_nonneg (fraction_mem M α hs 0).1]
      linarith [mul_le_of_le_one_left (norm_nonneg M) (fraction_mem M α hs 0).2]
    exact ((continuousAt_fderiv_transport M α x x hs).sub continuousAt_const).norm.eventually_lt
      (g := fun _ ↦ (1 / 2 : ℝ)) continuousAt_const hc
  have hall := isCompact_Icc.eventually_forall_of_forall_eventually hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨min r δ, lt_min hr hδ, min_le_left _ _, fun s hs y hy ↦
    (hball (ball_subset_ball (min_le_right r δ) hy) s hs).le⟩

end EVIPaper.QuadraticTest
