module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.QuadraticTestMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! codex. Local diffeomorphisms and density ranges on a common ball in Proposition B.5. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Set Metric Filter
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Jacobian in ambient Euclidean coordinates of the local test transport. -/
noncomputable def jacobian (M : V →L[ℝ] V) (α s : ℝ) (x y : V) : ℝ :=
  (fderiv ℝ (transport M α s x) y).det

theorem jacobian_center (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (x : V) :
    jacobian M α s x x = (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det :=
  congrArg _ (hasFDerivAt_transport_center M α hs x).fderiv

theorem continuous_jacobian (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) (x : V) :
    Continuous (jacobian M α s x) :=
  ContinuousLinearMap.continuous_det.comp ((contDiff_transport M α hs x).continuous_fderiv (by simp))

variable [FiniteDimensional ℝ V]

private theorem center_chart (M : V →L[ℝ] V) (α : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : V) (hdet : 0 < jacobian M α s x x) :
    ∃ e : OpenPartialHomeomorph V V, ⇑e = transport M α s x ∧ x ∈ e.source := by
  let L := fderiv ℝ (transport M α s x) x
  let A := L.toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hc : ContDiffAt ℝ 1 (transport M α s x) x := (contDiff_transport M α hs x).contDiffAt.of_le (by simp)
  have hA : HasFDerivAt (transport M α s x) (A : V →L[ℝ] V) x := by
    rw [show (A : V →L[ℝ] V) = L from L.coe_toContinuousLinearEquivOfDetNeZero _]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨hc.toOpenPartialHomeomorph _ hA one_ne_zero, rfl,
    hc.mem_toOpenPartialHomeomorph_source hA one_ne_zero⟩

/-- A single open ball works for all the specified times. On this ball the transport
has a smooth inverse and its positive Jacobian gives densities in the prescribed interval. -/
theorem exists_common_chart (M : V →L[ℝ] V) (hM : ‖M‖ ≤ 1 / 4) (α c : ℝ)
    (band : Set ℝ) (hopen : IsOpen band) (x : V) {r : ℝ} (hr : 0 < r) (S : Finset ℝ)
    (hS : ∀ s ∈ S, s ∈ Icc 0 1) (hdet : ∀ s ∈ S, 0 < jacobian M α s x x)
    (hrange : ∀ s ∈ S, c * growthSq M α s 0 / jacobian M α s x x ∈ band) :
    ∃ R, 0 < R ∧ R ≤ r ∧ ∀ s ∈ S,
      (∀ y ∈ ball x R,
        ‖fderiv ℝ (transport M α s x) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 ∧
        0 < jacobian M α s x y ∧
        c * growthSq M α s (y - x) / jacobian M α s x y ∈ band) ∧
      ∃ e : OpenPartialHomeomorph V V, ⇑e = transport M α s x ∧
        e.source = ball x R ∧ e.target ⊆ ball x (2 * r) ∧ ContDiffOn ℝ 1 e.symm e.target := by
  classical
  choose chart he hx using fun s (hs : s ∈ S) ↦ center_chart M α (hS s hs) x (hdet s hs)
  have hnear (s : ℝ) (hs : s ∈ S) :
      ∀ᶠ y in 𝓝 x, y ∈ (chart s hs).source ∧
        ‖fderiv ℝ (transport M α s x) y - ContinuousLinearMap.id ℝ V‖ ≤ 1 / 2 ∧
        0 < jacobian M α s x y ∧
        c * growthSq M α s (y - x) / jacobian M α s x y ∈ band := by
    have hc := contDiff_transport M α (hS s hs) x
    have hJ := continuous_jacobian M α (hS s hs) x
    have hbound : ‖fderiv ℝ (transport M α s x) x - ContinuousLinearMap.id ℝ V‖ < 1 / 2 := by
      rw [(hasFDerivAt_transport_center M α (hS s hs) x).fderiv, sub_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_of_nonneg (fraction_mem M α (hS s hs) 0).1]
      linarith [mul_le_of_le_one_left (norm_nonneg M) (fraction_mem M α (hS s hs) 0).2]
    have hρ : ContinuousAt (fun y ↦ c * growthSq M α s (y - x) / jacobian M α s x y) x :=
      (continuousAt_const.mul ((continuous_growthSq M α s).comp
        (continuous_id.sub continuous_const)).continuousAt).div hJ.continuousAt (hdet s hs).ne'
    have hmem : c * growthSq M α s (x - x) / jacobian M α s x x ∈ band := by
      simpa using hrange s hs
    filter_upwards [(chart s hs).open_source.mem_nhds (hx s hs),
      ((hc.continuous_fderiv (by simp)).sub continuous_const).norm.continuousAt.eventually_lt
        (g := fun _ ↦ (1 / 2 : ℝ)) continuousAt_const hbound,
      (hJ.continuousAt.eventually (Ioi_mem_nhds (hdet s hs))),
      hρ.eventually (hopen.mem_nhds hmem)] with y hy hnorm hpos hval
    exact ⟨hy, hnorm.le, hpos, hval⟩
  have hfinite := eventually_all.2 (fun s : S ↦ hnear s s.2)
  obtain ⟨δ, hδ, hall⟩ := Metric.mem_nhds_iff.1 hfinite
  let R := min r δ
  have hR : 0 < R := lt_min hr hδ
  have hsub : ball x R ⊆ ball x δ := ball_subset_ball (min_le_right _ _)
  refine ⟨R, hR, min_le_left _ _, fun s hs ↦ ⟨fun y hy ↦ (hall (hsub hy) ⟨s, hs⟩).2, ?_⟩⟩
  let e := (chart s hs).restrOpen (ball x R) isOpen_ball
  have he' : ⇑e = transport M α s x := he s hs
  have hsrc : e.source = ball x R := inter_eq_right.mpr fun y hy ↦ (hall (hsub hy) ⟨s, hs⟩).1
  refine ⟨e, he', hsrc, ?_, ?_⟩
  · intro z hz
    have hy := e.map_target hz
    rw [hsrc] at hy
    have h := dist_transport_center_le M hM α (hS s hs) x (e.symm z)
    rw [← he', e.right_inv hz] at h
    have hzR : dist (e.symm z) x < r := (mem_ball.1 hy).trans_le (min_le_left _ _)
    exact mem_ball.2 (by linarith)
  · intro z hz
    have hy := e.map_target hz
    rw [hsrc] at hy
    have hd := (hall (hsub hy) ⟨s, hs⟩).2.2.1
    let L := fderiv ℝ (transport M α s x) (e.symm z)
    let A := L.toContinuousLinearEquivOfDetNeZero hd.ne'
    have hc : ContDiffAt ℝ 1 e (e.symm z) := he' ▸
      (contDiff_transport M α (hS s hs) x).contDiffAt.of_le (by simp)
    apply (e.contDiffAt_symm (f₀' := A) hz ?_ hc).contDiffWithinAt
    rw [show (A : V →L[ℝ] V) = L from L.coe_toContinuousLinearEquivOfDetNeZero _]
    simpa only [L, he'] using (hc.differentiableAt one_ne_zero).hasFDerivAt

end EVIPaper.QuadraticTest
