module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.QuadraticTestMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! codex. A nonzero quadratic perturbation gives a strictly positive HK cost on every
positive-radius test ball, including tests whose cost density vanishes at the center. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Filter MeasureTheory Set Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For a nonzero reaction or a nonzero linear transport, the two nonnegative cost terms
of Proposition B.5 have a positive integral on every ball about the test center. -/
theorem integrated_cost_pos_of_nonzero (m : Measure V) [m.IsAddHaarMeasure] (M : V →L[ℝ] V)
    (x : V) {r c α : ℝ} (hr : 0 < r) (hc : 0 < c) (hjet : α ≠ 0 ∨ M ≠ 0) :
    0 < c * ∫ y in closedBall x r, (scale M α (y - x) - 1) ^ 2 +
      scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2 ∂m := by
  let f (y : V) := (scale M α (y - x) - 1) ^ 2 + scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2
  have hf : Continuous f := by
    have hshift := continuous_id.sub (continuous_const (y := x))
    have hs := (contDiff_scale M α).continuous.comp hshift
    exact ((hs.sub continuous_const).pow 2).add
      ((hs.pow 2).mul ((M.continuous.comp hshift).norm.pow 2))
  have hpos : ∃ y ∈ ball x r, 0 < f y := by
    rcases hjet with hα | hM
    · refine ⟨x, mem_ball_self hr, ?_⟩
      have hreact : Real.exp (-2 * α) ≠ 1 := by
        rw [Ne, Real.exp_eq_one_iff]
        exact mul_ne_zero (by norm_num) hα
      simpa [f] using sq_pos_of_ne_zero (sub_ne_zero.mpr hreact)
    · obtain ⟨v, hv⟩ : ∃ v, M v ≠ 0 := by
        by_contra! h
        exact hM (ContinuousLinearMap.ext h)
      let t := r / (2 * (‖v‖ + 1))
      have ht : 0 < t := by dsimp [t]; positivity
      refine ⟨x + t • v, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [mul_nonneg hr.le (norm_nonneg v)]
      · have hMv : M ((x + t • v) - x) ≠ 0 := by
          rw [add_sub_cancel_left, map_smul]
          exact smul_ne_zero ht.ne' hv
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sq_pos_of_pos (scale_pos M α _)) (sq_pos_of_pos (norm_pos_iff.mpr hMv)))
  apply mul_pos hc
  change 0 < ∫ y in closedBall x r, f y ∂m
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun y ↦ by dsimp [f]; positivity))
    (hf.continuousOn.integrableOn_compact (μ := m) (isCompact_closedBall x r))]
  obtain ⟨y, hy, hyf⟩ := hpos
  have hopen : IsOpen ({y : V | 0 < f y} ∩ ball x r) :=
    (isOpen_lt continuous_const hf).inter isOpen_ball
  exact (hopen.measure_pos m ⟨y, hyf, hy⟩).trans_le
    (measure_mono (fun z hz ↦ ⟨ne_of_gt hz.1, ball_subset_closedBall hz.2⟩))

/-- The positive-dimensional isotropic tests of A1 have positive cost for every
nonzero parameter pair, including pure transport. -/
theorem isotropic_integrated_cost_pos (m : Measure V) [m.IsAddHaarMeasure] (x : V)
    {r c α β : ℝ} (hr : 0 < r) (hc : 0 < c) (hd : 1 ≤ Module.finrank ℝ V)
    (hjet : α ≠ 0 ∨ β ≠ 0) :
    let M := β • ContinuousLinearMap.id ℝ V
    0 < c * ∫ y in closedBall x r, (scale M α (y - x) - 1) ^ 2 +
      scale M α (y - x) ^ 2 * ‖M (y - x)‖ ^ 2 ∂m := by
  apply integrated_cost_pos_of_nonzero m _ x hr hc
  apply hjet.imp_right
  intro hβ he
  have : Nontrivial V := Module.finrank_pos_iff.mp hd
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz := DFunLike.congr_fun he v
  exact smul_ne_zero hβ hv hz

end EVIPaper.QuadraticTest
