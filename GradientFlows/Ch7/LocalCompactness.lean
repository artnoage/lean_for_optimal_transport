module

public import GradientFlows.Ch7.WassersteinCompactness

/-!
# Local compactness forces a compact base space

AGS, *Gradient Flows*, second edition (2008), Remark 7.1.9, p. 156.
Two-point probabilities detect both escape to infinity and failure of compactness in a
bounded base. Written by codex.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal

namespace GradientFlows

namespace Wasserstein

variable {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  {p : ℝ} [hp : Fact (1 ≤ p)] [hX : Fact (RadonSpace X)]

omit hX in
private theorem lintegral_mixDirac (x o : X) (t : ℝ≥0) (ht : t ≤ 1) (g : X → ℝ≥0∞) :
    ∫⁻ y, g y ∂(mixProb t ht (diracProba x) (diracProba o) : Measure X) =
      t * g x + ((1 - t : ℝ≥0) : ℝ≥0∞) * g o := by
  rw [toMeasure_mixProb, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp [diracProba]

/-- Put mass t at x and the remaining mass at the centre o. -/
noncomputable def mixDirac (p : ℝ) (o x : X) (t : ℝ≥0) (ht : t ≤ 1) : Wasserstein X p where
  toProbabilityMeasure := mixProb t ht (diracProba x) (diracProba o)
  hasFiniteMoment := ⟨o, by
    rw [lintegral_mixDirac]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩⟩

private theorem mixDirac_mem_closedBall {o x : X} {r : ℝ} (hr : 0 ≤ r) {t : ℝ≥0}
    (ht : t ≤ 1) (h : t * (nndist x o) ^ p ≤ r.toNNReal ^ p) :
    mixDirac p o x t ht ∈ closedBall (dirac p o) r := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  apply (edist_le_ofReal hr).1
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [edist_eq, wasserstein_rpow hp0]
  change wassersteinPow p (mixProb t ht (diracProba x) (diracProba o)) (diracProba o) ≤ _
  rw [wassersteinPow_dirac_right, lintegral_mixDirac, edist_self, ENNReal.zero_rpow_of_pos hp0,
    mul_zero, add_zero, edist_nndist]
  simpa only [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0.le, ENNReal.ofReal] using
    (ENNReal.coe_le_coe.2 h)

omit hX in
/-- An atom of weight t gives a lower bound for any nonnegative tail integral containing it. -/
private theorem mixDirac_tail_ge {o x : X} {t : ℝ≥0} (ht : t ≤ 1) {s : Set X}
    (hs : MeasurableSet s) (hx : x ∈ s) (g : X → ℝ≥0∞) :
    t * g x ≤ ∫⁻ y in s, g y ∂(mixProb t ht (diracProba x) (diracProba o) : Measure X) := by
  rw [← lintegral_indicator hs, lintegral_mixDirac, indicator_of_mem hx]
  exact le_self_add

/-- Uniform integrability of a positive-radius ball forces the base p-distances to be
bounded. Far-away atoms of small mass otherwise carry the same positive tail moment. -/
private theorem exists_nndist_rpow_bound_of_isCompact_ball {o : X} {r : ℝ} (hr : 0 < r)
    (hK : IsCompact (closedBall (dirac p o) r)) :
    ∃ B : ℝ≥0, ∀ x : X, nndist x o ^ p ≤ B := by
  let b := r.toNNReal ^ p
  have hb : 0 < b := NNReal.rpow_pos (Real.toNNReal_pos.2 hr)
  have hp0 := (zero_lt_one.trans_le hp.out).le
  let f := fun x : X ↦ nndist x o ^ p
  have hf : Measurable (fun x ↦ (f x : ℝ≥0∞)) := by
    simp only [f, ENNReal.coe_rpow_of_nonneg _ hp0, ← edist_nndist]
    exact (continuous_id.edist continuous_const).measurable.pow_const p
  have I := hasUnifIntegrableMoments_of_isCompact_closure (K := closedBall (dirac p o) r)
    (by rwa [isClosed_closedBall.closure_eq]) o
  have I' : UnifIntegrableWRT (fun x ↦ (f x : ℝ≥0∞))
      ((fun μ : Wasserstein X p ↦ (μ.toProbabilityMeasure : Measure X)) '' closedBall (dirac p o) r) := by
    simpa only [HasUnifIntegrableMoments, f, ofReal_dist_rpow hp0, ENNReal.coe_rpow_of_nonneg _ hp0,
      ← edist_nndist] using I
  obtain ⟨k, hk⟩ := I' ((b/2 : ℝ≥0) : ℝ≥0∞) (by exact_mod_cast half_pos hb)
  refine ⟨max b k, fun x ↦ ?_⟩
  by_contra! h
  have hbx : b < f x := (le_max_left _ _).trans_lt h
  have hkx : k ≤ f x := (le_max_right _ _).trans h.le
  let t := b / f x
  have ht : t ≤ 1 := (div_le_one (hb.trans hbx)).2 hbx.le
  have hmass : t * f x = b := div_mul_cancel₀ _ (hb.trans hbx).ne'
  let ν := mixDirac p o x t ht
  have hmem : ν ∈ closedBall (dirac p o) r := mixDirac_mem_closedBall hr.le ht hmass.le
  have H := hk _ ⟨ν, hmem, rfl⟩
  have H' := mixDirac_tail_ge (o := o) ht (measurableSet_le measurable_const hf)
    (show (k : ℝ≥0∞) ≤ (f x : ℝ≥0∞) from ENNReal.coe_le_coe.2 hkx) (fun y ↦ (f y : ℝ≥0∞))
  have hle : b ≤ b / 2 := ENNReal.coe_le_coe.1 (calc
    (b : ℝ≥0∞) = (t : ℝ≥0∞) * (f x : ℝ≥0∞) := by rw [← ENNReal.coe_mul, hmass]
    _ ≤ _ := H'.trans H)
  exact (half_lt_self hb).not_ge hle

/-- AGS 7.1.9. A single compact positive-radius closed ball about a Dirac mass implies
compactness of the entire base, including when the base metric is incomplete. -/
theorem compactSpace_of_isCompact_closedBall_dirac (o : X) {r : ℝ} (hr : 0 < r)
    (hK : IsCompact (closedBall (dirac p o) r)) : CompactSpace X := by
  obtain ⟨B, hB⟩ := exists_nndist_rpow_bound_of_isCompact_ball hr hK
  let b := r.toNNReal ^ p
  have hb : 0 < b := NNReal.rpow_pos (Real.toNNReal_pos.2 hr)
  let t := b / max b B
  have hmax : 0 < max b B := hb.trans_le (le_max_left _ _)
  have ht0 : 0 < t := div_pos hb hmax
  have ht : t ≤ 1 := (div_le_one hmax).2 (le_max_left _ _)
  let ν := fun x ↦ mixDirac p o x t ht
  have hν (x : X) : ν x ∈ closedBall (dirac p o) r := by
    apply mixDirac_mem_closedBall hr.le ht
    calc t * (nndist x o ^ p) ≤ t * max b B := mul_le_mul_right ((hB x).trans (le_max_right _ _)) _
      _ = b := div_mul_cancel₀ _ hmax.ne'
  apply isCompact_univ_iff.1
  apply IsSeqCompact.isCompact
  intro u _
  obtain ⟨μ, _, s, hs, hlim⟩ := hK.tendsto_subseq fun n ↦ hν (u n)
  have H := hX.out.isTightMeasureSet_range_of_tendsto
    (continuous_toProbabilityMeasure.continuousAt.tendsto.comp hlim)
  obtain ⟨L, hL, hmass⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 H
    ((t/2 : ℝ≥0) : ℝ≥0∞) (by exact_mod_cast half_pos ht0)
  have hx (n : ℕ) : u (s n) ∈ L := by
    by_contra hn
    have Hn := hmass _ ⟨n, rfl⟩
    change (mixProb t ht (diracProba (u (s n))) (diracProba o) : Measure X) Lᶜ ≤ _ at Hn
    rw [toMeasure_mixProb, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      diracProba_toMeasure_apply_of_mem (show u (s n) ∈ Lᶜ from hn), mul_one] at Hn
    exact (half_lt_self ht0).not_ge (ENNReal.coe_le_coe.1 (le_self_add.trans Hn))
  obtain ⟨x, _, j, hj, hjx⟩ := hL.tendsto_subseq (x := u ∘ s) hx
  exact ⟨x, mem_univ _, s ∘ j, hs.comp hj, hjx⟩

/-- Local compactness of P_p implies compactness of X. The empty base is included. -/
theorem compactSpace_of_weaklyLocallyCompactSpace [WeaklyLocallyCompactSpace (Wasserstein X p)] :
    CompactSpace X := by
  rcases isEmpty_or_nonempty X with h | h
  · infer_instance
  · obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall (dirac p h.some)
    exact compactSpace_of_isCompact_closedBall_dirac _ hr hK

end Wasserstein

end GradientFlows
