/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! codex. Physical unit balls have diameter two, above the SHK cutoff.
Test the necessity theorem at exponent 1/4 on the interval, both endpoints
of the admitted interval, the isolated disk exponent, and the three-dimensional obstruction. -/
namespace NegativePowerRigidityChecks
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec4 EVIPaper.Sec4.Rigidity
open MeasureTheory Set Metric Real

private abbrev Domain (n : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

private noncomputable abbrev energy (n : ℕ) (q : ℝ) (p : SHKMeasure (Domain n)) : EReal := by
  let _ := finiteMeasure_comap_compact volume (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
  exact (negPowerEnergy ((volume : Measure (EuclideanSpace ℝ (Fin n))).comap Subtype.val) q p.toHKMeasure : EReal)

private theorem unitBall (n : ℕ) [NeZero n] {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    letI := (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 1)).completeSpace_coe
    List.TFAE [∃ lam, WeaklyGeodesicallyConvex (energy n q) lam,
      StronglyGeodesicallyConvex (energy n q) 0, QRange n q] := by
  let x := (0 : EuclideanSpace ℝ (Fin n))
  have hdiam : π / 2 < diam (Domain n) := by
    rw [Domain, Metric.diam_closedBall_eq _ (by norm_num)]
    linarith [Real.pi_lt_four]
  have hi : (interior (Domain n)).Nonempty :=
    ⟨x, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1, one_pos, ball_subset_closedBall⟩)⟩
  simpa only [finrank_euclideanSpace_fin, energy] using
    tr_rigidity_on_measures volume (isCompact_closedBall x 1) (convex_closedBall x 1) hi hdiam hq hq'

theorem interval_boundaries :
    ¬ (∃ lam, WeaklyGeodesicallyConvex (energy 1 (1/4)) lam) ∧
      StronglyGeodesicallyConvex (energy 1 (1/3)) 0 ∧
      StronglyGeodesicallyConvex (energy 1 (1/2)) 0 := by
  constructor
  · intro h
    have hr := ((unitBall 1 (q := 1/4) (by norm_num) (by norm_num)).out 1 3).mp h
    norm_num [QRange] at hr
  constructor
  · exact ((unitBall 1 (q := 1/3) (by norm_num) (by norm_num)).out 3 2).mp (by norm_num [QRange])
  · exact ((unitBall 1 (q := 1/2) (by norm_num) (by norm_num)).out 3 2).mp (by norm_num [QRange])

theorem disk_half_only {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    (∃ lam, WeaklyGeodesicallyConvex (energy 2 q) lam) ↔ q = 1/2 := by
  have h : (∃ lam, WeaklyGeodesicallyConvex (energy 2 q) lam) ↔ QRange 2 q :=
    (unitBall 2 hq hq').out 1 3
  simpa [QRange] using h

theorem ball_three_all_excluded {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ¬ ∃ lam, WeaklyGeodesicallyConvex (energy 3 q) lam := by
  intro h
  have hr := ((unitBall 3 hq hq').out 1 3).mp h
  norm_num [QRange] at hr

end NegativePowerRigidityChecks
