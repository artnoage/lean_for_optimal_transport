module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.ContactDensity
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic

/-!
# Measurability of the full-density locus

codex, 2026-11-21. Positive-radius open and closed balls give the same density
fraction in (4.52) of LMS23. Right continuity in the radius reduces the limit
to a countable family of measurable sections.
-/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- At positive radii the two versions of (4.52) agree, including in dimension zero. -/
theorem fullDensityAt_iff_openBall (μ : Measure E) [μ.IsAddHaarMeasure] (S : Set E) (x : E) :
    FullDensityAt μ S x ↔ Tendsto (fun r ↦ μ (S ∩ ball x r) / μ (ball x r))
      (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hpos : 0 < r := hr
  have hball : ball x r =ᵐ[μ] closedBall x r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      ((μ.addHaar_closedBall x hpos.le).trans (μ.addHaar_ball_of_pos x hpos).symm).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  exact congrArg₂ (· / ·) (measure_congr (Filter.EventuallyEqSet.inter (ae_eq_refl S) hball.symm))
    (measure_congr hball.symm)

private theorem tendsto_right_iff_rat {F : Type*} [TopologicalSpace F] [RegularSpace F]
    {f : ℝ → F} {z : F} (hcont : ∀ r > 0, Tendsto f (𝓝[>] r) (𝓝 (f r))) :
    Tendsto f (𝓝[>] 0) (𝓝 z) ↔ Tendsto (fun q : ℚ ↦ f q) (𝓝[>] 0) (𝓝 z) := by
  constructor
  · intro h
    apply h.comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Rat.continuous_coe_real.tendsto (0 : ℚ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Rat.cast_pos.mpr hq
  · intro h
    apply (closed_nhds_basis z).tendsto_right_iff.mpr
    rintro C ⟨hC, hclosed⟩
    obtain ⟨d, hd, hdC⟩ := ((nhdsGT_basis (0 : ℚ)).eventually_iff).mp (h.eventually hC)
    refine ((nhdsGT_basis (0 : ℝ)).eventually_iff).mpr ⟨(d : ℝ), Rat.cast_pos.mpr hd, ?_⟩
    intro r hr
    change f r ∈ C
    by_contra hn
    obtain ⟨e, he, heC⟩ := ((nhdsGT_basis r).eventually_iff).mp
      ((hcont r hr.1).eventually (hclosed.isOpen_compl.mem_nhds hn))
    obtain ⟨q, hrq, hqe⟩ := exists_rat_btwn (lt_min hr.2 he)
    have hq : q ∈ Ioo (0 : ℚ) d :=
      ⟨Rat.cast_pos.mp (hr.1.trans hrq), Rat.cast_lt.mp (lt_min_iff.mp hqe).1⟩
    exact heC ⟨hrq, (lt_min_iff.mp hqe).2⟩ (hdC hq)

private theorem tendsto_measure_closedBall_right (ν : Measure E) [IsFiniteMeasureOnCompacts ν]
    (x : E) (r : ℝ) : Tendsto (fun a ↦ ν (closedBall x a)) (𝓝[>] r) (𝓝 (ν (closedBall x r))) := by
  rw [← biInter_gt_closedBall x r]
  exact tendsto_measure_biInter_gt (fun _ _ ↦ measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ _ h ↦ closedBall_subset_closedBall h) ⟨r + 1, lt_add_one r, measure_closedBall_lt_top.ne⟩

private theorem measurable_measure_inter_closedBall (μ : Measure E) [SFinite μ] {S : Set E}
    (hS : MeasurableSet S) (r : ℝ) : Measurable (fun x ↦ μ (S ∩ closedBall x r)) := by
  exact measurable_measure_prodMk_left (ν := μ) ((hS.preimage measurable_snd).inter
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const))

/-- The actual set of points of full density of a Borel set is Borel. -/
theorem measurableSet_fullDensityAt (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}
    (hS : MeasurableSet S) : MeasurableSet {x | FullDensityAt μ S x} := by
  let f (r : ℝ) (x : E) := μ (S ∩ closedBall x r) / μ (closedBall x r)
  have hm (r : ℝ) : Measurable (f r) := by
    have hden : Measurable (fun x : E ↦ μ (closedBall x r)) := by
      simpa only [univ_inter] using measurable_measure_inter_closedBall μ MeasurableSet.univ r
    exact (measurable_measure_inter_closedBall μ hS r).div hden
  have hright (x : E) (r : ℝ) (hr : 0 < r) :
      Tendsto (fun a ↦ f a x) (𝓝[>] r) (𝓝 (f r x)) := by
    have hnum := tendsto_measure_closedBall_right (μ.restrict S) x r
    simp only [Measure.restrict_apply measurableSet_closedBall, inter_comm _ S] at hnum
    exact ENNReal.Tendsto.div hnum (Or.inr (measure_closedBall_pos μ x hr).ne')
      (tendsto_measure_closedBall_right μ x r) (Or.inl measure_closedBall_lt_top.ne)
  have heq : {x | FullDensityAt μ S x} =
      {x | Tendsto (fun q : ℚ ↦ f q x) (𝓝[>] 0) (𝓝 1)} := by
    ext x
    exact tendsto_right_iff_rat (hright x)
  rw [heq]
  exact measurableSet_tendsto (𝓝 (1 : ℝ≥0∞)) (fun q : ℚ ↦ hm q)

end EVIPaper
