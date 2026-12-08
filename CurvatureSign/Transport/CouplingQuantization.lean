module

public import CurvatureSign.Transport.QuadraticQuantization
public import CurvatureSign.Transport.CouplingInterpolation

/-!
# Quantizing a coupling and its interpolated laws

The two marginal second moments control the squared radius of the pair.
Quantizing the pair gives convergence of its actual transport cost and,
on a geodesic CAT(0) base, of every interpolated law.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped Topology

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y]
variable {μ ν : Wasserstein Y 2} {π : ProbabilityMeasure (Y × Y)}

/-- In the maximum metric on pairs, the squared radius is integrable
for every coupling of two quadratic Wasserstein laws. -/
theorem integrable_coupling_radius (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (o : Y) : Integrable (fun p ↦ dist p (o,o) ^ 2) (π : Measure (Y × Y)) := by
  have left : π.map Prod.fst = μ.toProbabilityMeasure := Subtype.ext hπ.1
  have right : π.map Prod.snd = ν.toProbabilityMeasure := Subtype.ext hπ.2
  have Ix := integrable_mapped_radius π measurable_fst (left.symm ▸ μ.hasFiniteMoment) o
  have Iy := integrable_mapped_radius π measurable_snd (right.symm ▸ ν.hasFiniteMoment) o
  apply (Ix.add Iy).mono' ((measurable_id.dist measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
  apply ae_of_all
  intro p
  change ‖dist p (o,o) ^ 2‖ ≤ dist p.1 o ^ 2 + dist p.2 o ^ 2
  rw [Real.norm_eq_abs, abs_sq, Prod.dist_eq]
  rcases le_total (dist p.1 o) (dist p.2 o) with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

omit [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] in
private theorem pair_distance_le (o : Y) (p : Y × Y) :
    dist p.1 p.2 ≤ 2 * dist p (o,o) := by
  rw [Prod.dist_eq, two_mul]
  calc
    dist p.1 p.2 ≤ dist p.1 o + dist p.2 o := by simpa only [dist_comm o p.2] using dist_triangle p.1 o p.2
    _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)

/-- The weighted cost on the finite cells is the integral of the quantized
pair distance under the original coupling. -/
theorem labelCost_rangeWeights (π : ProbabilityMeasure (Y × Y)) (q : SimpleFunc (Y × Y) (Y × Y)) :
    labelCost (rangeWeights π q) (fun i ↦ i.val.1) (fun i ↦ i.val.2) =
      ∫ p, dist (q p).1 (q p).2 ^ 2 ∂(π : Measure (Y × Y)) := by
  let k := fun p ↦ (⟨q p, q.mem_range_self p⟩ : q.range)
  have hk : Measurable k := q.measurable.subtype_mk
  have hm : Measurable (fun i : q.range ↦ dist i.val.1 i.val.2 ^ 2) := by fun_prop
  exact integral_map hk.aemeasurable hm.aestronglyMeasurable

/-- Finite approximations recover the expected squared displacement even on
an unbounded base and for a nonoptimal coupling. -/
theorem tendsto_quantized_coupling_cost (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure)
    (o : Y) :
    Tendsto (fun n ↦ labelCost (rangeWeights π (finiteQuantizer (o,o) n))
      (fun i ↦ i.val.1) (fun i ↦ i.val.2)) atTop
      (𝓝 (∫ p, dist p.1 p.2 ^ 2 ∂(π : Measure (Y × Y)))) := by
  let q := finiteQuantizer (o,o)
  simp only [labelCost_rangeWeights]
  apply tendsto_integral_of_dominated_convergence (fun p ↦ 16 * dist p (o,o) ^ 2)
  · intro n
    exact (((q n).measurable.fst.dist (q n).measurable.snd).pow_const (2 : ℕ)).aestronglyMeasurable
  · exact (integrable_coupling_radius hπ o).const_mul 16
  · intro n
    apply ae_of_all
    intro p
    have H : dist (q n p) (o,o) ≤ 2 * dist p (o,o) := by
      linarith only [dist_triangle (q n p) p (o,o), dist_finiteQuantizer_le (o,o) p n]
    have B : dist (q n p).1 (q n p).2 ≤ 4 * dist p (o,o) := by
      linarith only [pair_distance_le o (q n p), H]
    simpa only [Real.norm_eq_abs, abs_sq, mul_pow, show (4 : ℝ)^2 = 16 by norm_num] using
      pow_le_pow_left₀ dist_nonneg B 2
  · apply ae_of_all
    intro p
    have L := tendsto_finiteQuantizer (o,o) p
    exact (L.fst_nhds.dist L.snd_nhds).pow 2

/-- A coupling of quadratic laws itself has finite second moment in the
product metric. -/
noncomputable def quadraticCouplingLaw (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) :
    Wasserstein (Y × Y) 2 := ⟨π, by
  obtain ⟨o⟩ := μ.toProbabilityMeasure.nonempty
  have H := hasFiniteMoment_of_mapped_radius π measurable_id (o,o) (integrable_coupling_radius hπ o)
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_id] using H⟩

/-- The weighted finite joint laws converge to the coupling itself in W₂. -/
theorem tendsto_quantized_pairs [CompleteSpace Y]
    (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) (o : Y) :
    Tendsto (fun n ↦ labelLaw (rangeWeights π (finiteQuantizer (o,o) n)) Subtype.val)
      atTop (𝓝 (quadraticCouplingLaw hπ)) :=
  tendsto_quantized_law π (o,o) (integrable_coupling_radius hπ o) LipschitzWith.id (Subtype.ext Measure.map_id)

variable [GeodesicSpace Y] [CompleteSpace Y]

/-- At each time the finite cell weights yield Wasserstein convergence to
the interpolation of the original arbitrary coupling. -/
theorem tendsto_quantized_chords (C : CAT0On (univ : Set Y))
    (hπ : π ∈ transportPlans μ.toProbabilityMeasure ν.toProbabilityMeasure) (o : Y) (t : unitInterval) :
    Tendsto (fun n ↦ labelLaw (rangeWeights π (finiteQuantizer (o,o) n)) (fun i ↦ couplingPoint t i.val))
      atTop (𝓝 (couplingChord C hπ t)) :=
  tendsto_quantized_law π (o,o) (integrable_coupling_radius hπ o) (cat0_endpoint_lipschitz C t.2) rfl

end CurvatureSign.Transport
