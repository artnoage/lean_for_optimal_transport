module

public import CurvatureSign.Transport.CommonBasePlan

/-!
# Particle positions at one time of an ordinary Wasserstein geodesic

Two optimal couplings glued at a prescribed intermediate law saturate the integrated
quadratic triangle inequality. Finite second moments suffice on an unbounded base.
The equality case gives both relative particle lengths.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows TopologicalSpace

private theorem weighted_distance_gap {t a b c : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (triangle : c ≤ a+b) :
    t*(1-t)*c^2 ≤ (1-t)*a^2+t*b^2 ∧
    ((1-t)*a^2+t*b^2 = t*(1-t)*c^2 → a = t*c ∧ b = (1-t)*c) := by
  have hw := mul_pos ht (sub_pos.mpr ht')
  have cost_gap := sub_nonneg.mpr (pow_le_pow_left₀ hc triangle 2)
  have terms : (1-t)*a^2+t*b^2-t*(1-t)*c^2 =
      ((1-t)*a-t*b)^2+t*(1-t)*((a+b)^2-c^2) := by ring
  have total := mul_nonneg hw.le cost_gap
  refine ⟨by linarith only [terms,total,sq_nonneg ((1-t)*a-t*b)],fun eq ↦ ?_⟩
  have zero : ((1-t)*a-t*b)^2+t*(1-t)*((a+b)^2-c^2) = 0 := by linarith only [terms,eq]
  obtain ⟨z₁,z₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) total).mp zero
  have prop := sq_eq_zero_iff.mp z₁
  have sum := (sq_eq_sq₀ (add_nonneg ha hb) hc).mp (sub_eq_zero.mp ((mul_eq_zero.mp z₂).resolve_left hw.ne'))
  rw [← sum]
  constructor <;> linarith only [prop]

namespace CommonBasePlan

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace Y] [CompleteSpace Y]

/-- At a prescribed interior point of a Wasserstein chord, almost every triple
of the glued plan has both particle distances in the same proportions. -/
theorem ae_particle_fractions {μ η ν : Wasserstein Y 2} (P : CommonBasePlan η μ ν)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (left : dist η μ = t*dist μ ν)
    (right : dist η ν = (1-t)*dist μ ν) :
    ∀ᵐ p ∂P.law.toMeasure, dist p.1 p.2.1 = t*dist p.2.1 p.2.2 ∧
      dist p.1 p.2.2 = (1-t)*dist p.2.1 p.2.2 := by
  let z : Y × Y × Y → Y := Prod.fst
  let x : Y × Y × Y → Y := fun p ↦ p.2.1
  let y : Y × Y × Y → Y := fun p ↦ p.2.2
  have hz : Measurable z := measurable_fst
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  let a := fun p ↦ dist (z p) (x p)
  let b := fun p ↦ dist (z p) (y p)
  let c := fun p ↦ dist (x p) (y p)
  let w := t*(1-t)
  have hw : 0 < w := mul_pos ht (sub_pos.mpr ht')
  have I₀ := integrable_mapped_distance P.law hz hx (P.map_anchor.symm ▸ η.hasFiniteMoment)
    (P.map_left.symm ▸ μ.hasFiniteMoment)
  have I₁ := integrable_mapped_distance P.law hz hy (P.map_anchor.symm ▸ η.hasFiniteMoment)
    (P.map_right.symm ▸ ν.hasFiniteMoment)
  have IQ := integrable_mapped_distance P.law hx hy (P.map_left.symm ▸ μ.hasFiniteMoment)
    (P.map_right.symm ▸ ν.hasFiniteMoment)
  have L := wasserstein_sq_eq_particle_cost P.law hz hx P.left_optimal
  have R := wasserstein_sq_eq_particle_cost P.law hz hy P.right_optimal
  rw [left] at L
  rw [right] at R
  have local_bound (p) := weighted_distance_gap (a := a p) (b := b p) (c := c p)
    ht ht' dist_nonneg dist_nonneg dist_nonneg
    (by simpa only [a,b,c,dist_comm (x p) (z p)] using dist_triangle (x p) (z p) (y p))
  have iL : Integrable (fun p ↦ w*c p^2) P.law.toMeasure := IQ.const_mul w
  have iR : Integrable (fun p ↦ (1-t)*a p^2+t*b p^2) P.law.toMeasure :=
    (I₀.const_mul (1-t)).add (I₁.const_mul t)
  have le : (fun p ↦ w*c p^2) ≤ᵐ[P.law.toMeasure] fun p ↦ (1-t)*a p^2+t*b p^2 :=
    ae_of_all _ fun p ↦ (local_bound p).1
  have eq : (∫ p, w*c p^2 ∂P.law.toMeasure) = ∫ p, (1-t)*a p^2+t*b p^2 ∂P.law.toMeasure := by
    refine le_antisymm (integral_mono_ae iL iR le) ?_
    rw [integral_add (I₀.const_mul _) (I₁.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul]
    change (1-t)*(∫ p, dist (z p) (x p)^2 ∂P.law.toMeasure) +
      t*(∫ p, dist (z p) (y p)^2 ∂P.law.toMeasure) ≤ w*P.modelCost
    rw [← L,← R]
    exact (show (1-t)*(t*dist μ ν)^2 + t*((1-t)*dist μ ν)^2 = w*dist μ ν^2 by dsimp [w]; ring).trans_le
      (mul_le_mul_of_nonneg_left P.endpoint_sq_le hw.le)
  filter_upwards [(integral_eq_iff_of_ae_le iL iR le).mp eq] with p hp using (local_bound p).2 hp.symm

end CommonBasePlan

end CurvatureSign.Transport
