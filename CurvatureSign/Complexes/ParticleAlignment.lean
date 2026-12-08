module

public import CurvatureSign.Complexes.ParticleGluing

/-!
# Alignment of optimal particle couplings at a prescribed intermediate time

For a compact metric base, equality in the quadratic Wasserstein triangle
bound forces both particle substeps to have the prescribed relative lengths.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter MeasureTheory GradientFlows

private theorem weighted_triangle {t a b c : ℝ} (ht : 0 < t) (ht' : t < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (htri : c ≤ a+b) :
    t*(1-t)*c^2 ≤ (1-t)*a^2 + t*b^2 ∧
    (t*(1-t)*c^2 = (1-t)*a^2 + t*b^2 → a = t*c ∧ b = (1-t)*c) := by
  have hw := mul_pos ht (sub_pos.mpr ht')
  have upper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc htri 2) hw.le
  have gap : (1-t)*a^2 + t*b^2 - t*(1-t)*(a+b)^2 = ((1-t)*a-t*b)^2 := by ring
  have nonneg := sq_nonneg ((1-t)*a-t*b)
  refine ⟨by linarith only [upper,gap,nonneg],fun eq ↦ ?_⟩
  have total : t*(1-t)*c^2 = t*(1-t)*(a+b)^2 := by linarith only [eq,upper,gap,nonneg]
  have hc' := (sq_eq_sq₀ hc (add_nonneg ha hb)).mp (mul_left_cancel₀ hw.ne' total)
  have proportional : (1-t)*a-t*b = 0 := sq_eq_zero_iff.mp (by linarith only [eq,total,gap])
  rw [hc']
  constructor <;> linarith only [proportional]

variable {X Ω : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace Ω]

/-- If the two expected squared particle costs attain the geodesic proportions
at an interior time, the outer coupling is optimal and each particle travels
those same proportions of its own endpoint distance almost surely. -/
theorem particle_alignment_of_costs (m : ProbabilityMeasure Ω) {x y z : Ω → X}
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) {μ ν : Wasserstein X 2}
    (hμ : m.map x = μ.toProbabilityMeasure) (hν : m.map z = ν.toProbabilityMeasure)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (first : (t * dist μ ν)^2 = ∫ p, dist (x p) (y p)^2 ∂m.toMeasure)
    (second : ((1-t) * dist μ ν)^2 = ∫ p, dist (y p) (z p)^2 ∂m.toMeasure) :
    (m.map fun p ↦ (x p,z p)) ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure ∧
    ∀ᵐ p ∂m.toMeasure, dist (x p) (y p) = t * dist (x p) (z p) ∧
      dist (y p) (z p) = (1-t) * dist (x p) (z p) := by
  let a p := dist (x p) (y p)
  let b p := dist (y p) (z p)
  let c p := dist (x p) (z p)
  let w := t*(1-t)
  have hw : 0 < w := mul_pos ht (sub_pos.mpr ht')
  have ia := integrable_particle_sq_dist m hx hy
  have ib := integrable_particle_sq_dist m hy hz
  have ic := integrable_particle_sq_dist m hx hz
  have iL : Integrable (fun p ↦ w * c p^2) m.toMeasure := ic.const_mul w
  have iR : Integrable (fun p ↦ (1-t)*a p^2 + t*b p^2) m.toMeasure :=
    (ia.const_mul (1-t)).add (ib.const_mul t)
  have point (p : Ω) := weighted_triangle ht ht' (dist_nonneg (x := x p) (y := y p))
    (dist_nonneg (x := y p) (y := z p)) (dist_nonneg (x := x p) (y := z p))
    (dist_triangle (x p) (y p) (z p))
  have dominated : (fun p ↦ w*c p^2) ≤ᵐ[m.toMeasure] (fun p ↦ (1-t)*a p^2 + t*b p^2) :=
    ae_of_all _ fun p ↦ (point p).1
  have total : ∫ p, (1-t)*a p^2 + t*b p^2 ∂m.toMeasure = w * dist μ ν^2 := by
    rw [integral_add (ia.const_mul (1-t)) (ib.const_mul t), integral_const_mul, integral_const_mul]
    change (1-t)*(∫ p, dist (x p) (y p)^2 ∂m.toMeasure) +
      t*(∫ p, dist (y p) (z p)^2 ∂m.toMeasure) = t*(1-t)*dist μ ν^2
    rw [← first, ← second]
    ring
  have lower : dist μ ν^2 ≤ ∫ p, c p^2 ∂m.toMeasure := by
    have H := particle_cost_bound m hx hz
    rwa [show compactWassersteinLaw (m.map x) = μ from Wasserstein.ext' hμ,
      show compactWassersteinLaw (m.map z) = ν from Wasserstein.ext' hν] at H
  have eq : (∫ p, w*c p^2 ∂m.toMeasure) = ∫ p, (1-t)*a p^2+t*b p^2 ∂m.toMeasure := by
    apply le_antisymm (integral_mono_ae iL iR dominated)
    rw [total,integral_const_mul]
    exact mul_le_mul_of_nonneg_left lower hw.le
  have outer : dist μ ν^2 = ∫ p, c p^2 ∂m.toMeasure := by
    rw [total,integral_const_mul] at eq
    exact (mul_left_cancel₀ hw.ne' eq).symm
  refine ⟨particle_optimal_of_cost_eq m hx hz hμ hν outer, ?_⟩
  filter_upwards [(integral_eq_iff_of_ae_le iL iR dominated).mp eq] with p hp using (point p).2 hp

/-- Any two prescribed optimal couplings to and from an intermediate
Wasserstein point admit a joint extension which is concentrated on constant-speed
particle triples and is also optimal between the outer endpoints. -/
theorem exists_aligned_particle_triple {μ η ν : Wasserstein X 2}
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (left : dist μ η = t*dist μ ν) (right : dist η ν = (1-t)*dist μ ν)
    {α β : ProbabilityMeasure (X × X)}
    (hα : α ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure η.toProbabilityMeasure)
    (hβ : β ∈ optimalPlans (distPowCost 2) η.toProbabilityMeasure ν.toProbabilityMeasure) :
    ∃ m : ProbabilityMeasure ((X × X) × X),
      m.map Prod.fst = α ∧ m.map (fun p ↦ (p.1.2,p.2)) = β ∧
      (m.map fun p ↦ (p.1.1,p.2)) ∈ optimalPlans (distPowCost 2) μ.toProbabilityMeasure ν.toProbabilityMeasure ∧
      ∀ᵐ p ∂m.toMeasure, dist p.1.1 p.1.2 = t*dist p.1.1 p.2 ∧
        dist p.1.2 p.2 = (1-t)*dist p.1.1 p.2 := by
  have tight : IsTightMeasureSet {β.toMeasure.snd} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    exact ⟨univ,isCompact_univ,fun γ _ ↦ by simp⟩
  obtain ⟨m, hm⟩ := (exists_adjacentGluing_iff_of_tight α β tight).mpr (hα.1.2.trans hβ.1.1.symm)
  let x (p : (X × X) × X) := p.1.1
  let y (p : (X × X) × X) := p.1.2
  let z (p : (X × X) × X) := p.2
  have hx : Measurable x := measurable_fst.comp measurable_fst
  have hy : Measurable y := measurable_snd.comp measurable_fst
  have hz : Measurable z := measurable_snd
  have L : m.map (fun p ↦ (x p,y p)) = α := Subtype.ext hm.1
  have R : m.map (fun p ↦ (y p,z p)) = β := Subtype.ext hm.2
  have lx : m.map x = μ.toProbabilityMeasure := by
    apply Subtype.ext
    have H := (congrArg Measure.fst (congrArg ProbabilityMeasure.toMeasure L)).trans hα.1.1
    rwa [ProbabilityMeasure.toMeasure_map, Measure.fst_map_prodMk hx hy] at H
  have rz : m.map z = ν.toProbabilityMeasure := by
    apply Subtype.ext
    have H := (congrArg Measure.snd (congrArg ProbabilityMeasure.toMeasure R)).trans hβ.1.2
    rwa [ProbabilityMeasure.toMeasure_map, Measure.snd_map_prodMk hy hz] at H
  have first := particle_cost_eq m hx hy (L ▸ hα)
  have second := particle_cost_eq m hy hz (R ▸ hβ)
  rw [left] at first
  rw [right] at second
  exact ⟨m,L,R,particle_alignment_of_costs m hx hy hz lx rz ht ht' first second⟩

end CurvatureSign
