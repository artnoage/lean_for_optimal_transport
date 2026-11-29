module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import Mathlib

/-! Author: codex. Cell averages on finite positive-measure Borel partitions. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {X : Type*} [MeasurableSpace X]

/-- An exact finite measurable partition, with every cell of positive reference measure. -/
structure PositiveCellPartition (m : Measure X) where
  size : ℕ
  cell : Fin size → Set X
  measurable : ∀ i, MeasurableSet (cell i)
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (cell i) (cell j)
  cover : (⋃ i, cell i) = univ
  positive : ∀ i, 0 < m (cell i)

namespace PositiveCellPartition

variable {m : Measure X} (p : PositiveCellPartition m)

/-- Mass of the input per unit reference measure in one cell. -/
noncomputable def weight (μ : Measure X) (i : Fin p.size) : ℝ≥0∞ := μ (p.cell i) / m (p.cell i)

/-- Spread the mass in each cell uniformly with respect to the reference on that cell. -/
noncomputable def average (μ : Measure X) : Measure X :=
  ∑ i, p.weight μ i • m.restrict (p.cell i)

theorem exists_mem_cell (x : X) : ∃ i, x ∈ p.cell i := by
  have hx : x ∈ ⋃ i, p.cell i := p.cover.symm ▸ mem_univ x
  exact mem_iUnion.mp hx

theorem weight_ne_top (μ : Measure X) [IsFiniteMeasure μ] (i : Fin p.size) :
    p.weight μ i ≠ ⊤ := ENNReal.div_ne_top (measure_ne_top _ _) (p.positive i).ne'

theorem weight_mul_cell [IsFiniteMeasure m] (μ : Measure X) (i : Fin p.size) :
    p.weight μ i * m (p.cell i) = μ (p.cell i) := by
  exact ENNReal.div_mul_cancel (p.positive i).ne' (measure_ne_top _ _)

/-- A function constant on the cells. -/
noncomputable def simple {A : Type*} [AddCommMonoid A] (v : Fin p.size → A) (x : X) : A :=
  ∑ i, (p.cell i).indicator (fun _ ↦ v i) x

theorem simple_on {A : Type*} [AddCommMonoid A] (v : Fin p.size → A) {i : Fin p.size}
    {x : X} (hx : x ∈ p.cell i) : p.simple v x = v i := by
  classical
  rw [simple, Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hji
    exact indicator_of_notMem (fun hj ↦ Set.disjoint_left.mp (p.disjoint hji) hj hx) _
  · simp

theorem integrable_simple (ν : Measure X) [IsFiniteMeasure ν] (v : Fin p.size → ℝ) :
    Integrable (p.simple v) ν :=
  integrable_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (p.measurable i))

theorem integral_simple (ν : Measure X) [IsFiniteMeasure ν] (v : Fin p.size → ℝ) :
    (∫ x, p.simple v x ∂ν) = ∑ i, ν.real (p.cell i) * v i := by
  unfold simple
  rw [integral_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (p.measurable i))]
  simp only [integral_indicator_const _ (p.measurable _), smul_eq_mul]

theorem average_cell [IsFiniteMeasure m] (μ : Measure X) (i : Fin p.size) :
    p.average μ (p.cell i) = μ (p.cell i) := by
  classical
  rw [average, Measure.finsetSum_apply, Finset.sum_eq_single i]
  · simpa [Measure.smul_apply, Measure.restrict_apply (p.measurable i)] using p.weight_mul_cell μ i
  · intro j _ hji
    simp [Measure.smul_apply, Measure.restrict_apply (p.measurable i),
      Set.disjoint_iff_inter_eq_empty.mp (p.disjoint hji.symm)]
  · simp

theorem average_mass [IsFiniteMeasure m] (μ : Measure X) : p.average μ univ = μ univ := by
  rw [← p.cover, measure_iUnion (fun _ _ h ↦ p.disjoint h) p.measurable,
    measure_iUnion (μ := μ) (fun _ _ h ↦ p.disjoint h) p.measurable]
  simp only [p.average_cell]

noncomputable def finiteAverage [IsFiniteMeasure m] (μ : FiniteMeasure X) : FiniteMeasure X :=
  ⟨p.average μ, ⟨by rw [p.average_mass]; exact measure_lt_top _ _⟩⟩

private theorem measurable_weight_simple (μ : Measure X) : Measurable (p.simple (p.weight μ)) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ measurable_const.indicator (p.measurable i))

theorem average_eq_withDensity (μ : Measure X) : p.average μ = m.withDensity (p.simple (p.weight μ)) := by
  let f (i : Fin p.size) := (p.cell i).indicator (fun _ ↦ p.weight μ i)
  have heq : p.simple (p.weight μ) = ∑' i, f i := by
    funext x
    simp [simple, tsum_fintype, Finset.sum_apply, f]
  rw [heq, withDensity_tsum (fun i ↦ measurable_const.indicator (p.measurable i)), Measure.sum_fintype]
  simp only [average, withDensity_indicator (p.measurable _), withDensity_const]

theorem average_ac (μ : Measure X) : p.average μ ≪ m := by
  rw [p.average_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem average_rnDeriv_on_cell [IsFiniteMeasure m] (μ : Measure X) (i : Fin p.size) :
    ∀ᵐ x ∂m.restrict (p.cell i), (p.average μ).rnDeriv m x = p.weight μ i := by
  rw [p.average_eq_withDensity]
  filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_withDensity m (p.measurable_weight_simple μ)),
    ae_restrict_mem (p.measurable i)] with x hd hx
  exact hd.trans (p.simple_on _ hx)

theorem ae_toReal_rnDeriv_le [IsFiniteMeasure m] (μ : Measure X) {u : ℝ}
    (h : ∀ i, (p.weight μ i).toReal ≤ u) :
    ∀ᵐ x ∂m, ((p.average μ).rnDeriv m x).toReal ≤ u := by
  rw [p.average_eq_withDensity]
  filter_upwards [Measure.rnDeriv_withDensity m (p.measurable_weight_simple μ)] with x hd
  obtain ⟨i, hi⟩ := p.exists_mem_cell x
  rw [hd, p.simple_on _ hi]
  exact h i

end PositiveCellPartition
end EVIPaper
