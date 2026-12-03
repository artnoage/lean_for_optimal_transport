module

/- Written by codex. -/

public import GradientFlows.Ch5.ConvexHull
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Rational convex combinations of Dirac measures

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Remark 5.1.2,
p. 108, following (5.1.7). Rational finite convex combinations of Dirac probabilities
at points of a dense subset are narrowly dense. For a countable dense subset they
form a countable family.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace GradientFlows

/-- Every finite real probability vector is a limit of strictly positive rational probability
vectors with the same index set. -/
theorem exists_pos_rat_weights_tendsto {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    ∃ q : ℕ → ι → ℚ, (∀ n i, 0 < q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      ∀ i, Tendsto (fun n ↦ (q n i : ℝ)) atTop (𝓝 (w i)) := by
  have he (n : ℕ) (i : ι) : ∃ r : ℚ, w i < (r : ℝ) ∧ (r : ℝ) < w i + 1 / (n + 1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r hlo hhi using he
  have hr (i : ι) : Tendsto (fun n ↦ (r n i : ℝ)) atTop (𝓝 (w i)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (w i))
      (fun n ↦ (hlo n i).le) (fun n ↦ (hhi n i).le)
  let total (n : ℕ) := ∑ i, r n i
  have htotal (n : ℕ) : 0 < total n := by
    have h : (0 : ℝ) < ∑ i, (r n i : ℝ) := calc
      0 < ∑ i, w i := hs ▸ zero_lt_one
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ (hlo n i).le
    exact_mod_cast h
  have hlim : Tendsto (fun n ↦ (total n : ℝ)) atTop (𝓝 1) := by
    simpa only [total, Rat.cast_sum, hs] using tendsto_finsetSum Finset.univ (fun i _ ↦ hr i)
  refine ⟨fun n i ↦ r n i / total n, fun n i ↦ div_pos ?_ (htotal n), ?_, ?_⟩
  · exact_mod_cast (hw i).trans_lt (hlo n i)
  · intro n
    rw [← Finset.sum_div, div_self (htotal n).ne']
  · intro i
    simpa only [Rat.cast_div, div_one, Pi.div_def] using (hr i).div hlim one_ne_zero

variable {X : Type*} [MeasurableSpace X]

/-- Finite convex combinations of probability measures in `K` with rational coefficients. -/
def rationalConvexCombinations (K : Set (ProbabilityMeasure X)) : Set (ProbabilityMeasure X) :=
  {μ | ∃ (m : ℕ) (q : Fin m → ℚ) (ν : Fin m → K), (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
    μ.toMeasure = ∑ i, ENNReal.ofReal (q i : ℝ) • (ν i).val.toMeasure}

/-- A countable family has only countably many rational finite convex combinations. -/
theorem countable_rationalConvexCombinations {K : Set (ProbabilityMeasure X)} (hK : K.Countable) :
    (rationalConvexCombinations K).Countable := by
  let : Countable K := hK.to_subtype
  let mix (p : (m : ℕ) × (Fin m → ℚ) × (Fin m → K)) : Measure X :=
    ∑ i, ENNReal.ofReal (p.2.1 i : ℝ) • (p.2.2 i).val.toMeasure
  refine ((countable_range mix).preimage (f := ProbabilityMeasure.toMeasure)
    Subtype.val_injective).mono ?_
  rintro μ ⟨m, q, ν, -, -, hμ⟩
  exact ⟨⟨m, q, ν⟩, hμ.symm⟩

section Closure

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- Rational and real finite convex combinations have the same narrow closure. -/
theorem closure_rationalConvexCombinations (K : Set (ProbabilityMeasure X)) :
    closure (rationalConvexCombinations K) = closure (convexCombinations K) := by
  apply le_antisymm
  · apply closure_mono
    rintro μ ⟨m, q, ν, hq, hs, hμ⟩
    refine ⟨Fin m, inferInstance, fun i ↦ (q i : ℝ), fun i ↦ (ν i).val,
      fun i ↦ Rat.cast_nonneg.mpr (hq i), ?_, fun i ↦ (ν i).property, hμ⟩
    change ∑ i, (q i : ℝ) = 1
    exact_mod_cast hs
  · apply closure_minimal _ isClosed_closure
    rintro μ ⟨ι, _, w, ν, hw, hs, hK, hμ⟩
    obtain ⟨q, hq, hsum, hlim⟩ := exists_pos_rat_weights_tendsto w hw hs
    have hn (n : ℕ) (i : ι) : 0 ≤ (q n i : ℝ) := by exact_mod_cast (hq n i).le
    have hs' (n : ℕ) : ∑ i, (q n i : ℝ) = 1 := by exact_mod_cast hsum n
    let μn (n : ℕ) : ProbabilityMeasure X :=
      ⟨_, isProbabilityMeasure_sum (hn n) (hs' n) ν⟩
    apply mem_closure_of_tendsto (f := μn) (b := atTop)
    · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      simp only [μn, ProbabilityMeasure.coe_mk, hμ, integral_sum_measure_eq hw ν f,
        integral_sum_measure_eq (hn _) ν f]
      exact tendsto_finsetSum _ fun i _ ↦ (hlim i).mul_const _
    · refine Eventually.of_forall fun n ↦ ?_
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, fun j ↦ q n (e j), fun j ↦ ⟨ν (e j), hK (e j)⟩,
        fun j ↦ (hq n (e j)).le, (e.sum_comp _).trans (hsum n), ?_⟩
      exact (e.sum_comp (fun i ↦ ENNReal.ofReal (q n i : ℝ) • (ν i).toMeasure)).symm

end Closure

/-- AGS Remark 5.1.2, p. 108. Finite rational convex combinations of Dirac measures at
points of any dense subset of a separable pseudometric Borel space are narrowly dense. -/
theorem dense_rationalConvexCombinations_diracProba [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [BorelSpace X] {D : Set X} (hD : Dense D) :
    Dense (rationalConvexCombinations (diracProba '' D)) := by
  intro μ
  have : Nonempty X := μ.nonempty
  rw [closure_rationalConvexCombinations, mem_closure_convexCombinations_iff]
  intro f s hs
  have hbound : D ⊆ {x | f x ≤ s} := by
    intro x hx
    have h := hs (diracProba x) ⟨x, hx, rfl⟩
    rwa [show (diracProba x).toMeasure = Measure.dirac x from rfl,
      integral_dirac' f x f.continuous.stronglyMeasurable] at h
  have hall (x : X) : f x ≤ s :=
    closure_minimal hbound (isClosed_le f.continuous continuous_const) (hD x)
  simpa using integral_mono (f.integrable μ.toMeasure) (integrable_const s) hall

end GradientFlows
