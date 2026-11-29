/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.PlanSplitting
import EVIPaper.Found.E.LETConcentration

/-! codex. Check the exact translation from the finite-objective statements in
Appendix A to the open neighborhood and the ambient-ball bound in Lemma 2.22. -/

namespace AppendixScope

open EVIPaper EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal

theorem cost_in_real_units {X : Type*} [PseudoMetricSpace X] (x y : X)
    (h : dist x y < Real.pi / 2) :
    (cost (x, y)).toReal = -2 * Real.log (Real.cos (dist x y)) := by
  have hcos : 0 < Real.cos (dist x y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, dist_nonneg (x := x) (y := y)], h⟩
  have hlog := Real.log_nonpos hcos.le (Real.cos_le_one (dist x y))
  rw [cost, ite_eq_left h, ENNReal.toReal_ofReal (by linarith)]

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem concentration_and_mass {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (h : objective μ ν γ ≠ ⊤) (F : Set X) (o : X) (r : ℝ) :
    selectedSource μ γ F {x | ∀ y ∈ F, Real.pi / 2 ≤ dist x y} = 0 ∧
      selectedSource μ γ (Metric.ball o (r + Real.pi / 2))ᶜ univ ≤
        (μ : Measure X) (Metric.ball o r)ᶜ := by
  constructor
  · convert selectedSource_compl_thickening h F using 2
    ext x
    simp [Metric.mem_thickening_iff]
  · simpa using selectedSource_farCut_preimage_ball h LipschitzWith.id o r

#check AdmissiblePlan.splitTarget_optimal
#print axioms cost_in_real_units
#print axioms concentration_and_mass

end AppendixScope
