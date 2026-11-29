/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.Basic

/-! codex, 2026-11-18. Cost equality needed for the E12 cone-plan splitting checkpoint. -/

namespace Codex.OptimalPlanParts

open MeasureTheory EVIPaper

variable {X : Type*} [MeasurableSpace X] [Dist X]

/-- If the sum of two admissible finite cone plans is optimal for the sum of
their endpoints, each piece is optimal for its own endpoints, and the squared
distances add. The split and optimality of the total plan are explicit inputs. -/
theorem optimal_parts {μ₀ μ₁ ν₀ ν₁ : HKMeasure X}
    {α β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ₀ μ₁ α) (hβ : AdmissiblePlan ν₀ ν₁ β)
    (hopt : conePlanCost (α + β) =
      hkCostInf ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩) :
    conePlanCost α = hkCostInf μ₀ μ₁ ∧ conePlanCost β = hkCostInf ν₀ ν₁ ∧
      hkDistance ⟨μ₀.toFiniteMeasure + ν₀.toFiniteMeasure⟩ ⟨μ₁.toFiniteMeasure + ν₁.toFiniteMeasure⟩ ^ 2 =
        hkDistance μ₀ μ₁ ^ 2 + hkDistance ν₀ ν₁ ^ 2 := by
  have hfirst := hkCostInf_le_cost hα
  have hsecond := hkCostInf_le_cost hβ
  have hsplit := le_antisymm (hkCostInf_add_le μ₀ μ₁ ν₀ ν₁) (by
    rw [← hopt, conePlanCost_add]
    exact add_le_add hfirst hsecond)
  have hsum := hopt.trans hsplit
  rw [conePlanCost_add] at hsum
  have hi := hkCostInf_ne_top μ₀ μ₁
  have hj := hkCostInf_ne_top ν₀ ν₁
  have hfinite : conePlanCost α + conePlanCost β ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.add_ne_top.mpr ⟨hi, hj⟩
  obtain ⟨hαfin, hβfin⟩ := ENNReal.add_ne_top.mp hfinite
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hαfin hβfin, ENNReal.toReal_add hi hj] at hreal
  have hfirstReal := ENNReal.toReal_mono hαfin hfirst
  have hsecondReal := ENNReal.toReal_mono hβfin hsecond
  refine ⟨le_antisymm ?_ hfirst, le_antisymm ?_ hsecond, ?_⟩
  · exact (ENNReal.toReal_le_toReal hαfin hi).mp (by linarith only [hreal, hsecondReal])
  · exact (ENNReal.toReal_le_toReal hβfin hj).mp (by linarith only [hreal, hfirstReal])
  · simp only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsplit, ENNReal.toReal_add hi hj]

#print axioms optimal_parts

end Codex.OptimalPlanParts
