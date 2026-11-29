/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import AngularCutoffChecks
import EVIPaper.Found.E.PlanSplitting

/-! codex. Singleton target in the right-angle example, after normalization. -/
open MeasureTheory EVIPaper Set PhysicalCone

namespace CutoffSourceAtoms

private abbrev Pair := PhysicalCone ℝ × PhysicalCone ℝ

private theorem selected_legs (p : PhysicalCone ℝ) (y : ℝ) :
    homogeneousMarginalAt 0 ((FiniteMeasureOps.pointMass (p, (apex : PhysicalCone ℝ)) +
      FiniteMeasureOps.pointMass ((apex : PhysicalCone ℝ), unitLift y)).restrict
        (ConePair.targetOver {y})) = 0 := by
  let A : Set Pair := ConePair.targetOver {y}
  have hA : MeasurableSet A := ConePair.measurableSet_targetOver (measurableSet_singleton y)
  have hleft : (p, apex) ∉ A := by simp [A, ConePair.targetOver, positive, apex]
  have hright : ((apex : PhysicalCone ℝ), unitLift y) ∈ A := by
    change unitLift y ∈ positive '' (Prod.fst ⁻¹' ({y} : Set ℝ))
    exact ⟨(y, ⟨1, by norm_num⟩), mem_singleton y, rfl⟩
  have hz : homogeneousMarginal (Measure.dirac (apex : PhysicalCone ℝ)) = 0 := by
    simpa only [Measure.map_dirac' measurable_const] using
      (homogeneousMarginal_const_apex (X := ℝ) (Measure.dirac (0 : ℝ)))
  change homogeneousMarginal (((Measure.dirac (p, (apex : PhysicalCone ℝ)) +
    Measure.dirac ((apex : PhysicalCone ℝ), unitLift y)).restrict A).map Prod.fst) = 0
  classical
  rw [Measure.restrict_add, restrict_dirac' hA, restrict_dirac' hA, ite_eq_right hleft,
    ite_eq_left hright, zero_add, Measure.map_dirac' measurable_fst]
  exact hz

theorem source_zero : homogeneousMarginalAt 0
    ((cutoffPlan (FiniteMeasureOps.pointMass (unitLift (0 : ℝ), unitLift (Real.pi / 2)))).restrict
      (ConePair.targetOver {Real.pi / 2})) = 0 := by
  apply Eq.trans (congrArg (fun β : FiniteMeasure Pair ↦
    homogeneousMarginalAt 0 (β.restrict (ConePair.targetOver {Real.pi / 2}))) AngularCutoffChecks.right_angle)
  exact selected_legs (unitLift 0) (Real.pi / 2)

#print axioms source_zero

end CutoffSourceAtoms
