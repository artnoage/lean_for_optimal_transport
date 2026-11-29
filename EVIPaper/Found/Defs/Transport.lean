module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.Defs.PhysicalCone

/-! Author: codex. Homogeneous marginals and the extended cone-transport infimum.
All objects are defined on measures. Feasibility and finiteness are proved separately;
there is no use of `toReal` or square root in this file. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Project the positive part with the square-radius weight. Apex mass contributes zero.
No arbitrary base point, or nonemptiness assumption on the base, is needed. -/
noncomputable def homogeneousMarginal (α : Measure (PhysicalCone X)) : Measure X :=
  ((α.comap PhysicalCone.positive).withDensity
    (fun p : X × Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal (p.2.1 ^ 2))).map Prod.fst

/-- The endpoint homogeneous marginal of a cone-pair plan. -/
noncomputable def homogeneousMarginalAt (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Measure X :=
  homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map
    (fun p ↦ if i = 0 then p.1 else p.2))

/-- Exact endpoint constraints, with no metric or optimality assumptions. -/
def AdmissiblePlan (μ ν : HKMeasure X)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : Prop :=
  homogeneousMarginalAt 0 α = (μ.toFiniteMeasure : Measure X) ∧
    homogeneousMarginalAt 1 α = (ν.toFiniteMeasure : Measure X)

/-- Integrated nonnegative physical cone cost. -/
noncomputable def conePlanCost [Dist X]
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) : ℝ≥0∞ :=
  ∫⁻ p, PhysicalCone.cost p.1 p.2 ∂(α : Measure (PhysicalCone X × PhysicalCone X))

/-- The squared HK transport infimum in extended nonnegative reals.
The nonempty feasible set and the finite upper bound must be proved before real coercion. -/
noncomputable def hkCostInf [Dist X] (μ ν : HKMeasure X) : ℝ≥0∞ :=
  ⨅ α : {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α},
    conePlanCost α.1

end EVIPaper
