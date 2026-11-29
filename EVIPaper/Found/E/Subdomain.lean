module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.M.Subdomain

/-! Author: codex. Extension by zero preserves cone-plan costs and the HK infimum. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [Dist X] {s : Set X}

/-- Extension of any finite plan keeps its cost, even when the base distance is only a
function. The subtype carries the restriction of that function. -/
theorem conePlanCost_map_subtypeInclusion (hs : MeasurableSet s)
    (α : FiniteMeasure (PhysicalCone s × PhysicalCone s)) :
    letI : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
    conePlanCost (α.map ConePair.subtypeInclusion) = conePlanCost α := by
  let _ : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
  change (∫⁻ p, cost p.1 p.2 ∂(α : Measure _).map (ConePair.subtypeInclusion (s := s))) = _
  rw [(ConePair.measurableEmbedding_subtypeInclusion hs).lintegral_map]
  apply lintegral_congr
  rintro ⟨⟨_ | _⟩, ⟨_ | _⟩⟩ <;> rfl

/-- Every feasible ambient plan is the extension of a feasible subdomain plan of equal cost. -/
theorem hkCostInf_extend (hs : MeasurableSet s) (μ ν : HKMeasure s) :
    letI : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
    hkCostInf μ.extend ν.extend = hkCostInf μ ν := by
  let _ : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
  apply le_antisymm
  · apply le_iInf
    intro α
    exact (hkCostInf_le_cost ((admissiblePlan_extend_iff hs μ ν α.1).mpr α.2)).trans_eq
      (conePlanCost_map_subtypeInclusion hs α.1)
  · apply le_iInf
    intro β
    let α := β.1.comap (ConePair.subtypeInclusion (s := s))
    have he : α.map ConePair.subtypeInclusion = β.1 := β.2.map_comap_subtypeInclusion hs
    have ha : AdmissiblePlan μ ν α := (admissiblePlan_extend_iff hs μ ν α).mp (he ▸ β.2)
    calc
      hkCostInf μ ν ≤ conePlanCost α := hkCostInf_le_cost ha
      _ = conePlanCost (α.map ConePair.subtypeInclusion) :=
        (conePlanCost_map_subtypeInclusion hs α).symm
      _ = conePlanCost β.1 := congrArg conePlanCost he

/-- HK on a measurable subdomain agrees with ambient HK between the extensions by zero. -/
theorem hkDistance_extend (hs : MeasurableSet s) (μ ν : HKMeasure s) :
    letI : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
    hkDistance μ.extend ν.extend = hkDistance μ ν := by
  let _ : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
  exact congrArg (fun q : ℝ≥0∞ ↦ Real.sqrt q.toReal) (hkCostInf_extend hs μ ν)

/-- The angular formula for probabilities is preserved even on a measurable subset
whose induced metric is incomplete. -/
theorem shkAngle_extend (hs : MeasurableSet s) (μ ν : SHKMeasure s) :
    letI : Dist s := ⟨fun x y ↦ dist (x : X) (y : X)⟩
    Real.arccos (1 - hkDistance μ.extend.toHKMeasure ν.extend.toHKMeasure ^ 2 / 2) =
      Real.arccos (1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2) := by
  exact congrArg (fun d : ℝ ↦ Real.arccos (1 - d ^ 2 / 2))
    (hkDistance_extend hs μ.toHKMeasure ν.toHKMeasure)

end EVIPaper
