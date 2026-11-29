module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicPlan
public import EVIPaper.Found.E.LETUnitObserverPlan
import EVIPaper.Found.E.HopfLaxCharacteristicObserverGeometry

/-! Author: codex. The two-time characteristic plan and its homogeneous marginals
on the labels of a unit-source observer coupling. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A characteristic evaluation depends measurably on the first observer-label coordinate. -/
theorem measurable_hopfLaxCharacteristicConePoint_fst {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (fun z : E × E ↦ hopfLaxCharacteristicConePoint s t u z.1) :=
  (measurable_hopfLaxCharacteristicConePoint hs hs' hu t).comp measurable_fst

namespace LogEntropyTransport.UnitObserverPlan

/-- Projecting the labels to their first coordinate recovers the original source measure.
Consequently the full two-time characteristic plan is preserved. -/
theorem map_characteristic_pair {μ w : FiniteMeasure E} {C D : ℝ}
    (P : UnitObserverPlan μ w C D) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (a b : ℝ) :
    P.labels.map (fun z ↦ (hopfLaxCharacteristicConePoint s a u z.1,
      hopfLaxCharacteristicConePoint s b u z.1)) = hopfLaxCharacteristicPlan ⟨μ⟩ s a b u := by
  let pair := fun x ↦ (hopfLaxCharacteristicConePoint s a u x, hopfLaxCharacteristicConePoint s b u x)
  have hm : Measurable pair := (measurable_hopfLaxCharacteristicConePoint hs hs' hu a).prodMk
    (measurable_hopfLaxCharacteristicConePoint hs hs' hu b)
  have hf : P.labels.map Prod.fst = μ := FiniteMeasure.toMeasure_injective P.first
  change P.labels.map (pair ∘ Prod.fst) = μ.map pair
  rw [← FiniteMeasureOps.map_map _ measurable_fst hm, hf]

variable {γ : ℝ → HKMeasure E} {f g : E → EReal} {s C D : ℝ} {w : FiniteMeasure E}

/-- Any two characteristic evaluations on the observer labels give an optimal cone plan,
including equal times and the two endpoints. -/
theorem characteristicPlan_optimal (P : UnitObserverPlan (γ s).toFiniteMeasure w C D)
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let α := P.labels.map (fun z ↦ (hopfLaxCharacteristicConePoint s a u z.1,
      hopfLaxCharacteristicConePoint s b u z.1))
    AdmissiblePlan (γ a) (γ b) α ∧ conePlanCost α = hkCostInf (γ a) (γ b) := by
  intro u α
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x := half_floor_le_dualSourcePotential_one _
  change AdmissiblePlan (γ a) (γ b) (P.labels.map _) ∧ conePlanCost (P.labels.map _) = _
  rw [P.map_characteristic_pair hs hs' hu a b]
  obtain ⟨hadm, hcost⟩ := h.characteristicPlan_optimal hγ hs hs' ha hb
  exact ⟨hadm, hcost.trans (hkDistance_sq _ _)⟩

/-- The homogeneous marginal of each characteristic evaluation is the geodesic measure
at that time. -/
theorem homogeneous_characteristic (P : UnitObserverPlan (γ s).toFiniteMeasure w C D)
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    homogeneousMarginal (P.labels.toMeasure.map (fun z ↦ hopfLaxCharacteristicConePoint s t u z.1)) =
      (γ t).toFiniteMeasure.toMeasure := by
  intro u
  let F := fun z : E × E ↦ hopfLaxCharacteristicConePoint s t u z.1
  have hm : Measurable F := measurable_hopfLaxCharacteristicConePoint_fst hs hs'
    (fun x ↦ half_floor_le_dualSourcePotential_one (f x)) t
  have hmarg := (P.characteristicPlan_optimal h hγ hs hs' ht ht).1.1
  change homogeneousMarginal ((P.labels.toMeasure.map (fun z ↦ (F z, F z))).fst) = _ at hmarg
  rwa [Measure.fst_map_prodMk hm hm] at hmarg

omit [BorelSpace E] in
/-- At the label time the first cone point is the unit lift, giving the observer's exact cost. -/
theorem characteristic_self_cost (P : UnitObserverPlan (γ s).toFiniteMeasure w C D)
    (u : E → EReal) :
    (∫ z, dist (hopfLaxCharacteristicConePoint s s u z.1) (P.observer z) ^ 2 ∂P.labels.toMeasure) =
      hkDistance (γ s) ⟨w⟩ ^ 2 := by
  simpa only [hopfLaxCharacteristicConePoint_self, observer] using P.cost

end LogEntropyTransport.UnitObserverPlan
end EVIPaper
