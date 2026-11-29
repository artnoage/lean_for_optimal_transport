/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxCharacteristicResidual
import EVIPaper.Found.E.HopfLaxCharacteristicConfinement
import Mathlib.Tactic

/-! codex. Strict regressions for inactive cone mass and the characteristic pullback.
The double apex must remain an allowed exception, a zero target leaves the whole source
unmatched, and a zero ordinary displacement bound forces equality of the actual targets. -/

namespace CharacteristicResidualChecks

open MeasureTheory EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone
  EVIPaper.FiniteMeasureOps Set

/-- Ordinary cone mass at the double apex is invisible to both endpoints and the cost.
It prevents replacing the short-or-double-apex conclusion by shortness alone. -/
theorem double_apex_atom :
    let z : PhysicalCone ℝ × PhysicalCone ℝ := (apex, apex)
    let α := pointMass z
    AdmissiblePlan ⟨0⟩ ⟨0⟩ α ∧ conePlanCost α = hkCostInf (⟨0⟩ : HKMeasure ℝ) ⟨0⟩ ∧
      α.toMeasure (ConePair.shortPairs ℝ)ᶜ = 1 ∧
      ¬ (∀ᵐ p ∂α.toMeasure, p ∈ ConePair.shortPairs ℝ) := by
  intro z α
  have he : (pointMass (0 : ℝ)).map (fun _ ↦ z) = α :=
    FiniteMeasure.toMeasure_injective (Measure.map_dirac' measurable_const 0)
  have ha : AdmissiblePlan ⟨0⟩ ⟨0⟩ α := by
    constructor <;> rw [← he] <;> exact homogeneousMarginalAt_const_apex _ _
  refine ⟨ha, ha.cost_zero_right.trans (hkCostInf_zero_right ⟨0⟩).symm, ?_, ?_⟩
  · simp [α, pointMass, z, ConePair.shortPairs]
  · simp [α, pointMass, ae_dirac_eq, z, ConePair.shortPairs]

/-- Every plan to the zero target is optimal, and its entire source marginal is inactive.
This exercises the singular-residual identity at a degenerate endpoint. -/
theorem full_source_residual_to_zero {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : FiniteMeasure X)
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (ha : AdmissiblePlan ⟨μ⟩ ⟨0⟩ α) :
    conePlanCost α = hkCostInf ⟨μ⟩ ⟨0⟩ ∧
      homogeneousMarginalAt 0 (α.restrict (ConePair.shortPairs X)ᶜ) = μ.toMeasure := by
  have hc := ha.cost_zero_right.trans (hkCostInf_zero_right ⟨μ⟩).symm
  let η : OrdinaryPlan μ 0 := ⟨0, by simp⟩
  have hmin : ∀ π : OrdinaryPlan μ 0, objective μ 0 η.1 ≤ objective μ 0 π.1 := fun π ↦
    (minimizes_iff_eq_zero_of_zero_endpoint (Or.inr rfl) 0).mpr rfl π.1
  have hr := (homogeneousMarginals_inactive_eq_singularParts_of_optimal ha hc η hmin).1
  exact ⟨hc, by simpa [η] using hr⟩

/-- A concrete unit source has a full unit residual when destroyed at the apex. -/
theorem unit_source_residual_to_zero :
    let μ := pointMass (0 : ℝ)
    let α := apexSplitPlan (⟨μ⟩ : HKMeasure ℝ) ⟨0⟩
    AdmissiblePlan ⟨μ⟩ ⟨0⟩ α ∧ conePlanCost α = hkCostInf ⟨μ⟩ ⟨0⟩ ∧
      homogeneousMarginalAt 0 (α.restrict (ConePair.shortPairs ℝ)ᶜ) = Measure.dirac 0 := by
  intro μ α
  have ha := apexSplitPlan_admissible (⟨μ⟩ : HKMeasure ℝ) ⟨0⟩
  exact ⟨ha, full_source_residual_to_zero μ ha⟩

/-- Right-angle unit pairs are inactive, but are not strictly long either. -/
theorem right_angle_classification :
    let z := (unitLift (0 : ℝ), unitLift (Real.pi / 2))
    0 < radius z.1 ∧ 0 < radius z.2 ∧ z ∉ ConePair.shortPairs ℝ ∧
      z ∉ ConePair.longPairs ℝ ∧ coneMatch (0 : ℝ) z = 0 := by
  intro z
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  refine ⟨by simp [z], by simp [z], ?_, ?_, ?_⟩
  · intro hz
    have h := (ConePair.positive_mem_shortPairs_iff (0, ⟨1, by norm_num⟩)
      (Real.pi / 2, ⟨1, by norm_num⟩)).mp hz
    exact (lt_irrefl _ (hd ▸ h))
  · intro hz
    have h := (ConePair.positive_mem_longPairs_iff (0, ⟨1, by norm_num⟩)
      (Real.pi / 2, ⟨1, by norm_num⟩)).mp hz
    exact (lt_irrefl _ (hd ▸ h))
  · change 1 * 1 * Real.cos (min (dist (0 : ℝ) (Real.pi / 2)) (Real.pi / 2)) = 0
    simp [hd]

/-- The unrestricted constant in the ordinary displacement hypothesis includes zero:
the two actual characteristic targets then agree on the same interior conull set. -/
theorem zero_displacement_targets_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {γ : ℝ → HKMeasure E} {f g : E → EReal}
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hends : ∀ η : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
      (∀ π : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
        objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure η.1 ≤
          objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure π.1) →
      (γ 0).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.fst = 0 ∧
      (γ 1).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.snd = 0 ∧
      ∀ᵐ q ∂η.1.toMeasure, dist q.1 q.2 ≤ 0) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure,
      0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharacteristicGrowth s 0 u x ∧
      0 < hopfLaxCharacteristicGrowth s 1 u x ∧
      hopfLaxCharacteristicMap s 0 u x = hopfLaxCharacteristicMap s 1 u x := by
  filter_upwards [h.ae_characteristic_endpoints_of_zero_residual hγ hs hs' hends] with x hx
  exact ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, dist_le_zero.mp hx.2.2.2.2.2⟩

#print axioms double_apex_atom
#print axioms full_source_residual_to_zero
#print axioms unit_source_residual_to_zero
#print axioms right_angle_classification
#print axioms zero_displacement_targets_eq

/-- codex. Even with complete annihilation, one Borel set works at every time,
including the time at which the paths reach the apex. -/
example {γ : ℝ → HKMeasure ℝ} (hγ : Sec2.IsGeodesic γ) (hz : γ 1 = ⟨0⟩)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {S : Set ℝ} (hS : Convex ℝ S)
    (h₀ : (γ 0).toFiniteMeasure.toMeasure.support ⊆ S) :
    ∃ (u : ℝ → EReal) (Y : Set ℝ), MeasurableSet Y ∧ (γ s).toFiniteMeasure.toMeasure Yᶜ = 0 ∧
      ∀ x ∈ Y, ∀ t ∈ Icc (0 : ℝ) 1, hopfLaxCharacteristicConePoint s t u x ∈
        range (subtypeInclusion (s := S)) := by
  have h₁ : (γ 1).toFiniteMeasure.toMeasure.support ⊆ S := by
    rw [hz]
    change (0 : Measure ℝ).support ⊆ S
    simp
  obtain ⟨u, Y, hm, hf, hp, _⟩ :=
    CharacteristicConfinement.exists_confined_characteristic_lift hγ hs hs' hS h₀ h₁
  exact ⟨u, Y, hm, hf, fun x hx ↦ (hp x hx).2⟩

end CharacteristicResidualChecks
