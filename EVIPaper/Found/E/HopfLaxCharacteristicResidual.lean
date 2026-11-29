module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicEndpoints
public import EVIPaper.Found.E.LETOptimalConeResidual
public import EVIPaper.Found.E.LETOptimalConeDisplacement

/-! codex. Zero ordinary residuals and uniformly short ordinary displacements
give positive endpoint factors and short characteristic displacements at an interior time. -/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positive endpoint factors and a displacement bound control all time pairs simultaneously.
Every intermediate base remains on the endpoint segment and has positive growth. -/
theorem hopfLaxCharacteristic_interval_of_endpoint_bounds {s D : ℝ} (u : E → EReal) (x : E)
    (h₀ : 0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal)
    (h₁ : 0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal)
    (hD : dist (hopfLaxCharacteristicMap s 0 u x) (hopfLaxCharacteristicMap s 1 u x) ≤ D) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharacteristicGrowth s t u x ∧
      hopfLaxCharacteristicMap s t u x ∈
        segment ℝ (hopfLaxCharacteristicMap s 0 u x) (hopfLaxCharacteristicMap s 1 u x)) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        dist (hopfLaxCharacteristicMap s a u x) (hopfLaxCharacteristicMap s b u x) ≤ D := by
  let p := hopfLaxContactGradient s u x
  let c := (forwardHopfLax s u x).toReal
  have shift {t : ℝ} (ht : t ∈ Icc 0 1) : t - s ∈ Icc (0 - s) (1 - s) :=
    ⟨sub_le_sub_right ht.1 _, sub_le_sub_right ht.2 _⟩
  constructor
  · intro t ht
    have hf := hopfLaxCharFactor_pos_of_mem_Icc (shift ht) h₀ h₁
    exact ⟨hf, hopfLaxCharGrowth_pos p hf, hopfLaxCharTarget_mem_segment p x (shift ht) h₀ h₁⟩
  · intro a ha b hb
    change dist (hopfLaxCharTarget (a - s) c p x) (hopfLaxCharTarget (b - s) c p x) ≤ D
    change dist (hopfLaxCharTarget (0 - s) c p x) (hopfLaxCharTarget (1 - s) c p x) ≤ D at hD
    rw [dist_hopfLaxCharTarget_eq_sub p x (sub_le_sub_right zero_le_one s) h₀ h₁] at hD
    rw [dist_hopfLaxCharTarget_eq_abs, abs_le]
    have hva := hopfLaxCharAngle_mem_Icc p (shift ha) h₀ h₁
    have hvb := hopfLaxCharAngle_mem_Icc p (shift hb) h₀ h₁
    change hopfLaxCharAngle (1-s) c p - hopfLaxCharAngle (0-s) c p ≤ D at hD
    constructor <;> dsimp only [c] at * <;> linarith [hva.1, hva.2, hvb.1, hvb.2]

end EVIPaper

namespace EVIPaper.LogEntropyTransport.IsTightOptimalDualPair

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- At almost every interior label of any given HK geodesic, both endpoint factors and
radii are strictly positive and the displacement obeys the ordinary optimal-plan bound.
This transfers a quantitative bound with its original constant, including equality. -/
theorem ae_characteristic_endpoints_of_zero_residual
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s D : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hends : ∀ η : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
      (∀ π : OrdinaryPlan (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure,
        objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure η.1 ≤
          objective (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure π.1) →
      (γ 0).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.fst = 0 ∧
      (γ 1).toFiniteMeasure.toMeasure.singularPart η.1.toMeasure.snd = 0 ∧
      ∀ᵐ q ∂η.1.toMeasure, dist q.1 q.2 ≤ D) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun x ↦ dualTargetPotential 1 (g x)
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure,
      x ∈ hopfLaxContactSet s u v ∧
      0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharacteristicGrowth s 0 u x ∧ 0 < hopfLaxCharacteristicGrowth s 1 u x ∧
      dist (hopfLaxCharacteristicMap s 0 u x) (hopfLaxCharacteristicMap s 1 u x) ≤ D := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let α := hopfLaxCharacteristicPlan (γ s) s 0 1 u
  obtain ⟨hadm, hcost⟩ := h.characteristicPlan_optimal hγ hs hs'
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hopt : conePlanCost α = hkCostInf (γ 0) (γ 1) := hcost.trans (hkDistance_sq _ _)
  obtain ⟨η, _, hmin⟩ := exists_ordinaryPlan_minimizes (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure
  have hm := (minimizes_on_ordinaryPlans_iff η).mpr hmin
  obtain ⟨hz₀, hz₁, _⟩ := hends η hm
  apply h.ae_characteristic_endpoints_of_plan hγ hs hs' (0 : E)
  exact (ae_both_radii_zero_or_shortPairs_of_singularParts_eq_zero hadm hopt η hm hz₀ hz₁).and
    (ae_dist_le_on_shortPairs_of_ordinary_minimizers 0 hadm hopt (fun π hp ↦ (hends π hp).2.2))

end EVIPaper.LogEntropyTransport.IsTightOptimalDualPair
