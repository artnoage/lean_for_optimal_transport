module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicPlan
public import EVIPaper.Found.E.LETFromCone
import Mathlib.Tactic

/-!
Author: codex. Positive endpoints of short characteristic pairs.

The squared-growth chord excludes two collapsed endpoints. On the contact set, a short
endpoint pair therefore has positive factors and radii, and its cone base coordinates are
the actual characteristic targets. An almost-everywhere statement on the endpoint plan
pulls back to a single conull statement for the interior measure. The input asserting
shortness or two zero radii is explicit; zero singular residuals are handled separately.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone LogEntropyTransport

private theorem radii_pos_of_shortPairs {X : Type*} [PseudoMetricSpace X]
    {z : PhysicalCone X × PhysicalCone X} (hz : z ∈ ConePair.shortPairs X) :
    0 < radius z.1 ∧ 0 < radius z.2 := by
  constructor
  · by_contra! hn
    have he : z.1 = apex := (radius_eq_zero_iff _).mp
      (le_antisymm hn (radius_nonneg _))
    simp [ConePair.shortPairs, he] at hz
  · by_contra! hn
    have he : z.2 = apex := (radius_eq_zero_iff _).mp
      (le_antisymm hn (radius_nonneg _))
    simp [ConePair.shortPairs, he] at hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The radius of the physical characteristic is its real growth, also when it is zero. -/
@[simp] theorem radius_hopfLaxCharacteristicConePoint (s t : ℝ) (u : E → EReal) (x : E) :
    radius (hopfLaxCharacteristicConePoint s t u x) = hopfLaxCharacteristicGrowth s t u x := by
  change radius (scale ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ)
    (unitLift (hopfLaxCharacteristicMap s t u x))) = hopfLaxCharacteristicGrowth s t u x
  have hn : 0 ≤ hopfLaxCharacteristicGrowth s t u x := hopfLaxCharGrowth_nonneg _ _ _
  rw [radius_scale (NNReal.coe_nonneg _), radius_unitLift, mul_one, Real.coe_toNNReal _ hn]

/-- The characteristic cannot have both endpoint radii zero. The squared-growth chord
proves this even without contact or semicontinuity assumptions on the potential. -/
theorem hopfLaxCharacteristicConePoint_endpoints_not_both_zero {s : ℝ}
    (hs : s ∈ Icc 0 1) (u : E → EReal) (x : E) :
    ¬ (radius (hopfLaxCharacteristicConePoint s 0 u x) = 0 ∧
      radius (hopfLaxCharacteristicConePoint s 1 u x) = 0) := by
  simp only [radius_hopfLaxCharacteristicConePoint]
  rintro ⟨h₀, h₁⟩
  have hc := hopfLaxCharacteristicGrowth_chord s u x
  have hn : 0 ≤ s * (1 - s) *
      (4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) :=
    mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (by positivity)
  rw [h₀, h₁] at hc
  nlinarith only [hc, hn]

/-- At positive radius the physical cone base is the actual characteristic target,
independently of the default point used to represent the apex. -/
theorem baseWithDefault_hopfLaxCharacteristicConePoint {s t : ℝ} {u : E → EReal}
    (o x : E) (hq : 0 < hopfLaxCharacteristicGrowth s t u x) :
    baseWithDefault o (hopfLaxCharacteristicConePoint s t u x) =
      hopfLaxCharacteristicMap s t u x := by
  have hr : 0 < ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ hq.le]
    exact hq
  change baseWithDefault o (scale ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ)
    (unitLift (hopfLaxCharacteristicMap s t u x))) = hopfLaxCharacteristicMap s t u x
  rw [unitLift, scale_positive hr]
  rfl

/-- On a contact characteristic a positive radius forces the corresponding factor to
be positive, including at either endpoint of the time interval. -/
theorem hopfLaxCharFactor_pos_of_characteristicGrowth_pos {s t : ℝ} (hs : 0 < s)
    (hs' : s < 1) (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (hls : LowerSemicontinuous u)
    (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u) {x : E}
    (hx : x ∈ hopfLaxContactSet s u v) (hq : 0 < hopfLaxCharacteristicGrowth s t u x) :
    0 < hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal := by
  apply (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x).lt_of_ne'
  intro hz
  have hg := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu hls hus huv hx hz
  have hzero := (hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hg).2.trans hz
  exact hq.ne' hzero

/-- A short endpoint pair of a contact characteristic has two positive factors and
growths. Its projected-base distance equals the distance between the actual targets. -/
theorem hopfLaxCharacteristic_endpoints_of_short {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y)
    (hls : LowerSemicontinuous u) (hus : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {x : E} (hx : x ∈ hopfLaxContactSet s u v) (o : E)
    (hshort : (hopfLaxCharacteristicConePoint s 0 u x,
      hopfLaxCharacteristicConePoint s 1 u x) ∈ ConePair.shortPairs E) :
    0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal ∧
      0 < hopfLaxCharacteristicGrowth s 0 u x ∧
      0 < hopfLaxCharacteristicGrowth s 1 u x ∧
      dist (basePair o (hopfLaxCharacteristicConePoint s 0 u x,
        hopfLaxCharacteristicConePoint s 1 u x)).1
        (basePair o (hopfLaxCharacteristicConePoint s 0 u x,
          hopfLaxCharacteristicConePoint s 1 u x)).2 =
        dist (hopfLaxCharacteristicMap s 0 u x) (hopfLaxCharacteristicMap s 1 u x) := by
  have hq := radii_pos_of_shortPairs hshort
  simp only [radius_hopfLaxCharacteristicConePoint] at hq
  refine ⟨hopfLaxCharFactor_pos_of_characteristicGrowth_pos hs hs' ⟨le_rfl, zero_le_one⟩
    hu hls hus huv hx hq.1,
    hopfLaxCharFactor_pos_of_characteristicGrowth_pos hs hs' ⟨zero_le_one, le_rfl⟩
      hu hls hus huv hx hq.2, hq.1, hq.2, ?_⟩
  simp only [basePair, baseWithDefault_hopfLaxCharacteristicConePoint o x hq.1,
    baseWithDefault_hopfLaxCharacteristicConePoint o x hq.2]

namespace LogEntropyTransport.IsTightOptimalDualPair

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- Pull a short-pair and base-distance condition on the actual endpoint plan back to
the interior label measure. The two-apex alternative is impossible, and all conclusions
hold on one conull set. There is no sign assumption on the distance bound `D`. -/
theorem ae_characteristic_endpoints_of_plan
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s D : ℝ} (hs : 0 < s) (hs' : s < 1) (o : E) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let v := fun y ↦ dualTargetPotential 1 (g y)
    let α := hopfLaxCharacteristicPlan (γ s) s 0 1 u
    (∀ᵐ z ∂α.toMeasure,
      ((radius z.1 = 0 ∧ radius z.2 = 0) ∨ z ∈ ConePair.shortPairs E) ∧
        (z ∈ ConePair.shortPairs E → dist (basePair o z).1 (basePair o z).2 ≤ D)) →
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure,
      x ∈ hopfLaxContactSet s u v ∧
        0 < hopfLaxCharFactor (0 - s) (forwardHopfLax s u x).toReal ∧
        0 < hopfLaxCharFactor (1 - s) (forwardHopfLax s u x).toReal ∧
        0 < hopfLaxCharacteristicGrowth s 0 u x ∧
        0 < hopfLaxCharacteristicGrowth s 1 u x ∧
        dist (hopfLaxCharacteristicMap s 0 u x) (hopfLaxCharacteristicMap s 1 u x) ≤ D := by
  intro u v α hplan
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x :=
    half_floor_le_dualSourcePotential_one (f x)
  have hls : LowerSemicontinuous u :=
    lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1
  have hus : UpperSemicontinuous v :=
    upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have hmap := (measurable_hopfLaxCharacteristicConePoint hs hs' hu 0).prodMk
    (measurable_hopfLaxCharacteristicConePoint hs hs' hu 1)
  have hpull := ae_of_ae_map hmap.aemeasurable
    (show ∀ᵐ z ∂(γ s).toFiniteMeasure.toMeasure.map
      (fun x ↦ (hopfLaxCharacteristicConePoint s 0 u x, hopfLaxCharacteristicConePoint s 1 u x)),
      ((radius z.1 = 0 ∧ radius z.2 = 0) ∨ z ∈ ConePair.shortPairs E) ∧
        (z ∈ ConePair.shortPairs E → dist (basePair o z).1 (basePair o z).2 ≤ D) by
      simpa only [α, hopfLaxCharacteristicPlan, FiniteMeasure.toMeasure_map] using hplan)
  filter_upwards [h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩, hpull] with x hx hp
  have hshort := hp.1.resolve_left
    (hopfLaxCharacteristicConePoint_endpoints_not_both_zero ⟨hs.le, hs'.le⟩ u x)
  obtain ⟨hF₀, hF₁, hq₀, hq₁, hd⟩ :=
    hopfLaxCharacteristic_endpoints_of_short hs hs' hu hls hus huv hx o hshort
  exact ⟨hx, hF₀, hF₁, hq₀, hq₁, hd ▸ hp.2 hshort⟩

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
