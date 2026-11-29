module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicEndpoints
public import EVIPaper.Found.E.LETOptimalConeBalance

/-! Author: codex. Contact identities for both ordinary marginal densities along
a characteristic starting at an interior time of an actual HK geodesic. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory Set PhysicalCone LogEntropyTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every single characteristic target is within the open angular cutoff of its starting label. -/
theorem dist_start_hopfLaxCharacteristicMap_lt (s t : ℝ) (u : E → EReal) (x : E) :
    dist x (hopfLaxCharacteristicMap s t u x) < Real.pi / 2 := by
  let c := (forwardHopfLax s u x).toReal
  let p := hopfLaxContactGradient s u x
  have hd := dist_hopfLaxCharTarget_eq_abs 0 (t - s) c p x
  simp only [hopfLaxCharTarget_zero, hopfLaxCharAngle_zero, zero_sub, abs_neg] at hd
  change dist x (hopfLaxCharTarget (t - s) c p x) < _
  rw [hd]
  exact abs_lt.mpr (hopfLaxCharAngle_mem_Ioo _ _ _)

private theorem half_interaction_start_characteristic (s t : ℝ) (u : E → EReal) (x : E) :
    physicalInteraction (hopfLaxCharacteristicConePoint s s u x, hopfLaxCharacteristicConePoint s t u x) / 2 =
      hopfLaxCharacteristicGrowth s t u x * hopfLaxCos (dist x (hopfLaxCharacteristicMap s t u x)) := by
  rw [physicalInteraction_eq_cos (0 : E), radius_hopfLaxCharacteristicConePoint,
    radius_hopfLaxCharacteristicConePoint, hopfLaxCharacteristicGrowth_self]
  obtain hzero | hpos := (hopfLaxCharGrowth_nonneg (t - s) (forwardHopfLax s u x).toReal
    (hopfLaxContactGradient s u x)).eq_or_lt
  · change 0 = hopfLaxCharacteristicGrowth s t u x at hzero
    simp [← hzero]
  have hd := dist_start_hopfLaxCharacteristicMap_lt s t u x
  rw [baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x
    (show 0 < hopfLaxCharacteristicGrowth s s u x by simp),
    hopfLaxCharacteristicMap_self, baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x hpos,
    hopfLaxCos, min_eq_left hd.le, min_eq_left (hd.le.trans (by linarith [Real.pi_pos]))]
  ring

variable [MeasurableSpace E]

private theorem weightedSqrtDensity_characteristic (o : E) (m μ : Measure E)
    (s t : ℝ) (u : E → EReal) (x : E) :
    weightedSqrtDensity o m μ (hopfLaxCharacteristicConePoint s t u x) =
      hopfLaxCharacteristicGrowth s t u x * Real.sqrt (m.rnDeriv μ (hopfLaxCharacteristicMap s t u x)).toReal := by
  rw [weightedSqrtDensity, radius_hopfLaxCharacteristicConePoint]
  by_cases hq : hopfLaxCharacteristicGrowth s t u x = 0
  · simp only [hq, zero_mul]
  · rw [baseWithDefault_hopfLaxCharacteristicConePoint o x
      ((hopfLaxCharGrowth_nonneg _ _ _).lt_of_ne' hq)]

namespace LogEntropyTransport.IsTightOptimalDualPair

variable [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- The source density of every ordinary optimizer equals the matched mass of
the characteristic. It is also the squared growth times the target density at
the transported label. Both identities include a collapsed target. -/
theorem ae_characteristic_density_identities
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    (η : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure)
    (hmin : ∀ π : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure,
      objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure η.1 ≤
        objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure π.1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    let a := fun x ↦ (η.1.toMeasure.fst.rnDeriv (γ s).toFiniteMeasure x).toReal
    let b := fun y ↦ (η.1.toMeasure.snd.rnDeriv (γ t).toFiniteMeasure y).toReal
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, a x = q x * hopfLaxCos (dist x (T x)) ∧
      a x = q x ^ 2 * b (T x) := by
  intro u T q a b
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x := half_floor_le_dualSourcePotential_one (f x)
  have hmap := (measurable_hopfLaxCharacteristicConePoint hs hs' hu s).prodMk
    (measurable_hopfLaxCharacteristicConePoint hs hs' hu t)
  obtain ⟨hadm, hcost⟩ := h.characteristicPlan_optimal hγ hs hs' ⟨hs.le, hs'.le⟩ ht
  have hbal := ae_weightedSqrtDensity_balance_of_optimal (0 : E) hadm
    (hcost.trans (hkDistance_sq _ _)) η hmin
  have hp := ae_of_ae_map hmap.aemeasurable hbal
  filter_upwards [hp] with x hx
  simp only [weightedSqrtDensity_characteristic, hopfLaxCharacteristicMap_self,
    hopfLaxCharacteristicGrowth_self, one_mul, half_interaction_start_characteristic] at hx
  change Real.sqrt (a x) = q x * Real.sqrt (b (T x)) ∧
    Real.sqrt (a x) * (q x * Real.sqrt (b (T x))) = q x * hopfLaxCos (dist x (T x)) at hx
  constructor
  · rw [← hx.2, ← hx.1, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  · have he : Real.sqrt (a x) ^ 2 = (q x * Real.sqrt (b (T x))) ^ 2 := congrArg (· ^ 2) hx.1
    rwa [mul_pow, Real.sq_sqrt (show 0 ≤ a x from ENNReal.toReal_nonneg),
      Real.sq_sqrt (show 0 ≤ b (T x) from ENNReal.toReal_nonneg)] at he

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
