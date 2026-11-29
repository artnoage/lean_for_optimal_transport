module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxPhysicalCharacteristic
public import EVIPaper.Found.M.HomogeneousGluing

/-! Author: codex. Pairwise optimal physical-cone plans obtained from the
characteristics of an HK geodesic. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set ConeCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The physical cone point at each target time depends measurably on its starting label. -/
theorem measurable_hopfLaxCharacteristicConePoint {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u : E → EReal} (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (hopfLaxCharacteristicConePoint s t u) :=
  measurable_project.comp ((measurable_hopfLaxCharacteristicMap hs hs' hu t).prodMk
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t))

/-- Push forward the label measure at time `s` by its two physical cone evaluations. -/
noncomputable def hopfLaxCharacteristicPlan (ν : HKMeasure E) (s a b : ℝ) (u : E → EReal) :
    FiniteMeasure (PhysicalCone E × PhysicalCone E) :=
  ν.toFiniteMeasure.map (fun x ↦ (hopfLaxCharacteristicConePoint s a u x,
    hopfLaxCharacteristicConePoint s b u x))

namespace LogEntropyTransport.IsTightOptimalDualPair

/-- The two-time pushforward of the characteristics of an actual geodesic has the
prescribed homogeneous marginals and attains the squared HK distance. Both times
range independently over the closed interval. -/
theorem characteristicPlan_optimal {γ : ℝ → HKMeasure E} {f g : E → EReal}
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s a b : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let α := hopfLaxCharacteristicPlan (γ s) s a b u
    AdmissiblePlan (γ a) (γ b) α ∧
      conePlanCost α = ENNReal.ofReal (hkDistance (γ a) (γ b) ^ 2) := by
  intro u α
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x := half_floor_le_dualSourcePotential_one (f x)
  let coord (t : ℝ) (x : E) := (hopfLaxCharacteristicMap s t u x,
    (hopfLaxCharacteristicGrowth s t u x).toNNReal)
  have hc (t : ℝ) : Measurable (coord t) :=
    (measurable_hopfLaxCharacteristicMap hs hs' hu t).prodMk
      (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t)
  constructor
  · let P := (γ s).toFiniteMeasure.map (fun x ↦ (coord a x, coord b x))
    have hproj : P.map projectPair = α :=
      FiniteMeasureOps.map_map _ ((hc a).prodMk (hc b)) measurable_projectPair
    rw [← hproj, admissible_project_iff]
    have hfst : P.toMeasure.fst = (γ s).toFiniteMeasure.toMeasure.map (coord a) :=
      Measure.fst_map_prodMk (hc a) (hc b)
    have hsnd : P.toMeasure.snd = (γ s).toFiniteMeasure.toMeasure.map (coord b) :=
      Measure.snd_map_prodMk (hc a) (hc b)
    have hm {t : ℝ} (ht : t ∈ Icc 0 1) :
        radialMarginal ((γ s).toFiniteMeasure.toMeasure.map (coord t)) =
          (γ t).toFiniteMeasure.toMeasure :=
      (radialMarginal_transportGrowthMeasure _ (measurable_hopfLaxCharacteristicMap hs hs' hu t)
        (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t)).trans
          (h.characteristic_monge hγ hs hs' ht).weightedImage
    exact ⟨hfst ▸ hm ha, hsnd ▸ hm hb⟩
  · let energy (x : E) := 4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2
    have hi : Integrable energy (γ s).toFiniteMeasure.toMeasure :=
      integrable_hopfLaxCharacteristicEnergy hs hs' hu (γ s)
    have hn (x : E) : 0 ≤ (b - a) ^ 2 * energy x := by dsimp [energy]; positivity
    have hsquared : (∫ x, energy x ∂(γ s).toFiniteMeasure.toMeasure) = dist (γ 0) (γ 1) ^ 2 :=
      h.integral_characteristic_speed hγ hs hs'
    dsimp only [α, hopfLaxCharacteristicPlan]
    rw [conePlanCost_map _ ((measurable_hopfLaxCharacteristicConePoint hs hs' hu a).prodMk
      (measurable_hopfLaxCharacteristicConePoint hs hs' hu b))]
    calc
      _ = ∫⁻ x, ENNReal.ofReal ((b - a) ^ 2 * energy x) ∂(γ s).toFiniteMeasure.toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [h.ae_characteristicConePoint_isGeodesic hγ hs hs'] with x hx
        apply congrArg ENNReal.ofReal
        rw [← PhysicalCone.dist_sq, hx.1.dist_sq ha hb, hx.2]
      _ = ENNReal.ofReal (∫ x, (b - a) ^ 2 * energy x ∂(γ s).toFiniteMeasure.toMeasure) :=
        (ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall hn)).symm
      _ = _ := by rw [integral_const_mul, hsquared, ← hγ.dist_sq ha hb, HKMeasure.dist_eq_hkDistance]

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
