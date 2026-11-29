module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicBallBounds
public import EVIPaper.Found.G.PhysicalChordSemiconcavity

/-! Author: codex. Squared distance from a characteristic to a cone observer
whose radius and base satisfy the bounds of the common ball-mass class. -/

@[expose] public section
namespace EVIPaper

open MeasureTheory PhysicalCone Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At the label time the characteristic is the unit lift of the label. -/
@[simp] theorem hopfLaxCharacteristicConePoint_self (s : ℝ) (v : E → EReal) (x : E) :
    hopfLaxCharacteristicConePoint s s v x = unitLift x := by
  change scale ((hopfLaxCharacteristicGrowth s s v x).toNNReal : ℝ)
    (unitLift (hopfLaxCharacteristicMap s s v x)) = _
  simp

/-- Endpoint bounds on a single characteristic give the three-time observer
inequality with constant `1 + 2 / C³` for its whole curve. -/
theorem hopfLaxCharacteristic_observer_interpolation {s C : ℝ} {v : E → EReal} {x : E}
    (hξ : Sec2.IsGeodesic (fun t ↦ hopfLaxCharacteristicConePoint s t v x)) (hC : 0 < C)
    (hq₀ : C ≤ hopfLaxCharacteristicGrowth s 0 v x)
    (hq₁ : C ≤ hopfLaxCharacteristicGrowth s 1 v x)
    (hd₀ : dist x (hopfLaxCharacteristicMap s 0 v x) ≤ Real.arccos C)
    (hd₁ : dist x (hopfLaxCharacteristicMap s 1 v x) ≤ Real.arccos C)
    (y : E) (R : ℝ) (hy : dist x y ≤ Real.arccos C) (hR : R ∈ Icc C C⁻¹)
    {a b θ : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hθ : θ ∈ Icc 0 1) :
    let P := fun t ↦ hopfLaxCharacteristicConePoint s t v x
    let z := scale R (unitLift y)
    (1 - θ) * dist (P a) z ^ 2 + θ * dist (P b) z ^ 2 ≤
      dist (P ((1 - θ) * a + θ * b)) z ^ 2 +
        (1 + 2 / C ^ 3) * θ * (1 - θ) * dist (P a) (P b) ^ 2 := by
  have hRpos := hC.trans_le hR.1
  have hC₁ : C ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (hR.1.trans hR.2) hC.le
    rw [mul_inv_cancel₀ hC.ne'] at hm
    nlinarith only [hm, sq_nonneg (C - 1)]
  have hK : 1 + 2 * C⁻¹ / (C * Real.cos (Real.arccos C)) = 1 + 2 / C ^ 3 := by
    rw [Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans hC.le) hC₁]
    field_simp
  have hball {t : ℝ} (hq : C ≤ hopfLaxCharacteristicGrowth s t v x)
      (hd : dist x (hopfLaxCharacteristicMap s t v x) ≤ Real.arccos C) :
      baseWithDefault x (hopfLaxCharacteristicConePoint s t v x) ∈ Metric.closedBall x (Real.arccos C) := by
    rw [baseWithDefault_hopfLaxCharacteristicConePoint x x (hC.trans_le hq),
      Metric.mem_closedBall, dist_comm]
    exact hd
  have hz : baseWithDefault x (scale R (unitLift y)) = y := by
    rw [unitLift, scale_positive hRpos]
    rfl
  have hinterp := dist_sq_interpolation_bound x hξ (scale R (unitLift y)) hC
    (Real.arccos_lt_pi_div_two.mpr hC) (by simpa using hq₀) (by simpa using hq₁)
    (show radius (scale R (unitLift y)) ≤ C⁻¹ by
      simpa only [radius_scale hRpos.le, radius_unitLift, mul_one] using hR.2)
    (hball hq₀ hd₀) (hball hq₁ hd₁) (by rw [hz, Metric.mem_closedBall, dist_comm]; exact hy) ha hb hθ
  simpa only [hK] using hinterp

namespace LogEntropyTransport.IsTightOptimalDualPair

variable [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- One conull set of labels satisfies the three-time squared-distance bound
simultaneously for all allowed cone observers and all three comparison parameters. -/
theorem ae_characteristic_observer_interpolation_of_ballMass
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {S : Set E} {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) (hc : 0 < c) (hM : 0 < M)
    (hμs : BallMassBoundsOn (γ s).toFiniteMeasure.toMeasure S r c M)
    (hμ₀ : BallMassBoundsOn (γ 0).toFiniteMeasure.toMeasure S r c M)
    (hμ₁ : BallMassBoundsOn (γ 1).toFiniteMeasure.toMeasure S r c M)
    (sμs : (γ s).toFiniteMeasure.toMeasure.support ⊆ S)
    (sμ₀ : (γ 0).toFiniteMeasure.toMeasure.support ⊆ S)
    (sμ₁ : (γ 1).toFiniteMeasure.toMeasure.support ⊆ S) :
    let C := ballDensityLower r c M
    let v := fun x ↦ dualSourcePotential 1 (f x)
    let P := fun (x : E) (t : ℝ) ↦ hopfLaxCharacteristicConePoint s t v x
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, ∀ (y : E) (R : ℝ), dist x y ≤ Real.arccos C →
      R ∈ Icc C C⁻¹ → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
        let z := scale R (unitLift y)
        (1 - θ) * dist (P x a) z ^ 2 + θ * dist (P x b) z ^ 2 ≤
          dist (P x ((1 - θ) * a + θ * b)) z ^ 2 +
            (1 + 2 / C ^ 3) * θ * (1 - θ) * dist (P x a) (P x b) ^ 2 := by
  intro C v P
  have h₀ := h.ae_characteristic_bounds_of_ballMass hγ hs hs'
    (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hr hrπ hc hM hμs hμ₀ sμs sμ₀
  have h₁ := h.ae_characteristic_bounds_of_ballMass hγ hs hs'
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩) hr hrπ hc hM hμs hμ₁ sμs sμ₁
  filter_upwards [h.ae_characteristicConePoint_isGeodesic hγ hs hs', h₀, h₁] with x hx e₀ e₁
  intro y R hy hR a ha b hb θ hθ
  exact hopfLaxCharacteristic_observer_interpolation hx.1 (ballDensityLower_pos hr hrπ hc hM)
    e₀.1 e₁.1 e₀.2.2 e₁.2.2 y R hy hR ha hb hθ

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
