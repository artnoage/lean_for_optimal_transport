/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.PhysicalScaling

/-! codex. Identity rescaling in the endpoint display of LaM19 Proposition 2.8. -/

namespace EndpointFactors

open EVIPaper PhysicalCone Set

/-- The segment between radii one and two has strictly positive unit speed. -/
theorem unit_speed (x : ℝ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (scale (1 + s) (unitLift x)) (scale (1 + t) (unitLift x)) = |s - t| := by
  rw [dist_scale_same_point (by linarith [hs.1]) (by linarith [ht.1]), radius_unitLift]
  simp

/-- With both scale factors equal to one, the true endpoint distance is one.
Using the two original radii as factors in the same display gives three. -/
theorem endpoint_numbers (x : ℝ) :
    let z₀ := unitLift x
    let z₁ := scale 2 (unitLift x)
    radius z₀ = 1 ∧ radius z₁ = 2 ∧
      dist (scale 1 z₀) (scale 1 z₁) = 1 ∧
      dist (scale (radius z₀) z₀) (scale (radius z₁) z₁) = 3 := by
  dsimp only
  have h₂ : radius (scale 2 (unitLift x)) = 2 := by
    rw [radius_scale (by norm_num), radius_unitLift, mul_one]
  have hd {r : ℝ} (hr : 0 ≤ r) : dist (unitLift x) (scale r (unitLift x)) = |1 - r| := by
    simpa only [scale_one, radius_unitLift, mul_one] using
      dist_scale_same_point zero_le_one hr (unitLift x)
  refine ⟨radius_unitLift _, h₂, ?_, ?_⟩
  · simp only [scale_one]
    rw [hd (by norm_num)]
    norm_num
  · rw [radius_unitLift, h₂, scale_one, scale_mul (by norm_num) (by norm_num), hd (by norm_num)]
    norm_num

#print axioms unit_speed
#print axioms endpoint_numbers

end EndpointFactors
