module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxSpecificEnergyBound
public import EVIPaper.Found.E.HopfLaxEnergyGrowth
public import EVIPaper.Found.M.HKSpecificEnergyIntegral

/-! codex. The LMS condition gives the energy chord along an arbitrary HK geodesic.
The finite endpoint specific energies are integrable against their endpoint measures.
Their weighted pullbacks dominate the interior specific energy with a correction whose
integral is the squared HK distance times the curvature coefficient. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set LogEntropyTransport

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The strong geodesic energy chord in positive dimension, with the three actual
negative integrals finite and with finite endpoint energies. -/
theorem relaxedEnergy_geodesic_chord (m : Measure V) [m.IsAddHaarMeasure]
    {γ : ℝ → HKMeasure V} (hγ : Sec2.IsGeodesic γ) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hd : 0 < Module.finrank ℝ V) {lam : ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ V) lam F)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hn₀ : energyNegative F m (γ 0) ≠ ⊤) (hn₁ : energyNegative F m (γ 1) ≠ ⊤)
    (hns : energyNegative F m (γ s) ≠ ⊤)
    (h₀ : relaxedEnergy F hF m (γ 0) hn₀ < ⊤) (h₁ : relaxedEnergy F hF m (γ 1) hn₁ < ⊤) :
    relaxedEnergy F hF m (γ s) hns ≤
      (((1 - s) * (relaxedEnergy F hF m (γ 0) hn₀).toReal +
        s * (relaxedEnergy F hF m (γ 1) hn₁).toReal -
        lam / 2 * s * (1 - s) * dist (γ 0) (γ 1) ^ 2 : ℝ) : EReal) := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  let u := fun x ↦ dualSourcePotential 1 (f x)
  let A := fun i x ↦ (hkSpecificEnergy F m (γ i) x).toReal
  let P := fun i x ↦ hopfLaxCharacteristicGrowth s i u x ^ 2 * A i (hopfLaxCharacteristicMap s i u x)
  let W := fun x ↦ 4 * (forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2
  let k := lam / 2 * s * (1 - s)
  obtain ⟨hfin₀, hI₀, he₀⟩ := hkSpecificEnergy_integral_of_finite hF m (γ 0) hn₀ h₀.ne
  obtain ⟨hfin₁, hI₁, he₁⟩ := hkSpecificEnergy_integral_of_finite hF m (γ 1) hn₁ h₁.ne
  have changeVars (i : ℝ) (hi : i ∈ Icc (0 : ℝ) 1) (hA : Integrable (A i) (γ i).toFiniteMeasure.toMeasure) :
      Integrable (P i) (γ s).toFiniteMeasure.toMeasure ∧
      ∫ x, P i x ∂(γ s).toFiniteMeasure.toMeasure = ∫ y, A i y ∂(γ i).toFiniteMeasure.toMeasure :=
    h.integral_characteristic_growth hγ hs hs' hi hA
  obtain ⟨hP₀, hp₀⟩ := changeVars 0 (left_mem_Icc.mpr zero_le_one) hI₀
  obtain ⟨hP₁, hp₁⟩ := changeVars 1 (right_mem_Icc.mpr zero_le_one) hI₁
  have hW : Integrable W (γ s).toFiniteMeasure.toMeasure :=
    integrable_hopfLaxCharacteristicEnergy hs hs' (fun x ↦ half_floor_le_dualSourcePotential_one (f x)) (γ s)
  have heW : ∫ x, W x ∂(γ s).toFiniteMeasure.toMeasure = dist (γ 0) (γ 1) ^ 2 :=
    h.integral_characteristic_speed hγ hs hs'
  have hpoint : ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, hkSpecificEnergy F m (γ s) x ≤
      (((1 - s) * P 0 x + s * P 1 x - k * W x : ℝ) : EReal) :=
    h.characteristic_specificEnergy_bound hγ m hs hs' hd hF hLMS hfin₀ hfin₁
  have hleft := hP₀.const_mul (1 - s)
  have hright := hP₁.const_mul s
  have hsum : Integrable (fun x ↦ (1 - s) * P 0 x + s * P 1 x) (γ s).toFiniteMeasure.toMeasure := hleft.add hright
  have hcorr := hW.const_mul k
  have hbound := (relaxedEnergy_le_integral_of_hkSpecificEnergy_le hF m (γ s) hns
    (hsum.sub hcorr) hpoint).2
  calc
    _ ≤ ((∫ x, (1 - s) * P 0 x + s * P 1 x - k * W x ∂(γ s).toFiniteMeasure.toMeasure : ℝ) : EReal) := hbound
    _ = _ := by
      rw [integral_sub hsum hcorr, integral_add hleft hright,
        integral_const_mul, integral_const_mul, integral_const_mul, hp₀, hp₁, heW]
      change (((1 - s) * (∫ x, (hkSpecificEnergy F m (γ 0) x).toReal ∂_) +
        s * (∫ x, (hkSpecificEnergy F m (γ 1) x).toReal ∂_) - _ : ℝ) : EReal) = _
      rw [he₀, he₁]

end EVIPaper
