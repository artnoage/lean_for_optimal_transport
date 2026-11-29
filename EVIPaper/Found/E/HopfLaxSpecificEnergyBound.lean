module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxEnergyAcBound
public import EVIPaper.Found.E.HopfLaxEnergyGrowth
import Mathlib.Tactic

/-! codex. A single endpoint bound for the specific energy against the whole
interior measure, including the possibility of an infinite recession slope. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport.IsTightOptimalDualPair

open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {γ : ℝ → HKMeasure V} {f g : V → EReal} {s : ℝ}

private theorem restore_quadratic_term {s lam k a q₀ q₁ p₀ p₁ : ℝ}
    (hw : (1-s)*q₀+s*q₁ = 1+s*(1-s)*k)
    (hc : a-lam/2 ≤ (1-s)*(q₀*(p₀-lam/2))+s*(q₁*(p₁-lam/2))) :
    a ≤ (1-s)*(q₀*p₀)+s*(q₁*p₁)-lam/2*s*(1-s)*k := by
  linarith only [hc, congrArg (fun z : ℝ ↦ lam/2*z) hw]

/-- On a singular source the endpoint values coincide with the recession slope wherever
the growth is positive. At least one endpoint has positive growth, so finiteness there
also handles densities with infinite recession. -/
private theorem singular_specificEnergy_bound
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure V) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (hd : 0 < Module.finrank ℝ V)
    {F : ℝ → ℝ} {lam : ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ V) lam F)
    (hfin₀ : ∀ᵐ y ∂(γ 0).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ 0) y).toReal : EReal) = hkSpecificEnergy F m (γ 0) y)
    (hfin₁ : ∀ᵐ y ∂(γ 1).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ 1) y).toReal : EReal) = hkSpecificEnergy F m (γ 1) y) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let P := fun i x ↦ hopfLaxCharacteristicGrowth s i u x ^ 2 *
      (hkSpecificEnergy F m (γ i) (hopfLaxCharacteristicMap s i u x)).toReal
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure.singularPart m,
      hkSpecificEnergy F m (γ s) x ≤ (((1-s)*P 0 x + s*P 1 x - lam/2*s*(1-s)*
        (4*(forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) : ℝ) : EReal) := by
  intro u P
  let q := fun i ↦ hopfLaxCharacteristicGrowth s i u
  let A := fun i x ↦ hkSpecificEnergy F m (γ i) (hopfLaxCharacteristicMap s i u x)
  let L := (Sec2.slopeInf F).toReal
  have hsσ := ae_mono (Measure.singularPart_le (γ s).toFiniteMeasure.toMeasure m)
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  filter_upwards [h.characteristic_singular_specificEnergy hγ m hs hs' h₀ F,
    h.characteristic_singular_specificEnergy hγ m hs hs' h₁ F,
    (h.characteristic_specificEnergy_real_pullback hγ m hs hs' h₀ hfin₀).filter_mono hsσ,
    (h.characteristic_specificEnergy_real_pullback hγ m hs hs' h₁ hfin₁).filter_mono hsσ,
    hkSpecificEnergy_ae_singularPart F m (γ s)] with x hp₀ hp₁ hr₀ hr₁ hx
  let K := 4*(forwardHopfLax s u x).toReal^2 + ‖hopfLaxContactGradient s u x‖^2
  have hK : 0 ≤ s*(1-s)*K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hs'.le)) (by positivity)
  have hw : (1-s)*q 0 x^2+s*q 1 x^2 = 1+s*(1-s)*K := hopfLaxCharacteristicGrowth_chord s u x
  have hpos : 0 < q 0 x ∨ 0 < q 1 x := by
    by_contra! hn
    have hq₀ := le_antisymm hn.1 (hopfLaxCharGrowth_nonneg ..)
    have hq₁ := le_antisymm hn.2 (hopfLaxCharGrowth_nonneg ..)
    rw [hq₀, hq₁] at hw
    linarith
  have hL : (L : EReal) = Sec2.slopeInf F := by
    rcases hpos with hi | hi
    · simpa only [(hp₀ hi).2.1] using hr₀ hi
    · simpa only [(hp₁ hi).2.1] using hr₁ hi
  have hLpos : 0 ≤ L - lam/2 := sub_nonneg.mpr (EReal.coe_le_coe_iff.mp
    (show ((lam/2 : ℝ) : EReal) ≤ (L : EReal) from (half_lms_le_slopeInf hd hLMS).trans_eq hL.symm))
  have hmul (i : ℝ) (hval : 0 < q i x → A i x = Sec2.slopeInf F) : P i x = q i x^2*L := by
    change q i x^2 * (A i x).toReal = _
    by_cases hz : q i x = 0
    · simp [hz]
    · rw [hval ((hopfLaxCharGrowth_nonneg ..).lt_of_ne' hz)]
  rw [hx, ← hL, EReal.coe_le_coe_iff, hmul 0 (fun hi ↦ (hp₀ hi).2.1),
    hmul 1 (fun hi ↦ (hp₁ hi).2.1)]
  apply restore_quadratic_term hw
  have hgain := mul_nonneg hK hLpos
  linarith only [hgain, congrArg (fun z : ℝ ↦ z*(L-lam/2)) hw]

/-- Weighted specific endpoint energies dominate the source specific energy almost
everywhere for the entire interior measure, with the exact squared-speed correction. -/
theorem characteristic_specificEnergy_bound
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (m : Measure V) [m.IsAddHaarMeasure]
    (hs : 0 < s) (hs' : s < 1) (hd : 0 < Module.finrank ℝ V)
    {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    {lam : ℝ} (hLMS : Sec2.LMSCondition (Module.finrank ℝ V) lam F)
    (hfin₀ : ∀ᵐ y ∂(γ 0).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ 0) y).toReal : EReal) = hkSpecificEnergy F m (γ 0) y)
    (hfin₁ : ∀ᵐ y ∂(γ 1).toFiniteMeasure.toMeasure,
      ((hkSpecificEnergy F m (γ 1) y).toReal : EReal) = hkSpecificEnergy F m (γ 1) y) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let P := fun i x ↦ hopfLaxCharacteristicGrowth s i u x ^ 2 *
      (hkSpecificEnergy F m (γ i) (hopfLaxCharacteristicMap s i u x)).toReal
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, hkSpecificEnergy F m (γ s) x ≤
      (((1-s)*P 0 x + s*P 1 x - lam/2*s*(1-s)*
        (4*(forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) : ℝ) : EReal) := by
  intro u P
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (y : V) := half_floor_le_dualSourcePotential_one (f y)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  apply ((ae_add_measure_iff).mpr ⟨?_,
    singular_specificEnergy_bound h hγ m hs hs' hd hLMS hfin₀ hfin₁⟩).filter_mono
    (by rw [Measure.rnDeriv_add_singularPart])
  filter_upwards [h.ae_ac_characteristic_endpoint_bound hγ m hs hs' h₀ hF hfin₀,
    h.ae_ac_characteristic_endpoint_bound hγ m hs hs' h₁ hF hfin₁,
    (withDensity_absolutelyContinuous m _).ae_le (hkSpecificEnergy_ae_reference F m (γ s))]
    with x hx₀ hx₁ he
  rw [he, EReal.coe_le_coe_iff]
  exact restore_quadratic_term (hopfLaxCharacteristicGrowth_chord s u x)
    (hopfLaxCharacteristic_specificEnergy_chord hs hs' hu huv hd hx₀.1 hF hLMS hx₀.2.1
      hx₀.2.2 hx₁.2.2)

end EVIPaper.LogEntropyTransport.IsTightOptimalDualPair
