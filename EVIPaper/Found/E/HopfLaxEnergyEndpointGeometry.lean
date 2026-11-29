module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxEndpointDensity
public import EVIPaper.Found.E.HopfLaxTransportedDensityLimit

/-!
# Incoming densities at an endpoint with a singular part

codex. The positive-Jacobian branches contribute an absolutely continuous
submeasure of the endpoint. Critical branches with positive incoming mass
land in every Borel carrier of the endpoint's singular part, almost everywhere.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    {s t : ℝ} {u v : E → EReal} {c : E → ℝ≥0∞} {G : Set E}

/-- On the positive-Jacobian set, the complete fibre sum is the density
of the restricted weighted image, including for a singular total endpoint. -/
theorem hopfLaxEndpoint_regular_weighted_image (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hc : Measurable c) (hG : MeasurableSet G)
    (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) :
    let S := hopfLaxRegularDensitySet G s t u v
    let T := hopfLaxCharacteristicMap s t u
    let Q := fun x ↦ ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2)
    let w := hopfLaxTransportedDensity s t u v c
    m.withDensity (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) =
      ((m.withDensity (c * Q)).restrict S).map T := by
  intro S T Q w
  have hS := measurableSet_hopfLaxRegularDensitySet (t := t) m hs hs' hu huv hG hsub
  have hd (x) (hx : x ∈ S) := hasFDerivWithinAt_hopfLaxRegularDensitySet m hs hs' hu huv hsub hx
  have hj (x) (hx : x ∈ S) : (hopfLaxCharacteristicDifferential s t u v x).det ≠ 0 := hx.2.2.ne'
  have hm := measurable_hopfLaxTransportedDensity_regularSet (t := t) m hs hs' hu huv hsub hc
  rw [withDensity_fibreSum_eq_map m hS (measurable_hopfLaxCharacteristicMap hs hs' hu t) hd hj hm,
    restrict_withDensity hS]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hS (μ := m)] with x hx
  change ENNReal.ofReal |hopfLaxCharacteristicJacobian s t u v x| * w x = c x * Q x
  rw [abs_of_pos hx.2.2]
  exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hx.2.2).ne' ENNReal.ofReal_ne_top).mp rfl

omit [m.IsAddHaarMeasure] in
private theorem source_weighted_image_eq (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hc : Measurable c) :
    (m.withDensity (c * fun x ↦ ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2))).map
        (hopfLaxCharacteristicMap s t u) =
      transportGrowthMeasure (m.withDensity c) (hopfLaxCharacteristicMap s t u)
        (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) := by
  have hQ := ((measurable_hopfLaxCharacteristicGrowth hs hs' hu t).pow_const 2).ennreal_ofReal
  rw [withDensity_mul m hc hQ, transportGrowthMeasure]
  congr 2
  funext x
  exact ENNReal.ofReal_pow (show 0 ≤ hopfLaxCharacteristicGrowth s t u x from
    hopfLaxCharGrowth_nonneg _ _ _) 2

omit [BorelSpace E] in
/-- Off a Haar-null carrier of the singular part, the total measure is exactly
Haar measure with its Radon–Nikodym density. -/
theorem restrict_compl_nullCarrier_eq_withDensity {ν : Measure E} [IsFiniteMeasure ν]
    {N : Set E} (hNm : m N = 0) (hNs : ν.singularPart m Nᶜ = 0) :
    ν.restrict Nᶜ = m.withDensity (ν.rnDeriv m) := by
  calc
    ν.restrict Nᶜ = (ν.singularPart m + m.withDensity (ν.rnDeriv m)).restrict Nᶜ :=
      congrArg (fun η : Measure E ↦ η.restrict Nᶜ) (ν.singularPart_add_rnDeriv m).symm
    _ = _ := by
      rw [Measure.restrict_add, Measure.restrict_eq_zero.mpr hNs, zero_add]
      exact Measure.restrict_eq_self_of_ae_mem
        (compl_mem_ae_iff.mpr (withDensity_absolutelyContinuous m _ hNm))

/-- For a dominated weighted image, every regular incoming density is bounded
by the finite RN density at its target almost everywhere. Critical incoming
branches land in the supplied carrier of the endpoint's singular measure. -/
theorem hopfLaxEndpoint_density_comparison (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hc : Measurable c) {ν : Measure E} [IsFiniteMeasure ν]
    (hpush : transportGrowthMeasure (m.withDensity c) (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) ≤ ν)
    (hG : MeasurableSet G) (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v)
    (hpos : ∀ x ∈ G, 0 < c x) {N : Set E} (hN : MeasurableSet N)
    (hNm : m N = 0) (hNs : ν.singularPart m Nᶜ = 0) :
    let T := hopfLaxCharacteristicMap s t u
    let w := hopfLaxTransportedDensity s t u v c
    (∀ᵐ x ∂m, x ∈ hopfLaxRegularDensitySet G s t u v →
      T x ∉ N ∧ 0 < w x ∧ w x ≤ ν.rnDeriv m (T x) ∧ ν.rnDeriv m (T x) < ⊤) ∧
    (∀ᵐ x ∂m, x ∈ hopfLaxCriticalDensitySet G s t u v → T x ∈ N) := by
  intro T w
  let S := hopfLaxRegularDensitySet G s t u v
  let Z := hopfLaxCriticalDensitySet G s t u v
  let Q (x : E) := ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2)
  let F (y : E) := ∑' x : ↥(S ∩ T ⁻¹' {y}), w x
  have hT := measurable_hopfLaxCharacteristicMap hs hs' hu t
  have hQ : Measurable Q :=
    ((measurable_hopfLaxCharacteristicGrowth hs hs' hu t).pow_const 2).ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_hopfLaxRegularDensitySet m hs hs' hu huv hG hsub
  have hF : Measurable F := ((hopfLaxRegularDensitySet_area (t := t) m hs hs' hu huv hG hsub).2 w
    (measurable_hopfLaxTransportedDensity_regularSet m hs hs' hu huv hsub hc)).1
  have hreg := hopfLaxEndpoint_regular_weighted_image (t := t) m hs hs' hu huv hc hG hsub
  change m.withDensity F = ((m.withDensity (c * Q)).restrict S).map T at hreg
  have hres := restrict_compl_nullCarrier_eq_withDensity m hNm hNs
  have hregle : m.withDensity F ≤ ν := calc
    _ = _ := hreg
    _ ≤ (m.withDensity (c * Q)).map T := Measure.map_mono Measure.restrict_le_self hT
    _ ≤ ν := (source_weighted_image_eq (t := t) m hs hs' hu hc).le.trans hpush
  have hsubm : m.withDensity F ≤ m.withDensity (ν.rnDeriv m) := by
    rw [← hres, ← Measure.restrict_eq_self_of_ae_mem
      (compl_mem_ae_iff.mpr (withDensity_absolutelyContinuous m F hNm))]
    exact Measure.restrict_mono_measure hregle _
  have hle : F ≤ᵐ[m] ν.rnDeriv m := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hF
    intro A hA _
    simpa only [withDensity_apply _ hA] using hsubm A
  constructor
  · have hall : ∀ᵐ y ∂m.withDensity F, y ∉ N ∧ F y ≤ ν.rnDeriv m y ∧ ν.rnDeriv m y < ⊤ :=
      (withDensity_absolutelyContinuous m F).ae_le
        ((measure_eq_zero_iff_ae_notMem.mp hNm).and (hle.and (Measure.rnDeriv_lt_top ν m)))
    rw [hreg] at hall
    have hback := ae_of_ae_map hT.aemeasurable hall
    rw [restrict_withDensity hS] at hback
    have h := (ae_withDensity_iff (hc.mul hQ)).mp hback
    apply ae_imp_of_ae_restrict
    filter_upwards [h, ae_restrict_mem hS (μ := m)] with x hb hx
    have hqpos : 0 < hopfLaxCharacteristicGrowth s t u x :=
      hopfLaxCharGrowth_pos _ (lt_of_le_of_ne (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x)
        hx.2.1.symm)
    have hQx : 0 < Q x := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hqpos)
    obtain ⟨hnot, hle', hfin⟩ := hb (mul_ne_zero (hpos x hx.1).ne' hQx.ne')
    have hwpos : 0 < w x := ENNReal.div_pos_iff.mpr
      ⟨mul_ne_zero (hpos x hx.1).ne' hQx.ne', ENNReal.ofReal_ne_top⟩
    exact ⟨hnot, hwpos, (ENNReal.le_tsum (f := fun z : ↥(S ∩ T ⁻¹' {T x}) ↦ w z)
      ⟨x, hx, rfl⟩).trans hle', hfin⟩
  · let B := Z ∩ T ⁻¹' Nᶜ
    have hAC (x) (hx : x ∈ B) :=
      (hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv (hsub hx.1.1).1 hx.1.2.1).mono
        (show B ⊆ hopfLaxContactSet s u v from fun _ hz ↦ (hsub hz.1.1).1.1.1)
    have hnull : m (T '' B) = 0 :=
      addHaar_image_eq_zero_of_det_fderivWithin_eq_zero m hAC fun _ hx ↦ hx.1.2.2
    have hzero : ν (T '' B) = 0 := by
      have hi : T '' B ⊆ Nᶜ := fun _ ⟨_, hx, he⟩ ↦ he ▸ hx.2
      have hz := withDensity_absolutelyContinuous m (ν.rnDeriv m) hnull
      rwa [← hres, Measure.restrict_apply' hN.compl, inter_eq_left.mpr hi] at hz
    have hposq (x) (hx : x ∈ B) : (hopfLaxCharacteristicGrowth s t u x).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (hopfLaxCharGrowth_pos _ (lt_of_le_of_ne
        (hopfLaxCharFactor_forward_nonneg hs hs' ht hu x) hx.1.2.1.symm))).ne'
    have hbad := measure_eq_zero_of_transportGrowth_image_eq_zero hT
      (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t) rfl hposq
      (le_antisymm ((hpush (T '' B)).trans hzero.le) bot_le)
    have hBpos : B ⊆ {x | c x ≠ 0} ∩ B := fun x hx ↦ ⟨(hpos x hx.1.1).ne', hx⟩
    have hB : m B = 0 := measure_mono_null hBpos ((withDensity_apply_eq_zero hc).mp hbad)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB] with x hx hz
    by_contra hout
    exact hx ⟨hz, hout⟩

/-- Absolute continuity of a dominating endpoint rules out the active critical set,
including when other source components also contribute to that endpoint. -/
theorem measure_hopfLaxCriticalDensitySet_eq_zero_of_dominated (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) (hc : Measurable c) {ν : Measure E} (hν : ν ≪ m)
    (hpush : transportGrowthMeasure (m.withDensity c) (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) ≤ ν)
    (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) (hpos : ∀ x ∈ G, 0 < c x) :
    m (hopfLaxCriticalDensitySet G s t u v) = 0 :=
  measure_hopfLaxCriticalDensitySet_eq_zero m hs hs' ht hu huv hc
    ((Measure.absolutelyContinuous_of_le hpush).trans hν) rfl hsub hpos

end EVIPaper
