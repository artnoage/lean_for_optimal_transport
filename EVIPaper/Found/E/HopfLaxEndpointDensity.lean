module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCriticalDensity
public import EVIPaper.Found.E.HopfLaxEndpointDensityGeometry
public import EVIPaper.Found.M.AreaDensity
public import EVIPaper.Found.M.BorelBiLipschitzPartition

/-! codex. Endpoint density with multiplicity for the actual HK characteristic.
At time zero the zero-growth branch is creation, and at time one it is
annihilation. All regular preimages contribute to the target density. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

omit [BorelSpace E] [m.IsAddHaarMeasure] in
/-- On the supplied differentiability domain the regular set removes the creation
branch at time zero and the annihilation branch at time one. -/
theorem mem_hopfLaxRegularDensitySet_iff_static {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (hl : LowerSemicontinuous u) (hr : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {G : Set E} (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) {x : E} (hx : x ∈ G) :
    x ∈ hopfLaxRegularDensitySet G s t u v ↔
      (t = 0 → x ∉ hopfLaxCreationSet v) ∧ (t = 1 → x ∉ hopfLaxAnnihilationSet u) ∧
        0 < hopfLaxCharacteristicJacobian s t u v x := by
  have he := hopfLaxCharFactor_zero_iff_static hs hs' ht hu hl hr huv (hsub hx).1.1.1
  simp only [hopfLaxRegularDensitySet, mem_ofPred_eq, hx, true_and, ne_eq, he, not_or, not_and]
  tauto

omit [BorelSpace E] [m.IsAddHaarMeasure] in
/-- The intrinsic spatial derivative differentiates the map on the actual regular set. -/
theorem hasFDerivWithinAt_hopfLaxRegularDensitySet {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {G : Set E} (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v)
    {x : E} (hx : x ∈ hopfLaxRegularDensitySet G s t u v) :
    HasFDerivWithinAt (hopfLaxCharacteristicMap s t u) (hopfLaxCharacteristicDifferential s t u v x)
      (hopfLaxRegularDensitySet G s t u v) x :=
  (hasFDerivWithinAt_hopfLaxCharacteristicDifferential hs hs' hu huv (hsub hx.1).1 hx.2.1).mono
    fun _ hz ↦ (hsub hz.1).1.1.1

/-- The regular HK map is bi-Lipschitz on a countable disjoint Borel
partition, including at either physical endpoint. -/
theorem hopfLaxRegularDensitySet_biLipschitz_partition {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {G : Set E} (hG : MeasurableSet G)
    (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) :
    ∃ P : ℕ → Set E, Pairwise (Function.onFun Disjoint P) ∧ (∀ n, MeasurableSet (P n)) ∧
      (⋃ n, P n) = hopfLaxRegularDensitySet G s t u v ∧ ∀ n, ∃ K L : ℝ≥0,
        LipschitzWith K ((P n).domRestrict (hopfLaxCharacteristicMap s t u)) ∧
        AntilipschitzWith L ((P n).domRestrict (hopfLaxCharacteristicMap s t u)) :=
  exists_biLipschitz_borel_partition (measurableSet_hopfLaxRegularDensitySet m hs hs' hu huv hG hsub)
    (fun _ hx ↦ hasFDerivWithinAt_hopfLaxRegularDensitySet m hs hs' hu huv hsub hx)
    (fun _ hx ↦ hx.2.2.ne')

/-- On any Borel source subset of the common differentiability domain the
characteristic has countable regular fibres and satisfies the weighted area
formula for every nonnegative Borel weight on that set. -/
theorem hopfLaxRegularDensitySet_area {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z)
    (huv : v ≤ forwardHopfLax 1 u) {G : Set E} (hG : MeasurableSet G)
    (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v) :
    let S := hopfLaxRegularDensitySet G s t u v
    let T := hopfLaxCharacteristicMap s t u
    (∀ y, (S ∩ T ⁻¹' {y}).Countable) ∧
      ∀ w : E → ℝ≥0∞, Measurable (fun x : S ↦ w x) →
        Measurable (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), w x) ∧
        (∫⁻ y, ∑' x : ↥(S ∩ T ⁻¹' {y}), w x ∂m) =
          ∫⁻ x in S, ENNReal.ofReal (hopfLaxCharacteristicJacobian s t u v x) * w x ∂m := by
  intro S T
  have hS : MeasurableSet S := measurableSet_hopfLaxRegularDensitySet m hs hs' hu huv hG hsub
  have hA (x) (hx : x ∈ S) := hasFDerivWithinAt_hopfLaxRegularDensitySet m hs hs' hu huv hsub hx
  have hd (x) (hx : x ∈ S) : (hopfLaxCharacteristicDifferential s t u v x).det ≠ 0 := hx.2.2.ne'
  refine ⟨countable_nonsingular_fibre hS hA hd, fun w hw ↦ ?_⟩
  obtain ⟨hm, ha⟩ := weighted_nonsingular_area m hS hA hd hw
  refine ⟨hm, ha.trans (setLIntegral_congr_fun hS fun x hx ↦ ?_)⟩
  change ENNReal.ofReal |hopfLaxCharacteristicJacobian s t u v x| * _ = _
  rw [abs_of_pos hx.2.2]

/-- The density of an absolutely continuous weighted endpoint is a sum over
its full regular fibre, for any Borel source density and any Borel full source
set contained in the positive-density part of the common domain. -/
theorem hopfLaxEndpoint_withDensity_fibreSum {s t : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ht : t ∈ Icc 0 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (hl : LowerSemicontinuous u)
    (hr : UpperSemicontinuous v) (huv : v ≤ forwardHopfLax 1 u)
    {c : E → ℝ≥0∞} (hc : Measurable c) {ν : Measure E} (hac : ν ≪ m)
    (hpush : transportGrowthMeasure (m.withDensity c) (hopfLaxCharacteristicMap s t u)
      (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) = ν)
    {G : Set E} (hG : MeasurableSet G) (hsub : G ⊆ hopfLaxRationalDifferentiabilitySet m s u v)
    (hpos : ∀ x ∈ G, 0 < c x) (hfull : ∀ᵐ x ∂m.withDensity c, x ∈ G) :
    let S := hopfLaxRegularDensitySet G s t u v
    let T := hopfLaxCharacteristicMap s t u
    m.withDensity (fun y ↦ ∑' x : ↥(S ∩ T ⁻¹' {y}), hopfLaxTransportedDensity s t u v c x) = ν := by
  intro S T
  let q (x : E) := (hopfLaxCharacteristicGrowth s t u x).toNNReal
  let Q (x : E) := (q x : ℝ≥0∞) ^ 2
  have hQ : Measurable Q :=
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).coe_nnreal_ennreal.pow_const 2
  have hreal (x : E) : Q x = ENNReal.ofReal (hopfLaxCharacteristicGrowth s t u x ^ 2) :=
    (ENNReal.ofReal_pow (show 0 ≤ hopfLaxCharacteristicGrowth s t u x from
      hopfLaxCharGrowth_nonneg _ _ _) 2).symm
  have hZ := measure_hopfLaxCriticalDensitySet_eq_zero m hs hs' ht hu huv hc hac hpush hsub hpos
  have hweight : ∀ᵐ x ∂m.withDensity (c * Q), x ∈ S := by
    rw [withDensity_mul m hc hQ, ae_withDensity_iff hQ]
    filter_upwards [hfull, (withDensity_absolutelyContinuous m c).ae_le
      (measure_eq_zero_iff_ae_notMem.mp hZ)] with x hx hout hQx
    have hF : hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal ≠ 0 := by
      intro he
      have hz := hopfLaxContactGradient_eq_zero_of_charFactor_eq_zero hs hs' ht hu hl hr huv
        (hsub hx).1.1.1 he
      have hq := (hopfLaxCharacteristic_of_zero_gradient hs hs' ht hu hz).2.trans he
      exact hQx (by simp [Q, q, hq])
    have hJ := (hopfLaxCharacteristicJacobian_limit_nonneg hs hs' ht hu huv (hsub hx).1 hF).2
    exact ⟨hx, hF, lt_of_le_of_ne hJ (fun he ↦ hout ⟨hx, hF, he.symm⟩)⟩
  have hS : MeasurableSet S := measurableSet_hopfLaxRegularDensitySet m hs hs' hu huv hG hsub
  have hA (x) (hx : x ∈ S) := hasFDerivWithinAt_hopfLaxRegularDensitySet m hs hs' hu huv hsub hx
  have hd (x) (hx : x ∈ S) : (hopfLaxCharacteristicDifferential s t u v x).det ≠ 0 := hx.2.2.ne'
  have hm := measurable_hopfLaxTransportedDensity_regularSet (t := t) m hs hs' hu huv hsub hc
  have hmul (x) (hx : x ∈ S) : ENNReal.ofReal |(hopfLaxCharacteristicDifferential s t u v x).det| *
      hopfLaxTransportedDensity s t u v c x = (c * Q) x := by
    change ENNReal.ofReal |hopfLaxCharacteristicJacobian s t u v x| * _ = c x * Q x
    rw [abs_of_pos hx.2.2, hreal]
    exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hx.2.2).ne' ENNReal.ofReal_ne_top).mp rfl
  rw [withDensity_fibreSum_of_concentrated m hS (measurable_hopfLaxCharacteristicMap hs hs' hu t)
    hA hd hm hmul hweight, withDensity_mul m hc hQ]
  exact hpush

end EVIPaper
