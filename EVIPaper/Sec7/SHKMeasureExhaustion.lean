module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.NormalizedMeasureEnergy
public import EVIPaper.Sec6.HKMeasureExhaustion
public import EVIPaper.Sec7.CompactSHKTightness
public import EVIPaper.Sec7.Exhaustion

/-!
# Exhaustion by normalized restrictions for actual spherical HK measures

On each closed height sublevel, condition the probability on its retained mass. When all
its mass is lost, use the Dirac probability at an anchor belonging to the first sublevel.
This gives a supported truncation at every admissible radius.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec7

open Set Filter Topology MeasureTheory Sec2 Sec5 Sec6
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The probabilities concentrated on `g ≤ R`. -/
def shkExhaustionXR (g : X → ℝ) (R : ℝ) : Set (SHKMeasure X) :=
  SHKMeasure.toHKMeasure ⁻¹' hkExhaustionXR g R

/-- Real probability mass outside the closed height sublevel. -/
noncomputable def shkExhaustionTail (g : X → ℝ) (R : ℝ) (ν : SHKMeasure X) : ℝ :=
  hkExhaustionTail g R ν.toHKMeasure

/-- The HK-valued unnormalized restriction of a probability. -/
noncomputable def shkExhaustionCut (g : X → ℝ) (R : ℝ) (ν : SHKMeasure X) : HKMeasure X :=
  hkExhaustionP g R ν.toHKMeasure

/-- Probability-valued truncation, using a fixed Dirac mass if no mass is retained. -/
noncomputable def shkExhaustionTrunc {g : X → ℝ} (hg : Measurable g) (o : X)
    (R : ℝ) (ν : SHKMeasure X) : SHKMeasure X :=
  if ht : (ν.toProbabilityMeasure : Measure X) (hkExhaustionSet g R)ᶜ < 1 then
    ν.normalizedRestrict (measurableSet_le hg measurable_const) ht
  else ⟨⟨Measure.dirac o, inferInstance⟩⟩

theorem shkExhaustionTail_lt_one_iff (g : X → ℝ) (R : ℝ) (ν : SHKMeasure X) :
    shkExhaustionTail g R ν < 1 ↔ (ν.toProbabilityMeasure : Measure X) (hkExhaustionSet g R)ᶜ < 1 :=
  (ENNReal.toReal_one ▸ ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top)

theorem shkExhaustionTail_le_one (g : X → ℝ) (R : ℝ) (ν : SHKMeasure X) :
    shkExhaustionTail g R ν ≤ 1 := by
  change ((ν.toProbabilityMeasure : Measure X) (hkExhaustionSet g R)ᶜ).toReal ≤ 1
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

theorem shkExhaustionXR_mono (g : X → ℝ) : Monotone (shkExhaustionXR g) :=
  fun _ _ h _ hx ↦ hkExhaustionXR_mono g h hx

/-- Truncation is supported on the sublevel, including the zero-retained-mass branch. -/
theorem shkExhaustionTrunc_mem {g : X → ℝ} (hg : Measurable g) (o : X) {R : ℝ}
    (ho : g o ≤ R) (ν : SHKMeasure X) : shkExhaustionTrunc hg o R ν ∈ shkExhaustionXR g R := by
  let A := hkExhaustionSet g R
  have hA : MeasurableSet A := measurableSet_le hg measurable_const
  unfold shkExhaustionTrunc
  split_ifs with ht
  · change ((ν.normalizedRestrict hA ht).toProbabilityMeasure : Measure X) Aᶜ = 0
    rw [SHKMeasure.normalizedRestrict_toMeasure]
    simp [Measure.smul_apply, Measure.restrict_apply hA.compl]
  · change Measure.dirac o Aᶜ = 0
    rw [Measure.dirac_apply' _ hA.compl]
    exact indicator_of_notMem (show o ∉ Aᶜ from fun h ↦ h ho) _

theorem shkExhaustionTrunc_of_tail_lt_one {g : X → ℝ} (hg : Measurable g) (o : X) (R : ℝ)
    (ν : SHKMeasure X) (ht : shkExhaustionTail g R ν < 1) :
    shkExhaustionTrunc hg o R ν = ν.normalizedRestrict (measurableSet_le hg measurable_const)
      ((shkExhaustionTail_lt_one_iff g R ν).mp ht) := by
  simp only [shkExhaustionTrunc, (shkExhaustionTail_lt_one_iff g R ν).mp ht, ↓reduceDIte]

/-- When the closed sublevel has no mass the fixed anchor supplies the whole probability. -/
theorem shkExhaustionTrunc_of_zero_retained {g : X → ℝ} (hg : Measurable g) (o : X) (R : ℝ)
    (ν : SHKMeasure X) (ht : (ν.toProbabilityMeasure : Measure X) (hkExhaustionSet g R) = 0) :
    shkExhaustionTrunc hg o R ν = (⟨⟨Measure.dirac o, inferInstance⟩⟩ : SHKMeasure X) := by
  have hone : (ν.toProbabilityMeasure : Measure X) (hkExhaustionSet g R)ᶜ = 1 :=
    (prob_compl_eq_one_iff (measurableSet_le hg measurable_const)).mpr ht
  have hn := not_lt.mpr hone.ge
  simp only [shkExhaustionTrunc, hn, ↓reduceDIte]

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- The retained finite measure has exactly one minus the discarded mass. -/
theorem shkExhaustionCut_mass {g : X → ℝ} (hg : Measurable g) (R : ℝ) (ν : SHKMeasure X) :
    HKMeasure.hkSpace.mass (shkExhaustionCut g R ν) = 1 - shkExhaustionTail g R ν := by
  let μ : Measure X := ν.toProbabilityMeasure
  have hs : MeasurableSet (hkExhaustionSet g R) := measurableSet_le hg measurable_const
  change ((μ.restrict (hkExhaustionSet g R)) univ).toReal = 1 - μ.real (hkExhaustionSet g R)ᶜ
  rw [Measure.restrict_apply_univ, measureReal_compl hs, probReal_univ]
  exact (sub_sub_cancel _ _).symm

theorem shkExhaustionTrunc_toHKMeasure {g : X → ℝ} (hg : Measurable g) (o : X) (R : ℝ)
    (ν : SHKMeasure X) (ht : shkExhaustionTail g R ν < 1) :
    (shkExhaustionTrunc hg o R ν).toHKMeasure =
      HKMeasure.hkSpace.normalise (shkExhaustionCut g R ν) := by
  rw [shkExhaustionTrunc_of_tail_lt_one hg o R ν ht]
  apply HKMeasure.equiv.injective
  exact (ν.normalizedRestrict_toFiniteMeasure _ _).trans
    (shkExhaustionCut g R ν).normalise_toFiniteMeasure.symm

section Ambient

variable (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L : ℝ}
  (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))

local notation "Φ" => boundedSlopeSHKEnergy hE m he

include hL

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
/-- The sharp normalized energy bound also covers the fallback when the retained mass is zero. -/
theorem energy_shkExhaustionTrunc_le {g : X → ℝ} (hg : Measurable g) (o : X) (R : ℝ)
    (ν : SHKMeasure X) :
    Φ (shkExhaustionTrunc hg o R ν) ≤ Φ ν + (((L - e) * shkExhaustionTail g R ν : ℝ) : EReal) := by
  by_cases h : shkExhaustionTail g R ν < 1
  · rw [shkExhaustionTrunc_of_tail_lt_one hg o R ν h]
    exact relaxedEnergy_normalizedRestrict_le hE m ν _ _ he hL
  · have hone := le_antisymm (shkExhaustionTail_le_one g R ν) (le_of_not_gt h)
    rw [hone, mul_one]
    calc
      _ ≤ (L : EReal) := (shk_energy_bounds_of_bounded_slopes hE m he hL _).2
      _ = (e : EReal) + ((L - e : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      _ ≤ _ := add_le_add (shk_energy_bounds_of_bounded_slopes hE m he hL ν).1 le_rfl

/-- Assemble the concrete SHK exhaustion from the ambient constrained flows and their
tail estimates. A single point of the first closed region supplies all fallback probabilities. -/
noncomputable def shkMeasureExhaustion (g : X → ℝ) (hg : Continuous g)
    (S : ℝ → ℝ → SHKMeasure X → SHKMeasure X) (Rmin : ℝ) (hne : (hkExhaustionSet g Rmin).Nonempty)
    {lam : ℝ} (hflow : ∀ R : ℝ, Rmin ≤ R →
      IsEVIFlow (restrictTo Φ (shkExhaustionXR g R)) lam (shkExhaustionXR g R) (S R))
    (htight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ x ∈ shkExhaustionXR g R₀, ∀ T : ℝ, 0 < T →
      ∃ C₁ R₁ : ℝ, 0 ≤ C₁ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧ ∀ R R' : ℝ, R₁ ≤ R → R ≤ R' →
        ∀ t ∈ Icc 0 T, shkExhaustionTail g R (S R' t x) ≤ C₁ / R) :
    SHKExhaustion SHKMeasure.sphere Φ lam e L where
  XR := shkExhaustionXR g
  flowS := S
  trunc := shkExhaustionTrunc hg.measurable hne.choose
  cutM := shkExhaustionCut g
  tail := shkExhaustionTail g
  Rmin := Rmin
  slopes := EReal.coe_le_coe_iff.mp (he.trans ((slopeZero_le_slopeInf E).trans hL))
  energy_ge ν := (shk_energy_bounds_of_bounded_slopes hE m he hL ν).1
  energy_le ν := (shk_energy_bounds_of_bounded_slopes hE m he hL ν).2
  mono _ _ h := shkExhaustionXR_mono g h
  closed R := (isClosed_hkExhaustionXR hg R).preimage
    SHKMeasure.lipschitzWith_toHKMeasure.continuous
  flow := hflow
  trunc_mem _ hR := shkExhaustionTrunc_mem hg.measurable _ (le_trans hne.choose_spec hR)
  tail_nonneg R ν := hkExhaustionTail_nonneg g R ν.toHKMeasure
  tail_le_one := shkExhaustionTail_le_one g
  tail_tendsto ν := tendsto_hkExhaustionTail hg.measurable ν.toHKMeasure
  cut_mass := shkExhaustionCut_mass hg.measurable
  cut_dist R _ ν :=
    hkDistance_restrict_sq_le ν.toHKMeasure (isClosed_hkExhaustionSet hg R).measurableSet
  trunc_eq R _ ν := shkExhaustionTrunc_toHKMeasure hg.measurable _ R ν
  trunc_energy R _ ν _ := energy_shkExhaustionTrunc_le m hE he hL hg.measurable _ R ν
  tight := htight

end Ambient

/-- The uniform intrinsic SHK estimate also bounds the strict tail of the ambient extension. -/
theorem shkExhaustion_bounds_of_intrinsic {g : X → ℝ} (hg : LipschitzWith 1 g)
    {ω R₀ R T t : ℝ} (hR : R₀ ≤ R)
    {F : ℝ → SHKMeasure (hkExhaustionSet g R) → SHKMeasure (hkExhaustionSet g R)}
    (hF : SHKFlowTightBounds ω F) {x : SHKMeasure X} (hx : x ∈ shkExhaustionXR g R₀)
    (ht : t ∈ Icc 0 T) {ρ : ℝ} (hρ : 0 < ρ) (h2 : 2 * R₀ ≤ ρ) :
    shkExhaustionTail g ρ (extendFlow SHKMeasure.extend F t x) ≤
      Real.pi * shkTightK ω T ^ 2 * Real.sqrt (T * ω) / ρ := by
  have hc := isClosed_hkExhaustionSet hg.continuous R
  let : IsClosed (hkExhaustionSet g R) := hc
  obtain ⟨η, rfl⟩ : x ∈ range (SHKMeasure.extend (s := hkExhaustionSet g R)) := by
    rw [SHKMeasure.range_extend hc.measurableSet]
    exact shkExhaustionXR_mono g hR hx
  rw [extendFlow_apply_image (SHKMeasure.isometry_extend hc.measurableSet).injective]
  apply (hkExhaustionTail_extend_le hg.continuous.measurable ρ (F t η).toHKMeasure).trans
  have hheight : LipschitzWith 1 (g ∘ (Subtype.val : hkExhaustionSet g R → X)) := by
    simpa only [one_mul] using hg.comp (LipschitzWith.subtype_val (hkExhaustionSet g R))
  exact hF η T t ht _ hheight R₀ ρ hρ h2
    (hkExhaustion_ae_of_extend_mem hg.continuous.measurable (μ := η.toHKMeasure) hx)

variable (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e L : ℝ}
  (he : (e : EReal) ≤ slopeZero E) (hL : slopeInf E ≤ (L : EReal))

local notation "Φ" => boundedSlopeSHKEnergy hE m he

/-- The actual SHK exhaustion from intrinsic compact flows and their proved spherical
tightness bounds. The anchor can be chosen anywhere in the first closed region. -/
noncomputable def shkMeasureExhaustion_of_intrinsic (g : X → ℝ) (hg : LipschitzWith 1 g)
    (F : (R : ℝ) → ℝ → SHKMeasure (hkExhaustionSet g R) → SHKMeasure (hkExhaustionSet g R))
    (Rmin : ℝ) (hne : (hkExhaustionSet g Rmin).Nonempty) {lam : ℝ}
    (hF : ∀ R : ℝ, Rmin ≤ R →
      letI : IsClosed (hkExhaustionSet g R) := isClosed_hkExhaustionSet hg.continuous R
      IsEVIFlow (Φ ∘ SHKMeasure.extend) lam univ (F R) ∧ SHKFlowTightBounds (L - e) (F R)) :
    SHKExhaustion SHKMeasure.sphere Φ lam e L := by
  apply shkMeasureExhaustion m hE he hL g hg.continuous
    (fun R ↦ extendFlow SHKMeasure.extend (F R)) Rmin hne
  · intro R hR
    have hc := isClosed_hkExhaustionSet hg.continuous R
    let : IsClosed (hkExhaustionSet g R) := hc
    have h := isEVIFlow_extendFlow (SHKMeasure.isometry_extend hc.measurableSet) (hF R hR).1
    rw [image_univ, SHKMeasure.range_extend hc.measurableSet] at h
    exact h
  · intro R₀ hR₀ x hx T _
    let R₁ := max (max R₀ 1) (2 * R₀)
    have hR₁ : R₀ ≤ R₁ := (le_max_left R₀ 1).trans (le_max_left _ _)
    have h₁ : 1 ≤ R₁ := (le_max_right R₀ 1).trans (le_max_left _ _)
    refine ⟨Real.pi * shkTightK (L - e) T ^ 2 * Real.sqrt (T * (L - e)), R₁, by positivity,
      hR₁, h₁, ?_⟩
    intro R R' hR hRR t ht
    have hR' := hR₁.trans (hR.trans hRR)
    exact shkExhaustion_bounds_of_intrinsic hg hR' (hF R' (hR₀.trans hR')).2 hx ht
      (zero_lt_one.trans_le (h₁.trans hR)) ((le_max_right _ _).trans hR)

end EVIPaper.Sec7
