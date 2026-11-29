module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyDomination
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec6.CompactHKTightness
public import EVIPaper.Sec6.Exhaustion
public import EVIPaper.Sec6.IsometricFlow

/-!
# Exhaustion by closed height sublevels for actual HK measures

For a real height `g`, truncate the measure by restriction to `g ≤ R`. The missing mass
is the mass on `g > R`. The compact-domain estimates for a 1-Lipschitz height also
control the boundary, so they imply the tail estimate required by `HKExhaustion`.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec6

open Set Filter Topology MeasureTheory Sec2 Sec5
open scoped NNReal ENNReal

variable {X : Type*}

/-- Closed exhaustion regions for a continuous real height. -/
def hkExhaustionSet (g : X → ℝ) (R : ℝ) : Set X := {x | g x ≤ R}

/-- The height sublevels increase with the truncation radius. -/
theorem hkExhaustionSet_mono (g : X → ℝ) : Monotone (hkExhaustionSet g) :=
  fun _ _ h _ hx ↦ hx.trans h

/-- Every finite value of the height belongs to an exhaustion region. -/
theorem iUnion_hkExhaustionSet (g : X → ℝ) : ⋃ R, hkExhaustionSet g R = univ :=
  eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨g x, show g x ≤ g x by rfl⟩

theorem isClosed_hkExhaustionSet [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) (R : ℝ) :
    IsClosed (hkExhaustionSet g R) := isClosed_le hg continuous_const

variable [MeasurableSpace X]

/-- Ambient finite measures concentrated on the closed height region. -/
def hkExhaustionXR (g : X → ℝ) (R : ℝ) : Set (HKMeasure X) :=
  {μ | μ.toFiniteMeasure.toMeasure (hkExhaustionSet g R)ᶜ = 0}

/-- Truncation leaves the measure in the ambient space. -/
noncomputable def hkExhaustionP (g : X → ℝ) (R : ℝ) (μ : HKMeasure X) : HKMeasure X :=
  ⟨μ.toFiniteMeasure.restrict (hkExhaustionSet g R)⟩

/-- Real mass discarded by the restriction, excluding the boundary of the closed region. -/
noncomputable def hkExhaustionTail (g : X → ℝ) (R : ℝ) (μ : HKMeasure X) : ℝ :=
  μ.toFiniteMeasure.toMeasure.real (hkExhaustionSet g R)ᶜ

theorem hkExhaustionXR_mono (g : X → ℝ) : Monotone (hkExhaustionXR g) :=
  fun _ _ h _ hx ↦ measure_mono_null (compl_subset_compl.mpr (hkExhaustionSet_mono g h)) hx

theorem hkExhaustionP_mem {g : X → ℝ} (hg : Measurable g) (R : ℝ) (μ : HKMeasure X) :
    hkExhaustionP g R μ ∈ hkExhaustionXR g R := by
  have hs : MeasurableSet (hkExhaustionSet g R) := measurableSet_le hg measurable_const
  change (μ.toFiniteMeasure.toMeasure.restrict (hkExhaustionSet g R)) (hkExhaustionSet g R)ᶜ = 0
  simp [Measure.restrict_apply hs.compl]

theorem hkExhaustionTail_nonneg (g : X → ℝ) (R : ℝ) (μ : HKMeasure X) :
    0 ≤ hkExhaustionTail g R μ := ENNReal.toReal_nonneg

/-- The discarded mass tends to zero for every finite measure along all real radii. -/
theorem tendsto_hkExhaustionTail {g : X → ℝ} (hg : Measurable g) (μ : HKMeasure X) :
    Tendsto (fun R : ℝ ↦ hkExhaustionTail g R μ) atTop (𝓝 0) := by
  let ν := μ.toFiniteMeasure.toMeasure
  have hmass : Tendsto (fun R ↦ ν.real (hkExhaustionSet g R)) atTop (𝓝 (ν.real univ)) := by
    apply (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp
    simpa only [iUnion_hkExhaustionSet, Function.comp_def] using
      (tendsto_measure_iUnion_atTop (μ := ν) (hkExhaustionSet_mono g))
  have htail (R : ℝ) : hkExhaustionTail g R μ = ν.real univ - ν.real (hkExhaustionSet g R) :=
    measureReal_compl (measurableSet_le hg measurable_const)
  simpa only [htail, sub_self] using (tendsto_const_nhds (x := ν.real univ)).sub hmass

section Ambient

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- Measures supported on any closed height sublevel form a closed set for HK. -/
theorem isClosed_hkExhaustionXR {g : X → ℝ} (hg : Continuous g) (R : ℝ) :
    IsClosed (hkExhaustionXR g R) :=
  (FiniteMeasureOps.isClosed_concentrated (isClosed_hkExhaustionSet hg R)).preimage
    HKMeasure.continuous_toFiniteMeasure

theorem dist_hkExhaustionP_sq_le {g : X → ℝ} (hg : Measurable g) (R : ℝ) (μ : HKMeasure X) :
    dist (hkExhaustionP g R μ) μ ^ 2 ≤ hkExhaustionTail g R μ := by
  rw [dist_comm]
  exact hkDistance_restrict_sq_le μ (measurableSet_le hg measurable_const)

variable (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e : ℝ}
  (he : (e : EReal) ≤ slopeZero E)

local notation "Φ" => (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he))

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
/-- The relaxed energy of the restricted measure satisfies the truncation estimate also
when the original energy is infinite. -/
theorem energy_hkExhaustionP_le {g : X → ℝ} (hg : Measurable g) (R : ℝ) (μ : HKMeasure X) :
    Φ (hkExhaustionP g R μ) ≤ Φ μ + ((max (-e) 0 * hkExhaustionTail g R μ : ℝ) : EReal) :=
  relaxedEnergy_restrict_le hE m μ (measurableSet_le hg measurable_const) he

/-- The whole geometric and energy part of `HKExhaustion` for real measures. The two
remaining inputs specify the compact-domain flows and their uniform mass and tail bounds. -/
noncomputable def hkMeasureExhaustion (g : X → ℝ) (hg : Continuous g)
    (S : ℝ → ℝ → HKMeasure X → HKMeasure X) (Rmin : ℝ) {lam : ℝ}
    (hflow : ∀ R : ℝ, Rmin ≤ R →
      IsEVIFlow (restrictTo Φ (hkExhaustionXR g R)) lam (hkExhaustionXR g R) (S R))
    (htight : ∀ R₀ : ℝ, Rmin ≤ R₀ → ∀ x ∈ hkExhaustionXR g R₀ ∩ dom Φ, ∀ T : ℝ, 0 < T →
      ∃ Km C₁ R₁ : ℝ, 0 ≤ C₁ ∧ R₀ ≤ R₁ ∧ 1 ≤ R₁ ∧
        (∀ R : ℝ, R₀ ≤ R → ∀ t ∈ Icc 0 T, ((S R t x).toFiniteMeasure.mass : ℝ) ≤ Km) ∧
        (∀ R R' : ℝ, R₁ ≤ R → R ≤ R' → ∀ t ∈ Icc 0 T, hkExhaustionTail g R (S R' t x) ≤ C₁ / R)) :
    HKExhaustion HKMeasure.hkSpace Φ lam e where
  XR := hkExhaustionXR g
  S := S
  P := hkExhaustionP g
  tail := hkExhaustionTail g
  Rmin := Rmin
  energy_ge μ := relaxedEnergy_mass_lower hE m μ _ he
  mono _ _ h := hkExhaustionXR_mono g h
  closed := isClosed_hkExhaustionXR hg
  flow := hflow
  P_mem R _ := hkExhaustionP_mem hg.measurable R
  tail_nonneg := hkExhaustionTail_nonneg g
  tail_tendsto := tendsto_hkExhaustionTail hg.measurable
  trunc_dist R _ := dist_hkExhaustionP_sq_le hg.measurable R
  trunc_energy R _ μ _ := energy_hkExhaustionP_le m hE he hg.measurable R μ
  tight := htight

end Ambient

/-- The physical tail constant in Proposition `hk:tight`, common to all outer domains. -/
noncomputable def hkExhaustionTailConstant (e T E₀ M : ℝ) : ℝ :=
  Real.pi * (hkTightK e T ^ 2 * Real.sqrt (hkTightK e T)) *
    Real.sqrt (M * T * hkTightD e T E₀ M)

private theorem mass_extend {A : Set X} (μ : HKMeasure A) :
    μ.extend.toFiniteMeasure.mass = μ.toFiniteMeasure.mass := by
  change (μ.toFiniteMeasure.map (Subtype.val : A → X)) univ = μ.toFiniteMeasure univ
  rw [FiniteMeasure.map_apply _ measurable_subtype_coe MeasurableSet.univ, preimage_univ]

/-- Concentration of the extended measure gives the same height bound intrinsically. -/
theorem hkExhaustion_ae_of_extend_mem {A : Set X} {g : X → ℝ} (hg : Measurable g) {R : ℝ}
    {μ : HKMeasure A} (hx : μ.extend ∈ hkExhaustionXR g R) :
    ∀ᵐ z : A ∂μ.toFiniteMeasure.toMeasure, g (z : X) ≤ R := by
  apply ae_iff.mpr
  change (μ.toFiniteMeasure.map (Subtype.val : A → X)).toMeasure (hkExhaustionSet g R)ᶜ = 0 at hx
  have hs : MeasurableSet (hkExhaustionSet g R) := measurableSet_le hg measurable_const
  rwa [FiniteMeasure.map_apply' _ measurable_subtype_coe.aemeasurable hs.compl] at hx

/-- The intrinsic outer mass includes the boundary of the ambient tail. -/
theorem hkExhaustionTail_extend_le {A : Set X} {g : X → ℝ} (hg : Measurable g) (R : ℝ)
    (μ : HKMeasure A) :
    hkExhaustionTail g R μ.extend ≤ μ.toFiniteMeasure.toMeasure.real {z | R ≤ g z} := by
  have hs : MeasurableSet (hkExhaustionSet g R) := measurableSet_le hg measurable_const
  change (μ.toFiniteMeasure.map (Subtype.val : A → X)).toMeasure.real (hkExhaustionSet g R)ᶜ ≤ _
  rw [measureReal_def, FiniteMeasure.map_apply' _ measurable_subtype_coe.aemeasurable hs.compl]
  exact measureReal_mono (fun z hz ↦ (lt_of_not_ge (show ¬g (z : X) ≤ R from hz)).le)

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- Transport the uniform mass and outer-mass estimates for an intrinsic flow to measures
carried by the smaller ambient sublevel. No center in the intrinsic domain is required. -/
theorem hkExhaustion_bounds_of_intrinsic {g : X → ℝ} (hg : LipschitzWith 1 g)
    {φ : HKMeasure X → EReal} {e R₀ R T t : ℝ} (hR : R₀ ≤ R)
    {F : ℝ → HKMeasure (hkExhaustionSet g R) → HKMeasure (hkExhaustionSet g R)}
    (hF : HKFlowTightBounds (φ ∘ HKMeasure.extend) e F)
    {x : HKMeasure X} (hx : x ∈ hkExhaustionXR g R₀) (hdom : x ∈ dom φ) (ht : t ∈ Icc 0 T) :
    let y := extendFlow HKMeasure.extend F t x
    (y.toFiniteMeasure.mass : ℝ) ≤ hkTightK e T * x.toFiniteMeasure.mass ∧
      ∀ ρ : ℝ, 0 < ρ → 2 * R₀ ≤ ρ → hkExhaustionTail g ρ y ≤
        hkExhaustionTailConstant e T (φ x).toReal x.toFiniteMeasure.mass / ρ := by
  have hclosed := isClosed_hkExhaustionSet hg.continuous R
  let : IsClosed (hkExhaustionSet g R) := hclosed
  obtain ⟨η, rfl⟩ : x ∈ range (HKMeasure.extend (s := hkExhaustionSet g R)) := by
    rw [HKMeasure.range_extend hclosed.measurableSet]
    exact hkExhaustionXR_mono g hR hx
  dsimp only
  rw [extendFlow_apply_image (HKMeasure.isometry_extend hclosed.measurableSet).injective,
    mass_extend, mass_extend]
  obtain ⟨hmass, _, _, htail⟩ := hF η hdom T t ht
  refine ⟨hmass, fun ρ hρ h2 ↦ (hkExhaustionTail_extend_le hg.continuous.measurable ρ _).trans ?_⟩
  have hheight : LipschitzWith 1 (g ∘ (Subtype.val : hkExhaustionSet g R → X)) := by
    simpa only [one_mul] using hg.comp (LipschitzWith.subtype_val (hkExhaustionSet g R))
  exact htail _ hheight R₀ ρ hρ h2 (hkExhaustion_ae_of_extend_mem hg.continuous.measurable hx)

variable (m : Measure X) [SigmaFinite m] {E : ℝ → ℝ} (hE : IsEnergyDensity E) {e : ℝ}
  (he : (e : EReal) ≤ slopeZero E)

local notation "Φ" => (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ
  (energyNegative_ne_top_of_le_slopeZero E hE.map_zero m μ he))

/-- Construct the concrete exhaustion from its intrinsic EVI flows and Proposition
`hk:tight` on each domain. The extension, mass bound, uniform tail constant, and
threshold in the exhaustion are all supplied by the construction. -/
noncomputable def hkMeasureExhaustion_of_intrinsic (g : X → ℝ) (hg : LipschitzWith 1 g)
    (F : (R : ℝ) → ℝ → HKMeasure (hkExhaustionSet g R) → HKMeasure (hkExhaustionSet g R))
    (Rmin : ℝ) {lam : ℝ}
    (hF : ∀ R : ℝ, Rmin ≤ R →
      letI : IsClosed (hkExhaustionSet g R) := isClosed_hkExhaustionSet hg.continuous R
      IsEVIFlow (Φ ∘ HKMeasure.extend) lam univ (F R) ∧
        HKFlowTightBounds (Φ ∘ HKMeasure.extend) e (F R)) :
    HKExhaustion HKMeasure.hkSpace Φ lam e := by
  apply hkMeasureExhaustion m hE he g hg.continuous
    (fun R ↦ extendFlow HKMeasure.extend (F R)) Rmin
  · intro R hR
    have hclosed := isClosed_hkExhaustionSet hg.continuous R
    let : IsClosed (hkExhaustionSet g R) := hclosed
    simpa only [image_univ, HKMeasure.range_extend hclosed.measurableSet, hkExhaustionXR] using
      isEVIFlow_extendFlow (HKMeasure.isometry_extend hclosed.measurableSet) (hF R hR).1
  · intro R₀ hR₀ x hx T _
    let R₁ := max (max R₀ 1) (2 * R₀)
    have hR₁ : R₀ ≤ R₁ := (le_max_left R₀ 1).trans (le_max_left _ _)
    have h₁ : 1 ≤ R₁ := (le_max_right R₀ 1).trans (le_max_left _ _)
    refine ⟨hkTightK e T * x.toFiniteMeasure.mass,
      hkExhaustionTailConstant e T (Φ x).toReal x.toFiniteMeasure.mass, R₁, ?_, hR₁, h₁, ?_, ?_⟩
    · unfold hkExhaustionTailConstant
      positivity
    · intro R hR t ht
      exact (hkExhaustion_bounds_of_intrinsic hg hR (hF R (hR₀.trans hR)).2 hx.1 hx.2 ht).1
    · intro R R' hR hRR t ht
      have hR' := hR₁.trans (hR.trans hRR)
      exact (hkExhaustion_bounds_of_intrinsic hg hR' (hF R' (hR₀.trans hR')).2 hx.1 hx.2 ht).2 R
        (zero_lt_one.trans_le (h₁.trans hR)) ((le_max_right _ _).trans hR)

end EVIPaper.Sec6
