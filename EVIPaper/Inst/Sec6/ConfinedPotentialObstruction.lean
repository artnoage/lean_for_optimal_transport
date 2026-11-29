module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec5.ConfinedSubdomain
public import EVIPaper.Found.E.InteriorDensityEnergy
public import EVIPaper.Found.E.QuadraticCenterTest
public import EVIPaper.Found.E.Subdomain
public import EVIPaper.Inst.Sec3.SphericalNecessity
public import EVIPaper.Sec4.HighDimension.Duality
import Mathlib.Tactic

/-!
# Local potential obstruction in dimension at least three

E6, Corollary 1.2. Local agreement on bounded interior densities suffices for the
HK necessity theorem. In dimension at least three this forces a finite lower
bound for the energy divided by density near zero.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Metric Set Filter Real
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec3.SHKCharacterisation
  EVIPaper.Sec3.RigidityDilution EVIPaper.Sec4 EVIPaper.Sec4.HighDimension
  EVIPaper.PhysicalCone EVIPaper.QuadraticTest
open scoped ENNReal NNReal Topology

section MeasureLevel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `[on actual measures]` **Local agreement with `∫ E(ρ) dm + ∫ W dμ` on interior densities inside `U`.**
Mirrors canonical `CalibratedGraph.AgreesOnInteriorDensities`, restricted to measures whose compact
density carrier `L` lies inside the open `C²`-neighbourhood `U ⊆ interior Ω` of the potential `W`.
No assumption is placed on `Φ` or `W` outside `U`. -/
def AgreesOnLocalInteriorDensitiesWithPotential (m : Measure V) (Ω U : Set V) (band : Set ℝ)
    (E : ℝ → EReal) (W : V → ℝ) (Φ : HKMeasure Ω → EReal) : Prop :=
  let ref := m.comap (Subtype.val : Ω → V)
  ∀ (z : HKMeasure Ω) (ρ : Ω → ℝ) (L : Set V) (C : Set ℝ), Measurable ρ →
    (∀ x, 0 ≤ ρ x) → IsCompact L → L ⊆ U → L ⊆ interior Ω →
    (∀ x : Ω, (x : V) ∉ L → ρ x = 0) →
    IsCompact C → C ⊆ band → (∀ x, ρ x ∈ insert 0 C) →
    z.toFiniteMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    Φ z = (((∫ x, (E (ρ x)).toReal ∂ref) +
      ∫ x : Ω, W (x : V) ∂(z.toFiniteMeasure : Measure Ω) : ℝ) : EReal)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem integrable_potential_on_compact_carrier (m : Measure V) {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsOpen U) {W : V → ℝ} (hW : ContinuousOn W U)
    {z : HKMeasure Ω} {ρ : Ω → ℝ} {L : Set V}
    (hL : IsCompact L) (hLU : L ⊆ U)
    (hoff : ∀ x : Ω, (x : V) ∉ L → ρ x = 0)
    (hz : z.toFiniteMeasure.toMeasure =
      (m.comap (Subtype.val : Ω → V)).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    (∀ᵐ y ∂(z.extend.toFiniteMeasure : Measure V), y ∈ L) ∧
      Integrable W (z.extend.toFiniteMeasure : Measure V) ∧
      Integrable (fun x : Ω ↦ W (x : V)) (z.toFiniteMeasure : Measure Ω) ∧
      ∫ y : V, W y ∂(z.extend.toFiniteMeasure : Measure V) =
        ∫ x : Ω, W (x : V) ∂(z.toFiniteMeasure : Measure Ω) := by
  let ref := m.comap (Subtype.val : Ω → V)
  have hEmb : MeasurableEmbedding (Subtype.val : Ω → V) :=
    MeasurableEmbedding.subtype_coe hΩ.measurableSet
  have hext_eq : (z.extend.toFiniteMeasure : Measure V) =
      (z.toFiniteMeasure : Measure Ω).map (Subtype.val : Ω → V) := rfl
  have hLc_zero : (z.extend.toFiniteMeasure : Measure V) Lᶜ = 0 := by
    rw [hext_eq, Measure.map_apply hEmb.measurable hL.measurableSet.compl, hz,
      withDensity_apply _ (hEmb.measurable hL.measurableSet.compl)]
    have hzero : ∀ x ∈ (Subtype.val : Ω → V) ⁻¹' Lᶜ, ENNReal.ofReal (ρ x) = 0 := fun x hx ↦ by
      rw [hoff x hx, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun (hEmb.measurable hL.measurableSet.compl) hzero, lintegral_zero]
  have hL_ae : ∀ᵐ y ∂(z.extend.toFiniteMeasure : Measure V), y ∈ L := ae_iff.mpr hLc_zero
  have hU_ae : ∀ᵐ y ∂(z.extend.toFiniteMeasure : Measure V), y ∈ U := hL_ae.mono fun _ hy ↦ hLU hy
  have hrest : (z.extend.toFiniteMeasure : Measure V).restrict U =
      (z.extend.toFiniteMeasure : Measure V) := by
    apply Measure.ext
    intro A hA
    rw [Measure.restrict_apply hA]
    have hcompl : (z.extend.toFiniteMeasure : Measure V) Uᶜ = 0 := ae_iff.mp hU_ae
    have hdiff : (z.extend.toFiniteMeasure : Measure V) (A \ U) = 0 :=
      measure_mono_null (fun x hx ↦ hx.2) hcompl
    have hdisj : Disjoint (A ∩ U) (A \ U) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hunion : (A ∩ U) ∪ (A \ U) = A := Set.inter_union_sdiff A U
    calc
      (z.extend.toFiniteMeasure : Measure V) (A ∩ U)
          = (z.extend.toFiniteMeasure : Measure V) (A ∩ U) +
              (z.extend.toFiniteMeasure : Measure V) (A \ U) := by rw [hdiff, add_zero]
      _ = (z.extend.toFiniteMeasure : Measure V) ((A ∩ U) ∪ (A \ U)) :=
            (measure_union hdisj (hA.diff hU.measurableSet)).symm
      _ = (z.extend.toFiniteMeasure : Measure V) A := by rw [hunion]
  have hW_aemeas : AEStronglyMeasurable W (z.extend.toFiniteMeasure : Measure V) := by
    rw [← hrest]
    exact hW.aestronglyMeasurable hU.measurableSet
  obtain ⟨b, hb⟩ := hL.bddAbove_image ((hW.mono hLU).norm)
  have hW_int_ext : Integrable W (z.extend.toFiniteMeasure : Measure V) := by
    refine Integrable.of_bound hW_aemeas (max b 0) ?_
    filter_upwards [hL_ae] with y hy
    exact (hb ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  have hW_int_sub : Integrable (fun x : Ω ↦ W (x : V)) (z.toFiniteMeasure : Measure Ω) :=
    hEmb.integrable_map_iff.mp (hext_eq ▸ hW_int_ext)
  have hint_eq : ∫ y : V, W y ∂(z.extend.toFiniteMeasure : Measure V) =
      ∫ x : Ω, W (x : V) ∂(z.toFiniteMeasure : Measure Ω) := by
    rw [hext_eq, hEmb.integral_map]
  exact ⟨hL_ae, hW_int_ext, hW_int_sub, hint_eq⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- `[on actual measures]` **Bridge: adding `∫ W dμ` to any functional agreeing on interior densities.**
Whenever `Φ_E` satisfies canonical `CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ_E` and
`W` is continuous on open `U`, the sum `Φ_E(μ) + ∫ W dμ` (defined as `+∞` when `W ∉ L¹(μ)`)
satisfies `AgreesOnLocalInteriorDensitiesWithPotential m Ω U band E W`. -/
theorem agreesOnLocalInteriorDensitiesWithPotential_add (m : Measure V) {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsOpen U) {band : Set ℝ} {E : ℝ → EReal} {W : V → ℝ}
    (hW : ContinuousOn W U) {Φ_E : HKMeasure Ω → EReal}
    (hE : CalibratedGraph.AgreesOnInteriorDensities m Ω band E Φ_E) :
    AgreesOnLocalInteriorDensitiesWithPotential m Ω U band E W
      (fun μ : HKMeasure Ω ↦
        Φ_E μ +
          open Classical in
          if Integrable (fun x : Ω ↦ W (x : V)) (μ.toFiniteMeasure : Measure Ω)
          then ((∫ x : Ω, W (x : V) ∂(μ.toFiniteMeasure : Measure Ω) : ℝ) : EReal)
          else ⊤) := by
  classical
  intro z ρ L C hρ hnonneg hL hLU hLint hoff hC hCband hval hz
  have h1 := hE z ρ L C hρ hnonneg hL hLint hoff hC hCband hval hz
  obtain ⟨_, _, hW_int, _⟩ :=
    integrable_potential_on_compact_carrier m hΩ hU hW hL hLU hoff hz
  change Φ_E z + (if Integrable (fun x : Ω ↦ W (x : V)) (z.toFiniteMeasure : Measure Ω)
    then ((∫ x : Ω, W (x : V) ∂(z.toFiniteMeasure : Measure Ω) : ℝ) : EReal) else ⊤) = _
  rw [h1, ite_eq_left hW_int, ← EReal.coe_add]

/-- `[on actual measures]` **Bridge for canonical `relaxedEnergy + ∫ W dμ` on any closed `Ω`.** -/
theorem agreesOnLocalInteriorDensitiesWithPotential_relaxedEnergy_add (m : Measure V)
    [m.IsAddHaarMeasure] {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥)
    {W : V → ℝ} (hW : ContinuousOn W U) (band : Set ℝ) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    AgreesOnLocalInteriorDensitiesWithPotential m Ω U band (fun u ↦ (F u : EReal)) W
      (fun μ : HKMeasure Ω ↦
        relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ) +
          open Classical in
          if Integrable (fun x : Ω ↦ W (x : V)) (μ.toFiniteMeasure : Measure Ω)
          then ((∫ x : Ω, W (x : V) ∂(μ.toFiniteMeasure : Measure Ω) : ℝ) : EReal)
          else ⊤) := by
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  exact agreesOnLocalInteriorDensitiesWithPotential_add m hΩ hU hW
    (relaxedEnergy_agreesOnInteriorDensities m hΩ hF hdom band)

/-- `[on actual measures]` **Bridge for the confined negative-power energy `∫ W dμ - ∫ ρ^q dm` on any closed `Ω`.**
Applies directly even when `m(Ω) = ∞` and `slopeZero (negPow q) = ⊥` (where `rayEnergy_negative_ne_top`
does not hold globally on `HKMeasure Ω`), because compactly supported bounded interior densities
automatically have `ρ^q ∈ L¹(ref)` and `W ∈ L¹(μ)`. -/
theorem agreesOnLocalInteriorDensitiesWithPotential_confinedNegPower (m : Measure V)
    [m.IsAddHaarMeasure] {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U)
    {q : ℝ} (hq0 : 0 < q) {W : V → ℝ} (hW : ContinuousOn W U) :
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let ref := m.comap (Subtype.val : Ω → V)
    AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0) (fun u ↦ (negPow q u : EReal)) W
      (confinedNegPowerEnergy ref q (fun x : Ω ↦ W (x : V))) := by
  classical
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  intro ref z ρ L C hρ hnonneg hL hLU _ hoff hC _ hval hz
  obtain ⟨_, _, hW_int, _⟩ :=
    integrable_potential_on_compact_carrier m hΩ hU hW hL hLU hoff hz
  have hrn : measureDensity z ref =ᵐ[ref] ρ := by
    filter_upwards [Measure.rnDeriv_withDensity ref hρ.ennreal_ofReal] with x hx
    change (z.toFiniteMeasure.toMeasure.rnDeriv ref x).toReal = ρ x
    rw [hz, hx, ENNReal.toReal_ofReal (hnonneg x)]
  obtain ⟨u, hu⟩ := (hC.insert 0).bddAbove
  have hu_nn : 0 ≤ u := hu (mem_insert 0 C)
  let S : Set Ω := (Subtype.val : Ω → V) ⁻¹' L
  have hS : ref S < ⊤ := by
    change m.comap (Subtype.val : Ω → V) S < ⊤
    rw [comap_subtype_coe_apply hΩ.measurableSet]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt hL.measure_lt_top
  have hρq_int : Integrable (fun x : Ω ↦ ρ x ^ q) ref := by
    have hmeas : AEStronglyMeasurable (fun x : Ω ↦ ρ x ^ q) ref :=
      (hρ.pow_const q).aestronglyMeasurable
    have hS_int : IntegrableOn (fun x : Ω ↦ ρ x ^ q) S ref := by
      refine IntegrableOn.of_bound hS hmeas.restrict (u ^ q) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg x) q)]
      exact Real.rpow_le_rpow (hnonneg x) (hu (hval x)) hq0.le
    exact hS_int.integrable_of_forall_notMem_eq_zero fun x hx ↦ by
      rw [hoff x hx, Real.zero_rpow hq0.ne']
  have hdens_q_int : Integrable (fun x : Ω ↦ measureDensity z ref x ^ q) ref :=
    hρq_int.congr (hrn.mono fun x hx ↦ by dsimp only; rw [hx.symm])
  have hint_eq : ∫ x : Ω, measureDensity z ref x ^ q ∂ref = ∫ x : Ω, ρ x ^ q ∂ref :=
    integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hneg_eq : ∫ x : Ω, (negPow q (ρ x) : EReal).toReal ∂ref = -(∫ x : Ω, ρ x ^ q ∂ref) := by
    simp only [EReal.toReal_coe, negPow, integral_neg]
  change (if Integrable (fun x : Ω ↦ W (x : V)) (z.toFiniteMeasure : Measure Ω) ∧
      Integrable (fun x : Ω ↦ measureDensity z ref x ^ q) ref
    then ((∫ x : Ω, W (x : V) ∂(z.toFiniteMeasure : Measure Ω) -
            ∫ x : Ω, measureDensity z ref x ^ q ∂ref : ℝ) : EReal)
    else ⊤) = _
  rw [ite_eq_left ⟨hW_int, hdens_q_int⟩, hint_eq, hneg_eq]
  congr 1
  ring

/-! ## Part 4: Local Necessity with a `C²` Potential and Corollary 1.2 (`d ≥ 3`) -/

private theorem isGeodesic_extend_closed {Ω : Set V} (hΩ : IsClosed Ω) {γ : ℝ → HKMeasure Ω} :
    letI := hΩ.completeSpace_coe
    IsGeodesic γ → IsGeodesic (fun t ↦ (γ t).extend) := by
  let _ := hΩ.completeSpace_coe
  intro hγ
  apply IsGeodesic.of_dist_le
  intro s hs t ht
  rw [HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance,
    hkDistance_extend hΩ.measurableSet, hkDistance_extend hΩ.measurableSet,
    ← HKMeasure.dist_eq_hkDistance, ← HKMeasure.dist_eq_hkDistance]
  exact (hγ.dist_eq s hs t ht).le

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem measurable_of_zero_off_local {A : Set V} {f : V → ℝ}
    (hA : MeasurableSet A) (hf : Measurable (A.domRestrict f))
    (hoff : ∀ x ∉ A, f x = 0) : Measurable f := by
  apply measurable_of_restrict_of_restrict_compl hA hf
  have he : Aᶜ.domRestrict f = fun _ ↦ (0 : ℝ) := funext fun x ↦ hoff x x.property
  rw [he]
  exact measurable_const

private theorem nc_center_contradiction_with_potential (m : Measure V) [m.IsAddHaarMeasure]
    {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U)
    (xStar : V) {rStar : ℝ} (hrStar : 0 < rStar) (hrπ : 9 * rStar < 2 * Real.pi)
    (hK_U : closedBall xStar (2 * rStar) ⊆ U) (hUΩ : U ⊆ interior Ω)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U) {Λ₀ : ℝ}
    (hH : ConeHessianLowerBound (closedBall xStar (2 * rStar)) (fun y ↦ -W y) (-Λ₀))
    (M : V →L[ℝ] V) (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1 / 4)
    (α c lam : ℝ) (hc : 0 < c)
    (hdet : ∀ s ∈ sampleTimes, 0 < (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det)
    (hband : ∀ s ∈ sampleTimes, c * ((1 - s) * Real.exp (-2 * α) + s) ^ 2 /
      (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈ Ioi (0 : ℝ))
    {F : ℝ → ℝ} (hzero : F 0 = 0) (hcont : ContinuousOn F (Ioi 0))
    {Φ : HKMeasure Ω → EReal}
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (F u : EReal)) W Φ)
    (hneg : (1 / 2 : ℝ) * centerEnergyTerm F M α c 0 + (1 / 2 : ℝ) * F c -
      centerEnergyTerm F M α c (1 / 2) - (lam - Λ₀) / 8 * c * (Real.exp (-2 * α) - 1) ^ 2 < 0) :
    letI := hΩ.completeSpace_coe
    ¬ WeaklyGeodesicallyConvex Φ lam := by
  classical
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ref := m.comap (Subtype.val : Ω → V)
  let K := closedBall xStar (2 * rStar)
  have hinside : ball xStar (2 * rStar) ⊆ interior Ω :=
    ball_subset_closedBall.trans (hK_U.trans hUΩ)
  obtain ⟨r₀, R, hr₀, h₀R, _, chart, engine⟩ :=
    nc_engine_openBand m hΩ xStar rStar hrStar hrπ hinside M hsymm hM α c hc (Ioi 0)
      isOpen_Ioi Ioi_subset_Ici_self hdet hband
  let f (s : ℝ) (y : V) := F (densityRatio M α c s xStar y) * jacobian M α s xStar y
  let cost (y : V) := (scale M α (y - xStar) - 1) ^ 2 +
    scale M α (y - xStar) ^ 2 * ‖M (y - xStar)‖ ^ 2
  let G (y : V) := (1 / 2 : ℝ) * f 0 y + (1 / 2 : ℝ) * f 1 y -
    f (1 / 2) y - ((lam - Λ₀) / 8 * c) * cost y
  have hs₀ : (0 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hs₁ : (1 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hsₘ : (1 / 2 : ℝ) ∈ sampleTimes := by simp [sampleTimes]
  have hcost : Continuous cost := by
    have hscale := (contDiff_scale M α).continuous.comp
      (continuous_id.sub (continuous_const (y := xStar)))
    exact ((hscale.sub continuous_const).pow 2).add ((hscale.pow 2).mul
      ((M.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2))
  have hf (s : ℝ) (hs : s ∈ sampleTimes) : ContinuousAt (f s) xStar := by
    obtain ⟨hJ, hu⟩ := chart.positive_band s hs xStar (mem_ball_self (hr₀.trans h₀R))
    have hJcont := (continuous_jacobian M α (sampleTimes_mem_unit hs) xStar).continuousAt (x := xStar)
    have hucont : ContinuousAt (densityRatio M α c s xStar) xStar :=
      (continuousAt_const.mul ((continuous_growthSq M α s).comp
        (continuous_id.sub continuous_const)).continuousAt).div hJcont hJ.ne'
    exact ((hcont.continuousAt (isOpen_Ioi.mem_nhds hu)).comp hucont).mul hJcont
  have hfcenter (s : ℝ) (hs : s ∈ sampleTimes) : f s xStar = centerEnergyTerm F M α c s := by
    simp only [f, densityRatio, sub_self, growthSq_center,
      jacobian_center M α (sampleTimes_mem_unit hs) xStar, centerEnergyTerm]
  have hG : ContinuousAt G xStar :=
    (((continuousAt_const.mul (hf 0 hs₀)).add (continuousAt_const.mul (hf 1 hs₁))).sub
      (hf (1 / 2) hsₘ)).sub (continuousAt_const.mul hcost.continuousAt)
  have hGx : G xStar < 0 := by
    dsimp only [G]
    rw [hfcenter 0 hs₀, hfcenter 1 hs₁, hfcenter (1 / 2) hsₘ, centerEnergyTerm_one]
    simpa [cost] using hneg
  obtain ⟨r, hr, hsmall⟩ := exists_small_closedBall_integral_neg m hG hGx hr₀
  obtain ⟨houter, slices, graphs⟩ := engine r hr
  let o : Ω := ⟨xStar, interior_subset (hinside (mem_ball_self (by linarith)))⟩
  have hg := (graphs o 0 1 ∅ MeasurableSet.empty (by simp) (by simp)).1
  let Γ (s : ℝ) := graphMeasure m Ω M α c s xStar r
  have hΓ (s : ℝ) : graphWithReservoir m Ω M α c xStar r 0 1 s = Γ s := by
    simp [graphWithReservoir, Γ]
  have hdist : dist (Γ 0) (Γ 1) ^ 2 = c * ∫ y in closedBall xStar r, cost y ∂m := by
    rw [HKMeasure.dist_eq_hkDistance]
    simpa only [hΓ, NNReal.coe_one, one_mul, cost] using hg.2.2.1
  have hmid : ∀ γ : ℝ → HKMeasure Ω, IsGeodesicBetween γ (Γ 0) (Γ 1) →
      γ (1 / 2) = Γ (1 / 2) := by
    simpa only [hΓ] using hg.2.2.2.2.2
  let Φ_E : HKMeasure Ω → EReal := fun μ ↦
    ((∫ x : Ω, F (measureDensity μ ref x) ∂ref : ℝ) : EReal)
  have hΦ_E_agrees : CalibratedGraph.AgreesOnInteriorDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ_E := by
    intro z ρ L C hρ hnonneg _ _ _ _ _ _ hz
    dsimp only [Φ_E]
    simp only [EReal.toReal_coe]
    congr 1
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity ref hρ.ennreal_ofReal] with x hx
    change F ((z.toFiniteMeasure.toMeasure.rnDeriv ref x).toReal) = F (ρ x)
    rw [hz, hx, ENNReal.toReal_ofReal (hnonneg x)]
  have hslice_eval (s : ℝ) (hs : s ∈ sampleTimes) :
      IntegrableOn (f s) (closedBall xStar r) m ∧
        (∀ᵐ y ∂((Γ s).extend.toFiniteMeasure : Measure V), y ∈ K) ∧
        Integrable W ((Γ s).extend.toFiniteMeasure : Measure V) ∧
        Φ (Γ s) = (((∫ y in closedBall xStar r, f s y ∂m) +
          ∫ y : V, W y ∂((Γ s).extend.toFiniteMeasure : Measure V) : ℝ) : EReal) := by
    have hsl := slices s hs
    let ρ := sliceDensity M α c s xStar r
    let L := transport M α s xStar '' closedBall xStar r
    let C := ρ '' L
    have hLK : L ⊆ K := hsl.image_subset.trans (houter.trans ball_subset_closedBall)
    have hLU : L ⊆ U := hLK.trans hK_U
    have hLint : L ⊆ interior Ω := hLU.trans hUΩ
    have hρ_meas_V : Measurable ρ :=
      measurable_of_zero_off_local hsl.compact_image.measurableSet
        hsl.continuous_density.domRestrict.measurable hsl.density_off
    have hρ_meas : Measurable (fun x : Ω ↦ ρ (x : V)) := hρ_meas_V.comp measurable_subtype_coe
    have hcases : ∀ x : Ω, ρ (x : V) ∈ insert 0 C := fun x ↦ by
      by_cases hx : (x : V) ∈ L
      · exact mem_insert_of_mem _ (mem_image_of_mem ρ hx)
      · exact Or.inl (hsl.density_off _ hx)
    have hnonneg : ∀ x : Ω, 0 ≤ ρ (x : V) := fun x ↦
      (hcases x).elim (fun h ↦ h.ge) (fun h ↦ Ioi_subset_Ici_self (hsl.values_in_band h))
    have hΦ_eq := hagrees (Γ s) (fun x : Ω ↦ ρ (x : V)) L C hρ_meas hnonneg
      hsl.compact_image hLU hLint (fun x hx ↦ hsl.density_off _ hx)
      hsl.compact_values hsl.values_in_band hcases hsl.measure_eq
    have he := hsl.energy (fun u ↦ (F u : EReal)) Φ_E (by simp [hzero]) (by simp)
      (by simpa using hcont.domRestrict.measurable)
      (CalibratedGraph.locallyBoundedOn_of_continuousOn (by simpa using hcont)) hΦ_E_agrees
    have hF_pull : ∫ x : Ω, ((F (ρ (x : V)) : EReal).toReal) ∂ref =
        ∫ y in closedBall xStar r, f s y ∂m := by
      have h1 : Φ_E (Γ s) = ((∫ x : Ω, F (ρ (x : V)) ∂ref : ℝ) : EReal) := by
        simpa only [EReal.toReal_coe] using hΦ_E_agrees (Γ s) (fun x : Ω ↦ ρ (x : V)) L C
          hρ_meas hnonneg hsl.compact_image hLint (fun x hx ↦ hsl.density_off _ hx)
          hsl.compact_values hsl.values_in_band hcases hsl.measure_eq
      have h2 := h1.symm.trans he.2.2.2.2
      simp only [EReal.toReal_coe] at h2 ⊢
      exact EReal.coe_injective h2
    obtain ⟨hL_ae, hW_int_ext, _, hW_eq⟩ :=
      integrable_potential_on_compact_carrier m hΩ hU hW.continuousOn hsl.compact_image hLU
        (fun x hx ↦ hsl.density_off _ hx) hsl.measure_eq
    refine ⟨by simpa [f] using he.2.2.1, hL_ae.mono fun _ hy ↦ hLK hy, hW_int_ext, ?_⟩
    rw [hΦ_eq, hF_pull, ← hW_eq]
  obtain ⟨hi₀, hK₀, hW₀, he₀⟩ := hslice_eval 0 hs₀
  obtain ⟨hi₁, hK₁, hW₁, he₁⟩ := hslice_eval 1 hs₁
  obtain ⟨hiₘ, _, _, heₘ⟩ := hslice_eval (1 / 2) hsₘ
  have hiCost := hcost.continuousOn.integrableOn_compact (μ := m) (isCompact_closedBall xStar r)
  have hi := (hi₀.const_mul (1 / 2 : ℝ)).add (hi₁.const_mul (1 / 2 : ℝ))
  have hI := hsmall r ⟨hr.1, le_rfl⟩ (((hi.sub hiₘ).sub (hiCost.const_mul ((lam - Λ₀) / 8 * c))) :
    IntegrableOn G (closedBall xStar r) m)
  dsimp only [G] at hI
  rw [integral_sub (f := fun y ↦ 1 / 2 * f 0 y + 1 / 2 * f 1 y - f (1 / 2) y)
      (g := fun y ↦ (lam - Λ₀) / 8 * c * cost y) (hi.sub hiₘ) (hiCost.const_mul _),
    integral_sub (f := fun y ↦ 1 / 2 * f 0 y + 1 / 2 * f 1 y) (g := f (1 / 2)) hi hiₘ,
    integral_add (f := fun y ↦ 1 / 2 * f 0 y) (g := fun y ↦ 1 / 2 * f 1 y)
      (hi₀.const_mul _) (hi₁.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at hI
  intro hw
  have h₀ : Γ 0 ∈ dom Φ := mem_dom.mpr (he₀ ▸ EReal.coe_lt_top _)
  have h₁ : Γ 1 ∈ dom Φ := mem_dom.mpr (he₁ ▸ EReal.coe_lt_top _)
  obtain ⟨γ, hγ, hconv⟩ := hw (Γ 0) h₀ (Γ 1) h₁
  have hchord := hconv.endpointInequality (hγ.2.1 ▸ h₀) (hγ.2.2 ▸ h₁) (1 / 2)
    (by constructor <;> norm_num)
  rw [hmid γ hγ, hγ.2.1, hγ.2.2, he₀, he₁, heₘ, EReal.toReal_coe, EReal.toReal_coe,
    EReal.coe_le_coe_iff] at hchord
  let γ_ext : ℝ → HKMeasure V := fun t ↦ (γ t).extend
  have hγ_ext : IsGeodesic γ_ext := isGeodesic_extend_closed hΩ hγ.1
  have hγ0_ext : γ_ext 0 = (Γ 0).extend := by simp [γ_ext, hγ.2.1]
  have hγ1_ext : γ_ext 1 = (Γ 1).extend := by simp [γ_ext, hγ.2.2]
  have hγm_ext : γ_ext (1 / 2) = (Γ (1 / 2)).extend :=
    congrArg HKMeasure.extend (hmid γ hγ)
  have hdist_ext : dist (γ_ext 0) (γ_ext 1) = dist (Γ 0) (Γ 1) := by
    rw [hγ0_ext, hγ1_ext, HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance,
      hkDistance_extend hΩ.measurableSet]
  have hW_ineq := (potentialEnergy_endpointInequality_of_coneHessian (convex_closedBall xStar (2 * rStar)) hU hK_U
    hW.neg hH hγ_ext (hγ0_ext ▸ hK₀) (hγ1_ext ▸ hK₁) (hγ0_ext ▸ hW₀.neg) (hγ1_ext ▸ hW₁.neg)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).2
  rw [hdist_ext, hγm_ext, hγ0_ext, hγ1_ext, integral_neg, integral_neg, integral_neg] at hW_ineq
  rw [hdist] at hchord hW_ineq
  linarith

/-- `[on actual measures]` **General `d ≥ 1` local necessity with a locally `C²` potential.**
Let `Ω ⊆ V` be closed (possibly nonconvex or unbounded), `xStar ∈ U ⊆ interior Ω` open,
`W : V → ℝ` `C²` on `U`, and `F : ℝ → ℝ` finite, convex on `[0, ∞)`, with `F 0 = 0` (neither
`C²` nor continuity at `0` is assumed). If `Φ : HKMeasure Ω → EReal` agrees with
`∫ F(ρ) dm + ∫ W dμ` on interior densities supported inside `U` and is weakly geodesically
`λ`-convex on `(HKMeasure Ω, HK)`, then there exists `Λ₀ ≥ 0` (depending only on `W` near `xStar`)
such that `F` satisfies `LMSCondition (finrank ℝ V) (lam - Λ₀) F` and `ContinuousWithinAt F (Ici 0) 0`. -/
theorem hkchar_nec_with_potential (m : Measure V) [m.IsAddHaarMeasure] {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsOpen U) (hUΩ : U ⊆ interior Ω) {xStar : V} (hxStar : xStar ∈ U)
    (hd : 1 ≤ Module.finrank ℝ V) {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0)
    (Φ : HKMeasure Ω → EReal)
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (F u : EReal)) W Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    WeaklyGeodesicallyConvex Φ lam →
      ∃ Λ₀ : ℝ, 0 ≤ Λ₀ ∧
        LMSCondition (Module.finrank ℝ V) (lam - Λ₀) F ∧ ContinuousWithinAt F (Ici 0) 0 := by
  let _ := hΩ.completeSpace_coe
  intro hw
  have hF : ContinuousOn F (Ioi 0) :=
    (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi
  obtain ⟨R, hR, hBR⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxStar)
  let rStar : ℝ := min (R / 3) (Real.pi / 9)
  have hrStar : 0 < rStar := lt_min (by positivity) (by positivity)
  have hrπ : 9 * rStar < 2 * Real.pi := by
    have := min_le_right (R / 3) (Real.pi / 9)
    linarith [Real.pi_pos]
  have hK_U : closedBall xStar (2 * rStar) ⊆ U := by
    have h2 : 2 * rStar < R := by
      have := min_le_left (R / 3) (Real.pi / 9)
      linarith
    exact (closedBall_subset_ball h2).trans hBR
  obtain ⟨Λ₀, hΛ₀_nn, hH_raw⟩ := exists_coneHessian_neg_lower_bound_on_compact hU
    (isCompact_closedBall xStar (2 * rStar)) hK_U hW
  have hH : ConeHessianLowerBound (closedBall xStar (2 * rStar)) (fun y ↦ -W y) (-Λ₀) :=
    hH_raw
  have hN : ConvexOn ℝ positiveQuadrant (Nfun (Module.finrank ℝ V) (lam - Λ₀) F) := by
    apply convexOn_Nfun_of_local_midpoint (αmax := 1) one_pos hF
    apply midpoint_Nfun_of_center_defect
    intro c hc α β _ hβ a p J₀ Jₘ u₀ uₘ
    let M : V →L[ℝ] V := β • ContinuousLinearMap.id ℝ V
    obtain ⟨hsymm, hnorm, hdet, hterm₀, htermₘ⟩ := isotropic_center_data (V := V) F c α β hβ
    have hband (s : ℝ) (hs : s ∈ sampleTimes) :
        c * ((1 - s) * a + s) ^ 2 / (ContinuousLinearMap.id ℝ V - fraction M α s 0 • M).det ∈
          Ioi (0 : ℝ) := by
      have ht := sampleTimes_mem_unit hs
      have ha : 0 < a := exp_pos _
      have hsum : 0 < (1 - s) * a + s := by
        rcases lt_or_eq_of_le ht.1 with hs' | rfl
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) hs'
        · simpa using ha
      exact div_pos (mul_pos hc (sq_pos_of_pos hsum)) (hdet s hs)
    by_contra! hneg
    apply nc_center_contradiction_with_potential m hΩ hU xStar hrStar hrπ hK_U hUΩ hW hH
      M hsymm hnorm α c lam hc hdet hband hzero hF hagrees ?_ hw
    rw [hterm₀, htermₘ]
    simpa only [mul_assoc] using hneg
  exact ⟨Λ₀, hΛ₀_nn, ⟨hN, fun _ hγ ↦ antitone_Nfun_of_convex hd (lam - Λ₀) hconv hzero hγ⟩,
    continuousWithinAt_zero_of_Nfun_convex hd hconv hzero hN⟩

/-- `[on actual measures]` **Dimension `d ≥ 3` linear lower bound with a locally `C²` potential.**
Under the hypotheses of `hkchar_nec_with_potential` in dimension `3 ≤ finrank ℝ V`, weak geodesic
`λ`-convexity on `(HKMeasure Ω, HK)` forces `F(c) ≥ ((lam - Λ₀) / 2) * c` for all `c > 0`. -/
theorem dim_ge_three_potential_implies_linear_lower_bound (m : Measure V) [m.IsAddHaarMeasure]
    {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U) (hUΩ : U ⊆ interior Ω)
    {xStar : V} (hxStar : xStar ∈ U) (hd3 : 3 ≤ Module.finrank ℝ V)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0)
    (Φ : HKMeasure Ω → EReal)
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (F u : EReal)) W Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    WeaklyGeodesicallyConvex Φ lam →
      ∃ Λ₀ : ℝ, 0 ≤ Λ₀ ∧ ∀ c : ℝ, 0 < c → (lam - Λ₀) / 2 * c ≤ F c := by
  let _ := hΩ.completeSpace_coe
  intro hw
  obtain ⟨Λ₀, hΛ₀, hLMS, _⟩ := hkchar_nec_with_potential m hΩ hU hUΩ hxStar (by omega) hW
    hconv hzero Φ hagrees lam hw
  exact ⟨Λ₀, hΛ₀, fun c hc ↦ energy_ge_half_lam_ge_three hd3 hLMS.1 hc⟩

/-- `[on actual measures]` **Corollary 1.2 (Unbounded-below quotient form, `d ≥ 3`).**
Let `3 ≤ finrank ℝ V`, `Ω ⊆ V` closed, `xStar ∈ U ⊆ interior Ω` open, `W : V → ℝ` `C²` on `U`,
and `F : ℝ → ℝ` finite, convex on `[0, ∞)`, `F 0 = 0`, with `∀ B : ℝ, ∃ c > 0, F c / c < B`
(i.e. `E'(0^+) = -∞`). Then NO functional `Φ : HKMeasure Ω → EReal` agreeing with
`∫ F(ρ) dm + ∫ W dμ` on interior densities inside `U` is weakly geodesically `λ`-convex on
`(HKMeasure Ω, HK)` for any `λ ∈ ℝ`. -/
theorem dim_ge_three_potential_cannot_rescue_unbounded_slope (m : Measure V) [m.IsAddHaarMeasure]
    {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U) (hUΩ : U ⊆ interior Ω)
    {xStar : V} (hxStar : xStar ∈ U) (hd3 : 3 ≤ Module.finrank ℝ V)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0)
    (hunb : ∀ B : ℝ, ∃ c : ℝ, 0 < c ∧ F c / c < B)
    (Φ : HKMeasure Ω → EReal)
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (F u : EReal)) W Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    ¬ WeaklyGeodesicallyConvex Φ lam := by
  let _ := hΩ.completeSpace_coe
  intro hw
  obtain ⟨Λ₀, _, hlin⟩ := dim_ge_three_potential_implies_linear_lower_bound m hΩ hU hUΩ hxStar
    hd3 hW hconv hzero Φ hagrees lam hw
  obtain ⟨c, hc, hlt⟩ := hunb ((lam - Λ₀) / 2)
  have hge := hlin c hc
  rw [div_lt_iff₀ hc] at hlt
  linarith

/-- `[on actual measures]` **Corollary 1.2 (Canonical `slopeZero F = ⊥` form, `d ≥ 3`).** -/
theorem dim_ge_three_potential_cannot_rescue_slopeZero_bot (m : Measure V) [m.IsAddHaarMeasure]
    {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U) (hUΩ : U ⊆ interior Ω)
    {xStar : V} (hxStar : xStar ∈ U) (hd3 : 3 ≤ Module.finrank ℝ V)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {F : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici 0) F) (hzero : F 0 = 0)
    (hbot : slopeZero F = ⊥)
    (Φ : HKMeasure Ω → EReal)
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (F u : EReal)) W Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    ¬ WeaklyGeodesicallyConvex Φ lam := by
  let _ := hΩ.completeSpace_coe
  refine dim_ge_three_potential_cannot_rescue_unbounded_slope m hΩ hU hUΩ hxStar hd3 hW
    hconv hzero ?_ Φ hagrees lam
  intro B
  have hlt : slopeZero F < (B : EReal) := by rw [hbot]; exact EReal.bot_lt_coe B
  obtain ⟨⟨c, hc⟩, hclt⟩ := iInf_lt_iff.mp hlt
  exact ⟨c, hc, EReal.coe_lt_coe_iff.mp hclt⟩

/-- `[on actual measures]` **Corollary 1.2 specialized to negative powers `F(c) = -c^q` (`0 < q < 1`) in `d ≥ 3`.** -/
theorem dim_ge_three_negPower_potential_not_weaklyConvex (m : Measure V) [m.IsAddHaarMeasure]
    {Ω U : Set V} (hΩ : IsClosed Ω) (hU : IsOpen U) (hUΩ : U ⊆ interior Ω)
    {xStar : V} (hxStar : xStar ∈ U) (hd3 : 3 ≤ Module.finrank ℝ V)
    {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (Φ : HKMeasure Ω → EReal)
    (hagrees : AgreesOnLocalInteriorDensitiesWithPotential m Ω U (Ioi 0)
      (fun u ↦ (negPow q u : EReal)) W Φ) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    ¬ WeaklyGeodesicallyConvex Φ lam := by
  let _ := hΩ.completeSpace_coe
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  exact dim_ge_three_potential_cannot_rescue_unbounded_slope m hΩ hU hUΩ hxStar hd3 hW
    hE.convexOn hE.map_zero (negPow_quotient_unbounded_below hq1) Φ hagrees lam

/-- `[on actual measures]` **Direct whole-space `(HKMeasure V, HK)` impossibility for `confinedNegPowerEnergy` in `d ≥ 3`.**
For `3 ≤ finrank ℝ V`, Haar measure `m`, `0 < q < 1`, and ANY potential `W : V → ℝ` that is `C²` on
some nonempty open set `U ⊆ V`, the additively confined negative-power energy `∫ W dμ - ∫ ρ^q dm`
is NOT `WeaklyGeodesicallyConvex` on `(HKMeasure V, HK)` for any `λ ∈ ℝ`. Directly complements
`confinedNegPowerEnergy_stronglyGeodesicallyConvex` (`d ∈ {1, 2}`). -/
theorem dim_ge_three_confinedNegPower_not_weaklyConvex (m : Measure V) [m.IsAddHaarMeasure]
    {U : Set V} (hU : IsOpen U) {xStar : V} (hxStar : xStar ∈ U)
    (hd3 : 3 ≤ Module.finrank ℝ V) {W : V → ℝ} (hW : ContDiffOn ℝ 2 W U)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (lam : ℝ) :
    ¬ WeaklyGeodesicallyConvex (confinedNegPowerEnergy m q W) lam := by
  classical
  let U₀ : Set V := Set.univ
  have hU₀ : IsClosed U₀ := isClosed_univ
  let _ := sigmaFinite_subdomainReference hU₀.measurableSet m
  let _ := hU₀.completeSpace_coe
  let ref := m.comap (Subtype.val : U₀ → V)
  let ΦV := confinedNegPowerEnergy m q W
  let ΦU := confinedNegPowerEnergy ref q (fun y : U₀ ↦ W (y : V))
  have hEmb : MeasurableEmbedding (Subtype.val : U₀ → V) :=
    MeasurableEmbedding.subtype_coe hU₀.measurableSet
  have hΦ_eq (μ : HKMeasure U₀) : ΦV μ.extend = ΦU μ :=
    confinedNegPowerEnergy_extend m hU₀.measurableSet hq0 W μ
  intro hwV
  have hwU : WeaklyGeodesicallyConvex ΦU lam := by
    intro μ₀ h₀ μ₁ h₁
    have h₀' : μ₀.extend ∈ dom ΦV := by
      change ΦV μ₀.extend < ⊤
      rw [hΦ_eq μ₀]
      exact h₀
    have h₁' : μ₁.extend ∈ dom ΦV := by
      change ΦV μ₁.extend < ⊤
      rw [hΦ_eq μ₁]
      exact h₁
    obtain ⟨γV, hγV, hconvV⟩ := hwV μ₀.extend h₀' μ₁.extend h₁'
    let pull : HKMeasure V → HKMeasure U₀ := fun η ↦
      ⟨η.toFiniteMeasure.comap (Subtype.val : U₀ → V)⟩
    have hpull_ext : ∀ η : HKMeasure V, (pull η).extend = η := by
      intro η
      apply HKMeasure.equiv.injective
      apply FiniteMeasure.toMeasure_injective
      change ((η.toFiniteMeasure : Measure V).comap (Subtype.val : U₀ → V)).map Subtype.val =
        (η.toFiniteMeasure : Measure V)
      rw [map_comap_subtype_coe hU₀.measurableSet, show U₀ = Set.univ from rfl, Measure.restrict_univ]
    have hext_pull : ∀ μ : HKMeasure U₀, pull μ.extend = μ := by
      intro μ
      apply HKMeasure.equiv.injective
      apply FiniteMeasure.toMeasure_injective
      change ((μ.toFiniteMeasure : Measure U₀).map Subtype.val).comap Subtype.val =
        (μ.toFiniteMeasure : Measure U₀)
      exact hEmb.comap_map (μ.toFiniteMeasure : Measure U₀)
    let γU : ℝ → HKMeasure U₀ := fun t ↦ pull (γV t)
    have hdist_pull : ∀ η₁ η₂ : HKMeasure V, dist (pull η₁) (pull η₂) = dist η₁ η₂ := by
      intro η₁ η₂
      rw [HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance,
        ← hkDistance_extend hU₀.measurableSet, hpull_ext, hpull_ext]
    have hγU : IsGeodesicBetween γU μ₀ μ₁ := by
      refine ⟨IsGeodesic.of_dist_le fun s hs t ht ↦ ?_, ?_, ?_⟩
      · simp only [γU, hdist_pull]
        exact (hγV.1.dist_eq s hs t ht).le
      · simp only [γU, hγV.2.1, hext_pull]
      · simp only [γU, hγV.2.2, hext_pull]
    refine ⟨γU, hγU, ?_⟩
    intro s hs t ht hs_dom ht_dom θ hθ
    have hs' : γV s ∈ dom ΦV := by
      change ΦV (γV s) < ⊤
      rw [← hpull_ext (γV s), hΦ_eq]
      exact hs_dom
    have ht' : γV t ∈ dom ΦV := by
      change ΦV (γV t) < ⊤
      rw [← hpull_ext (γV t), hΦ_eq]
      exact ht_dom
    have h := hconvV s hs t ht hs' ht' θ hθ
    simp only [γU]
    rw [hdist_pull, ← hΦ_eq, ← hΦ_eq, ← hΦ_eq, hpull_ext, hpull_ext, hpull_ext]
    exact h
  have hagrees := agreesOnLocalInteriorDensitiesWithPotential_confinedNegPower m
    hU₀ hU hq0 hW.continuousOn
  exact dim_ge_three_negPower_potential_not_weaklyConvex m hU₀ hU
    (by simp [U₀]) hxStar hd3 hW hq0 hq1 ΦU hagrees lam hwU

end MeasureLevel

end EVIPaper.E6
