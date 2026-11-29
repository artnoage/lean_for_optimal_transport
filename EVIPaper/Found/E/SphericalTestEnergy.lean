module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.QuadraticTestSlice
public import EVIPaper.Found.R.SubdomainEnergy
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic

/-! codex. The normalized uniform reservoir and moving test slice in the
SHK-to-cone center-defect transfer. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace CalibratedGraph

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V]

/-- Agreement of a spherical functional on probabilities with compactly supported
densities whose positive values lie in a compact subset of the finite density band. -/
def AgreesOnInteriorProbabilityDensities (m : Measure V) (Ω : Set V) (band : Set ℝ)
    (E : ℝ → EReal) (Φ : SHKMeasure Ω → EReal) : Prop :=
  let ref := m.comap (Subtype.val : Ω → V)
  ∀ (ν : SHKMeasure Ω) (ρ : Ω → ℝ) (L : Set V) (C : Set ℝ), Measurable ρ →
    (∀ x, 0 ≤ ρ x) → IsCompact L → L ⊆ interior Ω → (∀ x : Ω, (x : V) ∉ L → ρ x = 0) →
    IsCompact C → C ⊆ band → (∀ u ∈ C, ((E u).toReal : EReal) = E u) →
    (∀ x, ρ x ∈ insert 0 C) →
    ν.toProbabilityMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    Φ ν = ((∫ x, (E (ρ x)).toReal ∂ref : ℝ) : EReal)

end CalibratedGraph

namespace CalibratedGraph

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]

/-- Agreement on finite measures restricts to probability measures. -/
theorem AgreesOnInteriorDensities.toProbability {m : Measure V} {Ω : Set V}
    {band : Set ℝ} {E : ℝ → EReal} {Φ : HKMeasure Ω → EReal}
    (h : AgreesOnInteriorDensities m Ω band E Φ) :
    AgreesOnInteriorProbabilityDensities m Ω band E (fun ν ↦ Φ ν.toHKMeasure) :=
  fun ν ρ L C hm hn hL hLΩ hz hC hCb _ hval hν ↦
    h ν.toHKMeasure ρ L C hm hn hL hLΩ hz hC hCb hval hν

end CalibratedGraph

namespace QuadraticTest

private theorem comap_preimage_eq {X : Type*} [MeasurableSpace X]
    (m : Measure X) {Ω U : Set X} (hΩ : MeasurableSet Ω)
    (hUΩ : U ⊆ Ω) : (m.comap (Subtype.val : Ω → X)) (Subtype.val ⁻¹' U) = m U := by
  rw [comap_subtype_coe_apply hΩ, image_preimage_eq_of_subset (by simpa using hUΩ)]

/-- A probability given by a constant multiple of a restriction gives its carrier
mass one. -/
theorem probability_apply_carrier_of_eq_smul_restrict {X : Type*} [MeasurableSpace X]
    (η : ProbabilityMeasure X) {ref : Measure X} {a : ℝ≥0∞} {W : Set X}
    (hη : η.toMeasure = a • ref.restrict W) : η W = 1 := by
  have heq : η.toMeasure W = η.toMeasure univ := by
    rw [hη, Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply_self,
      Measure.restrict_apply_univ]
  change (η.toMeasure W).toNNReal = 1
  rw [heq, measure_univ, ENNReal.toNNReal_one]

section Reservoir

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]

/-- The uniform probability of density `ρV` on the reservoir. Only the mass of
the reservoir itself needs to be finite. -/
noncomputable def uniformReservoir (m : Measure V) [IsFiniteMeasureOnCompacts m] {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsCompact U) (hUΩ : U ⊆ interior Ω)
    (ρV : ℝ) (hρV : 0 < ρV) (hvol : m.real U = 1 / ρV) : ProbabilityMeasure Ω := by
  refine ⟨ENNReal.ofReal ρV • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' U),
    ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    comap_subtype_coe_apply hΩ.measurableSet,
    image_preimage_eq_of_subset (by simpa using hUΩ.trans interior_subset)]
  calc
    ENNReal.ofReal ρV * m U = ENNReal.ofReal (ρV * m.real U) := by
      rw [ENNReal.ofReal_mul hρV.le, measureReal_def, ENNReal.ofReal_toReal hU.measure_lt_top.ne]
    _ = 1 := by rw [hvol]; simp [hρV.ne']

@[simp] theorem uniformReservoir_toMeasure (m : Measure V) [IsFiniteMeasureOnCompacts m]
    {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsCompact U) (hUΩ : U ⊆ interior Ω)
    (ρV : ℝ) (hρV : 0 < ρV) (hvol : m.real U = 1 / ρV) :
    (uniformReservoir m hΩ hU hUΩ ρV hρV hvol).toMeasure =
      ENNReal.ofReal ρV • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' U) := rfl

/-- The uniform reservoir assigns mass one to its physical carrier. -/
theorem uniformReservoir_apply_self (m : Measure V) [IsFiniteMeasureOnCompacts m] {Ω U : Set V}
    (hΩ : IsClosed Ω) (hU : IsCompact U) (hUΩ : U ⊆ interior Ω)
    (ρV : ℝ) (hρV : 0 < ρV) (hvol : m.real U = 1 / ρV) :
    uniformReservoir m hΩ hU hUΩ ρV hρV hvol (Subtype.val ⁻¹' U) = 1 :=
  probability_apply_carrier_of_eq_smul_restrict _ (uniformReservoir_toMeasure ..)

end Reservoir

private theorem normalized_withDensity {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ref : Measure X) (η : ProbabilityMeasure X) (μ : FiniteMeasure X) {a b : X → ℝ}
    (ha : Measurable a) (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (hη : η.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (a x)))
    (hμ : μ.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (b x))) :
    (η.toFiniteMeasure + μ).normalize.toMeasure =
      ref.withDensity (fun x ↦ ENNReal.ofReal ((a x + b x) / (1 + (μ.mass : ℝ)))) := by
  let p := η.toFiniteMeasure + μ
  have hm : p.mass = 1 + μ.mass := by
    change (η.toFiniteMeasure + μ) univ = _
    simp only [FiniteMeasure.coeFn_add, Pi.add_apply, ProbabilityMeasure.toFiniteMeasure_apply,
      ProbabilityMeasure.coeFn_univ, FiniteMeasure.mass]
  have hn : p ≠ 0 := (p.mass_nonzero_iff).mp (hm.trans_ne (by positivity))
  rw [p.toMeasure_normalize_eq_of_nonzero hn]
  change ((p.mass⁻¹ : ℝ≥0) : ℝ≥0∞) • (η.toMeasure + μ.toMeasure) = _
  rw [hη, hμ, ← withDensity_add_left ha.ennreal_ofReal,
    ← withDensity_smul' _ _ ENNReal.coe_ne_top]
  congr 1
  funext x
  change ((p.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (a x) + ENNReal.ofReal (b x)) = _
  rw [← ENNReal.ofReal_add (ha₀ x) (hb₀ x), div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    hm]
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one]

private theorem continuous_extension_zero {C : Set ℝ} (hC : IsCompact C) {f : ℝ → ℝ}
    (hf : ContinuousOn f C) : ∃ g : C(ℝ, ℝ), ∀ u ∈ insert 0 C, g u = f u := by
  have h : ContinuousOn f (insert 0 C) := by
    rw [← singleton_union]
    exact (continuousOn_singleton f 0).union_of_isClosed hf isClosed_singleton hC.isClosed
  let fC : C(↥(insert 0 C), ℝ) := ⟨_, h.domRestrict⟩
  obtain ⟨g, hg⟩ := fC.exists_restrict_eq (hC.insert 0).isClosed
  exact ⟨g, fun u hu ↦ DFunLike.congr_fun hg ⟨u, hu⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [BorelSpace V] in
/-- A moving slice gives zero mass to every measurable reservoir disjoint from
its transported carrier. -/
theorem SlicePropertiesOn.measure_disjoint_image {m : Measure V} {Ω U : Set V}
    {M : V →L[ℝ] V} {α c s : ℝ} {x : V} {r : ℝ} {band : Set ℝ} {Γ : HKMeasure Ω}
    (h : SlicePropertiesOn m Ω M α c s x r band Γ) (hU : MeasurableSet U)
    (hdisj : Disjoint (transport M α s x '' closedBall x r) U) :
    Γ.toFiniteMeasure (Subtype.val ⁻¹' U) = 0 := by
  apply (FiniteMeasure.null_iff_toMeasure_null _ _).mpr
  have hW : MeasurableSet ((Subtype.val : Ω → V) ⁻¹' U) := measurable_subtype_coe hU
  rw [h.measure_eq, withDensity_apply _ hW]
  calc
    _ = ∫⁻ _ in (Subtype.val : Ω → V) ⁻¹' U, (0 : ℝ≥0∞) ∂m.comap Subtype.val :=
      lintegral_congr_ae <| (ae_restrict_mem hW).mono fun y hy ↦ by
        rw [h.density_off y (disjoint_left.mp hdisj.symm hy), ENNReal.ofReal_zero]
    _ = 0 := by simp

private theorem measurable_sliceDensity_of_slice {m : Measure V} {Ω : Set V} {M : V →L[ℝ] V}
    {α c s : ℝ} {x : V} {r : ℝ} {Γ : HKMeasure Ω}
    (h : SlicePropertiesOn m Ω M α c s x r (Ioi 0) Γ) :
    Measurable (sliceDensity M α c s x r) := by
  let K := transport M α s x '' closedBall x r
  apply measurable_of_restrict_of_restrict_compl h.compact_image.measurableSet
    h.continuous_density.domRestrict.measurable
  have heq : Kᶜ.domRestrict (sliceDensity M α c s x r) = fun _ ↦ 0 :=
    funext fun y ↦ h.density_off y y.property
  rw [heq]
  exact measurable_const

variable [FiniteDimensional ℝ V]

private theorem continuous_slice_pullback (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) {M : V →L[ℝ] V} {α c s : ℝ} {x : V} {r : ℝ} {Γ : HKMeasure Ω}
    (h : SlicePropertiesOn m Ω M α c s x r (Ioi 0) Γ) (g : C(ℝ, ℝ)) (hg₀ : g 0 = 0) :
    let ref := m.comap (Subtype.val : Ω → V)
    Integrable (fun y : Ω ↦ g (sliceDensity M α c s x r y)) ref ∧
      (∫ y : Ω, g (sliceDensity M α c s x r y) ∂ref) =
        ∫ y in closedBall x r, g (densityRatio M α c s x y) * jacobian M α s x y ∂m := by
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ref := m.comap (Subtype.val : Ω → V)
  let H (z : HKMeasure Ω) := ((∫ y, g (measureDensity z ref y) ∂ref : ℝ) : EReal)
  have H_eq (z : HKMeasure Ω) (ρ : Ω → ℝ) (hρ : Measurable ρ) (hn : ∀ y, 0 ≤ ρ y)
      (hz : z.toFiniteMeasure.toMeasure = ref.withDensity (fun y ↦ ENNReal.ofReal (ρ y))) :
      H z = ((∫ y, g (ρ y) ∂ref : ℝ) : EReal) := by
    apply congrArg ((↑) : ℝ → EReal)
    apply integral_congr_ae
    filter_upwards [Measure.rnDeriv_withDensity ref hρ.ennreal_ofReal] with y hy
    change g ((z.toFiniteMeasure.toMeasure.rnDeriv ref y).toReal) = g (ρ y)
    rw [hz, hy, ENNReal.toReal_ofReal (hn y)]
  have hagree : CalibratedGraph.AgreesOnInteriorDensities m Ω (Ioi 0) (fun u ↦ (g u : EReal)) H :=
    fun z ρ _ _ hρ hn _ _ _ _ _ _ hz ↦ by simpa using H_eq z ρ hρ hn hz
  have hc : ContinuousOn (fun u ↦ ((g u : ℝ) : EReal).toReal) (Ioi 0) := by
    simpa using g.continuous.continuousOn (s := Ioi 0)
  have he := h.energy (fun u ↦ (g u : EReal)) H (by simp [hg₀]) (by simp)
    hc.domRestrict.measurable (CalibratedGraph.locallyBoundedOn_of_continuousOn hc) hagree
  have hn (y : Ω) : 0 ≤ sliceDensity M α c s x r y := by
    by_cases hy : (y : V) ∈ transport M α s x '' closedBall x r
    · exact (h.values_in_band (mem_image_of_mem _ hy)).le
    · exact (h.density_off y hy).ge
  have hphysical := H_eq Γ _ ((measurable_sliceDensity_of_slice h).comp measurable_subtype_coe)
    hn h.measure_eq
  exact ⟨by simpa using he.2.1,
    EReal.coe_injective (hphysical.symm.trans (by simpa using he.2.2.2.2))⟩

/-- The energy of the normalized sum of a uniform probability reservoir and an actual
moving slice. The reservoir value and the normalized moving values may lie in
different parts of the finite band. Continuity is needed only for the moving values. -/
theorem normalized_reservoir_energy (m : Measure V) [m.IsAddHaarMeasure] {Ω U : Set V}
    [Nonempty Ω] (hΩ : IsClosed Ω) {M : V →L[ℝ] V} {α c s : ℝ} {x : V} {r : ℝ}
    {Γ : HKMeasure Ω} (h : SlicePropertiesOn m Ω M α c s x r (Ioi 0) Γ)
    (hU : IsCompact U) (hUΩ : U ⊆ interior Ω)
    (hdisj : Disjoint U (transport M α s x '' closedBall x r))
    (ρV : ℝ) (hρV : 0 < ρV) (hvol : m.real U = 1 / ρV) (η : ProbabilityMeasure Ω)
    (hη : η.toMeasure =
      ENNReal.ofReal ρV • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' U))
    (E : ℝ → EReal) (Φ : SHKMeasure Ω → EReal) (h₀ : E 0 = 0) (band moving : Set ℝ)
    (hfinite : ∀ u ∈ band, ((E u).toReal : EReal) = E u)
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω band E Φ)
    (hmb : moving ⊆ band) (hc : ContinuousOn (fun u ↦ (E u).toReal) moving) :
    let D : ℝ := 1 + Γ.toFiniteMeasure.mass
    let q := sliceDensity M α c s x r
    let K := transport M α s x '' closedBall x r
    ρV / D ∈ band → MapsTo (fun u ↦ u / D) (q '' K) moving →
    Φ ⟨(η.toFiniteMeasure + Γ.toFiniteMeasure).normalize⟩ =
      (((E (ρV / D)).toReal / ρV +
        ∫ y in closedBall x r, (E (densityRatio M α c s x y / D)).toReal *
          jacobian M α s x y ∂m : ℝ) : EReal) := by
  classical
  intro D q K hVb hmove
  let ref := m.comap (Subtype.val : Ω → V)
  let e (u : ℝ) := (E u).toReal
  let C := q '' K
  let W := (Subtype.val : Ω → V) ⁻¹' U
  let a := W.indicator (fun _ : Ω ↦ ρV)
  let R (y : Ω) := (a y + q y) / D
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one Γ.toFiniteMeasure.mass.coe_nonneg
  have he₀ : e 0 = 0 := by simp [e, h₀]
  have hmW : MeasurableSet W := measurable_subtype_coe hU.measurableSet
  have hmA : Measurable a := measurable_const.indicator hmW
  have hnnA : ∀ y, 0 ≤ a y := indicator_nonneg (fun _ _ ↦ hρV.le)
  have hmQ : Measurable q := measurable_sliceDensity_of_slice h
  have hcase (y : V) : q y ∈ insert 0 C := by
    by_cases hy : y ∈ K
    · exact Or.inr (mem_image_of_mem q hy)
    · exact Or.inl (h.density_off y hy)
  have hnQ (y : V) : 0 ≤ q y :=
    (hcase y).elim (fun hq ↦ hq.ge) (fun hq ↦ (h.values_in_band hq).le)
  have hqW (y : Ω) (hy : y ∈ W) : q y = 0 :=
    h.density_off y (disjoint_left.mp hdisj hy)
  have hcC : ContinuousOn (fun u ↦ e (u / D)) C :=
    hc.comp (continuous_id.div_const D).continuousOn hmove
  obtain ⟨g, hg⟩ := continuous_extension_zero h.compact_values hcC
  have hg₀ : g 0 = 0 := by rw [hg 0 (mem_insert _ _), zero_div, he₀]
  have hgq (y : V) : g (q y) = e (q y / D) := hg _ (hcase y)
  have hgsrc (y : V) (hy : y ∈ closedBall x r) :
      g (densityRatio M α c s x y) = e (densityRatio M α c s x y / D) := by
    rw [← h.density_on y hy]
    exact hgq _
  have hηd : η.toMeasure = ref.withDensity (fun y ↦ ENNReal.ofReal (a y)) := by
    have ha : (fun y ↦ ENNReal.ofReal (a y)) = W.indicator (fun _ ↦ ENNReal.ofReal ρV) := by
      ext y
      by_cases hy : y ∈ W <;> simp [a, hy]
    rw [ha, withDensity_indicator hmW, withDensity_const]
    exact hη
  have hν := normalized_withDensity ref η Γ.toFiniteMeasure hmA hnnA (fun y : Ω ↦ hnQ y)
    hηd h.measure_eq
  let C' := insert (ρV / D) ((fun u ↦ u / D) '' C)
  have hC' : IsCompact C' :=
    (h.compact_values.image (continuous_id.div_const D)).insert _
  have hb : C' ⊆ band := by
    rintro u (rfl | ⟨v, hv, rfl⟩)
    · exact hVb
    · exact hmb (hmove hv)
  have hrange (y : Ω) : R y ∈ insert 0 C' := by
    by_cases hy : y ∈ W
    · exact Or.inr <| Or.inl <| by simp [R, a, hy, hqW y hy]
    · rcases hcase y with hz | hmem
      · exact Or.inl <| by simp [R, a, hy, hz]
      · exact Or.inr <| Or.inr <| ⟨q y, hmem, by simp [R, a, hy]⟩
  have henergy := hagrees ⟨(η.toFiniteMeasure + Γ.toFiniteMeasure).normalize⟩ R (U ∪ K) C'
    ((hmA.add (hmQ.comp measurable_subtype_coe)).div_const D)
    (fun y ↦ div_nonneg (add_nonneg (hnnA y) (hnQ y)) hD.le) (hU.union h.compact_image)
    (union_subset hUΩ (h.image_subset.trans h.interior_subset_domain))
    (fun y hy ↦ by
      have hW : y ∉ W := fun hyW ↦ hy (Or.inl hyW)
      have hK : (y : V) ∉ K := fun hyK ↦ hy (Or.inr hyK)
      simp [R, a, hW, h.density_off y hK, q])
    hC' hb (fun u hu ↦ hfinite u (hb hu)) hrange hν
  have hsplit (y : Ω) :
      e (R y) = W.indicator (fun _ : Ω ↦ e (ρV / D)) y + g (q y) := by
    by_cases hy : y ∈ W
    · simp [R, a, hy, hqW y hy, hg₀]
    · simp [R, a, hy, hgq]
  have hmass : ref W = m U := comap_preimage_eq m hΩ.measurableSet (hUΩ.trans interior_subset)
  have hI : Integrable (W.indicator (fun _ : Ω ↦ e (ρV / D))) ref :=
    (integrable_indicator_iff hmW).mpr (integrableOn_const (hmass ▸ hU.measure_lt_top.ne))
  have hreal : ref.real W = 1 / ρV := (congrArg ENNReal.toReal hmass).trans hvol
  obtain ⟨hIg, hpull⟩ := continuous_slice_pullback m hΩ h g hg₀
  refine henergy.trans (congrArg ((↑) : ℝ → EReal) ?_)
  change (∫ y, e (R y) ∂ref) = _
  simp_rw [hsplit]
  rw [integral_add hI hIg, integral_indicator_const _ hmW, smul_eq_mul, hreal, hpull]
  have heq := setIntegral_congr_fun (μ := m) measurableSet_closedBall
    (fun y hy ↦ congrArg (· * jacobian M α s x y) (hgsrc y hy))
  rw [heq]
  dsimp only [e]
  ring

/-- Specialization of the normalized test to a real density continuous at positive
arguments. The positive moving and reservoir ranges automatically stay in its band. -/
theorem normalized_reservoir_energy_real (m : Measure V) [m.IsAddHaarMeasure] {Ω U : Set V}
    [Nonempty Ω] (hΩ : IsClosed Ω) {M : V →L[ℝ] V} {α c s : ℝ} {x : V} {r : ℝ}
    {Γ : HKMeasure Ω} (h : SlicePropertiesOn m Ω M α c s x r (Ioi 0) Γ)
    (hU : IsCompact U) (hUΩ : U ⊆ interior Ω)
    (hdisj : Disjoint U (transport M α s x '' closedBall x r))
    (ρV : ℝ) (hρV : 0 < ρV) (hvol : m.real U = 1 / ρV) (η : ProbabilityMeasure Ω)
    (hη : η.toMeasure =
      ENNReal.ofReal ρV • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' U))
    (F : ℝ → ℝ) (Φ : SHKMeasure Ω → EReal) (h₀ : F 0 = 0) (hc : ContinuousOn F (Ioi 0))
    (hagrees : CalibratedGraph.AgreesOnInteriorProbabilityDensities m Ω (Ioi 0)
      (fun u ↦ (F u : EReal)) Φ) :
    let D : ℝ := 1 + Γ.toFiniteMeasure.mass
    Φ ⟨(η.toFiniteMeasure + Γ.toFiniteMeasure).normalize⟩ =
      ((F (ρV / D) / ρV + ∫ y in closedBall x r, F (densityRatio M α c s x y / D) *
        jacobian M α s x y ∂m : ℝ) : EReal) := by
  have hD : 0 < 1 + (Γ.toFiniteMeasure.mass : ℝ) := by positivity
  simpa only [EReal.toReal_coe] using normalized_reservoir_energy m hΩ h hU hUΩ hdisj
    ρV hρV hvol η hη (fun u ↦ (F u : EReal)) Φ (by simp [h₀]) (Ioi 0) (Ioi 0)
    (by simp) hagrees subset_rfl (by simpa only [EReal.toReal_coe] using hc)
    (div_pos hρV hD) (fun _ hu ↦ div_pos (h.values_in_band hu) hD)

end QuadraticTest
end EVIPaper
