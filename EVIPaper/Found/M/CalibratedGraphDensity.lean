module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Subdomain
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! codex. Density and energy of the local weighted images in Proposition B.5(2).
The density is continuous on the compact image of the source and is zero elsewhere. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace EVIPaper.CalibratedGraph

variable {V : Type*} {K : Set V} {T : V → V} {g : V → ℝ}

/-- The source density ratio transported by the inverse on the image and extended by zero. -/
noncomputable def imageDensity (K : Set V) (T : V → V) (g : V → ℝ) (y : V) : ℝ :=
  open Classical in if h : y ∈ T '' K then g h.choose else 0

theorem imageDensity_apply (hinj : InjOn T K) {x : V} (hx : x ∈ K) :
    imageDensity K T g (T x) = g x := by
  classical
  let h : T x ∈ T '' K := mem_image_of_mem T hx
  rw [imageDensity, dite_eq_left h]
  exact congrArg g (hinj h.choose_spec.1 hx h.choose_spec.2)

theorem imageDensity_of_notMem {y : V} (hy : y ∉ T '' K) : imageDensity K T g y = 0 := by
  classical
  simp [imageDensity, hy]

theorem imageDensity_image (hinj : InjOn T K) : imageDensity K T g '' (T '' K) = g '' K := by
  ext b
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (imageDensity_apply hinj hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem T hx, imageDensity_apply hinj hx⟩

/-- No continuity across the boundary of the image is required. -/
theorem continuousOn_imageDensity [TopologicalSpace V] [T2Space V]
    (hK : IsCompact K) (hT : ContinuousOn T K)
    (hinj : InjOn T K) (hg : ContinuousOn g K) : ContinuousOn (imageDensity K T g) (T '' K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : K ≃ T '' K := Equiv.ofBijective (K.imageFactorization T)
    ⟨hinj.imageFactorization_injective, imageFactorization_surjective⟩
  have he : Continuous e := hT.domRestrict.subtype_mk _
  let H := he.homeoOfEquivCompactToT2
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine (hg.domRestrict.comp H.symm.continuous).congr ?_
  intro p
  obtain ⟨x, rfl⟩ := H.surjective p
  rw [Function.comp_apply, H.symm_apply_apply]
  exact (imageDensity_apply hinj x.property).symm

private theorem measurable_of_zero_off [MeasurableSpace V] {A : Set V} {f : V → ℝ}
    (hA : MeasurableSet A) (hf : Measurable (A.domRestrict f))
    (hoff : ∀ x ∉ A, f x = 0) : Measurable f := by
  apply measurable_of_restrict_of_restrict_compl hA hf
  have he : Aᶜ.domRestrict f = fun _ ↦ (0 : ℝ) := funext fun x ↦ hoff x x.property
  rw [he]
  exact measurable_const

theorem measurable_imageDensity [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
    (hK : IsCompact K) (hT : ContinuousOn T K)
    (hinj : InjOn T K) (hg : ContinuousOn g K) : Measurable (imageDensity K T g) :=
  measurable_of_zero_off (hK.image_of_continuousOn hT).measurableSet
    (continuousOn_imageDensity hK hT hinj hg).domRestrict.measurable fun _ ↦ imageDensity_of_notMem

/-- The graph pushforward of a real weight on the compact source, before restricting to Ω. -/
noncomputable def weightedImage [MeasurableSpace V] (m : Measure V) (K : Set V) (T : V → V)
    (w : V → ℝ) :
    Measure V := ((m.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w x))).map T

section Subtype

variable [MeasurableSpace V] (m : Measure V) {Ω : Set V} {w : V → ℝ}

/-- The same weighted pushforward as a finite measure on the prescribed physical domain. -/
noncomputable def weightedImageOn (Ω K : Set V) (T : V → V) (w : V → ℝ)
    (hw : IntegrableOn w K m) : HKMeasure Ω := by
  let : IsFiniteMeasure ((m.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w x))) :=
    isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral
  exact ⟨⟨(weightedImage m K T w).comap (Subtype.val : Ω → V),
    by unfold weightedImage; infer_instance⟩⟩

private theorem subtype_comap_withDensity (hΩ : MeasurableSet Ω) (f : V → ℝ≥0∞) :
    (m.withDensity f).comap (Subtype.val : Ω → V) =
      (m.comap (Subtype.val : Ω → V)).withDensity (fun x ↦ f x) := by
  ext S hS
  rw [comap_subtype_coe_apply hΩ, withDensity_apply _ (hΩ.subtype_image hS), withDensity_apply _ hS]
  exact (setLIntegral_subtype hΩ S f).symm

/-- Any measurable map on Ω agreeing with the ambient graph on K gives the same
intrinsic pushforward. Its values on the complement of K may be chosen freely. -/
theorem weightedImage_comap_eq_subtype_map (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hKΩ : K ⊆ Ω) (hT : AEMeasurable T (m.restrict K)) (F : Ω → Ω) (hF : Measurable F)
    (hTF : ∀ x : Ω, (x : V) ∈ K → (F x : V) = T x) :
    (weightedImage m K T w).comap (Subtype.val : Ω → V) =
      (((m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' K)).withDensity
        (fun x ↦ ENNReal.ofReal (w x))).map F := by
  let ν := (m.restrict K).withDensity (fun x ↦ ENNReal.ofReal (w x))
  let q := (Subtype.val : Ω → V)
  have hq := MeasurableEmbedding.subtype_coe hΩ
  have hKν : ∀ᵐ x ∂ν, x ∈ K := (ae_restrict_mem hK).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
  have hΩν : ∀ᵐ x ∂ν, x ∈ Ω := hKν.mono fun _ hx ↦ hKΩ hx
  have hν : (ν.comap q).map q = ν := by
    rw [map_comap_subtype_coe hΩ, Measure.restrict_eq_self_of_ae_mem hΩν]
  have hsub : ∀ᵐ x ∂ν.comap q, q x ∈ K := hq.ae_map_iff.mp (hν.symm ▸ hKν)
  have heq : T ∘ q =ᵐ[ν.comap q] q ∘ F := hsub.mono fun x hx ↦ (hTF x hx).symm
  have ht : AEMeasurable T ((ν.comap q).map q) := by
    rw [hν]
    exact hT.mono_ac (withDensity_absolutelyContinuous _ _)
  calc
    _ = ((ν.comap q).map (T ∘ q)).comap q := by
      rw [← ht.map_map_of_aemeasurable hq.measurable.aemeasurable, hν]
      rfl
    _ = ((ν.comap q).map (q ∘ F)).comap q := by rw [Measure.map_congr heq]
    _ = (ν.comap q).map F := by rw [← Measure.map_map hq.measurable hF, hq.comap_map]
    _ = _ := by
      dsimp only [ν, q]
      rw [subtype_comap_withDensity _ hΩ, hq.comap_restrict]

/-- The source constant can equivalently be taken as a multiplier of the reference
measure or included in the moving weight. This also applies to the small perturbed block. -/
theorem weightedImage_mul_comap_eq_subtype_map (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (hKΩ : K ⊆ Ω) (hT : AEMeasurable T (m.restrict K)) (F : Ω → Ω) (hF : Measurable F)
    (hTF : ∀ x : Ω, (x : V) ∈ K → (F x : V) = T x) {c : ℝ} (hc : 0 ≤ c) (w : V → ℝ) :
    (weightedImage m K T (fun x ↦ c * w x)).comap (Subtype.val : Ω → V) =
      ((ENNReal.ofReal c • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' K)).withDensity
        (fun x ↦ ENNReal.ofReal (w x))).map F := by
  rw [weightedImage_comap_eq_subtype_map m hΩ hK hKΩ hT F hF hTF, withDensity_smul_measure]
  congr 1
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc]
  rfl

end Subtype

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (m : Measure V) [m.IsAddHaarMeasure]
  {A : V → V →L[ℝ] V} {w : V → ℝ}

/-- Change of variables identifies the entire weighted measure, including on the boundary
of the compact image. Only the derivative and injectivity on the source enter. -/
theorem weightedImage_eq_withDensity (hK : IsCompact K)
    (hA : ∀ x ∈ K, HasFDerivWithinAt T (A x) K x) (hinj : InjOn T K)
    (hdet : ∀ x ∈ K, 0 < (A x).det) :
    weightedImage m K T w =
      m.withDensity (fun y ↦ ENNReal.ofReal (imageDensity K T (fun x ↦ w x / (A x).det) y)) := by
  classical
  let ρ := imageDensity K T (fun x ↦ w x / (A x).det)
  have hT : ContinuousOn T K := fun x hx ↦ (hA x hx).continuousWithinAt
  have hTm := hT.aemeasurable (μ := m) hK.measurableSet
  have hI := (hK.image_of_continuousOn hT).measurableSet
  ext1 S hS
  rw [weightedImage, Measure.map_apply_of_aemeasurable
    (hTm.mono_ac (withDensity_absolutelyContinuous _ _)) hS,
    withDensity_apply₀ _ (hTm.nullMeasurableSet_preimage hS), withDensity_apply _ hS]
  let G := S.indicator (fun y ↦ ENNReal.ofReal (ρ y))
  calc
    _ = ∫⁻ x in K, (T ⁻¹' S).indicator (fun x ↦ ENNReal.ofReal (w x)) x ∂m :=
      (lintegral_indicator₀ (hTm.nullMeasurableSet_preimage hS) _).symm
    _ = ∫⁻ y in T '' K, G y ∂m := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul m hK.measurableSet hA hinj]
      apply setLIntegral_congr_fun hK.measurableSet
      intro x hx
      by_cases h : T x ∈ S
      · simp only [G, ρ, mem_preimage, h, indicator_of_mem, imageDensity_apply hinj hx,
          abs_of_pos (hdet x hx), ← ENNReal.ofReal_mul (hdet x hx).le]
        congr 1
        field_simp [(hdet x hx).ne']
      · simp [G, h]
    _ = ∫⁻ y, G y ∂m := by
      rw [← lintegral_indicator hI]
      apply lintegral_congr
      intro y
      by_cases h : y ∈ T '' K
      · exact indicator_of_mem h G
      · rw [indicator_of_notMem h]
        by_cases hy : y ∈ S <;> simp [G, hy, ρ, imageDensity_of_notMem h]
    _ = _ := lintegral_indicator hS _

/-- Local boundedness of a real representative on the density band, in its relative topology. -/
def LocallyBoundedOn (e : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ c : I, ∃ U ∈ 𝓝 c, Bornology.IsBounded (I.domRestrict e '' U)

theorem locallyBoundedOn_of_continuousOn {e : ℝ → ℝ} {I : Set ℝ} (he : ContinuousOn e I) :
    LocallyBoundedOn e I := by
  intro c
  refine ⟨(I.domRestrict e) ⁻¹' Metric.ball (e c) 1,
    he.domRestrict.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one), ?_⟩
  exact Metric.isBounded_ball.subset (image_preimage_subset _ _)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem integrable_compact_density_energy {I : Set ℝ} {ρ : V → ℝ} {C : Set V}
    (hC : IsCompact C) (hc : ContinuousOn ρ C) (hi : MapsTo ρ C I) (hzero : ∀ x ∉ C, ρ x = 0)
    {e : ℝ → ℝ} (he₀ : e 0 = 0) (hm : Measurable (I.domRestrict e)) (hb : LocallyBoundedOn e I) :
    Integrable (fun x ↦ e (ρ x)) m := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let p (x : C) : I := ⟨ρ x, hi x.property⟩
  have hp : Continuous p := hc.domRestrict.subtype_mk _
  have hbound := Bornology.isBounded_image_of_isLocallyBounded_of_isCompact
    (isCompact_range hp) hb
  obtain ⟨b, hB⟩ := hbound.exists_norm_le
  have hoff (x : V) (hx : x ∉ C) : e (ρ x) = 0 := by rw [hzero x hx, he₀]
  have hmeas := measurable_of_zero_off (f := fun x ↦ e (ρ x)) hC.measurableSet
    (hm.comp hp.measurable) hoff
  have hInt : IntegrableOn (fun x ↦ e (ρ x)) C m := by
    apply IntegrableOn.of_bound hC.measure_lt_top hmeas.aestronglyMeasurable.restrict b
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    exact hB _ ⟨p ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have heq : C.indicator (fun x ↦ e (ρ x)) = fun x ↦ e (ρ x) := by
    ext x
    by_cases hx : x ∈ C <;> simp [hx, hoff]
  exact heq ▸ (integrable_indicator_iff hC.measurableSet).mpr hInt

/-- The finite energy formula on the image, including a locally bounded Borel integrand.
The real function outside the band and zero is an arbitrary extension of its real values. -/
theorem energy_pullback (hK : IsCompact K) (hA : ∀ x ∈ K, HasFDerivWithinAt T (A x) K x)
    (hinj : InjOn T K) (hdet : ∀ x ∈ K, 0 < (A x).det) {I : Set ℝ}
    (hg : ContinuousOn g K) (hgI : MapsTo g K I) {e : ℝ → ℝ} (he₀ : e 0 = 0)
    (hm : Measurable (I.domRestrict e)) (hb : LocallyBoundedOn e I) :
    let ρ := imageDensity K T g
    Integrable (fun y ↦ e (ρ y)) m ∧ IntegrableOn (fun x ↦ e (g x) * (A x).det) K m ∧
      (∫ y in T '' K, e (ρ y) ∂m) = ∫ x in K, e (g x) * (A x).det ∂m := by
  intro ρ
  have hT : ContinuousOn T K := fun x hx ↦ (hA x hx).continuousWithinAt
  have hI := hK.image_of_continuousOn hT
  have hρ := continuousOn_imageDensity hK hT hinj hg
  have hrange : MapsTo ρ (T '' K) I := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [ρ, imageDensity_apply hinj hx] using hgI hx
  have he := integrable_compact_density_energy m hI hρ hrange
    (fun _ ↦ imageDensity_of_notMem) he₀ hm hb
  have hchange (x : V) (hx : x ∈ K) :
      |(A x).det| • e (ρ (T x)) = e (g x) * (A x).det := by
    change |(A x).det| • e (imageDensity K T g (T x)) = _
    rw [imageDensity_apply hinj hx, abs_of_pos (hdet x hx), smul_eq_mul, mul_comm]
  refine ⟨he, ?_, ?_⟩
  · apply ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      m hK.measurableSet hA hinj _).mp he.integrableOn).congr
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hchange x hx
  · rw [integral_image_eq_integral_abs_det_fderiv_smul m hK.measurableSet hA hinj]
    apply setIntegral_congr_fun hK.measurableSet hchange

/-- The test measure on Ω has precisely the inverse-Jacobian density relative to
the restricted Haar measure. The inverse density formula holds everywhere on its image. -/
theorem weightedImageOn_density {Ω : Set V} {band : Set ℝ} (hΩ : MeasurableSet Ω)
    (hK : IsCompact K) (hA : ∀ x ∈ K, HasFDerivWithinAt T (A x) K x) (hinj : InjOn T K)
    (hdet : ∀ x ∈ K, 0 < (A x).det) (hw : IntegrableOn w K m)
    (hc : ContinuousOn (fun x ↦ w x / (A x).det) K)
    (hband : MapsTo (fun x ↦ w x / (A x).det) K band) :
    let ρ := imageDensity K T (fun x ↦ w x / (A x).det)
    let Γ := weightedImageOn m Ω K T w hw
    ContinuousOn ρ (T '' K) ∧ (∀ x ∈ K, ρ (T x) = w x / (A x).det) ∧
      (∀ y ∉ T '' K, ρ y = 0) ∧ IsCompact (ρ '' (T '' K)) ∧ ρ '' (T '' K) ⊆ band ∧
      Γ.toFiniteMeasure.toMeasure =
        (m.comap (Subtype.val : Ω → V)).withDensity (fun y ↦ ENNReal.ofReal (ρ y)) := by
  intro ρ Γ
  have hT : ContinuousOn T K := fun x hx ↦ (hA x hx).continuousWithinAt
  have hrange : ρ '' (T '' K) = (fun x ↦ w x / (A x).det) '' K := imageDensity_image hinj
  refine ⟨continuousOn_imageDensity hK hT hinj hc, fun _ ↦ imageDensity_apply hinj,
    fun _ ↦ imageDensity_of_notMem, hrange ▸ hK.image_of_continuousOn hc,
    hrange ▸ hband.image_subset, ?_⟩
  change (weightedImage m K T w).comap (Subtype.val : Ω → V) = _
  rw [weightedImage_eq_withDensity m hK hA hinj hdet]
  exact subtype_comap_withDensity m hΩ _

/-- Agreement with the density integral on the test class of Proposition B.5(2).
The compact set in the ambient interior carries the support. The compact set of real values,
together with zero, bounds the density. -/
def AgreesOnInteriorDensities (Ω : Set V) (band : Set ℝ) (E : ℝ → EReal)
    (Φ : HKMeasure Ω → EReal) : Prop :=
  let ref := m.comap (Subtype.val : Ω → V)
  ∀ (z : HKMeasure Ω) (ρ : Ω → ℝ) (L : Set V) (C : Set ℝ), Measurable ρ →
    (∀ x, 0 ≤ ρ x) → IsCompact L → L ⊆ interior Ω → (∀ x : Ω, (x : V) ∉ L → ρ x = 0) →
    IsCompact C → C ⊆ band → (∀ x, ρ x ∈ insert 0 C) →
    z.toFiniteMeasure.toMeasure = ref.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) →
    Φ z = ((∫ x, (E (ρ x)).toReal ∂ref : ℝ) : EReal)

/-- Proposition B.5(2) for the actual weighted graph measure on Ω. The input energy
may be infinite outside the band of positive densities. The real pullback is integrable. -/
theorem weightedImageOn_energy {Ω : Set V} (hΩ : MeasurableSet Ω) (hK : IsCompact K)
    (hA : ∀ x ∈ K, HasFDerivWithinAt T (A x) K x) (hinj : InjOn T K)
    (hdet : ∀ x ∈ K, 0 < (A x).det) (hw : IntegrableOn w K m)
    (hc : ContinuousOn (fun x ↦ w x / (A x).det) K) (hinside : T '' K ⊆ interior Ω)
    {band : Set ℝ} (hpos : band ⊆ Ici 0) (hband : MapsTo (fun x ↦ w x / (A x).det) K band)
    {E : ℝ → EReal} (hE₀ : E 0 = 0) (hfinite : ∀ u ∈ band, ((E u).toReal : EReal) = E u)
    (hBorel : Measurable (band.domRestrict (fun u ↦ (E u).toReal)))
    (hlocal : LocallyBoundedOn (fun u ↦ (E u).toReal) band) {Φ : HKMeasure Ω → EReal}
    (hagrees : AgreesOnInteriorDensities m Ω band E Φ) :
    let ρ := imageDensity K T (fun x ↦ w x / (A x).det)
    let Γ := weightedImageOn m Ω K T w hw
    let ref := m.comap (Subtype.val : Ω → V)
    (∀ x : Ω, ((E (ρ x)).toReal : EReal) = E (ρ x)) ∧
      Integrable (fun x : Ω ↦ (E (ρ x)).toReal) ref ∧
      IntegrableOn (fun x ↦ (E (w x / (A x).det)).toReal * (A x).det) K m ∧
      Φ Γ = ((∫ x in T '' K, (E (ρ x)).toReal ∂m : ℝ) : EReal) ∧
      Φ Γ = ((∫ x in K, (E (w x / (A x).det)).toReal * (A x).det ∂m : ℝ) : EReal) := by
  intro ρ Γ ref
  let e (u : ℝ) := (E u).toReal
  have he₀ : e 0 = 0 := by simp [e, hE₀]
  obtain ⟨_, _, hoff, hcompact, hvalues, hΓ⟩ :=
    weightedImageOn_density m hΩ hK hA hinj hdet hw hc hband
  obtain ⟨hInt, hIntK, henergy⟩ := energy_pullback m hK hA hinj hdet hc hband he₀ hBorel hlocal
  have hT : ContinuousOn T K := fun x hx ↦ (hA x hx).continuousWithinAt
  have hcases (x : Ω) : ρ x ∈ insert 0 (ρ '' (T '' K)) := by
    by_cases hx : (x : V) ∈ T '' K
    · exact mem_insert_of_mem _ (mem_image_of_mem ρ hx)
    · exact Or.inl (hoff x hx)
  have hEq := hagrees Γ (fun x ↦ ρ x) (T '' K) (ρ '' (T '' K))
    ((measurable_imageDensity hK hT hinj hc).comp measurable_subtype_coe)
    (fun x ↦ (hcases x).elim (fun h ↦ h.ge) (fun h ↦ hpos (hvalues h)))
    (hK.image_of_continuousOn hT) hinside (fun x ↦ hoff x) hcompact hvalues hcases hΓ
  have hzero (x : V) (hx : x ∉ T '' K) : e (ρ x) = 0 := by
    have hr : ρ x = 0 := hoff x hx
    rw [hr, he₀]
  have hsubint : (∫ x : Ω, e (ρ x) ∂ref) = ∫ y in T '' K, e (ρ y) ∂m := by
    rw [integral_subtype_comap hΩ (fun x ↦ e (ρ x))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hzero x fun hi ↦ hx (interior_subset (hinside hi))
  have htarget := hEq.trans (congrArg ((↑) : ℝ → EReal) hsubint)
  refine ⟨?_, (integrableOn_iff_comap_subtypeVal hΩ).mp hInt.integrableOn, hIntK, htarget,
    htarget.trans (congrArg ((↑) : ℝ → EReal) henergy)⟩
  intro x
  rcases hcases x with h | h
  · simp [h, hE₀]
  · exact hfinite _ (hvalues h)

end EVIPaper.CalibratedGraph
