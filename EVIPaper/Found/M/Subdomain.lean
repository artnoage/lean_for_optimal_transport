module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Subdomain
public import EVIPaper.Found.M.FinitePlans
public import EVIPaper.Found.M.PlanNormalization

/-! Author: codex. The cone pairs of a plan on a measurable subdomain and its extension by zero. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {s : Set X}

private theorem embedding_sum_right {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {j : B → C} (hj : MeasurableEmbedding j) : MeasurableEmbedding (Sum.map (id : A → A) j) := by
  refine ⟨Function.injective_id.sumMap hj.injective, measurable_id.sumMap hj.measurable, ?_⟩
  intro U hU
  have eq : Sum.map (id : A → A) j '' U =
      Sum.inl '' (Sum.inl ⁻¹' U) ∪ Sum.inr '' (j '' (Sum.inr ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨a | b, h, rfl⟩
      · exact Or.inl ⟨a, h, rfl⟩
      · exact Or.inr ⟨j b, ⟨b, h, rfl⟩, rfl⟩
    · rintro (⟨a, h, rfl⟩ | ⟨_, ⟨b, h, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl a, h, rfl⟩
      · exact ⟨Sum.inr b, h, rfl⟩
  rw [eq]
  exact (measurable_inl hU).inl_image.union (hj.measurableSet_image' (measurable_inr hU)).inr_image

theorem PhysicalCone.measurableEmbedding_subtypeInclusion (hs : MeasurableSet s) :
    MeasurableEmbedding (subtypeInclusion (s := s)) :=
  measurableEquiv.symm.measurableEmbedding.comp
    ((embedding_sum_right
      ((MeasurableEmbedding.subtype_coe hs).prodMap MeasurableEmbedding.id)).comp
        measurableEquiv.measurableEmbedding)

theorem ConePair.measurableEmbedding_subtypeInclusion (hs : MeasurableSet s) :
    MeasurableEmbedding (ConePair.subtypeInclusion (s := s)) :=
  (PhysicalCone.measurableEmbedding_subtypeInclusion hs).prodMap
    (PhysicalCone.measurableEmbedding_subtypeInclusion hs)

/-- The homogeneous marginal commutes with extending a cone measure to the ambient space. -/
theorem homogeneousMarginal_map_subtypeInclusion (hs : MeasurableSet s)
    (β : Measure (PhysicalCone s)) :
    homogeneousMarginal (β.map PhysicalCone.subtypeInclusion) =
      (homogeneousMarginal β).map Subtype.val := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf,
    (PhysicalCone.measurableEmbedding_subtypeInclusion hs).lintegral_map,
    lintegral_map hf measurable_subtype_coe,
    lintegral_homogeneousMarginal β (f := fun x : s ↦ f x.val) (hf.comp measurable_subtype_coe)]
  apply lintegral_congr
  rintro ⟨_ | _⟩ <;> rfl

theorem homogeneousMarginalAt_map_subtypeInclusion (hs : MeasurableSet s) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone s × PhysicalCone s)) :
    homogeneousMarginalAt i (α.map ConePair.subtypeInclusion) =
      (homogeneousMarginalAt i α).map Subtype.val := by
  have comm : ConePair.coord i ∘ ConePair.subtypeInclusion (s := s) =
      PhysicalCone.subtypeInclusion ∘ ConePair.coord i := by
    funext p
    by_cases h : i = 0 <;> simp [ConePair.coord, ConePair.subtypeInclusion, h]
  let m : Measure (PhysicalCone s × PhysicalCone s) := α
  change homogeneousMarginal ((m.map (ConePair.subtypeInclusion (s := s))).map (ConePair.coord i)) =
    (homogeneousMarginal (m.map (ConePair.coord i))).map (Subtype.val : s → X)
  rw [Measure.map_map (ConePair.measurable_coord i)
      (ConePair.measurableEmbedding_subtypeInclusion hs).measurable, comm,
    ← Measure.map_map (PhysicalCone.measurableEmbedding_subtypeInclusion hs).measurable
      (ConePair.measurable_coord i), homogeneousMarginal_map_subtypeInclusion hs]

/-- Extension preserves and reflects both feasibility constraints. -/
theorem admissiblePlan_extend_iff (hs : MeasurableSet s) (μ ν : HKMeasure s)
    (α : FiniteMeasure (PhysicalCone s × PhysicalCone s)) :
    AdmissiblePlan μ.extend ν.extend (α.map ConePair.subtypeInclusion) ↔ AdmissiblePlan μ ν α := by
  simp only [AdmissiblePlan, homogeneousMarginalAt_map_subtypeInclusion hs,
    HKMeasure.extend, FiniteMeasure.toMeasure_map,
    (MeasurableEmbedding.subtype_coe hs).map_injective.eq_iff]

private theorem ae_mem_cone_range (hs : MeasurableSet s) (β : Measure (PhysicalCone X))
    (hz : homogeneousMarginal β sᶜ = 0) :
    ∀ᵐ p ∂β, p ∈ range (PhysicalCone.subtypeInclusion (s := s)) := by
  classical
  let f : X → ℝ≥0∞ := sᶜ.indicator 1
  have hf : Measurable f := measurable_one.indicator hs.compl
  have hi : (∫⁻ p, liftTest f p ∂β) = 0 := by
    rw [← lintegral_homogeneousMarginal _ hf]
    exact (lintegral_indicator_one hs.compl).trans hz
  filter_upwards [(lintegral_eq_zero_iff (measurable_liftTest hf)).mp hi] with p hp
  rcases p with ⟨u | ⟨x,r⟩⟩
  · exact ⟨apex, rfl⟩
  · by_cases hx : x ∈ s
    · exact ⟨positive (⟨x, hx⟩, r), rfl⟩
    · have hr : 0 < ENNReal.ofReal ((r : ℝ) ^ 2) :=
        ENNReal.ofReal_pos.mpr (sq_pos_of_pos r.2)
      change ENNReal.ofReal ((r : ℝ) ^ 2) * f x = 0 at hp
      simp [f, hx, hr.ne'] at hp

/-- Both coordinates of every ambient feasible plan lie almost everywhere in the smaller cone.
Strict positivity of the radius away from the apex is essential here. -/
theorem AdmissiblePlan.ae_mem_range_subtypeInclusion (hs : MeasurableSet s) {μ ν : HKMeasure s}
    {β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hβ : AdmissiblePlan μ.extend ν.extend β) :
    ∀ᵐ p ∂(β : Measure _), p ∈ range (ConePair.subtypeInclusion (s := s)) := by
  have coord (i : Fin 2) (hz : homogeneousMarginalAt i β sᶜ = 0) :
      ∀ᵐ p ∂(β : Measure _), ConePair.coord i p ∈ range (PhysicalCone.subtypeInclusion (s := s)) :=
    (ae_map_iff (ConePair.measurable_coord i).aemeasurable
      (PhysicalCone.measurableEmbedding_subtypeInclusion hs).measurableSet_range).mp
        (ae_mem_cone_range hs _ hz)
  have zero (η : HKMeasure s) : (η.extend.toFiniteMeasure : Measure X) sᶜ = 0 :=
    (FiniteMeasure.null_iff_toMeasure_null _ _).mp
      (FiniteMeasureOps.extend_supported hs η.toFiniteMeasure)
  filter_upwards [coord 0 (hβ.1 ▸ zero μ), coord 1 (hβ.2 ▸ zero ν)] with p h₀ h₁
  rw [ConePair.subtypeInclusion, range_prodMap]
  exact ⟨h₀, h₁⟩

/-- Pulling an admissible ambient plan back and extending it again recovers the entire plan. -/
theorem AdmissiblePlan.map_comap_subtypeInclusion (hs : MeasurableSet s) {μ ν : HKMeasure s}
    {β : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hβ : AdmissiblePlan μ.extend ν.extend β) :
    (β.comap (ConePair.subtypeInclusion (s := s))).map ConePair.subtypeInclusion = β := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_comap,
    (ConePair.measurableEmbedding_subtypeInclusion hs).map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (hβ.ae_mem_range_subtypeInclusion hs)

theorem HKMeasure.range_extend (hs : MeasurableSet s) :
    range (HKMeasure.extend (s := s)) = {μ | (μ.toFiniteMeasure : Measure X) sᶜ = 0} := by
  ext μ
  constructor
  · rintro ⟨η, rfl⟩
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp
      (FiniteMeasureOps.extend_supported hs η.toFiniteMeasure)
  · intro h
    refine ⟨⟨μ.toFiniteMeasure.comap (Subtype.val : s → X)⟩, HKMeasure.equiv.injective ?_⟩
    change (μ.toFiniteMeasure.comap (Subtype.val : s → X)).map Subtype.val = μ.toFiniteMeasure
    rw [FiniteMeasureOps.extend_comap _ hs]
    exact FiniteMeasure.toMeasure_injective (Measure.restrict_eq_self_of_ae_mem h)

theorem SHKMeasure.range_extend (hs : MeasurableSet s) :
    range (SHKMeasure.extend (s := s)) = {ν | (ν.toProbabilityMeasure : Measure X) sᶜ = 0} := by
  ext ν
  constructor
  · rintro ⟨η, rfl⟩
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mp
      (FiniteMeasureOps.extend_supported hs η.toProbabilityMeasure.toFiniteMeasure)
  · intro h
    obtain ⟨η, he⟩ : ν.toHKMeasure ∈ range (HKMeasure.extend (s := s)) := by
      rw [HKMeasure.range_extend hs]
      exact h
    have hm : (η.toFiniteMeasure : Measure s) univ = 1 := by
      have hμ := congrArg (fun m : HKMeasure X ↦ (m.toFiniteMeasure : Measure X) univ) he
      simpa [HKMeasure.extend, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        SHKMeasure.toHKMeasure] using hμ
    refine ⟨⟨⟨(η.toFiniteMeasure : Measure s), ⟨hm⟩⟩⟩, SHKMeasure.equiv.injective ?_⟩
    apply Subtype.ext
    exact congrArg (fun m : HKMeasure X ↦ (m.toFiniteMeasure : Measure X)) he

/-- Narrow limits of finite measures carried by a closed set are still carried by that set. -/
theorem FiniteMeasureOps.isClosed_concentrated [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] (hs : IsClosed s) :
    IsClosed {μ : FiniteMeasure X | (μ : Measure X) sᶜ = 0} := by
  apply isClosed_iff_forall_filter.mpr
  intro μ l hl hS hμ
  let _ := hl
  have ht : Filter.Tendsto id l (nhds μ) := hμ
  have hmass : Filter.Tendsto (fun m : FiniteMeasure X ↦ (m : Measure X) univ) l
      (nhds ((μ : Measure X) univ)) := by
    simpa only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, FiniteMeasure.mass,
      Function.comp_def, id_eq] using (ENNReal.continuous_coe.tendsto μ.mass).comp ht.mass
  have heq : (fun m : FiniteMeasure X ↦ (m : Measure X) univ) =ᶠ[l] fun m ↦ (m : Measure X) s := by
    filter_upwards [Filter.le_principal_iff.mp hS] with m hm
    change (m : Measure X) sᶜ = 0 at hm
    simpa only [hm, add_zero] using
      (measure_add_measure_compl (μ := (m : Measure X)) hs.measurableSet).symm
  have hlim := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hs
  change l.limsup (fun m : FiniteMeasure X ↦ (m : Measure X) s) ≤ (μ : Measure X) s at hlim
  rw [(hmass.congr' heq).limsup_eq] at hlim
  exact (measure_compl hs.measurableSet (measure_ne_top _ _)).trans (tsub_eq_zero_of_le hlim)

end EVIPaper
