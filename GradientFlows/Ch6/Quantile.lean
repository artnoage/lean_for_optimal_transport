module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch6.Kantorovich
public import Mathlib.Probability.CDF

/-! # The common quantile coupling on the real line

AGS, second edition, pp. 134–135, Theorem 6.0.2. The distribution function in the book
uses the open half-line. Its generalized inverse below uses the printed supremum on `(0,1)`.
Values at the endpoints may be assigned arbitrarily, since these levels have zero Lebesgue mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal Topology

namespace GradientFlows

/-- The left-continuous distribution function used in AGS Theorem 6.0.2. -/
noncomputable def leftCDF (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (μ : Measure ℝ).real (Iio x)

theorem monotone_leftCDF (μ : ProbabilityMeasure ℝ) : Monotone (leftCDF μ) :=
  fun _ _ h ↦ measureReal_mono (Iio_subset_Iio h)

private theorem leftCDF_le_cdf (μ : ProbabilityMeasure ℝ) (b : ℝ) :
    leftCDF μ b ≤ cdf (μ : Measure ℝ) b := by
  rw [cdf_eq_real]
  exact measureReal_mono Iio_subset_Iic_self

private theorem cdf_le_leftCDF (μ : ProbabilityMeasure ℝ) {a b : ℝ} (h : a < b) :
    cdf (μ : Measure ℝ) a ≤ leftCDF μ b := by
  rw [cdf_eq_real]
  exact measureReal_mono (Iic_subset_Iio.2 h)

private theorem nonempty_quantile_sublevel (μ : ProbabilityMeasure ℝ) {s : ℝ} (hs : 0 < s) :
    {x | leftCDF μ x ≤ s}.Nonempty := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atBot (μ : Measure ℝ)).eventually_lt_const hs).exists
  exact ⟨x, (leftCDF_le_cdf μ x).trans hx.le⟩

private theorem bddAbove_quantile_sublevel (μ : ProbabilityMeasure ℝ) {s : ℝ} (hs : s < 1) :
    BddAbove {x | leftCDF μ x ≤ s} := by
  obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop (μ : Measure ℝ)).eventually_const_lt hs).exists
  exact ⟨x, fun z hz ↦ le_of_not_gt (fun h ↦ (hx.trans_le (cdf_le_leftCDF μ h)).not_ge hz)⟩

/-- The generalized inverse of the left distribution function, with zero at exterior levels. -/
noncomputable def quantile (μ : ProbabilityMeasure ℝ) (s : ℝ) : ℝ :=
  if s ∈ Ioo (0 : ℝ) 1 then sSup {x | leftCDF μ x ≤ s} else 0

theorem monotoneOn_quantile (μ : ProbabilityMeasure ℝ) : MonotoneOn (quantile μ) (Ioo 0 1) := by
  intro s hs t ht hst
  simp only [quantile, ite_eq_left hs, ite_eq_left ht]
  exact csSup_le_csSup (bddAbove_quantile_sublevel μ ht.2) (nonempty_quantile_sublevel μ hs.1)
    fun _ hx ↦ hx.trans hst

theorem measurable_quantile (μ : ProbabilityMeasure ℝ) : Measurable (quantile μ) := by
  apply measurable_of_restrict_of_restrict_compl measurableSet_Ioo
  · exact (monotoneOn_iff_monotone.1 (monotoneOn_quantile μ)).measurable
  · have h : (Ioo (0 : ℝ) 1)ᶜ.domRestrict (quantile μ) = fun _ ↦ 0 := by
      funext s
      exact ite_eq_right s.property
    rw [h]
    exact measurable_const

theorem quantile_le_of_lt_cdf (μ : ProbabilityMeasure ℝ) {s b : ℝ} (hs : s ∈ Ioo 0 1)
    (hb : s < cdf (μ : Measure ℝ) b) : quantile μ s ≤ b := by
  rw [quantile, ite_eq_left hs]
  apply csSup_le (nonempty_quantile_sublevel μ hs.1)
  exact fun z hz ↦ le_of_not_gt (fun h ↦ (hb.trans_le (cdf_le_leftCDF μ h)).not_ge hz)

theorem lt_quantile_of_cdf_lt (μ : ProbabilityMeasure ℝ) {s b : ℝ} (hs : s ∈ Ioo 0 1)
    (hb : cdf (μ : Measure ℝ) b < s) : b < quantile μ s := by
  have hr : ContinuousWithinAt (cdf (μ : Measure ℝ)) (Ioi b) b :=
    ((cdf (μ : Measure ℝ)).right_continuous b).mono Ioi_subset_Ici_self
  have hright : ∀ᶠ y in 𝓝[>] b, b < y := self_mem_nhdsWithin
  obtain ⟨y, hyb, hys⟩ := (hright.and (hr.tendsto.eventually_lt_const hb)).exists
  rw [quantile, ite_eq_left hs]
  exact hyb.trans_le (le_csSup (bddAbove_quantile_sublevel μ hs.2)
    ((leftCDF_le_cdf μ y).trans hys.le))

/-- Lebesgue probability on the open unit interval, viewed as a law on the whole line. -/
noncomputable def quantileLevels : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Ioo 0 1), ⟨by simp⟩⟩

theorem ae_mem_quantileLevels : ∀ᵐ s ∂(quantileLevels : Measure ℝ), s ∈ Ioo 0 1 :=
  ae_restrict_mem measurableSet_Ioo

/-- For each half-line the two events differ, at most, at the single CDF level. -/
theorem quantile_preimage_Iic_ae (μ : ProbabilityMeasure ℝ) (b : ℝ) :
    (quantile μ ⁻¹' Iic b) =ᵐ[(quantileLevels : Measure ℝ)] Iic (cdf (μ : Measure ℝ) b) := by
  have he : ∀ᵐ s ∂(quantileLevels : Measure ℝ), s ≠ cdf (μ : Measure ℝ) b :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [ae_mem_quantileLevels, he] with s hs hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact propext ⟨fun _ ↦ h.le, fun _ ↦ quantile_le_of_lt_cdf μ hs h⟩
  · exact propext ⟨fun hle ↦ ((lt_quantile_of_cdf_lt μ hs h).not_ge hle).elim,
      fun hle ↦ (h.not_ge hle).elim⟩

theorem quantileLevels_Iic {s : ℝ} (hs₁ : s ≤ 1) :
    (quantileLevels : Measure ℝ) (Iic s) = ENNReal.ofReal s := by
  change volume.restrict (Ioo (0 : ℝ) 1) (Iic s) = _
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_apply measurableSet_Iic]
  have he : Iic s ∩ Ioc 0 1 = Ioc 0 s := by
    ext t
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hs₁⟩⟩
  simp [he]

/-- The generalized inverse transports uniform levels to the specified law, including its atoms. -/
theorem map_quantile (μ : ProbabilityMeasure ℝ) :
    (quantileLevels : Measure ℝ).map (quantile μ) = μ := by
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    measure_congr (quantile_preimage_Iic_ae μ b),
    quantileLevels_Iic (cdf_le_one _ _), ofReal_cdf]

/-- The common-quantile joint law. -/
noncomputable def quantilePlan (μ ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  quantileLevels.map (fun s ↦ (quantile μ s, quantile ν s))

theorem quantilePlan_mem_transportPlans (μ ν : ProbabilityMeasure ℝ) :
    quantilePlan μ ν ∈ transportPlans μ ν := by
  have hμ := (measurable_quantile μ).aemeasurable (μ := (quantileLevels : Measure ℝ))
  have hν := (measurable_quantile ν).aemeasurable (μ := (quantileLevels : Measure ℝ))
  exact ⟨(Measure.fst_map_prodMk₀ hμ hν).trans (map_quantile μ),
    (Measure.snd_map_prodMk₀ hμ hν).trans (map_quantile ν)⟩

/-- The value of the joint distribution function is the smaller of the marginal values. -/
theorem quantilePlan_Iic_prod_Iic (μ ν : ProbabilityMeasure ℝ) (a b : ℝ) :
    (quantilePlan μ ν : Measure (ℝ × ℝ)) (Iic a ×ˢ Iic b) =
      min ((μ : Measure ℝ) (Iic a)) ((ν : Measure ℝ) (Iic b)) := by
  have hm := (measurable_quantile μ).prodMk (measurable_quantile ν)
  change (quantileLevels : Measure ℝ).map _ _ = _
  rw [Measure.map_apply hm (measurableSet_Iic.prod measurableSet_Iic)]
  have h : ((fun s ↦ (quantile μ s, quantile ν s)) ⁻¹' (Iic a ×ˢ Iic b))
      =ᵐ[(quantileLevels : Measure ℝ)]
        Iic (min (cdf (μ : Measure ℝ) a) (cdf (ν : Measure ℝ) b)) := by
    filter_upwards [quantile_preimage_Iic_ae μ a, quantile_preimage_Iic_ae ν b] with s h₁ h₂
    change (s ∈ quantile μ ⁻¹' Iic a ∧ s ∈ quantile ν ⁻¹' Iic b) =
      (s ≤ min (cdf (μ : Measure ℝ) a) (cdf (ν : Measure ℝ) b))
    rw [le_min_iff, h₁, h₂]
    rfl
  rw [measure_congr h, quantileLevels_Iic ((min_le_left _ _).trans (cdf_le_one _ _)),
    ← ofReal_cdf, ← ofReal_cdf]
  exact ENNReal.ofReal_min _ _

theorem leftCDF_eq_cdf_of_noAtoms (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)]
    (b : ℝ) : leftCDF μ b = cdf (μ : Measure ℝ) b := by
  rw [leftCDF, cdf_eq_real, measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

theorem continuous_cdf_of_noAtoms (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    Continuous (cdf (μ : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h := (cdf (μ : Measure ℝ)).measure_singleton b
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) h

/-- A continuous distribution attains exactly the chosen interior level at its quantile. -/
theorem leftCDF_quantile_of_noAtoms (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)]
    {s : ℝ} (hs : s ∈ Ioo 0 1) : leftCDF μ (quantile μ s) = s := by
  rw [leftCDF_eq_cdf_of_noAtoms]
  apply le_antisymm
  · by_contra! h
    have hleft : ∀ᶠ z in 𝓝[<] (quantile μ s), z < quantile μ s := self_mem_nhdsWithin
    have hc : ContinuousWithinAt (cdf (μ : Measure ℝ)) (Iio (quantile μ s)) (quantile μ s) :=
      (continuous_cdf_of_noAtoms μ).continuousAt.continuousWithinAt
    obtain ⟨z, hz, hz'⟩ := (hleft.and (hc.tendsto.eventually_const_lt h)).exists
    exact hz.not_ge (quantile_le_of_lt_cdf μ hs hz')
  · exact le_of_not_gt fun h ↦ (lt_quantile_of_cdf_lt μ hs h).false

/-- The level of a draw from an atomless law is uniform. -/
theorem map_leftCDF_of_noAtoms (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    (μ : Measure ℝ).map (leftCDF μ) = quantileLevels := by
  conv_lhs => rw [← map_quantile μ]
  rw [Measure.map_map (monotone_leftCDF μ).measurable (measurable_quantile μ)]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact ae_mem_quantileLevels.mono fun _ hs ↦ leftCDF_quantile_of_noAtoms μ hs

/-- In the other direction, the quantile of the distribution level recovers almost every
point of the atomless source. This includes distributions with gaps in their support. -/
theorem quantile_leftCDF_ae (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    quantile μ ∘ leftCDF μ =ᵐ[(μ : Measure ℝ)] id := by
  have hm := (measurable_quantile μ).comp (monotone_leftCDF μ).measurable
  have he := (ae_map_iff (measurable_quantile μ).aemeasurable
    (measurableSet_eq_fun hm measurable_id) (μ := (quantileLevels : Measure ℝ))).2
    (ae_mem_quantileLevels.mono fun _ hs ↦ congrArg (quantile μ) (leftCDF_quantile_of_noAtoms μ hs))
  rwa [map_quantile] at he

/-- The canonical map pushes the atomless source onto the target. -/
theorem map_quantile_leftCDF (μ ν : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    (μ : Measure ℝ).map (quantile ν ∘ leftCDF μ) = ν := by
  rw [← Measure.map_map (measurable_quantile ν) (monotone_leftCDF μ).measurable,
    map_leftCDF_of_noAtoms, map_quantile]

/-- With an atomless first marginal the common quantile coupling is induced by the
map `Qν ∘ Fμ`. -/
theorem graphPlan_quantile_leftCDF (μ ν : ProbabilityMeasure ℝ)
    [NullSingletonClass (μ : Measure ℝ)] :
    graphPlan μ (quantile ν ∘ leftCDF μ) = quantilePlan μ ν := by
  apply ProbabilityMeasure.toMeasure_injective
  let g (x : ℝ) := (x, quantile ν (leftCDF μ x))
  have hg : Measurable g := measurable_id.prodMk
    ((measurable_quantile ν).comp (monotone_leftCDF μ).measurable)
  change (μ : Measure ℝ).map g = (quantileLevels : Measure ℝ).map _
  conv_lhs => rw [← map_quantile μ]
  rw [Measure.map_map hg (measurable_quantile μ)]
  apply Measure.map_congr
  filter_upwards [ae_mem_quantileLevels] with s hs
  exact Prod.ext rfl (congrArg (quantile ν) (leftCDF_quantile_of_noAtoms μ hs))

/-- A real coupling whose support is ordered must be the common quantile coupling. -/
theorem eq_quantilePlan_of_ordered_support {μ ν : ProbabilityMeasure ℝ}
    {γ : ProbabilityMeasure (ℝ × ℝ)} (hγ : γ ∈ transportPlans μ ν)
    (hord : ∀ z ∈ (γ : Measure (ℝ × ℝ)).support, ∀ w ∈ (γ : Measure (ℝ × ℝ)).support,
      z.1 < w.1 → z.2 ≤ w.2) : γ = quantilePlan μ ν := by
  have hrect (a b : ℝ) : (γ : Measure (ℝ × ℝ)) (Iic a ×ˢ Iic b) =
      (quantilePlan μ ν : Measure (ℝ × ℝ)) (Iic a ×ˢ Iic b) := by
    rw [quantilePlan_Iic_prod_Iic, ← hγ.1, ← hγ.2, Measure.fst_apply measurableSet_Iic,
      Measure.snd_apply measurableSet_Iic]
    let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic a
    let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic b
    change (γ : Measure (ℝ × ℝ)) (A ∩ B) = min ((γ : Measure _) A) ((γ : Measure _) B)
    have hs := (γ : Measure (ℝ × ℝ)).support_mem_ae
    by_cases h : ∃ z ∈ (γ : Measure (ℝ × ℝ)).support, z.1 ≤ a ∧ b < z.2
    · obtain ⟨z, hz, za, zb⟩ := h
      have hBA : B ≤ᵐ[(γ : Measure _)] A := by
        filter_upwards [hs] with w hw (wb : w.2 ≤ b)
        exact le_of_not_gt fun aw ↦ (zb.trans_le (hord z hz w hw (za.trans_lt aw))).not_ge wb
      rw [min_eq_right (measure_mono_ae hBA)]
      exact measure_congr (hBA.mono fun _ hw ↦ propext ⟨And.right, fun hb ↦ ⟨hw hb, hb⟩⟩)
    · have hAB : A ≤ᵐ[(γ : Measure _)] B := by
        filter_upwards [hs] with z hz (za : z.1 ≤ a)
        exact le_of_not_gt fun zb ↦ h ⟨z, hz, za, zb⟩
      rw [min_eq_left (measure_mono_ae hAB)]
      exact measure_congr (hAB.mono fun _ hw ↦ propext ⟨And.left, fun ha ↦ ⟨ha, hw ha⟩⟩)
  have hspan : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
    refine ⟨fun n ↦ Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, ?_⟩
    exact iUnion_eq_univ_iff.2 fun z ↦ exists_nat_ge z
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_generate_finite _ (generateFrom_eq_prod (borel_eq_generateFrom_Iic ℝ).symm
    (borel_eq_generateFrom_Iic ℝ).symm hspan hspan).symm (isPiSystem_Iic.prod isPiSystem_Iic)
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact hrect a b
  · simp

end GradientFlows
