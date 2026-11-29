module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Inst.Sec2.LMSSufficiency
public import EVIPaper.Sec2.ZeroDimensionalConvexity
public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Found.E.InteriorDensityEnergy
public import EVIPaper.Sec4.IsotropicNecessity
public import EVIPaper.Sec4.ReducedConverse

/-! codex. Theorem 2.11 on the induced Haar reference, including a one-point base. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Sec2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The scalar criterion implies strong convexity. For a twice continuously differentiable
density, weak convexity of the actual HK energy implies the criterion. -/
theorem prelim_LMS_relaxedEnergy_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty) {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF hdom μ)
    (LMSCondition (Module.finrank ℝ V) lam F → StronglyGeodesicallyConvex φ lam) ∧
      (ContDiffOn ℝ 2 F (Ioi 0) → WeaklyGeodesicallyConvex φ lam →
        LMSCondition (Module.finrank ℝ V) lam F) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let ref := m.comap (Subtype.val : Ω → V)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hd | hd
  · let : Subsingleton V := Module.finrank_zero_iff.mp hd
    let : IsFiniteMeasure ref := finiteMeasure_comap_compact m (Set.toFinite Ω).isCompact
    have href : ref ≠ 0 := by
      apply Measure.measure_univ_pos.mp
      rw [show ref = m.comap (Subtype.val : Ω → V) from rfl,
        comap_subtype_coe_apply hΩ.measurableSet, image_univ, Subtype.range_coe]
      exact (isOpen_interior.measure_pos m hi).trans_le (measure_mono interior_subset)
    dsimp only
    rw [hd]
    exact ⟨stronglyGeodesicallyConvex_hk_of_subsingleton ref href hF,
      fun _ hw ↦ prelim_lms_necessity_zeroDim ref href hF hw⟩
  · refine ⟨lmsSufficiency_relaxedEnergy_subdomain m hΩ hF hdom lam hF hd, ?_⟩
    intro hC hw
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ (rayEnergy_negative_ne_top _ hF hdom μ)
    have hC₁ : ContDiffOn ℝ 1 (deriv F) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hF₁ (u : ℝ) (hu : 0 < u) : HasDerivAt F (deriv F u) u :=
      ((hC.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt (by norm_num)).hasDerivAt
    have hF₂ (u : ℝ) (hu : 0 < u) : HasDerivAt (deriv F) (deriv (deriv F) u) u :=
      (hC₁.contDiffAt (isOpen_Ioi.mem_nhds hu)).differentiableAt_one.hasDerivAt
    apply Sec4.lmsCondition_of_hessForm_nonneg hF₁ hF₂
    · intro u hu
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hd))
        (Sec4.Rq_nonneg_of_convexOn hF.convexOn hF.map_zero hF₁ hu)
    · intro u hu a b
      rw [Sec4.hessForm_eq_Bform hd.ne']
      apply mul_nonneg (by norm_num)
      have hB := Sec4.nc_LMS_pointwise_Bform m hΩ hi hd u lam hu (Ioi 0) isOpen_Ioi Ioi_subset_Ici_self
        hu (fun r ↦ (F r : EReal)) φ (by simp [hF.map_zero]) (by simp)
        (relaxedEnergy_agreesOnInteriorDensities m hΩ hF hdom (Ioi 0))
        (deriv F) (deriv (deriv F)) (by simpa using hF₁) (hF₂ u hu) hw
      simpa using hB ((Module.finrank ℝ V : ℝ) * (a - b) / 2) (-b)

/-- Theorem 2.11 with the manuscript's bounded-domain or finite lower-slope hypothesis. -/
theorem prelim_LMS_relaxedEnergy_of_bounded_or_slopeZero (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) (hi : (interior Ω).Nonempty)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F) (h : Bornology.IsBounded Ω ∨ slopeZero F ≠ ⊥) (lam : ℝ) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let hdom := h.imp_left fun hb ↦
      finiteMeasure_comap_compact m (Metric.isCompact_of_isClosed_isBounded hΩ hb)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF (m.comap Subtype.val) μ
      (rayEnergy_negative_ne_top _ hF hdom μ)
    (LMSCondition (Module.finrank ℝ V) lam F → StronglyGeodesicallyConvex φ lam) ∧
      (ContDiffOn ℝ 2 F (Ioi 0) → WeaklyGeodesicallyConvex φ lam →
        LMSCondition (Module.finrank ℝ V) lam F) :=
  prelim_LMS_relaxedEnergy_subdomain m hΩ hi hF (h.imp_left fun hb ↦
    finiteMeasure_comap_compact m (Metric.isCompact_of_isClosed_isBounded hΩ hb)) lam

/-- The original strong-convexity necessity contract on a closed convex subdomain,
for the real-valued densities represented in the development. -/
theorem lmsNecessity_relaxedEnergy_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    {F : ℝ → ℝ} (hF : IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ slopeZero F ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    LMSNecessity (Module.finrank ℝ V) F (fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let : GeodesicSpace (HKMeasure Ω) := hk_geodesicSpace_closed_convex hΩ hc
  intro lam _ _ hC hs
  exact (prelim_LMS_relaxedEnergy_subdomain m hΩ hi hF hdom lam).2 hC
    (prelim_rem_convexity_i_strong_weak hs)

end EVIPaper
