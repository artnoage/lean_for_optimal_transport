module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Energy
public import EVIPaper.Found.E.HKGeodesicEnergy
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.E.Subdomain
public import EVIPaper.Found.M.SeparatedBlocks
public import EVIPaper.Found.R.SubdomainEnergy

/-! codex. The LMS sufficiency contract for the guarded internal energy on a closed
Euclidean subdomain. Extension by zero preserves both the energy and the HK distance. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Measure-level sufficiency in LMS23 Theorem 7.2 for the intrinsic HK metric and
the induced reference measure. A closed subdomain suffices for a statement along each
given geodesic. -/
theorem lmsSufficiency_relaxedEnergy_subdomain (m : Measure V) [m.IsAddHaarMeasure] {Ω : Set V}
    (hΩ : IsClosed Ω) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (hdom : IsFiniteMeasure (m.comap (Subtype.val : Ω → V)) ∨ Sec2.slopeZero F ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    Sec2.LMSSufficiency (Module.finrank ℝ V) F (fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ)) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet m
  let φ (μ : HKMeasure Ω) := relaxedEnergy F hF (m.comap Subtype.val) μ
    (rayEnergy_negative_ne_top _ hF hdom μ)
  change Sec2.LMSSufficiency _ F φ
  intro lam _ hd hLMS
  apply Sec2.prelim_rem_convexity_i_endpoint_iff.mpr
  intro γ hγ h₀ h₁ t ht
  have h₀' : φ (γ 0) < ⊤ := h₀
  have h₁' : φ (γ 1) < ⊤ := h₁
  rcases ht.1.eq_or_lt with he | ht₀
  · subst t
    simpa using EReal.le_coe_toReal h₀'.ne
  rcases ht.2.eq_or_lt with he | ht₁
  · subst t
    simpa using EReal.le_coe_toReal h₁'.ne
  have hdist (μ ν : HKMeasure Ω) : dist μ.extend ν.extend = dist μ ν :=
    hkDistance_extend hΩ.measurableSet μ ν
  have hγ' : Sec2.IsGeodesic (fun s ↦ (γ s).extend) := by
    refine ⟨fun a ha b hb ↦ ?_⟩
    simpa only [hdist] using hγ.dist_eq a ha b hb
  have hneg (μ : HKMeasure Ω) : energyNegative F m μ.extend ≠ ⊤ :=
    (energyNegative_extend m hF.map_zero hΩ.measurableSet μ).trans_ne
      (rayEnergy_negative_ne_top _ hF hdom μ)
  have henergy (μ : HKMeasure Ω) : relaxedEnergy F hF m μ.extend (hneg μ) = φ μ :=
    relaxedEnergy_extend m hF hΩ.measurableSet μ _
  have h := relaxedEnergy_geodesic_chord m hγ' hF hd hLMS ht₀ ht₁ (hneg _) (hneg _) (hneg _)
    (by simpa only [henergy] using h₀') (by simpa only [henergy] using h₁')
  simpa only [henergy, hdist] using h

/-- The domain hypothesis in LMS23's Theorem 7.2. A closed bounded subdomain is compact,
so the induced Haar measure is finite. -/
theorem lmsSufficiency_relaxedEnergy_of_bounded_or_slopeZero (m : Measure V) [m.IsAddHaarMeasure]
    {Ω : Set V} (hΩ : IsClosed Ω) {F : ℝ → ℝ} (hF : Sec2.IsEnergyDensity F)
    (h : Bornology.IsBounded Ω ∨ Sec2.slopeZero F ≠ ⊥) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet m
    let hdom := h.imp_left fun hb ↦
      finiteMeasure_comap_compact m (Metric.isCompact_of_isClosed_isBounded hΩ hb)
    Sec2.LMSSufficiency (Module.finrank ℝ V) F (fun μ : HKMeasure Ω ↦
      relaxedEnergy F hF (m.comap Subtype.val) μ (rayEnergy_negative_ne_top _ hF hdom μ)) :=
  lmsSufficiency_relaxedEnergy_subdomain m hΩ hF (h.imp_left fun hb ↦
    finiteMeasure_comap_compact m (Metric.isCompact_of_isClosed_isBounded hΩ hb))

end EVIPaper
