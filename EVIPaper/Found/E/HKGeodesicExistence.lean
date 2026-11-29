module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeAttainment
public import EVIPaper.Found.E.OrdinaryLiftShortSupport
public import EVIPaper.Found.E.ShortConeGeodesic
public import EVIPaper.Found.E.ConePathGeodesic
public import EVIPaper.Found.G.ClippedConvexSegment

/-! codex. Measurable short base segments yield finite-measure HK geodesics by
interpolation of the completed optimal ordinary lift. On closed convex subsets of
complete separable real normed spaces the jointly continuous clipped affine family suffices. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set LogEntropyTransport PhysicalCone

section MeasurableShortSegments

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- The homogeneous marginals of the short cone interpolation of any supplied completed
ordinary minimizing lift form an HK geodesic between its actual endpoints. The measure curve
is extended by its nearest endpoint outside the unit interval, so the marginal formula holds for every time. -/
theorem exists_hkGeodesic_of_ordinary_minimizer
    (g : (X × X) × ℝ → X) (hg : Measurable g)
    (hshort : ∀ x y : X, dist x y < Real.pi / 2 →
      Sec2.IsGeodesicBetween (fun t ↦ g ((x, y), t)) x y)
    {μ ν : FiniteMeasure X} (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∃ Γ : ℝ → HKMeasure X, Sec2.IsGeodesicBetween Γ ⟨μ⟩ ⟨ν⟩ ∧
      ∀ t : ℝ, (Γ t).toFiniteMeasure.toMeasure =
        homogeneousMarginal ((conePlanOfOrdinary μ ν γ.1).toMeasure.map (shortGeodesicEval g t)) := by
  let α := conePlanOfOrdinary μ ν γ.1
  have hpath := (ae_conePlanOfOrdinary_apex_or_short γ hmin).mono fun _ hz ↦
    isGeodesicBetween_shortGeodesicEval hshort hz
  obtain ⟨Γ, hΓ, hmap⟩ := exists_hkGeodesic_of_optimal_conePaths α
    (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2)
    (conePlanOfOrdinary_optimal_of_minimizes γ hmin) (shortGeodesicEval g)
    (fun t _ ↦ measurable_shortGeodesicEval hg t) hpath
  let clip (t : ℝ) := max 0 (min 1 t)
  have hclip (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hid (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : clip t = t := by
    simp only [clip, min_eq_right ht.2, max_eq_right ht.1]
  have hz := hid 0 Sec2.zero_mem_unit
  have ho := hid 1 Sec2.one_mem_unit
  refine ⟨fun t ↦ Γ (clip t), ⟨⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩, ?_⟩
  · simpa only [hid s hs, hid t ht, hz, ho] using hΓ.1.dist_eq s hs t ht
  · simpa only [hz] using hΓ.2.1
  · simpa only [ho] using hΓ.2.2
  · intro t
    rw [hmap _ (hclip t)]
    have he : shortGeodesicEval g (clip t) = shortGeodesicEval g t := by
      funext z
      rcases le_total t 0 with ht | ht
      · have hc : clip t = 0 := max_eq_left ((min_le_right 1 t).trans ht)
        simp [hc, shortGeodesicEval, ht]
      rcases le_total 1 t with ht' | ht'
      · have hc : clip t = 1 := by simp [clip, min_eq_left ht']
        simp [hc, shortGeodesicEval, (zero_lt_one.trans_le ht').not_ge, ht']
      · rw [hid t ⟨ht, ht'⟩]
    rw [he]

/-- A jointly Borel selection of short base segments makes the finite-measure HK space
geodesic. The construction applies to the empty base and to zero endpoints. -/
theorem hk_geodesicSpace_of_measurable_short_segments
    (g : (X × X) × ℝ → X) (hg : Measurable g)
    (hshort : ∀ x y : X, dist x y < Real.pi / 2 →
      Sec2.IsGeodesicBetween (fun t ↦ g ((x, y), t)) x y) :
    Sec2.GeodesicSpace (HKMeasure X) := by
  refine ⟨fun ⟨μ⟩ ⟨ν⟩ ↦ ?_⟩
  obtain ⟨γ, _, hmin⟩ := exists_ordinaryPlan_minimizes μ ν
  obtain ⟨Γ, hΓ, _⟩ := exists_hkGeodesic_of_ordinary_minimizer g hg hshort γ (fun π ↦ hmin π.1)
  exact ⟨Γ, hΓ⟩

end MeasurableShortSegments

/-- Every closed convex subset of a complete second-countable real normed space has
a geodesic HK space of finite measures, including sets with empty interior and the empty set. -/
theorem hk_geodesicSpace_closed_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {S : Set E} (hclosed : IsClosed S) (hconv : Convex ℝ S) :
    letI := hclosed.completeSpace_coe
    Sec2.GeodesicSpace (HKMeasure S) := by
  let _ := hclosed.completeSpace_coe
  exact hk_geodesicSpace_of_measurable_short_segments (clippedConvexSegment hconv)
    (continuous_clippedConvexSegment hconv).measurable
    (fun x y _ ↦ isGeodesicBetween_clippedConvexSegment hconv x y)

end EVIPaper
