module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.StrictAngularCutoff
public import EVIPaper.Found.E.LETConeDilation

/-! codex. The coordinate space Y = X × [0,∞) of LMS18. The two weighted
marginals and the integral in journal (6.34) are computed before taking the
cone quotient. Theorem 7.20(ii) uses the strict split of the projected plan. -/

@[expose] public section

namespace EVIPaper.ConeCoordinates

open MeasureTheory PhysicalCone Set
open scoped NNReal ENNReal

variable {X : Type*}

/-- The cone quotient at radius zero and its usual positive-radius chart elsewhere. -/
noncomputable def project (y : X × ℝ≥0) : PhysicalCone X := scale y.2 (unitLift y.1)

noncomputable def projectPair (z : (X × ℝ≥0) × (X × ℝ≥0)) :
    PhysicalCone X × PhysicalCone X := (project z.1, project z.2)

theorem measurable_project [MeasurableSpace X] : Measurable (project (X := X)) :=
  measurable_scale_chart.comp ((measurable_subtype_coe.comp measurable_snd).prodMk
    (measurable_unitLift.comp measurable_fst))

theorem measurable_projectPair [MeasurableSpace X] : Measurable (projectPair (X := X)) :=
  (measurable_project.comp measurable_fst).prodMk (measurable_project.comp measurable_snd)

private def representative (o : X) (p : PhysicalCone X) : X × ℝ≥0 :=
  (baseWithDefault o p, ⟨radius p, radius_nonneg p⟩)

private theorem measurable_representative [MeasurableSpace X] (o : X) :
    Measurable (representative o) :=
  (LogEntropyTransport.measurable_baseWithDefault o).prodMk measurable_radius.subtype_mk

private theorem project_representative (o : X) (p : PhysicalCone X) : project (representative o p) = p := by
  rcases p with ⟨u | q⟩
  · cases u
    exact scale_zero _
  · change scale (q.2 : ℝ) (unitLift q.1) = positive q
    rw [unitLift, scale_positive q.2.2]
    exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

/-- On an inhabited base every finite cone plan is the projection of a finite coordinate plan. -/
theorem exists_projecting_plan [MeasurableSpace X] (o : X)
    (β : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    ∃ η : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0)), η.map projectPair = β := by
  let f := fun z : PhysicalCone X × PhysicalCone X ↦ (representative o z.1, representative o z.2)
  have hf : Measurable f := ((measurable_representative o).comp measurable_fst).prodMk
    ((measurable_representative o).comp measurable_snd)
  refine ⟨β.map f, FiniteMeasure.toMeasure_injective ?_⟩
  change ((β : Measure _).map f).map projectPair = _
  rw [Measure.map_map measurable_projectPair hf]
  have he : projectPair ∘ f = id := funext fun z ↦ Prod.ext
    (project_representative o z.1) (project_representative o z.2)
  rw [he, Measure.map_id]

variable [MeasurableSpace X]

/-- Homogeneous marginal in Y, with the square radius as density over the base coordinate. -/
noncomputable def radialMarginal (η : Measure (X × ℝ≥0)) : Measure X :=
  (η.withDensity (fun y ↦ ENNReal.ofReal ((y.2 : ℝ) ^ 2))).map Prod.fst

theorem homogeneousMarginal_project (η : Measure (X × ℝ≥0)) :
    homogeneousMarginal (η.map project) = radialMarginal η := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hw : Measurable (fun y : X × ℝ≥0 ↦ ENNReal.ofReal ((y.2 : ℝ) ^ 2)) :=
    ((NNReal.continuous_coe.measurable.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hg : Measurable (fun y : X × ℝ≥0 ↦ f y.1) := hf.comp measurable_fst
  rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf) measurable_project,
    radialMarginal, lintegral_map hf measurable_fst, lintegral_withDensity_eq_lintegral_mul η hw hg]
  apply lintegral_congr
  intro y
  simp [project, liftTest_scale f y.2.coe_nonneg, unitLift]

theorem homogeneousMarginals_projectPair (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) :
    homogeneousMarginalAt 0 (π.map projectPair) = radialMarginal π.toMeasure.fst ∧
    homogeneousMarginalAt 1 (π.map projectPair) = radialMarginal π.toMeasure.snd := by
  have hf : (π.toMeasure.map projectPair).fst = π.toMeasure.fst.map project :=
    Measure.fst_map_prodMk (measurable_project.comp measurable_fst) (measurable_project.comp measurable_snd)
      |>.trans (Measure.map_map measurable_project measurable_fst).symm
  have hs : (π.toMeasure.map projectPair).snd = π.toMeasure.snd.map project :=
    Measure.snd_map_prodMk (measurable_project.comp measurable_fst) (measurable_project.comp measurable_snd)
      |>.trans (Measure.map_map measurable_project measurable_snd).symm
  simp only [homogeneousMarginalAt_first, homogeneousMarginalAt_second,
    FinitePlan.first, FinitePlan.second, FiniteMeasure.toMeasure_map]
  change homogeneousMarginal ((π.toMeasure.map projectPair).fst) = _ ∧
    homogeneousMarginal ((π.toMeasure.map projectPair).snd) = _
  rw [hf, hs, homogeneousMarginal_project, homogeneousMarginal_project]
  exact ⟨rfl, rfl⟩

theorem admissible_project_iff (μ ν : HKMeasure X) (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) :
    AdmissiblePlan μ ν (π.map projectPair) ↔
      radialMarginal π.toMeasure.fst = (μ.toFiniteMeasure : Measure X) ∧
      radialMarginal π.toMeasure.snd = (ν.toFiniteMeasure : Measure X) := by
  rw [AdmissiblePlan, (homogeneousMarginals_projectPair π).1, (homogeneousMarginals_projectPair π).2]

/-- The literal half-angle objective of published (6.34), integrated on Y × Y. -/
noncomputable def halfCost [Dist X] (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal ((z.1.2 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2 -
    2 * z.1.2 * z.2.2 * Real.cos (min (dist z.1.1 z.2.1) (Real.pi / 2)))
      ∂π.toMeasure

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem halfCostSq_project (p q : X × ℝ≥0) :
    halfCostSq (project p) (project q) = (p.2 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 -
      2 * p.2 * q.2 * Real.cos (min (dist p.1 q.1) (Real.pi / 2)) := by
  rcases p with ⟨x,r⟩
  rcases q with ⟨y,s⟩
  obtain rfl | hr' := eq_zero_or_pos r
  · simp [project, halfCostSq, radius_scale s.coe_nonneg]
  obtain rfl | hs' := eq_zero_or_pos s
  · simp [project, halfCostSq, radius_scale r.coe_nonneg]
  simp only [project, unitLift, scale_positive (show 0 < (r : ℝ) from hr'),
    scale_positive (show 0 < (s : ℝ) from hs'), halfCostSq_positive, mul_one]

theorem halfConePlanCost_project (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) :
    halfConePlanCost (π.map projectPair) = halfCost π := by
  have hm : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (halfCostSq z.1 z.2)) :=
    (measurable_costSq.min (((measurable_radius.comp measurable_fst).pow_const 2).add
      ((measurable_radius.comp measurable_snd).pow_const 2))).ennreal_ofReal
  rw [halfConePlanCost, FiniteMeasure.toMeasure_map, lintegral_map hm measurable_projectPair]
  exact lintegral_congr fun z ↦ congrArg ENNReal.ofReal (halfCostSq_project z.1 z.2)

/-- Published LMS18 Thm 7.20(ii). Optimality on the left quantifies over genuine
coordinate plans with the prescribed weighted marginals. On the right the cone
plan is the specified strict split of the quotient pushforward. -/
theorem optimal_iff_split_project (μ ν : HKMeasure X)
    (π : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0))) :
    ((radialMarginal π.toMeasure.fst = (μ.toFiniteMeasure : Measure X) ∧
      radialMarginal π.toMeasure.snd = (ν.toFiniteMeasure : Measure X)) ∧
      ∀ η : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0)),
        radialMarginal η.toMeasure.fst = (μ.toFiniteMeasure : Measure X) →
        radialMarginal η.toMeasure.snd = (ν.toFiniteMeasure : Measure X) → halfCost π ≤ halfCost η) ↔
      AdmissiblePlan μ ν (splitLongPairs (π.map projectPair)) ∧
      conePlanCost (splitLongPairs (π.map projectPair)) = hkCostInf μ ν := by
  have feasible : AdmissiblePlan μ ν (splitLongPairs (π.map projectPair)) ↔
      AdmissiblePlan μ ν (π.map projectPair) := by
    simp only [AdmissiblePlan, homogeneousMarginalAt_splitLongPairs]
  rw [feasible, ← admissible_project_iff, conePlanCost_splitLongPairs, halfConePlanCost_project,
    and_congr_right_iff]
  intro hπ
  have lower (η : FiniteMeasure ((X × ℝ≥0) × (X × ℝ≥0)))
      (h : AdmissiblePlan μ ν (η.map projectPair)) : hkCostInf μ ν ≤ halfCost η :=
    (hkCostInf_le_cost h.cutoff).trans_eq ((conePlanCost_cutoffPlan _).trans (halfConePlanCost_project η))
  constructor
  · intro hmin
    refine le_antisymm ?_ (lower π hπ)
    rw [hkCostInf_eq_hkHalfCostInf]
    apply le_iInf
    intro β
    cases isEmpty_or_nonempty X with
    | inl hX =>
      have hzero : π.toMeasure = 0 := Subsingleton.elim _ _
      simp [halfCost, hzero]
    | inr hX =>
      obtain ⟨o⟩ := hX
      obtain ⟨η,hη⟩ := exists_projecting_plan o β.1
      have ha := (admissible_project_iff μ ν η).mp (hη ▸ β.2)
      exact (hmin η ha.1 ha.2).trans_eq ((halfConePlanCost_project η).symm.trans (congrArg halfConePlanCost hη))
  · intro hv η h₀ h₁
    exact hv.le.trans (lower η ((admissible_project_iff μ ν η).mpr ⟨h₀,h₁⟩))

end EVIPaper.ConeCoordinates
