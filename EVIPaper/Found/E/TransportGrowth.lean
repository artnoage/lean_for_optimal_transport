module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeCoordinates
public import EVIPaper.Found.E.AtomicApproximation
public import EVIPaper.Found.M.TransportGrowth

/-!
# Upper bounds on HK distance from transport–growth maps

codex, 2026-11-21. A common parameter measure supplies an admissible cone plan.
Its cost gives LMS23 (2.17) and the two upper bounds of manuscript Lemma 2.7,
including the signed-amplitude and finite split-source versions.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory ConeCoordinates
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace Y] [MeasurableSpace X]

/-- The square-radius marginal of the coordinate map is its transport–growth pushforward. -/
theorem radialMarginal_transportGrowthMeasure (ν : Measure Y) {T : Y → X} {q : Y → ℝ≥0}
    (hT : Measurable T) (hq : Measurable q) :
    radialMarginal (ν.map (fun y ↦ (T y, q y))) =
      transportGrowthMeasure ν T q := by
  apply Measure.ext_of_lintegral
  intro φ hφ
  have hw : Measurable (fun z : X × ℝ≥0 ↦ ENNReal.ofReal ((z.2 : ℝ) ^ 2)) := by fun_prop
  have hf : Measurable (fun z : X × ℝ≥0 ↦ φ z.1) := hφ.comp measurable_fst
  rw [radialMarginal, lintegral_map hφ measurable_fst, lintegral_withDensity_eq_lintegral_mul _ hw hf,
    lintegral_map (hw.mul hf) (hT.prodMk hq), lintegral_transportGrowthMeasure ν hT hq hφ]
  apply lintegral_congr
  intro y
  simp

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

private noncomputable def growthPairCost (z : (X × ℝ≥0) × (X × ℝ≥0)) : ℝ :=
  (z.1.2 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2 -
    2 * (z.1.2 : ℝ) * (z.2.2 : ℝ) * Real.cos (min (dist z.1.1 z.2.1) (Real.pi / 2))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem growthPairCost_bounds (z : (X × ℝ≥0) × (X × ℝ≥0)) :
    0 ≤ growthPairCost z ∧ growthPairCost z ≤ (z.1.2 : ℝ) ^ 2 + (z.2.2 : ℝ) ^ 2 := by
  have hprod : (0 : ℝ) ≤ 2 * (z.1.2 : ℝ) * (z.2.2 : ℝ) := by positivity
  have hcos : 0 ≤ Real.cos (min (dist z.1.1 z.2.1) (Real.pi / 2)) := by
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨le_trans (by linarith [Real.pi_pos]) (le_min dist_nonneg (by positivity)), min_le_right _ _⟩
  constructor
  · unfold growthPairCost
    nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one (min (dist z.1.1 z.2.1) (Real.pi / 2))) hprod,
      sq_nonneg ((z.1.2 : ℝ) - (z.2.2 : ℝ))]
  · exact sub_le_self _ (mul_nonneg hprod hcos)

private theorem measurable_growthPairCost : Measurable (growthPairCost (X := X)) := by
  unfold growthPairCost
  fun_prop

/-- The real-valued cost in (2.17) is integrable for square-integrable growth factors. -/
theorem integrable_transportGrowthCost (ν : FiniteMeasure Y)
    {T₀ T₁ : Y → X} {q₀ q₁ : Y → ℝ≥0} (hT₀ : Measurable T₀) (hT₁ : Measurable T₁)
    (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (hs₀ : Integrable (fun y ↦ (q₀ y : ℝ) ^ 2) ν.toMeasure)
    (hs₁ : Integrable (fun y ↦ (q₁ y : ℝ) ^ 2) ν.toMeasure) :
    Integrable (fun y ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
      2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2))) ν.toMeasure := by
  let F := fun y ↦ ((T₀ y, q₀ y), (T₁ y, q₁ y))
  have hF : Measurable F := (hT₀.prodMk hq₀).prodMk (hT₁.prodMk hq₁)
  exact (hs₀.add hs₁).mono_nonneg (measurable_growthPairCost.comp hF).aestronglyMeasurable
    (.of_forall fun y ↦ (growthPairCost_bounds (F y)).1)
    (.of_forall fun y ↦ (growthPairCost_bounds (F y)).2)

/-- The squared HK distance between two images is bounded by their transport–growth cost with angular cutoff π/2. -/
theorem hkDistance_sq_le_transportGrowth (ν : FiniteMeasure Y)
    {T₀ T₁ : Y → X} {q₀ q₁ : Y → ℝ≥0} (hT₀ : Measurable T₀) (hT₁ : Measurable T₁)
    (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (hs₀ : Integrable (fun y ↦ (q₀ y : ℝ) ^ 2) ν.toMeasure)
    (hs₁ : Integrable (fun y ↦ (q₁ y : ℝ) ^ 2) ν.toMeasure) :
    hkDistance ⟨transportGrowth ν T₀ q₀ hs₀⟩ ⟨transportGrowth ν T₁ q₁ hs₁⟩ ^ 2 ≤ ∫ y, (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
      2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2)) ∂ν.toMeasure := by
  let μ₀ : HKMeasure X := ⟨transportGrowth ν T₀ q₀ hs₀⟩
  let μ₁ : HKMeasure X := ⟨transportGrowth ν T₁ q₁ hs₁⟩
  let F := fun y ↦ ((T₀ y, q₀ y), (T₁ y, q₁ y))
  have hF : Measurable F := (hT₀.prodMk hq₀).prodMk (hT₁.prodMk hq₁)
  let P := ν.map F
  have hfirst : P.toMeasure.fst = ν.toMeasure.map (fun y ↦ (T₀ y, q₀ y)) :=
    Measure.fst_map_prodMk (hT₀.prodMk hq₀) (hT₁.prodMk hq₁)
  have hsecond : P.toMeasure.snd = ν.toMeasure.map (fun y ↦ (T₁ y, q₁ y)) :=
    Measure.snd_map_prodMk (hT₀.prodMk hq₀) (hT₁.prodMk hq₁)
  have hadm : AdmissiblePlan μ₀ μ₁ (P.map projectPair) := by
    apply (admissible_project_iff _ _ P).mpr
    rw [hfirst, hsecond, radialMarginal_transportGrowthMeasure _ hT₀ hq₀,
      radialMarginal_transportGrowthMeasure _ hT₁ hq₁]
    exact ⟨rfl, rfl⟩
  have hcost : hkCostInf μ₀ μ₁ ≤ halfCost P :=
    (hkCostInf_le_cost hadm.cutoff).trans_eq ((conePlanCost_cutoffPlan _).trans (halfConePlanCost_project P))
  have hfinite : Integrable (fun y ↦ growthPairCost (F y)) ν.toMeasure :=
    integrable_transportGrowthCost ν hT₀ hT₁ hq₀ hq₁ hs₀ hs₁
  have hnon : 0 ≤ᵐ[ν.toMeasure] fun y ↦ growthPairCost (F y) :=
    .of_forall fun y ↦ (growthPairCost_bounds (F y)).1
  have hnonInt := integral_nonneg_of_ae hnon
  apply (ENNReal.ofReal_le_ofReal_iff hnonInt).mp
  rw [hkDistance_sq, ofReal_integral_eq_lintegral_ofReal hfinite hnon]
  convert hcost using 1
  exact (lintegral_map measurable_growthPairCost.ennreal_ofReal hF).symm

/-- The finite-cost bound (2.17) for maps measurable with respect to the source measure. -/
theorem hkDistance_sq_le_transportGrowth_of_aemeasurable (ν : FiniteMeasure Y)
    {T₀ T₁ : Y → X} {q₀ q₁ : Y → ℝ≥0} (hT₀ : AEMeasurable T₀ ν.toMeasure)
    (hT₁ : AEMeasurable T₁ ν.toMeasure) (hq₀ : AEMeasurable q₀ ν.toMeasure)
    (hq₁ : AEMeasurable q₁ ν.toMeasure)
    (hs₀ : Integrable (fun y ↦ (q₀ y : ℝ) ^ 2) ν.toMeasure)
    (hs₁ : Integrable (fun y ↦ (q₁ y : ℝ) ^ 2) ν.toMeasure) :
    let cost := fun y ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
      2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2))
    Integrable cost ν.toMeasure ∧
      hkDistance ⟨transportGrowth ν T₀ q₀ hs₀⟩ ⟨transportGrowth ν T₁ q₁ hs₁⟩ ^ 2 ≤ ∫ y, cost y ∂ν.toMeasure := by
  dsimp only
  have sqRep {q : Y → ℝ≥0} (hq : AEMeasurable q ν.toMeasure)
      (hs : Integrable (fun y ↦ (q y : ℝ) ^ 2) ν.toMeasure) :
      Integrable (fun y ↦ ((hq.mk q y : ℝ≥0) : ℝ) ^ 2) ν.toMeasure := by
    apply hs.congr
    filter_upwards [hq.ae_eq_mk] with y hy using congrArg (fun r : ℝ≥0 ↦ (r : ℝ) ^ 2) hy
  have replaceEndpoint {T : Y → X} {q : Y → ℝ≥0} (hT : AEMeasurable T ν.toMeasure)
      (hq : AEMeasurable q ν.toMeasure) (hs : Integrable (fun y ↦ (q y : ℝ) ^ 2) ν.toMeasure) :
      transportGrowth ν T q hs = transportGrowth ν (hT.mk T) (hq.mk q) (sqRep hq hs) :=
    FiniteMeasure.toMeasure_injective (transportGrowthMeasure_congr_ae hT.ae_eq_mk hq.ae_eq_mk)
  have heq :
      (fun y ↦ (q₀ y : ℝ) ^ 2 + (q₁ y : ℝ) ^ 2 -
        2 * (q₀ y : ℝ) * (q₁ y : ℝ) * Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2))) =ᵐ[ν.toMeasure]
      (fun y ↦ ((hq₀.mk q₀ y : ℝ≥0) : ℝ) ^ 2 + ((hq₁.mk q₁ y : ℝ≥0) : ℝ) ^ 2 -
        2 * ((hq₀.mk q₀ y : ℝ≥0) : ℝ) * ((hq₁.mk q₁ y : ℝ≥0) : ℝ) *
          Real.cos (min (dist (hT₀.mk T₀ y) (hT₁.mk T₁ y)) (Real.pi / 2))) := by
    filter_upwards [hT₀.ae_eq_mk, hT₁.ae_eq_mk, hq₀.ae_eq_mk, hq₁.ae_eq_mk] with y h₀ h₁ h₂ h₃
    simp only [h₀, h₁, h₂, h₃]
  constructor
  · exact (integrable_transportGrowthCost ν hT₀.measurable_mk hT₁.measurable_mk
      hq₀.measurable_mk hq₁.measurable_mk (sqRep hq₀ hs₀) (sqRep hq₁ hs₁)).congr heq.symm
  · rw [replaceEndpoint hT₀ hq₀ hs₀, replaceEndpoint hT₁ hq₁ hs₁, integral_congr_ae heq]
    exact hkDistance_sq_le_transportGrowth ν hT₀.measurable_mk hT₁.measurable_mk
      hq₀.measurable_mk hq₁.measurable_mk (sqRep hq₀ hs₀) (sqRep hq₁ hs₁)

private theorem integrable_nnnorm_sq {ν : Measure Y} {q : Y → ℝ}
    (hs : Integrable (fun y ↦ q y ^ 2) ν) :
    Integrable (fun y ↦ (‖q y‖₊ : ℝ) ^ 2) ν := by
  simpa only [coe_nnnorm, Real.norm_eq_abs, sq_abs] using hs

/-- The manuscript's upper bound for signed real amplitudes. The endpoint weight is
`qᵢ²`, since squaring the radius `‖qᵢ‖₊` gives the original square. -/
theorem hkDistance_sq_le_transportGrowth_signed (ν : FiniteMeasure Y) {T₀ T₁ : Y → X}
    {q₀ q₁ : Y → ℝ} (hT₀ : Measurable T₀) (hT₁ : Measurable T₁)
    (hq₀ : Measurable q₀) (hq₁ : Measurable q₁)
    (hs₀ : Integrable (fun y ↦ q₀ y ^ 2) (ν : Measure Y))
    (hs₁ : Integrable (fun y ↦ q₁ y ^ 2) (ν : Measure Y)) :
    hkDistance ⟨transportGrowth ν T₀ (fun y ↦ ‖q₀ y‖₊)
      (by simpa only [coe_nnnorm, Real.norm_eq_abs, sq_abs] using hs₀)⟩
      ⟨transportGrowth ν T₁ (fun y ↦ ‖q₁ y‖₊)
        (by simpa only [coe_nnnorm, Real.norm_eq_abs, sq_abs] using hs₁)⟩ ^ 2 ≤
    ∫ y, (q₀ y ^ 2 + q₁ y ^ 2 - 2 * q₀ y * q₁ y *
      Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2))) ∂ν.toMeasure := by
  apply (hkDistance_sq_le_transportGrowth ν hT₀ hT₁ hq₀.nnnorm hq₁.nnnorm
    (integrable_nnnorm_sq hs₀) (integrable_nnnorm_sq hs₁)).trans
  let c (y : Y) := Real.cos (min (dist (T₀ y) (T₁ y)) (Real.pi / 2))
  have hcm : Measurable c := Real.continuous_cos.measurable.comp
    ((hT₀.dist hT₁).min measurable_const)
  have hm := ((memLp_two_iff_integrable_sq hq₀.aestronglyMeasurable).2 hs₀).integrable_mul
    ((memLp_two_iff_integrable_sq hq₁.aestronglyMeasurable).2 hs₁)
  have hcross := (hm.const_mul 2).mul_bdd hcm.aestronglyMeasurable
    (ae_of_all ν.toMeasure (fun y ↦ (show ‖c y‖ ≤ 1 from Real.abs_cos_le_one _)))
  apply integral_mono
  · exact integrable_transportGrowthCost ν hT₀ hT₁ hq₀.nnnorm hq₁.nnnorm
      (integrable_nnnorm_sq hs₀) (integrable_nnnorm_sq hs₁)
  · convert (hs₀.add hs₁).sub hcross using 1
    funext y
    dsimp [c]
    ring
  · intro y
    simp only [coe_nnnorm, Real.norm_eq_abs, sq_abs]
    have hc : 0 ≤ c y := Real.cos_nonneg_of_mem_Icc
      ⟨(by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans (le_min dist_nonneg (by positivity)),
        min_le_right _ _⟩
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ hc
    simpa only [mul_assoc, abs_mul] using mul_le_mul_of_nonneg_left (le_abs_self (q₀ y * q₁ y))
      (by norm_num : (0 : ℝ) ≤ 2)

/-- The finite split-source comparison. The indexing type may be empty. -/
theorem hkDistance_sq_le_transportGrowth_split {ι : Type*} [Fintype ι]
    (α : ι → FiniteMeasure X) (T : ι → X → X) (q : ι → X → ℝ≥0)
    (hT : ∀ i, Measurable (T i)) (hq : ∀ i, Measurable (q i))
    (hs : ∀ i, Integrable (fun x ↦ (q i x : ℝ) ^ 2) (α i : Measure X)) :
    hkDistance ⟨∑ i, α i⟩ ⟨∑ i, transportGrowth (α i) (T i) (q i) (hs i)⟩ ^ 2 ≤
    ∑ i, ∫ x, (1 + (q i x : ℝ) ^ 2 - 2 * (q i x : ℝ) *
      Real.cos (min (dist (T i x) x) (Real.pi / 2))) ∂(α i).toMeasure := by
  apply (hkDistance_sq_finsetSum_le Finset.univ α _).trans
  apply Finset.sum_le_sum
  intro i _
  have hone : Integrable (fun _ : X ↦ ((1 : ℝ≥0) : ℝ) ^ 2) (α i : Measure X) :=
    integrable_const _
  have hid : transportGrowth (α i) id (fun _ : X ↦ (1 : ℝ≥0)) hone = α i := by
    apply FiniteMeasure.toMeasure_injective
    simp [transportGrowthMeasure, ← Pi.one_def]
  have h := hkDistance_sq_le_transportGrowth (α i) (T₀ := id) (q₀ := fun _ ↦ 1)
    measurable_id (hT i) measurable_const (hq i) hone (hs i)
  simpa [hid, dist_comm] using h

end EVIPaper
