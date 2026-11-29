/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.ConeCoordinates
import EVIPaper.Found.E.FarCut

/-! codex. The source versions of LMS18 Theorem 7.20(ii) differ on the first
example. The second checks the strict endpoint in journal (7.52), and the
third checks the forgotten base label at zero radius. -/

namespace StrictAngularCutoffChecks

open MeasureTheory EVIPaper EVIPaper.ConeCoordinates EVIPaper.PhysicalCone EVIPaper.FiniteMeasureOps Set
open scoped NNReal ENNReal

private theorem project_pointMass (z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0)) :
    (pointMass z).map projectPair = pointMass (projectPair z) :=
  FiniteMeasure.toMeasure_injective (Measure.map_dirac' measurable_projectPair z)

private theorem radial_unit (x : ℝ) : radialMarginal (Measure.dirac (x, (1 : ℝ≥0))) = Measure.dirac x := by
  rw [← homogeneousMarginal_project, Measure.map_dirac' measurable_project]
  change homogeneousMarginal (Measure.dirac (scale 1 (unitLift x))) = _
  rw [scale_one, ← Measure.map_dirac' measurable_unitLift, homogeneousMarginal_unitLift]

/-- An actual optimizer on Y × Y whose direct cone projection is strictly suboptimal. -/
theorem opposite_unit_pair :
    let z : (ℝ × ℝ≥0) × (ℝ × ℝ≥0) := ((0,1), (Real.pi,1))
    let π := pointMass z
    let α := π.map projectPair
    (∀ η : FiniteMeasure ((ℝ × ℝ≥0) × (ℝ × ℝ≥0)), radialMarginal η.toMeasure.fst = Measure.dirac 0 →
      radialMarginal η.toMeasure.snd = Measure.dirac Real.pi → halfCost π ≤ halfCost η) ∧
    AdmissiblePlan ⟨pointMass (0 : ℝ)⟩ ⟨pointMass Real.pi⟩ α ∧
    halfCost π = 2 ∧ conePlanCost α = 4 ∧ conePlanCost (splitLongPairs α) = 2 ∧
    hkCostInf ⟨pointMass (0 : ℝ)⟩ ⟨pointMass Real.pi⟩ = 2 := by
  intro z π α
  have hd : dist (0 : ℝ) Real.pi = Real.pi := by simp [Real.dist_eq, abs_of_nonneg Real.pi_pos.le]
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({Real.pi} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = Real.pi)
    linarith [hd, Real.pi_pos]
  have hi := hkDistance_sq_of_separated (measurableSet_singleton (0 : ℝ))
    (measurableSet_singleton Real.pi) hsep (⟨pointMass 0⟩ : HKMeasure ℝ) ⟨pointMass Real.pi⟩
    (by simp [pointMass]) (by simp [pointMass])
  have hinf : hkCostInf ⟨pointMass (0 : ℝ)⟩ ⟨pointMass Real.pi⟩ = 2 := by
    rw [← hkDistance_sq, hi]
    norm_num [pointMass]
  have hm₀ : radialMarginal π.toMeasure.fst = Measure.dirac 0 := by
    change radialMarginal ((Measure.dirac z).map Prod.fst) = _
    rw [Measure.map_dirac' measurable_fst]
    exact radial_unit 0
  have hm₁ : radialMarginal π.toMeasure.snd = Measure.dirac Real.pi := by
    change radialMarginal ((Measure.dirac z).map Prod.snd) = _
    rw [Measure.map_dirac' measurable_snd]
    exact radial_unit Real.pi
  have ha : AdmissiblePlan ⟨pointMass 0⟩ ⟨pointMass Real.pi⟩ α :=
    (admissible_project_iff _ _ π).mpr ⟨hm₀, hm₁⟩
  have hhalf : halfCost π = 2 := by
    rw [halfCost]
    change (∫⁻ _, _ ∂Measure.dirac z) = _
    rw [lintegral_dirac]
    change ENNReal.ofReal (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) (Real.pi / 2))) = 2
    rw [hd, min_eq_right (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
    norm_num
  have hsplit : conePlanCost (splitLongPairs α) = 2 :=
    (conePlanCost_splitLongPairs α).trans ((halfConePlanCost_project π).trans hhalf)
  have hfeas : AdmissiblePlan ⟨pointMass 0⟩ ⟨pointMass Real.pi⟩ (splitLongPairs α) := by
    simpa only [AdmissiblePlan, homogeneousMarginalAt_splitLongPairs] using ha
  refine ⟨((optimal_iff_split_project _ _ π).mpr ⟨hfeas, hsplit.trans hinf.symm⟩).2,
    ha, hhalf, ?_, hsplit, hinf⟩
  have he : α = pointMass (unitLift (0 : ℝ), unitLift Real.pi) := by
    simpa [α, π, z, projectPair, project] using project_pointMass z
  rw [he]
  change (∫⁻ v, cost v.1 v.2 ∂Measure.dirac (unitLift (0 : ℝ), unitLift Real.pi)) = 4
  rw [lintegral_dirac]
  change ENNReal.ofReal (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) Real.pi)) = 4
  rw [hd, min_self, Real.cos_pi]
  norm_num

theorem right_angle_is_retained :
    let z := (unitLift (0 : ℝ), unitLift (Real.pi / 2))
    splitLongPairs (pointMass z) = pointMass z := by
  intro z
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hz : z ∉ ConePair.longPairs ℝ := by
    intro h
    have hlt := (ConePair.positive_mem_longPairs_iff (0, ⟨1, by norm_num⟩)
      (Real.pi / 2, ⟨1, by norm_num⟩)).mp h
    exact (lt_irrefl _ (hd ▸ hlt))
  apply splitLongPairs_eq_self_of_null
  simp [pointMass, Measure.dirac_apply' _ ConePair.measurableSet_longPairs, hz]

theorem zero_radius_ignores_label (x y : ℝ) :
    radialMarginal (Measure.dirac (x, (0 : ℝ≥0))) = 0 ∧
      halfCost (pointMass ((x, (0 : ℝ≥0)), (y, (1 : ℝ≥0)))) = 1 := by
  constructor
  · simp [radialMarginal, MeasureTheory.dirac_withDensity]
  · simp [halfCost, pointMass]

#print axioms opposite_unit_pair
#print axioms right_angle_is_retained
#print axioms zero_radius_ignores_label

end StrictAngularCutoffChecks
