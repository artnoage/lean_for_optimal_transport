/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.PlanSplitting
import EVIPaper.Found.E.FarCut

/-! codex. Endpoint and sharp support checks for splitting optimal cone plans. -/

namespace PlanSplittingChecks

open EVIPaper PhysicalCone MeasureTheory Set

theorem empty_target {X : Type*} : ConePair.targetOver (∅ : Set X) = ∅ := by
  simp [ConePair.targetOver]

theorem apex_in_complement {X : Type*} (p : PhysicalCone X) (F : Set X) :
    (p, apex) ∈ (ConePair.targetOver F)ᶜ := by
  simp [ConePair.targetOver, positive, apex]

theorem positive_target {X : Type*} (p : PhysicalCone X) (q : X × Ioi (0 : ℝ)) (F : Set X) :
    (p, positive q) ∈ ConePair.targetOver F ↔ q.1 ∈ F := by
  change positive q ∈ positive '' (Prod.fst ⁻¹' F : Set (X × Ioi (0 : ℝ))) ↔ _
  constructor
  · rintro ⟨s, hs, heq⟩
    have h : s = q := Sum.inr.inj (congrArg PhysicalCone.raw heq)
    exact h ▸ hs
  · intro h
    exact ⟨q, h, rfl⟩

theorem full_positive_target {X : Type*} (p : PhysicalCone X) (q : X × Ioi (0 : ℝ)) :
    (p, positive q) ∈ ConePair.targetOver univ :=
  (positive_target p q univ).mpr (mem_univ _)

private noncomputable def atom (x : ℝ) : HKMeasure ℝ := ⟨⟨Measure.dirac x, inferInstance⟩⟩

private noncomputable def unitPair (x y : ℝ) : FiniteMeasure (PhysicalCone ℝ × PhysicalCone ℝ) :=
  ⟨Measure.dirac (unitLift x, unitLift y), inferInstance⟩

private theorem unitPair_admissible (x y : ℝ) : AdmissiblePlan (atom x) (atom y) (unitPair x y) := by
  have hm (z : ℝ) : homogeneousMarginal (Measure.dirac (unitLift z)) = Measure.dirac z := by
    rw [← Measure.map_dirac' measurable_unitLift z, homogeneousMarginal_unitLift]
  constructor
  · simpa only [homogeneousMarginalAt, ite_true, unitPair, atom, FiniteMeasure.toMeasure_mk,
      Measure.map_dirac' measurable_fst]
      using hm x
  · simpa only [homogeneousMarginalAt, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      unitPair, atom, FiniteMeasure.toMeasure_mk, Measure.map_dirac' measurable_snd] using hm y

/-- At the cutoff a single optimal cone pair can put the entire restricted
source outside the open π/2-ball of the target. -/
theorem right_angle :
    let y := Real.pi / 2
    let α := unitPair 0 y
    AdmissiblePlan (atom 0) (atom y) α ∧ conePlanCost α = hkCostInf (atom 0) (atom y) ∧
      homogeneousMarginalAt 0 (α.restrict (ConePair.targetOver {y})) (Metric.ball y (Real.pi / 2))ᶜ = 1 := by
  dsimp only
  let y := Real.pi / 2
  have hd : dist (0 : ℝ) y = Real.pi / 2 := by
    simp [Real.dist_eq, y, abs_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)]
  have hs : ∀ a ∈ ({0} : Set ℝ), ∀ b ∈ ({y} : Set ℝ), Real.pi / 2 ≤ dist a b := by
    rintro a (rfl : a = 0) b (rfl : b = y)
    exact hd.ge
  have hd2 := hkDistance_sq_of_separated (measurableSet_singleton 0) (measurableSet_singleton y)
    hs (atom 0) (atom y) (by simp [atom]) (by simp [atom])
  have hcost : conePlanCost (unitPair 0 y) = ENNReal.ofReal (2 : ℝ) := by
    change ∫⁻ p, cost p.1 p.2 ∂Measure.dirac (unitLift (0 : ℝ), unitLift y) = _
    rw [lintegral_dirac' _ measurable_cost]
    change ENNReal.ofReal (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) y) Real.pi)) = _
    rw [hd, min_eq_left (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
    norm_num
  have hmem : (unitLift (0 : ℝ), unitLift y) ∈ ConePair.targetOver {y} :=
    (positive_target _ (y, ⟨1, by norm_num⟩) _).mpr (mem_singleton y)
  have hrestrict : (unitPair 0 y).restrict (ConePair.targetOver {y}) = unitPair 0 y := by
    classical
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.restrict_measure_eq]
    change (Measure.dirac _).restrict _ = Measure.dirac _
    rw [restrict_dirac' (ConePair.measurableSet_targetOver (measurableSet_singleton y)),
      ite_eq_left hmem]
  refine ⟨unitPair_admissible 0 y, ?_, ?_⟩
  · rw [hcost, ← hkDistance_sq, hd2]
    norm_num [atom]
  · rw [hrestrict, (unitPair_admissible 0 y).1]
    apply Measure.dirac_apply_of_mem
    exact fun h ↦ (lt_irrefl _) (hd ▸ Metric.mem_ball.mp h)

#print axioms empty_target
#print axioms apex_in_complement
#print axioms positive_target
#print axioms full_positive_target
#print axioms right_angle

end PlanSplittingChecks
