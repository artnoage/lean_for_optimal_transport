/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETFromCone

/-! codex. Explicit ordinary plans at a short angle, the cutoff and the apex. -/

namespace LETFromConeChecks

open EVIPaper EVIPaper.PhysicalCone EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport
  MeasureTheory InformationTheory
open scoped ENNReal

private theorem unitPairAdmissible (x y : ℝ) :
    AdmissiblePlan ⟨pointMass x⟩ ⟨pointMass y⟩ (pointMass (unitLift x, unitLift y)) := by
  have hm (a : ℝ) : homogeneousMarginal (Measure.dirac (unitLift a)) = Measure.dirac a := by
    rw [← Measure.map_dirac' measurable_unitLift, homogeneousMarginal_unitLift]
  constructor
  · change homogeneousMarginal ((Measure.dirac (unitLift x, unitLift y)).map Prod.fst) = Measure.dirac x
    rw [Measure.map_dirac' measurable_fst]
    exact hm x
  · change homogeneousMarginal ((Measure.dirac (unitLift x, unitLift y)).map Prod.snd) = Measure.dirac y
    rw [Measure.map_dirac' measurable_snd]
    exact hm y

private theorem entropyAtom (x t : ℝ) (ht : 0 ≤ t) :
    klDiv (ENNReal.ofReal t • Measure.dirac x) (Measure.dirac x) = weightedEntropy 1 t := by
  have hf (c : ℝ) : IsFiniteMeasure ((Measure.dirac x).withDensity (fun _ ↦ ENNReal.ofReal c)) := by
    constructor
    simp [withDensity_const, Measure.smul_apply, smul_eq_mul]
  have h := klDiv_withDensity_weights (Measure.dirac x) (u := fun _ ↦ 1) (t := fun _ ↦ t)
    measurable_const measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ ht) (fun _ ↦ by norm_num)
  simpa [withDensity_const] using h

/-- For two ordinary unit atoms on the line, projection gives a single atom
of the prescribed mass, and its ordinary objective equals the cone-pair cost. -/
theorem unit_pair (o x y : ℝ) :
    let t := matchedWeight 1 1 (x, y)
    let γ := planOfCone o (unitPairAdmissible x y)
    (γ : Measure (ℝ × ℝ)) = ENNReal.ofReal t • Measure.dirac (x, y) ∧
      objective (pointMass x) (pointMass y) γ = ENNReal.ofReal (2 - 2 * t) := by
  intro t γ
  have hb := measurable_basePair o
  have hm : (γ : Measure (ℝ × ℝ)) = ENNReal.ofReal t • Measure.dirac (x, y) := by
    change ((Measure.dirac (unitLift x, unitLift y)).withDensity
      (fun p ↦ ENNReal.ofReal (coneMatch o p))).map (basePair o) = _
    rw [dirac_withDensity' (measurable_coneMatch o).ennreal_ofReal, Measure.map_smul _ hb.aemeasurable,
      Measure.map_dirac' hb]
    rfl
  have ht : 0 ≤ t := matchedWeight_nonneg zero_le_one zero_le_one _
  refine ⟨hm, ?_⟩
  rw [objective, hm]
  change klDiv ((ENNReal.ofReal t • Measure.dirac (x,y)).map Prod.fst) (Measure.dirac x) +
      klDiv ((ENNReal.ofReal t • Measure.dirac (x,y)).map Prod.snd) (Measure.dirac y) + _ = _
  rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd, entropyAtom x t ht,
    entropyAtom y t ht, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  simpa only [one_pow, one_add_one_eq_two] using weightedEntropy_add_cost zero_le_one zero_le_one (x,y)

/-- At π/3 the projected mass is one half and its exact ordinary objective is one. -/
theorem below_cutoff (o : ℝ) :
    let γ := planOfCone o (unitPairAdmissible 0 (Real.pi / 3))
    (γ : Measure (ℝ × ℝ)) = ENNReal.ofReal (1 / 2) • Measure.dirac (0, Real.pi / 3) ∧
      objective (pointMass 0) (pointMass (Real.pi / 3)) γ = 1 := by
  have hd : dist (0 : ℝ) (Real.pi / 3) = Real.pi / 3 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  have hnear : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simpa [matchedWeight, hd, min_eq_left hnear, Real.cos_pi_div_three, show (2 : ℝ) - 1 = 1 by norm_num]
    using unit_pair o 0 (Real.pi / 3)

/-- At π/2 the projected plan vanishes and the two endpoint entropies sum to two. -/
theorem cutoff (o : ℝ) :
    let γ := planOfCone o (unitPairAdmissible 0 (Real.pi / 2))
    γ = 0 ∧ objective (pointMass 0) (pointMass (Real.pi / 2)) γ = 2 ∧
      EVIPaper.LogEntropyTransport.cost (0, Real.pi / 2) = ⊤ := by
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  obtain ⟨hm, hj⟩ := unit_pair o 0 (Real.pi / 2)
  rw [matchedWeight_of_far 1 1 hd.ge] at hm hj
  exact ⟨FiniteMeasure.toMeasure_injective (by simpa using hm), by simpa using hj,
    by simp [EVIPaper.LogEntropyTransport.cost, hd]⟩

/-- On an apex leg the arbitrary base coordinate has zero matched mass. -/
theorem apex_leg (o : ℝ) (p : PhysicalCone ℝ) :
    coneMatch o (apex, p) = 0 ∧ coneMatch o (p, apex) = 0 ∧
      halfCostSq apex p = radius p ^ 2 ∧ halfCostSq p apex = radius p ^ 2 := by
  simp [coneMatch, matchedWeight, halfCostSq]

/-- An empty base needs no choice of a default coordinate. -/
theorem empty_base :
    (⨅ γ, objective (0 : FiniteMeasure Empty) 0 γ) = 0 := by
  refine le_antisymm ?_ bot_le
  simpa [hkDistance_self] using iInf_objective_le_hkDistance_sq (0 : FiniteMeasure Empty) 0

#print axioms unit_pair
#print axioms below_cutoff
#print axioms cutoff
#print axioms apex_leg
#print axioms empty_base

end LETFromConeChecks
