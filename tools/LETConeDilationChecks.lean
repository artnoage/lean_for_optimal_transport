/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETOptimizerGraph
import EVIPaper.Found.E.LETRelaxedCosine

/-! codex. Tests of the optimizer correspondence at and across the angular cutoff,
at a genuinely varying radius, and over an empty base with nonzero cone mass. -/

namespace LETConeDilationChecks

open MeasureTheory EVIPaper EVIPaper.PhysicalCone EVIPaper.LogEntropyTransport
  EVIPaper.FiniteMeasureOps Set
open scoped ENNReal

private theorem unitAdmissible (x y : ℝ) :
    AdmissiblePlan ⟨pointMass x⟩ ⟨pointMass y⟩ (pointMass (unitLift x, unitLift y)) := by
  have he (u : ℝ) : homogeneousMarginal (Measure.dirac (unitLift u)) = Measure.dirac u := by
    rw [← Measure.map_dirac' measurable_unitLift, homogeneousMarginal_unitLift]
  constructor
  · change homogeneousMarginal ((Measure.dirac _).map Prod.fst) = _
    rw [Measure.map_dirac' measurable_fst]
    exact he x
  · change homogeneousMarginal ((Measure.dirac _).map Prod.snd) = _
    rw [Measure.map_dirac' measurable_snd]
    exact he y

private theorem dilate_atom {μ ν : FiniteMeasure ℝ} (z : PhysicalCone ℝ × PhysicalCone ℝ)
    (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (pointMass z)) :
    (dilatedActivePlan h : Measure _) = ENNReal.ofReal (matchFactor z ^ 2) •
      Measure.dirac (dilateMatchedPair z) := by
  change ((Measure.dirac z).withDensity _).map dilateMatchedPair = _
  rw [dirac_withDensity' (measurable_matchFactor.pow_const 2).ennreal_ofReal,
    Measure.map_smul _ measurable_dilateMatchedPair.aemeasurable,
    Measure.map_dirac' measurable_dilateMatchedPair]

/-- A unit pair at π/3 produces half an atom. The squared radii of its image are both two. -/
theorem acute_dilation :
    let y := Real.pi / 3
    let z := (unitLift (0 : ℝ), unitLift y)
    let h := unitAdmissible 0 y
    (dilatedActivePlan h : Measure _) = ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (dilateMatchedPair z) ∧
      radius (dilateMatchedPair z).1 ^ 2 = 2 ∧ radius (dilateMatchedPair z).2 ^ 2 = 2 := by
  intro y z h
  have hd : dist (0 : ℝ) y = y := by simp [y, Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  have hm : matchFactor z ^ 2 = 1 / 2 := by
    rw [matchFactor_sq_eq_coneMatch (0 : ℝ)]
    change 1 * 1 * Real.cos (min (dist (0 : ℝ) y) (Real.pi / 2)) = _
    rw [hd, min_eq_left (by dsimp [y]; linarith [Real.pi_pos])]
    norm_num [y, Real.cos_pi_div_three]
  have ht : 0 ≤ (matchFactor z)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨(dilate_atom z h).trans (by rw [hm]), ?_, ?_⟩ <;>
    simp only [dilateMatchedPair, radius_scale ht, z, radius_unitLift, mul_one, inv_pow, hm] <;> norm_num

/-- A physical optimal pair at the exact right angle has two positive radii.
Its dilation is zero and both units of endpoint mass appear in the relaxed cost. -/
theorem right_angle_optimizer :
    let y := Real.pi / 2
    let μ := pointMass (0 : ℝ)
    let ν := pointMass y
    let z := (unitLift (0 : ℝ), unitLift y)
    let h := unitAdmissible 0 y
    conePlanCost (pointMass z) = hkCostInf ⟨μ⟩ ⟨ν⟩ ∧ dilatedActivePlan h = 0 ∧
      relaxedConeCost μ ν (dilatedActivePlan h) = 2 := by
  intro y μ ν z h
  have hd : dist (0 : ℝ) y = Real.pi / 2 := by simp [y, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ v ∈ ({y} : Set ℝ), Real.pi / 2 ≤ dist x v := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = y)
    exact hd.ge
  let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
  have hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1 := fun π ↦
    (minimizes_iff_eq_zero_of_separated (measurableSet_singleton y) hsep μ ν
      (by simp [μ, pointMass]) (by simp [ν, pointMass]) 0).mpr rfl π.1
  have hv := (le_antisymm (le_iInf hmin) (iInf_le _ γ)).trans
    ((iInf_objective_ac_eq_hkDistance_sq μ ν).trans (hkDistance_sq _ _))
  have hinf : hkCostInf ⟨μ⟩ ⟨ν⟩ = 2 := by
    calc
      _ = objective μ ν 0 := hv.symm
      _ = _ := by rw [objective_zero]; norm_num [μ, ν, pointMass]
  have hcost : conePlanCost (pointMass z) = 2 := by
    change (∫⁻ p, PhysicalCone.cost p.1 p.2 ∂Measure.dirac z) = _
    rw [lintegral_dirac]
    change ENNReal.ofReal (1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) y) Real.pi)) = 2
    rw [hd, min_eq_left (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
    norm_num
  have hm : matchFactor z ^ 2 = 0 := by
    rw [matchFactor_sq_eq_coneMatch (0 : ℝ)]
    change 1 * 1 * Real.cos (min (dist (0 : ℝ) y) (Real.pi / 2)) = _
    simp [hd]
  have hzero : dilatedActivePlan h = 0 := FiniteMeasure.toMeasure_injective (by
    change (dilatedActivePlan h : Measure (PhysicalCone ℝ × PhysicalCone ℝ)) = 0
    simpa only [hm, ENNReal.ofReal_zero, zero_smul] using dilate_atom z h)
  exact ⟨hcost.trans hinf.symm, hzero,
    (activePlans_relaxed_optimal h (hcost.trans hinf.symm) _ (Set.mem_insert_of_mem _ rfl)).2.2.trans hinf⟩

/-- At distance π the signed integrand in (7.31b) is negative, and the matched mass is zero. -/
theorem opposite_rays :
    let z := (unitLift (0 : ℝ), unitLift Real.pi)
    physicalInteraction z = -2 ∧ matchFactor z = 0 := by
  intro z
  have hd : dist (0 : ℝ) Real.pi = Real.pi := by simp [Real.dist_eq, abs_of_nonneg Real.pi_pos.le]
  constructor
  · rw [physicalInteraction_eq_cos (0 : ℝ)]
    change 2 * 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) Real.pi) = -2
    norm_num [hd, Real.cos_pi]
  · apply sq_eq_zero_iff.mp
    rw [matchFactor_sq_eq_coneMatch (0 : ℝ)]
    change 1 * 1 * Real.cos (min (dist (0 : ℝ) Real.pi) (Real.pi / 2)) = 0
    rw [hd, min_eq_right (by linarith [Real.pi_pos]), Real.cos_pi_div_two]
    norm_num

/-- On the same base point, mixing two incoming diagonal radii gives one unit-radius
output atom. The incoming mass is two and the outgoing mass is five. -/
theorem mixed_diagonal_radii :
    let p := unitLift (0 : ℝ)
    let q := scale 2 p
    let α := pointMass (p, p) + pointMass (q, q)
    ∃ μ : FiniteMeasure ℝ, ∃ h : AdmissiblePlan ⟨μ⟩ ⟨μ⟩ α,
      conePlanCost α = hkCostInf ⟨μ⟩ ⟨μ⟩ ∧
      (dilatedActivePlan h : Measure _) = (5 : ℝ≥0∞) • Measure.dirac (p, p) := by
  intro p q α
  let δ := pointMass (0 : ℝ)
  have hq : radius q = 2 := by norm_num [q, p, radius_scale (by norm_num : (0 : ℝ) ≤ 2)]
  have hmQ : homogeneousMarginal (Measure.dirac q) = (4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) := by
    have hx := map_radial_weight_eq_homogeneous (Measure.dirac q) (0 : ℝ) measurable_id
    simp only [Measure.map_id, id_eq] at hx
    rw [← hx, dirac_withDensity, Measure.map_smul _ (measurable_baseWithDefault (0 : ℝ)).aemeasurable,
      Measure.map_dirac]
    have hb : baseWithDefault (0 : ℝ) q = 0 := by
      change baseWithDefault 0 (scale 2 (positive ((0 : ℝ), ⟨1, by norm_num⟩))) = 0
      rw [scale_positive (by norm_num : (0 : ℝ) < 2)]
      rfl
    rw [hq, hb]
    norm_num
  let η : FiniteMeasure ℝ := ⟨(4 : ℝ≥0∞) • Measure.dirac (0 : ℝ),
    ⟨by norm_num [Measure.smul_apply, smul_eq_mul]⟩⟩
  have hsecond : AdmissiblePlan ⟨η⟩ ⟨η⟩ (pointMass (q,q)) := by
    constructor
    · change homogeneousMarginal ((Measure.dirac (q,q)).map Prod.fst) = _
      rw [Measure.map_dirac' measurable_fst]
      exact hmQ
    · change homogeneousMarginal ((Measure.dirac (q,q)).map Prod.snd) = _
      rw [Measure.map_dirac' measurable_snd]
      exact hmQ
  have h : AdmissiblePlan ⟨δ + η⟩ ⟨δ + η⟩ α := (unitAdmissible 0 0).add hsecond
  refine ⟨δ + η, h, ?_, ?_⟩
  · rw [← hkDistance_sq, hkDistance_self]
    change conePlanCost (pointMass (p,p) + pointMass (q,q)) = _
    rw [conePlanCost_add]
    change (∫⁻ z, PhysicalCone.cost z.1 z.2 ∂Measure.dirac (p,p)) +
      (∫⁻ z, PhysicalCone.cost z.1 z.2 ∂Measure.dirac (q,q)) = _
    simp [PhysicalCone.cost, ← dist_sq]
  · have hf (u : PhysicalCone ℝ) : matchFactor (u,u) = radius u := by
      have hs := matchFactor_sq_eq_coneMatch (0 : ℝ) (u,u)
      simp [coneMatch, matchedWeight, basePair, min_eq_left Real.pi_div_two_pos.le] at hs
      nlinarith [Real.sqrt_nonneg ((radius u ^ 2 + radius u ^ 2 - halfCostSq u u) / 2),
        radius_nonneg u, show 0 ≤ matchFactor (u,u) from Real.sqrt_nonneg _]
    have hp : matchFactor (p,p) = 1 := (hf p).trans (radius_unitLift _)
    have hq' := (hf q).trans hq
    have hpair : dilateMatchedPair (q,q) = (p,p) := by
      simp [dilateMatchedPair, hq', q, scale_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2)]
    change (((Measure.dirac (p,p) + Measure.dirac (q,q)).withDensity _).map dilateMatchedPair) = _
    rw [withDensity_add_measure, Measure.map_add _ _ measurable_dilateMatchedPair]
    simp only [dirac_withDensity, hp, hq', Measure.map_smul _ measurable_dilateMatchedPair.aemeasurable,
      Measure.map_dirac, hpair]
    norm_num [dilateMatchedPair, hp]
    simpa only [add_smul, one_smul] using
      congrArg (fun t : ℝ≥0∞ ↦ t • Measure.dirac (p,p)) (by norm_num : (1 : ℝ≥0∞) + 4 = 5)

/-- An empty base still has a cone apex. One unit of mass there vanishes under dilation. -/
theorem empty_apex_atom {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsEmpty X] :
    let z := ((apex : PhysicalCone X), (apex : PhysicalCone X))
    ∃ h : AdmissiblePlan (⟨0⟩ : HKMeasure X) ⟨0⟩ (pointMass z),
      dilatedActivePlan h = 0 ∧ (pointMass z : Measure (PhysicalCone X × PhysicalCone X)) univ = 1 := by
  intro z
  have h : AdmissiblePlan (⟨0⟩ : HKMeasure X) ⟨0⟩ (pointMass z) := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨h, FiniteMeasure.toMeasure_injective ?_, by simp [pointMass]⟩
  change ((Measure.dirac z).withDensity _).map dilateMatchedPair = 0
  rw [dirac_withDensity' (measurable_matchFactor.pow_const 2).ennreal_ofReal]
  simp [z, matchFactor, halfCostSq]

#print axioms acute_dilation
#print axioms right_angle_optimizer
#print axioms opposite_rays
#print axioms mixed_diagonal_radii
#print axioms empty_apex_atom

end LETConeDilationChecks
