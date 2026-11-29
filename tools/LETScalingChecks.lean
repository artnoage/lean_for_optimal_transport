/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETScaling

/-! codex. Concrete tests of the change of scale for ordinary LET plans. -/

namespace LETScalingChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal NNReal

private theorem diagonal_zero (x : ℝ) :
    objective (pointMass x) (pointMass x) (pointMass (x, x)) = 0 := by
  have hfst : (Measure.dirac (x, x)).fst = Measure.dirac x := Measure.map_dirac' measurable_fst _
  have hsnd : (Measure.dirac (x, x)).snd = Measure.dirac x := Measure.map_dirac' measurable_snd _
  simp [objective, pointMass, hfst, hsnd, cost, Real.pi_pos]

/-- Endpoints of masses four and nine at one site have a minimizing plan of mass six
and minimum value one. Every other finite plan is among the competitors. -/
theorem four_and_nine (x : ℝ) :
    let μ := (4 : ℝ≥0) • pointMass x
    let ν := (9 : ℝ≥0) • pointMass x
    let γ := (6 : ℝ≥0) • pointMass (x, x)
    objective μ ν γ = 1 ∧ ∀ π, objective μ ν γ ≤ objective μ ν π := by
  dsimp only
  have hmin (π) : objective (pointMass x) (pointMass x) (pointMass (x, x)) ≤
      objective (pointMass x) (pointMass x) π := by rw [diagonal_zero]; exact bot_le
  constructor
  · have h := objective_scale (pointMass x) (pointMass x) (pointMass (x, x)) 2 3
    rw [diagonal_zero] at h
    have hm : ((pointMass x : FiniteMeasure ℝ) : Measure ℝ) univ = 1 := by simp [pointMass]
    norm_num [hm] at h
    rw [show (13 : ℝ≥0∞) = 1 + 12 by norm_num] at h
    exact WithTop.add_right_cancel (show (12 : ℝ≥0∞) ≠ ⊤ by norm_num) h
  · convert minimizes_scale hmin 2 3 using 1
    norm_num

/-- A plan that transports a unit exactly π/2 still has infinite cost after positive
unequal scaling, even when both original marginals equal their endpoints. -/
theorem right_angle_positive :
    let y := Real.pi / 2
    objective ((4 : ℝ≥0) • pointMass (0 : ℝ)) ((9 : ℝ≥0) • pointMass y)
      ((6 : ℝ≥0) • pointMass (0, y)) = ⊤ := by
  dsimp only
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  have hc : cost ((0 : ℝ), Real.pi / 2) = ⊤ := by simp [cost, hd]
  have h := objective_scale (pointMass (0 : ℝ)) (pointMass (Real.pi / 2))
    (pointMass ((0 : ℝ), Real.pi / 2)) 2 3
  have htop : objective (pointMass (0 : ℝ)) (pointMass (Real.pi / 2))
      (pointMass ((0 : ℝ), Real.pi / 2)) = ⊤ := by
    unfold objective
    change _ + (∫⁻ z, cost z ∂Measure.dirac ((0 : ℝ), Real.pi / 2)) = ⊤
    rw [lintegral_dirac, hc, add_top]
  rw [htop] at h
  have hm (x : ℝ) : ((pointMass x : FiniteMeasure ℝ) : Measure ℝ) univ = 1 := by simp [pointMass]
  norm_num [hm, ENNReal.add_eq_top] at h
  exact h

/-- A singular first marginal also gives an infinite objective under unequal positive
scaling, even though the plan stays at one site and its transport cost is zero. -/
theorem singular_marginal_positive :
    objective ((4 : ℝ≥0) • pointMass (0 : ℝ)) ((9 : ℝ≥0) • pointMass (1 : ℝ))
      ((6 : ℝ≥0) • pointMass ((1 : ℝ), 1)) = ⊤ := by
  have hfst : (Measure.dirac ((1 : ℝ), (1 : ℝ))).fst = Measure.dirac 1 :=
    Measure.map_dirac' measurable_fst _
  have hac : ¬ (Measure.dirac (1 : ℝ)) ≪ Measure.dirac 0 := by
    intro h
    have hz := h (s := {1}) (show Measure.dirac (0 : ℝ) {1} = 0 by simp)
    simp at hz
  have htop : objective (pointMass (0 : ℝ)) (pointMass 1) (pointMass ((1 : ℝ), 1)) = ⊤ := by
    simp [objective, pointMass, hfst, InformationTheory.klDiv_of_not_ac hac]
  have h := objective_scale (pointMass (0 : ℝ)) (pointMass 1) (pointMass ((1 : ℝ), 1)) 2 3
  rw [htop] at h
  have hm (x : ℝ) : ((pointMass x : FiniteMeasure ℝ) : Measure ℝ) univ = 1 := by simp [pointMass]
  norm_num [hm, ENNReal.add_eq_top] at h
  exact h

/-- Putting either radius to zero erases even the right-angle plan. The surviving
atom sets the finite value on that side; putting both radii to zero gives value zero. -/
theorem zero_radii (x : ℝ) :
    let γ := pointMass (x, x + Real.pi / 2)
    objective 0 ((9 : ℝ≥0) • pointMass x) ((0 * 3 : ℝ≥0) • γ) = 9 ∧
    objective ((4 : ℝ≥0) • pointMass x) 0 ((2 * 0 : ℝ≥0) • γ) = 4 ∧
    objective (0 : FiniteMeasure ℝ) 0 ((0 * 0 : ℝ≥0) • γ) = 0 := by
  dsimp only
  simp only [zero_mul, mul_zero, zero_smul, objective_zero, FiniteMeasure.toMeasure_smul]
  simp [pointMass, Measure.smul_apply]

/-- At a zero endpoint the nonzero unit plan has infinite objective, while the
zero plan uniquely attains the cone infimum. -/
theorem zero_endpoint_competitor (x : ℝ) :
    objective 0 (pointMass x) (pointMass (x, x)) = ⊤ ∧
    IsLeast (range (objective 0 (pointMass x))) (hkCostInf ⟨0⟩ ⟨pointMass x⟩) ∧
    (∀ γ : FiniteMeasure (ℝ × ℝ),
      (∀ π, objective 0 (pointMass x) γ ≤ objective 0 (pointMass x) π) ↔ γ = 0) := by
  refine ⟨objective_eq_top_of_zero_endpoint (Or.inl rfl) ?_,
    isLeast_hkCostInf_of_zero_endpoint _ _ (Or.inl rfl),
    minimizes_iff_eq_zero_of_zero_endpoint (Or.inl rfl)⟩
  intro h
  have hm := congrArg (fun γ : FiniteMeasure (ℝ × ℝ) ↦ (γ : Measure (ℝ × ℝ)) univ) h
  simp [pointMass] at hm

#print axioms four_and_nine
#print axioms right_angle_positive
#print axioms singular_marginal_positive
#print axioms zero_radii
#print axioms zero_endpoint_competitor

end LETScalingChecks
