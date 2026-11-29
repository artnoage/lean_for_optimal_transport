module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.BallMassBounds
public import EVIPaper.Found.E.LETBallDensityLower
public import EVIPaper.Found.E.LETBallDensityContact

/-! codex. Quantitative marginal-density and displacement bounds for every ordinary
LET optimum between measures in the one-sided ball class. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set

/-- The lower density determined by the ball radius, ball-mass floor, and total-mass cap. -/
noncomputable def ballDensityLower (r c M : ℝ) : ℝ := Real.cos r ^ 2 * c / M

theorem ballDensityLower_pos {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2)
    (hc : 0 < c) (hM : 0 < M) : 0 < ballDensityLower r c M := by
  have hcos := Real.cos_pos_of_mem_Ioo
    (show r ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans_lt hr, hrπ⟩)
  exact div_pos (mul_pos (sq_pos_of_pos hcos) hc) hM

theorem ballDensityLower_le_one {r c M : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) (hM : 0 < M) :
    ballDensityLower r c M ≤ 1 := by
  have hs : Real.cos r ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq r, sq_nonneg (Real.sin r)]
  apply (div_le_iff₀ hM).mpr
  simpa using (mul_le_mul_of_nonneg_right hs hc).trans (mul_le_mul_of_nonneg_left hcM zero_le_one)

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- Bounds for the original endpoint measures and their ordinary optimal plan. -/
structure OptimalDensityBounds (η : OrdinaryPlan μ ν) (C : ℝ) : Prop where
  source_density : ∀ᵐ x ∂μ.toMeasure, (η.1.toMeasure.fst.rnDeriv μ x).toReal ∈ Icc C C⁻¹
  target_density : ∀ᵐ y ∂ν.toMeasure, (η.1.toMeasure.snd.rnDeriv ν y).toReal ∈ Icc C C⁻¹
  source_ac : μ.toMeasure ≪ η.1.toMeasure.fst
  target_ac : ν.toMeasure ≪ η.1.toMeasure.snd
  displacement : ∀ᵐ z ∂η.1.toMeasure, dist z.1 z.2 ≤ Real.arccos C

/-- The one-sided class bounds all ordinary optima, with ball centers restricted to a
set containing the two endpoint supports. -/
theorem optimalDensityBounds_of_ballMass (η : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν π.1)
    {S : Set X} {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) (hc : 0 < c) (hM : 0 < M)
    (hμ : BallMassBoundsOn μ.toMeasure S r c M) (hν : BallMassBoundsOn ν.toMeasure S r c M)
    (sμ : μ.toMeasure.support ⊆ S) (sν : ν.toMeasure.support ⊆ S) :
    OptimalDensityBounds η (ballDensityLower r c M) := by
  obtain ⟨h₀, h₁⟩ := ae_rnDeriv_lower_of_minimizes_ball η hmin hr hrπ hM hμ.mass_le hν.mass_le
    (fun y hy ↦ hμ.le_ball y (sν hy)) (fun x hx ↦ hν.le_ball x (sμ hx))
  obtain ⟨a₀, a₁, b₀, b₁, hd⟩ := density_upper_displacement_of_lower η hmin
    (ballDensityLower_pos hr hrπ hc hM) h₀ h₁
  exact ⟨h₀.and b₀, h₁.and b₁, a₀, a₁, hd⟩

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The conclusions needed by the two-time characteristic estimate, including absence
of the original endpoints' singular parts relative to the plan marginals. -/
theorem OptimalDensityBounds.zeroResiduals_displacement {η : OrdinaryPlan μ ν} {C : ℝ}
    (h : OptimalDensityBounds η C) :
    μ.toMeasure.singularPart η.1.toMeasure.fst = 0 ∧ ν.toMeasure.singularPart η.1.toMeasure.snd = 0 ∧
      ∀ᵐ z ∂η.1.toMeasure, dist z.1 z.2 ≤ Real.arccos C :=
  ⟨Measure.singularPart_eq_zero_of_ac h.source_ac, Measure.singularPart_eq_zero_of_ac h.target_ac,
    h.displacement⟩

end EVIPaper.LogEntropyTransport
