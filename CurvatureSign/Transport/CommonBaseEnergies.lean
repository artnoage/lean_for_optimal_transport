module

public import CurvatureSign.Transport.CommonBaseComparison
public import CurvatureSign.Transport.ParticleEnergies

/-!
# Potential and interaction inequalities on the common-base curve

The potential uses one particle. The interaction uses an independent copy
and the actual squared-sum distance on their product, which gives twice
the expected squared endpoint displacement.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

/-- On the independent square, the expected sum of two copies of a cost
equals twice the expectation under the original probability law. -/
theorem integral_independent_cost {Ω : Type*} [MeasurableSpace Ω] (m : ProbabilityMeasure Ω)
    {c : Ω → ℝ} (I : Integrable c (m : Measure Ω)) :
    ∫ p, c p.1 + c p.2 ∂((m : Measure Ω).prod (m : Measure Ω)) =
      2*(∫ x, c x ∂(m : Measure Ω)) := by
  rw [integral_add (I.comp_fst (m : Measure Ω)) (I.comp_snd (m : Measure Ω)),
    integral_fun_fst,integral_fun_snd]
  simp [two_mul]

namespace CommonBasePlan

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y]
variable {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) (C : CAT0On (univ : Set Y))

/-- The expected potential along the curve retains the cost of the same
two endpoint particles that appear in the anchor inequality. -/
theorem potential_atTime {V : Y → EReal} {lam : ℝ} (mV : Measurable V) (hc : MSConvex V lam)
    (o : Y) (c : ℝ) (hV : ∀ y, ((-(c*(1+dist y o^2)) : ℝ) : EReal) ≤ V y)
    (h₀ : potentialEnergy V μ₀ ≠ ⊤) (h₁ : potentialEnergy V μ₁ ≠ ⊤) (t : unitInterval) :
    potentialEnergy V (P.atTime C t) ≤ (((1-(t:ℝ))*(potentialEnergy V μ₀).toReal+
      (t:ℝ)*(potentialEnergy V μ₁).toReal-lam/2*(t:ℝ)*(1-(t:ℝ))*P.modelCost : ℝ) : EReal) := by
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have M₀ : HasFiniteMoment 2 ((P.law.map x : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have M₁ : HasFiniteMoment 2 ((P.law.map y : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have E₀ := potentialEnergy_of_map mV P.law hx P.map_left
  have E₁ := potentialEnergy_of_map mV P.law hy P.map_right
  rw [E₀] at h₀
  rw [E₁] at h₁
  rw [potentialEnergy_of_map mV P.law (measurable_particlePoint C t) rfl,E₀,E₁]
  apply integrate_chord_inequality (mV.comp hx) (mV.comp hy)
    (potential_minorant_of_map o c hV P.law hx M₀) (potential_minorant_of_map o c hV P.law hy M₁)
    h₀ h₁ (integrable_mapped_distance P.law hx hy M₀ M₁)
  intro p h₀p h₁p
  exact cat0_energy_on_chord C hc (lt_top_iff_ne_top.mpr h₀p) (lt_top_iff_ne_top.mpr h₁p)
    (baseChord_between (x p) (y p)) t.2

/-- The unscaled interaction has cost 2Q on the independent square. Its
coefficient in the full energy is one half. -/
theorem interaction_atTime {K : WithLp 2 (Y × Y) → EReal} {lam : ℝ}
    (mK : Measurable (fun p : Y × Y ↦ K (WithLp.toLp 2 p))) (hc : MSConvex K lam)
    (o : Y) (c : ℝ)
    (hK : ∀ y z, ((-(c*(1+dist y o^2+dist z o^2)) : ℝ) : EReal) ≤ K (WithLp.toLp 2 (y,z)))
    (h₀ : interactionIntegral K μ₀ ≠ ⊤) (h₁ : interactionIntegral K μ₁ ≠ ⊤) (t : unitInterval) :
    interactionIntegral K (P.atTime C t) ≤ (((1-(t:ℝ))*(interactionIntegral K μ₀).toReal+
      (t:ℝ)*(interactionIntegral K μ₁).toReal-lam/2*(t:ℝ)*(1-(t:ℝ))*(2*P.modelCost) : ℝ) : EReal) := by
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have M₀ : HasFiniteMoment 2 ((P.law.map x : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have M₁ : HasFiniteMoment 2 ((P.law.map y : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have E₀ := interactionIntegral_of_map mK P.law hx P.map_left
  have E₁ := interactionIntegral_of_map mK P.law hy P.map_right
  rw [E₀] at h₀
  rw [E₁] at h₁
  have I := integrable_mapped_distance P.law hx hy M₀ M₁
  have cost_eq : (∫ p, dist (x p.1) (y p.1)^2 + dist (x p.2) (y p.2)^2
      ∂(P.law.toMeasure.prod P.law.toMeasure)) = 2*P.modelCost := integral_independent_cost P.law I
  rw [interactionIntegral_of_map mK P.law (measurable_particlePoint C t) rfl,E₀,E₁,← cost_eq]
  apply integrate_chord_inequality (mK.comp (hx.prodMap hx)) (mK.comp (hy.prodMap hy))
    (interaction_minorant_of_map o c hK P.law hx M₀) (interaction_minorant_of_map o c hK P.law hy M₁)
    h₀ h₁ ((I.comp_fst P.law.toMeasure).add (I.comp_snd P.law.toMeasure))
  intro p h₀p h₁p
  exact product_energy_on_chord C hc
    (p := WithLp.toLp 2 (x p.1,x p.2)) (q := WithLp.toLp 2 (y p.1,y p.2))
    (lt_top_iff_ne_top.mpr h₀p) (lt_top_iff_ne_top.mpr h₁p) t.2

end CommonBasePlan

end CurvatureSign.Transport

