/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETRadial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! codex. Diffuse, crossed, and degenerate plans for the proportional-endpoint LET result. -/

namespace LETRadialChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal NNReal

private noncomputable def uniformUnit : FiniteMeasure ℝ :=
  ⟨volume.restrict (Icc (0 : ℝ) 1), isFiniteMeasure_restrict.mpr (by simp)⟩

/-- The uniform measures of masses four and nine have minimum one. Their unique
plan is six times the diagonal pushforward of Lebesgue measure on the unit interval. -/
theorem diffuse_four_nine :
    let J := objective ((4 : ℝ≥0) • uniformUnit) ((9 : ℝ≥0) • uniformUnit)
    IsLeast (range J) 1 ∧ ∀ γ, (∀ π, J γ ≤ J π) ↔
      γ = (6 : ℝ≥0) • uniformUnit.map (fun x : ℝ ↦ (x, x)) := by
  dsimp only
  have hm : ((uniformUnit : FiniteMeasure ℝ) : Measure ℝ) univ = 1 := by simp [uniformUnit]
  constructor
  · have h := isLeast_objective_on_ray (HKMeasure.mk uniformUnit) 2 3
    norm_num [HKMeasure.scaleRadius, hm] at h
    exact h
  · intro γ
    convert minimizes_iff_eq_scaled_diagonal uniformUnit 2 3 γ using 1 <;> norm_num

/-- Swapping two nearby unit atoms keeps both marginals correct and incurs strictly
positive, finite cost. The diagonal competitor has zero cost. -/
theorem crossed_nearby :
    let μ : FiniteMeasure ℝ := pointMass 0 + pointMass 1
    let γ : FiniteMeasure (ℝ × ℝ) := pointMass (0, 1) + pointMass (1, 0)
    (γ : Measure (ℝ × ℝ)).fst = (μ : Measure ℝ) ∧
    (γ : Measure (ℝ × ℝ)).snd = (μ : Measure ℝ) ∧
    0 < objective μ μ γ ∧ objective μ μ γ < ⊤ ∧
    objective μ μ (μ.map (fun x ↦ (x, x))) = 0 := by
  intro μ γ
  have hf : (γ : Measure (ℝ × ℝ)).fst = (μ : Measure ℝ) := by
    change (Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac (1, 0)).map Prod.fst =
      Measure.dirac 0 + Measure.dirac 1
    simp [Measure.map_add, measurable_fst, Measure.map_dirac']
  have hs : (γ : Measure (ℝ × ℝ)).snd = (μ : Measure ℝ) := by
    change (Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac (1, 0)).map Prod.snd =
      Measure.dirac 0 + Measure.dirac 1
    simp [Measure.map_add, measurable_snd, Measure.map_dirac', add_comm]
  have hv : objective μ μ γ = cost ((0 : ℝ), 1) + cost ((1 : ℝ), 0) := by
    rw [objective, hf, hs]
    simp only [InformationTheory.klDiv_self, zero_add]
    change (∫⁻ z, cost z ∂(Measure.dirac ((0 : ℝ), (1 : ℝ)) + Measure.dirac (1, 0))) = _
    simp [lintegral_add_measure]
  have hp : cost ((0 : ℝ), 1) ≠ 0 := fun h ↦ zero_ne_one ((cost_eq_zero_iff _).mp h)
  have hd : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine ⟨hf, hs, ?_, ?_, objective_diagonal μ⟩
  · rw [hv]
    exact lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp) le_self_add
  · rw [hv]
    simp [cost, hd]

/-- A vanishing radius gives the zero optimizer, regardless of the other radius. -/
theorem vanishing_radius {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : FiniteMeasure X) (s : ℝ≥0)
    (γ : FiniteMeasure (X × X)) :
    (∀ π, objective 0 (s ^ 2 • μ) γ ≤ objective 0 (s ^ 2 • μ) π) ↔ γ = 0 := by
  simpa using minimizes_iff_eq_scaled_diagonal μ 0 s γ

/-- With zero underlying mass the minimum vanishes even for two distinct positive radii. -/
theorem zero_mass :
    IsLeast (range (objective ((4 : ℝ≥0) • (0 : FiniteMeasure ℝ)) ((9 : ℝ≥0) • 0))) 0 := by
  simpa [HKMeasure.scaleRadius] using isLeast_objective_on_ray (HKMeasure.mk (0 : FiniteMeasure ℝ)) 2 3

#print axioms diffuse_four_nine
#print axioms crossed_nearby
#print axioms vanishing_radius
#print axioms zero_mass

end LETRadialChecks
