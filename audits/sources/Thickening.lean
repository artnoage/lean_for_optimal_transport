/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

/-! Author: codex. A counterexample to LaM19 (4.2), with the printed universal quantifier. -/

namespace Codex.LaM19
open MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable section

/-- Logarithmic entropy–transport (3.3) on the line, with both marginals and cutoff cost. -/
def cost (ℓ : ℝ) (μ : Measure ℝ) (η : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  klDiv (η.map Prod.fst) μ + klDiv (η.map Prod.snd) μ +
    ∫⁻ z, if ℓ * dist z.1 z.2 < Real.pi / 2 then
      ENNReal.ofReal (-2 * Real.log (Real.cos (ℓ * dist z.1 z.2))) else ⊤ ∂η

theorem two_atom_counterexample (ℓ : ℝ) (hℓ : 0 < ℓ) :
    let b := Real.pi / (2 * ℓ)
    let A : Set ℝ := {0, 4 * b}
    let common := {y : ℝ | ∀ x ∈ A, dist x y ≤ b}
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac (4 * b)
    let η : Measure (ℝ × ℝ) := Measure.dirac (0, 0) + Measure.dirac (4 * b, 4 * b)
    IsFiniteMeasure μ ∧ IsFiniteMeasure η ∧ η.map Prod.fst = μ ∧ η.map Prod.snd = μ ∧
      cost ℓ μ η = 0 ∧ (∀ ζ : Measure (ℝ × ℝ), cost ℓ μ η ≤ cost ℓ μ ζ) ∧
      common = ∅ ∧ η.real (A ×ˢ univ) = 2 ∧
      ∀ μ₀' μ₁' : Measure ℝ,
        ¬ η.real (A ×ˢ univ) ≤ Real.sqrt (μ₀'.real A * μ₁'.real common) := by
  intro b A common μ η
  have hb : 0 < b := div_pos Real.pi_pos (by positivity)
  have hfst : η.map Prod.fst = μ := by
    dsimp only [η, μ]
    rw [Measure.map_add _ _ measurable_fst, Measure.map_dirac' measurable_fst,
      Measure.map_dirac' measurable_fst]
  have hsnd : η.map Prod.snd = μ := by
    dsimp only [η, μ]
    rw [Measure.map_add _ _ measurable_snd, Measure.map_dirac' measurable_snd,
      Measure.map_dirac' measurable_snd]
  have hπ : 0 < Real.pi / 2 := by positivity
  have hcost : cost ℓ μ η = 0 := by
    rw [cost, hfst, hsnd, klDiv_self, add_zero, zero_add]
    simp [η, lintegral_add_measure, hπ]
  have hempty : common = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have h₀ := hy 0 (by simp [A])
    have h₁ := hy (4 * b) (by simp [A])
    have hsep : dist (0 : ℝ) (4 * b) = 4 * b := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have htriangle := dist_triangle (0 : ℝ) y (4 * b)
    rw [hsep, dist_comm y (4 * b)] at htriangle
    linarith
  have hmass : η.real (A ×ˢ univ) = 2 := by
    norm_num [η, A, Measure.real, Measure.dirac_apply]
  refine ⟨inferInstance, inferInstance, hfst, hsnd, hcost, fun ζ ↦ hcost ▸ bot_le,
    hempty, hmass, ?_⟩
  intro μ₀' μ₁'
  simp [hmass, hempty]

#print axioms two_atom_counterexample
end
end Codex.LaM19
