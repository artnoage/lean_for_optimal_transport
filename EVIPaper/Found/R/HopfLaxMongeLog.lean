module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.LETLogTransformFactors

/-! codex. Logarithmic coordinates of LMS23 (5.3) at an arbitrary positive
time step. They retain the logarithmic poles at zero or infinite density. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory
open scoped ENNReal

/-- The logarithmic source potential of a real Hopf–Lax value. -/
noncomputable def stepSourceLog (τ a : ℝ) : EReal :=
  if 0 < 1 + 2 * τ * a then ((Real.log (1 + 2 * τ * a) / (2 * τ) : ℝ) : EReal) else ⊥

/-- The logarithmic target potential. At the lower pole its exponential density is infinite. -/
noncomputable def stepTargetLog (τ : ℝ) (b : EReal) : EReal :=
  if b = ⊥ then ⊥ else if b = ⊤ then ⊤ else -stepSourceLog τ (-b.toReal)

@[simp] theorem stepTargetLog_bot (τ : ℝ) : stepTargetLog τ ⊥ = ⊥ := by simp [stepTargetLog]

@[simp] theorem stepTargetLog_top (τ : ℝ) : stepTargetLog τ ⊤ = ⊤ := by simp [stepTargetLog]

@[simp] theorem stepTargetLog_coe (τ b : ℝ) :
    stepTargetLog τ (b : EReal) = -stepSourceLog τ (-b) := by simp [stepTargetLog]

@[fun_prop] theorem measurable_stepSourceLog (τ : ℝ) : Measurable (stepSourceLog τ) := by
  unfold stepSourceLog
  apply Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) <;> fun_prop

@[fun_prop] theorem measurable_stepTargetLog (τ : ℝ) : Measurable (stepTargetLog τ) := by
  unfold stepTargetLog
  refine Measurable.ite (measurableSet_singleton (⊥ : EReal)) measurable_const ?_
  exact Measurable.ite (measurableSet_singleton (⊤ : EReal)) measurable_const
    ((measurable_stepSourceLog τ).comp measurable_ereal_toReal.neg).neg

/-- Exponentiating the logarithmic source recovers its nonnegative factor, including zero. -/
theorem dualSourceFactor_stepSourceLog {τ : ℝ} (hτ : 0 < τ) (a : ℝ) :
    dualSourceFactor τ (stepSourceLog τ a) = ENNReal.ofReal (1 + 2 * τ * a) := by
  by_cases h : 0 < 1 + 2 * τ * a
  · rw [stepSourceLog, ite_eq_left h, dualSourceFactor, ← EReal.coe_mul, EReal.exp_coe,
      show 2 * τ * (Real.log (1 + 2 * τ * a) / (2 * τ)) = Real.log (1 + 2 * τ * a) by field_simp, Real.exp_log h]
  · rw [stepSourceLog, ite_eq_right h, dualSourceFactor, EReal.coe_mul_bot_of_pos (by positivity),
      EReal.exp_bot, ENNReal.ofReal_of_nonpos (le_of_not_gt h)]

/-- The source Legendre potential recovers the additive value even when the source log is −∞. -/
theorem dualSourcePotential_stepSourceLog {τ : ℝ} (hτ : 0 < τ) {a : ℝ} (ha : 0 ≤ 1 + 2 * τ * a) :
    dualSourcePotential τ (stepSourceLog τ a) = (a : EReal) := by
  rw [dualSourcePotential, dualSourceFactor_stepSourceLog hτ, EReal.coe_ennreal_ofReal, max_eq_left ha,
    ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul]
  apply congrArg Real.toEReal
  field_simp
  ring

/-- At any finite target, exponentiation gives the real target factor. -/
theorem dualTargetFactor_stepTargetLog_coe {τ : ℝ} (hτ : 0 < τ) (b : ℝ) :
    dualTargetFactor τ (stepTargetLog τ (b : EReal)) = ENNReal.ofReal (1 - 2 * τ * b) := by
  have hreflect (p : EReal) : dualTargetFactor τ (-p) = dualSourceFactor τ p := by
    rw [dualTargetFactor, dualSourceFactor, EReal.coe_neg, neg_mul_neg]
  rw [stepTargetLog_coe, hreflect, dualSourceFactor_stepSourceLog hτ, mul_neg, ← sub_eq_add_neg]

/-- Away from the poles the density can be written directly using the finite representative. -/
theorem dualTargetFactor_stepTargetLog_of_finite {τ : ℝ} (hτ : 0 < τ) {b : EReal}
    (ht : b ≠ ⊤) (hb : b ≠ ⊥) :
    dualTargetFactor τ (stepTargetLog τ b) = ENNReal.ofReal (1 - 2 * τ * b.toReal) :=
  (congrArg (fun z ↦ dualTargetFactor τ (stepTargetLog τ z)) (EReal.coe_toReal ht hb).symm).trans
    (dualTargetFactor_stepTargetLog_coe hτ _)

/-- A positive infinite target value has zero exponential density. -/
theorem dualTargetFactor_stepTargetLog_top {τ : ℝ} (hτ : 0 < τ) :
    dualTargetFactor τ (stepTargetLog τ ⊤) = 0 := by
  rw [stepTargetLog_top, dualTargetFactor, EReal.coe_mul_top_of_neg (by linarith), EReal.exp_bot]

/-- An infinite negative target value corresponds to an infinite, positive target factor. -/
theorem dualTargetFactor_stepTargetLog_bot {τ : ℝ} (hτ : 0 < τ) :
    dualTargetFactor τ (stepTargetLog τ ⊥) = ⊤ := by
  rw [stepTargetLog_bot, dualTargetFactor, EReal.coe_mul_bot_of_neg (by linarith), EReal.exp_top]

/-- The strict target cap excludes vanishing target density, even at minus infinity. -/
theorem dualTargetFactor_stepTargetLog_ne_zero {τ : ℝ} (hτ : 0 < τ) {b : EReal}
    (hcap : b < ((1 / (2 * τ) : ℝ) : EReal)) : dualTargetFactor τ (stepTargetLog τ b) ≠ 0 := by
  induction b using EReal.rec with
  | bot => rw [dualTargetFactor_stepTargetLog_bot hτ]; exact ENNReal.top_ne_zero
  | top => exact (not_lt_of_ge le_top hcap).elim
  | coe v =>
    rw [dualTargetFactor_stepTargetLog_coe hτ]
    apply (ENNReal.ofReal_pos.mpr _).ne'
    rw [EReal.coe_lt_coe_iff] at hcap
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * τ)).mp hcap]

/-- The target Legendre potential recovers its extended additive value below the cap. -/
theorem dualTargetPotential_stepTargetLog {τ : ℝ} (hτ : 0 < τ) {b : EReal}
    (hcap : b < ((1 / (2 * τ) : ℝ) : EReal)) : dualTargetPotential τ (stepTargetLog τ b) = b := by
  induction b using EReal.rec with
  | bot =>
    rw [dualTargetPotential, dualTargetFactor_stepTargetLog_bot hτ, EReal.coe_ennreal_top,
      EReal.sub_top, EReal.bot_mul_coe_of_pos (by positivity)]
  | top => exact (not_lt_of_ge le_top hcap).elim
  | coe v =>
    have ha : 0 ≤ 1 + 2 * τ * (-v) := by
      rw [EReal.coe_lt_coe_iff] at hcap
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * τ)).mp hcap]
    rw [stepTargetLog_coe, ← neg_neg (dualTargetPotential τ _), ← dualSourcePotential_neg,
      neg_neg, dualSourcePotential_stepSourceLog hτ ha, EReal.coe_neg, neg_neg]

end EVIPaper.LogEntropyTransport
