/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec8.SublevelRegularity

/-!
# Sharpness of the quadratic action for a base solution

For the real-line energy `φ(x) = -x`, the flow `u(t) = t` on its zero sublevel moves at
unit speed and attains the action–energy bound on every interval.

Author: codex.
-/

namespace EVIPaper.SublevelRegularityChecks

open Set Filter Topology MeasureTheory Sec2 Sec8

private noncomputable def energy (x : ℝ) : EReal := ((-x : ℝ) : EReal)

/-- The translating real-line curve is a base solution at level and EVI constant zero. -/
theorem translation_isBaseSolution : IsBaseSolution energy 0 0 (fun t : ℝ ↦ t) := by
  refine ⟨continuous_id.continuousOn, fun t ht ↦ ?_, fun v _ s t _ _ ↦ ?_⟩
  · exact EReal.coe_le_coe_iff.mpr (neg_nonpos_of_nonneg ht)
  · simp only [EVIInequality, energy, EReal.toReal_coe, zero_div, zero_mul, add_zero,
      Real.dist_eq, sq_abs]
    rw [intervalIntegral.integral_neg (f := fun r : ℝ ↦ r), integral_id]
    nlinarith

/-- At each positive time the forward-difference representative is exactly one. -/
theorem translation_metricSpeed {t : ℝ} (ht : 0 < t) : metricSpeed (fun r : ℝ ↦ r) t = 1 := by
  simp only [metricSpeed, ht, ↓reduceIte]
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp [hp.ne']

/-- Square integrability is supplied by `sub_restrict_action`. Its inequality is attained,
and the common value is the length of the time interval. -/
theorem translation_action {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    MemLp (metricSpeed (fun r : ℝ ↦ r)) 2 (volume.restrict (Ioc s T)) ∧
      (∫ r in s..T, metricSpeed (fun t : ℝ ↦ t) r ^ 2) = (energy s).toReal - (energy T).toReal ∧
      (energy s).toReal - (energy T).toReal = T - s := by
  have hbot : NeverBot energy := fun x ↦ EReal.coe_ne_bot _
  have hlsc : LowerSemicontinuous energy :=
    (continuous_coe_real_ereal.comp continuous_neg).lowerSemicontinuous
  have haction : (∫ r in s..T, metricSpeed (fun t : ℝ ↦ t) r ^ 2) = T - s := by
    calc
      _ = ∫ _ in s..T, (1 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with r hr
        rw [uIoc_of_le hsT] at hr
        rw [translation_metricSpeed (hs.trans_lt hr.1), one_pow]
      _ = _ := by simp
  have hdrop : (energy s).toReal - (energy T).toReal = T - s := by
    simp only [energy, EReal.toReal_coe]
    ring
  exact ⟨(translation_isBaseSolution.sub_restrict_action hbot hlsc hs hsT).1,
    haction.trans hdrop.symm, hdrop⟩

/-- Every positive horizon has a strictly positive action from zero, equal to the energy drop. -/
theorem translation_action_from_zero {T : ℝ} (hT : 0 < T) :
    (∫ r in (0 : ℝ)..T, metricSpeed (fun t : ℝ ↦ t) r ^ 2) = T ∧
      0 < (energy 0).toReal - (energy T).toReal := by
  obtain ⟨_, heq, hdrop⟩ := translation_action (s := 0) le_rfl hT.le
  rw [sub_zero] at hdrop
  exact ⟨heq.trans hdrop, hT.trans_eq hdrop.symm⟩

/-- The representative takes its prescribed value at time zero, even for the unit-speed curve. -/
theorem translation_zero_horizon : metricSpeed (fun t : ℝ ↦ t) 0 = 0 ∧
    (∫ r in (0 : ℝ)..0, metricSpeed (fun t : ℝ ↦ t) r ^ 2) = 0 := by simp [metricSpeed]

#print axioms translation_isBaseSolution
#print axioms translation_metricSpeed
#print axioms translation_action
#print axioms translation_action_from_zero
#print axioms translation_zero_horizon

end EVIPaper.SublevelRegularityChecks
