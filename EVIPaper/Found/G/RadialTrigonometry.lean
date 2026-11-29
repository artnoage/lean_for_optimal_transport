module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Radial tangent and arctangent for the HK contact-point calculation. Author: codex. -/

@[expose] public section

namespace EVIPaper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial tangent, restricted below to the ball of radius `π / 2`. -/
noncomputable def radialTan (v : E) : E := (Real.tan ‖v‖ / ‖v‖) • v

/-- The radial arctangent on the whole normed space. -/
noncomputable def radialArctan (v : E) : E := (Real.arctan ‖v‖ / ‖v‖) • v

@[simp] theorem radialTan_zero : radialTan (0 : E) = 0 := by simp [radialTan]

@[simp] theorem radialArctan_zero : radialArctan (0 : E) = 0 := by simp [radialArctan]

private theorem norm_radial_apply {v : E} {f : ℝ → ℝ} (h0 : f 0 = 0) (hp : 0 ≤ f ‖v‖) :
    ‖(f ‖v‖ / ‖v‖) • v‖ = f ‖v‖ := by
  by_cases hz : v = 0
  · simp [hz, h0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_pos_iff.mpr hz).ne']

theorem norm_radialTan (v : E) (hv : ‖v‖ < Real.pi / 2) : ‖radialTan v‖ = Real.tan ‖v‖ :=
  norm_radial_apply Real.tan_zero (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (norm_nonneg _) hv.le)

@[simp] theorem norm_radialArctan (v : E) : ‖radialArctan v‖ = Real.arctan ‖v‖ :=
  norm_radial_apply Real.arctan_zero (Real.arctan_nonneg.mpr (norm_nonneg _))

theorem norm_radialArctan_lt (v : E) : ‖radialArctan v‖ < Real.pi / 2 := by
  rw [norm_radialArctan]
  exact Real.arctan_lt_pi_div_two _

theorem radialArctan_radialTan (v : E) (hv : ‖v‖ < Real.pi / 2) :
    radialArctan (radialTan v) = v := by
  by_cases hz : v = 0
  · simp [hz]
  have hn := (norm_pos_iff.mpr hz).ne'
  have ht := (Real.tan_pos_of_pos_of_lt_pi_div_two (norm_pos_iff.mpr hz) hv).ne'
  have hlo : -(Real.pi / 2) < ‖v‖ := lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) (norm_nonneg _)
  rw [radialArctan, norm_radialTan v hv, Real.arctan_tan hlo hv, radialTan, smul_smul,
    show ‖v‖ / Real.tan ‖v‖ * (Real.tan ‖v‖ / ‖v‖) = 1 by field_simp [hn, ht], one_smul]

@[simp] theorem radialTan_radialArctan (v : E) : radialTan (radialArctan v) = v := by
  by_cases hz : v = 0
  · simp [hz]
  have hn := (norm_pos_iff.mpr hz).ne'
  have ht := (Real.arctan_pos.mpr (norm_pos_iff.mpr hz)).ne'
  rw [radialTan, norm_radialArctan, Real.tan_arctan, radialArctan, smul_smul,
    show ‖v‖ / Real.arctan ‖v‖ * (Real.arctan ‖v‖ / ‖v‖) = 1 by field_simp [hn, ht], one_smul]

/-- The radial tangent maps the open ball of radius `π / 2` bijectively onto the whole space. -/
theorem bijOn_radialTan :
    Set.BijOn (radialTan : E → E) (Metric.ball 0 (Real.pi / 2)) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Metric.mem_ball, dist_zero_right] at hx hy
    exact ((radialArctan_radialTan x hx).symm.trans (congrArg radialArctan hxy)).trans
      (radialArctan_radialTan y hy)
  · intro y _
    exact ⟨radialArctan y, by simpa only [Metric.mem_ball, dist_zero_right] using norm_radialArctan_lt y,
      radialTan_radialArctan y⟩

end EVIPaper
