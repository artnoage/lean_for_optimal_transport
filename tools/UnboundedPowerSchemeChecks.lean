/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec8.EuclideanMMSchemes
import EVIPaper.Inst.Sec8.PowerEnergy

/-! Boundary examples for the unbounded power and exact scheme theorems. Author: codex. -/

namespace EVIPaper.UnboundedPowerSchemeChecks

open MeasureTheory Set Sec2 Sec6 Sec8

/-- A ball may first meet a domain at a boundary point a long way from its centre. -/
theorem off_center_radius (hi : (interior (Ici (100 : ℝ))).Nonempty) :
    hkEuclideanRmin hi ≤ 101 := by
  have h := hkEuclideanRmin_le_of_nonempty_ball (convex_Ici (100 : ℝ)) hi
    (R₀ := 100) ⟨100, by simp, by norm_num⟩
  linarith

/-- At zero energy oscillation the explicit exhaustion error constant is zero. -/
theorem zero_power_rate (P T : ℝ) : powerFlowRateConstant P 0 T = 0 := by
  simp [powerFlowRateConstant, powerTailConstant]

private noncomputable def atom : SHKMeasure ℝ := ⟨⟨Measure.dirac 0, inferInstance⟩⟩

/-- A singular probability lies outside the quadratic-energy domain for Lebesgue reference. -/
theorem quadratic_atom_excluded :
    atom.toHKMeasure ∉ dom (powerRelaxedEnergy (volume : Measure ℝ)
      (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)) := by
  intro h
  have hac := ((powerRelaxedEnergy_mem_dom_iff_memLp (volume : Measure ℝ)
    (α := fun _ : Unit ↦ 1) (p := fun _ ↦ 2) (P := 2) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (by norm_num) (fun _ ↦ le_rfl) ⟨(), by norm_num⟩ atom.toHKMeasure).mp h).1
  have hz := hac (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
  change Measure.dirac (0 : ℝ) {0} = 0 at hz
  simp at hz

end EVIPaper.UnboundedPowerSchemeChecks
