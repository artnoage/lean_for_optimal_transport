module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalPotentials
public import EVIPaper.Found.R.HopfLaxMongeLog

/-! codex. An attained additive Hopf–Lax step yields the optimal logarithmic Borel
pair in the proof of LMS23 Theorem 5.2, at the same positive scale. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Under the strict target cap, short-pair product admissibility and attainment of
the additive objective lift to an optimal pair of extended logarithmic potentials.
The source may attain its floor. The target may take minus infinity on a target-null set. -/
theorem isBorelOptimalDualPair_stepLog (μ ν : FiniteMeasure X) {τ : ℝ} (hτ : 0 < τ)
    {a : X → ℝ} {b : X → EReal} (ma : Measurable a) (mb : Measurable b)
    (ia : Integrable a μ.toMeasure) (ib : Integrable (fun y ↦ (b y).toReal) ν.toMeasure)
    (hfin : ∀ᵐ y ∂ν.toMeasure, b y ≠ ⊥) (ha : ∀ x, 0 ≤ 1 + 2 * τ * a x)
    (hcap : ∀ y, b y < ((1 / (2 * τ) : ℝ) : EReal))
    (hprod : ∀ x y, b y ≠ ⊥ → hopfLaxCos (dist x y) ^ 2 ≤
      (1 + 2 * τ * a x) * (1 - 2 * τ * (b y).toReal))
    (hvalue : (∫ y, (b y).toReal ∂ν.toMeasure) - (∫ x, a x ∂μ.toMeasure) =
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 / (2 * τ)) :
    IsBorelOptimalDualPair μ ν τ (fun x ↦ stepSourceLog τ (a x)) (fun y ↦ stepTargetLog τ (b y)) := by
  let f (x : X) := stepSourceLog τ (a x)
  let g (y : X) := stepTargetLog τ (b y)
  let A (x : X) := dualSourceFactor τ (f x)
  let B (y : X) := dualTargetFactor τ (g y)
  have hA (x : X) : A x = ENNReal.ofReal (1 + 2 * τ * a x) := dualSourceFactor_stepSourceLog hτ _
  have hreal (y : X) (hy : b y ≠ ⊥) : b y = ((b y).toReal : EReal) :=
    (EReal.coe_toReal ((hcap y).trans (EReal.coe_lt_top _)).ne hy).symm
  have hb (y : X) (hy : b y ≠ ⊥) : 0 < 1 - 2 * τ * (b y).toReal := by
    have he := EReal.coe_lt_coe_iff.mp ((hreal y hy).symm.trans_lt (hcap y))
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * τ)).mp he]
  have hB (y : X) (hy : b y ≠ ⊥) : B y = ENNReal.ofReal (1 - 2 * τ * (b y).toReal) :=
    dualTargetFactor_stepTargetLog_of_finite hτ ((hcap y).trans (EReal.coe_lt_top _)).ne hy
  have iA : Integrable (fun x ↦ 1 + 2 * τ * a x) μ.toMeasure :=
    (integrable_const (1 : ℝ)).add (ia.const_mul _)
  have iB : Integrable (fun y ↦ 1 - 2 * τ * (b y).toReal) ν.toMeasure :=
    (integrable_const (1 : ℝ)).sub (ib.const_mul _)
  have hAi : (∫⁻ x, A x ∂μ.toMeasure) < ⊤ := by
    simp_rw [hA]
    rw [← ofReal_integral_eq_lintegral_ofReal iA (.of_forall ha)]
    exact ENNReal.ofReal_lt_top
  have hBi : (∫⁻ y, B y ∂ν.toMeasure) < ⊤ := by
    rw [lintegral_congr_ae (hfin.mono hB),
      ← ofReal_integral_eq_lintegral_ofReal iB (hfin.mono fun y hy ↦ (hb y hy).le)]
    exact ENNReal.ofReal_lt_top
  have hs (x : X) : logDensitySourcePotential τ univ A x = f x :=
    dualSourceFactor_injective hτ (dualSourceFactor_logDensitySourcePotential hτ A (mem_univ x))
  have ht (y : X) : logDensityTargetPotential τ {y | b y ≠ ⊥} B y = g y := by
    by_cases hy : b y = ⊥
    · simp [logDensityTargetPotential, hy, g]
    · exact dualTargetFactor_injective hτ
        (dualTargetFactor_logDensityTargetPotential hτ B (show y ∈ {y | b y ≠ ⊥} from hy))
  have hadm := logDensityPotentials_admissible hτ (S := univ) (T := {y | b y ≠ ⊥})
    (a := A) (b := B) (fun x _ y hy ↦ by
      rw [hA, hB y hy, ENNReal.toReal_ofReal (ha x), ENNReal.toReal_ofReal (hb y hy).le]
      exact hprod x y hy)
  have es : (fun x ↦ (dualSourcePotential τ (f x)).toReal) = a := by
    funext x
    exact congrArg EReal.toReal (dualSourcePotential_stepSourceLog hτ (ha x))
  have et : (fun y ↦ (dualTargetPotential τ (g y)).toReal) = (fun y ↦ (b y).toReal) := by
    funext y
    exact congrArg EReal.toReal (dualTargetPotential_stepTargetLog hτ (hcap y))
  refine ⟨(measurable_stepSourceLog τ).comp ma, (measurable_stepTargetLog τ).comp mb,
    hAi, hBi, ?_, ?_, ?_, ?_⟩
  · intro x y hd
    exact (ht y).symm.le.trans ((hadm x y hd).trans_eq (congrArg (· + _) (hs x)))
  · change Integrable (fun x ↦ (dualSourcePotential τ (f x)).toReal) μ.toMeasure
    rw [es]
    exact ia
  · change Integrable (fun y ↦ (dualTargetPotential τ (g y)).toReal) ν.toMeasure
    rw [et]
    exact ib
  · change hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 / (2 * τ) =
      (∫ y, (dualTargetPotential τ (g y)).toReal ∂ν.toMeasure) -
        ∫ x, (dualSourcePotential τ (f x)).toReal ∂μ.toMeasure
    rw [show (∫ y, (dualTargetPotential τ (g y)).toReal ∂ν.toMeasure) = _ from
      congrArg (fun w : X → ℝ ↦ ∫ y, w y ∂ν.toMeasure) et,
      show (∫ x, (dualSourcePotential τ (f x)).toReal ∂μ.toMeasure) = _ from
      congrArg (fun w : X → ℝ ↦ ∫ x, w x ∂μ.toMeasure) es, hvalue]

end EVIPaper.LogEntropyTransport
