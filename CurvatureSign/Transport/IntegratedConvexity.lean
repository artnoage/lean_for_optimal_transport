module

public import CurvatureSign.Transport.ExtendedIntegral

/-!
# Integrating particle convexity at finite-energy endpoints

The integrated cost enters with its original real coefficient. The
argument uses a finite upper bound at almost every particle, including
when the energy itself is allowed to be infinite on part of the base.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open MeasureTheory Filter GradientFlows

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An almost-everywhere lower bound by a real integrable function. -/
def HasIntegrableMinorant (m : Measure Ω) (f : Ω → EReal) : Prop :=
  ∃ L : Ω → ℝ, Integrable L m ∧ ∀ᵐ x ∂m, (L x : EReal) ≤ f x

theorem HasIntegrableMinorant.erealIntegral_ne_bot {m : Measure Ω} {f : Ω → EReal}
    (h : HasIntegrableMinorant m f) : erealIntegral m f ≠ ⊥ := by
  obtain ⟨L,hL,hl⟩ := h
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (integral_le_erealIntegral_of_minorant hL hl)

/-- Integration of the pointwise upper bound along particle chords. The
two endpoint integrals must be finite and the real cost integrable. -/
theorem integrate_chord_inequality {m : Measure Ω} {f₀ f₁ ft : Ω → EReal} {cost : Ω → ℝ}
    (m₀ : Measurable f₀) (m₁ : Measurable f₁) (l₀ : HasIntegrableMinorant m f₀)
    (l₁ : HasIntegrableMinorant m f₁) (h₀ : erealIntegral m f₀ ≠ ⊤)
    (h₁ : erealIntegral m f₁ ≠ ⊤) (I : Integrable cost m) (b₀ b₁ k : ℝ)
    (h : ∀ x, f₀ x ≠ ⊤ → f₁ x ≠ ⊤ →
      ft x ≤ ((b₀*(f₀ x).toReal+b₁*(f₁ x).toReal-k*cost x : ℝ) : EReal)) :
    erealIntegral m ft ≤ ((b₀*(erealIntegral m f₀).toReal+b₁*(erealIntegral m f₁).toReal-
      k*(∫ x, cost x ∂m) : ℝ) : EReal) := by
  obtain ⟨L₀,I₀,H₀⟩ := l₀
  obtain ⟨L₁,I₁,H₁⟩ := l₁
  obtain ⟨ae₀,J₀,E₀⟩ := finite_erealIntegral_representation m₀ I₀ H₀ h₀
  obtain ⟨ae₁,J₁,E₁⟩ := finite_erealIntegral_representation m₁ I₁ H₁ h₁
  let upper := fun x ↦ b₀*(f₀ x).toReal+b₁*(f₁ x).toReal-k*cost x
  have B : erealIntegral m ft ≤ erealIntegral m (fun x ↦ (upper x : EReal)) := by
    apply erealIntegral_mono_ae
    filter_upwards [ae₀,ae₁] with x hx hy using h x hx.1 hy.1
  have isum := (J₀.const_mul b₀).add (J₁.const_mul b₁)
  have iu : Integrable upper m := isum.sub (I.const_mul k)
  rw [erealIntegral_coe iu] at B
  rw [E₀,E₁,EReal.toReal_coe,EReal.toReal_coe]
  apply B.trans_eq
  apply congrArg ((↑) : ℝ → EReal)
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (J₀.const_mul _) (J₁.const_mul _)]
  exact integral_sub isum (I.const_mul k)

end CurvatureSign.Transport

