module

public import CurvatureSign.Transport.QuadraticLaws

/-!
# Extended energy integrals with an integrable lower bound

A finite value of the extended integral forces finiteness of the integrand
almost everywhere and integrability of its real representative. These
facts permit integration of pointwise convexity at finite-energy laws.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open MeasureTheory Filter GradientFlows
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {f g : Ω → EReal}

theorem erealIntegral_congr_ae (h : f =ᵐ[m] g) : erealIntegral m f = erealIntegral m g := by
  unfold erealIntegral
  congr 1 <;> apply congrArg ((↑) : ℝ≥0∞ → EReal) <;> apply lintegral_congr_ae
  · exact h.fun_comp EReal.toENNReal
  · exact h.fun_comp fun a ↦ (-a).toENNReal

theorem erealIntegral_mono_ae (h : f ≤ᵐ[m] g) : erealIntegral m f ≤ erealIntegral m g := by
  apply EReal.sub_le_sub
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae
      (h.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae
      (h.mono fun _ hx ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)))

/-- The extended integral commutes with measurable pushforward. -/
theorem erealIntegral_map {S : Type*} [MeasurableSpace S] {u : Ω → S} (hu : Measurable u)
    {F : S → EReal} (hF : Measurable F) :
    erealIntegral (m.map u) F = erealIntegral m (fun x ↦ F (u x)) := by
  unfold erealIntegral
  rw [lintegral_map (by fun_prop) hu,lintegral_map (by fun_prop) hu]

/-- An integrable minorant gives a finite lower bound on the energy integral. -/
theorem integral_le_erealIntegral_of_minorant {L : Ω → ℝ} (hL : Integrable L m)
    (h : ∀ᵐ x ∂m, (L x : EReal) ≤ f x) : ((∫ x, L x ∂m : ℝ) : EReal) ≤ erealIntegral m f := by
  rw [← erealIntegral_coe hL]
  exact erealIntegral_mono_ae h

/-- If the negative part is integrable, finiteness of the energy integral
gives the real Bochner representation at finite-energy laws. -/
theorem finite_erealIntegral_representation (hf : Measurable f) {L : Ω → ℝ}
    (hL : Integrable L m) (hl : ∀ᵐ x ∂m, (L x : EReal) ≤ f x) (hfin : erealIntegral m f ≠ ⊤) :
    (∀ᵐ x ∂m, f x ≠ ⊤ ∧ f x ≠ ⊥) ∧ Integrable (fun x ↦ (f x).toReal) m ∧
      erealIntegral m f = ((∫ x, (f x).toReal ∂m : ℝ) : EReal) := by
  let pos := fun x ↦ (f x).toENNReal
  let neg := fun x ↦ (-f x).toENNReal
  have mp : Measurable pos := by dsimp [pos]; fun_prop
  have mn : Measurable neg := by dsimp [neg]; fun_prop
  have hn : (∫⁻ x, neg x ∂m) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hL.2.ne (lintegral_mono_ae ?_)
    filter_upwards [hl] with x hx
    have B := EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hx)
    rw [← EReal.coe_neg,EReal.real_coe_toENNReal] at B
    exact B.trans (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
  have hp : (∫⁻ x, pos x ∂m) ≠ ⊤ := by
    intro ht
    apply hfin
    change ((∫⁻ x, pos x ∂m : ℝ≥0∞) : EReal) - ((∫⁻ x, neg x ∂m : ℝ≥0∞) : EReal) = ⊤
    rw [ht,EReal.coe_ennreal_top,EReal.top_sub (EReal.coe_ennreal_eq_top_iff.not.mpr hn)]
  have he : ∀ᵐ x ∂m, f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    filter_upwards [ae_lt_top mp hp,hl] with x hx hb
    exact ⟨EReal.toENNReal_ne_top_iff.mp hx.ne,ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hb⟩
  have ip := integrable_toReal_of_lintegral_ne_top mp.aemeasurable hp
  have ineg := integrable_toReal_of_lintegral_ne_top mn.aemeasurable hn
  have ir : Integrable (fun x ↦ (f x).toReal) m := by
    apply (ip.add ineg).mono' hf.ereal_toReal.aestronglyMeasurable
    filter_upwards [he] with x hx
    have E := EReal.coe_toReal hx.1 hx.2
    change |(f x).toReal| ≤ (f x).toENNReal.toReal + (-f x).toENNReal.toReal
    conv_rhs => rw [← E]
    simp only [← EReal.coe_neg,EReal.real_coe_toENNReal,ENNReal.toReal_ofReal']
    rcases le_total 0 (f x).toReal with H|H
    · simp [max_eq_left H,max_eq_right (neg_nonpos.mpr H),abs_of_nonneg H]
    · simp [max_eq_right H,max_eq_left (neg_nonneg.mpr H),abs_of_nonpos H]
  refine ⟨he,ir,(erealIntegral_congr_ae ?_).trans (erealIntegral_coe ir)⟩
  exact he.mono fun x hx ↦ (EReal.coe_toReal hx.1 hx.2).symm

end CurvatureSign.Transport

