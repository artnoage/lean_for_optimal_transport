module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! codex. A uniform real upper bound on the integrals of increasing integrable
minorants proves that their pointwise finite limit is integrable. -/

@[expose] public section

namespace EVIPaper.Sec2

open MeasureTheory Filter Topology
open scoped ENNReal

/-- Monotone convergence with a bounded sequence of integrals. Subtracting the
first minorant yields a nonnegative sequence on an arbitrary measure space. -/
theorem integrable_and_tendsto_integral_of_monotone_bounded
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {η : ℕ → A → ℝ} {f : A → ℝ} {C : ℝ}
    (hi : ∀ n, Integrable (η n) μ) (hm : ∀ᵐ x ∂μ, Monotone fun n ↦ η n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ η n x) atTop (𝓝 (f x)))
    (hb : ∀ n, ∫ x, η n x ∂μ ≤ C) :
    Integrable f μ ∧ Tendsto (fun n ↦ ∫ x, η n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  let d (n : ℕ) (x : A) := η n x - η 0 x
  let g (x : A) := f x - η 0 x
  have hd n : Integrable (d n) μ := (hi n).sub (hi 0)
  have hd₀ n : 0 ≤ᵐ[μ] d n := hm.mono fun x hx ↦ sub_nonneg.mpr (hx (Nat.zero_le n))
  have hdlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ d n x) atTop (𝓝 (g x)) :=
    ht.mono fun x hx ↦ hx.sub_const (η 0 x)
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hd n).1) hdlim
  have hg₀ : 0 ≤ᵐ[μ] g :=
    (hm.and ht).mono fun x hx ↦ sub_nonneg.mpr (ge_of_tendsto' hx.2 fun n ↦ hx.1 (Nat.zero_le n))
  have hlim : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal (d n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hd n).aemeasurable.ennreal_ofReal)
    · exact hm.mono fun x hx i j hij ↦
        ENNReal.ofReal_le_ofReal (sub_le_sub_right (hx hij) (η 0 x))
    · exact hdlim.mono fun _ hx ↦ (ENNReal.continuous_ofReal.tendsto _).comp hx
  have hbound : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (C - ∫ x, η 0 x ∂μ) := by
    apply le_of_tendsto' hlim
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hd n) (hd₀ n)]
    change ENNReal.ofReal (∫ x, η n x - η 0 x ∂μ) ≤ _
    rw [integral_sub (hi n) (hi 0)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hb n) _)
  have hg : Integrable g μ := (lintegral_ofReal_ne_top_iff_integrable hgm hg₀).mp
    (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
  have hf : Integrable f μ := by
    have he : g + η 0 = f := funext fun x ↦ sub_add_cancel (f x) (η 0 x)
    exact he ▸ hg.add (hi 0)
  exact ⟨hf, integral_tendsto_of_tendsto_of_monotone hi hf hm ht⟩

end EVIPaper.Sec2
