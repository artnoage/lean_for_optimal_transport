module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETBorelOptimality
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Semicontinuity.Basic

/-! codex. Improving an admissible pair in both objective directions preserves Borel dual
optimality. Semicontinuous logarithmic potentials give lower semicontinuous marginal factors. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

private theorem continuous_scaled_exp {c : ℝ} (hc : c ≠ 0) :
    Continuous fun a : EReal ↦ EReal.exp ((c : EReal) * a) := by
  apply ENNReal.continuous_exp.comp
  rw [continuous_iff_continuousAt]
  intro a
  have h₀ : (c : EReal) ≠ 0 := by exact_mod_cast hc
  exact (EReal.continuousAt_mul (p := ((c : EReal), a)) (Or.inl h₀) (Or.inl h₀)
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem monotone_dualSourceFactor {τ : ℝ} (hτ : 0 < τ) : Monotone (dualSourceFactor τ) := by
  intro a b h
  exact EReal.expOrderIso.monotone (mul_le_mul_of_nonneg_left h
    (show 0 ≤ ((2 * τ : ℝ) : EReal) by exact_mod_cast (by positivity : (0 : ℝ) ≤ 2 * τ)))

theorem antitone_dualTargetFactor {τ : ℝ} (hτ : 0 < τ) : Antitone (dualTargetFactor τ) := by
  intro a b h
  apply EReal.expOrderIso.monotone
  change ((-(2 * τ) : ℝ) : EReal) * b ≤ ((-(2 * τ) : ℝ) : EReal) * a
  rw [mul_comm _ b, mul_comm _ a]
  apply EReal.mul_le_mul_of_nonpos_right h
  exact_mod_cast (by linarith : -(2 * τ) ≤ 0)

variable {X : Type*}

theorem lowerSemicontinuous_dualSourceFactor_comp [TopologicalSpace X]
    {τ : ℝ} (hτ : 0 < τ) {f : X → EReal} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ dualSourceFactor τ (f x)) :=
  (continuous_scaled_exp (by positivity : 2 * τ ≠ 0)).comp_lowerSemicontinuous hf
    (monotone_dualSourceFactor hτ)

theorem lowerSemicontinuous_dualTargetFactor_comp [TopologicalSpace X]
    {τ : ℝ} (hτ : 0 < τ) {g : X → EReal} (hg : UpperSemicontinuous g) :
    LowerSemicontinuous (fun y ↦ dualTargetFactor τ (g y)) :=
  (continuous_scaled_exp (neg_ne_zero.mpr (by positivity : 2 * τ ≠ 0))).comp_upperSemicontinuous_antitone
    hg (antitone_dualTargetFactor hτ)

variable [MeasurableSpace X] [PseudoMetricSpace X] {μ ν : FiniteMeasure X}
  {τ : ℝ} {f g F G : X → EReal}

/-- A measurable admissible improvement of an attaining dual pair still attains the same value. -/
theorem IsBorelOptimalDualPair.of_improvement (h : IsBorelOptimalDualPair μ ν τ f g)
    (hτ : 0 < τ) (hF : Measurable F) (hG : Measurable G) (hs : F ≤ f) (ht : g ≤ G)
    (hadm : ∀ x y, dist x y < Real.pi / 2 →
      G y ≤ F x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal)) :
    IsBorelOptimalDualPair μ ν τ F G := by
  have hA (x) := monotone_dualSourceFactor hτ (hs x)
  have hB (y) := antitone_dualTargetFactor hτ (ht y)
  have i₀ := lt_of_le_of_lt (lintegral_mono hA) h.sourceFactor_lt_top
  have i₁ := lt_of_le_of_lt (lintegral_mono hB) h.targetFactor_lt_top
  obtain ⟨p₀,p₁,_⟩ := hk_weak_duality_extended ⟨μ⟩ ⟨ν⟩ hτ hF hG i₀ i₁ hadm
  refine ⟨hF,hG,i₀,i₁,hadm,p₀,p₁,Eq.symm ?_⟩
  apply (extended_attains_iff_factor_mass ⟨μ⟩ ⟨ν⟩ hτ hF hG i₀ i₁).2
  have a := dualFactorsOn_extended ⟨μ⟩ ⟨ν⟩ hτ hF hG i₀ i₁ hadm
  have b := dualFactorsOn_extended ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source h.measurable_target
    h.sourceFactor_lt_top h.targetFactor_lt_top h.admissible
  have e := (extended_attains_iff_factor_mass ⟨μ⟩ ⟨ν⟩ hτ h.measurable_source
    h.measurable_target h.sourceFactor_lt_top h.targetFactor_lt_top).1 h.value_eq.symm
  refine le_antisymm (le_trans ?_ e.le) a.mass_sub_sq_le_integrals
  apply add_le_add
  · exact integral_mono_ae a.integrable_left b.integrable_left
      (b.full_left.mono fun x hx ↦ ENNReal.toReal_mono hx.ne (hA x))
  · exact integral_mono_ae a.integrable_right b.integrable_right
      (b.full_right.mono fun y hy ↦ ENNReal.toReal_mono hy.ne (hB y))

end EVIPaper.LogEntropyTransport
