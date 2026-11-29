module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.FinitePlans
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! Author: codex. Gluing actual finite plans with a common ordinary marginal.
Disintegration is used only on a standard Borel final factor. Empty spaces
are allowed: a zero right plan forces a zero left plan. No homogeneous
cone normalization or HK triangle inequality is asserted here. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace FiniteMeasureOps

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Push-forward preserves the zero finite measure, even for a nonmeasurable map. -/
@[simp] theorem map_zero (f : X → Y) : (0 : FiniteMeasure X).map f = 0 := by
  apply FiniteMeasure.toMeasure_injective
  exact Measure.map_zero f

/-- Changing the base of a composition-product while pulling back its kernel. -/
theorem map_compProd_comap (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel Y Z) [IsMarkovKernel κ] {f : X → Y} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (Prod.map f (id : Z → Z)) := hf.prodMap measurable_id
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

end FiniteMeasureOps

namespace FinitePlan

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Finite gluing with exact pair marginals and exact mass. Only the final
factor needs to be standard Borel; no factor is assumed nonempty. -/
theorem exists_gluing [StandardBorelSpace Z]
    (α : FiniteMeasure (X × Y)) (β : FiniteMeasure (Y × Z))
    (h : second α = first β) :
    ∃ γ : FiniteMeasure ((X × Y) × Z),
      first γ = α ∧ γ.map (fun p ↦ (p.1.2, p.2)) = β ∧ γ.mass = α.mass := by
  by_cases hβ : β = 0
  · have hα : α = 0 := (second_zero_iff α).mp (by simpa [hβ, first] using h)
    subst α
    subst β
    exact ⟨0, by simp [first]⟩
  have : Nonempty Z := by
    by_contra hz
    have : IsEmpty Z := not_nonempty_iff.mp hz
    apply hβ
    apply FiniteMeasure.toMeasure_injective
    exact Measure.eq_zero_of_isEmpty _
  let κ : Kernel Y Z := (β : Measure (Y × Z)).condKernel
  let γ : FiniteMeasure ((X × Y) × Z) :=
    ⟨(α : Measure (X × Y)) ⊗ₘ κ.comap Prod.snd measurable_snd, inferInstance⟩
  have hfirst : first γ = α := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.fst_compProd _ _
  have hsecond : γ.map (fun p ↦ (p.1.2, p.2)) = β := by
    apply FiniteMeasure.toMeasure_injective
    change ((α : Measure (X × Y)) ⊗ₘ κ.comap Prod.snd measurable_snd).map
      (Prod.map Prod.snd id) = (β : Measure (Y × Z))
    rw [FiniteMeasureOps.map_compProd_comap]
    have hm : (α : Measure (X × Y)).map Prod.snd = (β : Measure (Y × Z)).fst :=
      congrArg FiniteMeasure.toMeasure h
    rw [hm]
    exact Measure.disintegrate _ _
  exact ⟨γ, hfirst, hsecond, by rw [← mass_first γ, hfirst]⟩

/-- Forget the middle coordinate of a glued plan. The resulting finite plan
has the prescribed outer marginals and the original mass. -/
theorem exists_outer [StandardBorelSpace Z]
    (α : FiniteMeasure (X × Y)) (β : FiniteMeasure (Y × Z))
    (h : second α = first β) :
    ∃ η : FiniteMeasure (X × Z),
      first η = first α ∧ second η = second β ∧ η.mass = α.mass := by
  obtain ⟨γ, hfirst, hsecond, hmass⟩ := exists_gluing α β h
  let f : (X × Y) × Z → X × Z := fun p ↦ (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  refine ⟨γ.map f, ?_, ?_, (FiniteMeasureOps.mass_map γ hf).trans hmass⟩
  · rw [← hfirst]
    change (γ.map f).map Prod.fst = (γ.map Prod.fst).map Prod.fst
    rw [FiniteMeasureOps.map_map γ hf measurable_fst,
      FiniteMeasureOps.map_map γ measurable_fst measurable_fst]
    rfl
  · rw [← hsecond]
    change (γ.map f).map Prod.snd =
      (γ.map (fun p ↦ (p.1.2, p.2))).map Prod.snd
    rw [FiniteMeasureOps.map_map γ hf measurable_snd,
      FiniteMeasureOps.map_map γ (measurable_fst.snd.prodMk measurable_snd) measurable_snd]
    rfl

end FinitePlan
end EVIPaper
