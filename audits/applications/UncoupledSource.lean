/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETConcentration
import EVIPaper.Found.M.FinitePlans

/-! codex. Independent test of the zero extension when the same source endpoint
has both coupled and uncoupled mass, even when all targets are retained. -/

namespace UncoupledSource

open EVIPaper EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal

theorem retained_source {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) {C : Set X} (hC : MeasurableSet C)
    (hm : (γ : Measure (X × X)).fst = (μ : Measure X).restrict C) :
    selectedSource μ γ univ = (μ : Measure X).restrict C := by
  classical
  let m := (μ : Measure X).restrict C
  have hθ : restrictedSource γ univ = m := by simpa [restrictedSource] using hm
  have hdom : m ≪ (μ : Measure X) := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hself : ∀ᵐ x ∂(μ : Measure X), m.rnDeriv μ x ≠ 0 → m.rnDeriv m x = 1 := by
    apply (ae_withDensity_iff (Measure.measurable_rnDeriv m μ)).mp
    rw [Measure.withDensity_rnDeriv_eq m μ hdom]
    exact Measure.rnDeriv_self m
  rw [selectedSource, ← withDensity_indicator_one hC]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_restrict_self (μ : Measure X) hC, hself] with x hx hmx
  change m.rnDeriv μ x = C.indicator 1 x at hx
  rw [selectedDensity, hθ, show (γ : Measure (X × X)).fst = m from hm]
  by_cases hxc : x ∈ C
  · have h1 : m.rnDeriv μ x = 1 := by simpa [hxc] using hx
    have h2 := hmx (h1.trans_ne one_ne_zero)
    simp [hxc, h1, h2]
  · have h0 : m.rnDeriv μ x = 0 := by simpa [hxc] using hx
    simp [hxc, h0]

/-- The atom at 1 is uncoupled even though the target cut retains the entire base. -/
theorem two_atoms :
    let μ := FiniteMeasureOps.pointMass (0 : ℝ) + FiniteMeasureOps.pointMass 1
    let γ := FiniteMeasureOps.pointMass ((0 : ℝ), (0 : ℝ))
    selectedSource μ γ univ = Measure.dirac 0 := by
  classical
  intro μ γ
  have hC := measurableSet_singleton (0 : ℝ)
  have hcut : (μ : Measure ℝ).restrict {0} = Measure.dirac 0 := by
    change (Measure.dirac (0 : ℝ) + Measure.dirac 1).restrict {0} = _
    rw [Measure.restrict_add, restrict_dirac' hC, restrict_dirac' hC]
    simp
  have hfst : (γ : Measure (ℝ × ℝ)).fst = Measure.dirac 0 :=
    Measure.map_dirac' measurable_fst (0, 0)
  rw [retained_source μ γ hC (hfst.trans hcut.symm), hcut]

#print axioms retained_source
#print axioms two_atoms

end UncoupledSource
