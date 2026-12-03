module

public import GradientFlows.Ch5.Plans
public import GradientFlows.Ch5.UnifIntegrable
import Mathlib.Tactic

/-!
# Uniform integrability for plans with fixed marginals

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Remark 5.2.3,
p. 120, (5.2.14). Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Function
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {K : Set (Measure X)}

/-- Uniform integrability for a family of measures is preserved by addition. -/
theorem UnifIntegrableWRT.add {f g : X → ℝ≥0∞} (hf : UnifIntegrableWRT f K)
    (hg : UnifIntegrableWRT g K) (hfm : Measurable f) (hgm : Measurable g) :
    UnifIntegrableWRT (fun x ↦ f x + g x) K := by
  intro ε hε
  let δ := ε / 2 / 2
  have hδ : 0 < δ := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  obtain ⟨a, ha⟩ := hf δ hδ
  obtain ⟨b, hb⟩ := hg δ hδ
  let k := max a b
  let F := {x | (k : ℝ≥0∞) ≤ f x}.indicator f
  let G := {x | (k : ℝ≥0∞) ≤ g x}.indicator g
  let s := {x | (((k + k : ℝ≥0) : ℝ≥0∞)) ≤ f x + g x}
  have hs : MeasurableSet s := measurableSet_le measurable_const (hfm.add hgm)
  have hFm : Measurable F := hfm.indicator (measurableSet_le measurable_const hfm)
  have hGm : Measurable G := hgm.indicator (measurableSet_le measurable_const hgm)
  have hpoint (x : X) : s.indicator (fun x ↦ f x + g x) x ≤ (F x + G x) + (F x + G x) := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      have hsum : (k : ℝ≥0∞) + k ≤ f x + g x := by simpa [s] using hx
      by_cases h₁ : (k : ℝ≥0∞) ≤ f x <;> by_cases h₂ : (k : ℝ≥0∞) ≤ g x
      · simp [F, G, h₁, h₂]
      · simpa [F, G, h₁, h₂] using add_le_add (le_refl (f x)) ((le_of_not_ge h₂).trans h₁)
      · simpa [F, G, h₁, h₂] using add_le_add ((le_of_not_ge h₁).trans h₂) (le_refl (g x))
      · exact False.elim ((not_lt_of_ge hsum) (ENNReal.add_lt_add (lt_of_not_ge h₁) (lt_of_not_ge h₂)))
    · simp [indicator_of_notMem hx]
  refine ⟨k + k, fun μ hμ ↦ ?_⟩
  have hF : ∫⁻ x, F x ∂μ ≤ δ := by
    rw [show (∫⁻ x, F x ∂μ) = ∫⁻ x in {x | (k : ℝ≥0∞) ≤ f x}, f x ∂μ from
      lintegral_indicator (measurableSet_le measurable_const hfm) f]
    exact (setLIntegral_le_of_le (le_max_left a b)).trans (ha μ hμ)
  have hG : ∫⁻ x, G x ∂μ ≤ δ := by
    rw [show (∫⁻ x, G x ∂μ) = ∫⁻ x in {x | (k : ℝ≥0∞) ≤ g x}, g x ∂μ from
      lintegral_indicator (measurableSet_le measurable_const hgm) g]
    exact (setLIntegral_le_of_le (le_max_right a b)).trans (hb μ hμ)
  rw [← lintegral_indicator hs]
  apply (lintegral_mono hpoint).trans
  simp only [lintegral_add_left (show Measurable (fun x ↦ F x + G x) from hFm.add hGm),
    lintegral_add_left hFm]
  calc
    _ ≤ (δ + δ) + (δ + δ) := add_le_add (add_le_add hF hG) (add_le_add hF hG)
    _ = ε := by simp [δ, ENNReal.add_halves]

/-- An integrable cost pulled back along a common marginal is uniformly integrable for
the entire family of joint laws. -/
theorem unifIntegrableWRT_comp_of_map_eq {Y : Type*} [MeasurableSpace Y]
    {q : X → Y} (hq : Measurable q) {ν : Measure Y} (hν : ∀ μ ∈ K, μ.map q = ν)
    {g : Y → ℝ≥0∞} (hg : Measurable g) (hfin : (∫⁻ y, g y ∂ν) < ∞) :
    UnifIntegrableWRT (g ∘ q) K := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_setLIntegral_le_of_lintegral_lt_top hg hfin hε
  refine ⟨k, fun μ hμ ↦ ?_⟩
  rw [← hν μ hμ, setLIntegral_map (measurableSet_le measurable_const hg) hg hq] at hk
  exact hk

/-- Binary form of (5.2.14), for costs on the two factors of an ordinary product. -/
theorem unifIntegrableWRT_add_transportPlans {Y : Type*} [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfμ : (∫⁻ x, f x ∂μ) < ∞)
    (hgν : (∫⁻ y, g y ∂ν) < ∞) :
    UnifIntegrableWRT (fun z : X × Y ↦ f z.1 + g z.2)
      (ProbabilityMeasure.toMeasure '' transportPlans μ ν) := by
  apply UnifIntegrableWRT.add (f := f ∘ Prod.fst) (g := g ∘ Prod.snd)
  · apply unifIntegrableWRT_comp_of_map_eq measurable_fst _ hf hfμ
    rintro _ ⟨_, h, rfl⟩
    exact h.1
  · apply unifIntegrableWRT_comp_of_map_eq measurable_snd _ hg hgν
    rintro _ ⟨_, h, rfl⟩
    exact h.2
  · exact hf.comp measurable_fst
  · exact hg.comp measurable_snd

/-- Remark 5.2.3. Integrable coordinate costs have a uniformly integrable sum across all
joint laws with the prescribed marginals. No topology or tightness is needed. -/
theorem unifIntegrableWRT_sum_multiplePlans {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : (i : ι) → ProbabilityMeasure (E i))
    (g : (i : ι) → E i → ℝ≥0∞) (hm : ∀ i, Measurable (g i))
    (hfin : ∀ i, (∫⁻ y, g i y ∂(μ i)) < ∞) :
    UnifIntegrableWRT (fun x : ∀ i, E i ↦ ∑ i, g i (x i))
      (ProbabilityMeasure.toMeasure '' multiplePlans μ) := by
  classical
  have hcoord (i : ι) : UnifIntegrableWRT (fun x : ∀ j, E j ↦ g i (x i))
      (ProbabilityMeasure.toMeasure '' multiplePlans μ) := by
    apply unifIntegrableWRT_comp_of_map_eq (measurable_pi_apply i) _ (hm i) (hfin i)
    rintro _ ⟨γ, hγ, rfl⟩
    exact congrArg ProbabilityMeasure.toMeasure (hγ i)
  suffices h : ∀ s : Finset ι, UnifIntegrableWRT (fun x : ∀ i, E i ↦ ∑ i ∈ s, g i (x i))
      (ProbabilityMeasure.toMeasure '' multiplePlans μ) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => intro ε _; exact ⟨0, fun _ _ ↦ by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hcoord i).add ih ((hm i).comp (measurable_pi_apply i))
      (s.measurable_fun_sum fun j _ ↦ (hm j).comp (measurable_pi_apply j))

end GradientFlows
