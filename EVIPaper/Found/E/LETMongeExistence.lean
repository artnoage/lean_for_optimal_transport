module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeGraph
import Mathlib.Tactic

/-! codex. A graph carrying an optimal LET plan becomes a Monge transport–growth pair when its
amplitude satisfies the cosine calibration. The inverse target density recovers the complete
target under the no-residual condition, and the LET mass identity gives the cost in LMS23
Problem 2.9 and Corollary 3.5. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set Filter
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X} {τ : ℝ} {f g : X → EReal}
  {T : X → X} {q : X → ℝ≥0}

private theorem growth_sq_eq_source_mul_inv_target {a b : ℝ≥0∞} {q : ℝ≥0} {c : ℝ}
    (hfin : a ≠ ⊤) (hc : 0 < c) (hcal : (q : ℝ) * c = a.toReal)
    (hcontact : a ≠ 0 → a * b = ENNReal.ofReal (c ^ 2)) :
    (q : ℝ≥0∞) ^ 2 = a * b⁻¹ := by
  by_cases hzero : a = 0
  · have hq : (q : ℝ) = 0 := (mul_eq_zero.mp (by simpa [hzero] using hcal)).resolve_right hc.ne'
    have hz : q = 0 := NNReal.coe_eq_zero.mp hq
    simp [hz, hzero]
  have h := hcontact hzero
  have hb : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact ((ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc)).ne' h.symm)
  have hb' : b ≠ ⊤ := by
    rintro rfl
    rw [ENNReal.mul_top hzero] at h
    exact ENNReal.ofReal_ne_top h.symm
  have hprod : a.toReal * b.toReal = c ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal h
  have hqB : (q : ℝ) * b.toReal = c := by
    apply mul_right_cancel₀ hc.ne'
    calc
      (q : ℝ) * b.toReal * c = ((q : ℝ) * c) * b.toReal := by ring
      _ = c * c := by rw [hcal, hprod, pow_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (ENNReal.mul_ne_top hfin (ENNReal.inv_ne_top.mpr hb))).mp
  simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [← div_eq_mul_inv, eq_div_iff (ENNReal.toReal_pos hb hb').ne', pow_two, mul_assoc, hqB, hcal]

/-- The two real calibration identities on a graph determine the squared growth. The second identity
is the finite-contact law of the optimal plan. On the source residual the amplitude vanishes. -/
theorem ae_growth_sq_eq_source_mul_inv_target_of_minimizes (h : IsBorelOptimalDualPair μ ν τ f g)
    (hτ : 0 < τ) (η : FiniteMeasure (X × X))
    (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π)
    (hT : Measurable T) (hgraph : ∀ᵐ z ∂η.toMeasure, z.2 = T z.1)
    (hshort : ∀ᵐ x ∂μ.toMeasure, dist x (T x) < Real.pi / 2)
    (hcal : ∀ᵐ x ∂μ.toMeasure, (q x : ℝ) * hopfLaxCos (dist x (T x)) = (dualSourceFactor τ (f x)).toReal) :
    ∀ᵐ x ∂μ.toMeasure, (q x : ℝ≥0∞) ^ 2 =
      dualSourceFactor τ (f x) * (dualTargetFactor τ (g (T x)))⁻¹ := by
  let A := fun x ↦ dualSourceFactor τ (f x)
  let B := fun y ↦ dualTargetFactor τ (g y)
  have mA : Measurable A := (measurable_dualSourceFactor τ).comp h.measurable_source
  have mB : Measurable B := (measurable_dualTargetFactor τ).comp h.measurable_target
  let P := fun z : X × X ↦ A z.1 * B z.2 = ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2)
  have mC : Measurable (fun z : X × X ↦ ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2)) := by
    unfold hopfLaxCos
    fun_prop
  have mP : MeasurableSet {z | P z} := measurableSet_eq_fun ((mA.comp measurable_fst).mul
    (mB.comp measurable_snd)) mC
  have pc : ∀ᵐ z ∂η.toMeasure, P z := (h.marginals_and_finite_contact hτ η hmin).2.2.mono
    fun _ hz ↦ dualFactor_product_of_logFiniteContact hτ hz
  rw [graphPlan_eq_of_minimizes h hτ η hmin hT hgraph] at pc
  have mgraph : Measurable (fun x ↦ (x, T x)) := measurable_id.prodMk hT
  have reached := (ae_withDensity_iff mA).mp ((ae_map_iff mgraph.aemeasurable mP).mp pc)
  filter_upwards [reached, hshort, hcal, ae_lt_top mA h.sourceFactor_lt_top.ne] with x hp hd he hfin
  exact growth_sq_eq_source_mul_inv_target hfin.ne (hopfLaxCos_pos dist_nonneg hd) he hp

omit [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Cancelling the positive target density after pushing the source graph gives its full target. -/
private theorem transportGrowthMeasure_eq_of_mapped_density {A B : X → ℝ≥0∞}
    (mA : Measurable A) (mB : Measurable B) (hT : Measurable T) (hq : Measurable q)
    (hmap : (μ.toMeasure.withDensity A).map T = ν.toMeasure.withDensity B)
    (hB : ∀ᵐ y ∂ν.toMeasure, B y ≠ 0) (hB' : ∀ᵐ y ∂ν.toMeasure, B y ≠ ⊤)
    (hratio : ∀ᵐ x ∂μ.toMeasure, (q x : ℝ≥0∞) ^ 2 = A x * (B (T x))⁻¹) :
    transportGrowthMeasure μ.toMeasure T q = ν.toMeasure := by
  apply Measure.ext_of_lintegral
  intro U mU
  rw [lintegral_transportGrowthMeasure μ.toMeasure hT hq mU]
  calc
    _ = ∫⁻ x, A x * ((B (T x))⁻¹ * U (T x)) ∂μ.toMeasure :=
      lintegral_congr_ae (hratio.mono fun x hx ↦ by rw [hx, mul_assoc])
    _ = ∫⁻ x, (B (T x))⁻¹ * U (T x) ∂μ.toMeasure.withDensity A :=
      (lintegral_withDensity_eq_lintegral_mul _ mA ((mB.comp hT).inv.mul (mU.comp hT))).symm
    _ = ∫⁻ y, (B y)⁻¹ * U y ∂ν.toMeasure.withDensity B := by
      rw [← hmap]
      exact (lintegral_map (show Measurable (fun y ↦ (B y)⁻¹ * U y) from mB.inv.mul mU) hT).symm
    _ = ∫⁻ y, U y ∂(ν.toMeasure.withDensity B).withDensity (fun y ↦ (B y)⁻¹) :=
      (lintegral_withDensity_eq_lintegral_mul _ mB.inv mU).symm
    _ = _ := by rw [withDensity_inv_same mB hB hB']

/-- The calibrated graph of a LET optimizer transports the original source onto the full target.
The amplitude is square-integrable and its real Monge cost is the squared HK distance. -/
theorem monge_push_and_cost_of_minimizes (h : IsBorelOptimalDualPair μ ν τ f g) (hτ : 0 < τ)
    (η : FiniteMeasure (X × X)) (hmin : ∀ π : FiniteMeasure (X × X), objective μ ν η ≤ objective μ ν π)
    (hT : Measurable T) (hq : Measurable q) (hgraph : ∀ᵐ z ∂η.toMeasure, z.2 = T z.1)
    (hB : ∀ᵐ y ∂ν.toMeasure, dualTargetFactor τ (g y) ≠ 0)
    (hshort : ∀ᵐ x ∂μ.toMeasure, dist x (T x) < Real.pi / 2)
    (hcal : ∀ᵐ x ∂μ.toMeasure, (q x : ℝ) * hopfLaxCos (dist x (T x)) = (dualSourceFactor τ (f x)).toReal) :
    transportGrowthMeasure μ.toMeasure T q = ν.toMeasure ∧
      Integrable (fun x ↦ (q x : ℝ) ^ 2) μ.toMeasure ∧
      (∫ x, 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist x (T x)) ∂μ.toMeasure) =
        hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 := by
  let A := fun x ↦ dualSourceFactor τ (f x)
  let B := fun y ↦ dualTargetFactor τ (g y)
  have mA : Measurable A := (measurable_dualSourceFactor τ).comp h.measurable_source
  have mB : Measurable B := (measurable_dualTargetFactor τ).comp h.measurable_target
  obtain ⟨hfst, hsnd, _⟩ := h.marginals_and_finite_contact hτ η hmin
  have hmap : (μ.toMeasure.withDensity A).map T = ν.toMeasure.withDensity B := by
    rw [hsnd, graphPlan_eq_of_minimizes h hτ η hmin hT hgraph]
    exact (Measure.snd_map_prodMk (show Measurable (fun x : X ↦ x) from measurable_id) hT).symm
  have hratio := ae_growth_sq_eq_source_mul_inv_target_of_minimizes h hτ η hmin hT hgraph hshort hcal
  have hpush := transportGrowthMeasure_eq_of_mapped_density mA mB hT hq hmap hB
    ((ae_lt_top mB h.targetFactor_lt_top.ne).mono fun _ hy ↦ hy.ne) hratio
  have hiq := integrable_sq_of_transportGrowthMeasure_eq hT hq hpush
  have hqmass := integral_sq_of_transportGrowthMeasure_eq hT hq hpush
  have hiA := integrable_toReal_of_lintegral_ne_top mA.aemeasurable h.sourceFactor_lt_top.ne
  have hAmass : (∫ x, (A x).toReal ∂μ.toMeasure) = η.toMeasure.real univ := by
    rw [integral_toReal mA.aemeasurable (ae_lt_top mA h.sourceFactor_lt_top.ne), measureReal_def]
    congr 1
    rw [← Measure.fst_univ (ρ := η.toMeasure), ← hfst, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  obtain ⟨hm, hn⟩ := marginals_ac_of_objective_ne_top (objective_ne_top_of_minimizes hmin)
  have hmass := hkDistance_sq_add_twice_mass_of_minimizes (⟨η, hm, hn⟩ : OrdinaryPlan μ ν)
    (fun π ↦ hmin π.1)
  refine ⟨hpush, hiq, ?_⟩
  calc
    _ = ∫ x, (1 + (q x : ℝ) ^ 2) - 2 * (A x).toReal ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards [hcal] with x hx
      change _ = _ - 2 * (dualSourceFactor τ (f x)).toReal
      rw [← hx, mul_assoc]
    _ = μ.toMeasure.real univ + ν.toMeasure.real univ - 2 * η.toMeasure.real univ := by
      have hsum : Integrable (fun x ↦ 1 + (q x : ℝ) ^ 2) μ.toMeasure :=
        (integrable_const (1 : ℝ)).add hiq
      rw [integral_sub hsum (hiA.const_mul 2),
        integral_add (integrable_const (1 : ℝ)) hiq, integral_const_mul, hAmass, hqmass, integral_const,
        smul_eq_mul, mul_one]
    _ = _ := by linarith only [hmass]

end EVIPaper.LogEntropyTransport
