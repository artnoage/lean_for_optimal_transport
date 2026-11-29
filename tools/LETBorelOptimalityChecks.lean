/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.ConeAttainment
import EVIPaper.Found.E.LETOptimalDensities
import EVIPaper.Found.E.LETOptimalPotentials
import EVIPaper.Found.E.LETRadial
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! codex. Concrete checks for the Borel optimality conditions, including a transported
atom, the exact angular cutoff, the signs of the infinite potentials, and an empty source. -/

namespace LETBorelOptimalityChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal NNReal

/-- For zero density on a singleton, the two roles take opposite poles.
Their signs reverse at every point outside the singleton. -/
theorem source_target_poles {τ : ℝ} (hτ : 0 < τ) :
    let φ := logDensitySourcePotential τ ({0} : Set ℝ) (fun _ ↦ 0)
    let ψ := logDensityTargetPotential τ ({0} : Set ℝ) (fun _ ↦ 0)
    φ 0 = ⊥ ∧ ψ 0 = ⊤ ∧ φ 1 = ⊤ ∧ ψ 1 = ⊥ := by
  have hp : 0 < (2 * τ)⁻¹ := by positivity
  have hn : (-(2 * τ))⁻¹ < 0 := inv_neg''.mpr (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logDensitySourcePotential, ite_eq_left (mem_singleton _), ENNReal.log_zero]
    exact EReal.coe_mul_bot_of_pos hp
  · rw [logDensityTargetPotential, ite_eq_left (mem_singleton _), ENNReal.log_zero]
    exact EReal.coe_mul_bot_of_neg hn
  · simp [logDensitySourcePotential]
  · simp [logDensityTargetPotential]

/-- Colocated endpoint atoms of masses one and four have squared HK distance one.
An attaining Borel pair has exponential factors two and one half at their common site. -/
theorem unequal_colocated_atoms :
    let μ := pointMass (0 : ℝ)
    let ν := (4 : ℝ≥0) • μ
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = 1 ∧ ∃ φ ψ, IsBorelOptimalDualPair μ ν 1 φ ψ ∧
      (dualSourceFactor 1 (φ 0)).toReal = 2 ∧ (dualTargetFactor 1 (ψ 0)).toReal = 1 / 2 := by
  intro μ ν
  have hμ : μ.toMeasure = Measure.dirac (0 : ℝ) := rfl
  have hν : ν.toMeasure = (4 : ℝ≥0) • Measure.dirac (0 : ℝ) := rfl
  have hd : hkDistance ⟨μ⟩ ⟨ν⟩ = 1 := by
    have h1 : (⟨μ⟩ : HKMeasure ℝ).scaleRadius 1 = ⟨μ⟩ :=
      congrArg HKMeasure.mk (show (1 : ℝ≥0) ^ 2 • μ = μ by rw [one_pow, one_smul])
    have h2 : (⟨μ⟩ : HKMeasure ℝ).scaleRadius 2 = ⟨ν⟩ :=
      congrArg HKMeasure.mk (congrArg (fun c : ℝ≥0 ↦ c • μ) (by norm_num : (2 : ℝ≥0) ^ 2 = 4))
    have h := hkDistance_scaleRadius_same (⟨μ⟩ : HKMeasure ℝ) 1 2
    rw [h1, h2] at h
    norm_num [hμ] at h
    exact h
  have hd2 : hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 = 1 := by rw [hd, one_pow]
  obtain ⟨γ, _, hγ⟩ := exists_ordinaryPlan_minimizes μ ν
  have hmin := (minimizes_on_ordinaryPlans_iff γ).mpr hγ
  let a := γ.1.toMeasure.fst.rnDeriv μ
  let b := γ.1.toMeasure.snd.rnDeriv ν
  have hm : γ.1.toMeasure.real univ = 2 := by
    have h := hkDistance_sq_add_twice_mass_of_minimizes γ hmin
    have m0 : μ.toMeasure.real univ = 1 := by simp [hμ, measureReal_def]
    have m1 : ν.toMeasure.real univ = 4 := by simp [hν, measureReal_def]
    linarith only [h, hd2, m0, m1]
  have ha : (a 0).toReal = 2 := by
    calc
      _ = ∫ x, (a x).toReal ∂μ.toMeasure := by rw [hμ, integral_dirac]
      _ = γ.1.toMeasure.fst.real univ := Measure.integral_toReal_rnDeriv γ.2.1
      _ = 2 := by simpa only [measureReal_def, Measure.fst_univ] using hm
  have hb : (b 0).toReal = 1 / 2 := by
    have h : 4 * (b 0).toReal = 2 := by
      calc
        _ = ∫ y, (b y).toReal ∂ν.toMeasure := by
          rw [hν, integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
          norm_num
        _ = γ.1.toMeasure.snd.real univ := Measure.integral_toReal_rnDeriv γ.2.2
        _ = 2 := by simpa only [measureReal_def, Measure.snd_univ] using hm
    linarith
  let S : Set ℝ := {0}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hs : μ.toMeasure Sᶜ = 0 := by simp [hμ, S]
  have ht : ν.toMeasure Sᶜ = 0 := by simp [hν, S]
  have hp : ∀ x ∈ S, ∀ y ∈ S, Real.cos (min (dist x y) (Real.pi / 2)) ^ 2 ≤
      (a x).toReal * (b y).toReal := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = 0)
    norm_num [ha, hb, Real.pi_div_two_pos.le]
  have hτ : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨hd2, _, _, isBorelOptimalDualPair_logDensity_of_minimizes γ hmin hτ hS hS hs ht hp, ?_, ?_⟩
  · rw [dualSourceFactor_logDensitySourcePotential hτ a (mem_singleton 0)]
    exact ha
  · rw [dualTargetFactor_logDensityTargetPotential hτ b (mem_singleton 0)]
    exact hb

private theorem support_dirac_real (x : ℝ) : (Measure.dirac x).support = {x} := by
  refine le_antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_) ?_
  · simp [ae_dirac_eq]
  · apply singleton_subset_iff.mpr
    simpa [ae_dirac_eq] using (Measure.support_mem_ae (μ := Measure.dirac x))

/-- At exactly π/2 the zero plan is optimal. Both marginals of every optimizer are zero,
both atoms are in the far supports, and their canonical densities vanish there. -/
theorem exact_cutoff_atoms :
    let k := Real.pi / 2
    let μ := pointMass (0 : ℝ)
    let ν := pointMass k
    (∀ π, objective μ ν 0 ≤ objective μ ν π) ∧
    ∀ γ : OrdinaryPlan μ ν, (∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) →
      γ.1.toMeasure.fst = 0 ∧ γ.1.toMeasure.snd = 0 ∧
      (0 : ℝ) ∈ farSupport μ.toMeasure ν.toMeasure ∧ k ∈ farSupport ν.toMeasure μ.toMeasure ∧
      γ.1.toMeasure.fst.rnDeriv μ 0 = 0 ∧ γ.1.toMeasure.snd.rnDeriv ν k = 0 := by
  intro k μ ν
  have hd : dist (0 : ℝ) k = k := by
    simp [Real.dist_eq, k, abs_of_nonneg Real.pi_div_two_pos.le]
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({k} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = k)
    exact hd.ge
  have hzero := minimizes_iff_eq_zero_of_separated (measurableSet_singleton k) hsep μ ν
    (by simp [μ, pointMass]) (by simp [ν, pointMass])
  refine ⟨(hzero 0).mpr rfl, ?_⟩
  intro γ hmin
  have hγ := (hzero γ.1).mp ((minimizes_on_ordinaryPlans_iff γ).mp hmin)
  have hs : (0 : ℝ) ∈ farSupport μ.toMeasure ν.toMeasure := by
    simp [μ, ν, pointMass, farSupport, support_dirac_real, Metric.thickening_singleton,
      Metric.mem_ball, hd, k]
  have ht : k ∈ farSupport ν.toMeasure μ.toMeasure := by
    simp [μ, ν, pointMass, farSupport, support_dirac_real, Metric.thickening_singleton,
      Metric.mem_ball, dist_comm k 0, hd, k]
  obtain ⟨A, B, hA, hB, _, _⟩ := exists_optimal_density_sets γ hmin
  have hx : 0 ∈ A := by
    simpa [μ, pointMass, ae_dirac_eq] using (ae_iff.mpr hA.conull : ∀ᵐ x ∂μ.toMeasure, x ∈ A)
  have hy : k ∈ B := by
    simpa [ν, pointMass, ae_dirac_eq] using (ae_iff.mpr hB.conull : ∀ᵐ y ∂ν.toMeasure, y ∈ B)
  exact ⟨by simp [hγ], by simp [hγ], hs, ht, hA.zero_far 0 hx hs, hB.zero_far k hy ht⟩

/-- A zero source and a unit target have an attaining pair with source constantly positive
infinity and target positive infinity at its atom. The signed integral at time one is 1/2. -/
theorem zero_source_unit_target :
    let ν := pointMass (0 : ℝ)
    ∃ φ ψ, IsBorelOptimalDualPair 0 ν 1 φ ψ ∧ (∀ x, φ x = ⊤) ∧ ψ 0 = ⊤ ∧
      ((∫ y, (dualTargetPotential 1 (ψ y)).toReal ∂ν.toMeasure) -
        ∫ x, (dualSourcePotential 1 (φ x)).toReal ∂(0 : Measure ℝ)) = 1 / 2 := by
  intro ν
  let γ : OrdinaryPlan 0 ν := ⟨0, by simp⟩
  have hmin := (minimizes_on_ordinaryPlans_iff γ).mpr
    ((minimizes_iff_eq_zero_of_zero_endpoint (μ := 0) (ν := ν) (Or.inl rfl) 0).mpr rfl)
  have hdual := isBorelOptimalDualPair_logDensity_of_minimizes γ hmin zero_lt_one
    (S := ∅) (T := univ) MeasurableSet.empty MeasurableSet.univ (by simp) (by simp) (by simp)
  have hr : γ.1.toMeasure.snd.rnDeriv ν 0 = 0 := by
    simpa [γ, ν, pointMass, Filter.EventuallyEq, ae_dirac_eq] using
      Measure.rnDeriv_zero (Measure.dirac (0 : ℝ))
  refine ⟨_, _, hdual, fun x ↦ by simp [logDensitySourcePotential], ?_, ?_⟩
  · rw [logDensityTargetPotential, ite_eq_left (mem_univ _), hr, ENNReal.log_zero]
    exact EReal.coe_mul_bot_of_neg (by norm_num)
  · calc
      _ = hkDistance ⟨0⟩ ⟨ν⟩ ^ 2 / (2 * 1) := by
        simpa only [FiniteMeasure.toMeasure_zero] using hdual.value_eq.symm
      _ = 1 / 2 := by rw [hkDistance_zero_left_sq]; norm_num [ν, pointMass]

/-- The source representative vanishes only at zero, while the target factor equals one.
The inequality holds product-almost everywhere. A conull Cartesian rectangle on which
it holds pointwise for this representative must omit zero from the source set. -/
theorem exceptional_representative_at_zero :
    let a := fun x : ℝ ↦ if x = 0 then (0 : ℝ≥0∞) else 1
    (∀ᵐ z ∂(volume : Measure ℝ).prod (Measure.dirac (0 : ℝ)),
      ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) ≤ a z.1) ∧
    (∃ S T : Set ℝ, MeasurableSet S ∧ MeasurableSet T ∧ volume Sᶜ = 0 ∧
      (Measure.dirac (0 : ℝ)) Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤ a x) ∧
    ∀ S T : Set ℝ, MeasurableSet T → (Measure.dirac (0 : ℝ)) Tᶜ = 0 →
      (∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤ a x) → 0 ∉ S := by
  intro a
  have ha : Measurable a := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), a x ≠ ⊤ := ae_of_all _ fun x ↦ by
    by_cases h : x = 0 <;> simp [a, h]
  have hz : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
  have hp : ∀ᵐ z ∂(volume : Measure ℝ).prod (Measure.dirac (0 : ℝ)),
      ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) ≤ a z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with z h
    simp only [a, ite_eq_right h]
    exact ENNReal.ofReal_le_one.mpr (Real.cos_sq_le_one _)
  have hp' := hp.mono (fun z hz' ↦ (mul_one (a z.1)).symm ▸ hz')
  obtain ⟨S, T, hS, hT, hs, ht, _, _, _, _, hc⟩ := exists_conull_finite_ennreal_cos_sq_le_mul_of_ae
    volume (Measure.dirac (0 : ℝ)) ha (measurable_const (a := (1 : ℝ≥0∞))) hf
    (ae_of_all _ fun _ ↦ ENNReal.one_ne_top) hp'
  refine ⟨hp, ⟨S, T, hS, hT, hs, ht, fun x hx y hy ↦ by simpa using hc x hx y hy⟩, ?_⟩
  intro U V mV hV hrect hU₀
  have hV₀ := (ae_dirac_iff mV).mp (show ∀ᵐ y ∂Measure.dirac (0 : ℝ), y ∈ V from hV)
  simpa [a] using hrect 0 hU₀ 0 hV₀

#print axioms source_target_poles
#print axioms unequal_colocated_atoms
#print axioms exact_cutoff_atoms
#print axioms zero_source_unit_target
#print axioms exceptional_representative_at_zero

end LETBorelOptimalityChecks
