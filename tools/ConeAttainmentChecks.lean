/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.ConeAttainment
import EVIPaper.Found.E.LETScaling

/-! codex. Boundary cases for cone attainment and weak limits of homogeneous marginals. -/
namespace ConeAttainmentChecks

open MeasureTheory EVIPaper EVIPaper.PhysicalCone EVIPaper.FiniteMeasureOps Filter Set Topology
open scoped ENNReal NNReal

/-- On an empty base the optimizer is the double-vertex probability, and the unique ordinary
plan is zero. Both attain their respective values. -/
theorem empty_base {X : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [IsEmpty X] (μ ν : FiniteMeasure X) :
    (∃ β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X),
      (β : Measure (PhysicalCone X × PhysicalCone X)) = Measure.dirac (apex, apex) ∧
      IsSphericalPlan ⟨μ⟩ ⟨ν⟩ β ∧ conePlanCost β.toFiniteMeasure = hkCostInf ⟨μ⟩ ⟨ν⟩) ∧
    (∃ γ : LogEntropyTransport.OrdinaryPlan μ ν, γ.1 = 0 ∧
      LogEntropyTransport.objective μ ν γ.1 = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2)) := by
  have zero (η : FiniteMeasure X) : η = 0 :=
    FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)
  obtain ⟨β, hβ, hv⟩ := exists_sphericalPlan_attaining_hkCostInf ⟨μ⟩ ⟨ν⟩
  obtain ⟨γ, hg, -⟩ := LogEntropyTransport.exists_ordinaryPlan_minimizes μ ν
  refine ⟨⟨β, ?_, hβ, hv⟩, ⟨γ, FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _), hg⟩⟩
  rw [zero μ, zero ν] at hβ
  exact hβ.eq_dirac_of_zero

/-- With one arbitrary endpoint and one zero endpoint, the minimum is the mass of the former.
The ordinary minimizer is zero. -/
theorem one_zero_endpoint (μ : FiniteMeasure ℝ) :
    ∃ γ : LogEntropyTransport.OrdinaryPlan μ 0, γ.1 = 0 ∧
      LogEntropyTransport.objective μ 0 γ.1 = (μ : Measure ℝ) univ := by
  obtain ⟨γ, he, hm⟩ := LogEntropyTransport.exists_ordinaryPlan_minimizes μ 0
  refine ⟨γ, (LogEntropyTransport.minimizes_iff_eq_zero_of_zero_endpoint (Or.inr rfl) γ.1).mp hm, ?_⟩
  rw [he, hkDistance_zero_right_sq, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private noncomputable def far (t : ℝ≥0) (ht : 0 < t) : PhysicalCone ℝ :=
  positive (0, ⟨(t : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast ht)⟩)

private noncomputable def mixture (t : ℝ≥0) (ht : 0 < t) : FiniteMeasure (PhysicalCone ℝ) :=
  (1 - t ^ 2) • pointMass apex + t ^ 2 • pointMass (far t ht)

private theorem weighted_atom_mass (c : ℝ≥0) (p : PhysicalCone ℝ) :
    (c • pointMass p).mass = c := by
  change (c • pointMass p) univ = c
  rw [FiniteMeasure.smul_apply]
  simp [pointMass]

private theorem mixture_probability (t : ℝ≥0) (ht : 0 < t) (h1 : t ≤ 1) :
    IsProbabilityMeasure (mixture t ht : Measure (PhysicalCone ℝ)) := by
  constructor
  have hw : t ^ 2 ≤ 1 := pow_le_one₀ (bot_le : 0 ≤ t) h1
  change (((1 - t ^ 2) • Measure.dirac (apex : PhysicalCone ℝ) +
    t ^ 2 • Measure.dirac (far t ht)) : Measure _) univ = 1
  simp
  apply tsub_add_cancel_of_le
  exact_mod_cast hw

private theorem mixture_marginal (t : ℝ≥0) (ht : 0 < t) :
    homogeneousMarginal (mixture t ht : Measure (PhysicalCone ℝ)) = Measure.dirac 0 := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf]
  change (∫⁻ p, liftTest f p ∂((1 - t ^ 2) • Measure.dirac (apex : PhysicalCone ℝ) +
    t ^ 2 • Measure.dirac (far t ht))) = _
  simp only [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, liftTest_apex,
    far, liftTest_positive, ENNReal.smul_def, smul_eq_mul, mul_zero, zero_add]
  rw [← mul_assoc, ENNReal.ofReal_pow (inv_nonneg.mpr t.coe_nonneg), ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast ht), ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_inv ht.ne',
    ← ENNReal.coe_pow, ← ENNReal.coe_mul]
  simp [ht.ne']

/-- Probabilities can converge narrowly to the apex while their homogeneous marginals stay
equal to a fixed unit atom. Thus the endpoint constraint can fail for an unbounded-radius
family even on the real line. -/
theorem loss_of_homogeneous_marginal :
    ∃ seq : ℕ → ProbabilityMeasure (PhysicalCone ℝ),
      Tendsto seq atTop (𝓝 ⟨Measure.dirac apex, Measure.dirac.isProbabilityMeasure⟩) ∧
      (∀ n, homogeneousMarginal (seq n).toMeasure = Measure.dirac 0) ∧
      homogeneousMarginal (Measure.dirac (apex : PhysicalCone ℝ)) = 0 := by
  let t (n : ℕ) := (1 / 2 : ℝ≥0) ^ n
  have ht (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have h1 (n : ℕ) : t n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlim : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let seq (n : ℕ) : ProbabilityMeasure (PhysicalCone ℝ) :=
    ⟨mixture (t n) (ht n), mixture_probability _ _ (h1 n)⟩
  refine ⟨seq, ?_, fun n ↦ mixture_marginal _ (ht n), ?_⟩
  · apply (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mpr
    change Tendsto (fun n ↦ mixture (t n) (ht n)) atTop (𝓝 (pointMass apex))
    have hw : Tendsto (fun n ↦ t n ^ 2) atTop (𝓝 0) := by simpa using hlim.pow 2
    have hv : Tendsto (fun n ↦ (t n ^ 2) • pointMass (far (t n) (ht n))) atTop (𝓝 0) := by
      apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
      simpa only [weighted_atom_mass] using hw
    have ha := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub hw
    simpa only [mixture, tsub_zero, one_smul, add_zero] using
      ((ha.smul (tendsto_const_nhds (x := pointMass (apex : PhysicalCone ℝ)))).add hv)
  · apply Measure.ext_of_lintegral
    intro f hf
    simp [lintegral_homogeneousMarginal _ hf, liftTest, apex]

#print axioms empty_base
#print axioms one_zero_endpoint
#print axioms loss_of_homogeneous_marginal

end ConeAttainmentChecks
