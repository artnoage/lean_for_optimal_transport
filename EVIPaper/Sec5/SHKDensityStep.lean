module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.BalancedDensitySplice
public import EVIPaper.Sec5.ProbabilityDensityBands

/-! Author: codex. The equal-mass comparison for the exact maximum principle,
Proposition 5.7. It uses optimal cone plans and the relaxed energy on finite measures. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Filter Set PhysicalCone Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ}

private theorem exists_closer_equal_mass_of_gaps (hE : IsEnergyDensity E)
    {μ ν : FiniteMeasure X} (hν : ν.toMeasure ≪ m) (M : ℝ≥0) (hM : μ.toMeasure ≤ M • m)
    {P : FiniteMeasure (PhysicalCone X × PhysicalCone X)} (hP : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ P)
    (hopt : halfConePlanCost P = hkCostInf ⟨μ⟩ ⟨ν⟩) (o : X)
    (hdown : ∀ᵐ z ∂P.toMeasure, 0 < radius z.1 → 0 < radius z.2 →
      measureDensity ⟨ν⟩ m (baseWithDefault o z.2) ≤ measureDensity ⟨ν⟩ m (baseWithDefault o z.1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hlow : ν.toMeasure.real {x | measureDensity ⟨ν⟩ m x ≤ a} <
      μ.toMeasure.real {x | measureDensity ⟨ν⟩ m x ≤ a})
    (hhigh : μ.toMeasure.real {x | b ≤ measureDensity ⟨ν⟩ m x} <
      ν.toMeasure.real {x | b ≤ measureDensity ⟨ν⟩ m x}) :
    ∃ η : HKMeasure X, η.toFiniteMeasure.mass = ν.mass ∧
      relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
        relaxedEnergy E hE m ⟨ν⟩ (energyNegative_ne_top_of_finite_reference hE m ⟨ν⟩) ∧
      hkDistance ⟨μ⟩ η < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  obtain ⟨α, hα, hαle, hdα⟩ := hP.exists_closer_add_on_low_band hopt o
    (measureDensity_measurable ⟨ν⟩ m) hdown a hlow
  obtain ⟨β, H, hβ, hβle, hH, hdβ⟩ := hP.exists_closer_remove_on_high_band hopt o
    (measureDensity_measurable ⟨ν⟩ m) hdown b hhigh
  obtain ⟨p, q, ζ, hp, hq, hw, hζ, hdζ⟩ := exists_balanced_closer_mix hα hβ hH hdα hdβ
  let A := p • α
  let B := q • β
  have hA : A.toMeasure ≤ M • m.restrict {x | measureDensity ⟨ν⟩ m x ≤ a} := by
    rw [← Measure.restrict_smul]
    exact ((measure_smul_le_self_of_le_one _ hp).trans hαle).trans
      (Measure.restrict_mono subset_rfl hM)
  have hB : B.toMeasure ≤ ν.toMeasure.restrict {x | b ≤ measureDensity ⟨ν⟩ m x} :=
    (measure_smul_le_self_of_le_one _ hq).trans hβle
  have hweights : A.toMeasure univ = B.toMeasure univ := by
    rw [← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass, hw]
  obtain ⟨t, ht, ht₁, henergy⟩ := exists_relaxedEnergy_le_of_density_band_transfer
    (ν := ⟨ν⟩) hE m hν A.toMeasure B.toMeasure M hA hB hweights ha hab
  have hsum : t + (1 - t) = 1 := add_tsub_cancel_of_le ht₁.le
  let η : FiniteMeasure X := t • ζ + (1 - t) • ν
  have hbalance : η + t • B = ν + t • A := by
    change t • ζ + (1 - t) • ν + t • B = ν + t • A
    rw [add_right_comm, ← smul_add, show ζ + B = ν + A from hζ, smul_add, add_right_comm,
      ← add_smul, hsum, one_smul]
  have hm := congrArg (fun z : FiniteMeasure X ↦ z univ) hbalance
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply, FiniteMeasure.smul_apply, smul_eq_mul] at hm
  change η.mass + t * B.mass = ν.mass + t * A.mass at hm
  rw [show A.mass = B.mass from hw] at hm
  exact ⟨⟨η⟩, add_right_cancel hm,
    henergy ⟨η⟩ (congrArg FiniteMeasure.toMeasure hbalance), hkDistance_mix_lt ht hsum hdζ le_rfl⟩

variable [CompleteSpace X]

/-- An equal-mass distance minimiser at its energy level inherits its source density
interval whenever optimal half-angle plans carry no mass uphill in the target density. -/
theorem density_bounds_of_equal_mass_minimality (hE : IsEnergyDensity E) {μ ν : HKMeasure X}
    (hμ : μ.toFiniteMeasure.toMeasure ≪ m) (hν : ν.toFiniteMeasure.toMeasure ≪ m)
    (hm : μ.toFiniteMeasure.toMeasure.real univ = ν.toFiniteMeasure.toMeasure.real univ)
    (hmin : ∀ η : HKMeasure X, η.toFiniteMeasure.mass = ν.toFiniteMeasure.mass →
      relaxedEnergy E hE m η (energyNegative_ne_top_of_finite_reference hE m η) ≤
      relaxedEnergy E hE m ν (energyNegative_ne_top_of_finite_reference hE m ν) →
      hkDistance μ ν ≤ hkDistance μ η)
    (hdown : ∀ (P : FiniteMeasure (PhysicalCone X × PhysicalCone X)), AdmissiblePlan μ ν P →
      halfConePlanCost P = hkCostInf μ ν → ∀ o : X, ∀ᵐ z ∂P.toMeasure,
        0 < radius z.1 → 0 < radius z.2 →
        measureDensity ν m (baseWithDefault o z.2) ≤ measureDensity ν m (baseWithDefault o z.1))
    {ℓ u : ℝ} (hu : 0 ≤ u)
    (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ u) :
    ∀ᵐ x ∂m, ℓ ≤ measureDensity ν m x ∧ measureDensity ν m x ≤ u := by
  apply density_bounds_of_no_separated_gaps m hμ hν hm hu hρ
  intro a b ha hab hlow hhigh
  obtain ⟨o, _⟩ := nonempty_of_measure_ne_zero (μ := μ.toFiniteMeasure.toMeasure)
    (s := {x | measureDensity ν m x ≤ a})
    (fun hz ↦ (measureReal_nonneg.trans_lt hlow).ne' (by simp [measureReal_def, hz]))
  obtain ⟨P, hP, hphys⟩ := exists_sphericalPlan_attaining_hkCostInf μ ν
  have hopt := hP.1.halfCost_eq_of_optimal hphys
  let M : ℝ≥0 := ⟨u, hu⟩
  have hM := (density_comparison m μ hμ M).2 (hρ.mono fun _ hx ↦ hx.2)
  obtain ⟨η, hmass, henergy, hcloser⟩ := exists_closer_equal_mass_of_gaps m hE hν M hM hP.1
    hopt o (hdown _ hP.1 hopt o) ha hab hlow hhigh
  exact hcloser.not_ge (hmin η hmass henergy)

end EVIPaper.Sec5
