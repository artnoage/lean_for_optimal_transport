/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.NoUphill
import EVIPaper.Inst.Sec5.CompactMinimisers

/-! codex. Boundary and application checks for Proposition 5.5 and the quadratic refinement. -/

namespace HKDensityChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] (m : Measure X) [IsFiniteMeasure m]

/-- For positive unit slope and τ = 1/2 the lower density is at least 1/4.
A compact base supplies an actual minimiser and the lower bound excludes the zero target. -/
theorem positive_linear_lower [CompactSpace X] (hm : m univ ≠ 0) (μ : HKMeasure X)
    (hac : μ.toFiniteMeasure.toMeasure ≪ m) (hρ : ∀ᵐ x ∂m, 1 ≤ measureDensity μ m x) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ c) :=
      ⟨convexOn_id (convex_Ici 0), rfl, continuous_id.continuousWithinAt⟩
    let φ := fun z : HKMeasure X ↦ relaxedEnergy _ hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    ∃ ν, IsMMStep φ (1 / 2) μ ν ∧ ν.toFiniteMeasure ≠ 0 ∧
      ∀ᵐ x ∂m, 1 / 4 ≤ measureDensity ν m x := by
  intro hE φ
  have hτ : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨ν, hs⟩ := (cp_exist_hk m hE (a := 0) (b := 0) le_rfl le_rfl
    (fun c hc ↦ by simpa using hc) hτ (by norm_num) μ).1
  have hμ := ne_zero_of_density_pos m hm (hρ.mono fun _ h ↦ zero_lt_one.trans_le h)
  have he : IsEnergySubgradient (fun c : ℝ ↦ c) 1 1 := by intro r _; simp
  have h := cp_density_hk_lower m hE hτ hμ hac hs zero_lt_one hρ zero_lt_one he
  exact ⟨ν, hs, cp_density_hk_ne_zero m hE hτ hm hac hs zero_lt_one hρ, by norm_num at h ⊢; exact h⟩

/-- With slope -1, τU = 1/4 is the included endpoint of the exponential estimate.
The first rational band is [1,4] and its upper exponential estimate is exp 2. -/
theorem negative_linear_endpoint (hm : m univ ≠ 0) (v : ℕ → HKMeasure X)
    (hac : (v 0).toFiniteMeasure.toMeasure ≪ m)
    (hρ : ∀ᵐ x ∂m, measureDensity (v 0) m x = 1) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ -c) :=
      ⟨(concaveOn_id (convex_Ici 0)).neg, neg_zero, continuous_neg.continuousWithinAt⟩
    let φ := fun z : HKMeasure X ↦ relaxedEnergy _ hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    IsMMStep φ (1 / 4) (v 0) (v 1) →
      ∀ᵐ x ∂m, 1 ≤ measureDensity (v 1) m x ∧ measureDensity (v 1) m x ≤ 4 ∧
        measureDensity (v 1) m x ≤ Real.exp 2 := by
  intro hE φ hs
  have steps (j : ℕ) (hj : j < 1) : IsMMStep φ (1 / 4) (v j) (v (j + 1)) := by
    have : j = 0 := by omega
    simpa [this] using hs
  have he : IsEnergySubgradient (fun c : ℝ ↦ -c) 1 (-1) := by intro r _; linarith
  have h := cp_density_hk_iter m hE (by norm_num : (0 : ℝ) < 1 / 4) hm v hac steps
    zero_lt_one le_rfl (hρ.mono fun _ h ↦ ⟨h.ge, h.le⟩) he he (by norm_num) 1 le_rfl
  have hrat := h.2.1
  have hexp := h.2.2 (by norm_num)
  norm_num at hrat hexp
  filter_upwards [hrat.1, hrat.2, hexp.2] with x hl hu he
  exact ⟨hl, hu, he⟩

/-- For the density -√c, the slope bound holds with K = 1/2. The resulting radius
majorant grows by τ per time step, including arbitrarily large steps if minimisers exist. -/
theorem negative_sqrt_quadratic (hm : m univ ≠ 0) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (v : ℕ → HKMeasure X) (hac : (v 0).toFiniteMeasure.toMeasure ≪ m) {ℓ u : ℝ}
    (hℓ : 0 < ℓ) (hρ : ∀ᵐ x ∂m, ℓ ≤ measureDensity (v 0) m x ∧ measureDensity (v 0) m x ≤ u) :
    let hE : IsEnergyDensity (fun c : ℝ ↦ -Real.sqrt c) :=
      ⟨Real.strictConcaveOn_sqrt.concaveOn.neg, by simp, Real.continuous_sqrt.neg.continuousWithinAt⟩
    let φ := fun z : HKMeasure X ↦ relaxedEnergy _ hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    (∀ j < N, IsMMStep φ τ (v j) (v (j + 1))) → ∀ n ≤ N, ∀ᵐ x ∂m,
      measureDensity (v n) m x ≤ (Real.sqrt (max u 1) + n * τ) ^ 2 := by
  intro hE φ steps
  have slope (c : ℝ) (hc : 1 ≤ c) :
      -(1 / 2) / Real.sqrt c ≤ derivWithin (fun z ↦ -Real.sqrt z) (Ioi c) c := by
    have hpos := zero_lt_one.trans_le hc
    have hd : HasDerivAt (fun z : ℝ ↦ -Real.sqrt z) (-(1 / (2 * Real.sqrt c))) c :=
      (Real.hasDerivAt_sqrt hpos.ne').neg
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi c)]
    exact le_of_eq (by field_simp [(Real.sqrt_pos.2 hpos).ne'])
  intro n hn
  have h := (cp_density_hk_quadratic m hE hτ hm v hac steps hℓ zero_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hρ slope n hn).2
  simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_mul] using h

#print axioms positive_linear_lower
#print axioms negative_linear_endpoint
#print axioms negative_sqrt_quadratic

end HKDensityChecks
