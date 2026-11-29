/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec5.RegularSetInvariance
import EVIPaper.Inst.Sec5.NoUphill

/-! Author: codex. Checks at the initial and last indices of Lemma 5.23. -/

namespace InvariantSetChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MeasureTheory Set

section Boundary

variable {Y : Type*} [MetricSpace Y] {φ : Y → EReal}

/-- With one time step on the horizon, use the largest allowed step. The initial
point has a successor, and every possible successor belongs to the certified set. -/
theorem first_and_last_at_cutoff {A : Set Y} {ℓ τ : ℝ} {μ : Y}
    (h : Horizon φ ℓ A μ τ τ) :
    μ ∈ A ∧ (∃ v, IsMMStep φ τ μ v) ∧ ∀ v, IsMMStep φ τ μ v → v ∈ A := by
  have hN : ⌈τ / τ⌉₊ = 1 := by simp [h.pos.ne']
  have hzero := h.solvable τ h.pos le_rfl (fun _ ↦ μ) rfl 0 (Nat.zero_le _) (by simp)
  refine ⟨hzero.1, hzero.2 (by omega), fun v hstep ↦ ?_⟩
  let U (k : ℕ) := if k = 0 then μ else v
  have hsteps : ∀ k < 1, IsMMStep φ τ (U k) (U (k + 1)) := by
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa [U] using hstep
  simpa [U] using (h.solvable τ h.pos le_rfl U (by simp [U]) 1 hN.ge hsteps).1

/-- Index zero represents the printed index two, including the slope cut at two. -/
theorem regular_index_zero {dens : ℕ → Set Y} (μ : Y) :
    μ ∈ regularSet φ dens 0 ↔ μ ∈ dens 0 ∧ metricSlope φ μ ≤ ((2 : ℝ) : EReal) := by
  simp [regularSet]

end Boundary

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  (m : Measure X) [IsFiniteMeasure m] {E : ℝ → ℝ} (hE : IsEnergyDensity E)

/-- For SHK and nonnegative convexity modulus, a full unit step is allowed.
At initial index zero and time one the printed slope estimate gives index two. -/
theorem shk_unit_cutoff (μ : SHKMeasure X) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ 0 → μ ∈ regularSet φ dens 0 →
      μ ∈ regularSet φ dens 2 ∧ (∃ v, IsMMStep φ 1 μ v) ∧
      ∀ v, IsMMStep φ 1 μ v → v ∈ regularSet φ dens 2 := by
  intro φ dens hw hμ
  have hH := cp_invariance_shk_regular_horizon m hE 0 (T := 1) zero_le_one hw μ hμ
  apply first_and_last_at_cutoff (ℓ := 0)
  simpa [ell] using hH

/-- At zero elapsed time the only index is zero, which requires no previously chosen step. -/
theorem shk_zero_horizon (μ : SHKMeasure X) :
    let φ := fun z : SHKMeasure X ↦ relaxedEnergy E hE m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)
    let dens := fun j ↦ {z : SHKMeasure X | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ 0 → μ ∈ regularSet φ dens 0 → μ ∈ regularSet φ dens 2 := by
  intro φ dens hw hμ
  have hH := cp_invariance_shk_regular_horizon m hE 0 (T := 0) le_rfl hw μ hμ
  have h : Horizon φ 0 (regularSet φ dens 2) μ 0 1 := by simpa [ell] using hH
  exact (h.solvable 1 zero_lt_one le_rfl (fun _ ↦ μ) rfl 0 (Nat.zero_le _) (by simp)).1

/-- For HK, the affine, convexity and upper-density restrictions can coincide at
one fifth. This checks attainment of all three reciprocal bounds at the terminal step. -/
theorem hk_simultaneous_cutoffs [m.IsOpenPosMeasure]
    (hbound : ∀ c : ℝ, 0 ≤ c → -c ≤ E c)
    (hLo : IsEnergySubgradient E (1 / 2) (-1)) (hHi : IsEnergySubgradient E 2 (-1)) :
    let φ := fun z : HKMeasure X ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)
    let dens := fun j ↦ {z : HKMeasure X | recoveryDensityClass m j z}
    WeaklyGeodesicallyConvex φ (-2) → ∃ j, ∀ μ ∈ regularSet φ dens 0,
      μ ∈ regularSet φ dens j ∧ (∃ v, IsMMStep φ (1/5) μ v) ∧
      ∀ v, IsMMStep φ (1/5) μ v → v ∈ regularSet φ dens j := by
  intro φ dens hw
  obtain ⟨j, hj⟩ := cp_invariance_hk_regular_horizon m hE 0 (T := 1/5) (a := 1) (b := 0)
    (by norm_num) zero_le_one le_rfl (by simpa using hbound) (by simpa using hLo)
    (by simpa using hHi) hw
  refine ⟨j, fun μ hμ ↦ first_and_last_at_cutoff (ℓ := 2) ?_⟩
  have hH := hj μ hμ
  norm_num [ell] at hH
  exact hH

#print axioms first_and_last_at_cutoff
#print axioms regular_index_zero
#print axioms shk_unit_cutoff
#print axioms shk_zero_horizon
#print axioms hk_simultaneous_cutoffs
#print axioms EVIPaper.Sec5.cp_invariance_hk
#print axioms EVIPaper.Sec5.cp_invariance_shk

end InvariantSetChecks
