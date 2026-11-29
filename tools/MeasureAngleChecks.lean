/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec5.CompactBallCover
import EVIPaper.Inst.Sec5.NoUphill

/-! codex. Canonical-imported checkpoint checks for the complete conjunction in
Lemma 5.23, on actual HK and SHK measures. Each proof composes the canonical
indexed geometric theorem with the canonical invariance/recovery theorem.
The density and slope bounds both use the printed index j + 2. -/

namespace EVIPaper.MeasureAngleChecks

open MeasureTheory Set Sec2 Sec5

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {S : Set V} [CompactSpace S] (m : Measure S) [IsFiniteMeasure m]
  [m.IsOpenPosMeasure] {F : ℝ → ℝ}

/-- The actual HK energy has nested regular sets satisfying (A1), (A2), and (A3).
The same constants work on the density classes and their regular subsets. -/
theorem cp_invariance_hk_complete (hF : IsEnergyDensity F) {lam : ℝ} :
    let φ := fun z : HKMeasure S ↦ relaxedEnergy F hF m z
      (energyNegative_ne_top_of_finite_reference hF m z)
    let D := fun j ↦ {z : HKMeasure S | recoveryDensityClass m j z}
    WeaklyGeodesicallyConvex φ lam →
      ∃ κ : ℕ → ℝ,
        (∀ j, GeomHyp (κ j) (D j) ∧ GeomHyp (κ j) (regularSet φ D j)) ∧
        Monotone (regularSet φ D) ∧ RegularSetA2 φ D ∧ RegularSetA3 φ D := by
  intro φ D hw
  obtain ⟨κ, hκ⟩ := cp_semiconc_hk_indexed m
  exact ⟨κ, fun j ↦ ⟨(hκ j).1, (hκ j).2 φ⟩, cp_invariance_hk m hF hw⟩

/-- The actual SHK energy has the same complete conjunction, with the density
band read from its underlying probability measure and the slope taken in SHK. -/
theorem cp_invariance_shk_complete (hF : IsEnergyDensity F) {lam : ℝ} :
    let φ := fun z : SHKMeasure S ↦ relaxedEnergy F hF m z.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hF m z.toHKMeasure)
    let D := fun j ↦ {z : SHKMeasure S | recoveryDensityClass m j z.toHKMeasure}
    WeaklyGeodesicallyConvex φ lam →
      ∃ κ : ℕ → ℝ,
        (∀ j, GeomHyp (κ j) (D j) ∧ GeomHyp (κ j) (regularSet φ D j)) ∧
        Monotone (regularSet φ D) ∧ RegularSetA2 φ D ∧ RegularSetA3 φ D := by
  intro φ D hw
  obtain ⟨κ, hκ⟩ := cp_semiconc_shk_indexed m
  exact ⟨κ, fun j ↦ ⟨(hκ j).1, (hκ j).2 φ⟩, cp_invariance_shk m hF hw⟩

/-- The complete geometric hypothesis accepts the empty base and zero reference
at the closed density boundary δ = 1, for both metrics. No positive total mass
or nonempty base is smuggled into the assembled geometric theorem. -/
theorem empty_density_one_geometry :
    (∃ κ : ℝ, GeomHyp κ (symmetricDensityClass (0 : Measure (∅ : Set ℝ)) 1)) ∧
      (∃ κ : ℝ, GeomHyp κ (sphericalDensityClass (0 : Measure (∅ : Set ℝ)) 1)) := by
  let : (0 : Measure (∅ : Set ℝ)).IsOpenPosMeasure :=
    ⟨fun _ _ ⟨x, _⟩ ↦ isEmptyElim x⟩
  exact ⟨(cp_semiconc_hk (0 : Measure (∅ : Set ℝ)) zero_lt_one le_rfl).1,
    (cp_semiconc_shk (0 : Measure (∅ : Set ℝ)) zero_lt_one le_rfl).1⟩

#print axioms cp_invariance_hk_complete
#print axioms cp_invariance_shk_complete
#print axioms empty_density_one_geometry

end EVIPaper.MeasureAngleChecks
