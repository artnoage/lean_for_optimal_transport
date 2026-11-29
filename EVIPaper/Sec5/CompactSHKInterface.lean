module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.CompactMeasureMinimisers

/-! codex. The compact probability measure interface from the actual SHK density and geometry theorems. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set Sec2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure] {E : ℝ → ℝ}

/-- The full Section 5 `MeasureInterface` for spherical relaxed internal energies, including
invariance of every positive bounded density interval for arbitrary choices of minimisers. -/
noncomputable def compactSHKMeasureInterface (hE : IsEnergyDensity E) :
    MeasureInterface (fun ν : SHKMeasure K ↦ relaxedEnergy E hE m ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m ν.toHKMeasure)) := by
  let hgeom := cp_semiconc_shk_indexed m
  refine { dens := fun j ↦ {ν | recoveryDensityClass m j ν.toHKMeasure}
           κ := Classical.choose hgeom
           neverBot := fun ν ↦ relaxedEnergy_ne_bot E hE m ν.toHKMeasure _
           lsc := LSC.lowerSemicontinuous_relaxedEnergy_shk_finite m hE
           dom_dense := dense_iff_closure_eq.mpr (cp_recovery_shk_domain_closure m hE)
           dens_mono := fun _ _ hij _ hν ↦ recoveryDensityClass_mono m hij hν
           dens_subset_dom := fun _ _ hν ↦ recoveryDensityClass_energy_lt_top m hE hν
           semiconc := fun j ↦ ((Classical.choose_spec hgeom) j).1
           exist := ⟨1, zero_lt_one, fun _ hτ _ y _ ↦ (cp_exist_shk m hE hτ y).1⟩
           density := ?_
           recovery := fun ν _ ↦ cp_recovery_shk m hE ν }
  intro j T _
  exact ⟨j, 1, zero_lt_one, fun _ hτ _ U hU n _ hsteps ↦
    (cp_invariance_shk_density_step m hE hτ U hU n hsteps).1⟩

end EVIPaper.Sec5
