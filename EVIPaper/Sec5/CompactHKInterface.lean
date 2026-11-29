module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Sec5.CompactMeasureMinimisers

/-! codex. The Section 5 measure interface for finite HK measures. -/

@[expose] public section
namespace EVIPaper.Sec5

open MeasureTheory Set Sec2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {K : Set V} [CompactSpace K]
  (m : Measure K) [IsFiniteMeasure m] [m.IsOpenPosMeasure] {E : ℝ → ℝ}

/-- The full compact HK measure interface. For each initial density interval and
time horizon the final interval and step cutoff work for every initial measure
in that interval and every choice of successive minimisers. -/
noncomputable def compactHKMeasureInterface (hE : IsEnergyDensity E) :
    MeasureInterface (fun μ : HKMeasure K ↦ relaxedEnergy E hE m μ
      (energyNegative_ne_top_of_finite_reference hE m μ)) := by
  let hgeom := cp_semiconc_hk_indexed m
  refine { dens := fun j ↦ {μ | recoveryDensityClass m j μ}
           κ := Classical.choose hgeom
           neverBot := fun μ ↦ relaxedEnergy_ne_bot E hE m μ _
           lsc := LSC.lowerSemicontinuous_relaxedEnergy_hk_finite m hE
           dom_dense := dense_iff_closure_eq.mpr (cp_recovery_hk_domain_closure m hE)
           dens_mono := fun _ _ hij _ hμ ↦ recoveryDensityClass_mono m hij hμ
           dens_subset_dom := fun _ _ hμ ↦ recoveryDensityClass_energy_lt_top m hE hμ
           semiconc := fun j ↦ ((Classical.choose_spec hgeom) j).1
           exist := ?_
           density := ?_
           recovery := fun μ _ ↦ cp_recovery_hk m hE μ }
  · obtain ⟨τe,hτe,hex⟩ := cp_exist_hk_uniform m hE
    exact ⟨τe, hτe, fun τ hτ hle μ _ ↦ hex τ hτ hle μ⟩
  · intro j₀ T hT
    obtain ⟨a,b,ha,hb,hminor⟩ := hE.exists_nonpos_affine_minorant
    have hbound : ∀ c : ℝ, 0 ≤ c → -(-a) * c - (-b) ≤ E c := by
      simpa only [neg_neg, sub_neg_eq_add] using hminor
    have hLo := hE.rightDeriv_supports (show 0 < 1 / ((j₀ : ℝ) + 2) by positivity)
    have hHi := hE.rightDeriv_supports (show 0 < (j₀ : ℝ) + 2 by positivity)
    obtain ⟨j, hH⟩ := cp_invariance_hk_density_bounds m hE j₀ hT (ℓ := 0) le_rfl
      (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) hbound hLo hHi
    refine ⟨j, _, ?_, fun τ hτ hle U hU n hn hs ↦
      ((hH (U 0) hU).solvable τ hτ hle U rfl n hn hs).1⟩
    exact lt_min one_pos (lt_min (one_div_pos.mpr (by linarith))
      (lt_min (by norm_num) (by positivity)))

end EVIPaper.Sec5
