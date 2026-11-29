module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.SingularTargetCompetitor

/-! Author: codex. Equal-mass replacement of a target cut created entirely from the apex.
Together with the nonzero selected-source case this covers all nonzero finite sources. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped NNReal ENNReal

private theorem exists_unit_radii_of_pos {C K : ℝ} (hC : 0 ≤ C) (hK : 0 < K) :
    ∃ u v : ℝ≥0, u ^ 2 + v ^ 2 = 1 ∧ C < (u : ℝ) * C + (v : ℝ) * K := by
  let d := Real.sqrt (C ^ 2 + K ^ 2)
  have hn := add_pos_of_nonneg_of_pos (sq_nonneg C) (sq_pos_of_pos hK)
  have hd : 0 < d := Real.sqrt_pos.mpr hn
  have hsq : d ^ 2 = C ^ 2 + K ^ 2 := Real.sq_sqrt hn.le
  refine ⟨⟨C / d, div_nonneg hC hd.le⟩, ⟨K / d, div_nonneg hK.le hd.le⟩, ?_, ?_⟩
  · apply NNReal.eq
    change (C / d) ^ 2 + (K / d) ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hd.ne')]
  · change C < (C / d) * C + (K / d) * K
    have hdot : (C / d) * C + (K / d) * K = d := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      exact (div_eq_iff hd.ne').mpr (by nlinarith only [hsq])
    rw [hdot]
    exact (sq_lt_sq₀ hC hd.le).mp (by linarith only [hsq, sq_pos_of_pos hK])

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- Adding a positive multiple of the source to any target costs strictly less than the
mass of this addition in squared HK distance. -/
theorem hkDistance_sq_add_source_ray_lt (μ σ : FiniteMeasure X) (hμ : μ ≠ 0)
    {r : ℝ≥0} (hr : 0 < r) :
    hkDistance ⟨μ⟩ ⟨σ + ((HKMeasure.mk μ).scaleRadius r).toFiniteMeasure⟩ ^ 2 <
      hkDistance ⟨μ⟩ ⟨σ⟩ ^ 2 + (r : ℝ) ^ 2 * μ.mass := by
  let C := ((μ.mass : ℝ) + σ.mass - hkDistance ⟨μ⟩ ⟨σ⟩ ^ 2) / 2
  let K := (r : ℝ) * μ.mass
  have hbound : hkDistance ⟨μ⟩ ⟨σ⟩ ^ 2 ≤ (μ.mass : ℝ) + σ.mass :=
    hkDistance_sq_le_mass_add ⟨μ⟩ ⟨σ⟩
  have hC : 0 ≤ C := div_nonneg (sub_nonneg.mpr hbound) (by norm_num)
  have hK : 0 < K := mul_pos (NNReal.coe_pos.mpr hr)
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (μ.mass_nonzero_iff.mpr hμ)))
  obtain ⟨u, v, huv, hgain⟩ := exists_unit_radii_of_pos hC hK
  have hsplit : ((HKMeasure.mk μ).scaleRadius u).toFiniteMeasure +
      ((HKMeasure.mk μ).scaleRadius v).toFiniteMeasure = μ := by
    change u ^ 2 • μ + v ^ 2 • μ = μ
    rw [← add_smul, huv, one_smul]
  have hcost := hkDistance_sq_add_le ((HKMeasure.mk μ).scaleRadius u) ⟨σ⟩
    ((HKMeasure.mk μ).scaleRadius v) ((HKMeasure.mk μ).scaleRadius r)
  rw [hsplit] at hcost
  apply hcost.trans_lt
  have hu := hkDistance_sq_scaleRadius ⟨μ⟩ ⟨σ⟩ u 1
  simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, mul_one, one_pow] at hu
  rw [hu, hkDistance_sq_scaleRadius, hkDistance_self]
  have hs : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 = 1 := by exact_mod_cast huv
  have hmass := congrArg (· * (μ.mass : ℝ)) hs
  dsimp only [C, K] at hgain
  have mass_real (τ : FiniteMeasure X) : (τ.toMeasure univ).toReal = (τ.mass : ℝ) := rfl
  simp only [mass_real]
  nlinarith only [hgain, hmass]

namespace LogEntropyTransport

variable [CompleteSpace X]

/-- For a nonzero source, every positive target cut on a source-null set admits a
strictly closer replacement of the same total mass containing the complementary target. -/
theorem exists_closer_of_null_source_cut_of_ne_zero (μ ν : FiniteMeasure X) (hμ : μ ≠ 0)
    {B : Set X} (hB : MeasurableSet B) (hμB : μ.toMeasure B = 0) (hνB : ν.toMeasure B ≠ 0) :
    ∃ η : FiniteMeasure X, η.mass = ν.mass ∧ ν.toMeasure.restrict Bᶜ ≤ η.toMeasure ∧
      hkDistance ⟨μ⟩ ⟨η⟩ < hkDistance ⟨μ⟩ ⟨ν⟩ := by
  obtain ⟨γ, _, hopt⟩ := exists_ordinaryPlan_minimizes μ ν
  have hmin := (minimizes_on_ordinaryPlans_iff γ).mpr hopt
  by_cases hsel : selectedFiniteSource μ γ.1 B γ.2.1 = 0
  · have hrem : remainingSource μ γ.1 B = μ := by
      simpa only [hsel, add_zero] using remaining_add_selected μ γ.1 B γ.2.1
    have hsplit := hkDistance_sq_split_of_minimizes γ hB hmin
    rw [hsel, hrem, hkDistance_zero_left_sq] at hsplit
    let σ := ν.restrict Bᶜ
    let β := ν.restrict B
    have hn : 0 < β.mass := by
      rw [FiniteMeasure.restrict_mass]
      exact pos_iff_ne_zero.mpr (fun h ↦ hνB ((ν.null_iff_toMeasure_null B).mp h))
    have hm := pos_iff_ne_zero.mpr (μ.mass_nonzero_iff.mpr hμ)
    let r := NNReal.sqrt (β.mass / μ.mass)
    have hr : 0 < r := NNReal.sqrt_pos.mpr (div_pos hn hm)
    have hrmass : r ^ 2 * μ.mass = β.mass := by
      rw [NNReal.sq_sqrt, div_mul_cancel₀ _ hm.ne']
    let ρ := ((HKMeasure.mk μ).scaleRadius r).toFiniteMeasure
    have hρ : ρ.mass = β.mass := by
      change (r ^ 2 • μ) univ = β.mass
      rw [FiniteMeasure.smul_apply, smul_eq_mul]
      exact hrmass
    have hparts : σ + β = ν := by
      rw [add_comm]
      exact FiniteMeasureOps.restrict_add_compl ν hB
    refine ⟨σ + ρ, ?_, ?_, ?_⟩
    · calc
        (σ + ρ).mass = (σ + β).mass := by
          change (σ + ρ) univ = (σ + β) univ
          simp only [FiniteMeasure.coeFn_add, Pi.add_apply]
          exact congrArg (σ.mass + ·) hρ
        _ = ν.mass := congrArg FiniteMeasure.mass hparts
    · intro s
      exact le_self_add (a := σ.toMeasure s) (b := ρ.toMeasure s)
    · apply (sq_lt_sq₀ (hkDistance_nonneg _ _) (hkDistance_nonneg _ _)).mp
      rw [hsplit]
      change hkDistance ⟨μ⟩ ⟨σ + ρ⟩ ^ 2 < hkDistance ⟨μ⟩ ⟨σ⟩ ^ 2 + (β.mass : ℝ)
      have hrmass' : (r : ℝ) ^ 2 * μ.mass = β.mass := by exact_mod_cast hrmass
      rw [← hrmass']
      exact hkDistance_sq_add_source_ray_lt μ σ hμ hr
  · exact exists_closer_of_selected_source_ne_zero γ hmin hB hμB hνB hsel

end LogEntropyTransport
end EVIPaper
