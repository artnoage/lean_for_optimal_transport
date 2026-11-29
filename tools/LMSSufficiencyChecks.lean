/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec2.LMSSufficiency
import EVIPaper.Found.E.ReactionGeodesic
import EVIPaper.Found.M.SeparatedBlocks
import EVIPaper.Found.R.BlockEnergy
import EVIPaper.Sec3.ReactionObstruction
import EVIPaper.Sec4.NegativePowers

/-! codex. The one-dimensional density `−√c` has slope `−∞` at zero.
On the unit interval its finite reference measure supplies the guard, and its
energy is exactly affine along the creation geodesic ending at uniform mass one. -/

namespace EVIPaper.LMSSufficiencyChecks

open MeasureTheory Filter Set HKMeasure
open scoped ENNReal NNReal Topology

abbrev Interval := Icc (0 : ℝ) 1

noncomputable def intervalVolume : Measure Interval :=
  (volume : Measure ℝ).comap (Subtype.val : Interval → ℝ)

local instance : IsFiniteMeasure intervalVolume := finiteMeasure_comap_compact volume isCompact_Icc
local instance : CompleteSpace Interval := isClosed_Icc.completeSpace_coe

private theorem interval_mass : intervalVolume univ = 1 := by
  rw [intervalVolume, comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe,
    Real.volume_Icc]
  norm_num

noncomputable def uniform : HKMeasure Interval := ⟨⟨intervalVolume, inferInstance⟩⟩

noncomputable def growth : ℝ → HKMeasure Interval := reactionCurve ⟨0⟩ uniform

noncomputable def density : ℝ → ℝ := Sec4.negPow (1 / 2)

private theorem admissible : Sec2.IsEnergyDensity density :=
  Sec3.isEnergyDensity_neg_rpow (by norm_num) (by norm_num)

noncomputable def energy (μ : HKMeasure Interval) : EReal :=
  relaxedEnergy density admissible intervalVolume μ
    (energyNegative_ne_top_of_finite_reference admissible intervalVolume μ)

private theorem slope_at_zero : Sec2.slopeZero density = ⊥ := by
  have hlim : Tendsto (fun c : ℝ ↦ density c / c) (𝓝[>] 0) atBot := by
    apply (tendsto_neg_atTop_atBot.comp
      (tendsto_rpow_neg_nhdsGT_zero (show (1 / 2 : ℝ) - 1 < 0 by norm_num))).congr'
    filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    simp only [density, Sec4.negPow, Function.comp_apply, Real.rpow_sub_one hc.ne', neg_div]
  exact tendsto_nhds_unique admissible.tendsto_quotient_zero
    (EReal.tendsto_coe_nhds_bot_iff.mpr hlim)

private theorem growth_measure (t : ℝ) :
    (growth t).toFiniteMeasure.toMeasure = (t.toNNReal : ℝ≥0∞) ^ 2 • intervalVolume := by
  change (((1 - t).toNNReal ^ 2 • (0 : FiniteMeasure Interval) +
    t.toNNReal ^ 2 • uniform.toFiniteMeasure) : FiniteMeasure Interval).toMeasure = _
  rw [smul_zero, zero_add, FiniteMeasure.toMeasure_smul]
  change (↑(t.toNNReal ^ 2) : ℝ≥0∞) • intervalVolume = _
  rw [ENNReal.coe_pow]

private theorem growth_energy (t : ℝ) (ht : 0 ≤ t) : energy (growth t) = ((-t : ℝ) : EReal) := by
  have h := relaxedEnergy_of_disjoint_restrictions admissible intervalVolume
    MeasurableSet.univ MeasurableSet.empty (disjoint_empty _) ((t.toNNReal : ℝ≥0∞) ^ 2) 0
    (growth t) (by simpa using growth_measure t)
  have hmass : intervalVolume.real univ = 1 := by simp [Measure.real, interval_mass]
  have hsqrt : (t ^ 2) ^ (2 : ℝ)⁻¹ = t := by
    simpa only [one_div] using (Real.sqrt_eq_rpow (t ^ 2)).symm.trans (Real.sqrt_sq ht)
  simpa [energy, hmass, density, Sec4.negPow, ENNReal.toReal_pow,
    Real.coe_toNNReal _ ht, hsqrt] using h

/-- The actual subdomain LMS contract gives geodesic convexity along a path of length one
with finite endpoint energies. Its energy is `−t`, including at both endpoints. -/
theorem interval_negative_sqrt_creation :
    Sec2.slopeZero density = ⊥ ∧ Sec2.IsGeodesic growth ∧
      hkDistance (growth 0) (growth 1) ^ 2 = 1 ∧ Sec2.IsLamConvexAlong energy 0 growth ∧
      ∀ t ∈ Icc (0 : ℝ) 1, energy (growth t) = ((-t : ℝ) : EReal) := by
  have hΓ : Sec2.IsGeodesic growth := (isGeodesicBetween_reactionCurve_of_sq ⟨0⟩ uniform
    (by simp [hkDistance_zero_left_sq])).1
  have hcontract : Sec2.LMSSufficiency 1 density energy := by
    have result := lmsSufficiency_relaxedEnergy_of_bounded_or_slopeZero
      (volume : Measure ℝ) (Ω := Interval) isClosed_Icc admissible (Or.inl isCompact_Icc.isBounded)
    rw [Module.finrank_self] at result
    convert! result using 1
  have hLMS : Sec2.LMSCondition 1 0 density :=
    (Sec4.lmsCondition_negPow_iff (by decide) (by norm_num) (by norm_num) 0).mpr
      (by norm_num [Sec4.QRange])
  have hfinite (t : ℝ) (ht : 0 ≤ t) : growth t ∈ Sec2.dom energy :=
    (growth_energy t ht).trans_lt (EReal.coe_lt_top _)
  refine ⟨slope_at_zero, hΓ, ?_, hcontract 0 admissible (by decide) hLMS growth hΓ
    (hfinite 0 le_rfl) (hfinite 1 zero_le_one), fun t ht ↦ growth_energy t ht.1⟩
  simp [growth, uniform, hkDistance_zero_left_sq, interval_mass]

#print axioms interval_negative_sqrt_creation

end EVIPaper.LMSSufficiencyChecks
