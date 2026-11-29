/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec4.ReactionEnergy
import EVIPaper.Sec3.ReactionExpansions

/-! Author: codex. Concrete and endpoint checks for Remark 3.15. -/

namespace ReactionExampleChecks

open EVIPaper MeasureTheory Filter Set Topology

/-- Two atoms of unequal masses already exclude every weak rate for entropy. -/
theorem entropy_two_atoms (lam : ℝ) :
    let m : Measure ℝ := Measure.dirac 0 + 2 • Measure.dirac Real.pi
    let hE := Sec3.isEnergyDensity_mul_log
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure ℝ ↦ relaxedEnergy _ hE m ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE m _)) lam := by
  let m : Measure ℝ := Measure.dirac 0 + 2 • Measure.dirac Real.pi
  apply SHKMeasure.not_weaklyConvex_of_singular_slopes Sec3.isEnergyDensity_mul_log
    Sec3.mul_log_zero_slopes.1 Sec3.mul_log_zero_slopes.2 m
    (measurableSet_singleton 0) (measurableSet_singleton Real.pi)
  · simp [m, Real.pi_ne_zero]
  · simp [m, Real.pi_ne_zero.symm]
  · rintro x rfl y rfl
    simpa [Real.dist_eq, abs_of_pos Real.pi_pos] using half_lt_self Real.pi_pos

/-- The negative 3/4 power on ordinary probabilities on [0,2] excludes every finite rate. -/
theorem neg_three_quarters_interval (lam : ℝ) :
    let K := Icc (0 : ℝ) 2
    let ref := (volume : Measure ℝ).comap ((↑) : K → ℝ)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact volume isCompact_Icc
    let hE := Sec3.isEnergyDensity_neg_rpow (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy _ hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam := by
  have hd : Real.pi / 2 < Metric.diam (Icc (0 : ℝ) 2) := by
    rw [Real.diam_Icc (by norm_num)]
    linarith [Real.pi_lt_four]
  exact SHKMeasure.not_weaklyConvex_neg_rpow isCompact_Icc (convex_Icc (0 : ℝ) 2)
    (by rw [interior_Icc]; exact ⟨1, by norm_num⟩) hd volume
    (by norm_num : (1 : ℝ) / 2 < 3 / 4) (by norm_num) lam

/-- At q = 1/2 the created block has a nonzero linear term and the profile is convex. -/
theorem square_root_threshold {h k : ℝ} (hh : 0 < h) (hk : 0 < k) :
    let g := Sec3.reactionEnergyProfile (fun c : ℝ ↦ -(c ^ ((1 : ℝ) / 2))) h k
    Tendsto (fun θ ↦ (g θ - g 0) / θ) (𝓝[>] 0) (𝓝 (-(Real.sqrt k)⁻¹)) ∧
      ConvexOn ℝ (Icc 0 (Real.pi / 2)) g := by
  refine ⟨?_, Sec3.convexOn_neg_rpow_reaction hh hk (by norm_num) le_rfl⟩
  have H := Sec3.neg_rpow_reaction_expansion hh hk (by norm_num : (0 : ℝ) < 1 / 2)
  have hkpow : k ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt k)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg hk.le, Real.sqrt_eq_rpow]
  simp only [show 2 * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one, hkpow] at H
  have ht : Tendsto (fun θ : ℝ ↦ θ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply (show Tendsto _ _ (𝓝 (-(Real.sqrt k)⁻¹)) by
    simpa only [mul_zero, zero_sub] using (H.mul ht).sub_const (Real.sqrt k)⁻¹).congr'
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  field_simp [hθ.ne']
  ring

/-- The entropy expansion distinguishes the initial height h from the target height k. -/
theorem unequal_entropy_heights :
    let g := Sec3.reactionEnergyProfile (fun c ↦ c * Real.log c) 1 2
    Tendsto (fun θ ↦ (g θ - g 0) / θ ^ 2 - 2 * Real.log θ) (𝓝[>] 0) (𝓝 (Real.log 2 - 1)) := by
  simpa only [Real.log_one, sub_zero] using
    Sec3.entropy_reaction_expansion (h := 1) (k := 2) (by norm_num) (by norm_num)

end ReactionExampleChecks

#print axioms ReactionExampleChecks.entropy_two_atoms
#print axioms ReactionExampleChecks.neg_three_quarters_interval
#print axioms ReactionExampleChecks.square_root_threshold
#print axioms ReactionExampleChecks.unequal_entropy_heights
