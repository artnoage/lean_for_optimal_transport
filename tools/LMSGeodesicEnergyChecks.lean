/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HKSingularEnergy
import EVIPaper.Found.E.HKGeodesicEnergy
import EVIPaper.Found.E.HopfLaxEnergyEndpoint
import EVIPaper.Found.E.HopfLaxEnergyGrowth
import EVIPaper.Found.E.ReactionGeodesic
import EVIPaper.Sec4.ReducedConverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! codex. Creation of one unit Dirac mass on the real line. The linear energy
has recession slope one and curvature two. Its whole value on this geodesic
comes from the singular part. -/

namespace LMSGeodesicEnergyChecks

open EVIPaper EVIPaper.HKMeasure EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport
  MeasureTheory Set
open scoped ENNReal NNReal

/-- The reaction geodesic from zero to unit mass at the origin. -/
noncomputable def creation : ℝ → HKMeasure ℝ :=
  reactionCurve ⟨0⟩ ⟨pointMass 0⟩

private theorem creation_geodesic : Sec2.IsGeodesic creation := by
  refine (isGeodesicBetween_reactionCurve_of_sq (⟨0⟩ : HKMeasure ℝ) ⟨pointMass 0⟩ ?_).1
  simp [hkDistance_zero_left_sq]

private theorem creation_distance : dist (creation 0) (creation 1) ^ 2 = 1 := by
  simp [creation, dist_eq_hkDistance, hkDistance_zero_left_sq, pointMass]

private theorem creation_measure (t : ℝ) : (creation t).toFiniteMeasure.toMeasure =
    ENNReal.ofReal ((t.toNNReal : ℝ) ^ 2) • Measure.dirac (0 : ℝ) := by
  change ((↑((1 - t).toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) • (0 : Measure ℝ) +
    (↑(t.toNNReal ^ 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0) = _
  rw [smul_zero, zero_add, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]

private theorem creation_singular (t : ℝ) : (creation t).toFiniteMeasure.toMeasure ⟂ₘ volume := by
  rw [creation_measure]
  exact (mutuallySingular_dirac 0 volume).smul _

private theorem massDensity : Sec2.IsEnergyDensity (fun r : ℝ ↦ r) :=
  ⟨convexOn_id (convex_Ici _), rfl, continuous_id.continuousWithinAt⟩

private theorem mass_slope : Sec2.slopeInf (fun r : ℝ ↦ r) = 1 := by
  apply le_antisymm
  · exact (Sec2.slopeInf_le_coe_iff (L := 1)).mpr (fun c _ ↦ by simp)
  · simpa using Sec2.quotient_le_slopeInf (fun r : ℝ ↦ r) one_pos

private theorem negative_finite (t : ℝ) :
    energyNegative (fun r : ℝ ↦ r) volume (creation t) ≠ ⊤ := by
  rw [(energyParts_eq_zero_of_mutuallySingular massDensity (creation_singular t)).2]
  exact ENNReal.zero_ne_top

/-- The full relaxed energy, with Lebesgue reference and the ordinary linear density. -/
noncomputable def energy (t : ℝ) : EReal :=
  relaxedEnergy (fun r : ℝ ↦ r) massDensity volume (creation t) (negative_finite t)

/-- The absolutely continuous energy is zero while the relaxed energy is exactly the mass. -/
theorem creation_energy {t : ℝ} (ht : 0 ≤ t) :
    energyPositive (fun r : ℝ ↦ r) volume (creation t) = 0 ∧ energy t = ((t ^ 2 : ℝ) : EReal) := by
  refine ⟨(energyParts_eq_zero_of_mutuallySingular massDensity (creation_singular t)).1, ?_⟩
  rw [energy, relaxedEnergy_of_mutuallySingular massDensity (creation_singular t),
    mass_slope, one_mul, creation_measure, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one, Real.coe_toNNReal _ ht, EReal.coe_ennreal_ofReal, max_eq_left (sq_nonneg _)]

/-- Every optimal dual pair on the creation geodesic sends the midpoint atom to
time t with growth 2t. In particular its initial growth is zero. -/
theorem midpoint_growth {f g : ℝ → EReal}
    (h : IsTightOptimalDualPair (creation 0).toFiniteMeasure (creation 1).toFiniteMeasure 1 f g)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    hopfLaxCharacteristicGrowth (1 / 2) t (fun x ↦ dualSourcePotential 1 (f x)) 0 = 2 * t := by
  let u := fun x ↦ dualSourcePotential 1 (f x)
  have he := (h.integral_characteristic_growth creation_geodesic
    (s := 1 / 2) (by norm_num) (by norm_num) ht (A := fun _ ↦ (1 : ℝ)) (integrable_const _)).2
  change (∫ x, hopfLaxCharacteristicGrowth (1 / 2) t u x ^ 2 * 1
    ∂(creation (1 / 2)).toFiniteMeasure.toMeasure) = ∫ _ : ℝ, (1 : ℝ) ∂(creation t).toFiniteMeasure.toMeasure at he
  rw [creation_measure, creation_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _), Real.coe_toNNReal _ ht.1,
    Real.coe_toNNReal _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at he
  simp only [smul_eq_mul, mul_one] at he
  change hopfLaxCharacteristicGrowth (1 / 2) t u 0 = _
  have hq : 0 ≤ hopfLaxCharacteristicGrowth (1 / 2) t u 0 := hopfLaxCharGrowth_nonneg ..
  apply (sq_eq_sq₀ hq (mul_nonneg (by norm_num) ht.1)).mp
  linear_combination 4 * he

/-- The positively weighted terminal characteristic is on the singular carrier
and has specific energy one. At the other endpoint its weight is zero. -/
theorem midpoint_creation_endpoints :
    ∃ f g : ℝ → EReal,
      IsTightOptimalDualPair (creation 0).toFiniteMeasure (creation 1).toFiniteMeasure 1 f g ∧
      let u := fun x ↦ dualSourcePotential 1 (f x)
      hopfLaxCharacteristicGrowth (1 / 2) 0 u 0 = 0 ∧
      hopfLaxCharacteristicGrowth (1 / 2) 1 u 0 = 2 ∧
      let y := hopfLaxCharacteristicMap (1 / 2) 1 u 0
      y ∉ LSC.carrier (creation 1).toFiniteMeasure.toMeasure volume ∧
      hkSpecificEnergy (fun r : ℝ ↦ r) volume (creation 1) y = 1 ∧
      hkSpecificEnergy (fun r : ℝ ↦ r) volume (creation (1 / 2)) 0 = 1 := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (creation 0).toFiniteMeasure (creation 1).toFiniteMeasure zero_lt_one
  refine ⟨f, g, h, ?_⟩
  intro u
  have hzero := midpoint_growth h Sec2.zero_mem_unit
  have hone := midpoint_growth h Sec2.one_mem_unit
  simp only [mul_zero] at hzero
  simp only [mul_one] at hone
  refine ⟨hzero, hone, ?_⟩
  intro y
  have he := h.characteristic_singular_specificEnergy creation_geodesic volume (s := 1 / 2)
    (by norm_num) (by norm_num) Sec2.one_mem_unit (fun r : ℝ ↦ r)
  dsimp only at he
  rw [Measure.singularPart_eq_self.mpr (creation_singular _), creation_measure (1 / 2),
    Measure.ae_ennreal_smul_measure_iff (by norm_num), ae_dirac_eq] at he
  have hp := he (by rw [hone]; norm_num)
  simpa only [mass_slope] using hp

/-- The chord bound at the midpoint for the proposed rate λ. -/
noncomputable def midpointChord (lam : ℝ) : EReal :=
  (((1 - (1 / 2 : ℝ)) * (energy 0).toReal + (1 / 2) * (energy 1).toReal -
    lam / 2 * (1 / 2) * (1 - 1 / 2) * dist (creation 0) (creation 1) ^ 2 : ℝ) : EReal)

private theorem midpointChord_value (lam : ℝ) :
    midpointChord lam = ((1 / 2 - lam / 8 : ℝ) : EReal) := by
  rw [midpointChord, (creation_energy (t := 0) le_rfl).2, (creation_energy zero_le_one).2,
    creation_distance, EReal.toReal_coe, EReal.toReal_coe]
  congr 1
  ring

/-- The ambient geodesic energy theorem attains equality at the maximal mass
curvature λ=2. The same concrete midpoint violates the chord for every larger λ. -/
theorem sharp_midpoint_chord :
    energy (1 / 2) = midpointChord 2 ∧ ∀ lam : ℝ, 2 < lam → midpointChord lam < energy (1 / 2) := by
  have hd : 0 < Module.finrank ℝ ℝ := by simp
  have hLMS : Sec2.LMSCondition (Module.finrank ℝ ℝ) 2 (fun r : ℝ ↦ r) :=
    (Sec4.ex_reduced_linear (lam := 2) hd.ne').2.mpr le_rfl
  have hfin {t : ℝ} (ht : 0 ≤ t) : energy t < ⊤ :=
    (creation_energy ht).2.trans_lt (EReal.coe_lt_top _)
  have h := relaxedEnergy_geodesic_chord volume creation_geodesic massDensity hd hLMS
    (s := 1 / 2) (by norm_num) (by norm_num) (negative_finite 0) (negative_finite 1)
    (negative_finite (1 / 2)) (hfin le_rfl) (hfin zero_le_one)
  refine ⟨le_antisymm h ?_, ?_⟩
  · rw [midpointChord_value, (creation_energy (t := 1 / 2) (by norm_num)).2,
      EReal.coe_le_coe_iff]
    norm_num
  · intro lam hlam
    rw [midpointChord_value, (creation_energy (t := 1 / 2) (by norm_num)).2,
      EReal.coe_lt_coe_iff]
    linarith

#print axioms creation_energy
#print axioms midpoint_growth
#print axioms midpoint_creation_endpoints
#print axioms sharp_midpoint_chord

end LMSGeodesicEnergyChecks
