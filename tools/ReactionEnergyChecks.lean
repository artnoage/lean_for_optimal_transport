/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec4.ReactionEnergy
import EVIPaper.Sec4.Slopes

/-! Author: codex. Concrete and scalar checks for Theorem 3.13. -/

namespace ReactionEnergyChecks

open EVIPaper MeasureTheory Set Filter Topology

/-- In the Euclidean manuscript formulation the input is an ordinary finite right derivative. -/
theorem manuscript_necessary {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hopen : (interior K).Nonempty)
    (hdiam : Real.pi / 2 < Metric.diam K) {E : ℝ → ℝ} (hC : ConvexOn ℝ (Ici 0) E)
    (hE0 : E 0 = 0) {e₀ lam : ℝ} (hd : HasDerivWithinAt E e₀ (Ici 0) 0) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let ref := (volume : Measure (EuclideanSpace ℝ (Fin d))).comap ((↑) : K → _)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact volume hK
    let hE : Sec2.IsEnergyDensity E := ⟨hC, hE0, hd.continuousWithinAt⟩
    Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy E hE ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE ref _)) lam →
      Sec2.slopeInf E ≠ ⊤ ∧ lam ≤ 2 * (e₀ - (Sec2.slopeInf E).toReal) ∧
      2 * (e₀ - (Sec2.slopeInf E).toReal) ≤ 0 ∧ (lam = 0 → ∀ c : ℝ, 0 ≤ c → E c = e₀ * c) := by
  let hE : Sec2.IsEnergyDensity E := ⟨hC, hE0, hd.continuousWithinAt⟩
  have h0 : Sec2.slopeZero E = (e₀ : EReal) := by
    apply Sec4.slopeZero_eq_of_tendsto hE
    have H := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.Ioi_of_Ici
    exact H.congr (fun x ↦ by simp [slope_def_field, hE0])
  dsimp only
  intro hweak
  have H := SHKMeasure.necessary_on_compact_convex hK hconv hopen hdiam volume hE
    (h0.trans_ne (EReal.coe_ne_bot _)) hweak
  simpa only [h0, EReal.toReal_coe] using H

private noncomputable abbrev twoAtoms : Measure ℝ := Measure.dirac 0 + Measure.dirac Real.pi +
  Measure.dirac Real.pi

private theorem mass_zero_atom : twoAtoms {0} = 1 := by
  simp [twoAtoms, Real.pi_ne_zero]

private theorem mass_pi_atom : twoAtoms {Real.pi} = 2 := by
  simp [twoAtoms, Real.pi_ne_zero.symm]
  norm_num

/-- Distinct block masses test both normalizing factors in the signed energy formula. -/
theorem unequal_blocks_profile {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (t : ℝ) :
    let μ := SHKMeasure.normalizedBlock twoAtoms {0} (mass_zero_atom.trans_ne one_ne_zero)
    let ν := SHKMeasure.normalizedBlock twoAtoms {Real.pi} (mass_pi_atom.trans_ne (by norm_num))
    let ρ := (SHKMeasure.reactionCurve μ ν t).toHKMeasure
    let θ := t * (Real.pi / 2)
    relaxedEnergy E hE twoAtoms ρ (energyNegative_ne_top_of_finite_reference hE _ _) =
      ((E (Real.cos θ ^ 2) + 2 * E (Real.sin θ ^ 2 / 2) : ℝ) : EReal) := by
  have H := SHKMeasure.relaxedEnergy_reactionCurve_normalizedBlock hE twoAtoms
    (measurableSet_singleton (0 : ℝ)) (measurableSet_singleton Real.pi)
    (by simp [Real.pi_ne_zero.symm]) (mass_zero_atom.trans_ne one_ne_zero)
    (mass_pi_atom.trans_ne (by norm_num)) t
  simpa [Sec3.reactionEnergyProfile, Measure.real, mass_zero_atom, mass_pi_atom, div_eq_mul_inv,
    mul_comm] using H

/-- The kink of |c−1|−1 at h=1 has left derivative −1. The profile is flat at all angles. -/
theorem corner_profile (θ : ℝ) :
    Sec3.reactionEnergyProfile (fun c ↦ |c - 1| - 1) 1 1 θ = -1 := by
  have H := Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ ^ 2 - 1 ≤ 0 := by linarith [sq_nonneg (Real.sin θ)]
  have hsin : Real.sin θ ^ 2 - 1 ≤ 0 := by linarith [sq_nonneg (Real.cos θ)]
  simp only [Sec3.reactionEnergyProfile, one_mul, div_one, abs_of_nonpos hcos, abs_of_nonpos hsin]
  linarith

private theorem sqDensity : Sec2.IsEnergyDensity (fun c ↦ c ^ 2) :=
  ⟨convexOn_pow 2, by norm_num, (continuous_id.pow 2).continuousWithinAt⟩

/-- On the compact interval [0,2], the squared-density energy admits no finite weak SHK rate. -/
theorem square_no_weak_rate (lam : ℝ) :
    let K := Icc (0 : ℝ) 2
    let ref := (volume : Measure ℝ).comap ((↑) : K → ℝ)
    letI : IsFiniteMeasure ref := finiteMeasure_comap_compact volume isCompact_Icc
    ¬ Sec2.WeaklyGeodesicallyConvex (fun ρ : SHKMeasure K ↦ relaxedEnergy _ sqDensity ref ρ.toHKMeasure
      (energyNegative_ne_top_of_finite_reference sqDensity ref _)) lam := by
  have h0 : Sec2.slopeZero (fun c : ℝ ↦ c ^ 2) = (0 : ℝ) := by
    apply Sec4.slopeZero_eq_of_hasDerivAt sqDensity
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hInf : Sec2.slopeInf (fun c : ℝ ↦ c ^ 2) = ⊤ := by
    apply top_unique
    apply le_of_tendsto (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_id (α := ℝ) (x := atTop)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := Sec2.quotient_le_slopeInf (fun c : ℝ ↦ c ^ 2) hx
    simpa only [id_eq, show x ^ 2 / x = x by field_simp] using h
  have hD : Real.pi / 2 < Metric.diam (Icc (0 : ℝ) 2) := by
    rw [Real.diam_Icc (by norm_num)]
    linarith [Real.pi_lt_four]
  dsimp only
  intro hweak
  have H := SHKMeasure.necessary_on_compact_convex isCompact_Icc (convex_Icc (0 : ℝ) 2)
    (by rw [interior_Icc]; exact ⟨1, by norm_num⟩) hD volume sqDensity
    (h0.trans_ne (EReal.coe_ne_bot _)) hweak
  exact H.1 hInf

end ReactionEnergyChecks

#print axioms ReactionEnergyChecks.manuscript_necessary
#print axioms ReactionEnergyChecks.unequal_blocks_profile
#print axioms ReactionEnergyChecks.corner_profile
#print axioms ReactionEnergyChecks.square_no_weak_rate
