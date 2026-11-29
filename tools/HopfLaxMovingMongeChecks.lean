/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.HopfLaxGeodesicMonge
import EVIPaper.Found.E.TransportGrowth
import EVIPaper.Found.E.Scaling
import Mathlib.Tactic

/-! codex. A moving atom of mass `1+t²` at `arctan t` traces the straight cone chord
with Cartesian coordinates `(1,t)`. Its Monge characteristic moves the midpoint atom
and changes its mass. -/

namespace HopfLaxMovingMongeChecks

open EVIPaper EVIPaper.HKMeasure EVIPaper.LogEntropyTransport EVIPaper.FiniteMeasureOps MeasureTheory Set Filter
open scoped ENNReal NNReal

private noncomputable def atom (x : ℝ) : HKMeasure ℝ := ⟨pointMass x⟩

private theorem unit_atom_dist_sq (x y : ℝ) :
    hkDistance (atom x) (atom y) ^ 2 = 2 - 2 * hopfLaxCos (dist x y) := by
  let k := hopfLaxCos (dist x y)
  have hk : 0 ≤ k := hopfLaxCos_nonneg dist_nonneg
  have hp : DualFactorsOn (atom x) (atom y) {x} {y} (fun _ ↦ k) (fun _ ↦ k) := by
    refine ⟨measurable_const, measurable_const, integrable_const _, integrable_const _,
      measurableSet_singleton x, measurableSet_singleton y, ?_, ?_, fun _ _ ↦ hk, fun _ _ ↦ hk, ?_⟩
    · simp [atom, pointMass, ae_dirac_eq]
    · simp [atom, pointMass, ae_dirac_eq]
    · rintro _ (rfl : _ = x) _ (rfl : _ = y)
      exact (pow_two k).le
  have hl := hp.mass_sub_sq_le_integrals
  have hm (z : ℝ) : (atom z).toFiniteMeasure.toMeasure.real univ = 1 := by
    simp [atom, pointMass, Measure.real]
  simp only [hm, integral_const, smul_eq_mul, one_mul] at hl
  have himg (z : ℝ) :
      transportGrowth (pointMass (0 : ℝ)) (fun _ ↦ z) (fun _ ↦ 1) (integrable_const _) = pointMass z := by
    apply FiniteMeasure.toMeasure_injective
    change transportGrowthMeasure (Measure.dirac (0 : ℝ)) (fun _ ↦ z) (fun _ ↦ 1) = Measure.dirac z
    simp [transportGrowthMeasure]
  have hu := hkDistance_sq_le_transportGrowth (pointMass (0 : ℝ))
    (T₀ := fun _ ↦ x) (T₁ := fun _ ↦ y) (q₀ := fun _ ↦ 1) (q₁ := fun _ ↦ 1)
    measurable_const measurable_const measurable_const measurable_const (integrable_const _) (integrable_const _)
  rw [himg, himg] at hu
  change hkDistance (atom x) (atom y) ^ 2 ≤ _ at hu
  change hkDistance (atom x) (atom y) ^ 2 ≤ ∫ _ : ℝ, _ ∂Measure.dirac 0 at hu
  rw [integral_dirac] at hu
  change hkDistance (atom x) (atom y) ^ 2 = 2 - 2 * k
  change hkDistance (atom x) (atom y) ^ 2 ≤ (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * k at hu
  linarith only [hl, hu]

private noncomputable def radius (t : ℝ) : ℝ≥0 := (Real.sqrt (1 + t ^ 2)).toNNReal

private theorem radius_real (t : ℝ) : (radius t : ℝ) = Real.sqrt (1 + t ^ 2) :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

private theorem radius_sq (t : ℝ) : (radius t : ℝ) ^ 2 = 1 + t ^ 2 := by
  rw [radius_real, Real.sq_sqrt (by positivity)]

/-- The moving atom has time-t mass `1+t²` and position `arctan t`. -/
noncomputable def movingAtom (t : ℝ) : HKMeasure ℝ := (atom (Real.arctan t)).scaleRadius (radius t)

theorem movingAtom_measure (t : ℝ) : (movingAtom t).toFiniteMeasure.toMeasure =
    ENNReal.ofReal (1 + t ^ 2) • Measure.dirac (Real.arctan t) := by
  change ((radius t ^ 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (Real.arctan t) = _
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, radius_sq]

private theorem dot_product {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (radius s : ℝ) * (radius t : ℝ) * hopfLaxCos (dist (Real.arctan s) (Real.arctan t)) =
      1 + s * t := by
  have hd : |Real.arctan s - Real.arctan t| ≤ Real.pi / 2 := by
    apply abs_le.mpr
    constructor <;> linarith only [Real.arctan_nonneg.mpr hs, Real.arctan_nonneg.mpr ht,
      Real.arctan_lt_pi_div_two s, Real.arctan_lt_pi_div_two t]
  rw [hopfLaxCos, Real.dist_eq, min_eq_left hd, Real.cos_abs, Real.cos_sub,
    Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, radius_real, radius_real]
  field_simp [show Real.sqrt (1 + s ^ 2) ≠ 0 by positivity, show Real.sqrt (1 + t ^ 2) ≠ 0 by positivity]

theorem movingAtom_dist_sq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    hkDistance (movingAtom s) (movingAtom t) ^ 2 = (t - s) ^ 2 := by
  rw [movingAtom, movingAtom, hkDistance_sq_scaleRadius, unit_atom_dist_sq]
  have hm (x : ℝ) : ((atom x).toFiniteMeasure.toMeasure univ).toReal = 1 := by
    simp [atom, pointMass]
  rw [hm, hm, radius_sq, radius_sq]
  nlinarith only [dot_product hs ht]

/-- The moving atom is a unit-speed geodesic, with distinct endpoints. -/
theorem movingAtom_unit_geodesic :
    Sec2.IsGeodesic movingAtom ∧ hkDistance (movingAtom 0) (movingAtom 1) = 1 := by
  have h (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      hkDistance (movingAtom s) (movingAtom t) = |t - s| := by
    apply (sq_eq_sq₀ (hkDistance_nonneg _ _) (abs_nonneg _)).mp
    rw [sq_abs, movingAtom_dist_sq hs ht]
  have hlen : hkDistance (movingAtom 0) (movingAtom 1) = 1 := by simpa using h 0 1 le_rfl zero_le_one
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, hlen⟩
  rw [dist_eq_hkDistance, dist_eq_hkDistance, hlen, mul_one]
  exact h s t hs.1 ht.1

/-- Every tight pair for these endpoints sends the midpoint atom to π/4 with squared
growth 8/5 and Monge cost 1/4. -/
theorem midpoint_characteristic {f g : ℝ → EReal}
    (h : IsTightOptimalDualPair (movingAtom 0).toFiniteMeasure (movingAtom 1).toFiniteMeasure 1 f g) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap (1 / 2) 1 u
    let q := hopfLaxCharacteristicGrowth (1 / 2) 1 u
    T (Real.arctan (1 / 2)) = Real.pi / 4 ∧ q (Real.arctan (1 / 2)) ^ 2 = 8 / 5 ∧
      mongeCost (movingAtom (1 / 2)).toFiniteMeasure T (fun x ↦ (q x).toNNReal) = 1 / 4 := by
  intro u T q
  let x := Real.arctan (1 / 2)
  let y := Real.pi / 4
  have hsol := h.characteristic_monge movingAtom_unit_geodesic.1 (s := 1 / 2) (t := 1)
    (by norm_num) (by norm_num) (by norm_num [mem_Icc])
  have hμ : (movingAtom (1 / 2)).toFiniteMeasure.toMeasure =
      ENNReal.ofReal (5 / 4) • Measure.dirac x := by
    rw [movingAtom_measure]
    norm_num [x]
  have hν : (movingAtom 1).toFiniteMeasure.toMeasure = (2 : ℝ≥0∞) • Measure.dirac y := by
    rw [movingAtom_measure, Real.arctan_one]
    norm_num [y]
  have himg := hsol.weightedImage
  change transportGrowthMeasure _ T (fun z ↦ (q z).toNNReal) = _ at himg
  rw [hμ, hν, transportGrowthMeasure, withDensity_smul_measure, dirac_withDensity, smul_smul,
    Measure.map_smul _ aemeasurable_dirac, Measure.map_dirac] at himg
  have hT : T x = y := by
    by_contra hne
    have he := congrArg (fun m : Measure ℝ ↦ m {y}) himg
    simp [Measure.smul_apply, smul_eq_mul, hne] at he
  have hq : 0 ≤ q x := hopfLaxCharGrowth_nonneg _ _ _
  have hmass := congrArg (fun m : Measure ℝ ↦ (m univ).toReal) himg
  norm_num [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hq] at hmass
  refine ⟨hT, ?_, hsol.cost_eq.trans ?_⟩
  · change q x ^ 2 = 8 / 5
    linarith only [hmass]
  · rw [movingAtom_dist_sq (by norm_num) (by norm_num)]
    norm_num

/-- The preceding computation applies to an existing tight pair. The midpoint and
final locations are distinct and the geodesic has unit speed. -/
theorem moving_monge_example :
    Sec2.IsGeodesic movingAtom ∧ Real.arctan (1 / 2) < Real.pi / 4 ∧
    ∃ f g : ℝ → EReal,
      IsTightOptimalDualPair (movingAtom 0).toFiniteMeasure (movingAtom 1).toFiniteMeasure 1 f g ∧
      let u := fun x ↦ dualSourcePotential 1 (f x)
      let T := hopfLaxCharacteristicMap (1 / 2) 1 u
      let q := hopfLaxCharacteristicGrowth (1 / 2) 1 u
      T (Real.arctan (1 / 2)) = Real.pi / 4 ∧ q (Real.arctan (1 / 2)) ^ 2 = 8 / 5 ∧
        mongeCost (movingAtom (1 / 2)).toFiniteMeasure T (fun z ↦ (q z).toNNReal) = 1 / 4 := by
  obtain ⟨f, g, h, _, _⟩ := exists_tightOptimalDualPair
    (movingAtom 0).toFiniteMeasure (movingAtom 1).toFiniteMeasure zero_lt_one
  exact ⟨movingAtom_unit_geodesic.1, Real.arctan_one ▸ Real.arctan_strictMono (by norm_num : (1/2 : ℝ) < 1),
    f, g, h, midpoint_characteristic h⟩

#print axioms movingAtom_unit_geodesic
#print axioms midpoint_characteristic
#print axioms moving_monge_example

end HopfLaxMovingMongeChecks
