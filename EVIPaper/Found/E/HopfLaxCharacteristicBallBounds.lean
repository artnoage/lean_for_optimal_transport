module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicProjection
public import EVIPaper.Found.E.LETBallDensityBounds

/-! Author: codex. Radius and displacement of a characteristic between two
comparison times whose ordinary LET marginal densities have a common positive floor. -/

@[expose] public section
namespace EVIPaper.LogEntropyTransport.IsTightOptimalDualPair

open MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {γ : ℝ → HKMeasure E} {f g : E → EReal}

/-- For a characteristic based at the interior comparison time, the positive
density floor gives both sharp radius bounds and the strict angular cutoff.
The endpoint time ranges over the closed interval and may equal the starting time. -/
theorem ae_characteristic_ball_bounds
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ η : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure,
      (∀ π : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure,
        objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure η.1 ≤
          objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure π.1) →
      (∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, C ≤ (η.1.toMeasure.fst.rnDeriv (γ s).toFiniteMeasure x).toReal) ∧
      (∀ᵐ y ∂(γ t).toFiniteMeasure.toMeasure, C ≤ (η.1.toMeasure.snd.rnDeriv (γ t).toFiniteMeasure y).toReal)) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, C ≤ q x ∧ q x ≤ C⁻¹ ∧ dist x (T x) ≤ Real.arccos C := by
  intro u T q
  have hu (x : E) : ((-1 / 2 : ℝ) : EReal) ≤ u x := half_floor_le_dualSourcePotential_one (f x)
  obtain ⟨hadm, hcost⟩ := h.characteristicPlan_optimal hγ hs hs' ⟨hs.le, hs'.le⟩ ht
  have hproj := projection_dilatedActivePlan_optimal (0 : E) hadm (hcost.trans (hkDistance_sq _ _))
  rw [map_dilatedActivePlan_eq_planOfCone] at hproj
  let η : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure := ⟨planOfCone (0 : E) hadm, hproj.1⟩
  have hmin (π : OrdinaryPlan (γ s).toFiniteMeasure (γ t).toFiniteMeasure) :
      objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure η.1 ≤
        objective (γ s).toFiniteMeasure (γ t).toFiniteMeasure π.1 := hproj.2.2 π.1
  let a := fun x ↦ (η.1.toMeasure.fst.rnDeriv (γ s).toFiniteMeasure x).toReal
  let b := fun y ↦ (η.1.toMeasure.snd.rnDeriv (γ t).toFiniteMeasure y).toReal
  obtain ⟨ha, hb⟩ := hlower η hmin
  have htarget : ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, 0 < q x → C ≤ b (T x) := by
    have himg : ∀ᵐ y ∂transportGrowthMeasure (γ s).toFiniteMeasure.toMeasure T
        (fun x ↦ (q x).toNNReal), C ≤ b y := by
      rwa [(h.characteristic_monge hγ hs hs' ht).weightedImage]
    have hp := ae_of_ae_map (measurable_hopfLaxCharacteristicMap hs hs' hu t).aemeasurable himg
    have hw := (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).coe_nnreal_ennreal.pow_const 2
    filter_upwards [(ae_withDensity_iff hw).mp hp] with x hx hq
    exact hx (pow_ne_zero _ (ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hq)).ne')
  have hid := h.ae_characteristic_density_identities hγ hs hs' ht η hmin
  filter_upwards [ha, htarget, hid] with x h₀ h₁ hz
  let c := hopfLaxCos (dist x (T x))
  change C ≤ a x at h₀
  change a x = q x * c ∧ a x = q x ^ 2 * b (T x) at hz
  have hq : 0 ≤ q x := hopfLaxCharGrowth_nonneg _ _ _
  have hc : 0 ≤ c := hopfLaxCos_nonneg dist_nonneg
  have hc' : c ≤ 1 := Real.cos_le_one _
  have hq₀ : C ≤ q x := (h₀.trans_eq hz.1).trans (mul_le_of_le_one_right hq hc')
  have hqpos := hC.trans_le hq₀
  have h₁' := h₁ hqpos
  have hrel : q x * b (T x) = c := by
    apply mul_left_cancel₀ hqpos.ne'
    calc
      q x * (q x * b (T x)) = q x ^ 2 * b (T x) := by ring
      _ = q x * c := hz.2.symm.trans hz.1
  have hqc : q x ≤ C⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hC).mpr ((mul_le_mul_of_nonneg_left h₁' hq).trans (hrel.le.trans hc'))
  have hcontact : a x * b (T x) = c ^ 2 := by
    rw [hz.1, ← hrel]
    ring
  have hcc : C ≤ c := by
    apply (sq_le_sq₀ hC.le hc).mp
    rw [sq C]
    exact (mul_le_mul h₀ h₁' hC.le (hC.trans_le h₀).le).trans_eq hcontact
  have hd := dist_start_hopfLaxCharacteristicMap_lt s t u x
  change C ≤ Real.cos (min (dist x (T x)) (Real.pi / 2)) at hcc
  rw [min_eq_left hd.le] at hcc
  have hang := Real.arccos_le_arccos hcc
  rw [Real.arccos_cos dist_nonneg (hd.le.trans (by linarith [Real.pi_pos]))] at hang
  exact ⟨hq₀, hqc, hang⟩

/-- Direct form for comparison measures in the common one-sided ball-mass class.
Only centers in the prescribed set containing both supports are required. -/
theorem ae_characteristic_bounds_of_ballMass
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : t ∈ Icc 0 1)
    {S : Set E} {r c M : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) (hc : 0 < c) (hM : 0 < M)
    (hμ : BallMassBoundsOn (γ s).toFiniteMeasure.toMeasure S r c M)
    (hν : BallMassBoundsOn (γ t).toFiniteMeasure.toMeasure S r c M)
    (sμ : (γ s).toFiniteMeasure.toMeasure.support ⊆ S) (sν : (γ t).toFiniteMeasure.toMeasure.support ⊆ S) :
    let C := ballDensityLower r c M
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let T := hopfLaxCharacteristicMap s t u
    let q := hopfLaxCharacteristicGrowth s t u
    ∀ᵐ x ∂(γ s).toFiniteMeasure.toMeasure, C ≤ q x ∧ q x ≤ C⁻¹ ∧ dist x (T x) ≤ Real.arccos C := by
  apply h.ae_characteristic_ball_bounds hγ hs hs' ht (ballDensityLower_pos hr hrπ hc hM)
  intro η hmin
  have hb := optimalDensityBounds_of_ballMass η hmin hr hrπ hc hM hμ hν sμ sν
  exact ⟨hb.source_density.mono fun _ hx ↦ hx.1, hb.target_density.mono fun _ hx ↦ hx.1⟩

end EVIPaper.LogEntropyTransport.IsTightOptimalDualPair
