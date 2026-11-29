module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConeDilation

/-! codex. Almost-everywhere recovery of the normalized radii in LMS18 Theorem 7.20(iv).
The ratios to the inverse-density radii have product one. Domination of the two
homogeneous marginals forces equality in the arithmetic–geometric mean inequality. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

private theorem lintegral_radius_ratio_le {Ω : Type*} [MeasurableSpace Ω] (β : Measure Ω)
    (o : X) {u : Ω → PhysicalCone X} (hu : Measurable u) {m η : Measure X}
    [IsFiniteMeasure m] [IsFiniteMeasure η] (hm : m ≪ η)
    (hp : β.map (fun z ↦ baseWithDefault o (u z)) = m)
    (hdom : homogeneousMarginal (β.map u) ≤ η) :
    ∫⁻ z, ENNReal.ofReal ((radius (u z) / √(inverseWeight m η (baseWithDefault o (u z)))) ^ 2)
      ∂β ≤ β univ := by
  let x := fun z ↦ baseWithDefault o (u z)
  have hx : Measurable x := (measurable_baseWithDefault o).comp hu
  have hr : Measurable (fun z ↦ ENNReal.ofReal (radius (u z) ^ 2)) :=
    ((measurable_radius.comp hu).pow_const 2).ennreal_ofReal
  have hd : Measurable (fun z ↦ m.rnDeriv η (x z)) := (Measure.measurable_rnDeriv m η).comp hx
  have ha : ∀ᵐ z ∂β.map x, (m.rnDeriv η z).toReal ≠ 0 := by
    rw [show β.map x = m from hp]
    exact ae_iff.mpr (measure_compl_activeSet hm)
  calc
    _ = ∫⁻ z, ENNReal.ofReal (radius (u z) ^ 2) * m.rnDeriv η (x z) ∂β := by
      apply lintegral_congr_ae
      filter_upwards [ae_of_ae_map hx.aemeasurable ha] with z hz
      change ENNReal.ofReal ((radius (u z) / √(inverseWeight m η (x z))) ^ 2) = _
      have htop : m.rnDeriv η (x z) ≠ ⊤ := fun he ↦ hz (by simp [he])
      rw [div_pow, Real.sq_sqrt (inverseWeight_pos _ _ _).le, inverseWeight,
        ite_eq_right hz, div_inv_eq_mul, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal htop]
    _ = ∫⁻ x, m.rnDeriv η x ∂homogeneousMarginal (β.map u) := by
      rw [← map_radial_weight_eq_homogeneous β o hu,
        lintegral_map (Measure.measurable_rnDeriv m η) hx,
        lintegral_withDensity_eq_lintegral_mul β hr hd]
      rfl
    _ ≤ ∫⁻ x, m.rnDeriv η x ∂η := lintegral_mono' hdom le_rfl
    _ ≤ m univ := Measure.lintegral_rnDeriv_le
    _ = β univ := by rw [← hp, Measure.map_apply hx MeasurableSet.univ, preimage_univ]

private theorem eq_inverseLift_of_radius (o : X) (m η : Measure X) (p : PhysicalCone X)
    (he : radius p = √(inverseWeight m η (baseWithDefault o p))) :
    p = inverseLift m η (baseWithDefault o p) := by
  rcases p with ⟨a | p⟩
  · exact False.elim ((Real.sqrt_pos.mpr (inverseWeight_pos _ _ _)).ne' he.symm)
  · exact congrArg positive (Prod.ext rfl (Subtype.ext he))

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- A normalized feasible cone measure is recovered from its ordinary minimizing
projection by lifting each base coordinate to its inverse-density radius. -/
theorem lift_projection_eq_of_unit_match (o : X) (β : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (γ : OrdinaryPlan μ ν) (hproj : β.map (basePair o) = γ.1)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    (h₀ : homogeneousMarginalAt 0 β ≤ (μ : Measure X))
    (h₁ : homogeneousMarginalAt 1 β ≤ (ν : Measure X))
    (hn : ∀ᵐ z ∂(β : Measure _), coneMatch o z = 1) :
    γ.1.map (inversePair μ ν γ.1) = β := by
  let ρ := (β : Measure (PhysicalCone X × PhysicalCone X))
  let m := (γ.1 : Measure (X × X)).fst
  let n := (γ.1 : Measure (X × X)).snd
  let x := fun z : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o z.1
  let y := fun z : PhysicalCone X × PhysicalCone X ↦ baseWithDefault o z.2
  have hx : Measurable x := (measurable_baseWithDefault o).comp measurable_fst
  have hy : Measurable y := (measurable_baseWithDefault o).comp measurable_snd
  have hp : ρ.map (basePair o) = (γ.1 : Measure (X × X)) :=
    congrArg (fun π : FiniteMeasure (X × X) ↦ (π : Measure (X × X))) hproj
  have hm : ρ.map x = m := by
    change _ = (γ.1 : Measure (X × X)).fst
    rw [← hp]
    exact (Measure.fst_map_prodMk hx hy).symm
  have hnm : ρ.map y = n := by
    change _ = (γ.1 : Measure (X × X)).snd
    rw [← hp]
    exact (Measure.snd_map_prodMk hx hy).symm
  let a := fun z : PhysicalCone X × PhysicalCone X ↦ radius z.1 / √(inverseWeight m μ (x z))
  let b := fun z : PhysicalCone X × PhysicalCone X ↦ radius z.2 / √(inverseWeight n ν (y z))
  have ha : Measurable a := (measurable_radius.comp measurable_fst).div
    (((measurable_inverseWeight m μ).comp hx).sqrt)
  have hb : Measurable b := (measurable_radius.comp measurable_snd).div
    (((measurable_inverseWeight n ν).comp hy).sqrt)
  have hIa : ∫⁻ z, ENNReal.ofReal (a z ^ 2) ∂ρ ≤ ρ univ :=
    lintegral_radius_ratio_le ρ o measurable_fst γ.2.1 hm h₀
  have hIb : ∫⁻ z, ENNReal.ofReal (b z ^ 2) ∂ρ ≤ ρ univ :=
    lintegral_radius_ratio_le ρ o measurable_snd γ.2.2 hnm (by
      simpa only [homogeneousMarginalAt, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] using h₁)
  have hnorm := ae_inversePair_matchedWeight_eq_one γ hmin
  rw [← hp] at hnorm
  have hab : ∀ᵐ z ∂ρ, a z * b z = 1 := by
    filter_upwards [hn, ae_of_ae_map (measurable_basePair o).aemeasurable hnorm] with z hz hi
    let c := Real.cos (min (dist (x z) (y z)) (Real.pi / 2))
    change radius z.1 * radius z.2 * c = 1 at hz
    change √(inverseWeight m μ (x z)) * √(inverseWeight n ν (y z)) * c = 1 at hi
    have hc : c ≠ 0 := fun he ↦ by simp [he] at hz
    have he := mul_right_cancel₀ hc (hz.trans hi.symm)
    change (radius z.1 / _) * (radius z.2 / _) = 1
    rw [div_mul_div_comm, he, div_self (mul_ne_zero (Real.sqrt_pos.mpr (inverseWeight_pos _ _ _)).ne'
      (Real.sqrt_pos.mpr (inverseWeight_pos _ _ _)).ne')]
  let s := fun z ↦ ENNReal.ofReal (a z ^ 2) + ENNReal.ofReal (b z ^ 2)
  have hs : Measurable s := (ha.pow_const 2).ennreal_ofReal.add (hb.pow_const 2).ennreal_ofReal
  have lower : ∀ᵐ z ∂ρ, (2 : ℝ≥0∞) ≤ s z := by
    filter_upwards [hab] with z hz
    change 2 ≤ ENNReal.ofReal (a z ^ 2) + ENNReal.ofReal (b z ^ 2)
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a z - b z)])
  have hconst : ∫⁻ _z, (2 : ℝ≥0∞) ∂ρ = ρ univ + ρ univ := by rw [lintegral_const, two_mul]
  have upper : ∫⁻ z, s z ∂ρ ≤ ∫⁻ _z, (2 : ℝ≥0∞) ∂ρ := by
    rw [hconst, show (∫⁻ z, s z ∂ρ) = _ from lintegral_add_left (ha.pow_const 2).ennreal_ofReal _]
    exact add_le_add hIa hIb
  have fin : (∫⁻ _z, (2 : ℝ≥0∞) ∂ρ) ≠ ⊤ := by
    rw [hconst]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have heq := ae_eq_of_ae_le_of_lintegral_le lower fin hs.aemeasurable upper
  apply FiniteMeasure.toMeasure_injective
  change (γ.1 : Measure (X × X)).map (inversePair μ ν γ.1) = ρ
  rw [← hp, Measure.map_map (measurable_inversePair μ ν γ.1) (measurable_basePair o)]
  calc
    _ = ρ.map id := by
      apply Measure.map_congr
      filter_upwards [heq, hab] with z hsum hprod
      change (2 : ℝ≥0∞) = ENNReal.ofReal (a z ^ 2) + ENNReal.ofReal (b z ^ 2) at hsum
      have hs' : (2 : ℝ) = a z ^ 2 + b z ^ 2 := by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hsum
        simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (sq_nonneg _))]
          using congrArg ENNReal.toReal hsum
      have he : a z = b z := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [hs', hprod] :
        (a z - b z) ^ 2 = 0))
      have hpos : 0 ≤ a z := div_nonneg (radius_nonneg _) (Real.sqrt_nonneg _)
      have ha1 : a z = 1 := by rw [← he] at hprod; nlinarith
      have hb1 : b z = 1 := he ▸ ha1
      have hx' := (div_eq_one_iff_eq (Real.sqrt_pos.mpr (inverseWeight_pos m μ (x z))).ne').mp ha1
      have hy' := (div_eq_one_iff_eq (Real.sqrt_pos.mpr (inverseWeight_pos n ν (y z))).ne').mp hb1
      exact Prod.ext (eq_inverseLift_of_radius o m μ z.1 hx').symm
        (eq_inverseLift_of_radius o n ν z.2 hy').symm
    _ = ρ := Measure.map_id

/-- The normalized active dilation of each supplied physical optimizer equals the inverse-density
lift of its own ordinary projection, as a measure on the pair of cones. -/
theorem lift_projection_dilatedActivePlan (o : X) (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    let β := dilatedActivePlan h
    let γ := β.map (basePair o)
    γ.map (inversePair μ ν γ) = β := by
  let β := dilatedActivePlan h
  let γ := β.map (basePair o)
  have hp := projection_dilatedActivePlan_optimal o h hopt
  let π : OrdinaryPlan μ ν := ⟨γ, hp.1⟩
  have hd := activePlans_relaxed_optimal h hopt β (Set.mem_insert_of_mem _ rfl)
  apply lift_projection_eq_of_unit_match o β π rfl (fun η ↦ hp.2.2 η.1) hd.1 hd.2.1
  exact (ae_dilatedActivePlan_normalized o h).mono fun _ hz ↦ hz.1

/-- Every supplied physical optimizer has a normalized dilation which is the active
lift of an ordinary minimizer. This formulation also covers the empty base. -/
theorem exists_minimizer_lifting_dilatedActivePlan (h : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hopt : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) :
    ∃ γ : OrdinaryPlan μ ν, (∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) ∧
      γ.1.map (inversePair μ ν γ.1) = dilatedActivePlan h := by
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
    refine ⟨γ, fun π ↦ ?_, ?_⟩
    · change objective μ ν 0 ≤ _
      simp [objective_zero, univ_eq_empty_iff.mpr hempty]
    · have ha (p : PhysicalCone X) : p = apex := by
        rcases p with ⟨a | p⟩
        · cases a
          rfl
        · exact isEmptyElim p.1
      have hz (z : PhysicalCone X × PhysicalCone X) : matchFactor z = 0 := by
        simp [matchFactor, ha z.1, ha z.2, halfCostSq]
      apply FiniteMeasure.toMeasure_injective
      change (0 : Measure (X × X)).map _ = ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
        (fun z ↦ ENNReal.ofReal (matchFactor z ^ 2))).map dilateMatchedPair
      simp [hz]
  | inr hX =>
    obtain ⟨o⟩ := hX
    have hp := projection_dilatedActivePlan_optimal o h hopt
    exact ⟨⟨_, hp.1⟩, fun π ↦ hp.2.2 π.1, lift_projection_dilatedActivePlan o h hopt⟩

end EVIPaper.LogEntropyTransport
