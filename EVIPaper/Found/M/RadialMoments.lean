module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.Homogeneous
public import EVIPaper.Found.G.PhysicalTopology

/-! Author: codex. The homogeneous marginal's total mass is the squared
radial moment. These identities justify finiteness of radius-weighted
plans without assuming existence of an optimizer or an HK metric. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- Apex mass contributes zero; the whole squared radial moment is retained. -/
theorem homogeneousMarginal_mass (α : Measure (PhysicalCone X)) :
    homogeneousMarginal α univ = ∫⁻ p, ENNReal.ofReal (radius p ^ 2) ∂α := by
  have hs : MeasurableSet (range (positive : X × Ioi (0 : ℝ) → PhysicalCone X)) :=
    embedding_positive.measurableSet_range
  have hz : ∫⁻ p in (range (positive : X × Ioi (0 : ℝ) → PhysicalCone X))ᶜ,
      ENNReal.ofReal (radius p ^ 2) ∂α = 0 := by
    apply setLIntegral_eq_zero hs.compl
    intro p hp
    have hr : radius p = 0 := by
      by_contra hr
      have : 0 < radius p := lt_of_le_of_ne (radius_nonneg p) (Ne.symm hr)
      exact hp (by rwa [range_positive])
    simp [hr]
  rw [homogeneousMarginal, Measure.map_apply measurable_fst MeasurableSet.univ]
  simp only [preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (radius p ^ 2) ∂((α.comap positive).map positive) :=
      (embedding_positive.lintegral_map _).symm
    _ = ∫⁻ p in range (positive : X × Ioi (0 : ℝ) → PhysicalCone X),
        ENNReal.ofReal (radius p ^ 2) ∂α := by rw [embedding_positive.map_comap]
    _ = _ := by
      have h := lintegral_add_compl (fun p ↦ ENNReal.ofReal (radius p ^ 2)) hs (μ := α)
      simpa only [hz, add_zero] using h

/-- The moment formula for either endpoint of a finite cone plan. -/
theorem homogeneousMarginalAt_mass (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    homogeneousMarginalAt i α univ =
      ∫⁻ p, ENNReal.ofReal (radius (if i = 0 then p.1 else p.2) ^ 2)
        ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
  unfold homogeneousMarginalAt
  rw [homogeneousMarginal_mass,
    lintegral_map (measurable_radius.pow_const 2).ennreal_ofReal]
  by_cases h : i = 0
  · simpa only [h, ite_true] using
      (measurable_fst : Measurable (Prod.fst : PhysicalCone X × PhysicalCone X → PhysicalCone X))
  · simpa only [h, ite_false] using
      (measurable_snd : Measurable (Prod.snd : PhysicalCone X × PhysicalCone X → PhysicalCone X))

namespace AdmissiblePlan

variable {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

theorem first_radial_moment (h : AdmissiblePlan μ ν α) :
    ∫⁻ p, ENNReal.ofReal (radius p.1 ^ 2) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) =
      (μ.toFiniteMeasure : Measure X) univ := by
  simpa only [ite_true, h.1] using (homogeneousMarginalAt_mass 0 α).symm

theorem second_radial_moment (h : AdmissiblePlan μ ν α) :
    ∫⁻ p, ENNReal.ofReal (radius p.2 ^ 2) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) =
      (ν.toFiniteMeasure : Measure X) univ := by
  simpa only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, h.2] using
    (homogeneousMarginalAt_mass 1 α).symm

theorem withDensity_first_finite (h : AdmissiblePlan μ ν α) :
    IsFiniteMeasure ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
      (fun p ↦ ENNReal.ofReal (radius p.1 ^ 2))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.first_radial_moment]
  exact measure_lt_top _ _

theorem withDensity_second_finite (h : AdmissiblePlan μ ν α) :
    IsFiniteMeasure ((α : Measure (PhysicalCone X × PhysicalCone X)).withDensity
      (fun p ↦ ENNReal.ofReal (radius p.2 ^ 2))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h.second_radial_moment]
  exact measure_lt_top _ _

/-- Every admissible plan has finite cost, even before an optimizer exists. -/
theorem cost_le_two_mass_add [MetricSpace X] (h : AdmissiblePlan μ ν α) :
    conePlanCost α ≤ 2 * ((μ.toFiniteMeasure : Measure X) univ +
      (ν.toFiniteMeasure : Measure X) univ) := by
  have hleft : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
      ENNReal.ofReal (radius p.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  calc
    conePlanCost α ≤ ∫⁻ p, 2 * (ENNReal.ofReal (radius p.1 ^ 2) +
        ENNReal.ofReal (radius p.2 ^ 2)) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
      apply lintegral_mono
      intro p
      have hd : dist p.1 p.2 ≤ radius p.1 + radius p.2 := by
        simpa only [dist_apex_left, dist_apex_right] using dist_triangle p.1 apex p.2
      have hs : costSq p.1 p.2 ≤ 2 * (radius p.1 ^ 2 + radius p.2 ^ 2) := by
        rw [← dist_sq]
        nlinarith [radius_nonneg p.1, radius_nonneg p.2,
          dist_nonneg (x := p.1) (y := p.2), sq_nonneg (radius p.1 - radius p.2)]
      simpa only [cost, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] using
          ENNReal.ofReal_le_ofReal hs
    _ = _ := by
      rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_add_left hleft,
        h.first_radial_moment, h.second_radial_moment]

theorem cost_ne_top [MetricSpace X] (h : AdmissiblePlan μ ν α) : conePlanCost α ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)) h.cost_le_two_mass_add

end AdmissiblePlan

end EVIPaper
