module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.RadialCostBounds
public import EVIPaper.Found.M.PlanOperations
public import EVIPaper.Found.M.SquareComparison

/-! Author: codex. Exact zero-endpoint costs and radial mass comparison for finite
admissible plans, under an arbitrary base distance function and measurable structure. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A zero homogeneous marginal forces the corresponding coordinate to be the apex a.e. -/
theorem ae_coord_apex_of_homogeneous_zero (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (h : homogeneousMarginalAt i α = 0) :
    ∀ᵐ p ∂(α : Measure (PhysicalCone X × PhysicalCone X)), ConePair.coord i p = apex := by
  have hm : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
      ENNReal.ofReal (radius (ConePair.coord i p) ^ 2)) :=
    ((measurable_radius.comp (ConePair.measurable_coord i)).pow_const 2).ennreal_ofReal
  have hz : (∫⁻ p, ENNReal.ofReal (radius (ConePair.coord i p) ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X))) = 0 := by
    simpa [ConePair.coord, h] using (homogeneousMarginalAt_mass i α).symm
  filter_upwards [(lintegral_eq_zero_iff hm).mp hz] with p hp
  apply (radius_eq_zero_iff _).mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (sq_nonneg _)

namespace AdmissiblePlan

variable [Dist X] {μ ν : HKMeasure X}
  {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The finite-cost bound does not require any metric axiom on the base distance. -/
theorem cost_le_two_mass_add_of_dist (h : AdmissiblePlan μ ν α) :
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
      simpa only [cost, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat] using
          ENNReal.ofReal_le_ofReal (costSq_le_two_radius_sq p.1 p.2)
    _ = _ := by
      rw [lintegral_const_mul' 2 _ (by norm_num), lintegral_add_left hleft,
        h.first_radial_moment, h.second_radial_moment]

theorem cost_ne_top_of_dist (h : AdmissiblePlan μ ν α) : conePlanCost α ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩))
      h.cost_le_two_mass_add_of_dist

/-- Every admissible plan to zero has cost equal to the first endpoint's mass. -/
theorem cost_zero_right (h : AdmissiblePlan μ ⟨0⟩ α) :
    conePlanCost α = (μ.toFiniteMeasure : Measure X) univ := by
  have hz : ∀ᵐ p ∂(α : Measure (PhysicalCone X × PhysicalCone X)), p.2 = apex := by
    simpa only [ConePair.coord, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] using
      ae_coord_apex_of_homogeneous_zero 1 α h.2
  calc
    conePlanCost α = ∫⁻ p, ENNReal.ofReal (radius p.1 ^ 2)
        ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
      apply lintegral_congr_ae
      filter_upwards [hz] with p hp
      simp only [hp, cost, costSq_apex_right]
    _ = _ := h.first_radial_moment

/-- Every admissible plan from zero has cost equal to the second endpoint's mass. -/
theorem cost_zero_left (h : AdmissiblePlan ⟨0⟩ ν α) :
    conePlanCost α = (ν.toFiniteMeasure : Measure X) univ := by
  have hz : ∀ᵐ p ∂(α : Measure (PhysicalCone X × PhysicalCone X)), p.1 = apex := by
    simpa only [ConePair.coord, ite_true] using ae_coord_apex_of_homogeneous_zero 0 α h.1
  calc
    conePlanCost α = ∫⁻ p, ENNReal.ofReal (radius p.2 ^ 2)
        ∂(α : Measure (PhysicalCone X × PhysicalCone X)) := by
      apply lintegral_congr_ae
      filter_upwards [hz] with p hp
      simp only [hp, cost, costSq_apex_left]
    _ = _ := h.second_radial_moment

/-- Any admissible plan bounds the difference of the square roots of endpoint masses. -/
theorem abs_sqrt_mass_sub_le_sqrt_cost (h : AdmissiblePlan μ ν α) :
    |Real.sqrt ((μ.toFiniteMeasure : Measure X) univ).toReal -
      Real.sqrt ((ν.toFiniteMeasure : Measure X) univ).toReal| ≤
        Real.sqrt (conePlanCost α).toReal := by
  have hd : (∫⁻ p, ENNReal.ofReal (|radius p.1 - radius p.2| ^ 2)
      ∂(α : Measure (PhysicalCone X × PhysicalCone X))) ≤ conePlanCost α := by
    apply lintegral_mono
    intro p
    simpa only [sq_abs, cost] using
      ENNReal.ofReal_le_ofReal (radius_sub_sq_le_costSq p.1 p.2)
  have hf : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ radius p.1) :=
    measurable_radius.comp measurable_fst
  have hg : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦ radius p.2) :=
    measurable_radius.comp measurable_snd
  have hcomp := abs_sqrt_lintegral_sq_sub_le
    (μ := (α : Measure (PhysicalCone X × PhysicalCone X))) hf.aemeasurable hg.aemeasurable
    (fun p ↦ radius_nonneg p.1) (fun p ↦ radius_nonneg p.2)
    (by rw [h.first_radial_moment]; exact measure_ne_top _ _)
    (by rw [h.second_radial_moment]; exact measure_ne_top _ _)
    (ne_top_of_le_ne_top h.cost_ne_top_of_dist hd)
  rw [h.first_radial_moment, h.second_radial_moment] at hcomp
  exact hcomp.trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono h.cost_ne_top_of_dist hd))

end AdmissiblePlan
end EVIPaper
