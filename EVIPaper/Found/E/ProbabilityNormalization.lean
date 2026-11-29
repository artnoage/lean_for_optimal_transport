module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FiniteCost
public import EVIPaper.Found.M.ApexPlans
public import EVIPaper.Found.M.PlanMass

/-! codex. Probability normalization of finite HK competitors, including two zero endpoints.
The sum of the squared radii is constant after normalization. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set Filter Topology
open scoped NNReal ENNReal

namespace ConePair

variable {X : Type*}

/-- The sum of the two squared cone radii. Its integral is the total endpoint mass. -/
noncomputable def radiusSqSum (z : PhysicalCone X × PhysicalCone X) : ℝ :=
  radius z.1 ^ 2 + radius z.2 ^ 2

theorem radiusSqSum_nonneg (z : PhysicalCone X × PhysicalCone X) : 0 ≤ radiusSqSum z :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radiusSqSum_eq_zero_iff (z : PhysicalCone X × PhysicalCone X) :
    radiusSqSum z = 0 ↔ z = (apex, apex) := by
  rw [radiusSqSum, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), Prod.ext_iff]
  simp only [sq_eq_zero_iff, radius_eq_zero_iff]

variable [MeasurableSpace X]

theorem measurable_radiusSqSum : Measurable (radiusSqSum (X := X)) :=
  ((measurable_radius.comp measurable_fst).pow_const 2).add
    ((measurable_radius.comp measurable_snd).pow_const 2)

end ConePair

open ConePair

variable {X : Type*} [MeasurableSpace X] {μ ν : HKMeasure X}
  {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- The squared joint radius has the same integral for every plan with given endpoints. -/
theorem AdmissiblePlan.lintegral_radiusSqSum (h : AdmissiblePlan μ ν α) :
    ∫⁻ z, ENNReal.ofReal (radiusSqSum z) ∂(α : Measure (PhysicalCone X × PhysicalCone X)) =
      ((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ≥0∞) := by
  simp only [radiusSqSum, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hleft : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦
      ENNReal.ofReal (radius z.1 ^ 2)) :=
    ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  rw [lintegral_add_left hleft, h.first_radial_moment, h.second_radial_moment]
  simp only [ENNReal.coe_add, FiniteMeasure.ennreal_mass]

/-- A probability competitor for the prescribed endpoints on their joint-radius sphere. -/
def IsSphericalPlan (μ ν : HKMeasure X)
    (β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)) : Prop :=
  AdmissiblePlan μ ν β.toFiniteMeasure ∧
    ∀ᵐ z ∂(β : Measure (PhysicalCone X × PhysicalCone X)), radiusSqSum z =
      ((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ)

/-- Either coordinate radius is at most the square root of the total endpoint mass. -/
theorem IsSphericalPlan.ae_radius_le {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    (h : IsSphericalPlan μ ν β) :
    let R := √((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ)
    ∀ᵐ z ∂(β : Measure (PhysicalCone X × PhysicalCone X)), radius z.1 ≤ R ∧ radius z.2 ≤ R := by
  dsimp only
  filter_upwards [h.2] with z hz
  rw [← hz]
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

/-- A positive total endpoint mass excludes the double vertex almost everywhere. -/
theorem IsSphericalPlan.ae_ne_apex_of_pos {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    (h : IsSphericalPlan μ ν β) (hm : 0 < μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass) :
    ∀ᵐ z ∂(β : Measure (PhysicalCone X × PhysicalCone X)), z ≠ (apex, apex) := by
  filter_upwards [h.2] with z hz he
  exact (show 0 < ((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ) from hm).ne'
    (hz.symm.trans ((radiusSqSum_eq_zero_iff z).mpr he))

/-- For two zero endpoints, every finite admissible plan is exactly its total mass at the
double vertex. Conversely any finite plan of this form satisfies the two constraints. -/
theorem admissiblePlan_zero_zero_iff (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    AdmissiblePlan (⟨0⟩ : HKMeasure X) ⟨0⟩ α ↔
      (α : Measure (PhysicalCone X × PhysicalCone X)) =
        (α.mass : ℝ≥0∞) • Measure.dirac (apex, apex) := by
  let f : PhysicalCone X × PhysicalCone X → PhysicalCone X × PhysicalCone X := fun _ ↦ (apex, apex)
  have hmap : ((α.map f : FiniteMeasure _) : Measure (PhysicalCone X × PhysicalCone X)) =
      (α.mass : ℝ≥0∞) • Measure.dirac (apex, apex) := by
    rw [FiniteMeasure.toMeasure_map, FiniteMeasure.ennreal_mass]
    exact Measure.map_const _ _
  constructor
  · intro h
    have he : id =ᵐ[(α : Measure (PhysicalCone X × PhysicalCone X))] f := by
      filter_upwards [ae_coord_apex_of_homogeneous_zero 0 α h.1,
        ae_coord_apex_of_homogeneous_zero 1 α h.2] with z hz₀ hz₁
      exact Prod.ext (by simpa [coord] using hz₀) (by simpa [coord] using hz₁)
    exact (Measure.map_id.symm.trans (Measure.map_congr he)).trans hmap
  · intro ha
    have hα : α = α.map f := FiniteMeasure.toMeasure_injective (ha.trans hmap.symm)
    have hc (i : Fin 2) : homogeneousMarginalAt i α = 0 :=
      (congrArg (homogeneousMarginalAt i) hα).trans (homogeneousMarginalAt_const_apex i α)
    exact ⟨hc 0, hc 1⟩

/-- The only spherical probability for two zero measures is the atom at the double vertex. -/
theorem IsSphericalPlan.eq_dirac_of_zero {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X)}
    (h : IsSphericalPlan (⟨0⟩ : HKMeasure X) ⟨0⟩ β) :
    (β : Measure (PhysicalCone X × PhysicalCone X)) = Measure.dirac (apex, apex) := by
  simpa using (admissiblePlan_zero_zero_iff β.toFiniteMeasure).mp h.1

namespace SphericalNormalization

private noncomputable def factor (m : ℝ≥0) (z : PhysicalCone X × PhysicalCone X) : ℝ :=
  √(radiusSqSum z / m)

omit [MeasurableSpace X] in
private theorem factor_sq (m : ℝ≥0) (z : PhysicalCone X × PhysicalCone X) :
    factor m z ^ 2 = radiusSqSum z / m :=
  Real.sq_sqrt (div_nonneg (radiusSqSum_nonneg z) m.coe_nonneg)

omit [MeasurableSpace X] in
private theorem factor_pos {m : ℝ≥0} (hm : 0 < m) (z : PhysicalCone X × PhysicalCone X) :
    0 < factor m z ↔ z ≠ (apex, apex) := by
  rw [factor, Real.sqrt_pos, div_pos_iff_of_pos_right (show 0 < (m : ℝ) from hm),
    lt_iff_le_and_ne, and_iff_right (radiusSqSum_nonneg z), ne_comm, Ne, radiusSqSum_eq_zero_iff]

private theorem measurable_factor (m : ℝ≥0) : Measurable (factor (X := X) m) :=
  (measurable_radiusSqSum.div_const (m : ℝ)).sqrt

private noncomputable def rescale (m : ℝ≥0) (z : PhysicalCone X × PhysicalCone X) :
    PhysicalCone X × PhysicalCone X :=
  (scale (factor m z)⁻¹ z.1, scale (factor m z)⁻¹ z.2)

variable [MetricSpace X] [BorelSpace X]

private theorem measurable_rescale (m : ℝ≥0) : Measurable (rescale (X := X) m) :=
  (measurable_scale.comp ((measurable_factor m).inv.prodMk measurable_fst)).prodMk
    (measurable_scale.comp ((measurable_factor m).inv.prodMk measurable_snd))

private noncomputable def weightedPlan (m : ℝ≥0)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) :
    Measure (PhysicalCone X × PhysicalCone X) :=
  ((α : Measure _).withDensity (fun z ↦ ENNReal.ofReal (factor m z ^ 2))).map (rescale m)

private theorem weightedPlan_mass (h : AdmissiblePlan μ ν α)
    (hm : 0 < μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass) :
    IsProbabilityMeasure (weightedPlan (μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass) α) := by
  let m := μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass
  have hm' : 0 < (m : ℝ) := hm
  constructor
  change weightedPlan m α univ = 1
  rw [weightedPlan, Measure.map_apply (measurable_rescale m) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hw (z : PhysicalCone X × PhysicalCone X) :
      ENNReal.ofReal (factor m z ^ 2) = ENNReal.ofReal (radiusSqSum z) * (m : ℝ≥0∞)⁻¹ := by
    rw [factor_sq, ENNReal.ofReal_div_of_pos hm', ENNReal.ofReal_coe_nnreal, div_eq_mul_inv]
  simp only [hw]
  rw [lintegral_mul_const _ measurable_radiusSqSum.ennreal_ofReal, h.lintegral_radiusSqSum]
  exact ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hm.ne') ENNReal.coe_ne_top

private theorem lintegral_weightedPlan {m : ℝ≥0} (hm : 0 < m)
    {F : PhysicalCone X × PhysicalCone X → ℝ≥0∞} (hF : Measurable F)
    (hzero : F (apex, apex) = 0)
    (hscale : ∀ z, 0 < factor m z → ENNReal.ofReal (factor m z ^ 2) * F (rescale m z) = F z) :
    ∫⁻ z, F z ∂weightedPlan m α = ∫⁻ z, F z ∂(α : Measure _) := by
  have hFr : Measurable (fun z ↦ F (rescale m z)) := hF.comp (measurable_rescale m)
  rw [weightedPlan, lintegral_map hF (measurable_rescale m),
    lintegral_withDensity_eq_lintegral_mul _ ((measurable_factor m).pow_const 2).ennreal_ofReal
      hFr]
  apply lintegral_congr
  intro z
  by_cases hz : z = (apex, apex)
  · subst z
    simp [rescale, hzero]
  · exact hscale z ((factor_pos hm z).mpr hz)

private theorem homogeneous_weightedPlan {m : ℝ≥0} (hm : 0 < m) (i : Fin 2) :
    homogeneousMarginal ((weightedPlan m α).map (coord i)) = homogeneousMarginalAt i α := by
  apply Measure.ext_of_lintegral
  intro f hf
  change (∫⁻ x, f x ∂homogeneousMarginal ((weightedPlan m α).map (coord i))) =
    ∫⁻ x, f x ∂homogeneousMarginal ((α : Measure _).map (coord i))
  simp only [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf)
    (measurable_coord i)]
  apply lintegral_weightedPlan hm ((measurable_liftTest hf).comp (measurable_coord i))
  · simp [coord]
  · intro z hz
    have hc : coord i (rescale m z) = scale (factor m z)⁻¹ (coord i z) := by
      by_cases hi : i = 0 <;> simp [coord, hi, rescale]
    simp only [Function.comp_apply, hc]
    exact liftTest_scale_inv f hz _

private theorem ae_radiusSqSum_weightedPlan {m : ℝ≥0} (hm : 0 < m) :
    ∀ᵐ z ∂weightedPlan m α, radiusSqSum z = m := by
  apply (ae_map_iff (measurable_rescale m).aemeasurable
    (measurableSet_eq_fun measurable_radiusSqSum measurable_const)).mpr
  apply (ae_withDensity_iff ((measurable_factor m).pow_const 2).ennreal_ofReal).mpr
  apply ae_of_all
  intro z hw
  have ht : 0 < factor m z := by
    apply lt_of_le_of_ne (show 0 ≤ factor m z from Real.sqrt_nonneg _)
    rintro he
    exact hw (by simp [← he])
  change radius (scale (factor m z)⁻¹ z.1) ^ 2 + radius (scale (factor m z)⁻¹ z.2) ^ 2 = (m : ℝ)
  rw [radius_scale (inv_nonneg.mpr ht.le), radius_scale (inv_nonneg.mpr ht.le), mul_pow, mul_pow,
    ← mul_add]
  change (factor m z)⁻¹ ^ 2 * radiusSqSum z = (m : ℝ)
  have hrel : factor m z ^ 2 * (m : ℝ) = radiusSqSum z := by
    rw [factor_sq, div_mul_cancel₀ _ (show 0 < (m : ℝ) from hm).ne']
  calc
    _ = (factor m z)⁻¹ ^ 2 * (factor m z ^ 2 * (m : ℝ)) := by rw [hrel]
    _ = _ := by field_simp

variable [SecondCountableTopology X]

private theorem cost_weightedPlan {m : ℝ≥0} (hm : 0 < m) :
    ∫⁻ z, cost z.1 z.2 ∂weightedPlan m α = conePlanCost α := by
  apply lintegral_weightedPlan hm measurable_cost (by simp [cost])
  intro z hz
  change ENNReal.ofReal (factor m z ^ 2) *
    cost (scale (factor m z)⁻¹ z.1) (scale (factor m z)⁻¹ z.2) = _
  rw [cost_scale (inv_pos.mpr hz).le, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, mul_inv_cancel₀ hz.ne']
  simp

/-- The unit atom at the double vertex is feasible for zero endpoints, even on an empty base. -/
theorem apex_isSphericalPlan :
    IsSphericalPlan (⟨0⟩ : HKMeasure X) ⟨0⟩
      ⟨Measure.dirac (apex, apex), Measure.dirac.isProbabilityMeasure⟩ := by
  let β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) :=
    ⟨Measure.dirac (apex, apex), Measure.dirac.isProbabilityMeasure⟩
  have hz (i : Fin 2) : homogeneousMarginalAt i β.toFiniteMeasure = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [homogeneousMarginalAt_mass]
    change (∫⁻ z, ENNReal.ofReal (radius (if i = 0 then z.1 else z.2) ^ 2)
      ∂Measure.dirac ((apex, apex) : PhysicalCone X × PhysicalCone X)) = 0
    simp
  refine ⟨⟨hz 0, hz 1⟩, ?_⟩
  change ∀ᵐ z ∂Measure.dirac ((apex, apex) : PhysicalCone X × PhysicalCone X),
    radiusSqSum z = ((0 : FiniteMeasure X).mass + (0 : FiniteMeasure X).mass : ℝ≥0)
  simp [radiusSqSum]

end SphericalNormalization

open SphericalNormalization

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- Each finite admissible competitor has a probability representative of the same cost,
on the joint-radius sphere fixed by the endpoints. -/
theorem AdmissiblePlan.exists_sphericalPlan (h : AdmissiblePlan μ ν α) :
    ∃ β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X),
      IsSphericalPlan μ ν β ∧ conePlanCost β.toFiniteMeasure = conePlanCost α := by
  let m := μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass
  by_cases hm : 0 < m
  · let β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) :=
      ⟨weightedPlan m α, weightedPlan_mass h hm⟩
    refine ⟨β, ⟨⟨?_, ?_⟩, ae_radiusSqSum_weightedPlan hm⟩, cost_weightedPlan hm⟩
    · exact (homogeneous_weightedPlan hm 0).trans h.1
    · exact (homogeneous_weightedPlan hm 1).trans h.2
  · have hsum : μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass = 0 :=
      le_antisymm (le_of_not_gt hm) bot_le
    obtain ⟨hμ, hν⟩ := add_eq_zero.mp hsum
    obtain ⟨μ⟩ := μ
    obtain ⟨ν⟩ := ν
    obtain rfl := μ.mass_zero_iff.mp hμ
    obtain rfl := ν.mass_zero_iff.mp hν
    refine ⟨_, apex_isSphericalPlan, ?_⟩
    rw [h.cost_zero_right]
    change (∫⁻ z, cost z.1 z.2 ∂Measure.dirac ((apex, apex) : PhysicalCone X × PhysicalCone X)) =
      (0 : Measure X) univ
    simp [cost]

/-- Restricting the defining infimum to spherical probability plans preserves its value. -/
theorem hkCostInf_eq_iInf_sphericalPlan (μ ν : HKMeasure X) :
    hkCostInf μ ν = ⨅ β : {β // IsSphericalPlan μ ν β}, conePlanCost β.1.toFiniteMeasure := by
  unfold hkCostInf
  apply le_antisymm
  · exact le_iInf fun β ↦ iInf_le (fun α : {α // AdmissiblePlan μ ν α} ↦ conePlanCost α.1)
      ⟨β.1.toFiniteMeasure, β.2.1⟩
  · apply le_iInf
    intro α
    obtain ⟨β, hβ, he⟩ := α.2.exists_sphericalPlan
    exact (iInf_le (fun γ : {γ // IsSphericalPlan μ ν γ} ↦ conePlanCost γ.1.toFiniteMeasure)
      ⟨β, hβ⟩).trans_eq he

/-- The radius-box formulation of LMS18 (7.26), as an infimum before attainment. -/
theorem hkCostInf_eq_iInf_boundedProbability (μ ν : HKMeasure X) :
    let R := √((μ.toFiniteMeasure.mass + ν.toFiniteMeasure.mass : ℝ≥0) : ℝ)
    hkCostInf μ ν = ⨅ β : {β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) //
      AdmissiblePlan μ ν β.toFiniteMeasure ∧
        ∀ᵐ z ∂(β : Measure (PhysicalCone X × PhysicalCone X)), radius z.1 ≤ R ∧ radius z.2 ≤ R},
        conePlanCost β.1.toFiniteMeasure := by
  dsimp only
  apply le_antisymm
  · exact le_iInf fun β ↦ iInf_le (fun α : {α // AdmissiblePlan μ ν α} ↦ conePlanCost α.1)
      ⟨β.1.toFiniteMeasure, β.2.1⟩
  · rw [hkCostInf_eq_iInf_sphericalPlan]
    apply le_iInf
    intro γ
    exact iInf_le_of_le ⟨γ.1, γ.2.1, γ.2.ae_radius_le⟩ le_rfl

/-- A sequence of spherical probability plans has decreasing costs converging to the HK infimum. -/
theorem exists_spherical_minimizing_sequence (μ ν : HKMeasure X) :
    ∃ β : ℕ → ProbabilityMeasure (PhysicalCone X × PhysicalCone X),
      (∀ n, IsSphericalPlan μ ν (β n)) ∧ Antitone (fun n ↦ conePlanCost (β n).toFiniteMeasure) ∧
        Tendsto (fun n ↦ conePlanCost (β n).toFiniteMeasure) atTop (𝓝 (hkCostInf μ ν)) := by
  let F := fun β : {β // IsSphericalPlan μ ν β} ↦ conePlanCost β.1.toFiniteMeasure
  obtain ⟨β, hβ, _⟩ := (apexSplitPlan_admissible μ ν).exists_sphericalPlan
  have hS : (range F).Nonempty := ⟨_, mem_range_self (⟨β, hβ⟩ : {β // IsSphericalPlan μ ν β})⟩
  obtain ⟨u, hu, hlim, hmem⟩ := exists_seq_tendsto_sInf hS (OrderBot.bddBelow _)
  choose γ hγ using hmem
  refine ⟨fun n ↦ (γ n).1, fun n ↦ (γ n).2, ?_, ?_⟩
  · intro i j hij
    change F (γ j) ≤ F (γ i)
    rw [hγ j, hγ i]
    exact hu hij
  · rw [hkCostInf_eq_iInf_sphericalPlan]
    exact hlim.congr (fun n ↦ (hγ n).symm)

end EVIPaper
