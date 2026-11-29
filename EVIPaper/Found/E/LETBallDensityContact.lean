module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities

/-! Author: codex. A common positive lower bound for the two densities of an
ordinary LET optimizer gives their reciprocal upper bound and a displacement bound. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory

private theorem reverse_ac_of_density_lower {X : Type*} [MeasurableSpace X]
    {μ m : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure m] (hac : m ≪ μ)
    {C : ℝ} (hC : 0 < C) (hlower : ∀ᵐ x ∂μ, C ≤ (m.rnDeriv μ x).toReal) : μ ≪ m := by
  rw [← Measure.withDensity_rnDeriv_eq m μ hac]
  apply withDensity_absolutelyContinuous' (Measure.measurable_rnDeriv m μ).aemeasurable
  filter_upwards [hlower] with x hx hz
  exact (hC.trans_le hx).ne' (by simp [hz])

/-- A common positive lower bound on the canonical marginal RN densities of an ordinary
minimizer gives equivalence with the endpoint measures, a reciprocal upper bound
on those same endpoint measures, and transport through angle at most `arccos C`. -/
theorem density_upper_displacement_of_lower {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X] {μ ν : FiniteMeasure X}
    (γ : OrdinaryPlan μ ν) (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1)
    {C : ℝ} (hC : 0 < C)
    (hμ : ∀ᵐ x ∂μ.toMeasure, C ≤ (γ.1.toMeasure.fst.rnDeriv μ x).toReal)
    (hν : ∀ᵐ y ∂ν.toMeasure, C ≤ (γ.1.toMeasure.snd.rnDeriv ν y).toReal) :
    μ.toMeasure ≪ γ.1.toMeasure.fst ∧ ν.toMeasure ≪ γ.1.toMeasure.snd ∧
    (∀ᵐ x ∂μ.toMeasure, (γ.1.toMeasure.fst.rnDeriv μ x).toReal ≤ C⁻¹) ∧
    (∀ᵐ y ∂ν.toMeasure, (γ.1.toMeasure.snd.rnDeriv ν y).toReal ≤ C⁻¹) ∧
    ∀ᵐ z ∂γ.1.toMeasure, dist z.1 z.2 ≤ Real.arccos C := by
  let a := fun x ↦ (γ.1.toMeasure.fst.rnDeriv μ x).toReal
  let b := fun y ↦ (γ.1.toMeasure.snd.rnDeriv ν y).toReal
  have hback₀ := reverse_ac_of_density_lower γ.2.1 hC hμ
  have hback₁ := reverse_ac_of_density_lower γ.2.2 hC hν
  have hshort := ae_dist_lt_of_objective_ne_top
    (objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).mp hmin))
  have hpair : ∀ᵐ z ∂γ.1.toMeasure, a z.1 ≤ C⁻¹ ∧ b z.2 ≤ C⁻¹ ∧ dist z.1 z.2 ≤ Real.arccos C := by
    filter_upwards [ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin, hshort,
      ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le hμ),
      ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hν)] with z he hd ha hb
    let d := dist z.1 z.2
    have hprod : a z.1 * b z.2 = Real.cos d ^ 2 := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), min_eq_left hd.le] using
        congrArg ENNReal.toReal he
    have hcos : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr Real.pi_div_two_pos.le).trans dist_nonneg, hd.le⟩
    have hupper : a z.1 * b z.2 ≤ 1 := hprod.trans_le (pow_le_one₀ hcos (Real.cos_le_one _))
    have hbase : C ^ 2 ≤ Real.cos d ^ 2 := by
      rw [sq C]
      exact (mul_le_mul ha hb hC.le (hC.trans_le ha).le).trans_eq hprod
    have hang := Real.arccos_le_arccos ((sq_le_sq₀ hC.le hcos).mp hbase)
    rw [Real.arccos_cos dist_nonneg (hd.le.trans (by linarith [Real.pi_pos]))] at hang
    refine ⟨?_, ?_, hang⟩
    · rw [← one_div]
      exact (le_div_iff₀ hC).mpr ((mul_le_mul_of_nonneg_left hb (hC.trans_le ha).le).trans hupper)
    · rw [← one_div]
      apply (le_div_iff₀ hC).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right ha (hC.trans_le hb).le).trans hupper
  have ma : Measurable a := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mb : Measurable b := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  refine ⟨hback₀, hback₁, hback₀.ae_le ?_, hback₁.ae_le ?_, hpair.mono fun _ hz ↦ hz.2.2⟩
  · exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_le ma measurable_const)).mpr
      (hpair.mono fun _ hz ↦ hz.1)
  · exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_le mb measurable_const)).mpr
      (hpair.mono fun _ hz ↦ hz.2.1)

end EVIPaper.LogEntropyTransport
