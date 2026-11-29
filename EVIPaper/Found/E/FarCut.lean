module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.TargetCut
public import EVIPaper.Found.E.Truncation

/-! Author: codex. Far-target removal for the cone-plan distance. Each admissible
plan gives a competitor for the restricted target, including at the cutoff angle. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set PhysicalCone
open scoped ENNReal

variable {X : Type*}

/-- The cost of removing a target radius is controlled by the two radii over the
target set and the exceptional source set. The cosine is nonpositive beyond π/2. -/
theorem PhysicalCone.costSq_keepOver_compl_le [Dist X] {S F : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (p q : PhysicalCone X) :
    costSq p (keepOver Fᶜ q) + radiusOver F q ^ 2 ≤
      costSq p q + 2 * (radiusOver Sᶜ p * radiusOver F q) := by
  classical
  rcases q with ⟨u | ⟨y, t⟩⟩
  · simp [keepOver, apex, radiusOver, linearTest, costSq]
  by_cases hy : y ∈ F
  · rcases p with ⟨u | ⟨x, r⟩⟩
    · simp [keepOver, positive, apex, radiusOver, linearTest, costSq, radius, hy]
    by_cases hx : x ∈ S
    · have hc := Real.cos_nonpos_of_pi_div_two_le_of_le
        (le_min (hsep x hx y hy) (by linarith [Real.pi_pos]))
        ((min_le_right (dist x y) Real.pi).trans (by linarith [Real.pi_pos]))
      have hm := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r.2.le t.2.le) hc
      simp [keepOver, positive, apex, radiusOver, linearTest, costSq, hy, hx]
      nlinarith only [hm]
    · have hm := mul_le_mul_of_nonneg_left (Real.cos_le_one (min (dist x y) Real.pi))
        (mul_nonneg r.2.le t.2.le)
      simp [keepOver, positive, apex, radiusOver, linearTest, costSq, hy, hx]
      nlinarith only [hm]
  · simp [keepOver, positive, radiusOver, linearTest, hy]

variable [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]

private theorem cut_plan_cost_add_mass_le {S F : Set X}
    (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y)
    {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}
    (hα : AdmissiblePlan μ ν α) :
    conePlanCost (α.map (fun p ↦ (p.1, keepOver Fᶜ p.2))) + (ν.toFiniteMeasure : Measure X) F ≤
      conePlanCost α + 2 * (((μ.toFiniteMeasure : Measure X) Sᶜ) ^ (1 / 2 : ℝ) *
        ((ν.toFiniteMeasure : Measure X) F) ^ (1 / 2 : ℝ)) := by
  let β : Measure (PhysicalCone X × PhysicalCone X) := α
  let a := fun p : PhysicalCone X × PhysicalCone X ↦ radiusOver Sᶜ p.1
  let b := fun p : PhysicalCone X × PhysicalCone X ↦ radiusOver F p.2
  let T := fun p : PhysicalCone X × PhysicalCone X ↦ (p.1, keepOver Fᶜ p.2)
  have hT : Measurable T := measurable_fst.prodMk ((measurable_keepOver hF.compl).comp measurable_snd)
  have ha : Measurable a := (measurable_radiusOver hS.compl).comp measurable_fst
  have hb : Measurable b := (measurable_radiusOver hF).comp measurable_snd
  have ha₀ (p) : 0 ≤ a p := radiusOver_nonneg _ _
  have hb₀ (p) : 0 ≤ b p := radiusOver_nonneg _ _
  have hma : (∫⁻ p, ENNReal.ofReal (a p ^ 2) ∂β) = (μ.toFiniteMeasure : Measure X) Sᶜ := by
    simpa only [a, β, ConePair.coord, ite_true, hα.1] using lintegral_coord_radiusOver_sq hS.compl 0 α
  have hmb : (∫⁻ p, ENNReal.ofReal (b p ^ 2) ∂β) = (ν.toFiniteMeasure : Measure X) F := by
    simpa only [b, β, ConePair.coord, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, hα.2] using
      lintegral_coord_radiusOver_sq hF 1 α
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq β Real.HolderConjugate.two_two
    ha.ennreal_ofReal.aemeasurable hb.ennreal_ofReal.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two, ← ENNReal.ofReal_pow (ha₀ _),
    ← ENNReal.ofReal_pow (hb₀ _), hma, hmb] at hcs
  change (∫⁻ p, cost p.1 p.2 ∂β.map T) + _ ≤ _
  rw [lintegral_map measurable_cost hT]
  conv_lhs => rw [← hmb, ← lintegral_add_right _ ((hb.pow_const 2).ennreal_ofReal)]
  calc
    _ ≤ ∫⁻ p, (cost p.1 p.2 + 2 * (ENNReal.ofReal (a p) * ENNReal.ofReal (b p))) ∂β := by
      apply lintegral_mono
      intro p
      change cost p.1 (keepOver Fᶜ p.2) + ENNReal.ofReal (b p ^ 2) ≤ _
      simp only [cost]
      rw [← ENNReal.ofReal_add (costSq_nonneg _ _) (sq_nonneg _)]
      rw [← ENNReal.ofReal_mul (ha₀ p), ← show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (costSq_nonneg _ _) (mul_nonneg (by norm_num) (mul_nonneg (ha₀ p) (hb₀ p)))]
      exact ENNReal.ofReal_le_ofReal (costSq_keepOver_compl_le hsep p.1 p.2)
    _ ≤ _ := by
      rw [lintegral_add_left measurable_cost, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by norm_num))

/-- The cost bound holds for the infimum over all finite plans, without an optimal plan. -/
theorem hkCostInf_farCut {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X) :
    hkCostInf μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ + (ν.toFiniteMeasure : Measure X) F ≤
      hkCostInf μ ν + 2 * (((μ.toFiniteMeasure : Measure X) Sᶜ) ^ (1 / 2 : ℝ) *
        ((ν.toFiniteMeasure : Measure X) F) ^ (1 / 2 : ℝ)) := by
  conv_rhs => unfold hkCostInf
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro α
  exact (add_le_add (hkCostInf_le_cost (α.2.keepTarget hF.compl)) le_rfl).trans
    (cut_plan_cost_add_mass_le hS hF hsep α.2)

/-- The far-cut inequality with a Borel exceptional source set, including a zero tail. -/
theorem hkDistance_farCut_sq {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X) :
    hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 - ((ν.toFiniteMeasure : Measure X) F).toReal +
        2 * Real.sqrt (((ν.toFiniteMeasure : Measure X) F).toReal *
          ((μ.toFiniteMeasure : Measure X) Sᶜ).toReal) := by
  have he := hkCostInf_farCut hS hF hsep μ ν
  have htail (m : Measure X) [IsFiniteMeasure m] (s : Set X) :
      (m s) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hcorr : 2 * (((μ.toFiniteMeasure : Measure X) Sᶜ) ^ (1 / 2 : ℝ) *
      ((ν.toFiniteMeasure : Measure X) F) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (htail _ _) (htail _ _))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hkCostInf_ne_top μ ν, hcorr⟩) he
  rw [ENNReal.toReal_add (hkCostInf_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (hkCostInf_ne_top _ _) hcorr] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hr
  rw [Real.sqrt_mul ENNReal.toReal_nonneg]
  simp only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg]
  linarith [mul_comm (Real.sqrt (((μ.toFiniteMeasure : Measure X) Sᶜ).toReal))
    (Real.sqrt (((ν.toFiniteMeasure : Measure X) F).toReal))]

/-- When the source is carried by the separated set the discarded target mass is paid exactly. -/
theorem hkDistance_farTarget_sq {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) :
    hkDistance μ ν ^ 2 =
      hkDistance μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩ ^ 2 + ((ν.toFiniteMeasure : Measure X) F).toReal := by
  apply le_antisymm
  · have h := hkDistance_sq_add_le μ ⟨ν.toFiniteMeasure.restrict Fᶜ⟩
      ⟨0⟩ ⟨ν.toFiniteMeasure.restrict F⟩
    rw [hkDistance_zero_left_sq] at h
    have hsum : ν.toFiniteMeasure.restrict Fᶜ + ν.toFiniteMeasure.restrict F = ν.toFiniteMeasure :=
      (add_comm _ _).trans (FiniteMeasureOps.restrict_add_compl _ hF)
    simpa only [add_zero, hsum, FiniteMeasure.restrict_measure_eq,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using h
  · have h := hkDistance_farCut_sq hS hF hsep μ ν
    simp only [hμ, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero, add_zero] at h
    linarith

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The geometric separation for ambient open-ball cuts in Sections 2 and 7 (codex). -/
theorem farCut_preimage_ball_separated {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : LipschitzWith 1 f) (o : Y) (r : ℝ) :
    ∀ x ∈ f ⁻¹' Metric.ball o r, ∀ y ∈ (f ⁻¹' Metric.ball o (r + Real.pi / 2))ᶜ,
      Real.pi / 2 ≤ dist x y := by
  intro x hx y hy
  have h₁ : dist (f x) o < r := hx
  have h₂ : r + Real.pi / 2 ≤ dist (f y) o := le_of_not_gt (fun h ↦ hy h)
  have hd : dist (f y) (f x) ≤ dist y x := by simpa using hf.dist_le_mul y x
  rw [dist_comm x y]
  linarith [dist_triangle (f y) (f x) o]

/-- Open-ball cuts pulled back from an ambient space. In the manuscript the map is the
inclusion of Ω into Euclidean space, and the chosen origin need not belong to Ω. -/
theorem hkDistance_farCut_preimage_ball {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : LipschitzWith 1 f) (o : Y) (r : ℝ) (μ ν : HKMeasure X) :
    hkDistance μ ⟨ν.toFiniteMeasure.restrict (f ⁻¹' Metric.ball o (r + Real.pi / 2))⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 -
        ((ν.toFiniteMeasure : Measure X) (f ⁻¹' Metric.ball o (r + Real.pi / 2))ᶜ).toReal +
        2 * Real.sqrt (((ν.toFiniteMeasure : Measure X) (f ⁻¹' Metric.ball o (r + Real.pi / 2))ᶜ).toReal *
          ((μ.toFiniteMeasure : Measure X) (f ⁻¹' Metric.ball o r)ᶜ).toReal) := by
  simpa only [compl_compl] using hkDistance_farCut_sq
    (Metric.isOpen_ball.preimage hf.continuous).measurableSet
    (Metric.isOpen_ball.preimage hf.continuous).measurableSet.compl (farCut_preimage_ball_separated hf o r) μ ν

/-- The intrinsic open-ball far cut holds at every real radius. -/
theorem hkDistance_farCut_ball (o : X) (r : ℝ) (μ ν : HKMeasure X) :
    hkDistance μ ⟨ν.toFiniteMeasure.restrict (Metric.ball o (r + Real.pi / 2))⟩ ^ 2 ≤
      hkDistance μ ν ^ 2 - ((ν.toFiniteMeasure : Measure X) (Metric.ball o (r + Real.pi / 2))ᶜ).toReal +
        2 * Real.sqrt (((ν.toFiniteMeasure : Measure X) (Metric.ball o (r + Real.pi / 2))ᶜ).toReal *
          ((μ.toFiniteMeasure : Measure X) (Metric.ball o r)ᶜ).toReal) := by
  exact hkDistance_farCut_preimage_ball LipschitzWith.id o r μ ν

/-- The HK upper mass bound is attained when the two measures are carried by separated sets. -/
theorem hkDistance_sq_of_separated {S F : Set X} (hS : MeasurableSet S) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0) :
    hkDistance μ ν ^ 2 =
      ((μ.toFiniteMeasure : Measure X) univ).toReal + ((ν.toFiniteMeasure : Measure X) univ).toReal := by
  have hz : ν.toFiniteMeasure.restrict Fᶜ = 0 :=
    (FiniteMeasure.restrict_eq_zero_iff _ _).mpr ((FiniteMeasure.null_iff_toMeasure_null _ _).mpr hν)
  have hm : (ν.toFiniteMeasure : Measure X) F = (ν.toFiniteMeasure : Measure X) univ := by
    simpa only [hν, add_zero] using measure_add_measure_compl (μ := (ν.toFiniteMeasure : Measure X)) hF
  rw [hkDistance_farTarget_sq hS hF hsep μ ν hμ, hz, hm, hkDistance_zero_right_sq]

end EVIPaper
